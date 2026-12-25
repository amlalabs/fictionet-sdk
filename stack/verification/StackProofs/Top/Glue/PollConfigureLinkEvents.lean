import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollLinkCallClock
import StackProofs.Top.Glue.PollLinkSettingsStamped
import LinkLayer.Top.Address4
import LinkLayer.Top.Broadcasts
import LinkLayer.Top.Form.BareIp.ClockRel
import LinkLayer.Top.Form.Setters.LearnStep

/-! # What the Link calls of one configuration add to Link's log

Each call adds an event with its argument. A broadcast setting also records the ARP pairs it removes.
Time passes first by events of Link's own form. On bare IP Link's own clock stays behind. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerForm LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace StackGlue.Poll

/-- `event` is what the call adds, on a Link with room for `places` broadcast addresses, at `time`. -/
def ConfigureLinkCall.Logs (places time : Nat) : ConfigureLinkCall → LinkConfigEv → Prop
  | .address4 asked, event => event = .directAddress4 (readAddress4Request asked)
  | .broadcasts addresses, event =>
    event = .directSetIpv4Broadcasts ((addresses.val.take (min places 4)).map bytes4)
  | .request asked, event => ∃ own reports, event = .directRequest6 time (readAddressRequest asked) own reports

/-- A setting and its immediate ARP removals. Only broadcast settings can remove ARP pairs. -/
def ConfigureLinkCall.LogChunk (places time : Nat) (call : ConfigureLinkCall)
    (events : List LinkConfigEv) : Prop :=
  ∃ setting forgot, events = setting :: forgot ∧ call.Logs places time setting ∧
    (∀ e ∈ forgot, ∃ address at_, e = .normal (.station (.forget address at_))) ∧
    (forgot ≠ [] → ∃ addresses, call = .broadcasts addresses)

theorem ConfigureLinkCall.Logs.singleton {places time : Nat} {call : ConfigureLinkCall} {setting : LinkConfigEv}
    (logs : call.Logs places time setting) : call.LogChunk places time [setting] :=
  ⟨setting, [], rfl, logs, by simp, by simp⟩

/-- `events` are what the calls `calls` of a configuration add to Link's log, at `time`. -/
def ConfigurationLogged {R MB : Usize} (time : Nat) (before : Stack R MB) (calls : List ConfigureLinkCall)
    (events : List LinkConfigEv) : Prop :=
  ∃ own asked, OnlyTime time own ∧ events = own.map .normal ++ asked.flatten ∧
    List.Forall₂ (ConfigureLinkCall.LogChunk before.link.broadcasts_capacity.val time) calls asked

theorem ConfigureLinkCall.Logs.quiet {places time : Nat} {call : ConfigureLinkCall} {event : LinkConfigEv}
    (logs : call.Logs places time event)
    (asks : ∀ {address anycast preferred valid}, call = .request (.Install address anycast preferred valid) → anycast = false) :
    LinkEvQuiet event := by
  cases call with
  | address4 | broadcasts => obtain rfl := logs; exact ⟨nofun, nofun, nofun⟩
  | request asked =>
    obtain ⟨_, _, rfl⟩ := logs
    refine ⟨nofun, nofun, fun _ _ _ _ _ _ same => ?_⟩
    have same := (LinkConfigEv.directRequest6.inj same).2.1
    cases asked with
    | Withdraw => cases same
    | Install => exact Bool.false_ne_true ((asks rfl).symm.trans (StackBoundary.AddressRequest.install.inj same).2.1)

theorem ConfigureLinkCall.Logs.settingAt {places time : Nat} {call : ConfigureLinkCall} {event : LinkConfigEv}
    (logs : call.Logs places time event) : SettingAt time event := by
  cases call with
  | address4 | broadcasts => obtain rfl := logs; exact trivial
  | request => obtain ⟨_, _, rfl⟩ := logs; exact rfl

section Logged

variable {R MB : Usize} {time : Nat} {before : Stack R MB} {calls : List ConfigureLinkCall} {events : List LinkConfigEv}

/-- A configuration event is a clock event, a removal, or the setting of an actual call. -/
theorem ConfigurationLogged.each {P : LinkConfigEv → Prop} (logged : ConfigurationLogged time before calls events)
    (passes : ∀ own, OnlyTime time own → ∀ e ∈ own.map LinkConfigEv.normal, P e)
    (forgets : ∀ address at_, P (.normal (.station (.forget address at_))))
    (one : ∀ {call} {event}, call ∈ calls → call.Logs before.link.broadcasts_capacity.val time event → P event) :
    ∀ e ∈ events, P e := by
  obtain ⟨own, asked, just, rfl, logs⟩ := logged
  intro e here
  rcases List.mem_append.mp here with here | here
  · exact passes own just e here
  · obtain ⟨chunk, chunkMem, eventMem⟩ := List.mem_flatten.mp here
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem chunkMem
    obtain ⟨setting, forgot, eq, settingLogs, removals, _⟩ := logs.get (logs.length_eq ▸ inside) inside
    change asked[i] = setting :: forgot at eq
    rw [eq] at eventMem
    rcases List.mem_cons.mp eventMem with rfl | removed
    · exact one (List.getElem_mem (logs.length_eq ▸ inside)) settingLogs
    · obtain ⟨_, _, rfl⟩ := removals e removed
      exact forgets _ _

/-- A configuration sets no station address, teaches no neighbour and asks for no anycast address. -/
theorem ConfigurationLogged.quiet (logged : ConfigurationLogged time before calls events)
    (asks : ∀ {address anycast preferred valid}, .request (.Install address anycast preferred valid) ∈ calls →
      anycast = false) : ∀ e ∈ events, LinkEvQuiet e :=
  logged.each (fun own _ e here => (linkEvNormal_map_normal own e here).quiet)
    (fun address at_ => (linkEvNormal_of_normal (.station (.forget address at_))).quiet)
    fun mem logs => logs.quiet fun is => asks (is ▸ mem)

/-- Everything a configuration logs is at its time. -/
theorem ConfigurationLogged.settingAt (logged : ConfigurationLogged time before calls events) :
    ∀ e ∈ events, SettingAt time e :=
  logged.each (fun _ => onlyTime_settings) (fun address at_ => .inr (.inr ⟨address, at_, rfl⟩))
    fun _ => ConfigureLinkCall.Logs.settingAt

end Logged

/-- No call of a configuration changes how many broadcast addresses Link has room for. -/
theorem ConfigureLinkCall.keeps_places {now : U64} {link next : StackDriven.LinkState} :
    ∀ {call : ConfigureLinkCall}, call.run now link = ok next → next.broadcasts_capacity = link.broadcasts_capacity
  | .address4 _, run => congrArg (·.broadcasts_capacity) (LinkAddress4.address4_frame _ run)
  | .broadcasts _, run => congrArg (·.broadcasts_capacity) (LinkLayerTop.set_ipv4_broadcasts_frame run)
  | .request _, run => request6_keeps_broadcasts_capacity run

/-- A relation that follows each call by a chunk follows the whole course. -/
theorem ConfigureLinkCourse.logged {now : U64} {places time : Nat} {Rel : StackDriven.LinkState → List LinkConfigEv → Prop}
    (one : ∀ {link events} (call : ConfigureLinkCall), Rel link events → ∃ next event, call.run now link = ok next ∧
      Rel next (events ++ event) ∧ call.LogChunk places time event)
    {link out : StackDriven.LinkState} {steps : List (ConfigureLinkCall × StackDriven.LinkState)}
    (course : ConfigureLinkCourse now link steps out) {events : List LinkConfigEv} (rel : Rel link events) :
    ∃ asked, Rel out (events ++ asked.flatten) ∧
      List.Forall₂ (ConfigureLinkCall.LogChunk places time) (steps.map Prod.fst) asked := by
  induction course generalizing events with
  | done _ => exact ⟨[], by simpa using rel, .nil⟩
  | call run _ ih =>
    obtain ⟨_, event, again, rel, logs⟩ := one _ rel
    cases Library.ok_inj (run.symm.trans again)
    obtain ⟨asked, rel, all⟩ := ih rel
    exact ⟨event :: asked, by simpa [List.append_assoc] using rel, .cons logs all⟩

section One

variable {c₀ : _root_.Link.Calls.Config} {lh : LinkCrossed} {now : U64} {places : Usize}
  {link : StackDriven.LinkState} {events : List LinkConfigEv}

private theorem ethernet_logs {Origin Requests : Prop} (call : ConfigureLinkCall)
    (rel : LinkClockRel c₀ link now events lh ∧ EmptySpaced link ∧ link.broadcasts_capacity = places ∧
      (Origin → LinkArpTableHeld c₀ { link with now := now } events) ∧
      (Requests → LinkArpRequestsRecorded c₀ { link with now := now } events)) :
    ∃ next event, call.run now link = ok next ∧
      (LinkClockRel c₀ next now (events ++ event) lh ∧ EmptySpaced next ∧ next.broadcasts_capacity = places ∧
        (Origin → LinkArpTableHeld c₀ { next with now := now } (events ++ event)) ∧
        (Requests → LinkArpRequestsRecorded c₀ { next with now := now } (events ++ event))) ∧
      call.LogChunk places.val now.val event := by
  obtain ⟨rel, spaced, rfl, held, requests⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, _, after⟩ := rel.address4_step request
    have rows := congrArg (·.neighbours) (LinkAddress4.address4_frame Mem native)
    exact ⟨next, _, native, ⟨after, spaced.address4 native,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native,
      (fun origin => (held origin).after_address4 rows rfl after.choose_spec.at_target.runs),
      fun prior => (requests prior).after_address4 rows after.choose_spec.at_target.runs⟩,
      ConfigureLinkCall.Logs.singleton rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, forgot, native, _, after, removal, keeps, keepsRequests⟩ :=
      rel.set_ipv4_broadcasts_with_forget (fun _ => spaced) addresses
    refine ⟨next, _ :: forgot.map .normal, native, ⟨?_, spaced.set_ipv4_broadcasts native,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native, ?_, ?_⟩, _, _, rfl, rfl, ?_,
      fun _ => ⟨addresses, rfl⟩⟩
    · simpa only [List.append_assoc, List.singleton_append] using after
    · intro origin
      simpa only [List.append_assoc, List.singleton_append] using keeps (held origin)
    · intro prior
      simpa only [List.append_assoc, List.singleton_append] using keepsRequests (requests prior)
    · intro e he
      obtain ⟨removed, mem, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, _, rfl⟩ := removal removed mem
      exact ⟨_, _, rfl⟩
  | request request =>
    obtain ⟨next, own, reports, native, _, after⟩ := rel.request6_at request
    have rows := request6_keeps_arp_rows native
    exact ⟨next, _, native, ⟨after, spaced.request native,
      ConfigureLinkCall.keeps_places (now := now) (call := .request request) native,
      (fun origin => (held origin).after_request6 rows rfl after.choose_spec.at_target.runs),
      fun prior => (requests prior).after_request6 rows after.choose_spec.at_target.runs⟩, ConfigureLinkCall.Logs.singleton ⟨own, reports, rfl⟩⟩

private theorem disabledV6_logs {Origin Requests : Prop} (call : ConfigureLinkCall)
    (rel : DisabledV6EthClockRel c₀ link now events lh ∧ EmptySpaced link ∧ link.broadcasts_capacity = places ∧
      (Origin → LinkArpTableHeld c₀ { link with now := now } events) ∧
      (Requests → LinkArpRequestsRecorded c₀ { link with now := now } events)) :
    ∃ next event, call.run now link = ok next ∧
      (DisabledV6EthClockRel c₀ next now (events ++ event) lh ∧ EmptySpaced next ∧ next.broadcasts_capacity = places ∧
        (Origin → LinkArpTableHeld c₀ { next with now := now } (events ++ event)) ∧
        (Requests → LinkArpRequestsRecorded c₀ { next with now := now } (events ++ event))) ∧
      call.LogChunk places.val now.val event := by
  obtain ⟨rel, spaced, rfl, held, requests⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, after, _⟩ := rel.address4_step request
    have rows := congrArg (·.neighbours) (LinkAddress4.address4_frame Mem native)
    exact ⟨next, _, native, ⟨after, spaced.address4 native,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native,
      (fun origin => (held origin).after_address4 rows rfl after.at_target.choose_spec.runs),
      fun prior => (requests prior).after_address4 rows after.at_target.choose_spec.runs⟩,
      ConfigureLinkCall.Logs.singleton rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, forgot, native, _, after, removal, keeps, keepsRequests⟩ :=
      rel.set_ipv4_broadcasts_with_forget (fun _ => spaced) addresses
    refine ⟨next, _ :: forgot.map .normal, native, ⟨?_, spaced.set_ipv4_broadcasts native,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native, ?_, ?_⟩, _, _, rfl, rfl, ?_,
      fun _ => ⟨addresses, rfl⟩⟩
    · simpa only [List.append_assoc, List.singleton_append] using after
    · intro origin
      simpa only [List.append_assoc, List.singleton_append] using keeps (held origin)
    · intro prior
      simpa only [List.append_assoc, List.singleton_append] using keepsRequests (requests prior)
    · intro e he
      obtain ⟨removed, mem, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, _, rfl⟩ := removal removed mem
      exact ⟨_, _, rfl⟩
  | request request =>
    have after := rel.request6_step now request
    exact ⟨link, _, rel.request6_run now request, ⟨after, spaced, rfl,
      (fun origin => (held origin).after_request6 rfl rfl after.at_target.choose_spec.runs),
      fun prior => (requests prior).after_request6 rfl after.at_target.choose_spec.runs⟩,
      ConfigureLinkCall.Logs.singleton ⟨[], [], rfl⟩⟩

private theorem bareIp_logs {time : Nat} {clock : U64} (call : ConfigureLinkCall)
    (rel : BareIpClockRel (ahead := True) c₀ link time events lh ∧ link.now = clock ∧ link.broadcasts_capacity = places) :
    ∃ next event, call.run now link = ok next ∧
      (BareIpClockRel (ahead := True) c₀ next time (events ++ event) lh ∧ next.now = clock ∧ next.broadcasts_capacity = places) ∧
      call.LogChunk places.val time event := by
  obtain ⟨rel, rfl, rfl⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, after, still⟩ := rel.address4_step request
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native⟩, ConfigureLinkCall.Logs.singleton rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, native, after, still⟩ := rel.set_ipv4_broadcasts_step addresses
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native⟩, ConfigureLinkCall.Logs.singleton rfl⟩
  | request request =>
    obtain ⟨next, own, reports, native, after, still⟩ := rel.request6_step now request
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .request request) native⟩, ConfigureLinkCall.Logs.singleton ⟨own, reports, rfl⟩⟩

end One

/-- The Link calls of a configuration move Link's log by the events they log, on any medium. -/
theorem link_configured {p : PublicProfile} {base : PublicBase p} {before out : Stack p.R p.MB} {target : U64}
    {ll : List LinkConfigEv} {lh : List PollLinkEv} {steps : List (ConfigureLinkCall × StackDriven.LinkState)}
    (stage : base.linkClock.Stage before.link target ll lh) (on : before.link.medium = base.medium)
    (early : target.val ≤ before.last_now.val) (cap : before.last_now.val < U64.max)
    (course : ConfigureLinkCourse before.last_now before.link steps out.link) :
    ∃ events, base.linkClock.Stage out.link (linkCallClock before) (ll ++ events) lh ∧
      ConfigurationLogged (base.link.r₁.clock ll before.last_now) before (steps.map Prod.fst) events ∧
      (base.medium = .Ethernet → LinkArpTableHeld base.linkCfg { before.link with now := target } ll →
        LinkArpTableHeld base.linkCfg { out.link with now := linkCallClock before } (ll ++ events)) ∧
      (base.medium = .Ethernet → LinkArpRequestsRecorded base.linkCfg { before.link with now := target } ll →
        LinkArpRequestsRecorded base.linkCfg { out.link with now := linkCallClock before } (ll ++ events)) := by
  have castStage : base.linkClock.Stage =
      (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium True).Stage :=
    LinkStagedClockLaws.cast_stage (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium True)
      base.linkRel.symm
  have limit := course.unbounded.2.2
  have clock (ethernet : base.medium = .Ethernet) := base.ethernet_clock ethernet stage early cap
  rw [castStage] at stage ⊢
  cases medium : base.medium with
  | Ip =>
    rw [medium] at stage on
    change (BareIpLogRel True base.linkCfg before.link ll lh ∧ before.link.now = target) ∧
      before.link.receive_limit = core.num.Usize.MAX at stage
    obtain ⟨asked, ⟨after, still, _⟩, logs⟩ := course.logged
      (Rel := fun s l => BareIpClockRel (ahead := True) base.linkCfg s ((linkConfigRfc base.linkCfg).clock ll before.last_now) l lh ∧
        s.now = before.link.now ∧ s.broadcasts_capacity = before.link.broadcasts_capacity) bareIp_logs
      ⟨BareIpClockRel.later ⟨stage.1.1, rfl⟩ (Nat.le_max_right _ _), rfl, rfl⟩
    refine ⟨_ :: asked.flatten, ⟨⟨by rw [base.linkRfc]; simpa using after.rel, still.trans (linkCallClock_ip on).symm⟩, limit.trans stage.2⟩,
      ⟨[.tick _], asked, fun _ here => .inl (List.mem_singleton.mp here), rfl, ?_⟩, (fun no => by simp_all), fun no => by simp_all⟩
    rw [base.linkRfc]
    exact logs
  | Ethernet =>
    rw [clock medium]
    rw [medium] at stage on
    by_cases ipv6 : 1280 ≤ base.mtu.val
    · rw [configuredLinkStage_ethernet ipv6] at stage ⊢
      obtain ⟨own, just, ahead, carried⟩ := stage.1.1.later_with_arp_table early cap
      obtain ⟨asked, ⟨after, spaced, _, retained, requests⟩, logs⟩ := course.logged
        (Rel := fun s l => LinkClockRel base.linkCfg s before.last_now l lh ∧ EmptySpaced s ∧
          s.broadcasts_capacity = before.link.broadcasts_capacity ∧
          (LinkArpTableHeld base.linkCfg { before.link with now := target } ll →
            LinkArpTableHeld base.linkCfg { s with now := before.last_now } l) ∧
          (LinkArpRequestsRecorded base.linkCfg { before.link with now := target } ll →
            LinkArpRequestsRecorded base.linkCfg { s with now := before.last_now } l))
        ethernet_logs ⟨ahead, stage.1.2, rfl, carried, fun initial => initial.after_time rfl just.1 ahead.choose_spec.at_target.runs⟩
      refine ⟨own.map .normal ++ asked.flatten, ⟨⟨by rw [linkCallClock_ethernet on, ← List.append_assoc]; exact after, spaced⟩,
        limit.trans stage.2⟩, ⟨own, asked, just.1, rfl, logs⟩, ?_, ?_⟩
      · intro _ held
        rw [linkCallClock_ethernet on, ← List.append_assoc]
        exact retained held
      · intro _ initial
        rw [linkCallClock_ethernet on, ← List.append_assoc]
        exact requests initial
    · rw [configuredLinkStage_disabledV6 ipv6] at stage ⊢
      obtain ⟨own, just, ahead, carried⟩ := stage.1.1.later_with_arp_table early cap
      obtain ⟨asked, ⟨after, spaced, _, retained, requests⟩, logs⟩ := course.logged
        (Rel := fun s l => DisabledV6EthClockRel base.linkCfg s before.last_now l lh ∧ EmptySpaced s ∧
          s.broadcasts_capacity = before.link.broadcasts_capacity ∧
          (LinkArpTableHeld base.linkCfg { before.link with now := target } ll →
            LinkArpTableHeld base.linkCfg { s with now := before.last_now } l) ∧
          (LinkArpRequestsRecorded base.linkCfg { before.link with now := target } ll →
            LinkArpRequestsRecorded base.linkCfg { s with now := before.last_now } l))
        disabledV6_logs ⟨ahead, stage.1.2, rfl, carried, fun initial => initial.after_time rfl just.1 ahead.at_target.choose_spec.runs⟩
      refine ⟨own.map .normal ++ asked.flatten, ⟨⟨by rw [linkCallClock_ethernet on, ← List.append_assoc]; exact after, spaced⟩,
        limit.trans stage.2⟩, ⟨own, asked, just.1, rfl, logs⟩, ?_, ?_⟩
      · intro _ held
        rw [linkCallClock_ethernet on, ← List.append_assoc]
        exact retained held
      · intro _ initial
        rw [linkCallClock_ethernet on, ← List.append_assoc]
        exact requests initial

#print axioms ConfigurationLogged.quiet
#print axioms ConfigurationLogged.settingAt
#print axioms ConfigureLinkCourse.logged
#print axioms link_configured

end StackGlue.Poll
