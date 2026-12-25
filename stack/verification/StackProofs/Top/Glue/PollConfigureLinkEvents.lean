import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollLinkCallClock
import StackProofs.Top.Glue.PollLinkSettingsStamped
import LinkLayer.Top.Form.BareIp.ClockRel

/-! # What the Link calls of one configuration add to Link's log

Each call adds one event, which holds its argument. Time passes first, to the stack's clock, by events of Link's
own form. On bare IP Link's own clock stays behind.

NOT FIXED: which entries of the ARP table are dropped as time passes, and what Link's rules say an IPv6 request
leaves (`own`, `reports`). -/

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

/-- `events` are what the calls `calls` of a configuration add to Link's log, at `time`. -/
def ConfigurationLogged {R MB : Usize} (time : Nat) (before : Stack R MB) (calls : List ConfigureLinkCall)
    (events : List LinkConfigEv) : Prop :=
  ∃ own asked, OnlyTime time own ∧ events = own.map .normal ++ asked ∧
    List.Forall₂ (ConfigureLinkCall.Logs before.link.broadcasts_capacity.val time) calls asked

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

/-- What holds of the events that pass time and of the event of each call holds of all. -/
theorem ConfigurationLogged.each {P : LinkConfigEv → Prop} (logged : ConfigurationLogged time before calls events)
    (passes : ∀ own, OnlyTime time own → ∀ e ∈ own.map LinkConfigEv.normal, P e)
    (one : ∀ {call} {event}, call ∈ calls → call.Logs before.link.broadcasts_capacity.val time event → P event) :
    ∀ e ∈ events, P e := by
  obtain ⟨own, asked, just, rfl, logs⟩ := logged
  intro e here
  rcases List.mem_append.mp here with here | here
  · exact passes own just e here
  · obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem here
    exact one (List.getElem_mem (logs.length_eq ▸ inside)) (logs.get (logs.length_eq ▸ inside) inside)

/-- A configuration sets no station address, teaches no neighbour and asks for no anycast address. -/
theorem ConfigurationLogged.quiet (logged : ConfigurationLogged time before calls events)
    (asks : ∀ {address anycast preferred valid}, .request (.Install address anycast preferred valid) ∈ calls →
      anycast = false) : ∀ e ∈ events, LinkEvQuiet e :=
  logged.each (fun own _ e here => (linkEvNormal_map_normal own e here).quiet)
    fun mem logs => logs.quiet fun is => asks (is ▸ mem)

/-- Everything a configuration logs is at its time. -/
theorem ConfigurationLogged.settingAt (logged : ConfigurationLogged time before calls events) :
    ∀ e ∈ events, SettingAt time e :=
  logged.each (fun _ => onlyTime_settings) fun _ => ConfigureLinkCall.Logs.settingAt

end Logged

/-- No call of a configuration changes how many broadcast addresses Link has room for. -/
theorem ConfigureLinkCall.keeps_places {now : U64} {link next : StackDriven.LinkState} :
    ∀ {call : ConfigureLinkCall}, call.run now link = ok next → next.broadcasts_capacity = link.broadcasts_capacity
  | .address4 _, run => (link_address4_native_frame run).1 .broadcastsCapacity (by decide)
  | .broadcasts _, run => (link_set_ipv4_broadcasts_keeps_parts run).1 .broadcastsCapacity (by decide)
  | .request _, run => request6_keeps_broadcasts_capacity run

/-- A relation that follows each call by one event follows the whole course. -/
theorem ConfigureLinkCourse.logged {now : U64} {places time : Nat} {Rel : StackDriven.LinkState → List LinkConfigEv → Prop}
    (one : ∀ {link events} (call : ConfigureLinkCall), Rel link events → ∃ next event, call.run now link = ok next ∧
      Rel next (events ++ [event]) ∧ call.Logs places time event)
    {link out : StackDriven.LinkState} {steps : List (ConfigureLinkCall × StackDriven.LinkState)}
    (course : ConfigureLinkCourse now link steps out) {events : List LinkConfigEv} (rel : Rel link events) :
    ∃ asked, Rel out (events ++ asked) ∧
      List.Forall₂ (ConfigureLinkCall.Logs places time) (steps.map Prod.fst) asked := by
  induction course generalizing events with
  | done _ => exact ⟨[], by simpa using rel, .nil⟩
  | call run _ ih =>
    obtain ⟨_, event, again, rel, logs⟩ := one _ rel
    cases Library.ok_inj (run.symm.trans again)
    obtain ⟨asked, rel, all⟩ := ih rel
    exact ⟨event :: asked, by simpa using rel, .cons logs all⟩

section One

variable {c₀ : _root_.Link.Calls.Config} {lh : LinkCrossed} {now : U64} {places : Usize}
  {link : StackDriven.LinkState} {events : List LinkConfigEv}

/-- `discovery.Link.request` at the clock of the relation: one event, and Link's own clock stays. -/
private theorem ethernet_request_at {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {now : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s now l h) (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports, discovery.Link.request LinkLayerState.Mem s now rq = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' now (l ++ [.directRequest6 now.val (readAddressRequest rq) own' reports]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s_t', own', reports, hrun_t, cs', body'⟩ := LinkConfigRel.request6_step ⟨cs, body.at_target⟩ rq
  obtain ⟨s', hrun, rfl⟩ := (link_request6_with_now s now now rq s_t'
    body.at_target.inv.own_len_le body.at_target.inv.owed_start_lt body.at_target.inv.owed_len_le).mp hrun_t
  have hnow : s'.now = s.now := (request6_keeps hrun).1.2.1
  exact ⟨s', own', reports, hrun, hnow, cs', ⟨hnow.symm ▸ body.clock_le, body'⟩⟩

private theorem ethernet_logs (call : ConfigureLinkCall)
    (rel : LinkClockRel c₀ link now events lh ∧ EmptySpaced link ∧ link.broadcasts_capacity = places) :
    ∃ next event, call.run now link = ok next ∧
      (LinkClockRel c₀ next now (events ++ [event]) lh ∧ EmptySpaced next ∧ next.broadcasts_capacity = places) ∧
      call.Logs places.val now.val event := by
  obtain ⟨rel, spaced, rfl⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, _, after⟩ := rel.address4_step request
    exact ⟨next, _, native, ⟨after, spaced.address4 native,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native⟩, rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, native, _, after⟩ := rel.set_ipv4_broadcasts_step (fun _ => spaced) addresses
    exact ⟨next, _, native, ⟨after, spaced.set_ipv4_broadcasts native,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native⟩, rfl⟩
  | request request =>
    obtain ⟨next, own, reports, native, _, after⟩ := ethernet_request_at rel request
    exact ⟨next, _, native, ⟨after, spaced.request native,
      ConfigureLinkCall.keeps_places (now := now) (call := .request request) native⟩, own, reports, rfl⟩

private theorem disabledV6_logs (call : ConfigureLinkCall)
    (rel : DisabledV6EthClockRel c₀ link now events lh ∧ EmptySpaced link ∧ link.broadcasts_capacity = places) :
    ∃ next event, call.run now link = ok next ∧
      (DisabledV6EthClockRel c₀ next now (events ++ [event]) lh ∧ EmptySpaced next ∧ next.broadcasts_capacity = places) ∧
      call.Logs places.val now.val event := by
  obtain ⟨rel, spaced, rfl⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, after, _⟩ := rel.address4_step request
    exact ⟨next, _, native, ⟨after, spaced.address4 native,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native⟩, rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, native, after, _⟩ := rel.set_ipv4_broadcasts_step (fun _ => spaced) addresses
    exact ⟨next, _, native, ⟨after, spaced.set_ipv4_broadcasts native,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native⟩, rfl⟩
  | request request =>
    exact ⟨link, _, rel.request6_run now request, ⟨rel.request6_step now request, spaced, rfl⟩, [], [], rfl⟩

private theorem bareIp_logs {time : Nat} {clock : U64} (call : ConfigureLinkCall)
    (rel : BareIpClockRel (ahead := True) c₀ link time events lh ∧ link.now = clock ∧ link.broadcasts_capacity = places) :
    ∃ next event, call.run now link = ok next ∧
      (BareIpClockRel (ahead := True) c₀ next time (events ++ [event]) lh ∧ next.now = clock ∧ next.broadcasts_capacity = places) ∧
      call.Logs places.val time event := by
  obtain ⟨rel, rfl, rfl⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, after, still⟩ := rel.address4_step request
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native⟩, rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, native, after, still⟩ := rel.set_ipv4_broadcasts_step addresses
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native⟩, rfl⟩
  | request request =>
    obtain ⟨next, own, reports, native, after, still⟩ := rel.request6_step now request
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .request request) native⟩, own, reports, rfl⟩

end One

/-- The Link calls of a configuration move Link's log by the events they log, on any medium. -/
theorem link_configured {p : PublicProfile} {base : PublicBase p} {before out : Stack p.R p.MB} {target : U64}
    {ll : List LinkConfigEv} {lh : List PollLinkEv} {steps : List (ConfigureLinkCall × StackDriven.LinkState)}
    (stage : base.linkClock.Stage before.link target ll lh) (on : before.link.medium = base.medium)
    (early : target.val ≤ before.last_now.val) (cap : before.last_now.val < U64.max)
    (course : ConfigureLinkCourse before.last_now before.link steps out.link) :
    ∃ events, base.linkClock.Stage out.link (linkCallClock before) (ll ++ events) lh ∧
      ConfigurationLogged (base.link.r₁.clock ll before.last_now) before (steps.map Prod.fst) events := by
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
    refine ⟨_ :: asked, ⟨⟨by rw [base.linkRfc]; simpa using after.rel, still.trans (linkCallClock_ip on).symm⟩, limit.trans stage.2⟩,
      [.tick _], asked, fun _ here => .inl (List.mem_singleton.mp here), rfl, ?_⟩
    rw [base.linkRfc]
    exact logs
  | Ethernet =>
    rw [clock medium]
    rw [medium] at stage on
    by_cases ipv6 : 1280 ≤ base.mtu.val
    · rw [configuredLinkStage_ethernet ipv6] at stage ⊢
      obtain ⟨own, just, ahead⟩ := stage.1.1.later early
      obtain ⟨asked, ⟨after, spaced, _⟩, logs⟩ := course.logged
        (Rel := fun s l => LinkClockRel base.linkCfg s before.last_now l lh ∧ EmptySpaced s ∧
          s.broadcasts_capacity = before.link.broadcasts_capacity) ethernet_logs ⟨ahead, stage.1.2, rfl⟩
      exact ⟨own.map .normal ++ asked, ⟨⟨by rw [linkCallClock_ethernet on, ← List.append_assoc]; exact after, spaced⟩,
        limit.trans stage.2⟩, own, asked, just.1, rfl, logs⟩
    · rw [configuredLinkStage_disabledV6 ipv6] at stage ⊢
      obtain ⟨own, just, ahead⟩ := stage.1.1.later early cap
      obtain ⟨asked, ⟨after, spaced, _⟩, logs⟩ := course.logged
        (Rel := fun s l => DisabledV6EthClockRel base.linkCfg s before.last_now l lh ∧ EmptySpaced s ∧
          s.broadcasts_capacity = before.link.broadcasts_capacity) disabledV6_logs ⟨ahead, stage.1.2, rfl⟩
      exact ⟨own.map .normal ++ asked, ⟨⟨by rw [linkCallClock_ethernet on, ← List.append_assoc]; exact after, spaced⟩,
        limit.trans stage.2⟩, own, asked, just.1, rfl, logs⟩

#print axioms ConfigurationLogged.quiet
#print axioms ConfigurationLogged.settingAt
#print axioms ConfigureLinkCourse.logged
#print axioms link_configured

end StackGlue.Poll
