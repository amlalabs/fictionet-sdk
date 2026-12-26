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

/-- A setting, any call-start events before an IPv6 request, and any immediate ARP removals after broadcasts. -/
def ConfigureLinkCall.LogChunk (places time : Nat) (call : ConfigureLinkCall)
    (events : List LinkConfigEv) : Prop :=
  ∃ start setting forgot, events = start.map .normal ++ setting :: forgot ∧ call.Logs places time setting ∧
    (∀ e ∈ start, e = .tick time ∨ ∃ target act, e = .nsUnsendable time target act) ∧
    (start ≠ [] → ∃ asked, call = .request asked) ∧
    (∀ e ∈ forgot, ∃ address at_, e = .normal (.station (.forget address at_))) ∧
    (forgot ≠ [] → ∃ addresses, call = .broadcasts addresses)

theorem ConfigureLinkCall.Logs.singleton {places time : Nat} {call : ConfigureLinkCall} {setting : LinkConfigEv}
    (logs : call.Logs places time setting) : call.LogChunk places time [setting] :=
  ⟨[], setting, [], rfl, logs, by simp, by simp, by simp, by simp⟩

/-- The configuration adds `events` to `prior` at `time`, with every IPv6 request preceded by the
solicitation deferrals it needs. -/
def ConfigurationLogged {R MB : Usize} (cfg : _root_.Link.Calls.Config)
    (prior : List LinkConfigEv) (time : Nat) (before : Stack R MB) (calls : List ConfigureLinkCall)
    (events : List LinkConfigEv) : Prop :=
  ∃ own asked, OnlyTime time own ∧ events = own.map .normal ++ asked.flatten ∧
    List.Forall₂ (ConfigureLinkCall.LogChunk before.link.broadcasts_capacity.val time) calls asked ∧
    RequestsPutOff cfg time prior events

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

variable {R MB : Usize} {cfg : _root_.Link.Calls.Config} {prior : List LinkConfigEv}
  {time : Nat} {before : Stack R MB} {calls : List ConfigureLinkCall} {events : List LinkConfigEv}

/-- A configuration event is a clock event, a put-off solicitation, a removal, or the setting of an actual call. -/
theorem ConfigurationLogged.each {P : LinkConfigEv → Prop} (logged : ConfigurationLogged cfg prior time before calls events)
    (passes : ∀ own, OnlyTime time own → ∀ e ∈ own.map LinkConfigEv.normal, P e)
    (forgets : ∀ address at_, P (.normal (.station (.forget address at_))))
    (unsendable : ∀ target act, P (.normal (.nsUnsendable time target act)))
    (one : ∀ {call} {event}, call ∈ calls → call.Logs before.link.broadcasts_capacity.val time event → P event) :
    ∀ e ∈ events, P e := by
  obtain ⟨own, asked, just, rfl, logs, _⟩ := logged
  intro e here
  rcases List.mem_append.mp here with here | here
  · exact passes own just e here
  · obtain ⟨chunk, chunkMem, eventMem⟩ := List.mem_flatten.mp here
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem chunkMem
    obtain ⟨start, setting, forgot, eq, settingLogs, starts, _, removals, _⟩ := logs.get (logs.length_eq ▸ inside) inside
    change asked[i] = start.map .normal ++ setting :: forgot at eq
    rw [eq] at eventMem
    rcases List.mem_append.mp eventMem with began | rest
    · obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp began
      rcases starts ev hev with rfl | ⟨target, act, rfl⟩
      · exact passes [.tick time] (fun _ hm => .inl (List.mem_singleton.mp hm)) _ (by simp)
      · exact unsendable target act
    · rcases List.mem_cons.mp rest with rfl | removed
      · exact one (List.getElem_mem (logs.length_eq ▸ inside)) settingLogs
      · obtain ⟨_, _, rfl⟩ := removals e removed
        exact forgets _ _

/-- A configuration sets no station address, teaches no neighbour and asks for no anycast address. -/
theorem ConfigurationLogged.quiet (logged : ConfigurationLogged cfg prior time before calls events)
    (asks : ∀ {address anycast preferred valid}, .request (.Install address anycast preferred valid) ∈ calls →
      anycast = false) : ∀ e ∈ events, LinkEvQuiet e :=
  logged.each (fun own _ e here => (linkEvNormal_map_normal own e here).quiet)
    (fun address at_ => (linkEvNormal_of_normal (.station (.forget address at_))).quiet)
    (fun target act => (linkEvNormal_of_normal (.nsUnsendable time target act)).quiet)
    fun mem logs => logs.quiet fun is => asks (is ▸ mem)

/-- Everything a configuration logs is at its time. -/
theorem ConfigurationLogged.settingAt (logged : ConfigurationLogged cfg prior time before calls events) :
    ∀ e ∈ events, SettingAt time e :=
  logged.each (fun _ => onlyTime_settings) (fun address at_ => .inr (.inr (.inl ⟨address, at_, rfl⟩)))
    (fun target act => .inr (.inr (.inr ⟨target, act, rfl⟩)))
    fun _ => ConfigureLinkCall.Logs.settingAt

end Logged

/-- No call of a configuration changes how many broadcast addresses Link has room for. -/
theorem ConfigureLinkCall.keeps_places {now : U64} {link next : StackDriven.LinkState} :
    ∀ {call : ConfigureLinkCall}, call.run now link = ok next → next.broadcasts_capacity = link.broadcasts_capacity
  | .address4 _, run => congrArg (·.broadcasts_capacity) (LinkAddress4.address4_frame _ run)
  | .broadcasts _, run => congrArg (·.broadcasts_capacity) (LinkLayerTop.set_ipv4_broadcasts_frame run)
  | .request _, run => request6_keeps_broadcasts_capacity run

private theorem requestsPutOff_append {c₀ : _root_.Link.Calls.Config} {t : Nat} {l a b : List LinkConfigEv}
    (ha : RequestsPutOff c₀ t l a) (hb : RequestsPutOff c₀ t (l ++ a) b) :
    RequestsPutOff c₀ t l (a ++ b) := by
  intro first at_ rq own rep rest heq
  rcases List.append_eq_append_iff.mp heq with ⟨k, rfl, hkb⟩ | ⟨k, hfk, hk⟩
  · obtain ⟨earlier, start, rfl, hputs⟩ := hb k at_ rq own rep rest hkb
    exact ⟨a ++ earlier, start, by rw [List.append_assoc], fun cs hrun hdis =>
      hputs cs (by rw [List.append_assoc]; exact hrun) hdis⟩
  · cases k with
    | nil =>
      simp at hfk hk
      obtain ⟨earlier, start, rfl, hputs⟩ := hb [] at_ rq own rep rest hk.symm
      exact ⟨a ++ earlier, start, by rw [hfk, List.append_assoc], fun cs hrun hdis =>
        hputs cs (by rw [List.append_assoc]; exact hrun) hdis⟩
    | cons x xs =>
      have hx : x = .directRequest6 at_ rq own rep ∧ xs ++ b = rest := by simpa using hk
      obtain ⟨rfl, _⟩ := hx
      exact ha first at_ rq own rep xs hfk

private theorem requestsPutOff_single {cfg : _root_.Link.Calls.Config} {time : Nat}
    {prior : List LinkConfigEv} {start : List _root_.Link.Calls.Ev} {setting : LinkConfigEv}
    (puts : ∀ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit cfg) (LinkConfigStep cfg) prior cs →
      cs.state.nd.ipv6Disabled = false → LinkLayerProgress.PutsOff time cs.state.nd start) :
    RequestsPutOff cfg time prior (start.map .normal ++ [setting]) := by
  intro first at_ request own reports rest eq
  have beforeRequest : first = start.map LinkConfigEv.normal := by
    rcases List.append_eq_append_iff.mp eq with ⟨extra, rfl, suffix⟩ | ⟨extra, pre, suffix⟩
    · cases extra with
      | nil => exact List.append_nil _
      | cons _ _ => simp at suffix
    · cases extra with
      | nil => simpa using pre.symm
      | cons event extra =>
        have same : event = .directRequest6 at_ request own reports :=
          (List.cons.inj (by simpa using suffix)).1
        have member : event ∈ start.map LinkConfigEv.normal :=
          pre ▸ List.mem_append_right _ List.mem_cons_self
        obtain ⟨_, _, recorded⟩ := List.mem_map.mp member
        rw [same] at recorded
        cases recorded
  exact ⟨[], start, by simpa using beforeRequest, fun cs run enabled =>
    puts cs (by simpa using run) enabled⟩

private theorem startEvents_arp_eq {c₀ : _root_.Link.Calls.Config} {t : Nat} {start_ev : List _root_.Link.Calls.Ev}
    {cs₀ cs₁ : LinkConfigState}
    (mem_ok : ∀ e ∈ start_ev, e = .tick t ∨ ∃ target act, e = .nsUnsendable t target act)
    (runs : Machines.Rfc.Runs (fun x => x = cs₀) (LinkConfigStep c₀) (start_ev.map .normal) cs₁) :
    cs₁.state.arp.table = cs₀.state.arp.table ∧ cs₁.state.arp.asked = cs₀.state.arp.asked := by
  induction start_ev using List.reverseRecOn generalizing cs₁ with
  | nil =>
    rw [List.map_nil] at runs
    generalize hl : ([] : List LinkConfigEv) = l0 at runs
    cases runs with
    | nil h => subst h; exact ⟨rfl, rfl⟩
    | snoc _ _ => simp at hl
  | append_singleton pre e ih =>
    rw [List.map_append, List.map_singleton] at runs
    obtain ⟨cs_m, hpre, hlast⟩ := LinkLayerProgress.runs_split_append runs
    have hst : LinkConfigStep c₀ cs_m (.normal e) cs₁ := by
      generalize hl : ([LinkConfigEv.normal e] : List LinkConfigEv) = l0 at hlast
      cases hlast with
      | nil _ => simp at hl
      | @snoc log_l q_a _ ev_l run_z took =>
        have hnil : log_l = [] ∧ ev_l = LinkConfigEv.normal e := by
          cases log_l with
          | nil => exact ⟨rfl, by simpa using hl.symm⟩
          | cons x xs => simp at hl
        obtain ⟨rfl, rfl⟩ := hnil
        have hqa : q_a = cs_m := by
          generalize hz : ([] : List LinkConfigEv) = l1 at run_z
          cases run_z with
          | nil h => exact h
          | snoc _ _ => simp at hz
        exact hqa ▸ took
    obtain ⟨ht, ha⟩ := ih (fun x hx => mem_ok x (List.mem_append_left _ hx)) hpre
    rcases mem_ok e (by simp) with rfl | ⟨_, _, rfl⟩
    · obtain ⟨⟨_, _, _, state⟩, _⟩ := hst
      exact ⟨by rw [state]; exact ht, by rw [state]; exact ha⟩
    · obtain ⟨_, hstep⟩ := LinkStep.nsUnsendable_iff.mp hst.1
      have state : cs₁.state = _ := hstep.next
      exact ⟨by rw [state]; exact ht, by rw [state]; exact ha⟩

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
  {link : StackDriven.LinkState} {ll events : List LinkConfigEv}

private theorem ethernet_logs {Origin Requests : Prop} (call : ConfigureLinkCall)
    (rel : LinkClockRel c₀ link now (ll ++ events) lh ∧ link.broadcasts_capacity = places ∧
      RequestsPutOff c₀ now.val ll events ∧
      (Origin → LinkArpTableHeld c₀ { link with now := now } (ll ++ events)) ∧
      (Requests → LinkArpRequestsRecorded c₀ { link with now := now } (ll ++ events))) :
    ∃ next event, call.run now link = ok next ∧
      (LinkClockRel c₀ next now (ll ++ (events ++ event)) lh ∧ next.broadcasts_capacity = places ∧
        RequestsPutOff c₀ now.val ll (events ++ event) ∧
        (Origin → LinkArpTableHeld c₀ { next with now := now } (ll ++ (events ++ event))) ∧
        (Requests → LinkArpRequestsRecorded c₀ { next with now := now } (ll ++ (events ++ event)))) ∧
      call.LogChunk places.val now.val event := by
  obtain ⟨rel, rfl, putOff, held, requests⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, _, after⟩ := rel.address4_step request
    have rows := congrArg (·.neighbours) (LinkAddress4.address4_frame Mem native)
    refine ⟨next, _, native, ⟨by simpa [List.append_assoc] using after,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native,
      requestsPutOff_append putOff (requestsPutOff_of_no_request6 (by simp)),
      (fun origin => by simpa [List.append_assoc] using (held origin).after_address4 rows rfl after.choose_spec.at_target.runs),
      fun prior => by simpa [List.append_assoc] using (requests prior).after_address4 rows after.choose_spec.at_target.runs⟩,
      ConfigureLinkCall.Logs.singleton rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, forgot, native, _, after, removal, keeps, keepsRequests⟩ :=
      rel.set_ipv4_broadcasts_with_forget addresses
    let setting := LinkConfigEv.directSetIpv4Broadcasts
      ((addresses.val.take (min link.broadcasts_capacity.val 4)).map bytes4)
    have noReq : RequestsPutOff c₀ now.val (ll ++ events) (setting :: forgot.map .normal) :=
      requestsPutOff_of_no_request6 fun _ _ _ _ hm => by
        rcases List.mem_cons.mp hm with h | h
        · cases h
        · obtain ⟨_, _, h'⟩ := List.mem_map.mp h; cases h'
    refine ⟨next, _ :: forgot.map .normal, native, ⟨?_,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native,
      requestsPutOff_append putOff noReq, ?_, ?_⟩, [], _, _, rfl, rfl, by simp, by simp, ?_,
      fun _ => ⟨addresses, rfl⟩⟩
    · simpa only [List.append_assoc, List.singleton_append] using after
    · intro _
      simpa only [List.append_assoc, List.singleton_append] using keeps
    · intro prior
      simpa only [List.append_assoc, List.singleton_append] using keepsRequests (requests prior)
    · intro e he
      obtain ⟨removed, mem, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, rfl⟩ := removal removed mem
      exact ⟨_, _, rfl⟩
  | request request =>
    obtain ⟨next, own, reports, cs0, native, _, body0, after⟩ := rel.request6_at request
    have rows := request6_keeps_arp_rows native
    let stEv := LinkLayerProgress.startEvents cs0.state.nd now.val
    let ev := stEv.map LinkConfigEv.normal ++ [.directRequest6 now.val (readAddressRequest request) own reports]
    have hmem : ∀ e ∈ stEv, e = .tick now.val ∨ ∃ target act, e = .nsUnsendable now.val target act :=
      fun e he => LinkLayerProgress.mem_startEvents he
    have hstepPut : RequestsPutOff c₀ now.val (ll ++ events) ev :=
      requestsPutOff_single fun cs hrun _ waits pending member => by
        obtain ⟨_, agree⟩ := linkConfigRuns_agree body0.at_target.runs hrun
        have waiting : cs0.state.nd.AwaitsTest := by
          unfold _root_.Link.Calls.NdState.AwaitsTest _root_.Link.Calls.NdState.assigned
            _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test at waits ⊢
          rwa [agree.own_eq]
        exact LinkLayerProgress.putsOff_startEvents waiting pending (agree.owedNs_perm.mem_iff.mpr member)
    have hruns_after := after.choose_spec.at_target.runs
    obtain ⟨cs_mid, hrun_mid, hrun_req⟩ := LinkLayerProgress.runs_split_append hruns_after
    obtain ⟨cs_b, hrun_b, hrun_st⟩ := LinkLayerProgress.runs_split_append hrun_mid
    obtain ⟨ht_st, ha_st⟩ := startEvents_arp_eq hmem hrun_st
    have harp_req : after.choose.state.arp.table = cs_mid.state.arp.table ∧
        after.choose.state.arp.asked = cs_mid.state.arp.asked := by
      generalize hl : ([LinkConfigEv.directRequest6 now.val (readAddressRequest request) own reports] : List LinkConfigEv) = l0 at hrun_req
      cases hrun_req with
      | nil _ => simp at hl
      | @snoc log_l q_a _ ev_l run_z took =>
        have hnil : log_l = [] ∧ ev_l = LinkConfigEv.directRequest6 now.val (readAddressRequest request) own reports := by
          cases log_l with
          | nil => exact ⟨rfl, by simpa using hl.symm⟩
          | cons _ _ => simp at hl
        obtain ⟨rfl, rfl⟩ := hnil
        have hqa : q_a = cs_mid := by
          generalize hz : ([] : List LinkConfigEv) = l1 at run_z
          cases run_z with
          | nil h => exact h
          | snoc _ _ => simp at hz
        subst hqa
        obtain ⟨_, _, _, branches⟩ := took.1
        rcases branches with ⟨_, _, _, ret⟩ | ⟨_, _, _, _, _, ret⟩ <;> rw [ret] <;> exact ⟨rfl, rfl⟩
    have htable : Origin → LinkArpTableHeld c₀ { next with now := now } (ll ++ (events ++ ev)) := fun origin => by
      refine ⟨after.choose, by simpa [ev, List.append_assoc] using hruns_after, fun entry member => ?_⟩
      have h0 : entry ∈ cs_b.state.arp.table := by rw [← ht_st, ← harp_req.1]; exact member
      simpa only [ArpEntryHasRow, rows] using (held origin).read hrun_b entry h0
    have hreqs : Requests → LinkArpRequestsRecorded c₀ { next with now := now } (ll ++ (events ++ ev)) := fun prior => by
      refine ⟨after.choose, by simpa [ev, List.append_assoc] using hruns_after, fun row member at_ asked => ?_⟩
      rw [harp_req.2, ha_st]
      exact (requests prior).read hrun_b row (by simpa only [rows] using member) at_ asked
    exact ⟨next, ev, native, ⟨by simpa [ev, List.append_assoc] using after,
      ConfigureLinkCall.keeps_places (now := now) (call := .request request) native,
      requestsPutOff_append putOff hstepPut, htable, hreqs⟩,
      stEv, _, [], rfl, ⟨own, reports, rfl⟩, hmem, fun _ => ⟨request, rfl⟩, by simp, by simp⟩

private theorem disabledV6_logs {Origin Requests : Prop} (call : ConfigureLinkCall)
    (rel : DisabledV6EthClockRel c₀ link now (ll ++ events) lh ∧ link.broadcasts_capacity = places ∧
      RequestsPutOff c₀ now.val ll events ∧
      (Origin → LinkArpTableHeld c₀ { link with now := now } (ll ++ events)) ∧
      (Requests → LinkArpRequestsRecorded c₀ { link with now := now } (ll ++ events))) :
    ∃ next event, call.run now link = ok next ∧
      (DisabledV6EthClockRel c₀ next now (ll ++ (events ++ event)) lh ∧ next.broadcasts_capacity = places ∧
        RequestsPutOff c₀ now.val ll (events ++ event) ∧
        (Origin → LinkArpTableHeld c₀ { next with now := now } (ll ++ (events ++ event))) ∧
        (Requests → LinkArpRequestsRecorded c₀ { next with now := now } (ll ++ (events ++ event)))) ∧
      call.LogChunk places.val now.val event := by
  obtain ⟨rel, rfl, putOff, held, requests⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, after, _⟩ := rel.address4_step request
    have rows := congrArg (·.neighbours) (LinkAddress4.address4_frame Mem native)
    exact ⟨next, _, native, ⟨by simpa [List.append_assoc] using after,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native,
      requestsPutOff_append putOff (requestsPutOff_of_no_request6 (by simp)),
      (fun origin => by simpa [List.append_assoc] using (held origin).after_address4 rows rfl after.at_target.choose_spec.runs),
      fun prior => by simpa [List.append_assoc] using (requests prior).after_address4 rows after.at_target.choose_spec.runs⟩,
      ConfigureLinkCall.Logs.singleton rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, forgot, native, _, after, removal, keeps, keepsRequests⟩ :=
      rel.set_ipv4_broadcasts_with_forget addresses
    let setting := LinkConfigEv.directSetIpv4Broadcasts
      ((addresses.val.take (min link.broadcasts_capacity.val 4)).map bytes4)
    have noReq : RequestsPutOff c₀ now.val (ll ++ events) (setting :: forgot.map .normal) :=
      requestsPutOff_of_no_request6 fun _ _ _ _ hm => by
        rcases List.mem_cons.mp hm with h | h
        · cases h
        · obtain ⟨_, _, h'⟩ := List.mem_map.mp h; cases h'
    refine ⟨next, _ :: forgot.map .normal, native, ⟨?_,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native,
      requestsPutOff_append putOff noReq, ?_, ?_⟩, [], _, _, rfl, rfl, by simp, by simp, ?_,
      fun _ => ⟨addresses, rfl⟩⟩
    · simpa only [List.append_assoc, List.singleton_append] using after
    · intro _
      simpa only [List.append_assoc, List.singleton_append] using keeps
    · intro prior
      simpa only [List.append_assoc, List.singleton_append] using keepsRequests (requests prior)
    · intro e he
      obtain ⟨removed, mem, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, rfl⟩ := removal removed mem
      exact ⟨_, _, rfl⟩
  | request request =>
    have after := rel.request6_step now request
    have hstepPut : RequestsPutOff c₀ now.val (ll ++ events)
        [.directRequest6 now.val (readAddressRequest request) [] []] :=
      requestsPutOff_single (start := []) fun cs hrun enabled => by
        obtain ⟨_, body⟩ := rel.at_target
        obtain ⟨_, agree⟩ := linkConfigRuns_agree body.runs hrun
        rw [← agree.ipv6Disabled_eq, body.inv.q_ipv6_disabled] at enabled
        cases enabled
    exact ⟨link, _, rel.request6_run now request, ⟨by simpa [List.append_assoc] using after, rfl,
      requestsPutOff_append putOff hstepPut,
      (fun origin => by simpa [List.append_assoc] using (held origin).after_request6 rfl rfl after.at_target.choose_spec.runs),
      fun prior => by simpa [List.append_assoc] using (requests prior).after_request6 rfl after.at_target.choose_spec.runs⟩,
      ConfigureLinkCall.Logs.singleton ⟨[], [], rfl⟩⟩

private theorem bareIp_logs {time : Nat} {clock : U64} (call : ConfigureLinkCall)
    (rel : BareIpClockRel (ahead := True) c₀ link time (ll ++ events) lh ∧ link.now = clock ∧ link.broadcasts_capacity = places ∧
      RequestsPutOff c₀ time ll events) :
    ∃ next event, call.run now link = ok next ∧
      (BareIpClockRel (ahead := True) c₀ next time (ll ++ (events ++ event)) lh ∧ next.now = clock ∧ next.broadcasts_capacity = places ∧
        RequestsPutOff c₀ time ll (events ++ event)) ∧
      call.LogChunk places.val time event := by
  obtain ⟨rel, rfl, rfl, putOff⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, after, still⟩ := rel.address4_step request
    exact ⟨next, _, native, ⟨by simpa [List.append_assoc] using after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native,
      requestsPutOff_append putOff (requestsPutOff_of_no_request6 (by simp))⟩, ConfigureLinkCall.Logs.singleton rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, native, after, still⟩ := rel.set_ipv4_broadcasts_step addresses
    exact ⟨next, _, native, ⟨by simpa [List.append_assoc] using after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native,
      requestsPutOff_append putOff (requestsPutOff_of_no_request6 (by simp))⟩, ConfigureLinkCall.Logs.singleton rfl⟩
  | request request =>
    obtain ⟨next, own, reports, native, after, still⟩ := rel.request6_step now request
    have hstepPut : RequestsPutOff c₀ time (ll ++ events)
        [.directRequest6 time (readAddressRequest request) own reports] :=
      requestsPutOff_single (start := []) fun cs hrun _ _ pending member => by
        obtain ⟨_, body⟩ := rel.rel
        obtain ⟨_, agree⟩ := linkConfigRuns_agree body.runs hrun
        rw [← agree.owedNs_perm.mem_iff, body.inv.nd_owedNs_nil] at member
        cases member
    exact ⟨next, _, native, ⟨by simpa [List.append_assoc] using after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .request request) native,
      requestsPutOff_append putOff hstepPut⟩, ConfigureLinkCall.Logs.singleton ⟨own, reports, rfl⟩⟩

end One

/-- The Link calls of a configuration move Link's log by the events they log, on any medium. -/
theorem link_configured {p : PublicProfile} {base : PublicBase p} {before out : Stack p.R p.MB} {target : U64}
    {ll : List LinkConfigEv} {lh : List PollLinkEv} {steps : List (ConfigureLinkCall × StackDriven.LinkState)}
    (stage : base.linkClock.Stage before.link target ll lh) (on : before.link.medium = base.medium)
    (early : target.val ≤ before.last_now.val) (cap : before.last_now.val < U64.max)
    (course : ConfigureLinkCourse before.last_now before.link steps out.link) :
    ∃ events, base.linkClock.Stage out.link (linkCallClock before) (ll ++ events) lh ∧
      ConfigurationLogged base.linkCfg ll (base.link.r₁.clock ll before.last_now)
        before (steps.map Prod.fst) events ∧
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
    obtain ⟨asked, ⟨after, still, _, putOff⟩, logs⟩ := course.logged
      (Rel := fun s ev => BareIpClockRel (ahead := True) base.linkCfg s ((linkConfigRfc base.linkCfg).clock ll before.last_now) (ll ++ ev) lh ∧
        s.now = before.link.now ∧ s.broadcasts_capacity = before.link.broadcasts_capacity ∧
        RequestsPutOff base.linkCfg ((linkConfigRfc base.linkCfg).clock ll before.last_now) ll ev)
      (events := [.normal (.tick ((linkConfigRfc base.linkCfg).clock ll before.last_now))])
      bareIp_logs
      ⟨BareIpClockRel.later ⟨stage.1.1, rfl⟩ (Nat.le_max_right _ _), rfl, rfl,
        requestsPutOff_of_no_request6 (by simp)⟩
    refine ⟨_ :: asked.flatten, ⟨⟨by rw [base.linkRfc]; simpa using after.rel, still.trans (linkCallClock_ip on).symm⟩, limit.trans stage.2⟩,
      ⟨[.tick _], asked, fun _ here => .inl (List.mem_singleton.mp here), rfl, ?_,
        by rw [base.linkRfc]; simpa using putOff⟩, (fun no => by simp_all), fun no => by simp_all⟩
    rw [base.linkRfc]
    exact logs
  | Ethernet =>
    rw [clock medium]
    rw [medium] at stage on
    by_cases ipv6 : 1280 ≤ base.mtu.val
    · rw [configuredLinkStage_ethernet ipv6] at stage ⊢
      obtain ⟨own, just, ahead, carried⟩ := stage.1.later_with_arp_table early cap
      obtain ⟨asked, ⟨after, _, putOff, retained, requests⟩, logs⟩ := course.logged
        (Rel := fun s ev => LinkClockRel base.linkCfg s before.last_now (ll ++ ev) lh ∧
          s.broadcasts_capacity = before.link.broadcasts_capacity ∧
          RequestsPutOff base.linkCfg before.last_now.val ll ev ∧
          (LinkArpTableHeld base.linkCfg { before.link with now := target } ll →
            LinkArpTableHeld base.linkCfg { s with now := before.last_now } (ll ++ ev)) ∧
          (LinkArpRequestsRecorded base.linkCfg { before.link with now := target } ll →
            LinkArpRequestsRecorded base.linkCfg { s with now := before.last_now } (ll ++ ev)))
        (events := own.map .normal)
        ethernet_logs ⟨ahead, rfl,
          requestsPutOff_of_no_request6 (fun _ _ _ _ hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h),
          carried, fun initial => initial.after_time rfl just.1 ahead.choose_spec.at_target.runs⟩
      refine ⟨own.map .normal ++ asked.flatten, ⟨by rw [linkCallClock_ethernet on]; exact after,
        limit.trans stage.2⟩, ⟨own, asked, just.1, rfl, logs, putOff⟩, ?_, ?_⟩
      · intro _ held
        rw [linkCallClock_ethernet on]
        exact retained held
      · intro _ initial
        rw [linkCallClock_ethernet on]
        exact requests initial
    · rw [configuredLinkStage_disabledV6 ipv6] at stage ⊢
      obtain ⟨own, just, ahead, carried⟩ := stage.1.later_with_arp_table early cap
      obtain ⟨asked, ⟨after, _, putOff, retained, requests⟩, logs⟩ := course.logged
        (Rel := fun s ev => DisabledV6EthClockRel base.linkCfg s before.last_now (ll ++ ev) lh ∧
          s.broadcasts_capacity = before.link.broadcasts_capacity ∧
          RequestsPutOff base.linkCfg before.last_now.val ll ev ∧
          (LinkArpTableHeld base.linkCfg { before.link with now := target } ll →
            LinkArpTableHeld base.linkCfg { s with now := before.last_now } (ll ++ ev)) ∧
          (LinkArpRequestsRecorded base.linkCfg { before.link with now := target } ll →
            LinkArpRequestsRecorded base.linkCfg { s with now := before.last_now } (ll ++ ev)))
        (events := own.map .normal)
        disabledV6_logs ⟨ahead, rfl,
          requestsPutOff_of_no_request6 (fun _ _ _ _ hm => by obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h),
          carried, fun initial => initial.after_time rfl just.1 ahead.at_target.choose_spec.runs⟩
      refine ⟨own.map .normal ++ asked.flatten, ⟨by rw [linkCallClock_ethernet on]; exact after,
        limit.trans stage.2⟩, ⟨own, asked, just.1, rfl, logs, putOff⟩, ?_, ?_⟩
      · intro _ held
        rw [linkCallClock_ethernet on]
        exact retained held
      · intro _ initial
        rw [linkCallClock_ethernet on]
        exact requests initial

#print axioms ConfigurationLogged.quiet
#print axioms ConfigurationLogged.settingAt
#print axioms ConfigureLinkCourse.logged
#print axioms link_configured

end StackGlue.Poll
