import LinkLayer.Top.Form.Replies
import LinkLayer.Top.OwnBefore
import StackProofs.Top.Accept.Hop6
import StackProofs.Top.Accept.HopRefused6
import StackProofs.Top.Accept.InForceCalls
import StackProofs.Top.Accept.QuietSends
import StackProofs.Top.Accept.RefusedOwn
import StackProofs.Top.Accept.RefusedSource
import StackProofs.Top.Accept.SourceAssigned

/-! # Every call keeps the cause of a segment lost below

Only a poll sends (`PublicCall.Saw.onlyAborts`). Link refuses a hop for a local network error while it holds it back after
a failed lookup, and when it has no address of the family; but then IP has none, and asks nothing for TCP
(`asked_with_address`, `asked_with_address6`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open _root_.Link.Calls (SendRefusable)
open LinkLayerForm IpLayerTop StackAcceptJoin StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-! ## Link -/

section Link

variable {c : _root_.Link.Calls.Config} {past later : List LinkConfigEv} {own : _root_.Link.Calls.Ev}
  {cs : LinkConfigState} {hop : List UInt8}

/-- An address that Link has after events that install none it had before them. -/
private theorem had_address {q : LinkConfigState}
    (ran : Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) past q)
    (runs : Machines.Rfc.Runs (· = q) (LinkConfigStep c) later cs) (setters : BySetters later)
    (normal : ∀ e ∈ later, LinkEvNormal e) : ∀ x ∈ cs.state.addrs4, x ∈ q.state.addrs4 := by
  induction runs with
  | nil same => subst same; exact fun _ => id
  | @snoc log mid _ e prior step ih =>
    intro x has
    obtain ⟨ev, rfl⟩ := normal e (by simp)
    have plain := setters ev (by simp)
    have held := linkConfigRuns_repliesHeld (LinkLayerProgress.runs_append ran prior)
    have adds := (linkConfigStep_repliesHeld held step).2 x has
    refine ih (fun ev there => setters ev (List.mem_append_left _ there))
      (fun e there => normal e (List.mem_append_left _ there)) x (adds.resolve_right ?_)
    rintro (is | is)
    · rw [LinkConfigEv.normal.inj is] at plain; exact nomatch (show true = false from plain)
    · cases is

/-- What Link itself refuses, by its rule. -/
private theorem refusable {q q' : LinkConfigState} (step : LinkConfigStep c q (.normal own) q') {bytes : Nat}
    {why : StackBoundary.SendRefusal} (asked : .sendRequest hop bytes ∈ (linkConfigRfc c).above (.normal own))
    (told : .sendRefused why ∈ (linkConfigRfc c).up (.normal own))
    (device : ∀ why, .deviceRefused why ∉ (linkConfigRfc c).below (.normal own)) :
    SendRefusable (effectiveConfig c q) q.state hop bytes why ∧ q'.state = q.state := by
  cases own
  case station e => cases e <;> rcases asked with _ | ⟨_, ⟨⟩⟩
  all_goals rcases asked with _ | ⟨_, ⟨⟩⟩
  all_goals rcases told with _ | ⟨_, ⟨⟩⟩
  · exact step.1
  · exact (device _ (.head _)).elim

/-- **Link, with an address, refuses an IPv4 hop** for a local network error only while it holds the hop back. -/
private theorem refused_cools {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {bytes : Nat}
    (refused : SendRefusable c q hop bytes .localNetwork) (some_ : q.addrs4 ≠ []) (four : hop.length = 4) :
    ∃ til, (hop, til) ∈ q.failed4 := by
  rcases refused with ⟨no, -⟩ | ⟨-, -, -, -, -, none_ | ⟨til, cools, -⟩⟩ | ⟨-, six, -⟩ | ⟨-, a, is, -⟩
  · cases no
  · exact (some_ none_).elim
  · exact ⟨til, cools⟩
  · omega
  · rw [← is] at four; simp at four

private theorem never_unreachable {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {bytes : Nat} :
    ¬ SendRefusable c q hop bytes .addressUnreachable6 := by
  rintro (⟨no, -⟩ | ⟨no, -⟩ | ⟨no, -⟩ | ⟨no, -⟩) <;> cases no

end Link

/-! ## A call -/

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
  {r : Records} {step : Step}

private theorem gateway_four {gateway : U32} {g : List UInt8} (mem : g ∈ (RfcFormIpReading.ipGateway4 gateway).toList) :
    g.length = 4 := by
  unfold RfcFormIpReading.ipGateway4 at mem
  split at mem
  · cases mem
  · rw [List.mem_singleton.mp mem]; exact FictionetSpec.Ip.Host.Witness.natBytes_length ..

private theorem rules_four {c : fictionet_layer_ip.Config} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c [] [] [] publicInitialSix log st) : Four st := by
  induction log using List.reverseRecOn generalizing st with
  | nil =>
    obtain ⟨-, -, -, -, -, -, initial, ⟨-, router, -⟩, -⟩ := ipNativeRoutedRuns_nil_inv runs
    exact ⟨initial.1.1 ▸ (fun _ no => nomatch no), fun g mem => gateway_four (router ▸ mem)⟩
  | append_singleton log e ih => obtain ⟨_, runs, step⟩ := ipNativeRoutedRuns_snoc_inv runs; exact (ih runs).step step

/-- The state of IP's rules at an event of a call. -/
private theorem asked_at (c : CallRan o s n call m next seen entries calls items g r step) {e : IpNativeRoutedEv}
    (there : e ∈ PublicObservation.ipSteps seen) : ∃ past later at_ st', PublicObservation.ipSteps seen = past ++ later ∧
      IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix (m.ipLog ++ past) at_ ∧
      IpNativeRoutedStep m.base.ipCfg at_ e st' := by
  obtain ⟨_, whole, -⟩ := reached_rules c.there
  obtain ⟨past, later, split⟩ := List.append_of_mem there
  rw [c.ordered.valid.follows.base, c.ordered.valid.follows.ipLog, split, ← List.append_assoc, List.append_cons] at whole
  obtain ⟨_, ran, -⟩ := LinkLayerProgress.runs_split_append whole
  obtain ⟨at_, ran, step⟩ := ipNativeRoutedRuns_snoc_inv ran
  exact ⟨past, _, at_, _, split, ran, step⟩

private theorem request_ipv6 {asked : fictionet_interface_datagrams.IpSend U32 Unit} :
    (RfcFormIpReading.ipRequestOf asked).ipv6 = match tcpToAddr asked.destination with | .v4 _ => false | .v6 _ => true := by
  unfold RfcFormIpReading.ipRequestOf
  cases asked.destination <;> rfl

/-- **What IP asked Link for in a call**, for TCP over IPv4, it asked with an address that the interface shows. -/
private theorem asked_with_address (c : CallRan o s n call m next seen entries calls items g r step)
    (same : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing) {pair : Lookup.Pair HostForm.Address}
    {why : StackBoundary.SendRefusal} {hop : List UInt8}
    (refused : IpRefused m.base.ipCfg (PublicObservation.ipSteps seen) why pair hop) {a : BitVec 32}
    (v4 : pair.remoteSocket.address = .v4 a) : heldBy after.ifaceState.cx.addressing false ≠ [] ∧ hop.length = 4 := by
  obtain ⟨e, there, asked, bytes, tos, above, tcp, -, remote, down, -⟩ := refused
  obtain ⟨st, runs, now⟩ := reached_rules c.stood.with_.reached
  have held := (heldIn_rules now.addresses4 now.addresses6).1 (same ▸ c.stood.ipHeld)
  obtain ⟨past, later, at_, _, split, ran, step⟩ := asked_at c there
  obtain ⟨some_, four⟩ := request_from_address (rules_four ran) step above down (by rw [request_ipv6, remote, v4])
    (congrArg (·.val) tcp)
  obtain ⟨x, has⟩ := List.exists_mem_of_ne_nil _ some_
  have held := ipNativeRoutedRuns_addressesAre runs held (fun change here =>
    PublicCall.commits_held call c.stood.with_.reached c.low change (split ▸ List.mem_append_left _ here)) ran
  exact ⟨List.ne_nil_of_mem (held.fours x has), four⟩

/-- **What IP asked Link for in a poll**, for TCP over IPv6, it asked with an address that Link has assigned after it. -/
private theorem asked_with_address6 (c : CallRan o s n call m next seen entries calls items g r step)
    (same : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
    (quiet : ∀ e ∈ PublicObservation.linkSteps seen, e.request6 = none) {pair : Lookup.Pair HostForm.Address}
    {why : StackBoundary.SendRefusal} {hop : List UInt8}
    (refused : IpRefused m.base.ipCfg (PublicObservation.ipSteps seen) why pair hop) {a : BitVec 128}
    (v6 : pair.remoteSocket.address = .v6 a) : LinkNow s (r.and (recordsSeen seen items)) fun q =>
      (∃ a, q.state.nd.assigned a = true) ∧ q.state.nd.ipv6Disabled = false := by
  obtain ⟨e, there, asked, bytes, tos, above, tcp, -, remote, down, -⟩ := refused
  obtain ⟨past, later, at_, _, split, ran, step⟩ := asked_at c there
  obtain ⟨_, marked⟩ := request_from_marked (held_marked ran rfl) step above down (by rw [request_ipv6, remote, v6])
    (congrArg (·.val) tcp)
  exact c.source_assigned same quiet split ran marked

/-- **A hop that Link refused in a poll** for a local network error, by its rule in the state `q`, and the rest of its record
from there to a state of which `P` holds. -/
private theorem refused_at (c : CallRan o s n call m next seen entries calls items g r step)
    (normal : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e) {hop : List UInt8} {bytes : Nat}
    (refused : LinkRefused m.base.linkCfg (PublicObservation.linkSteps seen) .localNetwork hop bytes) {P : LinkHost → Prop}
    (now : LinkNow s (r.and (recordsSeen seen items)) P) :
    ∃ past later q cs, (r.and (recordsSeen seen items)).linkLog = past.map .of ++ later.map .of ∧
      BySetters (past ++ later) ∧ NoAnycast (past ++ later) ∧
      (∀ e ∈ later, e ∈ PublicObservation.linkSteps seen) ∧
      Machines.Rfc.Runs (· = linkConfigInit s.link) (LinkConfigStep s.link) past q ∧
      Machines.Rfc.Runs (· = q) (LinkConfigStep s.link) later cs ∧ P (.of cs) ∧
      SendRefusable (effectiveConfig s.link q) q.state hop bytes .localNetwork := by
  obtain ⟨e, there, asked, told⟩ := refused
  have device := run_not_refused c.stood.with_.reached c.ordered.valid c.there there
  obtain ⟨own, rfl⟩ := normal e there
  obtain ⟨past, later, split⟩ := List.append_of_mem there
  have setters : BySetters (next.linkLog.drop n) := fun e here => bySetters_of_kept
    (next.base.linkRfc ▸ c.there.crossed.lower.lower) (noAddressCall_of_linked c.there.crossed.lower.linked) e
    (List.mem_of_mem_drop here)
  have noAny : NoAnycast (next.linkLog.drop n) := fun e here =>
    no_anycast_of_reached c.there
      (c.stood.link.step c.stood.with_.reached c.low c.ordered.valid.follows).noAnycast e
      (List.mem_of_mem_drop here)
  have log : next.linkLog.drop n = m.linkLog.drop n ++ past ++ .normal own :: later := by
    rw [c.ordered.valid.follows.linkLog, split, List.drop_append_of_le_length c.stood.with_.records.started,
      List.append_assoc]
  have config : next.base.linkCfg = s.link :=
    (congrArg _ c.ordered.valid.follows.base).trans c.stood.with_.holds.link.symm
  rw [← c.stood.with_.holds.link] at asked told device
  obtain ⟨q, record, shown⟩ := now
  have public_ : (r.and (recordsSeen seen items)).linkLog = (m.linkLog.drop n ++ past).map .of ++
      (.normal own :: later).map .of := by
    rw [c.records.linkLog, linkEventOf_eq setters, log, List.map_append]
  obtain ⟨_, -, native⟩ := c.there.link_log_held
  obtain ⟨_, runs, -⟩ := link_own6_from_rows native
  rw [← List.take_append_drop n next.linkLog] at runs
  obtain ⟨_, runs, -⟩ := ticks_left_out c.starts.ticks c.starts.late runs
  rw [config, log] at runs
  rw [public_, ← List.map_append] at record
  obtain ⟨cs, rfl, runs⟩ := runs_back runs record
  obtain ⟨q, ran, runs⟩ := LinkLayerProgress.runs_split_append runs
  obtain ⟨_, step, -⟩ := LinkLayerState.runs_cons_split runs
  exact ⟨_, _, q, cs, public_, log ▸ setters, log ▸ noAny, fun e here => split ▸ List.mem_append_right _ here, ran, runs, shown,
    (refusable step asked told device).1⟩

/-- The device refused no frame that is on Link's record. -/
private theorem never_dropped (c : CallRan o s n call m next seen entries calls items g r step)
    (why : StackBoundary.SendRefusal) (frame : _root_.Link.Calls.OwnRefused) :
    .rule (.deviceRefusedOwn why frame) ∉ (r.and (recordsSeen seen items)).linkLog := fun here =>
  (List.mem_append.mp here).elim (c.stood.with_.made.refused why frame)
    (run_refusedOwn c.stood.with_.reached c.ordered.valid c.there items why frame)

/-- **An IPv4 hop that Link refused in a poll** it had looked up in vain, when the interface shows an IPv4 address. -/
private theorem refused_in_poll (c : CallRan o s n call m next seen entries calls items g r step)
    (normal : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e) {hop : List UInt8} (four : hop.length = 4)
    (some_ : heldBy after.ifaceState.cx.addressing false ≠ []) {bytes : Nat}
    (refused : LinkRefused m.base.linkCfg (PublicObservation.linkSteps seen) .localNetwork hop bytes) :
    LookupLost s (r.and (recordsSeen seen items)).linkLog hop := by
  obtain ⟨past, later, q, cs, log, setters, -, within, ran, runs, ⟨shown, -⟩, refused⟩ :=
    refused_at c normal refused (addressing_in_record c.there c.holds c.starts c.records)
  obtain ⟨x, has⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨y, has, -⟩ := List.mem_map.mp ((shown _).mpr (List.mem_map_of_mem has))
  have has := had_address ran runs (fun ev here => setters ev (List.mem_append_right _ here))
    (fun e here => normal e (within e here)) y has
  obtain ⟨_, cools⟩ := refused_cools refused (List.ne_nil_of_mem has) four
  rw [log]
  exact (cooled_hop (runs_of (fun ev here => setters ev (List.mem_append_left _ here)) ran)
    (fun why frame here => never_dropped c why frame (log ▸ List.mem_append_left _ here)) cools).lost ran

/-- **An IPv6 hop that Link refused in a poll** it had looked up in vain, when Link has an assigned address after it. -/
private theorem refused_in_poll6 (c : CallRan o s n call m next seen entries calls items g r step)
    (normal : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e)
    (quiet : ∀ e ∈ PublicObservation.linkSteps seen, e.request6 = none) {hop : List UInt8} (station : Station6 hop)
    (some_ : LinkNow s (r.and (recordsSeen seen items)) fun q =>
      (∃ a, q.state.nd.assigned a = true) ∧ q.state.nd.ipv6Disabled = false) {bytes : Nat}
    (refused : LinkRefused m.base.linkCfg (PublicObservation.linkSteps seen) .localNetwork hop bytes) :
    LookupLost s (r.and (recordsSeen seen items)).linkLog hop := by
  obtain ⟨long, named, away⟩ := station
  obtain ⟨a, rfl⟩ : ∃ a : _root_.Link.Nd.Ip6, a.toList = hop := ⟨⟨hop.toArray, by simpa using long⟩, by simp⟩
  obtain ⟨past, later, q, cs, log, setters, noAny, within, ran, runs, ⟨⟨x, has⟩, on⟩, refused⟩ := refused_at c normal refused some_
  obtain ⟨had, was⟩ := own_before runs fun e here => quiet e (within e here)
  obtain ⟨own, here, is, -⟩ := LinkLayerProgress.assigned_iff.mp has
  rw [log]
  exact refused_lost6 ran (fun ev here => setters ev (List.mem_append_left _ here))
    (fun ev here => noAny ev (List.mem_append_left _ here))
    (fun why frame here => never_dropped c why frame (log ▸ here)) (log ▸ plain_solicits c.there c.records) refused (was on)
    (List.ne_nil_of_mem (List.mem_map.mp (had own.address (List.mem_map_of_mem here))).choose_spec.1)
    (fun is => named (by rw [is]; rfl)) (fun is => away (by rw [is]; rfl))

/-- **What Link refused in a call**, it refused by its rule. -/
private theorem refused_by_rule (c : CallRan o s n call m next seen entries calls items g r step)
    (normal : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e) {why : StackBoundary.SendRefusal} {hop : List UInt8}
    {bytes : Nat} (refused : LinkRefused m.base.linkCfg (PublicObservation.linkSteps seen) why hop bytes) :
    ∃ q : LinkConfigState, SendRefusable (effectiveConfig m.base.linkCfg q) q.state hop bytes why := by
  obtain ⟨e, there, asked, told⟩ := refused
  have device := run_not_refused c.stood.with_.reached c.ordered.valid c.there there
  obtain ⟨own, rfl⟩ := normal e there
  obtain ⟨_, -, native⟩ := c.there.link_log_held
  obtain ⟨_, runs, -⟩ := link_own6_from_rows native
  rw [c.ordered.valid.follows.base, c.ordered.valid.follows.linkLog] at runs
  obtain ⟨_, _, _, _, step⟩ := LinkMtu.runs_mem runs (List.mem_append_right _ there)
  exact ⟨_, (refusable step asked told device).1⟩

/-- Where IP has a segment as refused in a call that hands up what the layers owe, the call is a poll: in a list of
addresses that is taken no transport asks IP to send. -/
private theorem poll_of_refused (saw : call.Saw m next seen) (there : PublicReached p after next) (up : call.handsUp = true)
    {why : StackBoundary.SendRefusal} {pair : Lookup.Pair HostForm.Address} {hop : List UInt8}
    (refused : IpRefused m.base.ipCfg (PublicObservation.ipSteps seen) why pair hop) : call.isPoll = true := by
  obtain ⟨e, here, _, _, _, asked, -⟩ := refused
  cases call with
  | poll | pollEgress | pollIngressSingle => rfl
  | setIpAddrs =>
    obtain ⟨_, _, _, _, gives, gave, rfl, ⟨rfl, -⟩ | ⟨rfl, told⟩⟩ := saw.addresses
    · cases up
    rw [PublicObservation.ipSteps_append] at here
    rcases List.mem_append.mp here with here | here
    · rcases gave.ipShown gives with ⟨-, none_⟩ | ⟨-, _, _, one⟩
      · rw [none_] at here; cases here
      · rw [one] at here; simp only [commitEvents, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at here
        rcases here with rfl | rfl <;> cases asked
    · rw [← gave.follows.base] at asked
      exact (no_request_above told.reached there told.follows told.unasked here asked).elim
  | _ => cases up

/-- **Every call keeps it.** -/
theorem CallRan.lostPlaced (c : CallRan o s n call m next seen entries calls items g r step) (placed : LostPlaced s r) :
    LostPlaced s (r.and (recordsSeen seen items)) := by
  have split {e} (here : e ∈ project (r.and (recordsSeen seen items)).tcpLog) :
      e ∈ project r.tcpLog ∨ e ∈ project (PublicObservation.tcpSteps seen) :=
    List.mem_append.mp (TcpLayerTopJoin.project_append .. ▸ here)
  constructor
  · intro nm pair tx more here
    rcases split here with old | new
    · obtain ⟨hop, ip, cooled⟩ := placed.away nm pair tx more old
      exact ⟨hop, ip.mono (List.subset_append_left ..), cooled.more _⟩
    cases up : call.handsUp with
    | false => exact nomatch c.saw.onlyAborts up _ new
    | true =>
      obtain ⟨hop, _, ip, link⟩ := (c.saw.handed_up up).1.placed.refused nm pair tx more true _ _ new rfl (.inl rfl)
      obtain ⟨kept, -⟩ := c.saw.poll_kept (poll_of_refused c.saw c.there up ip)
      refine ⟨hop, c.stood.with_.holds.ip ▸ ip.mono (List.subset_append_right ..), ?_⟩
      cases remote : pair.remoteSocket.address with
      | v4 =>
        obtain ⟨some_, four⟩ := asked_with_address c kept.addressing ip remote
        exact refused_in_poll c kept.linkNormal four some_ link
      | v6 =>
        have quiet : ∀ e ∈ PublicObservation.linkSteps seen, e.request6 = none := fun e here =>
          request6_of_normal c.there c.ordered.valid.follows here (kept.linkNormal e here)
        exact refused_in_poll6 c kept.linkNormal quiet (c.hop6 ip remote)
          (asked_with_address6 c kept.addressing quiet ip remote) link
  · intro e here pair tx large
    rcases split here with old | new
    · exact placed.large e old pair tx large
    cases up : call.handsUp with
    | false =>
      rcases large with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
        exact nomatch c.saw.onlyAborts up _ new
    | true =>
      exact c.stood.with_.holds.ip ▸ (c.saw.handed_up up).1.placed.large e new pair tx large
  · intro nm pair tx more why lost here unreachable
    rcases split here with old | new
    · exact placed.reached nm pair tx more why lost old unreachable
    cases up : call.handsUp with
    | false => exact nomatch c.saw.onlyAborts up _ new
    | true =>
      obtain ⟨_, _, ip, link⟩ := (c.saw.handed_up up).1.placed.refused nm pair tx more lost why _ new unreachable (.inr rfl)
      obtain ⟨kept, -⟩ := c.saw.poll_kept (poll_of_refused c.saw c.there up ip)
      obtain ⟨_, refused⟩ := refused_by_rule c kept.linkNormal link
      exact never_unreachable refused

end StackAccept
