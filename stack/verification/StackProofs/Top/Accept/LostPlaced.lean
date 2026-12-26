import LinkLayer.Top.Form.Replies
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.InForceCalls
import StackProofs.Top.Accept.QuietSends
import StackProofs.Top.Accept.RefusedOwn
import StackProofs.Top.Accept.RefusedSource

/-! # Every call keeps the cause of a segment lost below

Only a poll sends (`PublicCall.Saw.onlyAborts`). Link refuses an IPv4 hop for a local network error while it holds it
back after a failed lookup, and when it has no address; but then IP has none, and asks nothing for TCP
(`asked_with_address`). -/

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
private theorem had_address
    (runs : Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) (past ++ .normal own :: later) cs)
    (setters : BySetters later) (normal : ∀ e ∈ later, LinkEvNormal e) (some_ : cs.state.addrs4 ≠ []) :
    ∃ q q', Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) past q ∧
      LinkConfigStep c q (.normal own) q' ∧ q'.state.addrs4 ≠ [] := by
  induction later using List.reverseRecOn generalizing cs with
  | nil => obtain ⟨q, runs, step⟩ := _root_.Link.Calls.Logs.runs_last runs; exact ⟨q, cs, runs, step, some_⟩
  | append_singleton later e ih =>
    rw [← List.cons_append, ← List.append_assoc] at runs
    obtain ⟨q, ran, step⟩ := _root_.Link.Calls.Logs.runs_last runs
    obtain ⟨x, has⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨ev, rfl⟩ := normal e (by simp)
    have plain := setters ev (by simp)
    have adds := (linkConfigStep_repliesHeld (linkConfigRuns_repliesHeld ran) step).2 x has
    have old := adds.resolve_right
      (by
        rintro (is | is)
        · rw [LinkConfigEv.normal.inj is] at plain; exact nomatch (show true = false from plain)
        · cases is)
    exact ih ran (fun ev there => setters ev (List.mem_append_left _ there))
      (fun e there => normal e (List.mem_append_left _ there)) (List.ne_nil_of_mem old)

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
    obtain ⟨-, -, -, -, initial, ⟨-, router, -⟩, -⟩ := ipNativeRoutedRuns_nil_inv runs
    exact ⟨initial.1.1 ▸ (fun _ no => nomatch no), fun g mem => gateway_four (router ▸ mem)⟩
  | append_singleton log e ih => obtain ⟨_, runs, step⟩ := ipNativeRoutedRuns_snoc_inv runs; exact (ih runs).step step

/-- **What IP asked Link for in a call**, for TCP over IPv4, it asked with an address that the interface shows. -/
private theorem asked_with_address (c : CallRan o s n call m next seen entries calls items g r step)
    (same : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing) {pair : Lookup.Pair HostForm.Address}
    {why : StackBoundary.SendRefusal} {hop : List UInt8}
    (refused : IpRefused m.base.ipCfg (PublicObservation.ipSteps seen) why pair hop) {a : BitVec 32}
    (v4 : pair.remoteSocket.address = .v4 a) : heldBy after.ifaceState.cx.addressing false ≠ [] ∧ hop.length = 4 := by
  obtain ⟨e, there, asked, bytes, tos, above, tcp, -, remote, down, -⟩ := refused
  obtain ⟨st, runs, now⟩ := reached_rules c.stood.with_.reached
  have held := (heldIn_rules now.addresses4 now.addresses6).1 (same ▸ c.stood.ipHeld)
  have commits := PublicCall.commits_held call c.stood.with_.reached c.low
  obtain ⟨last, whole, -⟩ := reached_rules c.there
  obtain ⟨past, later, split⟩ := List.append_of_mem there
  rw [c.ordered.valid.follows.base, c.ordered.valid.follows.ipLog, split, ← List.append_assoc] at whole
  obtain ⟨at_, _, ran, step⟩ : ∃ at_ st',
      IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix (m.ipLog ++ past) at_ ∧
      IpNativeRoutedStep m.base.ipCfg at_ e st' := by
    clear split
    induction later using List.reverseRecOn generalizing last with
    | nil => exact (ipNativeRoutedRuns_snoc_inv whole).imp fun _ ran => ⟨_, ran⟩
    | append_singleton later e' ih =>
      rw [← List.cons_append, ← List.append_assoc] at whole
      obtain ⟨_, whole, -⟩ := ipNativeRoutedRuns_snoc_inv whole
      exact ih _ whole
  have six : (RfcFormIpReading.ipRequestOf asked).ipv6 = false := by
    unfold RfcFormIpReading.ipRequestOf
    cases is : asked.destination with
    | V4 => rfl
    | V6 => rw [is, v4] at remote; cases remote
  obtain ⟨some_, four⟩ := request_from_address (rules_four ran) step above down six (congrArg (·.val) tcp)
  obtain ⟨x, has⟩ := List.exists_mem_of_ne_nil _ some_
  exact ⟨List.ne_nil_of_mem ((ipNativeRoutedRuns_addressesAre runs held
    (fun change here => commits change (split ▸ List.mem_append_left _ here)) ran).fours x has), four⟩

/-- **An IPv4 hop that Link refused in a poll** it had looked up in vain, when the interface shows an IPv4 address. -/
private theorem refused_in_poll (c : CallRan o s n call m next seen entries calls items g r step)
    (normal : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e) {hop : List UInt8} (four : hop.length = 4)
    (some_ : heldBy after.ifaceState.cx.addressing false ≠ []) {bytes : Nat}
    (refused : LinkRefused m.base.linkCfg (PublicObservation.linkSteps seen) .localNetwork hop bytes) :
    LookupLost s (r.and (recordsSeen seen items)).linkLog hop := by
  obtain ⟨e, there, asked, told⟩ := refused
  have reached := c.stood.with_.reached
  have device := run_not_refused reached c.ordered.valid c.there there
  obtain ⟨own, rfl⟩ := normal e there
  obtain ⟨past, later, split⟩ := List.append_of_mem there
  have setters : BySetters (next.linkLog.drop n) := fun e here => bySetters_of_kept
    (next.base.linkRfc ▸ c.there.crossed.lower.lower) (noAddressCall_of_linked c.there.crossed.lower.linked) e
    (List.mem_of_mem_drop here)
  have log : next.linkLog.drop n = m.linkLog.drop n ++ past ++ .normal own :: later := by
    rw [c.ordered.valid.follows.linkLog, split, List.drop_append_of_le_length c.stood.with_.records.started,
      List.append_assoc]
  have config : next.base.linkCfg = m.base.linkCfg := congrArg _ c.ordered.valid.follows.base
  have link : s.link = m.base.linkCfg := c.stood.with_.holds.link
  obtain ⟨q, record, shown, -⟩ := addressing_in_record c.there c.holds c.starts c.records
  have public_ : (r.and (recordsSeen seen items)).linkLog = (m.linkLog.drop n ++ past).map .of ++
      (.normal own :: later).map .of := by
    rw [c.records.linkLog, linkEventOf_eq setters, log, List.map_append]
  obtain ⟨_, -, native⟩ := c.there.link_log_held
  obtain ⟨_, runs, -⟩ := link_own6_from_rows native
  rw [← List.take_append_drop n next.linkLog] at runs
  obtain ⟨_, runs, -⟩ := ticks_left_out c.starts.ticks c.starts.late runs
  rw [config, log] at runs
  rw [public_, link, ← List.map_append] at record
  obtain ⟨_, rfl, runs⟩ := runs_back runs record
  rw [log] at setters
  obtain ⟨x, has⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨y, has, -⟩ := List.mem_map.mp ((shown _).mpr (List.mem_map_of_mem has))
  obtain ⟨q, q', ran, step, has⟩ := had_address runs (fun ev here => setters ev (by simp [here]))
    (fun e here => normal e (split ▸ by simp [here])) (List.ne_nil_of_mem has)
  obtain ⟨refused, same⟩ := refusable step asked told device
  obtain ⟨til, cools⟩ := refused_cools refused (same ▸ has) four
  rw [public_]
  refine LookupLost.more (fun x record => ?_) _
  rw [link] at record ⊢
  have failed := cooled_hop (runs_of (fun ev here => setters ev (List.mem_append_left _ here)) ran)
    (fun why frame here => ?_) cools
  · obtain ⟨_, rfl, again⟩ := runs_back ran record
    exact { failed with told := failed.told.imp_left (linkConfigRuns_agree ran again).2.owedUp_perm.mem_iff.mp }
  · have here : .rule (.deviceRefusedOwn why frame) ∈ (r.and (recordsSeen seen items)).linkLog :=
      public_ ▸ List.mem_append_left _ here
    exact (List.mem_append.mp here).elim (c.stood.with_.made.refused why frame)
      (run_refusedOwn reached c.ordered.valid c.there items why frame)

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
      exact ⟨hop, ip.mono (List.subset_append_left ..), fun v4 => (cooled v4).more _⟩
    cases polls : call.isPoll with
    | false => exact nomatch c.saw.onlyAborts polls _ new
    | true =>
      obtain ⟨kept, -⟩ := c.saw.poll_kept polls
      obtain ⟨hop, _, ip, link⟩ := kept.placed.refused nm pair tx more true _ _ new rfl (.inl rfl)
      refine ⟨hop, c.stood.with_.holds.ip ▸ ip.mono (List.subset_append_right ..), fun ⟨a, v4⟩ => ?_⟩
      obtain ⟨some_, four⟩ := asked_with_address c kept.addressing ip v4
      exact refused_in_poll c kept.linkNormal four some_ link
  · intro e here pair tx large v4
    rcases split here with old | new
    · exact placed.large e old pair tx large v4
    cases polls : call.isPoll with
    | false => rcases large with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact nomatch c.saw.onlyAborts polls _ new
    | true =>
      obtain ⟨kept, -⟩ := c.saw.poll_kept polls
      exact c.stood.with_.holds.ip ▸ kept.placed.large e new pair tx large v4
  · intro bare mtu e here pair tx six
    rcases split here with old | new
    · exact placed.bare6 bare mtu e old pair tx six
    cases polls : call.isPoll with
    | false =>
      refine ⟨fun large => ?_, fun nm more lost is => ?_⟩
      · rcases large with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
          exact nomatch c.saw.onlyAborts polls _ new
      · subst e
        exact nomatch c.saw.onlyAborts polls _ new
    | true =>
      obtain ⟨kept, -⟩ := c.saw.poll_kept polls
      exact kept.placed.bare6 (c.stood.with_.holds.link ▸ bare) (c.stood.with_.holds.ip ▸ mtu) e new pair tx six
  · intro nm pair tx more why lost here unreachable
    rcases split here with old | new
    · exact placed.reached nm pair tx more why lost old unreachable
    cases polls : call.isPoll with
    | false => exact nomatch c.saw.onlyAborts polls _ new
    | true =>
      obtain ⟨kept, -⟩ := c.saw.poll_kept polls
      obtain ⟨_, _, -, link⟩ := kept.placed.refused nm pair tx more lost why _ new unreachable (.inr rfl)
      obtain ⟨_, refused⟩ := refused_by_rule c kept.linkNormal link
      exact never_unreachable refused

end StackAccept
