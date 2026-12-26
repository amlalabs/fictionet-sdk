import LinkLayer.Top.Form.Replies
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.InForceCalls
import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.QuietSettings
import StackProofs.Top.Accept.RefusedOwn
import StackProofs.Top.Accept.RefusedSource

/-! # Every call keeps the cause of a segment lost below

Only a poll sends (`refuses_none`). Link refuses an IPv4 hop for a local network error while it holds it back after a
failed lookup, and when it has no address; but then IP has none, and asks nothing for TCP (`asked_with_address`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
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
    obtain ⟨q, runs, step⟩ := _root_.Link.Calls.Logs.runs_last runs
    obtain ⟨x, has⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨ev, rfl⟩ := normal e (by simp)
    have plain := setters ev (by simp)
    have old := ((linkConfigStep_repliesHeld (linkConfigRuns_repliesHeld runs) step).2 x has).resolve_right
      (by rintro (is | is) <;> cases is; cases plain)
    exact ih runs (fun ev there => setters ev (List.mem_append_left _ there))
      (fun e there => normal e (List.mem_append_left _ there)) (List.ne_nil_of_mem old)

/-- **Link, with an address, refuses an IPv4 hop** for a local network error only while it holds the hop back. -/
private theorem refused_cools {q q' : LinkConfigState} (step : LinkConfigStep c q (.normal own) q')
    (some_ : q'.state.addrs4 ≠ []) (four : hop.length = 4) {bytes : Nat}
    (asked : .sendRequest hop bytes ∈ (linkConfigRfc c).above (.normal own))
    (told : .sendRefused .localNetwork ∈ (linkConfigRfc c).up (.normal own))
    (device : ∀ why, .deviceRefused why ∉ (linkConfigRfc c).below (.normal own)) :
    ∃ til, (hop, til) ∈ q.state.failed4 := by
  cases own <;> rcases told with _ | ⟨_, ⟨⟩⟩ <;> rcases asked with _ | ⟨_, ⟨⟩⟩
  · obtain ⟨⟨(⟨no, -⟩ | ⟨-, -, -, -, -, none_ | ⟨til, cools, -⟩⟩ | ⟨-, six, -⟩ | ⟨-, a, is, -⟩), same⟩, -⟩ := step
    · cases no
    · exact (some_ (same ▸ none_)).elim
    · exact ⟨til, cools⟩
    · omega
    · rw [← is] at four; simp at four
  · exact (device _ (.head _)).elim

end Link

/-! ## A call -/

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
  {r : Records} {step : Step}

private theorem rules_four {c : fictionet_layer_ip.Config} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c [] [] [] publicInitialSix log st) : Four st := by
  induction log using List.reverseRecOn generalizing st with
  | nil => cases runs; exact ⟨fun _ no => (nomatch no), fun _ no => (nomatch no)⟩
  | append_singleton log e ih => obtain ⟨_, runs, step⟩ := ipNativeRoutedRuns_snoc_inv runs; exact (ih runs).step step

/-- **What IP asked Link for in a call**, for TCP over IPv4, it asked with an address that the interface shows. -/
private theorem asked_with_address (c : CallRan o s n call m next seen entries calls items g r step)
    (same : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing) {pair : Lookup.Pair HostForm.Address}
    {hop : List UInt8} (refused : IpRefused m.base.ipCfg (PublicObservation.ipSteps seen) pair hop) {a : BitVec 32}
    (v4 : pair.remoteSocket.address = .v4 a) : heldBy after.ifaceState.cx.addressing false ≠ [] ∧ hop.length = 4 := by
  obtain ⟨e, there, asked, bytes, tos, above, tcp, -, remote, down, -⟩ := refused
  obtain ⟨st, runs, now⟩ := reached_rules c.stood.with_.reached
  have held := (heldIn_rules now.addresses4 now.addresses6).1 (same ▸ c.stood.ipHeld)
  have commits := PublicCall.commits_held call c.stood.with_.reached c.low
  obtain ⟨_, whole, -⟩ := reached_rules c.there
  obtain ⟨past, later, split⟩ := List.append_of_mem there
  rw [c.ordered.valid.follows.base, c.ordered.valid.follows.ipLog, split, ← List.append_assoc] at whole
  obtain ⟨at_, _, ran, step⟩ : ∃ at_ st',
      IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix (m.ipLog ++ past) at_ ∧
      IpNativeRoutedStep m.base.ipCfg at_ e st' := by
    clear split
    induction later using List.reverseRecOn generalizing whole with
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
    (some_ : heldBy after.ifaceState.cx.addressing false ≠ [])
    (refused : LinkRefused m.base.linkCfg (PublicObservation.linkSteps seen) hop) :
    LookupLost s (r.and (recordsSeen seen items)).linkLog hop := by
  obtain ⟨e, there, bytes, asked, told⟩ := refused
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
  obtain ⟨til, cools⟩ := refused_cools step has four asked told device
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

/-- **Only a poll has a segment put off or lost.** -/
private theorem refuses_none (saw : call.Saw m next seen) (noPoll : call.isPoll = false) (nm : Nat)
    (pair : Lookup.Pair HostForm.Address) (tx : TcpProtoSpec.Tx) (more : Bool)
    (why : TcpProtoSpec.LowerRefusal) (lost : Bool) :
    .unsentSeg nm pair tx more why lost ∉ project (PublicObservation.tcpSteps seen) := by
  have silent (none_ : PublicObservation.tcpSteps seen = []) :
      .unsentSeg nm pair tx more why lost ∉ project (PublicObservation.tcpSteps seen) := by
    rw [none_]; exact List.not_mem_nil
  have whole := saw
  cases saw with
  | nothing | receiveLimit => exact silent rfl
  | poll _ polls => cases noPoll.symm.trans polls
  | tcp _ calls _ steps _ _ onRecord =>
    rw [tcpRanSeen_tcpSteps]
    exact fun here => nomatch onRecord.sends _ here
  | udp _ _ _ named | made _ _ _ _ named =>
    exact silent (whole.udp_noTcp (by cases call <;> first | rfl | exact (named : False).elim)).1
  | setting _ _ _ _ named =>
    exact silent (quiet_of_saw (by cases call <;> first | rfl | exact (named : False).elim) whole).tcpSteps

/-- **Every call keeps it.** -/
theorem CallRan.lostPlaced (c : CallRan o s n call m next seen entries calls items g r step) (placed : LostPlaced s r) :
    LostPlaced s (r.and (recordsSeen seen items)) := by
  intro nm pair tx more here
  rw [show (r.and (recordsSeen seen items)).tcpLog = r.tcpLog ++ PublicObservation.tcpSteps seen from rfl,
    TcpLayerTopJoin.project_append] at here
  rcases List.mem_append.mp here with old | new
  · obtain ⟨hop, ⟨e, there, asked⟩, cooled⟩ := placed nm pair tx more old
    exact ⟨hop, ⟨e, List.mem_append_left _ there, asked⟩, fun v4 => (cooled v4).more _⟩
  cases polls : call.isPoll with
  | false => exact (refuses_none c.saw polls _ _ _ _ _ _ new).elim
  | true =>
    obtain ⟨kept, -⟩ := c.saw.poll_kept polls
    obtain ⟨hop, ip, link⟩ := kept.placed.refused nm pair tx more true new
    refine ⟨hop, ?_, fun ⟨a, v4⟩ => ?_⟩
    · obtain ⟨e, there, asked⟩ := ip
      exact ⟨e, List.mem_append_right _ there, c.stood.with_.holds.ip ▸ asked⟩
    · obtain ⟨some_, four⟩ := asked_with_address c kept.addressing ip v4
      exact refused_in_poll c kept.linkNormal four some_ link

#print axioms CallRan.lostPlaced

end StackAccept
