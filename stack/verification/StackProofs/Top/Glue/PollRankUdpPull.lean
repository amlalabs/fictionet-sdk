import StackProofs.Top.Glue.PollRankUdpCore
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.TransportReportDrain
import StackProofs.Top.Glue.SocketUdpDrains
import StackProofs.Top.Glue.SocketUdpFirst
import UdpLayer.Top.PullTurn
import FictionetStack.Groups.sockets_udp_UdpSockets_rows
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all

/-! # UDP report drain (`pull_all` and `pullAfterRetry`) totality and rank bound

Proves standalone totality, `UdpLive` preservation, and non-increase (`≤`) of
`udpEgressWork` across `UdpSockets.pull_all` and `pullAfterRetry` without any
TCP quietness assumption. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpLayerNoHangs UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

section UdpSocketsPull

variable (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

open sockets.udp.UdpSockets

private theorem pull_loops_work_le
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (tick : U64)
    {q : Udp.Host.Run} {ups : List Up'}
    (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp q ups n) :
    ∃ handed s',
      (∀ single, StackEffect.UdpTaken udp tick single false s handed s') ∧
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n s'.udp ∧
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick s'.udp ≤
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick s.udp := by
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  suffices ∀ rank (st : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses)
      (run : Udp.Host.Run) (log : List Up'),
      2 * run.sending.length + run.errors.length = rank →
      Sim mem c st.udp run log n →
      ∃ handed s',
        (∀ single, StackEffect.UdpTaken udp tick single false st handed s') ∧
        UdpLive mem c n s'.udp ∧
        udpEgressWork mem n tick s'.udp ≤ udpEgressWork mem n tick st.udp by
    exact this _ s q ups rfl sim
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro st run log rankEq related
    obtain ⟨p, next, result, _, nextRun, step⟩ :=
      pull_sim mem hM hRows related tick facts hsendFacts
    have hstep := udp_pull_once_egressWork mem hM hRows facts hsendFacts ⟨run, log, related⟩ result
    obtain ⟨mid, once, noted⟩ := pull_once_of_pull stored st result
    have reads := noted.udp_eq
    cases p with
    | Taken => exact (step.not_taken rfl).elim
    | Nothing =>
      have sameTurn := UdpLayerTop.quiet_pull_turn mem hRows related (step.nothing rfl) result
      exact ⟨false, mid, fun _ => .last once (.inr (by rw [reads]; exact sameTurn)), by rw [reads]; exact hstep.1,
        by rw [reads]; exact hstep.2.1⟩
    | Up report =>
      have smaller := step.shrinks report rfl
      rw [rankEq] at smaller
      obtain ⟨_, last, loops, liveOut, workLe⟩ :=
        ih _ smaller mid nextRun (log ++ [.record report]) rfl (by rw [reads]; exact step.sim)
      rw [reads] at workLe
      exact ⟨_, last, fun single => .up once ((loops single).told true), liveOut, Nat.le_trans workLe hstep.2.1⟩

/-- `UdpSockets.pull_all` terminates on every `UdpLive` state, notes the refusals it
takes and keeps the rest of the set, preserves `UdpLive`, and never raises `udpEgressWork`. -/
theorem udp_pull_all_total_and_egressWork_le
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    (us : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (tick : U64)
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n us.udp) :
    ∃ handed us',
      pull_all udp us tick = ok (handed, us') ∧ UdpSetPulled udp tick us us' ∧
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n us'.udp ∧
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick us'.udp ≤
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick us.udp := by
  obtain ⟨q, ups, sim⟩ := live
  obtain ⟨handed, us', loops, liveOut, workLe⟩ :=
    pull_loops_work_le udp stored hM hRows hsendFacts us tick sim
  have run := StackEffect.udpSockets_pull_all_of_taken sim.count
    (by rintro rfl; exact udp_first_reads _ hRows sim) (loops _)
  let ⟨reports, pulls, noted, _⟩ := pull_all_pulled run
  exact ⟨handed, us', run, ⟨reports, pulls, noted⟩, liveOut, workLe⟩

/-- Deterministic corollary for any returned `UdpSockets.pull_all`. -/
theorem udp_pull_all_egressWork_le
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {us us' : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses} {tick : U64} {handed : Bool}
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n us.udp)
    (pulled : pull_all udp us tick = ok (handed, us')) :
    UdpSetPulled udp tick us us' ∧
    UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n us'.udp ∧
    udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick us'.udp ≤
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick us.udp := by
  obtain ⟨_, _, ran, result⟩ :=
    udp_pull_all_total_and_egressWork_le udp stored hM hRows hsendFacts us tick live
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (pulled.symm.trans ran)
  exact result

/-- `pullAfterRetry` terminates on every `UdpLive` state, keeps `sockets.tcp`
and the configuration stamp, preserves `UdpLive`, and never raises
`udpEgressWork` (discharging `EgressCalls.pull` and the `pull` obligation of
`poll_egress_rank_of_transport_work`). -/
theorem pullAfterRetry_total_and_egressWork_le
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    (start : EgressState R MB D TM UM TE UE B G C O Meta Payload UdpRows Addresses)
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n start.sockets.udp.udp) :
    ∃ ready,
      pullAfterRetry udp start = ok ready ∧
      ready.tcp = start.sockets.tcp ∧
      ready.config_gen = start.sockets.config_gen ∧
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n ready.udp.udp ∧
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n start.ifaceState.stack.last_now
          ready.udp.udp ≤
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n start.ifaceState.stack.last_now
          start.sockets.udp.udp := by
  unfold pullAfterRetry
  simp only [StackEffect.Tx.tcp_first_eq, StackEffect.last_now_eq]
  cases start.ifaceState.stack.turn with
  | First =>
    obtain ⟨_, us', ran, _, liveOut, workLe⟩ :=
      udp_pull_all_total_and_egressWork_le udp stored hM hRows hsendFacts
        start.sockets.udp start.ifaceState.stack.last_now live
    refine ⟨{ start.sockets with udp := us' }, ?_,
      rfl, rfl, liveOut, workLe⟩
    simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ran]
  | Second =>
    refine ⟨start.sockets, ?_, rfl, rfl, live, Nat.le_refl _⟩
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Deterministic corollary for any returned `pullAfterRetry`. -/
theorem pullAfterRetry_egressWork_le
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {start : EgressState R MB D TM UM TE UE B G C O Meta Payload UdpRows Addresses}
    {ready : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n start.sockets.udp.udp)
    (pulled : pullAfterRetry udp start = ok ready) :
    ready.tcp = start.sockets.tcp ∧
    ready.config_gen = start.sockets.config_gen ∧
    UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n ready.udp.udp ∧
    udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n start.ifaceState.stack.last_now
        ready.udp.udp ≤
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n start.ifaceState.stack.last_now
        start.sockets.udp.udp := by
  obtain ⟨ready', ran, htcp, hgen, liveOut, workLe⟩ :=
    pullAfterRetry_total_and_egressWork_le udp stored hM hRows hsendFacts start live
  have eq := Library.ok_inj (pulled.symm.trans ran)
  subst eq
  exact ⟨htcp, hgen, liveOut, workLe⟩

end UdpSocketsPull

#print axioms udp_pull_all_total_and_egressWork_le
#print axioms udp_pull_all_egressWork_le
#print axioms pullAfterRetry_total_and_egressWork_le
#print axioms pullAfterRetry_egressWork_le

end StackGlue.Poll
