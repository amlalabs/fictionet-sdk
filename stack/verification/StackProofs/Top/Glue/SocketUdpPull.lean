import UdpLayer.Top.PullTurn
import StackProofs.Top.Glue.TransportReportDrain
import StackProofs.Top.Glue.SocketUdpDrains
import StackProofs.Top.Glue.SocketUdpFirst
import FictionetStack.Groups.sockets_udp_UdpSockets_rows
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all

/-! # Draining UDP reports in the typed socket set

Each report comes from the transport pair. The set keeps UDP's complete
writeback, and notes each refusal of a socket's datagram in that socket's entry. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc
open StackEffect (UdpTaken udpSockets_pull_all_of_taken)

set_option autoImplicit false

namespace StackGlue

variable {T B G C O X E U P D A : Type}

variable (udp : sockets.UdpMemory X E U P D A)

open sockets.udp.UdpSockets

private theorem socket_udp_loops_eq
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (host : fictionet_layer_tcp.Tcp T B G C O) (quiet : host.reports_owed = false)
    (now : U64) (turn holder : layer.Turn)
    (law : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf c)
    (s : sockets.udp.UdpSockets X E U P D A) {q : Udp.Host.Run} {ups : List Up'}
    (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp q ups n) :
    ∃ handed s' reports after,
      (∀ single, UdpTaken udp now single false s handed s') ∧ UdpSetAfter udp s s' s'.udp reports ∧
      UdpReportSuffix tcp udp.fictionet_layer_udpmemoryMemoryInst now turn holder
        ⟨host, s.udp⟩ reports ⟨host, s'.udp⟩ ∧
      Sim udp.fictionet_layer_udpmemoryMemoryInst c s'.udp after
        (ups ++ reports.map (fun x => .record x)) n := by
  suffices ∀ rank (state : sockets.udp.UdpSockets X E U P D A)
      (run : Udp.Host.Run) (log : List Up'),
      2 * run.sending.length + run.errors.length = rank →
      Sim udp.fictionet_layer_udpmemoryMemoryInst c state.udp run log n →
      ∃ handed s' reports after,
        (∀ single, UdpTaken udp now single false state handed s') ∧ UdpSetAfter udp state s' s'.udp reports ∧
        UdpReportSuffix tcp udp.fictionet_layer_udpmemoryMemoryInst now turn holder
          ⟨host, state.udp⟩ reports ⟨host, s'.udp⟩ ∧
        Sim udp.fictionet_layer_udpmemoryMemoryInst c s'.udp after
          (log ++ reports.map (fun x => .record x)) n by
    exact this _ s q ups rfl sim
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro state run log rankEq related
    obtain ⟨p, next, result, _, nextRun, step⟩ :=
      pull_sim udp.fictionet_layer_udpmemoryMemoryInst law rows related now facts sendFacts
    have call : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        udp.fictionet_layer_udpmemoryMemoryInst state.udp now = ok (p, next) := result
    have pair := pair_pulls_udp_when_tcp_quiet tcp udp.fictionet_layer_udpmemoryMemoryInst
      now turn holder (s := ⟨host, state.udp⟩) quiet result
    obtain ⟨mid, once, noted⟩ := pull_once_of_pull stored state call
    have reads := noted.udp_eq
    cases p with
    | Nothing =>
      have sameTurn := UdpLayerTop.quiet_pull_turn _ rows related (step.nothing rfl) call
      refine ⟨false, mid, [], nextRun, fun _ => .last once (.inr (by rw [reads]; exact sameTurn)), by rw [reads]; exact noted,
        .done (by rw [reads]; exact pair), by rw [reads]; exact step.sim⟩
    | Taken => exact False.elim (step.not_taken rfl)
    | Up report =>
      have smaller := step.shrinks report rfl
      rw [rankEq] at smaller
      obtain ⟨_, last, rest, after, loops, others, trace, finalSim⟩ :=
        ih _ smaller mid nextRun (log ++ [.record report]) rfl (by rw [reads]; exact step.sim)
      rw [reads] at trace
      refine ⟨_, last, report :: rest, after, fun single => .up once ((loops single).told true), noted.trans others, .step pair trace, ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using finalSim

/-- After the TCP reports run out the typed UDP table drains exactly the
pair's UDP suffix, including the last empty pull. The refusals among the reports
are noted in the entries, and every other field outside the UDP host is unchanged. The resulting host still realizes the UDP run with
all reports in the same order. -/
theorem socket_udp_pull_all_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (host : fictionet_layer_tcp.Tcp T B G C O) (quiet : host.reports_owed = false)
    (now : U64) (turn holder : layer.Turn)
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (law : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rowLaw : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf c)
    (s : sockets.udp.UdpSockets X E U P D A) {q : Udp.Host.Run} {ups : List Up'}
    (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp q ups n) :
    ∃ handed s' reports after,
      pull_all udp s now = ok (handed, s') ∧ UdpSetAfter udp s s' s'.udp reports ∧
      UdpReportSuffix tcp udp.fictionet_layer_udpmemoryMemoryInst now turn holder
        ⟨host, s.udp⟩ reports ⟨host, s'.udp⟩ ∧
      Sim udp.fictionet_layer_udpmemoryMemoryInst c s'.udp after
        (ups ++ reports.map (fun x => .record x)) n := by
  obtain ⟨handed, s', reports, after, loops, noted, trace, related⟩ :=
    socket_udp_loops_eq udp stored tcp host quiet now turn holder law rowLaw sendFacts s sim
  refine ⟨handed, s', reports, after, udpSockets_pull_all_of_taken sim.count ?_ (loops _), noted, trace, related⟩
  rintro rfl
  exact udp_first_reads _ rowLaw sim

#print axioms socket_udp_pull_all_eq

end StackGlue
