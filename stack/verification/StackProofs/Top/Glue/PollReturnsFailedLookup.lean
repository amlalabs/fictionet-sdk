import StackProofs.Top.Glue.PollReturnsUdpDrain
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Top.Glue.PollPublicPollJoinRxTcp
import StackProofs.Top.Glue.SocketUdpDrains

/-! # A failed IPv6 lookup is told to both transports

TCP fails the connections that wait for it. UDP takes back each datagram that waited for it, one at
a time, and the loop notes the error on each socket. The loop is the drain of UDP's refusals, which ends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one : p.TcpTable}
local notation "UdpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst

theorem TcpTableLive.failed_v6 (live : TcpTableLive p m one) (now hop : U64) (some_ : hop ≠ 0#u64) :
    ∃ next, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host now hop = ok next ∧
        TcpTableLive p m { one with host := next } := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨next, _, run, after⟩ := tcp_lookup_failed_grows now hop some_ rel
  suffices own : ∃ host, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host now hop = ok host ∧ tcpAtMtu host m.base.mtu = next by
    obtain ⟨host, own, rfl⟩ := own
    exact ⟨host, own, _, _, after⟩
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
    p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu one.host m.base.mtu) now hop = ok next at run
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 at run ⊢
  dsimp only [tcpAtMtu] at run
  obtain ⟨count, counts, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨rows, owed⟩, loop, run⟩ := Library.bind_ok_inv run
  rw [counts, Std.bind_ok, loop, Std.bind_ok]
  exact ⟨_, rfl, Library.ok_inj run⟩

section Udp

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}

/-- UDP fails the sockets that wait for the lookup, and takes one of their datagrams back. -/
private theorem udp_failed_reads (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize}
    {u : Udp UM U P Rows Addr} (table : UdpTableReads mem n u) (now hop : U64) :
    ∃ next, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem u now hop = ok next ∧
      UdpTableReads mem n next := by
  obtain ⟨after, read, count, run⟩ := failed_resolution_effect mem laws u now hop n table.count
  have marked : UdpTableReads mem n { u with rows := after } := by
    refine ⟨count, fun i sock inside row => ?_, table.addresses, table.bootstrap⟩
    rw [read i inside] at row
    obtain ⟨o, old, row⟩ := Library.bind_ok_inv row
    cases o with
    | none => cases Library.ok_inj row
    | some before =>
      obtain rfl := Option.some.inj (Library.ok_inj row)
      obtain ⟨es, met, pay, view⟩ := table.views i before inside old
      have alike : (markResolutionFailed hop before).tx = before.tx := by
        unfold markResolutionFailed; split <;> (try split) <;> rfl
      exact ⟨es, met, pay, by rw [alike]; exact view⟩
  cases owed : u.send_error with
  | none =>
    obtain ⟨next, queued, scanned⟩ := udp_queue_failed_scanned laws marked owed
    exact ⟨next, run.trans queued, scanned.table⟩
  | some _ =>
    refine ⟨{ u with rows := after }, run.trans ?_, marked⟩
    unfold Udp.queue_failed_v6
    simp [owed, core.option.Option.is_some]

end Udp

/-- The loop follows UDP's own pulls to where they end. -/
private theorem report_loop_of_pulls {now : U64} {u out : Udp p.UM p.U p.P p.Rows p.Addr} {reports : List Ab}
    (pulls : UdpRefusalPulls UdpMem now u reports out) : ∀ (table : p.UdpTable) (changed : Bool), table.udp = u →
    ∃ last, sockets.upper.SocketSet.report_failed_v6_loop p.udp table changed now = ok last ∧
      (udpSetOfFailed last).udp = out := by
  induction pulls with
  | done owed =>
    rintro table changed rfl
    obtain ⟨last, run⟩ : ∃ last, sockets.upper.SocketSet.report_failed_v6_loop p.udp table changed now = ok last := by
      rw [sockets.upper.SocketSet.report_failed_v6_loop.eq_def]
      simp only [owed, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨⟨_, pulls, _⟩, _⟩ := report_failed_v6_loop_drained run
    exact ⟨last, run, (pulls.idle owed).2⟩
  | step owed pull _ ih =>
    rintro table changed rfl
    obtain ⟨mid, once, first⟩ := pull_once_of_pull p.storage.udpEntries table pull
    obtain ⟨last, run, ends⟩ := ih mid true first.udp_eq
    refine ⟨last, ?_, ends⟩
    rw [sockets.upper.SocketSet.report_failed_v6_loop.eq_def]
    simp only [owed, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, once, Std.bind_ok, uncurry_apply_pair]
    exact run

theorem failed_lookup_returns (p : PublicProfile) : FailedLookupReturns p := fun {m ss} now hop some_ tables => by
  obtain ⟨tcp, tells, live⟩ := tables.tcp.failed_v6 now hop some_
  obtain ⟨udp, fails, reads⟩ := udp_failed_reads (udpRowsOkOfLawful p.storage.udpLayer.rows) tables.udp now hop
  obtain ⟨_, _, pulls, after, _⟩ := udp_send_error_drain_returns (udpRowsOkOfLawful p.storage.udpLayer.rows) now reads
  obtain ⟨last, loop, rfl⟩ := report_loop_of_pulls (p := p) pulls { ss.udp with udp } ss.arrived_changed rfl
  unfold sockets.upper.SocketSet.report_failed_v6
  rw [tells, Std.bind_ok, fails, Std.bind_ok, loop, Std.bind_ok]
  exact ⟨_, rfl, live, after⟩

#print axioms TcpTableLive.failed_v6
#print axioms failed_lookup_returns

end StackGlue.Poll
