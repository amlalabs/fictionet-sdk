import StackProofs.Top.Glue.PollReturnsUdpDrain
import UdpLayer.Top.Returns
import StackProofs.Top.Glue.PollReturnsSteps
import TcpLayer.Top.Join.ResolutionSettleMeets
import StackProofs.Top.Glue.SocketUdpDrains
import TcpLayer.Top.Calls.FailedV6

/-! # A failed IPv6 lookup is told to both transports

TCP fails the connections that wait for it. UDP takes back each datagram that waited for it, one at
a time, and the loop notes the error on each socket. The loop is the drain of UDP's refusals, which ends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one : p.TcpTable}
local notation "UdpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst

theorem TcpTableLive.failed_v6 (live : TcpTableLive p m one) (now : U64) (hop : U128) (some_ : hop ≠ 0#u128) :
    ∃ next, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host now hop = ok next ∧
        TcpTableLive p m { one with host := next } := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨next, _, run, after, _⟩ := TcpLayerTopJoin.tcp_resolution_failed_with_settle now hop some_ rel
  suffices own : ∃ host, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host now hop = ok host ∧ tcpAtMtu host m.base.mtu = next by
    obtain ⟨host, own, rfl⟩ := own
    exact ⟨host, own, _, _, after⟩
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
    p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu one.host m.base.mtu) now hop = ok next at run
  obtain ⟨frame, reads⟩ := TcpLayerTop.failed_v6_frame run
  exact ⟨_, reads one.host rfl rfl, frame.symm⟩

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
  obtain ⟨udp, fails, reads⟩ := udp_failed_v6_reads p.storage.udpLayer.metas p.storage.udpLayer.payload
    p.storage.udpLayer.rows tables.udp now hop
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
    p.udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp now hop = ok udp at fails
  obtain ⟨_, _, pulls, after, _⟩ := udp_send_error_drain_returns p.storage.udpLayer now reads
  obtain ⟨last, loop, rfl⟩ := report_loop_of_pulls (p := p) pulls { ss.udp with udp } ss.arrived_changed rfl
  unfold sockets.upper.SocketSet.report_failed_v6
  rw [tells, Std.bind_ok, fails, Std.bind_ok, loop, Std.bind_ok]
  exact ⟨_, rfl, live, after⟩

#print axioms TcpTableLive.failed_v6
#print axioms failed_lookup_returns

end StackGlue.Poll
