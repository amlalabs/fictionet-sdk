import StackProofs.Effect.Sockets.FailedV6
import UdpLayer.Top.Returns
import StackProofs.Top.Glue.PollReturnsSteps
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Calls.FailedV6

/-! # A failed IPv6 lookup is told to both transports

TCP fails the connections that wait for it. UDP marks the datagrams that wait for it, and its next pulls take them
back. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one : p.TcpTable}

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

theorem failed_lookup_returns (p : PublicProfile) : FailedLookupReturns p := fun {m ss} now hop some_ tables => by
  obtain ⟨tcp, tells, live⟩ := tables.tcp.failed_v6 now hop some_
  obtain ⟨udp, fails, reads⟩ := udp_failed_v6_reads p.storage.udpLayer.metas p.storage.udpLayer.payload
    p.storage.udpLayer.rows tables.udp now hop
  exact ⟨_, StackEffect.socket_failed_v6_iff.mpr ⟨_, _, tells, fails, rfl⟩, live, reads⟩

#print axioms TcpTableLive.failed_v6
#print axioms failed_lookup_returns

end StackGlue.Poll
