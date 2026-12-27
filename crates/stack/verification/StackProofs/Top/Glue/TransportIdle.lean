import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_Stack_defer_tcp_eth
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_UdpIpStep_Insts_CoreCloneClone_clone
import FictionetStack.Groups.tx_transport_refusal
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import FictionetStack.Groups.tx_Stack_prepare_udp_eth
import FictionetStack.Groups.tx_Stack_prepare_tcp_eth

/-! # Egress with no offer from either transport -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ifacePrepare networkTakes)

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- When lower preparation is empty, both fast preparations and the full
join preserve the idle turn and keep both transport writebacks. -/
theorem prepare_idle_transports_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB)
    (t nextTcp : fictionet_layer_tcp.Tcp T B G C O)
    (u nextUdp : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (nextNetwork : _)
    (lowerIdle : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, nextNetwork))
    (tcpIdle : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp t s.last_now = ok (none, nextTcp))
    (udpIdle : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (none, nextUdp)) :
    tx.Stack.prepare_tcp_ip tcp s t = ok (.None, s, nextTcp) ∧
    tx.Stack.prepare_udp_ip udp s u = ok (.None, s, nextUdp) ∧
    tx.Stack.prepare_tcp_eth tcp s t = ok (.None, s, nextTcp) ∧
    tx.Stack.prepare_udp_eth udp s u = ok (.None, s, nextUdp) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩,
       ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩
      s.last_now =
      ok (none, ⟨nextNetwork,
        ⟨nextTcp, fictionet_layer_tcp.PROTOCOL, nextUdp, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩,
        .Nothing⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (StackEffect.Tx.PrepareTcpIp.idle tcpIdle).run
  · exact (StackEffect.Tx.PrepareUdpIp.idle udpIdle).run
  · exact (StackEffect.Tx.PrepareTcpEth.idle tcpIdle).run
  · exact (StackEffect.Tx.PrepareUdpEth.idle udpIdle).run
  · unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [lowerIdle, bind_ok]
    dsimp only [uncurry_apply_pair]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
    cases s.turn <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, tcpIdle, udpIdle]

#print axioms prepare_idle_transports_eq

end StackGlue
