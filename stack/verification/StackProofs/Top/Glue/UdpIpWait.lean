import StackProofs.Top.Driven.PrepareLower
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone
import StackProofs.Effect.Tx.PrepareUdpEth
import FictionetStack.Groups.tx_Stack_prepare_udp_eth

/-! # UDP preparation waiting on the IP layer -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTakes linkTold networkTakes ifacePrepare)
open StackEffect.Tx (ipMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- When IP asks UDP to wait, the fast Ethernet preparation and the join
make the same IP request and defer the same UDP offer. This case assumes
the next lower prepare is idle, so there is no lower frame to emit first. -/
theorem prepare_udp_eth_ip_wait_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O) (ip : _)
    (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (turn : s.turn = .Second)
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, .Nothing⟩))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (some offer, offered))
    (wait : (ipLayer R MB).header s.ip offer.requested = ok (.Later, s.ip))
    (want : (ipLayer R MB).want s.ip s.last_now offer.requested = ok ip)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6 ⟨s.link, ip, .Nothing⟩ offer.requested =
      ok (none, ⟨s.link, ip, .Nothing⟩))
    (quietNext : (networkTakes R MB).LayerInst.prepare ⟨s.link, ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, ip, .Nothing⟩))
    (deferSend : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      udp offered s.last_now = ok next) :
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with ip, turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (none, ⟨⟨s.link, ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Nothing⟩) := by
  have networkWait :
      layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, .Nothing⟩ offer.requested =
      ok (.Later, ⟨s.link, s.ip, .Nothing⟩) := by
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [wait, bind_ok]
    simp only [bind_ok, uncurry_apply_pair]
  have networkWant :
      layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, .Nothing⟩ s.last_now offer.requested =
      ok ⟨s.link, ip, .Nothing⟩ := by
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [wait, bind_ok]
    simp only [uncurry_apply_pair]
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      (ipMem R MB) s.ip s.last_now offer.requested = _ at want
    rw [want, bind_ok]
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = _ at wait
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      (ipMem R MB) s.ip s.last_now offer.requested = _ at want
    unfold ipMem at wait want
    exact (StackEffect.Tx.PrepareUdpEth.later prepared wait want deferSend).run
  · unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [quiet, bind_ok]
    dsimp only [uncurry_apply_pair]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
      layer.prepare_lower
    change layer.Chain.Insts.Fictionet_coreLayerLayer.prepare (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, ip, .Nothing⟩ s.last_now = _ at quietNext
    change layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, ip, .Nothing⟩ offer.requested = _ at noResolution
    simp only [turn, prepared, deferSend, networkWait, networkWant, noResolution, quietNext, bind_ok, uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte]

#print axioms prepare_udp_eth_ip_wait_eq

end StackGlue
