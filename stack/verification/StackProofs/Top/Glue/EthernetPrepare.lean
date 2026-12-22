import StackProofs.Top.Driven.IfaceChain
import LinkLayer.Effect.Header
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone
import StackProofs.Effect.Tx.PrepareUdpEth
import FictionetStack.Groups.tx_Stack_prepare_udp_eth

/-! # Ready UDP Ethernet preparation on the fast path and the full join -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ipTakes ipLayer ipLearns linkTakes linkTold networkTakes ifacePrepare)
open StackEffect.Tx (ipMem linkMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- The translated fast and joined Ethernet prepares use the same resolved
Link state, UDP choice, transport turn, offsets, and padding. The glue's MAC is
the destination that the shared Link preparation read. -/
theorem prepare_udp_eth_ready_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (inner nextInner : layer.Pending (fictionet_interface_packets.Frame U32))
    (offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (ipHeader : layer.Header (fictionet_interface_packets.Frame U32)) (link ip : _)
    (mac : Std.Array U8 6#usize) (offset total : Usize)
    (udpTurn : s.turn = .Second)
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (some offer, next))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now ipHeader, ip))
    (linkReady : Link.prepare_header linkMem s.link ipHeader.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER)
    (ipLeast : HEADER + ipHeader.least = ok HEADER)
    (headerLength : HEADER + ipHeader.len = ok offset)
    (totalLength : offset + offer.len = ok total) :
    let frameLen := if total < MIN_FRAME then MIN_FRAME else total
    tx.Stack.prepare_udp_eth udp s u =
      ok (.Emit ⟨offset, total, frameLen, mac, offer.requested, ipHeader.requested⟩, { s with link, ip }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩,
        ⟨⟨link, ip, nextInner⟩,
          ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
          .Upper offset offer.requested total⟩) := by
  dsimp only []
  obtain ⟨sendTo, linkHeader⟩ := LinkEffect.send_to_header_now linkMem s.link link ipHeader.requested
    HEADER MIN_FRAME mac linkReady
  have header :
      (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
        ok (.Now ⟨offset, (), MIN_FRAME⟩, ⟨link, ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ipReady, bind_ok]
    simp only [linkHeader, ipLeast, headerLength, minFits, ↓reduceIte, bind_ok, uncurry_apply_pair]
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = _ at ipReady
    unfold ipMem at ipReady
    unfold linkMem at sendTo
    cases s
    cases udpTurn
    exact (StackEffect.Tx.PrepareUdpEth.emit prepared ipReady sendTo headerLength totalLength).run
  · unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [quiet, bind_ok]
    dsimp only [uncurry_apply_pair]
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _ at header
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
    simp only [udpTurn, prepared, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      header, totalLength]
    split <;> simp only [bind_ok, uncurry_apply_pair]

#print axioms prepare_udp_eth_ready_eq

end StackGlue
