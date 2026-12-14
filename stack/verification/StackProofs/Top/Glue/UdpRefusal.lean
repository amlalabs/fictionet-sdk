import StackProofs.Top.Driven.PrepareLower
import LinkLayer.Effect.Header
import IpLayer.Top.Rfc.PreparedRefusal
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth

/-! # A lower refusal while preparing UDP on Ethernet -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core fictionet_layer_link

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTakes linkTold networkTakes ifacePrepare)
open StackEffect.Tx (ipMem linkMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}

private theorem joined_udp_refusal
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (why : fictionet_interface_datagrams.SendRefusal)
    (turn : s.turn = .Second)
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, .Nothing⟩))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (some offer, offered))
    (networkRefused :
      layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, .Nothing⟩ offer.requested =
      ok (.Never why, ⟨s.link, s.ip, .Nothing⟩))
    (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      udp offered s.last_now why = ok next) :
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (none, ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Nothing⟩) := by
  unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [quiet, bind_ok]
  dsimp only [uncurry_apply_pair]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent
    layer.prepare_lower
  change layer.Chain.Insts.Fictionet_coreLayerLayer.prepare (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, .Nothing⟩ s.last_now = _ at quiet
  simp only [turn, prepared, unsent, networkRefused, quiet, bind_ok, uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte]

/-- An idle lower chain passes the IP refusal to UDP once and passes the
transport turn to TCP in both preparations. -/
theorem prepare_udp_eth_ip_refused_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (why : fictionet_interface_datagrams.SendRefusal)
    (turn : s.turn = .Second)
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, .Nothing⟩))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (some offer, offered))
    (refused : (ipLayer R MB).header s.ip offer.requested = ok (.Never why, s.ip))
    (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      udp offered s.last_now why = ok next) :
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (none, ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Nothing⟩) := by
  have networkRefused :
      layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, .Nothing⟩ offer.requested =
      ok (.Never why, ⟨s.link, s.ip, .Nothing⟩) := by
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [refused, bind_ok]
    simp only [bind_ok, uncurry_apply_pair]
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = _ at refused
    unfold ipMem at refused
    unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
    simp only [prepared, refused, unsent, bind_ok, uncurry_apply_pair]
  · exact joined_udp_refusal tcp udp s t u offered next holder outer offer why turn quiet prepared networkRefused unsent

/-- Both paths pass UDP the same Link refusal after converting its packet
limit to a transport limit using the selected IP header. -/
theorem prepare_udp_eth_link_refused_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u offered next : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (why reported : fictionet_interface_datagrams.SendRefusal)
    (turn : s.turn = .Second)
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, .Nothing⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, .Nothing⟩))
    (prepared : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp u s.last_now = ok (some offer, offered))
    (header : layer.Header (fictionet_interface_packets.Frame U32))
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (refused : Link.prepare_header linkMem s.link header.requested = ok (.Never why, s.link))
    (headerBound : header.len.val ≤ U32.max)
    (refusal : tx.transport_refusal why header.len = ok reported)
    (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      udp offered s.last_now reported = ok next) :
    tx.Stack.prepare_udp_eth udp s u = ok (.Retry, { s with turn := .First }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩ s.last_now =
      ok (none, ⟨⟨s.link, s.ip, .Nothing⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, holder⟩, .Nothing⟩) := by
  obtain ⟨fast, joined⟩ := LinkEffect.send_to_header linkMem s.link header.requested
    (.Never why) s.link refused
  change Link.send_to linkMem s.link header.requested = ok (.Never why, s.link) at fast
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested =
    ok (.Never why, s.link) at joined
  have converts :
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.forward_prepared_refusal
        (ipMem R MB) s.ip why header.len = ok reported := by
    rw [← refusal]
    cases why with
    | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => rfl
    | TooLarge limit =>
      obtain ⟨len32, lenCall, lenValue⟩ := IpLayerDatagramLength.length_val header.len
      have lenCast : len32 = UScalar.cast .U32 header.len := by
        apply UScalar.eq_of_val_eq
        have maxValue : U32.max = 4294967295 := U32.max_eq
        have fits : header.len.val < 2 ^ UScalarTy.U32.numBits := by
          simp only [UScalarTy.U32_numBits_eq]
          omega
        rw [lenValue, Nat.min_eq_left (maxValue ▸ headerBound), UScalar.cast_val_eq,
          Nat.mod_eq_of_lt fits]
      unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.forward_prepared_refusal
        tx.transport_refusal
      simp only [lenCall, bind_ok, lift, lenCast]
  have networkRefused :
      layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, .Nothing⟩ offer.requested =
      ok (.Never reported, ⟨s.link, s.ip, .Nothing⟩) := by
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ready, bind_ok]
    simp only [uncurry_apply_pair]
    simp only [joined, bind_ok, uncurry_apply_pair, converts]
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip offer.requested = _ at ready
    unfold ipMem at ready
    unfold linkMem at fast
    unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
    simp only [prepared, ready, fast, refusal, unsent, bind_ok, uncurry_apply_pair]
  · exact joined_udp_refusal tcp udp s t u offered next holder outer offer reported turn quiet prepared networkRefused unsent

#print axioms prepare_udp_eth_ip_refused_eq
#print axioms prepare_udp_eth_link_refused_eq

end StackGlue
