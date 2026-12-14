import StackProofs.Top.Driven.EmitLower
import CoreProofs.Lemmas.CountedLength
import FictionetStack.Groups.tx_Stack_emit_tcp_ip

/-! # Emitting a prepared TCP packet on a bare IP link -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ifaceEmit networkTakes)

variable {R MB : Usize} {T B G C O X U P D A : Type}

/-- The hand emitter and the joined emitter use the same payload slice and
IP wrapper, write identical bytes, and advance the turn to UDP. -/
theorem emit_tcp_ip_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : Stack R MB) (t next : fictionet_layer_tcp.Tcp T B G C O)
    (u : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (plan : tx.IpPlan) (input payload body packet : Slice U8)
    (putPayload putPacket : Slice U8 → Slice U8) (ip : _)
    (tcpTurn : s.turn = .First)
    (head : plan.hdr_len ≤ plan.total) (grant : plan.total = input.len)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
      { start := plan.hdr_len, «end» := plan.total } = ok (payload, putPayload))
    (emitted : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      tcp t s.last_now payload = ok (next, body))
    (prefixPacket : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) (putPayload body)
      { «end» := plan.total } = ok (packet, putPacket))
    (wire : Slice U8)
    (wrapped : (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now plan.request packet = ok (ip, wire))
    (networkWrap : (networkTakes R MB).LayerInst.wrap ⟨s.link, s.ip, inner⟩ s.last_now plan.request packet =
      ok (⟨s.link, ip, inner⟩, wire))
    :
    tx.Stack.emit_tcp_ip tcp s t plan input = ok ({ s with ip := ip, turn := .Second }, next, putPacket wire) ∧
    ifaceEmit tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩,
        .Upper plan.hdr_len plan.request plan.total⟩ s.last_now input =
      ok (⟨⟨s.link, ip, inner⟩,
        ⟨next, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        .Nothing⟩, putPacket wire) := by
  have room : plan.total ≤ input.len := le_of_eq grant
  have outLen := (Counted.len_index_mut_range_to prefixPacket).2.2 wire
  have payloadLen := (Counted.len_index_mut_range part).2.2 body
  have exactGrant : plan.total = (putPacket wire).len := by
    apply UScalar.eq_of_val_eq
    simpa only [grant, Slice.len_val] using (outLen.trans payloadLen).symm
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (StackEffect.Tx.ipMem R MB) s.ip s.last_now plan.request packet = _ at wrapped
    unfold StackEffect.Tx.ipMem at wrapped
    unfold tx.Stack.emit_tcp_ip
    simp only [head, room, decide_true, Bool.and_self, ↓reduceIte, part, emitted,
      prefixPacket, wrapped, bind_ok, uncurry_apply_pair]
  · unfold ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit layer.emit_through
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit
    change layer.Chain.Insts.Fictionet_coreLayerLayer.wrap (StackDriven.Prepare.ipTakes R MB)
      (StackDriven.Prepare.ipLayer R MB) StackDriven.Prepare.linkTakes StackDriven.Prepare.linkTold
      (StackDriven.Prepare.ipLearns R MB) ⟨s.link, s.ip, inner⟩ s.last_now plan.request packet = _ at networkWrap
    have noPadding : ¬ plan.total < (putPacket wire).len := by rw [exactGrant]; exact lt_irrefl _
    simp only [part, tcpTurn, emitted, prefixPacket, networkWrap, noPadding, bind_ok,
      uncurry_apply_pair, ↓reduceIte]

#print axioms emit_tcp_ip_eq

end StackGlue
