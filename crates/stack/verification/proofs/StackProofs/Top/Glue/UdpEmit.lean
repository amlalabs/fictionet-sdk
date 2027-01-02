import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Driven.EmitLower
import FictionetStack.Groups.tx_Stack_emit_udp_ip

/-! # Emitting a prepared UDP packet on a bare IP link -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_core

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (ifaceEmit networkTakes)

variable {im : IpMemory} {T B G C O X U P D A : Type}

/-- The hand emitter and the joined emitter use the same payload slice and
IP wrapper, write identical bytes, and advance the turn to TCP. -/
theorem emit_udp_ip_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : stackOn! lm im) (t : fictionet_layer_tcp.Tcp T B G C O)
    (u next : fictionet_layer_udp.Udp X U P D A)
    (turn offered holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (plan : tx.IpPlan) (input payload body packet : Slice U8)
    (putPayload putPacket : Slice U8 → Slice U8) (ip : _)
    (selected : offered = .Second)
    (head : plan.hdr_len ≤ plan.total) (room : plan.total ≤ input.len)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
      { start := plan.hdr_len, «end» := plan.total } = ok (payload, putPayload))
    (emitted : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
      udp u s.last_now payload = ok (next, body))
    (prefixPacket : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) (putPayload body)
      { «end» := plan.total } = ok (packet, putPacket))
    (wire : Slice U8)
    (wrapped : (StackDriven.Prepare.ipLayer im).wrap s.ip s.last_now plan.request packet = ok (ip, wire))
    (networkWrap : (networkTakes lm im).LayerInst.wrap ⟨s.link, s.ip, inner⟩ s.last_now plan.request packet =
      ok (⟨s.link, ip, inner⟩, wire))
    (exactGrant : plan.total = (putPacket wire).len) :
    tx.Stack.emit_udp_ip lm.mem im.mem udp s u plan input = ok ({ s with ip := ip, turn := .First }, next, putPacket wire) ∧
    ifaceEmit tcp udp lm im
      ⟨⟨s.link, s.ip, inner⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, offered, holder⟩,
        .Upper plan.hdr_len plan.request plan.total⟩ s.last_now input =
      ok (⟨⟨s.link, ip, inner⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, next, fictionet_layer_udp.PROTOCOL, .First, offered, holder⟩,
        .Nothing⟩, putPacket wire) := by
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap
      (StackEffect.Tx.ipMem im) s.ip s.last_now plan.request packet = _ at wrapped
    unfold StackEffect.Tx.ipMem at wrapped
    unfold tx.Stack.emit_udp_ip
    simp only [head, room, decide_true, Bool.and_self, ↓reduceIte, part, emitted,
      prefixPacket, wrapped, bind_ok, uncurry_apply_pair]
  · unfold ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit layer.emit_through
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit
    change layer.Chain.Insts.Fictionet_coreLayerLayer.wrap (StackDriven.Prepare.ipTakes im)
      (StackDriven.Prepare.ipLayer im) lm.takes StackDriven.Prepare.linkTold
      (StackDriven.Prepare.ipLearns im) ⟨s.link, s.ip, inner⟩ s.last_now plan.request packet = _ at networkWrap
    have noPadding : ¬ plan.total < (putPacket wire).len := by rw [exactGrant]; exact lt_irrefl _
    simp only [part, selected, emitted, prefixPacket, networkWrap, noPadding, bind_ok,
      uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

#print axioms emit_udp_ip_eq

end StackGlue
