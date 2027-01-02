import IpLayer.Top.HostWrap
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Driven.EmitLower
import CoreProofs.Lemmas.CountedLength
import FictionetStack.Groups.tx_IpPlan
import FictionetStack.Groups.tx_IpPlan_Insts_CoreCloneClone_clone

/-! # Emitting a prepared TCP packet on a bare IP link -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_core

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (ifaceEmit networkTakes)

variable {im : IpMemory} {T B G C O X U P D A : Type}

/-- Borrowing the entire prefix returns the input. Writing it back at its
original length restores precisely the bytes written through that borrow. -/
private theorem fullPrefix (input : Slice U8) (total : Usize) (full : total = input.len) :
    ∃ back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      input { «end» := total } = ok (input, back) ∧
      ∀ updated : Slice U8, updated.length = input.length → back updated = updated := by
  subst total
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.len_val, le_refl, ↓reduceIte]
  have whole : Slice.from (input.val.slice 0 input.length) (by
      simp [List.slice_zero_j, Slice.length]) = input := by
    apply Slice.ext
    simp [List.slice_zero_j, Slice.length]
  rw [whole]
  refine ⟨_, rfl, ?_⟩
  intro updated same
  apply Slice.ext
  have lengths : updated.val.length = input.val.length := same
  simp [List.setSlice!, lengths]

/-- The hand emitter and the joined emitter use the same payload slice and
IP wrapper, write identical bytes, and advance the turn to UDP. -/
theorem emit_tcp_ip_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : stackOn! lm im) (t next : fictionet_layer_tcp.Tcp T B G C O)
    (u : fictionet_layer_udp.Udp X U P D A)
    (turn offered holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (plan : tx.IpPlan) (input payload body packet : Slice U8)
    (putPayload putPacket : Slice U8 → Slice U8) (ip : _)
    (bare : plan.request.options.len = 0#u8) (selected : offered = .First)
    (head : plan.hdr_len ≤ plan.total) (grant : plan.total = input.len)
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
      { start := plan.hdr_len, «end» := plan.total } = ok (payload, putPayload))
    (emitted : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
      tcp t s.last_now payload = ok (next, body))
    (prefixPacket : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) (putPayload body)
      { «end» := plan.total } = ok (packet, putPacket))
    (wire : Slice U8)
    (wrapped : (StackDriven.Prepare.ipLayer im).wrap s.ip s.last_now plan.request packet = ok (ip, wire))
    (networkWrap : (networkTakes lm im).LayerInst.wrap ⟨s.link, s.ip, inner⟩ s.last_now plan.request packet =
      ok (⟨s.link, ip, inner⟩, wire))
    :
    tx.Stack.emit_tcp_ip lm.mem im.mem tcp s t plan input = ok ({ s with ip := ip, turn := .Second }, next, putPacket wire) ∧
    ifaceEmit tcp udp lm im
      ⟨⟨s.link, s.ip, inner⟩,
        ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, offered, holder⟩,
        .Upper plan.hdr_len plan.request plan.total⟩ s.last_now input =
      ok (⟨⟨s.link, ip, inner⟩,
        ⟨next, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, .Second, offered, holder⟩,
        .Nothing⟩, putPacket wire) := by
  have room : plan.total ≤ input.len := le_of_eq grant
  have outLen := (Counted.len_index_mut_range_to prefixPacket).2.2 wire
  have payloadLen := (Counted.len_index_mut_range part).2.2 body
  have exactGrant : plan.total = (putPacket wire).len := by
    apply UScalar.eq_of_val_eq
    simpa only [grant, Slice.len_val] using (outLen.trans payloadLen).symm
  constructor
  · change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap
      (StackEffect.Tx.ipMem im) s.ip s.last_now plan.request packet = _ at wrapped
    obtain ⟨_, rfl, hostWrapped⟩ := IpLayerTop.wrap_iff.mp wrapped
    replace wrapped := (IpLayerTop.host_wrap_bare_iff bare).mp hostWrapped
    unfold StackEffect.Tx.ipMem at wrapped
    obtain ⟨putFull, full, restores⟩ := fullPrefix input plan.total grant
    have wrote : putFull (putPayload body) = putPayload body :=
      restores _ payloadLen
    have headerFits : plan.hdr_len ≤ input.len := head.trans room
    unfold tx.Stack.emit_tcp_ip
    simp only [headerFits, room, ↓reduceIte, full, part, emitted, wrote,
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
      uncurry_apply_pair, ↓reduceIte]

#print axioms emit_tcp_ip_eq

end StackGlue
