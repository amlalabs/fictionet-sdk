import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Effect.Header
import LinkLayer.Effect.WrapResolved
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.StationSend.Lookup

/-! The IP payload boundary through a literal native Link header and wrap. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)
open LinkLayerState (ArrayLink)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A successful native Link header gives the exact payload offset of the
returned medium, even when it records a neighbour hint. -/
theorem native_link_header_payload_offset {before staged : ArrayLink}
    {rq : fictionet_interface_packets.Frame U32}
    {hd : layer.Header fictionet_interface_frames.Device}
    (header : linkTakes.LayerInst.header before rq = ok (.Now hd, staged)) :
    hd.len.val = (match staged.medium with | .Ethernet => 14 | .Ip => 0) := by
  have answer := LinkEffect.header_answer_of_ok linkMem before staged rq _ header
  have decided := (LinkEffect.header_effect linkMem before rq _).mp answer
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem before rq = _ at header
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at header
  obtain ⟨⟨choice, returned⟩, prep, ran⟩ := Library.bind_ok_inv header
  have stagedEq : returned = staged := by cases choice <;> simp_all
  subst returned
  have medium : staged.medium = before.medium := by
    rcases LinkEffect.prepare_header_frame linkMem before staged rq choice prep with same | ⟨slot, remembered⟩
    · rw [same]
    · rw [remembered.frame]
  rw [medium]
  cases decided with
  | bare _ _ ip => rw [ip]; rfl
  | v4 _ eth _ sent => cases sent; simp [eth, LinkEffect.resolvedHeader, HEADER]
  | v6 _ _ eth _ sent => cases sent; simp [eth, LinkEffect.resolvedHeader, HEADER]

private theorem ethernet_header_keeps_payload {input output : Slice U8}
    {dst src : Std.Array U8 6#usize} {kind : U16}
    (room : 14 ≤ input.length)
    (wrote : write_header input dst src kind = ok output) :
    output.length = input.length ∧ output.val.drop 14 = input.val.drop 14 := by
  obtain ⟨written, actual, bytes⟩ := Library.ok_of_spec
    (LinkStationSend.write_header_spec input dst src kind room)
  cases Library.ok_inj (actual.symm.trans wrote)
  let head := dst.val ++ src.val ++ (core.num.U16.to_be_bytes kind).val
  have headLen : head.length = 14 := by
    simp only [head, List.length_append, dst.property, src.property,
      (core.num.U16.to_be_bytes kind).property]
    rfl
  change output.val = head ++ input.val.drop 14 at bytes
  constructor
  · change output.val.length = input.val.length
    rw [bytes, List.length_append, headLen, List.length_drop]
    exact Nat.add_sub_of_le room
  · rw [bytes, List.drop_left' headLen]

/-- The literal native wrap preserves the input length and the bytes beyond
the prepared Link header. The IPv6 neighbour update is part of the same wrap. -/
theorem native_link_wrap_keeps_payload {staged after : ArrayLink}
    {now : U64} {rq : fictionet_interface_packets.Frame U32} {input output : Slice U8}
    {offset : Nat} (offsetOf : offset = (match staged.medium with | .Ethernet => 14 | .Ip => 0))
    (room : offset ≤ input.length)
    (wrapped : linkTakes.LayerInst.wrap staged now rq input = ok (after, output)) :
    output.length = input.length ∧ output.val.drop offset = input.val.drop offset := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
    linkMem staged now rq input = _ at wrapped
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at wrapped
  cases medium : staged.medium with
  | Ip =>
    simp only [medium, bind_ok, uncurry_apply_pair, ↓reduceIte] at wrapped
    cases (Library.ok_pair_inj wrapped).2
    exact ⟨rfl, rfl⟩
  | Ethernet =>
    simp only [medium, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at wrapped
    obtain ⟨⟨dest, next⟩, _, wrapped⟩ := Library.bind_ok_inv wrapped
    simp only [uncurry_apply_pair] at wrapped
    cases dest with
    | none =>
      cases (Library.ok_pair_inj wrapped).2
      exact ⟨rfl, rfl⟩
    | some mac =>
      have exactOffset : offset = 14 := by simpa only [medium] using offsetOf
      rw [exactOffset] at room ⊢
      cases LinkEffect.wrap_resolved_to_run linkMem wrapped with
      | bare => exact ⟨rfl, rfl⟩
      | v4 _ _ _ wrote => exact ethernet_header_keeps_payload room wrote
      | v6 _ _ _ _ wrote => exact ethernet_header_keeps_payload room wrote

/-- Pair the prepared Link header with the literal wrap using the same
request and the header's returned Link state. -/
theorem native_link_prepared_wrap_keeps_payload {before staged after : ArrayLink}
    {now : U64} {rq : fictionet_interface_packets.Frame U32} {input output : Slice U8}
    {hd : layer.Header fictionet_interface_frames.Device}
    (header : linkTakes.LayerInst.header before rq = ok (.Now hd, staged))
    (room : hd.len.val ≤ input.length)
    (wrapped : linkTakes.LayerInst.wrap staged now rq input = ok (after, output)) :
    output.length = input.length ∧ output.val.drop hd.len.val = input.val.drop hd.len.val :=
  native_link_wrap_keeps_payload (native_link_header_payload_offset header) room wrapped

#print axioms native_link_header_payload_offset
#print axioms native_link_wrap_keeps_payload
#print axioms native_link_prepared_wrap_keeps_payload

end StackGlue.Poll
