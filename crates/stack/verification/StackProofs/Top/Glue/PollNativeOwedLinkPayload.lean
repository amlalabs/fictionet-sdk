import LinkLayer.Top.HeaderLength
import LinkLayer.Top.StationKept
import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Effect.Wrap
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
  rw [(LinkLayerTop.StationLater.header header).medium]
  exact LinkLayerTop.header_len header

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
  cases LinkEffect.wrap_to_run linkMem wrapped with
  | bare _ | unknown _ _ => exact ⟨rfl, rfl⟩
  | resolved medium _ wrote =>
    rw [medium] at offsetOf
    subst offsetOf
    cases LinkEffect.wrap_resolved_to_run linkMem wrote with
    | bare => exact ⟨rfl, rfl⟩
    | v4 _ _ _ wrote => exact ethernet_header_keeps_payload room wrote
    | v6 _ _ _ _ wrote => exact ethernet_header_keeps_payload room wrote

#print axioms native_link_header_payload_offset
#print axioms native_link_wrap_keeps_payload

end StackGlue.Poll
