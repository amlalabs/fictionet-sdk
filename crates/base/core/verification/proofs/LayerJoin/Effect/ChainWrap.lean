module
public import LayerJoin.ChainIngress
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_header
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_wrap
import all FictionetCore.Groups.layer_header_through
import all FictionetCore.Groups.layer_wrap_through
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a chain's `header` and `wrap` on a unit that goes

The upper layer's header, and the lower layer's for what the upper one asks of it. Then the upper layer wraps behind the
lower layer's room, and the lower layer wraps the whole. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' N KL KU Lesson : Type}
  {above : layer.Layer U Rq' Rq N} {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson} {s after : layer.Chain L U Rq' Rq N} {rq : Rq'}

local notation "joined" => layer.Chain.Insts.Fictionet_coreLayerTakes up above lo tells learns

/-- The header of a chain is that of the lower layer for the unit of the upper one, and holds both. -/
theorem chain_header_now {hd : layer.Header Rd}
    (run : (joined).LayerInst.header s rq = ok (.Now hd, after)) :
    ∃ inner outer, above.header s.upper rq = ok (.Now inner, after.upper) ∧
      lo.LayerInst.header s.lower inner.requested = ok (.Now outer, after.lower) ∧ hd.requested = outer.requested ∧
      hd.len.val = outer.len.val + inner.len.val ∧
      (hd.least = outer.least ∨ outer.least.val ≤ hd.least.val ∧ hd.least.val = outer.len.val + inner.least.val) := by
  simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through] at run
  obtain ⟨⟨_, _, _⟩, run, same⟩ := Counted.bind_ok_inv run
  obtain ⟨⟨answer, _⟩, upper, run⟩ := Counted.bind_ok_inv run
  cases answer with
  | Later | Never => cases Result.ok_injective run; cases Result.ok_injective same
  | Now inner =>
    obtain ⟨⟨answer, _⟩, lower, run⟩ := Counted.bind_ok_inv run
    cases answer with
    | Later => cases Result.ok_injective run; cases Result.ok_injective same
    | Never => obtain ⟨_, _, run⟩ := Counted.bind_ok_inv run; cases Result.ok_injective run; cases Result.ok_injective same
    | Now outer =>
      obtain ⟨least, leastRun, run⟩ := Counted.bind_ok_inv run
      obtain ⟨len, lenRun, run⟩ := Counted.bind_ok_inv run
      have leastIs := UScalar.add_equiv outer.len inner.least
      have lenIs := UScalar.add_equiv outer.len inner.len
      rw [leastRun] at leastIs
      rw [lenRun] at lenIs
      split at run <;> cases Result.ok_injective run <;> cases Result.ok_injective same
      · exact ⟨inner, outer, upper, lower, rfl, lenIs.2.1, .inr ⟨by scalar_tac, leastIs.2.1⟩⟩
      · exact ⟨inner, outer, upper, lower, rfl, lenIs.2.1, .inl rfl⟩

/-- Both layers wrap a unit when their headers leave them as they are. -/
theorem chain_wrap_now {now : U64} {inner : layer.Header Rq} {outer : layer.Header Rd} {out wire : Slice U8}
    (upper : above.header s.upper rq = ok (.Now inner, s.upper))
    (lower : lo.LayerInst.header s.lower inner.requested = ok (.Now outer, s.lower)) (room : outer.len.val ≤ out.length)
    (run : (joined).LayerInst.wrap s now rq out = ok (after, wire)) :
    ∃ packet framed, above.wrap s.upper now rq (out.drop outer.len) = ok (after.upper, packet) ∧
      framed.val = out.val.setSlice! outer.len.val packet.val ∧
      lo.LayerInst.wrap s.lower now inner.requested framed = ok (after.lower, wire) := by
  obtain ⟨back, part, puts⟩ := index_from out outer.len room
  simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.wrap, layer.wrap_through, upper, lower, bind_ok, uncurry_apply_pair, part,
    Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] at run
  obtain ⟨⟨_, _, _⟩, run, same⟩ := Counted.bind_ok_inv run
  obtain ⟨⟨_, packet⟩, wrote, run⟩ := Counted.bind_ok_inv run
  obtain ⟨⟨_, _⟩, framed, run⟩ := Counted.bind_ok_inv run
  cases Result.ok_injective run
  cases Result.ok_injective same
  exact ⟨packet, back packet, wrote, puts packet, framed⟩

end Calls
end Machines
