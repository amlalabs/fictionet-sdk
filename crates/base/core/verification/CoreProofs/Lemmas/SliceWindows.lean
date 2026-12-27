import Library

/-! # Writing into the front of a slice, and into its rest -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace SliceWindows

/-- The first `n` octets of `src` go to the front of `dst`. -/
theorem front_copied (dst src : Slice U8) (n : Usize) (inDst : n.val ≤ dst.length) (inSrc : n.val ≤ src.length) :
    ∃ window back part copied,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) dst { «end» := n } =
        ok (window, back) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) src { «end» := n } = ok part ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 window part = ok copied ∧
      (back copied).val = src.val.take n.val ++ dst.val.drop n.val := by
  obtain ⟨⟨window, back⟩, put, _, windowLen, write⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := n } : core.ops.range.RangeTo Usize) dst inDst)
  obtain ⟨part, cut, partVal, partLen⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := n } : core.ops.range.RangeTo Usize) src inSrc)
  obtain ⟨copied, copy, same⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 window part (windowLen.trans partLen.symm))
  rw [same] at copy
  refine ⟨window, back, part, part, put, cut, copy, ?_⟩
  have fits : n.val ≤ dst.val.length := inDst
  have long : n.val ≤ src.val.length := inSrc
  rw [write, partVal]
  simp [List.setSlice!, List.slice, min_eq_left long, min_eq_left fits]

/-- The rest of `dst` from `a` on, and what `dst` is once `part` was written there. -/
theorem rest_window (dst : Slice U8) (a : Usize) (inside : a.val ≤ dst.length) :
    ∃ window back,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) dst { start := a } =
        ok (window, back) ∧
      window.val = dst.val.drop a.val ∧ window.length = dst.length - a.val ∧
      ∀ part : Slice U8, part.length = window.length → (back part).val = dst.val.take a.val ++ part.val := by
  obtain ⟨⟨window, back⟩, put, windowVal, windowLen, write⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      ({ start := a } : core.ops.range.RangeFrom Usize) dst inside)
  refine ⟨window, back, put, windowVal, windowLen, fun part same => ?_⟩
  have size : part.val.length = dst.val.length - a.val := same.trans windowLen
  have fits : a.val ≤ dst.val.length := inside
  rw [write]
  change dst.val.setSlice! a.val part.val = _
  simp only [List.setSlice!]
  rw [show min part.val.length (dst.val.length - a.val) = part.val.length by omega, List.take_length,
    List.drop_eq_nil_of_le (by omega), List.append_nil]

/-- `first` at the front of `out`, then what fits of `second` after it, is what fits of the two in a row. -/
theorem runs_joined {first second out : List U8} {b : Nat} :
    (first ++ out.drop first.length).take first.length ++
        (second.take b ++ ((first ++ out.drop first.length).drop first.length).drop b) =
      (first ++ second).take (first.length + b) ++ out.drop (first.length + b) := by
  rw [List.take_left, List.drop_left, List.take_length_add_append, List.drop_drop, List.append_assoc]

end SliceWindows
