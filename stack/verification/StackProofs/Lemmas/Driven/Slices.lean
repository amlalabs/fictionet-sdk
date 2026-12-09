import Aeneas
import Library

/-! # Slices the driven emits index

The stack's emits hand a layer a range of the frame buffer
(`out[..n]`, `out[a..b]`) and write the layer's octets back. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackDriven

/-- `out[..n]` with `n` the whole length is `out`, and writing back a slice
of that length gives it. -/
theorem index_mut_upto_all {out : Slice U8} {n : Usize} (hn : n.val = out.length)
    {s : Slice U8} {back : Slice U8 → Slice U8}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
      { «end» := n } = ok (s, back)) :
    s = out ∧ ∀ s' : Slice U8, s'.length = out.length → back s' = s' := by
  have bound : n.val ≤ out.length := by omega
  obtain ⟨⟨part, back'⟩, sliced, hval, -, hback⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := n } : core.ops.range.RangeTo Usize) out bound)
  change core.slice.index.SliceIndexRangeToUsizeSlice.index_mut _ _ = _ at h
  rw [h] at sliced
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj sliced
  refine ⟨?_, fun s' hs' => ?_⟩
  · apply (Slice.eq_iff _ _).mpr
    rw [hval, List.slice_zero_j, hn]
    exact List.take_length
  · apply (Slice.eq_iff _ _).mpr
    rw [hback]
    simp only [Slice.length] at hs'
    simp [List.setSlice!, hs']

/-- `out[..n]` with `n` the whole length returns `out`. -/
theorem index_mut_upto_all_ok {out : Slice U8} {n : Usize} (hn : n.val = out.length) :
    ∃ back : Slice U8 → Slice U8,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
        { «end» := n } = ok (out, back) := by
  have bound : n.val ≤ out.length := by omega
  obtain ⟨⟨part, back'⟩, sliced, -⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := n } : core.ops.range.RangeTo Usize) out bound)
  have h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
      { «end» := n } = ok (part, back') := sliced
  obtain ⟨rfl, -⟩ := index_mut_upto_all hn h
  exact ⟨back', h⟩

end StackDriven
