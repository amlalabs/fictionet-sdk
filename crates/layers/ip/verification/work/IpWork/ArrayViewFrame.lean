import CoreProofs.Lemmas.CountedBound

/-! # Abstract lengths of successful fixed-array subviews -/

open Aeneas Aeneas.Std Result Counted

namespace Counted

theorem array_range_to_length {T : Type _} {n : Usize} (a : Array T n)
    (r : core.ops.range.RangeTo Usize) (v : Slice T)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a r = ok v) : v.length ≤ n.val := by
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T)
    a.to_slice r = ok v at h
  have hv := len_le_index_range_to h
  simpa [Array.to_slice, Slice.length] using hv

theorem array_mut_range_to_length {T : Type _} {n : Usize} (a : Array T n)
    (r : core.ops.range.RangeTo Usize) (v : Slice T) (restore : Slice T → Array T n)
    (h : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a r = ok (v, restore)) : v.length ≤ n.val := by
  unfold core.array.Array.index_mut at h
  obtain ⟨pair, hp, hr⟩ := Counted.bind_ok_inv h
  rcases pair with ⟨view, back⟩
  change core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T)
    a.to_slice r = ok (view, back) at hp
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, _⟩ := hr
  have hv := len_le_index_mut_range_to hp
  simpa [Array.to_slice, Slice.length] using hv

end Counted
