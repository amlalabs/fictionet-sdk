import Library

/-! # The front of an array, read as a slice -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackEffect

theorem prefix_val {α : Type} {n : Usize} {values : Array α n} {stop : Usize} {out : Slice α}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) values.to_slice
      { «end» := stop } = ok out) : out.val = values.val.take stop.val := by
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, core.slice.index.SliceIndexRangeToUsizeSlice.index] at run
  split at run
  · rw [← Library.ok_inj run]; simp [Array.val_to_slice]
  · simp at run

end StackEffect
