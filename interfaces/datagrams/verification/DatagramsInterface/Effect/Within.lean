import FictionetInterfaceDatagrams.Groups.within
import Library

/-! # `within`, the one place proofs read it

`within p start end_` returns the subslice `p[start..end_]` when
`start ≤ end_ ≤ Slice.len p`, and the empty slice `p[..0]` otherwise.

`within_eq` states its exact result (`withinSlice p start end_`). This is the
only file that unfolds `fictionet_interface_datagrams.within`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- The subslice `p[start..end_]` when `start ≤ end_ ≤ p.length`, or empty otherwise. -/
def withinSlice (p : Slice U8) (start end_ : Usize) : Slice U8 :=
  if start.val ≤ end_.val ∧ end_.val ≤ p.length then
    Slice.from (p.val.slice start.val end_.val) (by
      have hp := p.property
      simp only [List.slice, List.length_take, List.length_drop]
      omega)
  else
    Slice.from [] (by simp)

/-- `within` always returns `withinSlice p start end_`. -/
theorem within_eq (p : Slice U8) (start end_ : Usize) :
    within p start end_ = ok (withinSlice p start end_) := by
  unfold within withinSlice
  have hlen : (Slice.len p).val = p.length := by simp [Slice.len, Slice.length]
  by_cases h : start.val ≤ end_.val ∧ end_.val ≤ p.length
  · have hn1 : ¬ (start > end_) := by scalar_tac
    have hn2 : ¬ (end_ > Slice.len p) := by scalar_tac
    have hcond : ((start > end_) || (end_ > Slice.len p)) = false := by
      simp [hn1, hn2]
    rw [ite_eq_left h]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Slice.index_SliceIndexRangeUsizeSliceInst]
    obtain ⟨t, ht, htv, -⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        ({ start := start, «end» := end_ } : core.ops.range.Range Usize) p h.1 h.2)
    rw [ht, Result.ok.injEq]
    exact Slice.ext _ _ (by rw [Slice.from_val]; exact htv)
  · have hcond : ((start > end_) || (end_ > Slice.len p)) = true := by
      rw [Bool.or_eq_true]
      by_cases h1 : start.val ≤ end_.val
      · right
        have hgt : end_ > Slice.len p := by
          have : p.length < end_.val := by omega
          scalar_tac
        exact decide_eq_true hgt
      · left
        have hgt : start > end_ := by
          have : end_.val < start.val := by omega
          scalar_tac
        exact decide_eq_true hgt
    rw [ite_eq_right h]
    simp only [hcond, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst]
    obtain ⟨t, ht, htv, -⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) p (by simp))
    rw [ht, Result.ok.injEq]
    exact Slice.ext _ _ (by rw [Slice.from_val]; simp [htv])

end DatagramsEffect
