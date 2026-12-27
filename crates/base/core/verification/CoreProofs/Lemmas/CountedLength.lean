module

public import Aeneas

@[expose] public section

/-! # Lengths of the slices Aeneas's slice operations give

What a bound over a counted twin needs of the slices its run computes: a
range of a slice is no longer than the slice, a range's back function keeps
the slice's length, `copy_from_slice` copies equal lengths. `bound_saturate` adds these facts for the runs in context. -/

open Aeneas Aeneas.Std Result

namespace Counted

set_option linter.unusedSimpArgs false

/-- Close a length goal once the slice operations are unfolded. -/
macro "len_close" : tactic => `(tactic| first
  | omega
  | (simp [Slice.length, Slice.drop, Slice.from_val, Slice.setSlice!_length,
      List.length_drop, List.slice_length, List.length_set, List.length_setSlice!] at *; omega)
  | (simp [Slice.length, Slice.drop, Slice.from_val, Slice.setSlice!_length,
      List.length_drop, List.slice_length, List.length_set, List.length_setSlice!] at *; done)
  | scalar_tac)

theorem len_index_range_from {T : Type _} {s x : Slice T} {r : core.ops.range.RangeFrom Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s r =
      ok x) : x.length + r.start.val = s.length := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    len_close
  · simp at h

theorem len_index_mut_range_from {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.RangeFrom Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) s r =
      ok (x, back)) : x.length + r.start.val = s.length ∧ ∀ y, (back y).length = s.length := by
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, fun y => ?_⟩
    · len_close
    · len_close
  · simp at h

theorem len_index_range_to {T : Type _} {s x : Slice T} {r : core.ops.range.RangeTo Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s r =
      ok x) : x.length = r.end.val ∧ r.end.val ≤ s.length := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    len_close
  · simp at h

theorem len_index_mut_range_to {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.RangeTo Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s r =
      ok (x, back)) : x.length = r.end.val ∧ r.end.val ≤ s.length ∧
      ∀ y, (back y).length = s.length := by
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, by len_close, fun y => ?_⟩
    · len_close
    · len_close
  · simp at h

theorem len_index_range {T : Type _} {s x : Slice T} {r : core.ops.range.Range Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s r =
      ok x) : x.length + r.start.val = r.end.val ∧ r.end.val ≤ s.length := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    len_close
  · simp at h

theorem len_index_mut_range {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.Range Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s r =
      ok (x, back)) : x.length + r.start.val = r.end.val ∧ r.end.val ≤ s.length ∧
      ∀ y, (back y).length = s.length := by
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, by len_close, fun y => ?_⟩
    · len_close
    · len_close
  · simp at h

theorem len_copy_from_slice {T : Type _} {i : core.marker.Copy T} {s src r : Slice T}
    (h : core.slice.Slice.copy_from_slice i s src = ok r) :
    r.length = s.length ∧ src.length = s.length := by
  simp only [core.slice.Slice.copy_from_slice] at h
  split at h
  · rename_i he
    simp only [ok.injEq] at h
    subst h
    have := congrArg UScalar.val he
    simp only [Slice.len_val] at this
    omega
  · simp at h

theorem uscalar_add_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  exact this.2.1

theorem iscalar_add_ok {ty : IScalarTy} {x y z : IScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have := IScalar.add_equiv x y
  rw [h] at this
  exact this.2.1

theorem uscalar_sub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this
  exact this.2.1

/-! The range facts without the back function's, for `omega` (which reads a
conjunction only when every part is arithmetic). -/

theorem len_index_mut_range_from' {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.RangeFrom Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) s r =
      ok (x, back)) : x.length + r.start.val = s.length :=
  (len_index_mut_range_from h).1

theorem len_index_mut_range_to' {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.RangeTo Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s r =
      ok (x, back)) : x.length = r.end.val ∧ r.end.val ≤ s.length :=
  ⟨(len_index_mut_range_to h).1, (len_index_mut_range_to h).2.1⟩

theorem len_index_mut_range' {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.Range Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s r =
      ok (x, back)) : x.length + r.start.val = r.end.val ∧ r.end.val ≤ s.length :=
  ⟨(len_index_mut_range h).1, (len_index_mut_range h).2.1⟩

/-! The same facts as bounds, for premises `x.length ≤ X` a walk leaves. -/

theorem len_le_index_range_from {T : Type _} {s x : Slice T} {r : core.ops.range.RangeFrom Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s r =
      ok x) : x.length ≤ s.length := by
  have := len_index_range_from h
  omega

theorem len_le_index_mut_range_from {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.RangeFrom Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) s r =
      ok (x, back)) : x.length ≤ s.length := by
  have := (len_index_mut_range_from h).1
  omega

theorem len_le_index_range_to {T : Type _} {s x : Slice T} {r : core.ops.range.RangeTo Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s r =
      ok x) : x.length ≤ s.length := by
  have := len_index_range_to h
  omega

theorem len_le_index_mut_range_to {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.RangeTo Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s r =
      ok (x, back)) : x.length ≤ s.length := by
  have := len_index_mut_range_to h
  omega

theorem len_le_index_range {T : Type _} {s x : Slice T} {r : core.ops.range.Range Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s r =
      ok x) : x.length ≤ s.length := by
  have := len_index_range h
  omega

theorem len_le_index_mut_range {T : Type _} {s x : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.Range Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s r =
      ok (x, back)) : x.length ≤ s.length := by
  have := len_index_mut_range h
  omega

end Counted
