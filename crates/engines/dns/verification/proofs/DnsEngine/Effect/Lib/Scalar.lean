import Aeneas
import DnsEngine.Effect.Lib.Bind

/-! # The scalar and index steps of a translated body

The `Usize` additions and subtractions and the array and slice reads the
translated code makes, stated both ways where a proof reads and builds them
(`*_iff`), so an effect lemma states a value by what it is, not by the step
that made it. Each effect file reads them from here. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.Lib



/-- One less than a positive value. -/
theorem usize_pred (a : Usize) (h : 0 < a.val) :
    ∃ c : Usize, a - 1#usize = ok c ∧ c.val = a.val - 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simp at hv; omega⟩

/-- A value one more than what taking one from it answered. -/
theorem usize_pred_val {left left1 : Usize} (more : left > 0#usize)
    (next : left - 1#usize = ok left1) : left.val = left1.val + 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec
    (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
  rw [next] at hc
  obtain rfl := ok_inj hc
  simp at hv; scalar_tac


/-- A subtraction answers `r` exactly when it does not go below zero and `r`
is the difference. -/
theorem usize_sub_iff (a b r : Usize) :
    a - b = ok r ↔ b.val ≤ a.val ∧ r.val = a.val - b.val := by
  constructor
  · intro e
    have h := UScalar.sub_equiv a b
    rw [e] at h
    simp at h
    omega
  · rintro ⟨hle, e⟩
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

/-- A `Usize` computation known to answer the value `n` answers `r` exactly
when `r` is `n`. -/
theorem usize_ok_iff {m : Result Usize} {n : Nat} (h : ∃ r, m = ok r ∧ r.val = n)
    (r : Usize) : m = ok r ↔ r.val = n := by
  obtain ⟨r0, h0, hv⟩ := h
  rw [h0, ok.injEq]
  constructor
  · rintro rfl; exact hv
  · intro hr; exact UScalar.eq_of_val_eq (hv.trans hr.symm)

/-- A value at most a `Usize`'s value is some `Usize`'s value: a proof that
needs a run of a function answering a `Usize` of value `n` takes `r` here
and builds the run with the function's effect lemma. -/
theorem usize_of_le {n : Nat} {m : Usize} (h : n ≤ m.val) : ∃ r : Usize, r.val = n :=
  ⟨UScalar.ofNatCore n (Nat.lt_of_le_of_lt h m.hBounds), UScalar.ofNatCore_val_eq _⟩

/-- A slice read answers `t` exactly when the slice holds `t` there. -/
theorem slice_index_iff {α : Type} (x : Slice α) (i : Usize) (t : α) :
    Slice.index_usize x i = ok t ↔ x.val[i.val]? = some t := by
  unfold Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  cases x.val[i.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result α) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]

/-- An array read answers `t` exactly when the array holds `t` there. -/
theorem array_index_iff {α : Type} {n : Usize} (a : Array α n) (i : Usize) (t : α) :
    Array.index_usize a i = ok t ↔ a.val[i.val]? = some t := by
  unfold Array.index_usize
  simp only [Array.getElem?_Usize_eq]
  cases a.val[i.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result α) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]

/-- An array read below the length answers the element there. -/
theorem array_index_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize)
    (hi : i.val < v.val.length) : Array.index_usize v i = ok (v.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

/-- An array write below the length answers the array with that element set. -/
theorem array_update_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (hi : i.val < v.val.length) :
    ∃ w : Array α n, Array.update v i x = ok w ∧ w.val = v.val.set i.val x := by
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (Array.update_spec v i x (by simpa using hi))
  exact ⟨w, hw, by rw [hwv]; simp⟩

/-- `index_mut_usize` answers the element `index_usize` reads and the write
back. -/
theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α)
    (h : Array.index_usize a i = ok x) :
    Array.index_mut_usize a i = ok (x, Std.Array.set a i) := by
  simp [Array.index_mut_usize, h]

/-- The value of a sum that did not overflow. -/
theorem add_val {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this
  exact this.2.1

/-- The value of a difference that did not go below zero. -/
theorem sub_val {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this
  simp at this
  omega

/-- The value of a product that did not overflow. -/
theorem mul_val {ty : UScalarTy} {x y z : UScalar ty} (h : x * y = ok z) :
    z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = ok z from h] at this
  simp at this
  exact this.2.1

/-- `index_mut` of one place: the value there, and the slice with another one there. -/
theorem slice_index_mut_ok {α : Type} {s : Slice α} {i : Usize} {x : α} {back : α → Slice α}
    (run : Slice.index_mut_usize s i = ok (x, back)) :
    s.val[i.val]? = some x ∧ ∀ y, (back y).val = s.val.set i.val y := by
  simp only [Slice.index_mut_usize] at run
  obtain ⟨_, reads, run⟩ := bind_ok_inv run
  cases ok_inj run
  exact ⟨(slice_index_iff _ _ _).1 reads, fun y => by simp⟩

/-- `index_mut` of `n` places from `a` on: those places, and the slice with others there. -/
theorem slice_range_mut_ok {α : Type} {s part : Slice α} {back : Slice α → Slice α}
    {a n b : Usize} (sum : a + n = ok b)
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start := a, «end» := b } = ok (part, back)) :
    part.val = (s.val.drop a.val).take n.val ∧ part.val.length = n.val ∧
      ∀ new : Slice α, new.val.length = n.val →
        (back new).val.length = s.val.length ∧
        ((back new).val.drop a.val).take n.val = new.val ∧
        ∀ j, j < a.val ∨ a.val + n.val ≤ j → (back new).val[j]? = s.val[j]? := by
  have plus := add_val sum
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at run
  split at run
  · rename_i inside
    cases ok_inj run
    have fits : a.val + n.val ≤ s.val.length := by simpa [← plus] using inside.2
    refine ⟨by simp [List.slice, plus], by simp [List.slice, plus]; omega,
      fun new same => ?_⟩
    have value : s.val.setSlice! a.val new.val =
        s.val.take a.val ++ (new.val ++ s.val.drop (a.val + n.val)) := by
      simp [List.setSlice!, same, show min n.val (s.val.length - a.val) = n.val by omega,
        List.take_of_length_le same.le]
    have front : (s.val.take a.val).length = a.val := by simp; omega
    refine ⟨by simp, ?_, fun j out => ?_⟩
    · simp only [Slice.from_val, value]
      rw [ List.drop_left' front, List.take_left' same]
    · simp only [Slice.from_val, value]
      rcases out with low | high
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt low]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          List.getElem?_drop]
        congr 1; omega
  · simp at run
/-- A write to one place: it is in the slice, and only it changes. -/
theorem slice_update_ok {α : Type} {s after : Slice α} {i : Usize} {x : α}
    (run : Slice.update s i x = ok after) :
    i.val < s.val.length ∧ after.val = s.val.set i.val x := by
  simp only [Slice.update] at run
  split at run
  · simp at run
  · rename_i at_
    obtain rfl := ok_inj run
    exact ⟨(List.getElem?_eq_some_iff.mp at_).1, by simp⟩

/-- The indices `[a, n)` below the bound: `a`, then `[a + 1, n)`. -/
theorem range_from_cons (a n : Nat) (h : a < n) :
    List.range' a (n - a) = a :: List.range' (a + 1) (n - (a + 1)) := by
  rw [show n - a = (n - (a + 1)) + 1 by omega]; rfl

/-- The indices `[a, n)` at or past the bound: none. -/
theorem range_from_nil (a n : Nat) (h : n ≤ a) : List.range' a (n - a) = [] := by
  rw [show n - a = 0 by omega]; rfl

end DnsEffect.Lib
