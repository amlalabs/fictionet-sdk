module

public import Aeneas

/-! Facts about the Aeneas library and Lean's lists that proofs in several
crates use. Each has one home, here. This file imports no translation. -/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Library

/-- A program that meets a specification returns a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem option_take {α : Type} (value : Option α) :
    core.option.Option.take value = (value, none) := rfl

theorem option_is_some {α : Type} (value : Option α) :
    core.option.Option.is_some value = value.isSome := rfl

theorem usize_sat_add_val (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min Usize.max (a.val + b.val) := by
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]

/-- Writing position `w` and keeping the first `w + 1` elements appends the
new element to the first `w`. -/
theorem take_set_succ {α : Type} (l : List α) (w : Nat) (y : α) (h : w < l.length) :
    (l.set w y).take (w + 1) = l.take w ++ [y] := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [h, ↓reduceIte]
  rw [List.take_append]
  have hl : (l.take w).length = w := List.length_take_of_le (Nat.le_of_lt h)
  rw [hl, show w + 1 - w = 1 by omega, List.take_take]
  simp

end Library

namespace CodecMeaning

/-- `layout!` rules match on literal patterns, `v#uscalar`. -/
theorem uscalar_mk_val {ty : UScalarTy} (b : BitVec ty.numBits) :
    (UScalar.mk b : UScalar ty).val = b.toNat := rfl

end CodecMeaning
