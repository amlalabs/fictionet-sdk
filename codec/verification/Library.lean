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

theorem mem_replace {T : Type} (previous next : T) :
    core.mem.replace previous next = (previous, next) := rfl

theorem result_branch_ok {T E : Type} (value : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok value) =
      ok (.Continue value) := by
  obtain ⟨result, call, valid⟩ := ok_of_spec
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := E) value)
  exact valid ▸ call

theorem result_branch_err {T E : Type} (error : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err error) =
      ok (.Break (.Err error)) := by
  obtain ⟨result, call, valid⟩ := ok_of_spec
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := T) error)
  exact valid ▸ call

theorem result_residual_same (T : Type) {E : Type} (error : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) (.Err error) = ok (.Err error) := by
  obtain ⟨result, call, valid⟩ := ok_of_spec
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      T (core.convert.FromSame E) error error rfl)
  exact valid ▸ call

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
