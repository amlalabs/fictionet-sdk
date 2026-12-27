import CoreProofs.Lemmas.RowsAgree

/-! # Writing a row back as it was read -/

open Aeneas Aeneas.Std Result fictionet_core Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Extract `row t i = ok val` from `row_mut t i = ok (val, back)` under `RowsLawful`. -/
theorem rowsLawful_row_of_row_mut {R T : Type} {rows : layer.Rows R T} (law : RowsLawful rows)
    {t : R} {i : Usize} {val : Option T} {back : Option T → R}
    (hmut : layer.Rows.row_mut rows t i = ok (val, back)) :
    layer.Rows.row rows t i = ok val := by
  obtain ⟨o, b, hrow, hmut0⟩ := law.1 t i
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj (hmut0.symm.trans hmut)
  exact hrow

/-- Writing back the unchanged value read from `row_mut` preserves `RowsAgree`. -/
theorem rowsLawful_row_mut_unchanged {R T : Type} {rows : layer.Rows R T} (law : RowsLawful rows)
    {t : R} {i : Usize} {val : Option T} {back : Option T → R}
    (hmut : layer.Rows.row_mut rows t i = ok (val, back)) :
    RowsAgree rows (back val) t := by
  cases val with
  | none =>
    rw [law.2.2.2 t i back hmut]
    exact Machines.Storage.RowsAgree.refl rows t
  | some s =>
    have hrow := rowsLawful_row_of_row_mut law hmut
    obtain ⟨hcnt, hget⟩ := law.2.1 t i s back hmut s
    refine ⟨hcnt, fun j => ?_⟩
    rw [hget j]
    by_cases hj : j = i
    · subst hj; rw [ite_eq_left rfl, hrow]
    · rw [ite_eq_right hj]

end StackGlue.Poll
