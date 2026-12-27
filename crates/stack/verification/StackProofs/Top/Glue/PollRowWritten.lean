import StorageLaws
import Library

/-! # One row written through a loan of a table's rows -/

open Aeneas Aeneas.Std Result Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private theorem set_opt_map {α : Type} (l : List α) (i : Nat) (f : α → α) :
    l.set_opt i (l[i]?.map f) = l.modify i f := by
  induction l generalizing i with
  | nil => simp
  | cons head tail ih => cases i <;> simp_all

/-- Row `i` is what `f` makes of it, and every other row is as it was. -/
theorem row_written {X T : Type} {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (law : SliceLawful r m) {table : X} {rows lent : Slice T} {back : Slice T → X}
    (read : r.as_ref table = ok rows) (loan : m.as_mut table = ok (lent, back)) (i : Usize) (f : T → T) :
    ∃ rows', r.as_ref (back (lent.set_opt i (lent[i]?.map f))) = ok rows' ∧ rows'.length = rows.length ∧
      (∀ row, rows[i]? = some row → rows'[i]? = some (f row)) ∧ ∀ j, j ≠ i → rows'[j]? = rows[j]? := by
  obtain ⟨_, _, read', loan', back_⟩ := law table
  obtain rfl := Library.ok_inj (read.symm.trans read')
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (loan.symm.trans loan')
  have at_ (j : Usize) : (lent.set_opt i (lent[i]?.map f))[j]? = if i = j then lent[j]?.map f else lent[j]? := by
    simp only [Slice.getElem?_Usize_eq, Slice.set_opt_val_eq, set_opt_map, List.getElem?_modify, UScalar.eq_equiv]
    split <;> simp
  exact ⟨_, back_ _ (by simp [Slice.length]), by simp [Slice.length],
    fun row here => by rw [at_, ite_eq_left rfl, here, Option.map_some],
    fun j other => by rw [at_, ite_eq_right other.symm]⟩

end StackGlue.Poll
