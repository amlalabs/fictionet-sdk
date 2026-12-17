import StorageLaws
import Library

/-! Row observations and the storage operations used during poll. -/

open Aeneas Aeneas.Std Result fictionet_core Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {Table Row : Type}

/-- Two tables agree on the count and every row read. -/
structure RowsAgree (rows : layer.Rows Table Row) (left right : Table) : Prop where
  count : rows.count left = rows.count right
  row : ∀ i, rows.row left i = rows.row right i

namespace RowsAgree

variable {rows : layer.Rows Table Row} {left right last : Table}

theorem refl (rows : layer.Rows Table Row) (table : Table) : RowsAgree rows table table :=
  ⟨rfl, fun _ => rfl⟩

theorem symm (same : RowsAgree rows left right) : RowsAgree rows right left :=
  ⟨same.count.symm, fun i => (same.row i).symm⟩

theorem trans (first : RowsAgree rows left right) (second : RowsAgree rows right last) :
    RowsAgree rows left last :=
  ⟨first.count.trans second.count, fun i => (first.row i).trans (second.row i)⟩

/-- The two borrows read the same value. Each borrow keeps its own
writeback, and writing the same replacement preserves the observations. -/
theorem borrow (same : RowsAgree rows left right) (law : RowsLawful rows) (i : Usize) :
    ∃ value putLeft putRight,
      rows.row_mut left i = ok (value, putLeft) ∧
      rows.row_mut right i = ok (value, putRight) ∧
      match value with
      | none => RowsAgree rows (putLeft none) (putRight none)
      | some _ => ∀ next, RowsAgree rows (putLeft (some next)) (putRight (some next)) := by
  obtain ⟨leftValue, putLeft, leftRead, leftBorrow⟩ := law.1 left i
  obtain ⟨rightValue, putRight, rightRead, rightBorrow⟩ := law.1 right i
  have valueEq := Library.ok_inj (leftRead.symm.trans ((same.row i).trans rightRead))
  subst rightValue
  refine ⟨leftValue, putLeft, putRight, leftBorrow, rightBorrow, ?_⟩
  cases leftValue with
  | none =>
    rw [law.2.2.2 left i putLeft leftBorrow, law.2.2.2 right i putRight rightBorrow]
    exact same
  | some value =>
    intro next
    obtain ⟨leftCount, leftRows⟩ := law.2.1 left i value putLeft leftBorrow next
    obtain ⟨rightCount, rightRows⟩ := law.2.1 right i value putRight rightBorrow next
    refine ⟨leftCount.trans (same.count.trans rightCount.symm), fun j => ?_⟩
    rw [leftRows, rightRows, same.row j]

end RowsAgree

#print axioms RowsAgree.borrow

end StackGlue.Poll
