import NetProofs.Acceptance.NewMemory
import StackProofs.Lemmas.SameVec

/-! # New memory is the vector that `SameVec` names -/

open Aeneas Aeneas.Std
open SameVec
open fictionet_block.table (Table)

set_option autoImplicit false

namespace NetAccept

variable {A α : Type} {n : Usize} {x : α}

theorem Times.same {v : alloc.vec.Vec α} (times : Times n x v) : v = same x n :=
  alloc.vec.Vec.ext _ _ (times.trans (same_val x n).symm)

theorem TimesFull.same {table : Table α A} (full : TimesFull n x table) : table = ⟨SameVec.same x n, n⟩ := by
  rw [← full.1.same, ← full.2]

end NetAccept
