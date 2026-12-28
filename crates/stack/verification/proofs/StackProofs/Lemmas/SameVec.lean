import FictionetStack
import Library
import FictionetCore.Groups.layer_Rows_Blanket_count

/-! # A vector of one value repeated

What `vec![x; n]` allocates, read as a table of rows. -/

open Aeneas Aeneas.Std Result fictionet_core

set_option autoImplicit false

namespace SameVec

/-- A first step that ran, and the rest on what it gave. -/
theorem thenOk {α β : Type*} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) : (do let x ← run; f x) = target := by
  rw [first, bind_ok, rest]

/-- The vector of `n` times `x`. -/
def same {α : Type} (x : α) (n : Usize) : alloc.vec.Vec α :=
  alloc.vec.Vec.from (List.replicate n.val x) (by rw [List.length_replicate]; scalar_tac)

variable {α : Type}

theorem same_val (x : α) (n : Usize) : (same x n).slice.val = List.replicate n.val x :=
  alloc.vec.Vec.from_val _ _

theorem same_length (x : α) (n : Usize) : (same x n).slice.length = n.val := by
  simp [Slice.length, same_val]

theorem same_len (x : α) (n : Usize) : (same x n).slice.len = n := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, same_val]

/-- The rows of a vector. -/
abbrev vecRows (α : Type) : layer.Rows (alloc.vec.Vec α) α :=
  layer.Rows.Blanket (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α)

theorem vec_row (v : alloc.vec.Vec α) (i : Usize) : (vecRows α).row v i = ok v.slice.val[i.val]? := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α) v i = _
  unfold layer.Rows.Blanket.row
  exact thenOk (a := v.slice) rfl rfl

/-- The row count of a vector is its length. -/
theorem vec_count (v : alloc.vec.Vec α) : (vecRows α).count v = ok v.slice.len :=
  thenOk (a := v.slice) rfl rfl

/-- A row read out of such a vector is the value it repeats. -/
theorem same_row {x y : α} {n i : Usize} (read : (vecRows α).row (same x n) i = ok (some y)) : y = x := by
  rw [vec_row, same_val] at read
  exact (List.mem_replicate.mp (List.mem_of_getElem? (Library.ok_inj read))).2

/-- Writing the value a vector already repeats changes nothing. -/
theorem update_same (x : α) {n i : Usize} (below : i.val < n.val) :
    Slice.update (same x n).slice i x = ok (same x n).slice := by
  obtain ⟨out, run, value⟩ := Library.ok_of_spec (Slice.update_spec (same x n).slice i x
    (by change i.val < (same x n).slice.val.length; rw [same_val, List.length_replicate]; exact below))
  rw [run]
  refine congrArg ok ?_
  rw [value]
  apply Slice.ext
  rw [Slice.set_val_eq, same_val]
  simp

end SameVec
