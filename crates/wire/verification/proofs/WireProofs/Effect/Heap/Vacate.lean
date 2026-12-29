module

public import FictionetWire
public import WireProofs.Lemmas.Basic
import all FictionetWire.Groups.heap_vacate_loop_body

@[expose] public section

/-! # Effect lemma for `heap::vacate`

`vacate` empties every row it is given.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open NetBasic

namespace NetHeap

variable {T : Type}

theorem vacate_loop_unfold (rows : Slice (Option T)) (at' : Usize) :
    fictionet_wire.heap.vacate_loop rows at' =
      Std.bind (fictionet_wire.heap.vacate_loop.body rows at') (fun r =>
        match r with
        | cont x => fictionet_wire.heap.vacate_loop x.1 x.2
        | done x => ok x) := by
  unfold fictionet_wire.heap.vacate_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem vacate_loop_spec : ∀ (n : Nat) (rows : Slice (Option T)) (at' : Usize),
    rows.val.length - at'.val = n → at'.val ≤ rows.val.length →
    fictionet_wire.heap.vacate_loop rows at' ⦃ r =>
      r.val = rows.val.take at'.val ++ List.replicate n none ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rows at' hn hle
    rw [vacate_loop_unfold]
    simp only [fictionet_wire.heap.vacate_loop.body]
    rw [iteF (by scalar_tac)]
    simp [List.take_of_length_le (show rows.val.length ≤ at'.val by omega)]
  | succ n ih =>
    intro rows at' hn hle
    have hlt : at'.val < rows.val.length := by omega
    rw [vacate_loop_unfold]
    simp only [fictionet_wire.heap.vacate_loop.body]
    rw [iteT (by scalar_tac), index_mut_eq rows at' hlt]
    simp only [bind_ok, uncurry_apply_pair]
    step as ⟨at1, hat1⟩
    apply WP.spec_mono (ih _ at1 (by simp; omega) (by simp; omega))
    intro r hr
    rw [hr, hat1, Slice.set_val_eq, List.take_set, List.take_succ_eq_append_getElem hlt,
      List.set_append_right _ _ (by simp), List.replicate_succ]
    simp [Nat.min_eq_left hle]

/-- `vacate` empties every row. -/
theorem vacate_spec (rows : Slice (Option T)) :
    fictionet_wire.heap.vacate rows ⦃ r => r.val = List.replicate rows.val.length none ⦄ := by
  apply WP.spec_mono (vacate_loop_spec _ rows 0#usize rfl (by simp))
  simp

end NetHeap
