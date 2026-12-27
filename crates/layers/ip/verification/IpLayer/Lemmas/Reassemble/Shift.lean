import FictionetLayerIp.Groups.reasm_shift_loop
import IpLayer.Lemmas.Wire

/-! # Moving octets within the reassembly memory

`shift` leaves at its target the octets its source held before it, however the two overlap, and changes no
other octet. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerReassemble

/-- The octets of the target that are in place after `moved` steps: the first ones when the octets move down,
the last ones when they move up. -/
def Moved (from_ to_ len moved p : Nat) : Prop :=
  if to_ ≤ from_ then to_ ≤ p ∧ p < to_ + moved else to_ + len - moved ≤ p ∧ p < to_ + len

instance (from_ to_ len moved p : Nat) : Decidable (Moved from_ to_ len moved p) := by
  unfold Moved; infer_instance

theorem shift_loop_spec (before : Slice U8) (from_ to_ len : Usize) (source : from_.val + len.val ≤ before.length)
    (target : to_.val + len.val ≤ before.length) : ∀ (left : Nat) (memory : Slice U8) (moved : Usize),
    len.val - moved.val = left → moved.val ≤ len.val → memory.length = before.length →
    (∀ p, memory.val[p]? = if Moved from_.val to_.val len.val moved.val p
      then before.val[from_.val + (p - to_.val)]? else before.val[p]?) →
    ∃ after, reasm.shift_loop memory from_ to_ len moved = ok after ∧ after.length = before.length ∧
      ∀ p, after.val[p]? = if to_.val ≤ p ∧ p < to_.val + len.val
        then before.val[from_.val + (p - to_.val)]? else before.val[p]? := by
  intro left
  induction left with
  | zero =>
    intro memory moved rest within size held
    have done : moved.val = len.val := by omega
    refine ⟨memory, ?_, size, fun p => ?_⟩
    · unfold reasm.shift_loop
      rw [ite_eq_right (by scalar_tac)]
    · rw [held p]
      have same : Moved from_.val to_.val len.val moved.val p ↔ to_.val ≤ p ∧ p < to_.val + len.val := by
        unfold Moved; split <;> omega
      simp only [same]
  | succ left step =>
    intro memory moved rest within size held
    have more : moved.val < len.val := by omega
    have most := before.property
    simp only [Slice.length] at size source target most
    obtain ⟨octet, octet_run, octet_val⟩ : ∃ octet : Usize,
        (if to_ ≤ from_ then ok moved else do let i ← len - 1#usize; i - moved) = ok octet ∧
        octet.val = if to_.val ≤ from_.val then moved.val else len.val - 1 - moved.val := by
      by_cases down : to_ ≤ from_
      · exact ⟨moved, by rw [ite_eq_left down], by rw [ite_eq_left (by scalar_tac)]⟩
      · obtain ⟨i, i_run, i_val, _⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := 1#usize) (by scalar_tac))
        obtain ⟨j, j_run, j_val, _⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := moved) (by scalar_tac))
        exact ⟨j, by rw [ite_eq_right down, i_run, bind_ok]; exact j_run, by rw [ite_eq_right (by scalar_tac)]; scalar_tac⟩
    have inside : octet.val < len.val := by rw [octet_val]; split <;> omega
    obtain ⟨i, i_run, i_val⟩ := ok_of_spec (UScalar.add_spec (x := from_) (y := octet) (by scalar_tac))
    obtain ⟨j, j_run, j_val⟩ := ok_of_spec (UScalar.add_spec (x := to_) (y := octet) (by scalar_tac))
    obtain ⟨next, next_run, next_val⟩ := ok_of_spec (UScalar.add_spec (x := moved) (y := 1#usize) (by scalar_tac))
    obtain ⟨x, x_run, x_val⟩ := ok_of_spec (Slice.index_usize_spec memory i (by simp only [Slice.length]; omega))
    obtain ⟨wrote, wrote_run, wrote_val⟩ := ok_of_spec (Slice.update_spec memory j x (by simp only [Slice.length]; omega))
    have one : (1#usize : Usize).val = 1 := rfl
    rw [one] at next_val
    obtain ⟨after, after_run, after_size, after_held⟩ := step wrote next (by omega) (by omega)
      (by rw [wrote_val, Slice.set_length]; exact size) (fun p => by
        have read : some x = before.val[from_.val + octet.val]? := by
          have here := held i.val
          have fresh : ¬ Moved from_.val to_.val len.val moved.val i.val := by
            unfold Moved; rw [i_val, octet_val]; split <;> omega
          rw [ite_eq_right fresh, i_val] at here
          rw [← here, x_val, List.getElem?_eq_getElem (by omega)]
          congr 1
          simp only [i_val]
        rw [wrote_val, Slice.set_val_eq, List.getElem?_set]
        by_cases here : j.val = p
        · subst here
          have there : Moved from_.val to_.val len.val next.val j.val := by
            unfold Moved; rw [j_val, octet_val, next_val]; split <;> omega
          rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left there, read]
          congr 1; omega
        · rw [ite_eq_right here, held p]
          have same : Moved from_.val to_.val len.val next.val p ↔ Moved from_.val to_.val len.val moved.val p := by
            unfold Moved; rw [next_val]; rw [j_val, octet_val] at here; split <;> split at here <;> omega
          simp only [same])
    refine ⟨after, ?_, after_size, after_held⟩
    unfold reasm.shift_loop
    rw [ite_eq_left (by scalar_tac)]
    simp only [octet_run, i_run, x_run, j_run, wrote_run, next_run, bind_ok]
    exact after_run

/-- `shift` copies its source, as it was, to its target, and nothing else changes. -/
theorem shift_spec (before : Slice U8) (from_ to_ len : Usize) (source : from_.val + len.val ≤ before.length)
    (target : to_.val + len.val ≤ before.length) :
    ∃ after, reasm.shift before from_ to_ len = ok after ∧ after.length = before.length ∧
      ∀ p, after.val[p]? = if to_.val ≤ p ∧ p < to_.val + len.val
        then before.val[from_.val + (p - to_.val)]? else before.val[p]? :=
  shift_loop_spec before from_ to_ len source target len.val before 0#usize (by simp) (by simp) rfl fun p => by
    have none_ : ¬ Moved from_.val to_.val len.val (0#usize : Usize).val p := by
      unfold Moved; have : (0#usize : Usize).val = 0 := rfl; rw [this]; split <;> omega
    rw [ite_eq_right none_]

end IpLayerReassemble
