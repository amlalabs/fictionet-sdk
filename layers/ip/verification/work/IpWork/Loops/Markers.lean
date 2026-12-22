import FictionetLayerIpCounted.reasm_all_marked_tail_loop
import FictionetLayerIpCounted.reasm_any_marked_tail_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.reasm_all_marked_loop
import FictionetLayerIpCounted.reasm_any_marked_loop

/-! # Work of list scans over fixed-width marker blocks -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.all_marked_tail_loop_rounds_le (blocks : Slice U8) (j : Usize) :
    Bounded (reasm.all_marked_tail_loop blocks j) ((Slice.len blocks).val - j.val) := by
  generalize hk : (Slice.len blocks).val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [reasm.all_marked_tail_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j (Slice.len blocks) (by scalar_tac)
      have IH : Bounded (reasm.all_marked_tail_loop blocks nxt)
          ((Slice.len blocks).val - nxt.val) := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem reasm.all_marked_tail.work (blocks : Slice U8) (j : Usize) :
    Bounded (reasm.all_marked_tail blocks j) (1 + ((Slice.len blocks).val - j.val)) := by
  unfold reasm.all_marked_tail
  bound_done

theorem reasm.all_marked_loop_rounds_le (blocks : Slice U8) (j : Usize) :
    Bounded (reasm.all_marked_loop blocks j) (1 + ((Slice.len blocks).val - j.val)) := by
  generalize hk : (Slice.len blocks).val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [reasm.all_marked_loop]
    have IH : ∀ nxt, j + 8#usize = ok nxt → nxt ≤ Slice.len blocks →
        Bounded (reasm.all_marked_loop blocks nxt) (1 + ((Slice.len blocks).val - nxt.val)) := by
      intro nxt hnxt hle
      have hv := Counted.uscalar_add_ok hnxt
      exact ih _ (by scalar_tac) nxt rfl
    clear ih
    bound_done

theorem reasm.any_marked_tail_loop_rounds_le (blocks : Slice U8) (j : Usize) :
    Bounded (reasm.any_marked_tail_loop blocks j) ((Slice.len blocks).val - j.val) := by
  generalize hk : (Slice.len blocks).val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [reasm.any_marked_tail_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j (Slice.len blocks) (by scalar_tac)
      have IH : Bounded (reasm.any_marked_tail_loop blocks nxt)
          ((Slice.len blocks).val - nxt.val) := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem reasm.any_marked_tail.work (blocks : Slice U8) (j : Usize) :
    Bounded (reasm.any_marked_tail blocks j) (1 + ((Slice.len blocks).val - j.val)) := by
  unfold reasm.any_marked_tail
  bound_done

theorem reasm.any_marked_loop_rounds_le (blocks : Slice U8) (j : Usize) :
    Bounded (reasm.any_marked_loop blocks j) (1 + ((Slice.len blocks).val - j.val)) := by
  generalize hk : (Slice.len blocks).val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [reasm.any_marked_loop]
    have IH : ∀ nxt, j + 8#usize = ok nxt → nxt ≤ Slice.len blocks →
        Bounded (reasm.any_marked_loop blocks nxt) (1 + ((Slice.len blocks).val - nxt.val)) := by
      intro nxt hnxt hle
      have hv := Counted.uscalar_add_ok hnxt
      exact ih _ (by scalar_tac) nxt rfl
    clear ih
    bound_done

end fictionet_layer_ip.Counted
