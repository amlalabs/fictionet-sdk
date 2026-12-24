import FictionetLayerLinkCounted.Link_has_resolution_credit_loop0
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of counting entries in fixed tables -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.has_resolution_credit_loop0_rounds_le (rows : Slice Neighbour) (count at_ : Usize) :
    Bounded (Link.has_resolution_credit_loop0 rows count at_)
      (((Slice.len rows).val - at_.val) * (1 + pending.cost)) := by
  generalize hk : (Slice.len rows).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing count at_ with
  | _ k ih =>
    subst hk
    rw [Link.has_resolution_credit_loop0]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len rows) (by scalar_tac)
      have IH : ∀ count, Bounded (Link.has_resolution_credit_loop0 rows count nxt)
          (((Slice.len rows).val - nxt.val) * (1 + pending.cost)) := fun count => ih _ (by scalar_tac) count nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Link.has_resolution_credit_loop1_rounds_le (rows : Slice nd.Neighbour6) (count at_ : Usize) :
    Bounded (Link.has_resolution_credit_loop1 rows count at_) ((Slice.len rows).val - at_.val) := by
  generalize hk : (Slice.len rows).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing count at_ with
  | _ k ih =>
    subst hk
    rw [Link.has_resolution_credit_loop1]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len rows) (by scalar_tac)
      have IH : ∀ count, Bounded (Link.has_resolution_credit_loop1 rows count nxt)
          ((Slice.len rows).val - nxt.val) := fun count => ih _ (by scalar_tac) count nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
