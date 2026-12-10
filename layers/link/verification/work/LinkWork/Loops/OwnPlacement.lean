import FictionetLayerLinkCounted.nd_own_place_in_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of an owned-address index lookup -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.own_place_in_loop_rounds_le (owned : Slice nd.Own) (address : U128) (at_ : Usize) :
    Bounded (nd.own_place_in_loop owned address at_) ((Slice.len owned).val - at_.val) := by
  generalize hk : (Slice.len owned).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.own_place_in_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len owned) (by scalar_tac)
      have IH : Bounded (nd.own_place_in_loop owned address nxt) ((Slice.len owned).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
