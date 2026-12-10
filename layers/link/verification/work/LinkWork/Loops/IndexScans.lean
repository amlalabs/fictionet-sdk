import LinkWork.RouterSearch
import FictionetLayerLinkCounted.nd_dest_place_in_loop
import FictionetLayerLinkCounted.nd_Nd_place_loop
import FictionetLayerLinkCounted.Link_place4_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of the index lookup traversals -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.dest_place_in_loop_rounds_le (dests : Slice nd.Dest6) (destination : U128) (at_ : Usize) :
    Bounded (nd.dest_place_in_loop dests destination at_) ((Slice.len dests).val - at_.val) := by
  generalize hk : (Slice.len dests).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.dest_place_in_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len dests) (by scalar_tac)
      have IH : Bounded (nd.dest_place_in_loop dests destination nxt) ((Slice.len dests).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Link.place4_loop_rounds_le (limit : Usize) (address : U32) (addresses : Slice U32) (at_ : Usize) :
    Bounded (Link.place4_loop limit address addresses at_) (limit.val - at_.val) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Link.place4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : Bounded (Link.place4_loop limit address addresses nxt) (limit.val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
