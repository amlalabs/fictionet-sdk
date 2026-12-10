import FictionetLayerLinkCounted.Link_first_empty_loop
import FictionetLayerLinkCounted.nd_Nd_first_empty_loop
import FictionetLayerLinkCounted.nd_Nd_any_router_loop
import FictionetLayerLinkCounted.nd_Nd_is_router_loop
import FictionetLayerLinkCounted.nd_Nd_has_tentative_loop
import FictionetLayerLinkCounted.nd_Nd_active_count_loop
import FictionetLayerLinkCounted.nd_Nd_assigned_source_loop
import FictionetLayerLinkCounted.nd_own_place_in_loop
import FictionetLayerLinkCounted.nd_router_in_loop
import FictionetLayerLinkCounted.Link_ours_loop
import FictionetLayerLinkCounted.Link_broadcast4_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work bounds for table scans

A successful scan costs no more than the number of entries left to read.
The proof makes no assumptions about the entries. -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.first_empty_loop_rounds_le (neighbours : Slice Neighbour) (at_ : Usize) :
    Bounded (Link.first_empty_loop neighbours at_) ((Slice.len neighbours).val - at_.val) := by
  generalize hk : (Slice.len neighbours).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Link.first_empty_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len neighbours) (by scalar_tac)
      have IH : Bounded (Link.first_empty_loop neighbours nxt) ((Slice.len neighbours).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem nd.Nd.first_empty_loop_rounds_le (cache : Slice nd.Neighbour6) (at_ : Usize) :
    Bounded (nd.Nd.first_empty_loop cache at_) ((Slice.len cache).val - at_.val) := by
  generalize hk : (Slice.len cache).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.first_empty_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len cache) (by scalar_tac)
      have IH : Bounded (nd.Nd.first_empty_loop cache nxt) ((Slice.len cache).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem nd.Nd.any_router_loop_rounds_le (routers : Slice nd.Router6) (at_ : Usize) :
    Bounded (nd.Nd.any_router_loop routers at_) ((Slice.len routers).val - at_.val) := by
  generalize hk : (Slice.len routers).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.any_router_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len routers) (by scalar_tac)
      have IH : Bounded (nd.Nd.any_router_loop routers nxt) ((Slice.len routers).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem nd.Nd.is_router_loop_rounds_le (address : U128) (routers : Slice nd.Router6) (at_ : Usize) :
    Bounded (nd.Nd.is_router_loop address routers at_) ((Slice.len routers).val - at_.val) := by
  generalize hk : (Slice.len routers).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.is_router_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len routers) (by scalar_tac)
      have IH : Bounded (nd.Nd.is_router_loop address routers nxt) ((Slice.len routers).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem nd.Nd.has_tentative_loop_rounds_le (owned : Slice nd.Own) (at_ : Usize) :
    Bounded (nd.Nd.has_tentative_loop owned at_) ((Slice.len owned).val - at_.val) := by
  generalize hk : (Slice.len owned).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.has_tentative_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len owned) (by scalar_tac)
      have IH : Bounded (nd.Nd.has_tentative_loop owned nxt) ((Slice.len owned).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done


theorem nd.Nd.active_count_loop_rounds_le (cache : Slice nd.Neighbour6) (count at_ : Usize) :
    Bounded (nd.Nd.active_count_loop cache count at_) ((Slice.len cache).val - at_.val) := by
  generalize hk : (Slice.len cache).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing count at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.active_count_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len cache) (by scalar_tac)
      have IH : ∀ count, Bounded (nd.Nd.active_count_loop cache count nxt)
          ((Slice.len cache).val - nxt.val) := fun count => ih _ (by scalar_tac) count nxt rfl
      clear ih
      bound_done
    · bound_done

theorem nd.Nd.assigned_source_loop_rounds_le (owned : Slice nd.Own) (at_ : Usize) :
    Bounded (nd.Nd.assigned_source_loop owned at_) ((Slice.len owned).val - at_.val) := by
  generalize hk : (Slice.len owned).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.assigned_source_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len owned) (by scalar_tac)
      have IH : Bounded (nd.Nd.assigned_source_loop owned nxt) ((Slice.len owned).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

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

theorem nd.router_in_loop_rounds_le (routers : Slice nd.Router6) (address : U128) (at_ : Usize) :
    Bounded (nd.router_in_loop routers address at_) ((Slice.len routers).val - at_.val) := by
  generalize hk : (Slice.len routers).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.router_in_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len routers) (by scalar_tac)
      have IH : Bounded (nd.router_in_loop routers address nxt) ((Slice.len routers).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done


theorem Link.ours_loop_rounds_le (limit : Usize) (address : U32)
    (addresses : Slice U32) (at_ : Usize) :
    Bounded (Link.ours_loop limit address addresses at_) (limit.val - at_.val) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Link.ours_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : Bounded (Link.ours_loop limit address addresses nxt) (limit.val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Link.broadcast4_loop_rounds_le (limit : Usize) (address : U32)
    (addresses : Slice U32) (at_ : Usize) :
    Bounded (Link.broadcast4_loop limit address addresses at_) (limit.val - at_.val) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Link.broadcast4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : Bounded (Link.broadcast4_loop limit address addresses nxt) (limit.val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
