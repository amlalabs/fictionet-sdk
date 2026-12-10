import FictionetLayerLinkCounted.Link_first_empty_loop
import FictionetLayerLinkCounted.nd_Nd_first_empty_loop
import FictionetLayerLinkCounted.nd_Nd_any_router_loop
import FictionetLayerLinkCounted.nd_Nd_is_router_loop
import FictionetLayerLinkCounted.nd_Nd_has_tentative_loop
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

end fictionet_layer_link.Counted
