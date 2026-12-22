import FictionetLayerLinkCounted.Link_withdraw4_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerLinkCounted.discovery_Link_remove_router_loop
import FictionetLayerLinkCounted.nd_Nd_drop_router_loop
import FictionetLayerLinkCounted.nd_cache_is_router_in_loop

/-! # Work of ordinary address-table maintenance -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.withdraw4_loop_rounds_le (limit at_ : Usize) (places : Slice U32) :
    Bounded (Link.withdraw4_loop limit at_ places) (limit.val - at_.val) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing places at_ with
  | _ k ih =>
    subst hk
    rw [Link.withdraw4_loop]
    apply Bounded.bind_lift
    intro nxt run
    have hv := Counted.uscalar_add_ok run
    bound_ite
    · have IH : ∀ places, Bounded (Link.withdraw4_loop limit nxt places)
          (limit.val - nxt.val) := fun places => ih _ (by scalar_tac) nxt places rfl
      clear ih
      bound_done
    · bound_done

theorem nd.cache_is_router_in_loop_rounds_le (cache : Slice nd.Neighbour6)
    (address : U128) (at_ : Usize) :
    Bounded (nd.cache_is_router_in_loop cache address at_) ((Slice.len cache).val - at_.val) := by
  generalize hk : (Slice.len cache).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.cache_is_router_in_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len cache) (by scalar_tac)
      have IH : Bounded (nd.cache_is_router_in_loop cache address nxt)
          ((Slice.len cache).val - nxt.val) := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

private theorem update_length {α : Type} (s : Slice α) (at_ : Usize) (x : α)
    (out : Slice α) (run : Slice.update s at_ x = ok out) : out.length = s.length := by
  unfold Slice.update at run
  split at run <;> simp_all [Slice.length]
  subst out
  simp only [Slice.from_val, List.length_set]

theorem nd.Nd.drop_router_loop_rounds_le (router : U128) (at_ : Usize) (dests : Slice nd.Dest6) :
    Bounded (nd.Nd.drop_router_loop router at_ dests) ((Slice.len dests).val - at_.val) := by
  generalize hk : (Slice.len dests).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing dests at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.drop_router_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len dests) (by scalar_tac)
      have IH : ∀ nextDests, nextDests.length = dests.length →
          Bounded (nd.Nd.drop_router_loop router nxt nextDests)
            ((Slice.len dests).val - nxt.val) := by
        intro nextDests same
        have lenEq : (Slice.len nextDests).val = (Slice.len dests).val := by
          simpa only [Slice.len_val] using same
        rw [← lenEq]
        apply ih _ (by rw [lenEq]; scalar_tac) nxt nextDests rfl
      clear ih
      have updateLen := update_length dests at_
      bound_done
    · bound_done

theorem discovery.Link.remove_router_loop_rounds_le (router : U128) (routers : Slice nd.Router6)
    (removed : U64) (at_ : Usize) :
    Bounded (discovery.Link.remove_router_loop router routers removed at_)
      ((Slice.len routers).val - at_.val) := by
  generalize hk : (Slice.len routers).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing routers removed at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.remove_router_loop]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len routers) (by scalar_tac)
      have IH : ∀ nextRouters count, nextRouters.length = routers.length →
          Bounded (discovery.Link.remove_router_loop router nextRouters count nxt)
            ((Slice.len routers).val - nxt.val) := by
        intro nextRouters count same
        have lenEq : (Slice.len nextRouters).val = (Slice.len routers).val := by
          simpa only [Slice.len_val] using same
        rw [← lenEq]
        apply ih _ (by rw [lenEq]; scalar_tac) nextRouters count nxt rfl
      have IHkeep : Bounded (discovery.Link.remove_router_loop router routers removed nxt)
          ((Slice.len routers).val - nxt.val) := IH routers removed rfl
      have updateLen := update_length routers at_
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
