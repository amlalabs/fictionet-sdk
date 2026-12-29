import FictionetLayerLinkCounted.discovery_Link_parameters
import FictionetLayerLinkCounted.nd_Nd_entry
import LinkWork.PlacesKept
import LinkLayer.Inv.State.Memory
import LinkWork.RouterSearch
import LinkLayer.Lemmas.Nd.Core.Lengths
import Library
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerLinkCounted.discovery_Link_owe_parameters
import FictionetLayerLinkCounted.discovery_Link_routers_changed
import FictionetLayerLinkCounted.nd_Nd_default_router
import FictionetLayerLinkCounted.nd_Nd_reachable_router_loop
import FictionetLayerLinkCounted.nd_Nd_resolved

/-! # Composition of the router table query work -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem nd.Nd.reachable_router_loop_work (self : lm.NdState) (limit at_ : Usize)
    (queryWork : Nat)
    (queryCost : ∀ address, Bounded (nd.Nd.resolved lm.mem self address) queryWork) :
    Bounded (nd.Nd.reachable_router_loop lm.mem self limit at_)
      ((limit.val - at_.val) * (2 + queryWork)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.reachable_router_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : Bounded (nd.Nd.reachable_router_loop lm.mem self limit nxt)
          ((limit.val - nxt.val) * (2 + queryWork)) := ih _ (by scalar_tac) nxt rfl
      clear ih
      have remaining : limit.val - at_.val = (limit.val - nxt.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      bound_done
    · bound_done

theorem nd.Nd.place_configured_work (self : lm.NdState) (address : U128) :
    Bounded (nd.Nd.place lm.mem self address) (2 + self.cache.val.length) :=
  (nd.Nd.place.work lm.mem self address (cache_capacity self)).mono (by omega)

theorem nd.Nd.entry_configured_work (self : lm.NdState) (address : U128) :
    Bounded (nd.Nd.entry lm.mem self address) (4 + self.cache.val.length) := by
  have cacheLength := cache_capacity self
  unfold nd.Nd.entry
  bound_done

theorem nd.Nd.resolved_configured_work (self : lm.NdState) (address : U128) :
    Bounded (nd.Nd.resolved lm.mem self address) (5 + self.cache.val.length) := by
  have entryCost := nd.Nd.entry_configured_work self address
  unfold nd.Nd.resolved
  bound_done_split

theorem nd.Nd.reachable_router_loop_rounds_le (self : lm.NdState) (limit at_ : Usize) :
    Bounded (nd.Nd.reachable_router_loop lm.mem self limit at_)
      ((limit.val - at_.val) * (2 + (5 + self.cache.val.length))) :=
  nd.Nd.reachable_router_loop_work self limit at_ _ (nd.Nd.resolved_configured_work self)

theorem nd.Nd.routers_len_configured_work (self : lm.NdState) :
    Bounded (nd.Nd.routers_len lm.mem self) 2 := by
  unfold nd.Nd.routers_len
  bound_done

theorem nd.Nd.reachable_router_configured_work (self : lm.NdState) :
    Bounded (nd.Nd.reachable_router lm.mem self) (17 + 2 * self.cache.val.length) := by
  unfold nd.Nd.reachable_router
  rw [show 17 + 2 * self.cache.val.length = 1 + (2 + 2 * (2 + (5 + self.cache.val.length))) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind_dep (nd.Nd.routers_len_configured_work self)
  intro count c run
  have native := (nd.Nd.routers_len.erase lm.mem self count).mpr ⟨c, run⟩
  rw [LinkLayerNdCore.routers_len_eq] at native
  have e := Library.ok_inj native
  subst count
  exact nd.Nd.reachable_router_loop_rounds_le self 2#usize 0#usize

theorem nd.Nd.any_router_configured_work (self : lm.NdState) :
    Bounded (nd.Nd.any_router lm.mem self) 4 := by
  unfold nd.Nd.any_router
  change Bounded _ (1 + (1 + 2))
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows read
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.routers = ok rows at read
  rw [array_as_ref_eq] at read
  have eq := Library.ok_inj read
  subst rows
  have loop := nd.Nd.any_router_loop_rounds_le self.router_next self.routers.to_slice
    (Slice.len self.routers.to_slice) 0#usize
  have numeric : (Slice.len self.routers.to_slice).val - (0#usize).val = 2 := by
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.routers.property]
    scalar_tac
  rw [numeric] at loop
  exact loop

theorem nd.Nd.default_router_configured_work (self : lm.NdState) :
    Bounded (nd.Nd.default_router lm.mem self) (22 + 2 * self.cache.val.length) := by
  unfold nd.Nd.default_router
  rw [show 22 + 2 * self.cache.val.length = 1 + ((17 + 2 * self.cache.val.length) + 4) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind (nd.Nd.reachable_router_configured_work self)
  intro address
  bound_ite
  · exact Bounded.pure_le _ _
  · exact nd.Nd.any_router_configured_work self


theorem discovery.Link.parameters_configured_work (self : lm.State) :
    Bounded (discovery.Link.parameters lm.mem self) (23 + 2 * self.nd.cache.val.length) := by
  unfold discovery.Link.parameters
  have router := nd.Nd.default_router_configured_work self.nd
  bound_done

end fictionet_layer_link.Counted
