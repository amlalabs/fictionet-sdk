import FictionetLayerLinkCounted.discovery_Link_parameters
import FictionetLayerLinkCounted.nd_Nd_entry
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

theorem nd.Nd.reachable_router_loop_work (self : ArrayNd) (limit at_ : Usize)
    (queryWork : Nat)
    (queryCost : ∀ address, Bounded (nd.Nd.resolved Mem self address) queryWork) :
    Bounded (nd.Nd.reachable_router_loop Mem self limit at_)
      ((limit.val - at_.val) * (2 + queryWork)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.reachable_router_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : Bounded (nd.Nd.reachable_router_loop Mem self limit nxt)
          ((limit.val - nxt.val) * (2 + queryWork)) := ih _ (by scalar_tac) nxt rfl
      clear ih
      have remaining : limit.val - at_.val = (limit.val - nxt.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      bound_done
    · bound_done

theorem nd.Nd.entry_configured_work (self : ArrayNd) (address : U128) :
    Bounded (nd.Nd.entry Mem self address) 12 := by
  have placeCost : Bounded (nd.Nd.place Mem self address) 10 := by
    apply nd.Nd.place.work (N := 8)
    intro rows run
    change Array.Insts.CoreConvertAsRefSlice.as_ref self.cache = ok rows at run
    rw [array_as_ref_eq] at run
    have eq := Library.ok_inj run
    subst rows
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.cache.property]
    decide
  unfold nd.Nd.entry
  apply (Bounded.bind_tick (K := 11))
  apply (Bounded.bind (K₂ := 1) placeCost)
  intro at_
  bound_done

theorem nd.Nd.resolved_configured_work (self : ArrayNd) (address : U128) :
    Bounded (nd.Nd.resolved Mem self address) 13 := by
  have entryCost := nd.Nd.entry_configured_work self address
  unfold nd.Nd.resolved
  apply (Bounded.bind_tick (K := 12))
  apply (Bounded.bind (K₂ := 0) entryCost)
  intro entry
  bound_done_split

theorem nd.Nd.reachable_router_loop_rounds_le (self : ArrayNd) (limit at_ : Usize) :
    Bounded (nd.Nd.reachable_router_loop Mem self limit at_)
      ((limit.val - at_.val) * 15) :=
  nd.Nd.reachable_router_loop_work self limit at_ 13 (nd.Nd.resolved_configured_work self)

theorem nd.Nd.routers_len_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.routers_len Mem self) 2 := by
  unfold nd.Nd.routers_len
  bound_done

theorem nd.Nd.reachable_router_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.reachable_router Mem self) 33 := by
  unfold nd.Nd.reachable_router
  change Bounded _ (1 + (2 + 30))
  apply Bounded.bind_tick
  apply Bounded.bind_dep (nd.Nd.routers_len_configured_work self)
  intro count c run
  have native := (nd.Nd.routers_len.erase Mem self count).mpr ⟨c, run⟩
  rw [LinkLayerNdCore.routers_len_eq] at native
  have e := Library.ok_inj native
  subst count
  have work := nd.Nd.reachable_router_loop_rounds_le self 2#usize 0#usize
  have numeric : ((2#usize).val - (0#usize).val) * 15 = 30 := by scalar_tac
  rw [numeric] at work
  exact work

theorem nd.Nd.any_router_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.any_router Mem self) 4 := by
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

theorem nd.Nd.default_router_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.default_router Mem self) 38 := by
  unfold nd.Nd.default_router
  change Bounded _ (1 + (33 + 4))
  apply Bounded.bind_tick
  apply Bounded.bind (nd.Nd.reachable_router_configured_work self)
  intro address
  bound_ite
  · exact Bounded.pure_le _ _
  · exact nd.Nd.any_router_configured_work self


theorem discovery.Link.parameters_configured_work (self : ArrayLink) :
    Bounded (discovery.Link.parameters Mem self) 39 := by
  unfold discovery.Link.parameters
  have router := nd.Nd.default_router_configured_work self.nd
  bound_done

end fictionet_layer_link.Counted
