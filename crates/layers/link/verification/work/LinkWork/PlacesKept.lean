import FictionetLayerLinkCounted.discovery_Link_drop_owed_na_loop
import FictionetLayerLinkCounted.discovery_Link_timers_loop0
import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Lemmas.KeptPlaces
import LinkLayer.Lemmas.ResCap.Helpers

/-! # The places of the tables, as the counted calls find and leave them

The program gives the neighbour tables their places. A call reads as many rows as there are places, and leaves as
many. -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState LinkLayerArp
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The rows read from the Neighbor Cache are as many as it has places. -/
theorem cache_capacity (self : lm.NdState) (rows : Slice nd.Neighbour6)
    (read : lm.mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref self.cache = ok rows) :
    (Slice.len rows).val ≤ self.cache.val.length := by
  obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans read)
  exact (cache_slice_len _).le

/-- `Link::neighbours_len` answers the number of places for IPv4 neighbours. -/
theorem neighbours_capacity (self : lm.State) (count : Usize)
    (run : fictionet_layer_link.Link.neighbours_len lm.mem self = ok count) : count.val ≤ self.neighbours.val.length := by
  obtain rfl := Library.ok_inj ((neighbours_len_eq self).symm.trans run)
  exact (nb_slice_len _).le

/-- A step that keeps the places keeps those of the Neighbor Cache. -/
theorem cache_places {a b : lm.State} {moved : Prop} (step : StepKept a b moved) :
    b.nd.cache.val.length = a.nd.cache.val.length := (tablePlaces_eq.mp step.places).2.1

theorem Link.queue_up_places {a b : lm.State} {item : OwedUp} {limit : Usize} {queued : Bool} {cost : Nat}
    (run : (Link.queue_up lm.mem a item limit).run = ok ((queued, b), cost)) :
    b.neighbours.val.length = a.neighbours.val.length :=
  (tablePlaces_eq.mp (LinkLayerState.queue_up_places ((Link.queue_up.erase lm.mem a item limit (queued, b)).mpr ⟨cost, run⟩))).1

theorem discovery.Link.routers_changed_places {a b : lm.State} {delta : U64} {cost : Nat}
    (run : (discovery.Link.routers_changed lm.mem a delta).run = ok (b, cost)) :
    b.nd.cache.val.length = a.nd.cache.val.length :=
  cache_places (routers_changed_step_kept ((discovery.Link.routers_changed.erase lm.mem a delta b).mpr ⟨cost, run⟩))

theorem nd.Nd.drop_router_places {a b : lm.NdState} {router : U128} {cost : Nat}
    (run : (nd.Nd.drop_router lm.mem a router).run = ok (b, cost)) : b.cache.val.length = a.cache.val.length := by
  rw [LinkLayerResCap.drop_router_cache ((nd.Nd.drop_router.erase lm.mem a router b).mpr ⟨cost, run⟩)]

theorem discovery.Link.remove_router_places {a b : lm.State} {router : U128} {cost : Nat}
    (run : (discovery.Link.remove_router lm.mem a router).run = ok (b, cost)) :
    b.nd.cache.val.length = a.nd.cache.val.length :=
  cache_places (remove_router_step_kept ((discovery.Link.remove_router.erase lm.mem a router b).mpr ⟨cost, run⟩))

theorem discovery.Link.neighbour_timer_places {a b : lm.State} {now : U64} {row : nd.Neighbour6} {cost : Nat}
    (run : (discovery.Link.neighbour_timer lm.mem a now row).run = ok (b, cost)) :
    b.nd.cache.val.length = a.nd.cache.val.length :=
  cache_places (neighbour_timer_step_kept ((discovery.Link.neighbour_timer.erase lm.mem a now row b).mpr ⟨cost, run⟩))

theorem discovery.Link.unsendable6_places {a b : lm.State} {now : U64} {place : Usize} {cost : Nat}
    (run : (discovery.Link.unsendable6 lm.mem a now place).run = ok (b, cost)) :
    b.nd.cache.val.length = a.nd.cache.val.length :=
  cache_places (unsendable6_step_kept ((discovery.Link.unsendable6.erase lm.mem a now place b).mpr ⟨cost, run⟩))

theorem discovery.Link.drop_owed_na_places {a b : lm.State} {address : U128} {cost : Nat}
    (run : (discovery.Link.drop_owed_na lm.mem a address).run = ok (b, cost)) :
    b.nd.cache.val.length = a.nd.cache.val.length :=
  cache_places (drop_owed_na_step_kept ((discovery.Link.drop_owed_na.erase lm.mem a address b).mpr ⟨cost, run⟩))

end fictionet_layer_link.Counted
