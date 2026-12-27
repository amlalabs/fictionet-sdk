import LinkWork.Loops.TimerWork
import LinkWork.Loops.Ranked

/-! # Configured router and neighbour table call costs -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

/-- The configured neighbour table has eight places. -/
theorem cache_capacity (cache : Array nd.Neighbour6 8#usize) (rows : Slice nd.Neighbour6)
    (read : Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref cache = ok rows) :
    (Slice.len rows).val ≤ 8 := by
  change Array.Insts.CoreConvertAsRefSlice.as_ref cache = ok rows at read
  rw [array_as_ref_eq] at read
  have e := Library.ok_inj read
  subst rows
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, cache.property]
  scalar_tac

private theorem routerCapacity (self : ArrayNd) (rows : Slice nd.Router6)
    (read : Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref self.routers = ok rows) :
    (Slice.len rows).val ≤ 2 := by
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.routers = ok rows at read
  rw [array_as_ref_eq] at read
  have e := Library.ok_inj read
  subst rows
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.routers.property]
  scalar_tac

theorem nd.Nd.place_configured_work (self : ArrayNd) (address : U128) :
    Bounded (nd.Nd.place Mem self address) 10 :=
  nd.Nd.place.work (N := 8) Mem self address (cache_capacity self.cache)

theorem nd.Nd.first_empty_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.first_empty Mem self) 10 :=
  nd.Nd.first_empty.work (N := 8) Mem self (cache_capacity self.cache)

theorem nd.Nd.is_router_configured_work (self : ArrayNd) (address : U128) :
    Bounded (nd.Nd.is_router Mem self address) 4 :=
  nd.Nd.is_router.work (N := 2) Mem self address (routerCapacity self)

theorem discovery.Link.claim_of_configured_work (self : ArrayLink) (address : U128)
    (solicit : nd.Solicit) :
    Bounded (discovery.Link.claim_of Mem self address solicit) 5 := by
  unfold discovery.Link.claim_of
  change Bounded _ (1 + 4)
  apply Bounded.bind_tick
  apply Bounded.bind (K₂ := 0) (nd.Nd.is_router_configured_work self.nd address)
  intro router
  bound_done_split

theorem nd.Nd.victim_configured_work (self : ArrayNd) (claim : nd.Claim) :
    Bounded (nd.Nd.victim Mem self claim)
      (1 + (2 + (10 + (1 + 8 * (3 + nd.place_rank.cost + nd.place_age.cost + nd.may_take.cost + 2))))) := by
  unfold nd.Nd.victim
  apply Bounded.bind_tick
  apply Bounded.bind_dep (nd.Nd.cache_len_configured_work self)
  intro count w run
  have native := (nd.Nd.cache_len.erase Mem self count).mpr ⟨w, run⟩
  rw [LinkLayerNdCore.cache_len_eq] at native
  have e := Library.ok_inj native
  subst count
  apply Bounded.bind (nd.Nd.first_empty_configured_work self)
  intro empty
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_storage
    intro cache _
    have work := nd.Nd.victim_loop_rounds_le Mem self.own self.own_len self.cache
      self.routers self.base_reachable_ms self.reachable_ms self.retrans_ms
      self.cur_hop_limit self.link_mtu self.dad_transmits self.solicitations
      self.solicit_at self.random self.nonces self.generation self.router_told self.router_next self.dests
      self.enabled self.enabled_at self.rs_delay self.last_rs self.ns_unheld
      self.dest_next claim 8#usize cache 8#usize nd.PLACE_RANKS core.num.U64.MAX
      0#usize (R := 2) (routerCapacity self)
    have h : (8#usize).val - (0#usize).val = 8 := by scalar_tac
    rw [h] at work
    exact work

theorem discovery.Link.remove_router_configured_work (self : ArrayLink) (address : U128) :
    Bounded (discovery.Link.remove_router Mem self address) 98 := by
  unfold discovery.Link.remove_router
  change Bounded _ (1 + (1 + (2 + (10 + 84))))
  apply Bounded.bind_tick
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_storage
    intro pair read
    rcases pair with ⟨rows, back⟩
    change Array.Insts.CoreConvertAsMutSlice.as_mut self.nd.routers = ok (rows, back) at read
    rw [array_as_mut_eq] at read
    have e := (Library.ok_pair_inj read).1
    subst rows
    have work := discovery.Link.remove_router_loop_rounds_le address self.nd.routers.to_slice 0#u64 0#usize
    have h : (Slice.len self.nd.routers.to_slice).val - (0#usize).val = 2 := by
      simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.nd.routers.property]
      scalar_tac
    rw [h] at work
    apply Bounded.bind work
    rintro ⟨rows, count⟩
    apply Bounded.bind (K₂ := 84) (nd.Nd.drop_router_configured_work _ address)
    intro next
    exact discovery.Link.routers_changed_configured_work _ count

end fictionet_layer_link.Counted
