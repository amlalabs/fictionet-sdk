import RouterProofs.Work.Interface.PlacesOps
import RouterProofs.Work.Interface.PlacesTimersArrive
import RouterProofs.Top.BridgePlacesNd6Core
import LinkWork.Loops.RingScan
import LinkWork.Loops.RingUpdate
import LinkWork.Loops.IndexScans
import LinkWork.Loops.CapacityCounts
import LinkWork.Loops.UnheldSearch
import LinkWork.Loops.Ranked
import LinkWork.Tables
import LinkWork.Capacity
import LinkWork.SearchCalls
import LinkWork.Deadline
import FictionetLayerLinkCounted.discovery_Link_sending6
import FictionetLayerLinkCounted.discovery_Link_resolve6
import FictionetLayerLinkCounted.discovery_Link_resolve6_now
import FictionetLayerLinkCounted.discovery_Link_apply6
import FictionetLayerLinkCounted.discovery_Link_fail_resolution6
import FictionetLayerLinkCounted.discovery_Link_finish_apply6
import FictionetLayerLinkCounted.discovery_Link_forget6
import FictionetLayerLinkCounted.discovery_Link_remove_router_loop
import FictionetLayerLinkCounted.discovery_Link_pass_router
import FictionetLayerLinkCounted.discovery_Link_prune_owed
import FictionetLayerLinkCounted.discovery_Link_dad_timer
import FictionetLayerLinkCounted.discovery_Link_neighbour_timer
import FictionetLayerLinkCounted.discovery_Link_unsendable6
import FictionetLayerLinkCounted.discovery_Link_claim_of
import FictionetLayerLinkCounted.nd_Nd_set_dest
import FictionetLayerLinkCounted.nd_Nd_dest_place
import FictionetLayerLinkCounted.nd_Nd_victim_loop
import FictionetLayerLinkCounted.nd_Nd_is_router_loop
import FictionetLayerLinkCounted.nd_Nd_entry
import FictionetLayerLinkCounted.nd_Nd_listens_loop
import FictionetLayerLinkCounted.Link_owes_failure_loop

/-! # Router `RouterLink` Neighbor Discovery, `wrap` (IPv6), and `want` (IPv6) work bounds

Provides tight concrete step bounds for `RouterLink` ND maintenance,
`discovery::Link::timers`, `discovery::Link::prune_owed`, `Link::wrap` on IPv6
(`≤ 2000`), and `Link::want` on IPv6 (`≤ 10000`), all guarded by `PlacesLinkInv`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Router `RouterLink` table capacity helpers and small ND bounds -/

theorem places_cache_len_le (self : PNd) (rows : Slice nd.Neighbour6)
    (h : Effect.Places.placesMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref
      self.cache = ok rows) :
    (Slice.len rows).val ≤ 8 := by
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.cache = ok rows at h
  rw [LinkLayerState.array_as_ref_eq] at h
  obtain rfl := Library.ok_inj h
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.cache.property]
  decide

theorem places_routers_len_le (self : PNd) (rows : Slice nd.Router6)
    (h : Effect.Places.placesMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref
      self.routers = ok rows) :
    (Slice.len rows).val ≤ 2 := by
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.routers = ok rows at h
  rw [LinkLayerState.array_as_ref_eq] at h
  obtain rfl := Library.ok_inj h
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.routers.property]
  decide

theorem places_dests_len_le (self : PNd) (rows : Slice nd.Dest6)
    (h : Effect.Places.placesMem.coreconvertAsRefSelf_Destinations6SliceDest6Inst.as_ref
      self.dests = ok rows) :
    (Slice.len rows).val ≤ 8 := by
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.dests = ok rows at h
  rw [LinkLayerState.array_as_ref_eq] at h
  obtain rfl := Library.ok_inj h
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.dests.property]
  decide

theorem places_neighbours_slice_len_le (self : PLink) (rows : Slice Neighbour)
    (h : Effect.Places.placesMem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref
      self.neighbours = ok rows) :
    (Slice.len rows).val ≤ 8 := by
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.neighbours = ok rows at h
  rw [LinkLayerState.array_as_ref_eq] at h
  obtain rfl := Library.ok_inj h
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.neighbours.property]
  decide

theorem places_nd_cache_len_work (self : PNd) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem self) 2 := by
  unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done

theorem places_nd_place_work (self : PNd) (addr : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.place Effect.Places.placesMem self addr) 10 :=
  fictionet_layer_link.Counted.nd.Nd.place.work (N := 8) Effect.Places.placesMem self addr
    (places_cache_len_le self)

theorem places_nd_first_empty_work (self : PNd) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.first_empty Effect.Places.placesMem self) 10 :=
  fictionet_layer_link.Counted.nd.Nd.first_empty.work (N := 8) Effect.Places.placesMem self
    (places_cache_len_le self)

theorem places_nd_is_router_work (self : PNd) (addr : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.is_router Effect.Places.placesMem self addr) 4 :=
  fictionet_layer_link.Counted.nd.Nd.is_router.work (N := 2) Effect.Places.placesMem self addr
    (places_routers_len_le self)

theorem places_nd_entry_work (self : PNd) (addr : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.entry Effect.Places.placesMem self addr) 14 := by
  unfold fictionet_layer_link.Counted.nd.Nd.entry
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (places_nd_place_work self addr) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
  dsimp only
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_lift; intro _ _
    bound_ite <;> exact Bounded.pure_le _ _

theorem places_nd_dest_place_work (self : PNd) (dst : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.dest_place Effect.Places.placesMem self dst) 11 := by
  unfold fictionet_layer_link.Counted.nd.Nd.dest_place fictionet_layer_link.Counted.nd.dest_place_in
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun rows hrows => ?_) (by omega)
  have hle := places_dests_len_le self rows hrows
  refine Bounded.bind_tick_sub ?_ (by omega)
  exact (fictionet_layer_link.Counted.nd.dest_place_in_loop_rounds_le rows dst 0#usize).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl; omega)

theorem places_nd_set_dest_work (self : PNd) (dst hop : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.set_dest Effect.Places.placesMem self dst hop) 26 := by
  unfold fictionet_layer_link.Counted.nd.Nd.set_dest
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
  dsimp only
  bound_ite
  · exact Bounded.pure_le _ _
  · bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_sub (places_nd_dest_place_work self dst) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_sub (K₁ := 11) (Bounded.ite_same
        (fun _ => places_nd_dest_place_work self 0#u128)
        (fun _ => Bounded.pure_le _ _)) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
        (fun _ => by apply Bounded.bind_lift; intro _ _; apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _)
        (fun _ => Bounded.pure_le _ _)) (fun p _ _ => ?_) (by omega)
      rcases p with ⟨_, _⟩; dsimp only
      refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
      apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _

theorem places_nd_listens_work (self : PNd) (dst : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.listens Effect.Places.placesMem self dst) 32 := by
  have hcost : 1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost +
      8 * (1 + fictionet_layer_link.Counted.nd.solicited_node.cost)) ≤ 32 := by cost_norm; omega
  exact (fictionet_layer_link.Counted.nd.Nd.listens.work (N := 8) Effect.Places.placesMem self dst
    (fun rows run => (Work.Interface.places_owned_success_bounds self rows run).2)).mono hcost

theorem places_claim_of_work (self : PLink) (addr : U128) (sol : nd.Solicit) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.claim_of Effect.Places.placesMem self addr sol) 5 := by
  unfold fictionet_layer_link.Counted.discovery.Link.claim_of
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (places_nd_is_router_work self.nd addr) (fun _ _ _ => ?_) (by omega)
  cases sol <;> bound_done_split

theorem places_nd_victim_work (self : PNd) (claim : nd.Claim) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.victim Effect.Places.placesMem self claim) 200 := by
  have hcost : 1 + (2 + (10 + (1 + 8 * (3 + fictionet_layer_link.Counted.nd.place_rank.cost +
      fictionet_layer_link.Counted.nd.place_age.cost +
      fictionet_layer_link.Counted.nd.may_take.cost + 2)))) ≤ 200 := by cost_norm; omega
  refine Bounded.mono ?_ hcost
  unfold fictionet_layer_link.Counted.nd.Nd.victim
  apply Bounded.bind_tick
  apply Bounded.bind_dep (places_nd_cache_len_work self)
  intro count w hrun
  have hnat := (fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem self count).mpr ⟨w, hrun⟩
  rw [Effect.Interface.places_cache_len_eq] at hnat
  obtain rfl := Library.ok_inj hnat
  apply Bounded.bind (places_nd_first_empty_work self)
  intro _
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_storage
    intro cache _
    have hwork := fictionet_layer_link.Counted.nd.Nd.victim_loop_rounds_le Effect.Places.placesMem
      self.own self.own_len self.cache self.routers self.base_reachable_ms self.reachable_ms
      self.retrans_ms self.cur_hop_limit self.link_mtu self.dad_transmits self.solicitations
      self.solicit_at self.random self.nonces self.generation self.router_told self.router_next
      self.dests self.enabled self.enabled_at self.rs_delay self.last_rs self.ns_unheld
      self.dest_next claim 8#usize cache 8#usize nd.PLACE_RANKS core.num.U64.MAX 0#usize
      (R := 2) (places_routers_len_le self)
    have h8 : (8#usize : Usize).val - (0#usize : Usize).val = 8 := by decide
    rw [h8] at hwork
    exact hwork

theorem places_drop_router_work (self : PNd) (addr : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.drop_router Effect.Places.placesMem self addr) 10 := by
  unfold fictionet_layer_link.Counted.nd.Nd.drop_router
  refine Bounded.bind_tick_sub ?_ (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_storage_sub (fun p hread => ?_) (by omega)
    rcases p with ⟨rows, back⟩
    change Array.Insts.CoreConvertAsMutSlice.as_mut self.dests = ok (rows, back) at hread
    rw [LinkLayerState.array_as_mut_eq] at hread
    obtain rfl := (Library.ok_pair_inj hread).1
    dsimp only
    have hloop := fictionet_layer_link.Counted.nd.Nd.drop_router_loop_rounds_le addr 0#usize
      self.dests.to_slice
    have h8 : (Slice.len self.dests.to_slice).val - (0#usize : Usize).val = 8 := by
      simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.dests.property]; decide
    rw [h8] at hloop
    exact (Bounded.bind (K₂ := 0) hloop fun _ => Bounded.pure _).mono (by omega)

theorem places_routers_changed_work (self : PLink) (d : U64) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.routers_changed Effect.Places.placesMem self d) 85 := by
  unfold fictionet_layer_link.Counted.discovery.Link.routers_changed
  change Bounded _ (1 + (38 + 46))
  apply Bounded.bind_tick
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind (Work.Interface.places_default_router_work _)
  intro _
  bound_ite
  · exact Work.Interface.places_owe_parameters_work _
  · exact Bounded.pure_le _ _

theorem places_remove_router_work (self : PLink) (addr : U128) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.remove_router Effect.Places.placesMem self addr) 99 := by
  unfold fictionet_layer_link.Counted.discovery.Link.remove_router
  change Bounded _ (1 + (1 + (2 + (10 + 85))))
  apply Bounded.bind_tick
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_storage
    rintro ⟨rows, back⟩ hread
    change Array.Insts.CoreConvertAsMutSlice.as_mut self.nd.routers = ok (rows, back) at hread
    rw [LinkLayerState.array_as_mut_eq] at hread
    obtain rfl := (Library.ok_pair_inj hread).1
    dsimp only
    have hloop := fictionet_layer_link.Counted.discovery.Link.remove_router_loop_rounds_le addr
      self.nd.routers.to_slice 0#u64 0#usize
    have h2 : (Slice.len self.nd.routers.to_slice).val - (0#usize : Usize).val = 2 := by
      simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.nd.routers.property]; decide
    rw [h2] at hloop
    apply Bounded.bind hloop
    rintro ⟨_, count⟩; dsimp only
    apply Bounded.bind (K₂ := 85) (places_drop_router_work _ addr)
    intro _
    exact places_routers_changed_work _ count

theorem places_pass_router_work (self : PLink) (router : U128) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.pass_router Effect.Places.placesMem self router) 92 := by
  unfold fictionet_layer_link.Counted.discovery.Link.pass_router
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Work.Interface.places_routers_len_work self.nd) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub
    (fictionet_layer_link.Counted.discovery.Link.router_place.work (N := 2) Effect.Places.placesMem
      self router (places_routers_len_le self.nd)) (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
      (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
    exact (places_routers_changed_work _ 1#u64).mono (by omega)

theorem places_forget6_work (self : PLink) (at_ : Usize) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.forget6 Effect.Places.placesMem self at_) 64 := by
  have hcost : 3 + fictionet_layer_link.Counted.noteWork ≤ 64 := by
    unfold fictionet_layer_link.Counted.noteWork; cost_norm; omega
  refine Bounded.mono ?_ hcost
  have noteCost := fictionet_layer_link.Counted.discovery.Link.note_ns_evicted_work Effect.Places.placesMem
  unfold fictionet_layer_link.Counted.discovery.Link.forget6
  bound_done

theorem places_owes_failure_work (self : PLink) (hop : fictionet_core.addresses.Address)
    (hup : self.owed_up_len.val ≤ 32) :
    Bounded (fictionet_layer_link.Counted.Link.owes_failure Effect.Places.placesMem self hop) 165 := by
  have hloop : ∀ (st len : Usize) (owed : Slice OwedUp) (k : Usize),
      Bounded (fictionet_layer_link.Counted.Link.owes_failure_loop st len hop owed k)
        ((len.val - k.val) * (1 + fictionet_layer_link.Counted.ring_at.cost)) := by
    intro st len owed k
    generalize hm : len.val - k.val = m
    induction m using Nat.strong_induction_on generalizing k with
    | _ m ih =>
      subst hm
      rw [fictionet_layer_link.Counted.Link.owes_failure_loop]
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next k len (by scalar_tac)
        have hstep := _root_.Counted.mul_step (n := len.val)
          (1 + fictionet_layer_link.Counted.ring_at.cost) hnxtv (by scalar_tac)
        rw [hstep]
        refine Bounded.bind_tick_sub ?_ (by omega)
        refine Bounded.bind_sub (fictionet_layer_link.Counted.ring_at.bounded st k (Slice.len owed))
          (fun _ _ _ => ?_) (by omega)
        apply Bounded.bind_lift; intro ou _
        refine Bounded.bind_sub (K₁ := 0) ?_ (fun same _ _ => ?_) (by omega)
        · cases hop with
          | V4 _ =>
            cases ou with
            | Address _ | Parameters _ | Unreachable _ | NoSource _ | GivenUp _ => exact Bounded.pure_le _ _
            | Unreachable4 _ => apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _
          | V6 _ =>
            cases ou with
            | Address _ | Parameters _ | Unreachable4 _ => exact Bounded.pure_le _ _
            | Unreachable _ | NoSource _ | GivenUp _ => apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _
        bound_ite
        · exact Bounded.pure_le _ _
        · apply Bounded.bind_lift; intro k1 hk1
          rw [hnxt] at hk1; obtain rfl := Library.ok_inj hk1
          exact (ih _ (by scalar_tac) nxt rfl).mono (by omega)
      · exact Bounded.pure_le _ _
  have hcost : 1 + 1 + 32 * (1 + fictionet_layer_link.Counted.ring_at.cost) ≤ 165 := by
    cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.owes_failure
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun owed _ => ?_) (by omega)
  refine (hloop self.owed_up_start self.owed_up_len owed 0#usize).mono ?_
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0, Nat.sub_zero]
  have hm := Nat.mul_le_mul_right (1 + fictionet_layer_link.Counted.ring_at.cost) hup
  omega

theorem places_has_resolution_credit_work (self : PLink) (ipv6 : Bool) :
    Bounded (fictionet_layer_link.Counted.Link.has_resolution_credit Effect.Places.placesMem self ipv6) 48 := by
  have hcost : 1 + (1 + 8 * (1 + fictionet_layer_link.Counted.pending.cost)) + (1 + 8) + 2 ≤ 48 := by
    cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.has_resolution_credit
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun nbs hnbs => ?_) (by omega)
  have hnle := places_neighbours_slice_len_le self nbs hnbs
  have hl0 : Bounded (fictionet_layer_link.Counted.Link.has_resolution_credit_loop0 nbs 0#usize 0#usize)
      (8 * (1 + fictionet_layer_link.Counted.pending.cost)) :=
    (fictionet_layer_link.Counted.Link.has_resolution_credit_loop0_rounds_le nbs 0#usize 0#usize).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      exact Nat.mul_le_mul_right _ (by omega))
  refine Bounded.bind_sub hl0 (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun cache hcache => ?_) (by omega)
  have hcle := places_cache_len_le self.nd cache hcache
  have hl1 : Bounded (fictionet_layer_link.Counted.Link.has_resolution_credit_loop1 cache 0#usize 0#usize) 8 :=
    (fictionet_layer_link.Counted.Link.has_resolution_credit_loop1_rounds_le cache 0#usize 0#usize).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl; omega)
  refine Bounded.bind_sub hl1 (fun _ _ _ => ?_) (by omega)
  apply Bounded.bind_lift; intro _ _
  refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
    (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
  apply Bounded.bind_lift; intro _ _
  refine Bounded.bind_sub (Work.Interface.places_up_capacity_work self) (fun _ _ _ => ?_) (by omega)
  apply Bounded.bind_lift; intro _ _
  exact Bounded.pure_le _ _

/-! ## 2. Owed-ring sweeps, `fail_resolution6`, `finish_apply6`, and `apply6` -/

theorem places_drop_owed_na_to_work (self : PLink) (dst : U128) (howed : self.owed_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.drop_owed_na_to Effect.Places.placesMem self dst) 270 := by
  unfold fictionet_layer_link.Counted.discovery.Link.drop_owed_na_to
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun rows _ => ?_) (by omega)
  exact (Bounded.bind (fictionet_layer_link.Counted.discovery.Link.drop_owed_na_to_loop_rounds_le
    Effect.Places.placesMem self dst (Slice.len rows) 0#usize howed)
    fun _ => Bounded.pure _).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      have := Nat.mul_le_mul_right (9 + 3 * 8) howed; omega)

theorem places_resolve_owed_na_work (self : PLink) (now : U64) (dst : U128) (en : nd.Entry)
    (howed : self.owed_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.resolve_owed_na Effect.Places.placesMem self now dst en) 295 := by
  unfold fictionet_layer_link.Counted.discovery.Link.resolve_owed_na
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (by cases en.reach <;> exact Bounded.pure_le _ 0)
    (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_storage_sub (fun rows _ => ?_) (by omega)
    exact (Bounded.bind (fictionet_layer_link.Counted.discovery.Link.resolve_owed_na_loop_rounds_le
      Effect.Places.placesMem self now dst en.link (Slice.len rows) 0#usize howed)
      fun _ => Bounded.pure _).mono (by
        have h0 : (0#usize : Usize).val = 0 := rfl
        have := Nat.mul_le_mul_right (12 + 3 * 8) howed; omega)

theorem places_expire_anycast_owed_work (self : PLink) (now : U64) (howed : self.owed_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed Effect.Places.placesMem self now) 285 := by
  unfold fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun rows _ => ?_) (by omega)
  exact (Bounded.bind (fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed_loop_rounds_le
    Effect.Places.placesMem self now (Slice.len rows) 0#usize howed)
    fun _ => Bounded.pure _).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      have := Nat.mul_le_mul_right (11 + 3 * 8) howed; omega)

theorem places_fail_resolution6_work (self : PLink) (now : U64) (addr : U128)
    (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.fail_resolution6 Effect.Places.placesMem self now addr) 400 := by
  have hact : fictionet_layer_link.Counted.discovery.active_at.cost ≤ 4 := by cost_norm; omega
  have hsch : fictionet_layer_link.Counted.Link.schedule.cost ≤ 4 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.fail_resolution6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (places_nd_place_work self.nd addr) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (Work.Interface.places_up_capacity_work self) (fun cap c0 h0 => ?_) (by omega)
  have hcap : cap.val ≤ 32 := by
    have hn := (fictionet_layer_link.Counted.Link.up_capacity.erase Effect.Places.placesMem self cap).mpr ⟨c0, h0⟩
    unfold Link.up_capacity at hn
    obtain ⟨rows, hrows, hn⟩ := Library.bind_ok_inv hn
    change Array.Insts.CoreConvertAsRefSlice.as_ref self.owed_up = ok rows at hrows
    rw [LinkLayerState.array_as_ref_eq] at hrows; obtain rfl := Library.ok_inj hrows
    obtain rfl := Library.ok_inj hn
    have hlen : (Slice.len self.owed_up.to_slice).val = 32 := by
      simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.owed_up.property]
      decide
    omega
  refine Bounded.bind_sub (Work.Interface.places_queue_up_work self _ cap) (fun p c1 h1 => ?_) (by omega)
  rcases p with ⟨b, s1⟩; dsimp only
  have hs1inv : PlacesLinkInv s1 :=
    Effect.Interface.places_queue_up_inv hinv hcap
      ((fictionet_layer_link.Counted.Link.queue_up.erase Effect.Places.placesMem self _ cap (b, s1)).mpr ⟨c1, h1⟩)
  bound_ite
  · refine Bounded.bind_sub (places_drop_owed_na_to_work s1 addr hs1inv.owed_len_le)
      (fun s2 _ _ => ?_) (by omega)
    refine Bounded.bind_sub (places_nd_cache_len_work s2.nd) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (K₁ := 10) (Bounded.ite_same
      (fun _ => by
        apply Bounded.bind_lift; intro _ _
        refine Bounded.bind_sub (fictionet_layer_link.Counted.discovery.active_at.bounded _)
          (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_storage_sub (fun p2 _ => ?_) (by omega)
        rcases p2 with ⟨_, _⟩; dsimp only
        apply Bounded.bind_lift; rintro ⟨_, _⟩ _; dsimp only
        refine (fictionet_layer_link.Counted.Link.schedule.bounded Effect.Places.placesMem _ _).mono ?_; omega)
      (fun _ => Bounded.pure_le _ _)) (fun s3 _ _ => ?_) (by omega)
    refine (places_pass_router_work s3 addr).mono ?_; omega
  · exact Bounded.pure_le _ _

theorem places_finish_apply6_work (self : PLink) (now : U64) (at_ : Usize) (place : nd.Neighbour6)
    (howed : self.owed_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.finish_apply6 Effect.Places.placesMem self now at_ place) 350 := by
  have hsch : fictionet_layer_link.Counted.Link.schedule.cost ≤ 2 := by cost_norm; omega
  have hnsd : 4 + 2 * fictionet_layer_link.Counted.nd.Nd.owned.cost + 2 * 8 +
      fictionet_layer_link.Counted.discovery.unsendable_wait.cost +
      fictionet_layer_link.Counted.discovery.unsendable_base.cost +
      fictionet_layer_link.Counted.discovery.Link.ns_ready_at.cost +
      fictionet_layer_link.Counted.discovery.active_at.cost ≤ 36 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.finish_apply6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun p _ => ?_) (by omega)
  rcases p with ⟨_, _⟩; dsimp only
  apply Bounded.bind_lift; intro _ _
  refine Bounded.bind_sub ((fictionet_layer_link.Counted.Link.schedule.bounded Effect.Places.placesMem _ _).mono hsch)
    (fun s1 c1 h1 => ?_) (by omega)
  have hs1owed : s1.owed_len.val ≤ 8 := by
    have hn := (fictionet_layer_link.Counted.Link.schedule.erase Effect.Places.placesMem _ _ s1).mpr ⟨c1, h1⟩
    unfold Link.schedule at hn
    split at hn <;> (obtain rfl := Library.ok_inj hn; exact howed)
  refine Bounded.bind_sub (by cases place.want_ns <;> exact Bounded.pure_le _ 0)
    (fun p2 _ _ => ?_) (by omega)
  rcases p2 with ⟨_, _⟩; dsimp only
  refine Bounded.bind_sub (K₁ := 38) (Bounded.ite_same
    (fun _ => Bounded.pure_le _ _)
    (fun _ => by
      refine Bounded.bind_sub
        ((fictionet_layer_link.Counted.discovery.Link.ns_due.work (O := 8) Effect.Places.placesMem s1 _
          (fun rows run => (Work.Interface.places_owned_success_bounds s1.nd rows run).2)).mono hnsd)
        (fun _ _ _ => ?_) (by omega)
      exact (fictionet_layer_link.Counted.Link.schedule.bounded Effect.Places.placesMem s1 _).mono hsch))
    (fun s2 c2 h2 => ?_) (by omega)
  have hs2owed : s2.owed_len.val ≤ 8 := by
    split at h2
    · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h2; exact hs1owed
    · obtain ⟨_, _, _, _, h2, _⟩ := _root_.Counted.run_bind_inv_explicit h2
      have hn := (fictionet_layer_link.Counted.Link.schedule.erase Effect.Places.placesMem s1 _ s2).mpr ⟨_, h2⟩
      unfold Link.schedule at hn
      split at hn <;> (obtain rfl := Library.ok_inj hn; exact hs1owed)
  refine (places_resolve_owed_na_work s2 now place.address place.entry hs2owed).mono ?_; omega

/-- Tight branch-aware step bound for `discovery::Link::apply6` on `RouterLink` (`≤ 800`). -/
theorem places_apply6_work (self : PLink) (now : U64) (addr : U128)
    (after1 : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.apply6 Effect.Places.placesMem
      self now addr after1 actions confirmed) 800 := by
  have hgiveC : fictionet_layer_link.Counted.discovery.Link.give_up_place.cost ≤ 12 := by cost_norm; omega
  have hnoteC : fictionet_layer_link.Counted.noteWork ≤ 60 := by
    unfold fictionet_layer_link.Counted.noteWork; cost_norm; omega
  have hsrC : fictionet_layer_link.Counted.discovery.same_reach.cost ≤ 4 := by cost_norm; omega
  have hactC : fictionet_layer_link.Counted.discovery.active_at.cost ≤ 4 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.apply6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (by cases actions.routers <;> exact Bounded.pure_le _ 0)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (K₁ := 99) (Bounded.ite_same
    (fun _ => places_remove_router_work self addr)
    (fun _ => Bounded.pure_le _ _)) (fun s1 c1 h1 => ?_) (by omega)
  have hs1inv : PlacesLinkInv s1 := by
    split at h1
    · exact (places_remove_router_inv hinv
        ((fictionet_layer_link.Counted.discovery.Link.remove_router.erase
          Effect.Places.placesMem self addr s1).mpr ⟨c1, h1⟩)).1
    · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h1; exact hinv
  refine Bounded.bind_sub (by cases actions.queued <;> exact Bounded.pure_le _ 0)
    (fun _ _ _ => ?_) (by omega)
  bound_ite
  · refine (places_fail_resolution6_work s1 now addr hs1inv).mono ?_; omega
  · refine Bounded.bind_sub (places_nd_place_work s1.nd addr) (fun at_ _ _ => ?_) (by omega)
    cases after1 with
    | none =>
      refine Bounded.bind_sub (places_nd_cache_len_work s1.nd) (fun _ _ _ => ?_) (by omega)
      bound_ite
      · refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
        apply Bounded.bind_lift; intro _ _
        bound_ite
        · exact Bounded.pure_le _ _
        · refine (places_forget6_work s1 at_).mono ?_; omega
      · exact Bounded.pure_le _ _
    | some en =>
      refine Bounded.bind_sub (places_nd_cache_len_work s1.nd) (fun i _ _ => ?_) (by omega)
      bound_ite
      · rename_i heqi
        refine Bounded.bind_sub (places_claim_of_work s1 addr actions.solicit) (fun c _ _ => ?_) (by omega)
        refine Bounded.bind_sub (places_nd_victim_work s1.nd c) (fun at1 _ _ => ?_) (by omega)
        bound_ite
        · exact Bounded.pure_le _ _
        · refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
          apply Bounded.bind_lift; intro before _
          refine Bounded.bind_sub ((fictionet_layer_link.Counted.discovery.same_reach.bounded before.entry.reach en.reach).mono hsrC)
            (fun b2 _ _ => ?_) (by omega)
          bound_ite
          · refine Bounded.bind_sub
              ((fictionet_layer_link.Counted.discovery.Link.give_up_place.bounded
                Effect.Places.placesMem s1 before).mono hgiveC)
              (fun p2 c2 h2 => ?_) (by omega)
            rcases p2 with ⟨b3, s2⟩; dsimp only
            have hs2inv : PlacesLinkInv s2 :=
              (places_give_up_place_inv hs1inv
                ((fictionet_layer_link.Counted.discovery.Link.give_up_place.erase
                  Effect.Places.placesMem s1 before (b3, s2)).mpr ⟨c2, h2⟩)).1
            bound_ite
            · refine Bounded.bind_sub
                ((fictionet_layer_link.Counted.discovery.Link.note_ns_evicted_work
                  Effect.Places.placesMem s2 before).mono hnoteC)
                (fun s3 c3 h3 => ?_) (by omega)
              have hs3inv : PlacesLinkInv s3 :=
                (places_note_ns_evicted_inv hs2inv
                  ((fictionet_layer_link.Counted.discovery.Link.note_ns_evicted.erase
                    Effect.Places.placesMem s2 before s3).mpr ⟨c3, h3⟩)).1
              refine Bounded.bind_sub (K₁ := 10) (Bounded.ite_same
                (fun _ => Bounded.bind (K₂ := 0)
                  (fictionet_layer_link.Counted.unheld.Unheld.asked_work s3.nd.ns_unheld addr)
                  fun _ => Bounded.pure _)
                (fun _ => Bounded.pure_le _ _)) (fun p4 c4 h4 => ?_) (by omega)
              rcases p4 with ⟨s4, _⟩; dsimp only
              have hs4eq : s4 = s3 := by
                simp only [heqi, ↓reduceIte] at h4
                obtain ⟨_, _, _, _, h4, _⟩ := _root_.Counted.run_bind_inv_explicit h4
                exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok h4).1).1
              subst s4
              refine Bounded.bind_sub (by cases actions.solicit <;> exact Bounded.pure_le _ 0)
                (fun p _ _ => ?_) (by omega)
              rcases p with ⟨ws, _⟩; dsimp only
              refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
                (fun _ => Bounded.ite_same (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0))
                (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
                (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
                (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (by cases confirmed <;> exact Bounded.pure_le _ 0)
                (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (by cases en.reach <;> exact Bounded.pure_le _ 0)
                (fun p5 _ _ => ?_) (by omega)
              rcases p5 with ⟨r, _⟩; dsimp only
              refine Bounded.bind_sub (by cases ws <;> exact Bounded.pure_le _ 0)
                (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (K₁ := 4) (Bounded.ite_same
                (fun _ => by
                  refine Bounded.bind_sub (by cases r <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
                  refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
                    (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
                  refine Bounded.bind_sub (K₁ := 4) ?_
                    (fun p6 _ _ => by rcases p6 with ⟨_, _⟩; exact Bounded.pure_le _ _) (by omega)
                  cases r with
                  | Incomplete => exact Bounded.pure_le _ _
                  | Reachable =>
                    apply Bounded.bind_lift; intro _ _
                    refine Bounded.bind_sub ((fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hactC)
                      (fun _ _ _ => Bounded.pure_le _ _) (by omega)
                  | Stale => exact Bounded.pure_le _ _
                  | Delay =>
                    apply Bounded.bind_lift; intro _ _
                    refine Bounded.bind_sub ((fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hactC)
                      (fun _ _ _ => Bounded.pure_le _ _) (by omega)
                  | Probe => exact Bounded.pure_le _ _)
                (fun _ => Bounded.pure_le _ _)) (fun p6 c6 h6 => ?_) (by omega)
              rcases p6 with ⟨s5, _, _, _⟩; dsimp only
              have hs5eq : s5 = s3 := by
                split at h6
                · obtain ⟨_, _, _, _, h6, _⟩ := _root_.Counted.run_bind_inv_explicit h6
                  obtain ⟨_, _, _, _, h6, _⟩ := _root_.Counted.run_bind_inv_explicit h6
                  obtain ⟨⟨l', _⟩, _, _, h6a, h6b, _⟩ := _root_.Counted.run_bind_inv_explicit h6
                  have hl' : l' = s3 := by
                    cases r
                    · exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok h6a).1).1
                    · obtain ⟨_, _, _, _, h6a, _⟩ := _root_.Counted.run_bind_inv_explicit h6a
                      obtain ⟨_, _, _, _, h6a, _⟩ := _root_.Counted.run_bind_inv_explicit h6a
                      exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok h6a).1).1
                    · exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok h6a).1).1
                    · obtain ⟨_, _, _, _, h6a, _⟩ := _root_.Counted.run_bind_inv_explicit h6a
                      obtain ⟨_, _, _, _, h6a, _⟩ := _root_.Counted.run_bind_inv_explicit h6a
                      exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok h6a).1).1
                    · exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok h6a).1).1
                  exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok h6b).1).1.trans hl'
                · exact (Prod.mk.inj (_root_.Counted.run_pure_value_ok h6).1).1
              subst s5
              refine (places_finish_apply6_work s3 now at1 _ hs3inv.owed_len_le).mono ?_; omega
            · exact Bounded.pure_le _ _
          · refine Bounded.bind_sub (K₁ := 10) (Bounded.ite_same
              (fun _ => fictionet_layer_link.Counted.unheld.Unheld.asked_work s1.nd.ns_unheld addr)
              (fun _ => Bounded.pure_le _ _)) (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (by cases actions.solicit <;> exact Bounded.pure_le _ 0)
              (fun p _ _ => ?_) (by omega)
            rcases p with ⟨ws, _⟩; dsimp only
            refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
              (fun _ => Bounded.ite_same (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0))
              (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
              (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
              (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (by cases confirmed <;> exact Bounded.pure_le _ 0)
              (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (by cases en.reach <;> exact Bounded.pure_le _ 0)
              (fun p2 _ _ => ?_) (by omega)
            rcases p2 with ⟨r, _⟩; dsimp only
            refine Bounded.bind_sub (by cases ws <;> exact Bounded.pure_le _ 0)
              (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (K₁ := 4) (Bounded.ite_same
              (fun _ => by
                refine Bounded.bind_sub (by cases r <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
                refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
                  (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
                refine Bounded.bind_sub (K₁ := 4) ?_ (fun _ _ _ => Bounded.pure_le _ _) (by omega)
                cases r with
                | Incomplete => exact Bounded.pure_le _ _
                | Reachable =>
                  apply Bounded.bind_lift; intro _ _
                  exact (fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hactC
                | Stale => exact Bounded.pure_le _ _
                | Delay =>
                  apply Bounded.bind_lift; intro _ _
                  exact (fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hactC
                | Probe => exact Bounded.pure_le _ _)
              (fun _ => Bounded.pure_le _ _)) (fun p3 _ _ => ?_) (by omega)
            rcases p3 with ⟨_, _, _⟩; dsimp only
            refine (places_finish_apply6_work s1 now at1 _ hs1inv.owed_len_le).mono ?_; omega
      · rename_i hneqi
        refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
        apply Bounded.bind_lift; intro before _
        refine Bounded.bind_sub ((fictionet_layer_link.Counted.discovery.same_reach.bounded before.entry.reach en.reach).mono hsrC)
          (fun b2 _ _ => ?_) (by omega)
        bound_ite
        · rename_i hcond; simp [hneqi] at hcond
        · refine Bounded.bind_sub (K₁ := 10) (Bounded.ite_same
            (fun _ => fictionet_layer_link.Counted.unheld.Unheld.asked_work s1.nd.ns_unheld addr)
            (fun _ => Bounded.pure_le _ _)) (fun _ _ _ => ?_) (by omega)
          refine Bounded.bind_sub (by cases actions.solicit <;> exact Bounded.pure_le _ 0)
            (fun p _ _ => ?_) (by omega)
          rcases p with ⟨ws, _⟩; dsimp only
          refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
            (fun _ => Bounded.ite_same (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0))
            (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
          refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
            (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
          refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
            (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
          refine Bounded.bind_sub (by cases confirmed <;> exact Bounded.pure_le _ 0)
            (fun _ _ _ => ?_) (by omega)
          refine Bounded.bind_sub (by cases en.reach <;> exact Bounded.pure_le _ 0)
            (fun p2 _ _ => ?_) (by omega)
          rcases p2 with ⟨r, _⟩; dsimp only
          refine Bounded.bind_sub (by cases ws <;> exact Bounded.pure_le _ 0)
            (fun _ _ _ => ?_) (by omega)
          refine Bounded.bind_sub (K₁ := 4) (Bounded.ite_same
            (fun _ => by
              refine Bounded.bind_sub (by cases r <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
                (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (K₁ := 4) ?_ (fun _ _ _ => Bounded.pure_le _ _) (by omega)
              cases r with
              | Incomplete => exact Bounded.pure_le _ _
              | Reachable =>
                apply Bounded.bind_lift; intro _ _
                exact (fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hactC
              | Stale => exact Bounded.pure_le _ _
              | Delay =>
                apply Bounded.bind_lift; intro _ _
                exact (fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hactC
              | Probe => exact Bounded.pure_le _ _)
            (fun _ => Bounded.pure_le _ _)) (fun p3 _ _ => ?_) (by omega)
          rcases p3 with ⟨_, _, _⟩; dsimp only
          refine (places_finish_apply6_work s1 now at_ _ hs1inv.owed_len_le).mono ?_; omega

end RouterProofs.Top
