import RouterProofs.Top.GluePlacesNdOpsWork
import RouterProofs.Top.GluePlacesNdWireWork
import RouterProofs.Top.GluePollWork
import FictionetLayerLinkCounted.Link_resolve4
import FictionetLayerLinkCounted.Link_arp_frame
import FictionetLayerLinkCounted.Link_arp
import FictionetLayerLinkCounted.Link_merge
import FictionetLayerLinkCounted.Link_ours_loop
import FictionetLayerLinkCounted.Link_owe
import FictionetLayerLinkCounted.Link_arp_group4
import FictionetLayerLinkCounted.Link_free_place
import FictionetLayerLinkCounted.Link_place_for
import FictionetLayerLinkCounted.Link_place_to_add
import FictionetLayerLinkCounted.Link_asked_by
import FictionetLayerLinkCounted.Link_place_to_teach
import FictionetLayerLinkCounted.Link_forget_failure_loop
import FictionetLayerLinkCounted.Link_arrive_short
import FictionetLayerLinkCounted.Link_client
import FictionetLayerLinkCounted.discovery_Link_discovery
import FictionetLayerLinkCounted.discovery_Link_router_advertised
import FictionetLayerLinkCounted.discovery_Link_solicited
import FictionetLayerLinkCounted.discovery_Link_advertised
import FictionetLayerLinkCounted.discovery_Link_redirected
import FictionetLayerLinkCounted.discovery_Link_admit_solicited
import FictionetLayerLinkCounted.discovery_Link_found_duplicate
import FictionetLayerLinkCounted.discovery_Link_owe_nd
import FictionetLayerLinkCounted.discovery_Link_reply_link

/-! # Discharge of `PlacesFrameWorkContract` on `RouterLink`

Proves concrete step bounds for IPv4 `Link::want` (`≤ 400`), `Link::arp_frame`
(`≤ 18500`), `discovery::Link::discovery` (`≤ 10 + 2 * p.length` when returning
`false`, `≤ 22000 + 36 * p.length` when returning `true`), and `Link::arrive`
(`≤ 150 + 48 * bytes.length` on packet arrivals, `≤ 24000 + 48 * bytes.length`
on non-packet arrivals), discharging `Top.PlacesFrameWorkContract 2000 400 10000 150 24000 48`
and verifying all five leaf headroom inequalities. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. IPv4 `Link::want` (`≤ 400`) and `Link::arp_frame` (`≤ 18500`) -/

private theorem places_arp_group4_work (self : PLink) (addr : U32) (hb : self.broadcasts_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.arp_group4 Effect.Places.placesMem self addr) 7 := by
  unfold fictionet_layer_link.Counted.Link.arp_group4
  refine Bounded.bind_tick_sub ?_ (by omega)
  apply Bounded.bind_lift; intro _ _
  bound_ite
  · exact Bounded.pure_le _ _
  · exact (Work.Interface.places_broadcast4_work self addr hb).mono (by omega)

private theorem places_free_place_work (self : PLink) (now : U64) :
    Bounded (fictionet_layer_link.Counted.Link.free_place Effect.Places.placesMem self now) 80 := by
  have hcost : 1 + (10 + fictionet_layer_link.Counted.Link.neighbours_len.cost +
      (1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
        8 * (1 + fictionet_layer_link.Counted.Link.free.cost)))) ≤ 80 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.free_place
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub
    (fictionet_layer_link.Counted.Link.first_empty.work (N := 8) Effect.Places.placesMem self
      (places_neighbours_slice_len_le self)) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.neighbours_len.bounded Effect.Places.placesMem self)
    (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine (fictionet_layer_link.Counted.Link.first_free.work (N := 8) Effect.Places.placesMem self now
      (fun cnt hcnt => by rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt; decide)).mono ?_
    omega

private theorem places_place_for_work (self : PLink) (now : U64) (orig : Origin) :
    Bounded (fictionet_layer_link.Counted.Link.place_for Effect.Places.placesMem self now orig) 167 := by
  have hcost : 1 + fictionet_layer_link.Counted.Link.neighbours_len.cost + 80 +
      2 * (1 + (1 + 8 * (1 + fictionet_layer_link.Counted.same_origin.cost +
        fictionet_layer_link.Counted.spaced.cost))) ≤ 167 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.place_for
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.neighbours_len.bounded Effect.Places.placesMem self)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (places_free_place_work self now) (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.oldest_of.work (N := 8) Effect.Places.placesMem self now Origin.Peer
        (places_neighbours_slice_len_le self)) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (by cases orig <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · refine (fictionet_layer_link.Counted.Link.oldest_of.work (N := 8) Effect.Places.placesMem self now Origin.Ours
        (places_neighbours_slice_len_le self)).mono ?_
      omega

private theorem places_forget_failure_work (self : PLink) (addr : U32) :
    Bounded (fictionet_layer_link.Counted.Link.forget_failure Effect.Places.placesMem self addr) 75 := by
  have hloop : ∀ (nbs : Slice Neighbour) (at_ : Usize),
      Bounded (fictionet_layer_link.Counted.Link.forget_failure_loop addr nbs at_)
        ((Slice.len nbs).val - at_.val) := by
    intro nbs at_
    generalize hk : (Slice.len nbs).val - at_.val = k
    induction k using Nat.strong_induction_on generalizing nbs at_ with
    | _ k ih =>
      subst hk
      rw [fictionet_layer_link.Counted.Link.forget_failure_loop]
      bound_ite
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len nbs) (by scalar_tac)
        have hrem : (Slice.len nbs).val - at_.val = 1 + ((Slice.len nbs).val - nxt.val) := by scalar_tac
        rw [hrem]
        apply Bounded.bind_tick
        apply Bounded.bind_lift; intro _ _
        bound_ite
        · apply Bounded.bind_lift; rintro ⟨_, ib⟩ hi; dsimp only
          have hlen_eq : ∀ n', (Slice.len (ib n')).val = (Slice.len nbs).val := by
            intro n'
            simp only [Slice.index_mut_usize] at hi
            obtain ⟨_, _, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hi
            rw [Slice.len_val, Slice.len_val, Slice.length, Slice.length]
            simp [Slice.set, Slice.setAtNat]
          apply Bounded.bind_lift; intro a1 ha1
          rw [hnxt] at ha1; obtain rfl := Library.ok_inj ha1
          exact ih ((Slice.len nbs).val - nxt.val) (by scalar_tac) _ nxt (by rw [hlen_eq])
        · apply Bounded.bind_lift; intro a1 ha1
          rw [hnxt] at ha1; obtain rfl := Library.ok_inj ha1
          exact ih _ (by scalar_tac) nbs nxt rfl
      · exact Bounded.pure_le _ _
  have hna : 1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
      8 * (2 + fictionet_layer_link.Counted.pending.cost +
        fictionet_layer_link.Counted.Link.ready_at.cost)) ≤ 60 := by
    cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.forget_failure
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun p hread => ?_) (by omega)
  rcases p with ⟨nbs, back⟩; dsimp only
  change Array.Insts.CoreConvertAsMutSlice.as_mut self.neighbours = ok (nbs, back) at hread
  rw [LinkLayerState.array_as_mut_eq] at hread
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj hread
  have h8 : (Slice.len self.neighbours.to_slice).val - (0#usize : Usize).val = 8 := by
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.neighbours.property]; decide
  refine Bounded.bind_sub ((hloop self.neighbours.to_slice 0#usize).mono (K' := 8) (by omega))
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub ((Work.Interface.places_next_arp_work _).mono (K' := 60) hna)
    (fun _ _ _ => ?_) (by omega)
  bound_ite <;> exact Bounded.pure_le _ _

private theorem places_owes_failure_tight (self : PLink) (hop : fictionet_core.addresses.Address)
    (hup : self.owed_up_len.val ≤ 32) :
    Bounded (fictionet_layer_link.Counted.Link.owes_failure Effect.Places.placesMem self hop) 66 := by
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
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next k len (by scalar_tac)
        have hstep := _root_.Counted.mul_step (n := len.val)
          (1 + fictionet_layer_link.Counted.ring_at.cost) hnxtv (by scalar_tac)
        rw [hstep]
        refine Bounded.bind_tick_sub ?_ (by omega)
        refine Bounded.bind_sub (fictionet_layer_link.Counted.ring_at.bounded st k (Slice.len owed))
          (fun _ _ _ => ?_) (by omega)
        apply Bounded.bind_lift; intro ou _
        refine Bounded.bind_sub (K₁ := 0) ?_ (fun _ _ _ => ?_) (by omega)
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
          refine (ih (len.val - nxt.val) (by scalar_tac) nxt rfl).mono ?_; omega
      · exact Bounded.pure_le _ _
  have hcost : 1 + 1 + 32 * (1 + fictionet_layer_link.Counted.ring_at.cost) ≤ 66 := by
    cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.owes_failure
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun owed _ => ?_) (by omega)
  refine (hloop self.owed_up_start self.owed_up_len owed 0#usize).mono ?_
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0, Nat.sub_zero]
  have hm := Nat.mul_le_mul_right (1 + fictionet_layer_link.Counted.ring_at.cost) hup
  omega

private theorem places_ours_work (self : PLink) (addr : U32) (ha : self.addresses_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.ours Effect.Places.placesMem self addr) 6 := by
  unfold fictionet_layer_link.Counted.Link.ours
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun rows _ => ?_) (by omega)
  exact (fictionet_layer_link.Counted.Link.ours_loop_rounds_le self.addresses_len addr rows 0#usize).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl; omega)

private theorem places_resolve4_work (self : PLink) (now : U64) (addr : U32) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.Link.resolve4 Effect.Places.placesMem self now addr) 590 := by
  have hfailCost : Work.Interface.placesFailDueArpCost ≤ 160 := by
    unfold Work.Interface.placesFailDueArpCost; cost_norm; omega
  have hnlen : fictionet_layer_link.Counted.Link.neighbours_len.cost ≤ 2 := by cost_norm; omega
  have hheld : fictionet_layer_link.Counted.Link.held.cost ≤ 2 := by cost_norm; omega
  have hpend : fictionet_layer_link.Counted.pending.cost ≤ 1 := by cost_norm; omega
  have hforg : fictionet_layer_link.Counted.Link.forget_neighbour_hint.cost ≤ 1 := by cost_norm; omega
  have hemp : fictionet_layer_link.Counted.emptied.cost ≤ 1 := by cost_norm; omega
  have hready : fictionet_layer_link.Counted.Link.ready_at.cost ≤ 4 := by cost_norm; omega
  have hask : fictionet_layer_link.Counted.Link.ask_at.cost ≤ 1 := by cost_norm; omega
  have hfreed : 1 + (1 + 8 * (1 + fictionet_layer_link.Counted.pending.cost +
      fictionet_layer_link.Counted.spaced_from.cost +
      fictionet_layer_link.Counted.Link.ready_at.cost)) ≤ 66 := by cost_norm; omega
  have hna : 1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
      8 * (2 + fictionet_layer_link.Counted.pending.cost +
        fictionet_layer_link.Counted.Link.ready_at.cost)) ≤ 59 := by cost_norm; omega
  have hwrite_slot : ∀ (l : PLink) (at1 : Usize) (eqc : Prop) [Decidable eqc] (asks : Bool),
      Bounded (counted_do
        let i ← _root_.Counted.lift (at1 + 1#usize)
        let i1 ← if i > l.neighbours_used then C.pure i else C.pure l.neighbours_used
        let self1 ← fictionet_layer_link.Counted.Link.forget_neighbour_hint Effect.Places.placesMem
          { l with neighbours_used := i1 } at1
        let (s1, as_mut_back) ← _root_.Counted.storage
          (Effect.Places.placesMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours)
        let (n, index_mut_back) ← _root_.Counted.lift (Slice.index_mut_usize s1 at1)
        let n1 ← if eqc then counted_do
            let n2 ← fictionet_layer_link.Counted.emptied n
            C.pure { n2 with address := addr }
          else C.pure n
        let n2 ← if asks = true then C.pure n1
          else C.pure { n1 with kept := Kept.Wanted, «until» := 0#u64, sent := 0#u8 }
        let s2 := index_mut_back { n2 with want := Want.Yes, origin := Origin.Ours }
        let t := as_mut_back s2
        let ready ← fictionet_layer_link.Counted.Link.ready_at Effect.Places.placesMem
          { self1 with neighbours := t } at1
        fictionet_layer_link.Counted.Link.ask_at Effect.Places.placesMem
          { self1 with neighbours := t } ready) 15 := by
    intro l at1 eqc _ asks
    apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.pure_le _ 0)
      (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.forget_neighbour_hint.bounded
      Effect.Places.placesMem _ at1) (fun self1 _ _ => ?_) (by omega)
    refine Bounded.bind_storage_sub (fun p _ => ?_) (by omega)
    rcases p with ⟨_, _⟩; dsimp only
    apply Bounded.bind_lift; rintro ⟨n, _⟩ _; dsimp only
    refine Bounded.bind_sub (K₁ := fictionet_layer_link.Counted.emptied.cost) (Bounded.ite_same
      (fun _ => Bounded.bind (K₂ := 0) (fictionet_layer_link.Counted.emptied.bounded n) fun _ => Bounded.pure _)
      (fun _ => Bounded.pure_le _ _)) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.pure_le _ 0)
      (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.ready_at.bounded
      Effect.Places.placesMem _ at1) (fun ready _ _ => ?_) (by omega)
    refine (fictionet_layer_link.Counted.Link.ask_at.bounded Effect.Places.placesMem _ ready).mono ?_; omega
  have hbranch : ∀ (s0 : PLink) (at_ count : Usize),
      Bounded (if at_ = count then
          counted_do
          let at1 ← fictionet_layer_link.Counted.Link.place_for Effect.Places.placesMem s0 now Origin.Ours
          if at1 = count then
            counted_do
            let freed ← fictionet_layer_link.Counted.Link.freed_at Effect.Places.placesMem s0
            let i ← fictionet_layer_link.Counted.Link.next_arp Effect.Places.placesMem s0
            fictionet_layer_link.Counted.Link.ask_at Effect.Places.placesMem { s0 with arp_due := i } freed
          else
            counted_do
            let s ← _root_.Counted.storage (Effect.Places.placesMem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s0.neighbours)
            let before ← _root_.Counted.lift (Slice.index_usize s at1)
            let asks ← if at_ = count then C.pure false else fictionet_layer_link.Counted.pending before.kept
            if asks = true then
              counted_do
              let i ← _root_.Counted.lift (at1 + 1#usize)
              let i1 ← if i > s0.neighbours_used then C.pure i else C.pure s0.neighbours_used
              let self1 ← fictionet_layer_link.Counted.Link.forget_neighbour_hint Effect.Places.placesMem { s0 with neighbours_used := i1 } at1
              let (s1, as_mut_back) ← _root_.Counted.storage (Effect.Places.placesMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours)
              let (n, index_mut_back) ← _root_.Counted.lift (Slice.index_mut_usize s1 at1)
              let n1 ← if at_ = count then counted_do let n2 ← fictionet_layer_link.Counted.emptied n; C.pure { n2 with address := addr } else C.pure n
              let n2 ← if asks = true then C.pure n1 else C.pure { n1 with kept := Kept.Wanted, «until» := 0#u64, sent := 0#u8 }
              let s2 := index_mut_back { n2 with want := Want.Yes, origin := Origin.Ours }
              let t := as_mut_back s2
              let ready ← fictionet_layer_link.Counted.Link.ready_at Effect.Places.placesMem { self1 with neighbours := t } at1
              fictionet_layer_link.Counted.Link.ask_at Effect.Places.placesMem { self1 with neighbours := t } ready
            else
              counted_do
              let b3 ← fictionet_layer_link.Counted.Link.has_resolution_credit Effect.Places.placesMem s0 false
              if b3 = true then
                counted_do
                let i ← _root_.Counted.lift (at1 + 1#usize)
                let i1 ← if i > s0.neighbours_used then C.pure i else C.pure s0.neighbours_used
                let self1 ← fictionet_layer_link.Counted.Link.forget_neighbour_hint Effect.Places.placesMem { s0 with neighbours_used := i1 } at1
                let (s1, as_mut_back) ← _root_.Counted.storage (Effect.Places.placesMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours)
                let (n, index_mut_back) ← _root_.Counted.lift (Slice.index_mut_usize s1 at1)
                let n1 ← if at_ = count then counted_do let n2 ← fictionet_layer_link.Counted.emptied n; C.pure { n2 with address := addr } else C.pure n
                let n2 ← if asks = true then C.pure n1 else C.pure { n1 with kept := Kept.Wanted, «until» := 0#u64, sent := 0#u8 }
                let s2 := index_mut_back { n2 with want := Want.Yes, origin := Origin.Ours }
                let t := as_mut_back s2
                let ready ← fictionet_layer_link.Counted.Link.ready_at Effect.Places.placesMem { self1 with neighbours := t } at1
                fictionet_layer_link.Counted.Link.ask_at Effect.Places.placesMem { self1 with neighbours := t } ready
              else C.pure s0
        else
          counted_do
          let s ← _root_.Counted.storage (Effect.Places.placesMem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s0.neighbours)
          let before ← _root_.Counted.lift (Slice.index_usize s at_)
          let asks ← if at_ = count then C.pure false else fictionet_layer_link.Counted.pending before.kept
          if asks = true then
            counted_do
            let i ← _root_.Counted.lift (at_ + 1#usize)
            let i1 ← if i > s0.neighbours_used then C.pure i else C.pure s0.neighbours_used
            let self1 ← fictionet_layer_link.Counted.Link.forget_neighbour_hint Effect.Places.placesMem { s0 with neighbours_used := i1 } at_
            let (s1, as_mut_back) ← _root_.Counted.storage (Effect.Places.placesMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours)
            let (n, index_mut_back) ← _root_.Counted.lift (Slice.index_mut_usize s1 at_)
            let n1 ← if at_ = count then counted_do let n2 ← fictionet_layer_link.Counted.emptied n; C.pure { n2 with address := addr } else C.pure n
            let n2 ← if asks = true then C.pure n1 else C.pure { n1 with kept := Kept.Wanted, «until» := 0#u64, sent := 0#u8 }
            let s2 := index_mut_back { n2 with want := Want.Yes, origin := Origin.Ours }
            let t := as_mut_back s2
            let ready ← fictionet_layer_link.Counted.Link.ready_at Effect.Places.placesMem { self1 with neighbours := t } at_
            fictionet_layer_link.Counted.Link.ask_at Effect.Places.placesMem { self1 with neighbours := t } ready
          else
            counted_do
            let b3 ← fictionet_layer_link.Counted.Link.has_resolution_credit Effect.Places.placesMem s0 false
            if b3 = true then
              counted_do
              let i ← _root_.Counted.lift (at_ + 1#usize)
              let i1 ← if i > s0.neighbours_used then C.pure i else C.pure s0.neighbours_used
              let self1 ← fictionet_layer_link.Counted.Link.forget_neighbour_hint Effect.Places.placesMem { s0 with neighbours_used := i1 } at_
              let (s1, as_mut_back) ← _root_.Counted.storage (Effect.Places.placesMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self1.neighbours)
              let (n, index_mut_back) ← _root_.Counted.lift (Slice.index_mut_usize s1 at_)
              let n1 ← if at_ = count then counted_do let n2 ← fictionet_layer_link.Counted.emptied n; C.pure { n2 with address := addr } else C.pure n
              let n2 ← if asks = true then C.pure n1 else C.pure { n1 with kept := Kept.Wanted, «until» := 0#u64, sent := 0#u8 }
              let s2 := index_mut_back { n2 with want := Want.Yes, origin := Origin.Ours }
              let t := as_mut_back s2
              let ready ← fictionet_layer_link.Counted.Link.ready_at Effect.Places.placesMem { self1 with neighbours := t } at_
              fictionet_layer_link.Counted.Link.ask_at Effect.Places.placesMem { self1 with neighbours := t } ready
            else C.pure s0) (if at_ = count then 293 else 65) := by
    intro s0 at_ count
    bound_ite
    · rename_i hEq; rw [ite_eq_left hEq]
      refine Bounded.bind_sub (places_place_for_work s0 now Origin.Ours) (fun at1 _ _ => ?_) (by omega)
      bound_ite
      · refine Bounded.bind_sub
          ((fictionet_layer_link.Counted.Link.freed_at.work (N := 8) Effect.Places.placesMem s0
            (places_neighbours_slice_len_le s0)).mono (K' := 66) hfreed) (fun freed _ _ => ?_) (by omega)
        refine Bounded.bind_sub ((Work.Interface.places_next_arp_work s0).mono (K' := 59) hna)
          (fun _ _ _ => ?_) (by omega)
        refine (fictionet_layer_link.Counted.Link.ask_at.bounded Effect.Places.placesMem _ freed).mono ?_; omega
      · refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
        apply Bounded.bind_lift; intro before _
        refine Bounded.bind_sub (K₁ := fictionet_layer_link.Counted.pending.cost) (Bounded.ite_same
          (fun _ => Bounded.pure_le _ _)
          (fun _ => fictionet_layer_link.Counted.pending.bounded before.kept)) (fun asks _ _ => ?_) (by omega)
        bound_ite
        · refine (hwrite_slot s0 at1 (at_ = count) asks).mono ?_; omega
        · refine Bounded.bind_sub (places_has_resolution_credit_work s0 false) (fun _ _ _ => ?_) (by omega)
          bound_ite
          · refine (hwrite_slot s0 at1 (at_ = count) asks).mono ?_; omega
          · exact Bounded.pure_le _ _
    · rename_i hNe; rw [ite_eq_right hNe]
      refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
      apply Bounded.bind_lift; intro before _
      refine Bounded.bind_sub (K₁ := fictionet_layer_link.Counted.pending.cost) (Bounded.ite_same
        (fun _ => Bounded.pure_le _ _)
        (fun _ => fictionet_layer_link.Counted.pending.bounded before.kept)) (fun asks _ _ => ?_) (by omega)
      bound_ite
      · refine (hwrite_slot s0 at_ (at_ = count) asks).mono ?_; omega
      · refine Bounded.bind_sub (places_has_resolution_credit_work s0 false) (fun _ _ _ => ?_) (by omega)
        bound_ite
        · refine (hwrite_slot s0 at_ (at_ = count) asks).mono ?_; omega
        · exact Bounded.pure_le _ _
  unfold fictionet_layer_link.Counted.Link.resolve4
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (places_arp_group4_work self addr hinv.broadcasts_len_le) (fun _ _ _ => ?_) (by omega)
  bound_ite; · exact Bounded.pure_le _ _
  refine Bounded.bind_sub (K₁ := 160)
    (Bounded.ite_same (fun _ => (Work.Interface.places_fail_due_arp_work self now).mono hfailCost)
      (fun _ => Bounded.pure_le _ _))
    (fun s0 c0 h0 => ?_) (by omega)
  have hs0inv : PlacesLinkInv s0 := by
    by_cases hge : now ≥ self.arp_due
    · rw [ite_eq_left hge] at h0
      exact Effect.Interface.places_fail_due_arp_inv hinv
        ((fictionet_layer_link.Counted.Link.fail_due_arp.erase Effect.Places.placesMem self now s0).mpr ⟨c0, h0⟩)
    · rw [ite_eq_right hge] at h0
      simp only [_root_.Counted.C.run, _root_.Counted.C.pure, ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, _⟩ := h0
      exact hinv
  refine Bounded.bind_sub
    (fictionet_layer_link.Counted.Link.failed4.work (N := 8) Effect.Places.placesMem s0 now addr
      (places_neighbours_slice_len_le s0)) (fun _ _ _ => ?_) (by omega)
  bound_ite; · exact Bounded.pure_le _ _
  apply Bounded.bind_lift; intro a _
  refine Bounded.bind_sub (places_owes_failure_tight s0 (.V4 a) hs0inv.owed_up_len_le) (fun _ _ _ => ?_) (by omega)
  bound_ite; · exact Bounded.pure_le _ _
  bound_ite; · exact Bounded.pure_le _ _
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.neighbours_len.bounded Effect.Places.placesMem s0)
    (fun count _ _ => ?_) (by omega)
  refine Bounded.bind_sub (Work.Interface.places_place_of_work s0 addr hs0inv.neighbours_used_le)
    (fun at_ _ _ => ?_) (by omega)
  bound_ite
  · rename_i hEq; refine (hbranch s0 at_ count).mono ?_; rw [ite_eq_left hEq]; omega
  · rename_i hNe
    refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.held.bounded Effect.Places.placesMem s0 at_ now)
      (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · refine (hbranch s0 at_ count).mono ?_; rw [ite_eq_right hNe]; omega

/-- Tight IPv4 `Link::want` step bound on `RouterLink` (`≤ 600`). -/
theorem places_want_v4_work (self : PLink) (now : U64)
    (nh : Array U8 4#usize) (bytes : U32) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Effect.Places.placesMem self now { next_hop := .V4 nh, bytes, tos := 0#u8 }) 600 := by
  have hadv : fictionet_layer_link.Counted.Link.advance.cost ≤ 2 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases self.medium with
  | Ip =>
    simp only [_root_.Counted.c_pure_bind_value, ↓reduceIte]
    exact Bounded.pure_le _ _
  | Ethernet =>
    simp only [_root_.Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem _ now)
      (fun s1 c1 h1 => ?_) (by omega)
    have hs1inv : PlacesLinkInv s1 :=
      Effect.Interface.places_advance_inv (placesLinkInv_copy hinv)
        ((fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem _ now s1).mpr ⟨c1, h1⟩)
    apply Bounded.bind_lift; intro i _
    refine (places_resolve4_work s1 s1.now i hs1inv).mono ?_; omega

private theorem places_place_to_add_work (self : PLink) (addr : U32) (now : U64)
    (ha : self.addresses_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.place_to_add Effect.Places.placesMem self addr now) 174 := by
  have hnl : fictionet_layer_link.Counted.Link.neighbours_len.cost ≤ 2 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.place_to_add
  refine Bounded.bind_tick_sub ?_ (by omega)
  bound_ite
  · exact (fictionet_layer_link.Counted.Link.neighbours_len.bounded Effect.Places.placesMem self).mono (by omega)
  · refine Bounded.bind_sub (places_ours_work self addr ha) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact (fictionet_layer_link.Counted.Link.neighbours_len.bounded Effect.Places.placesMem self).mono (by omega)
    · exact (places_place_for_work self now Origin.Peer).mono (by omega)

private theorem places_just_failed_work (self : PLink) (now : U64) (addr : U32) :
    Bounded (fictionet_layer_link.Counted.Link.just_failed Effect.Places.placesMem self now addr) 11 := by
  unfold fictionet_layer_link.Counted.Link.just_failed
  refine Bounded.bind_tick_sub ?_ (by omega)
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro _ _
  exact fictionet_layer_link.Counted.Link.failed4.work (N := 8) _ self _ addr (places_neighbours_slice_len_le self)

private theorem places_merge_work (self : PLink) (addr : U32) (mac : Array U8 6#usize)
    (now : U64) (ins : Insert) (ann : Heard) (hinv : PlacesLinkInv self)
    (hins : ins ≠ Insert.Yes) :
    Bounded (fictionet_layer_link.Counted.Link.merge Effect.Places.placesMem self addr mac now ins ann) 312 := by
  have hmisc : fictionet_layer_link.Counted.Link.neighbours_len.cost +
      fictionet_layer_link.Counted.Link.held.cost + fictionet_layer_link.Counted.Heard.confirms.cost +
      fictionet_layer_link.Counted.Heard.claims.cost ≤ 15 := by
    cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.merge
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (places_arp_group4_work self addr hinv.broadcasts_len_le) (fun _ _ _ => ?_) (by omega)
  bound_ite; · exact Bounded.pure_le _ _
  apply Bounded.bind_lift; intro _ _
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Heard.confirms.bounded ann) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.neighbours_len.bounded Effect.Places.placesMem self)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (Work.Interface.places_place_of_work self addr hinv.neighbours_used_le)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.held.bounded Effect.Places.placesMem self _ now)
    (fun _ _ _ => ?_) (by omega)
  bound_ite
  · refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_sub (fictionet_layer_link.Counted.Heard.claims.bounded ann) (fun _ _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro _ _
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_storage_sub (fun p _ => ?_) (by omega)
      rcases p with ⟨_, _⟩; dsimp only
      apply Bounded.bind_lift; rintro ⟨_, _⟩ _; dsimp only
      apply Bounded.bind_lift; intro _ _
      refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.pure_le _ 0)
        (fun _ => Bounded.pure_le _ 0)) (fun p _ _ => ?_) (by omega)
      rcases p with ⟨_, _⟩; dsimp only
      exact (Bounded.bind (Work.Interface.places_remember_neighbour_work _ _) fun _ => Bounded.pure _).mono (by omega)
  · refine Bounded.bind_sub (by cases ins <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
    bound_ite; · exact Bounded.pure_le _ _
    refine Bounded.bind_sub (by cases ins <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (Bounded.ite_same (fun _ => places_just_failed_work self now addr) (fun _ => Bounded.pure_le _ _))
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (places_forget_failure_work self addr) (fun s1 c1 h1 => ?_) (by omega)
    have hs1addr : s1.addresses_len.val ≤ 4 := by
      have hf := (fictionet_layer_link.Counted.Link.forget_failure.erase Effect.Places.placesMem
        self addr s1).mpr ⟨c1, h1⟩
      unfold Link.forget_failure at hf
      obtain ⟨⟨_, _⟩, _, hf⟩ := Library.bind_ok_inv hf; simp only [Std.uncurry_apply_pair] at hf
      obtain ⟨_, _, hf⟩ := Library.bind_ok_inv hf
      obtain ⟨_, _, hf⟩ := Library.bind_ok_inv hf
      split at hf <;> (obtain rfl := Library.ok_inj hf; exact hinv.addresses_len_le)
    refine Bounded.bind_sub (K₁ := 1) (Bounded.ite_same
      (fun _ => by
        refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
        apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _)
      (fun _ => Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0))
        (fun _ _ _ => Bounded.pure_le _ _) (by omega))) (fun p2 c2 h2 => ?_) (by omega)
    rcases p2 with ⟨s2, _, _⟩; dsimp only
    have hs2addr : s2.addresses_len.val ≤ 4 := by
      split at h2
      · obtain ⟨_, _, _, _, h2, _⟩ := _root_.Counted.run_bind_inv_explicit h2
        obtain ⟨_, _, _, _, h2, _⟩ := _root_.Counted.run_bind_inv_explicit h2
        obtain ⟨heq, _⟩ := _root_.Counted.run_pure_value_ok h2
        rw [(Prod.mk.inj heq).1]; exact hs1addr
      · obtain ⟨_, _, _, _, h2, _⟩ := _root_.Counted.run_bind_inv_explicit h2
        obtain ⟨heq, _⟩ := _root_.Counted.run_pure_value_ok h2
        rw [(Prod.mk.inj heq).1]; exact hs1addr
    refine Bounded.bind_sub (K₁ := 174) (Bounded.ite_same
      (fun _ => by
        cases ins with
        | No | Peer => exact places_place_to_add_work s2 addr now hs2addr
        | Yes => exact absurd rfl hins)
      (fun _ => Bounded.pure_le _ _)) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · apply Bounded.bind_lift; intro _ _
      refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.pure_le _ 0)
        (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_storage_sub (fun p3 _ => ?_) (by omega)
      rcases p3 with ⟨_, _⟩; dsimp only
      apply Bounded.bind_lift; rintro ⟨_, _⟩ _; dsimp only
      exact (Bounded.bind (Work.Interface.places_remember_neighbour_work _ _) fun _ => Bounded.pure _).mono (by omega)

private theorem places_arp_work (self : PLink) (now : U64) (p : Slice U8) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.Link.arp Effect.Places.placesMem self now p) 730 := by
  have hdec : fictionet_proto_link.Counted.arp.decode.cost +
      3 * fictionet_pz.Counted.byteorder.U16.get.cost +
      2 * fictionet_layer_link.Counted.six.cost +
      2 * fictionet_layer_link.Counted.be32.cost + fictionet_layer_link.Counted.arp_heard.cost +
      fictionet_layer_link.Counted.Link.owe.cost ≤ 70 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.arp
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_proto_link.Counted.arp.decode.bounded p) (fun r _ _ => ?_) (by omega)
  cases r with
  | Err _ => exact Bounded.pure_le _ _
  | Ok dec =>
    refine Bounded.bind_sub (fictionet_pz.Counted.byteorder.U16.get.bounded dec.header.hardware) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_pz.Counted.byteorder.U16.get.bounded dec.header.protocol) (fun _ _ _ => ?_) (by omega)
    bound_ite; · exact Bounded.pure_le _ _
    bound_ite; · exact Bounded.pure_le _ _
    refine Bounded.bind_sub (fictionet_layer_link.Counted.six.bounded p dec.sender_hardware.start) (fun sl _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind_lift; intro _ _
    bound_ite; · exact Bounded.pure_le _ _
    refine Bounded.bind_sub (fictionet_layer_link.Counted.be32.bounded p dec.sender_protocol.start) (fun sender _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_layer_link.Counted.be32.bounded p dec.target_protocol.start) (fun target _ _ => ?_) (by omega)
    refine Bounded.bind_sub (places_arp_group4_work self sender hinv.broadcasts_len_le) (fun _ _ _ => ?_) (by omega)
    bound_ite; · exact Bounded.pure_le _ _
    refine Bounded.bind_sub (places_arp_group4_work self target hinv.broadcasts_len_le) (fun _ _ _ => ?_) (by omega)
    bound_ite; · exact Bounded.pure_le _ _
    refine Bounded.bind_sub (fictionet_pz.Counted.byteorder.U16.get.bounded dec.header.operation)
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (places_ours_work self target hinv.addresses_len_le) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_layer_link.Counted.six.bounded p dec.target_hardware.start) (fun _ _ _ => ?_) (by omega)
    apply Bounded.bind_lift; intro _ _
    refine Bounded.bind_sub (fictionet_layer_link.Counted.arp_heard.bounded _ _ _ _) (fun ann _ _ => ?_) (by omega)
    refine Bounded.bind_sub (places_merge_work self sender sl now Insert.No ann hinv (by intro h; cases h)) (fun p1 c1 h1 => ?_) (by omega)
    rcases p1 with ⟨merged, s1⟩; dsimp only
    have hs1inv : PlacesLinkInv s1 := by
      have hn := (fictionet_layer_link.Counted.Link.merge.erase Effect.Places.placesMem
        self sender sl now Insert.No ann (merged, s1)).mpr ⟨c1, h1⟩
      cases (LinkEffect.merge_effect Effect.Places.placesMem ..).mp hn with
      | group | locked | refused => exact hinv
      | full _ _ _ _ add | added _ _ _ _ add => exact absurd rfl add
      | merged _ _ _ _ _ _ _ _ _ remember =>
        cases (LinkEffect.remember_neighbour_effect Effect.Places.placesMem _ _ _).mp remember
        exact placesLinkInv_copy hinv
    bound_ite
    · refine Bounded.bind_sub (K₁ := 312) (Bounded.ite_same
        (fun _ => Bounded.pure_le _ _)
        (fun _ => Bounded.bind (K₂ := 0) (places_merge_work s1 sender sl now Insert.Peer ann hs1inv (by intro h; cases h))
          fun p2 => by rcases p2 with ⟨_, _⟩; exact Bounded.pure _))
        (fun _ _ _ => ?_) (by omega)
      bound_ite
      · exact (Bounded.bind (fictionet_layer_link.Counted.Link.owe.bounded Effect.Places.placesMem _ _)
          fun p2 => by rcases p2 with ⟨_, _⟩; exact Bounded.pure _).mono (by omega)
      · exact Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

private theorem places_asked_by_work (self : PLink) (p : Slice U8)
    (ha : self.addresses_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.asked_by Effect.Places.placesMem self p) 60 := by
  have hdec : fictionet_proto_link.Counted.arp.decode.cost +
      fictionet_pz.Counted.byteorder.U16.get.cost +
      fictionet_layer_link.Counted.be32.cost ≤ 50 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.asked_by
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_proto_link.Counted.arp.decode.bounded p) (fun r _ _ => ?_) (by omega)
  cases r with
  | Err _ => exact Bounded.pure_le _ _
  | Ok dec =>
    refine Bounded.bind_sub (fictionet_pz.Counted.byteorder.U16.get.bounded dec.header.operation)
      (fun _ _ _ => ?_) (by omega)
    bound_ite
    · bound_ite
      · refine Bounded.bind_sub (fictionet_layer_link.Counted.be32.bounded p dec.target_protocol.start)
          (fun _ _ _ => ?_) (by omega)
        exact (places_ours_work self _ ha).mono (by omega)
      · exact Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

theorem places_arp_frame_work (self : PLink) (p : Slice U8) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.Link.arp_frame Effect.Places.placesMem self p) 17700 := by
  unfold fictionet_layer_link.Counted.Link.arp_frame
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
  refine Bounded.bind_sub (K₁ := 16900) (Bounded.ite_same
    (fun _ => by
      refine Bounded.bind_sub (K₁ := 8300) (Bounded.ite_same
        (fun _ => places_timers_inv_work self self.now hinv)
        (fun _ => Bounded.pure_le _ _)) (fun s2 c2 h2 => ?_) (by omega)
      have hs2inv : PlacesLinkInv s2 := by
        split at h2
        · exact (places_timers_inv hinv
            ((fictionet_layer_link.Counted.discovery.Link.timers.erase
              Effect.Places.placesMem self self.now s2).mpr ⟨c2, h2⟩)).1
        · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h2; exact hinv
      exact (places_prune_owed_inv_work s2 self.now hs2inv).mono (by omega))
    (fun _ => Bounded.pure_le _ _)) (fun s1 c1 h1 => ?_) (by omega)
  have hs1inv : PlacesLinkInv s1 := by
    split at h1
    · obtain ⟨s2, _, c3, h2, h3, _⟩ := _root_.Counted.run_bind_inv_explicit h1
      have hs2inv : PlacesLinkInv s2 := by
        split at h2
        · exact (places_timers_inv hinv
            ((fictionet_layer_link.Counted.discovery.Link.timers.erase
              Effect.Places.placesMem self self.now s2).mpr ⟨_, h2⟩)).1
        · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h2; exact hinv
      exact (places_prune_owed_inv hs2inv
        ((fictionet_layer_link.Counted.discovery.Link.prune_owed.erase
          Effect.Places.placesMem s2 self.now s1).mpr ⟨c3, h3⟩)).1
    · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h1; exact hinv
  refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
  dsimp only
  bound_ite
  · refine Bounded.bind_sub (places_asked_by_work s1 p hs1inv.addresses_len_le) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · exact (places_arp_work s1 self.now p hs1inv).mono (by omega)
  · exact (places_arp_work s1 self.now p hs1inv).mono (by omega)

end RouterProofs.Top
