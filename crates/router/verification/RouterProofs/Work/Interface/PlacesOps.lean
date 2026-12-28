import RouterProofs.Work.Interface.PlacesCallWork
import LinkWork.Loops.NeighbourLookup
import LinkWork.Loops.TableScans
import LinkWork.SearchCalls
import LinkWork.Deadline
import LinkWork.Ring
import FictionetLayerLinkCounted.Link_resolving
import FictionetLayerLinkCounted.Link_resolution_failed
import FictionetLayerLinkCounted.Link_lookup_slot
import FictionetLayerLinkCounted.Link_destination_slot
import FictionetLayerLinkCounted.Link_destination_for_send
import FictionetLayerLinkCounted.Link_unresolved
import FictionetLayerLinkCounted.Link_decide
import FictionetLayerLinkCounted.Link_prepare_header
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_header
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_want
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_wrap
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_prepare
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_emit

/-! # Counted work bounds for router `Places` link operations

Step bounds for `Link::resolving`, `Link::resolution_failed`, `Link::header`,
`Link::wrap`, `Link::want`, `Link::prepare`, and `Link::emit` on router
`Places` arenas (`Addresses = 4`, `Neighbours = 8`, `Own = 8`,
`Neighbours6 = 8`, `Routers6 = 2`, `Destinations6 = 8`, `Owed = 8`,
`OwedUp = 32`). -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Work.Interface

/-- Constant step bound for `Link::place_of` on router `Places` when `neighbours_used ≤ 8`. -/
theorem places_place_of_work (self : PlacesLinkWork) (address : U32)
    (hused : self.neighbours_used.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.Link.place_of Effect.Places.placesMem self address) 18 := by
  unfold fictionet_layer_link.Counted.Link.place_of
  change Bounded _ (1 + (1 + 16))
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows _
  have hzero : (0#usize : Usize).val = 0 := rfl
  bound_ite
  · bound_ite
    · exact Bounded.pure_le _ _
    · exact (fictionet_layer_link.Counted.Link.place_of_loop0_rounds_le self.neighbours_used address
        rows 0#usize).mono (by simp only [hzero, Nat.sub_zero]; omega)
  · exact (fictionet_layer_link.Counted.Link.place_of_loop1_rounds_le self.neighbours_used address
      rows 0#usize).mono (by simp only [hzero, Nat.sub_zero]; omega)

/-- Constant step bound for `Link::lookup_slot` on router `Places` when `neighbours_used ≤ 8`. -/
noncomputable def placesLookupSlotCost : Nat :=
  1 + (18 + (fictionet_layer_link.Counted.Link.held.cost + 1))

theorem places_lookup_slot_work (self : PlacesLinkWork) (address : U32) (now : U64)
    (hused : self.neighbours_used.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.Link.lookup_slot Effect.Places.placesMem self address now)
      placesLookupSlotCost := by
  unfold fictionet_layer_link.Counted.Link.lookup_slot placesLookupSlotCost
  apply Bounded.bind_tick
  apply Bounded.bind (places_place_of_work self address hused)
  intro at_
  apply Bounded.bind (fictionet_layer_link.Counted.Link.held.bounded Effect.Places.placesMem self at_ now)
  intro _
  bound_ite
  · change Bounded _ (1 + 0)
    apply Bounded.bind_storage
    intro _ _
    apply Bounded.bind_lift
    intro _ _
    exact Bounded.pure_le _ _
  · exact Bounded.pure_le _ _

/-- Constant step bound for `Link::broadcast4` on router `Places` when `broadcasts_len ≤ 4`. -/
theorem places_broadcast4_work (self : PlacesLinkWork) (address : U32)
    (hbcast : self.broadcasts_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.broadcast4 Effect.Places.placesMem self address) 6 := by
  unfold fictionet_layer_link.Counted.Link.broadcast4
  change Bounded _ (1 + (1 + 4))
  apply Bounded.bind_tick
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_lift
    intro _ _
    bound_ite
    · exact Bounded.pure_le _ _
    · apply Bounded.bind_storage
      intro bcasts _
      have hzero : (0#usize : Usize).val = 0 := rfl
      exact (fictionet_layer_link.Counted.Link.broadcast4_loop_rounds_le self.broadcasts_len address
        bcasts 0#usize).mono (by simp only [hzero, Nat.sub_zero]; omega)

/-- Constant step bound for `Link::remember_neighbour` on router `Places`. -/
theorem places_remember_neighbour_work (self : PlacesLinkWork) (slot : Usize) :
    Bounded (fictionet_layer_link.Counted.Link.remember_neighbour Effect.Places.placesMem self slot) 2 := by
  unfold fictionet_layer_link.Counted.Link.remember_neighbour
  change Bounded _ (1 + (1 + 0))
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro _ _
  apply Bounded.bind_lift
  intro _ _
  exact Bounded.pure_le _ _

/-- Constant step bound for `nd::Nd::has_tentative` on router `Places` (`own` has 8 slots). -/
theorem places_has_tentative_work (self : PlacesNdWork) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.has_tentative Effect.Places.placesMem self)
      (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) := by
  apply fictionet_layer_link.Counted.nd.Nd.has_tentative.work (N := 8)
  intro rows run
  exact (places_owned_success_bounds self rows run).2

/-- Constant step bound for `Link::resolving` on router `Places` when `neighbours_used ≤ 8`. -/
noncomputable def placesResolvingCost : Nat :=
  1 + max (18 + fictionet_layer_link.Counted.Link.neighbours_len.cost + 1 +
    fictionet_layer_link.Counted.pending.cost) 12

theorem places_resolving_work (self : PlacesLinkWork)
    (hop : fictionet_core.addresses.Address) (hused : self.neighbours_used.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.Link.resolving Effect.Places.placesMem self hop)
      placesResolvingCost := by
  unfold fictionet_layer_link.Counted.Link.resolving placesResolvingCost
  apply Bounded.bind_tick
  cases hop with
  | V4 _ =>
    apply Bounded.bind_lift
    intro i _
    refine Bounded.bind_sub (places_place_of_work self i hused) ?_ (by omega)
    intro _ _ _
    refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.neighbours_len.bounded Effect.Places.placesMem self)
      ?_ (by omega)
    intro _ _ _
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_storage_sub ?_ (by omega)
      intro _ _
      apply Bounded.bind_lift
      intro n _
      refine Bounded.bind_sub (fictionet_layer_link.Counted.pending.bounded n.kept) ?_ (by omega)
      intro _ _ _
      cases n.want <;> simp only [Counted.c_pure_bind_value] <;> exact Bounded.pure_le _ _
  | V6 _ =>
    apply Bounded.bind_lift
    intro i _
    exact (Bounded.bind (nd_entry_places_work self.nd i) fun o => by
      cases o with
      | none => exact Bounded.pure _
      | some en => dsimp only; cases en.reach <;> exact Bounded.pure _).mono (by omega)

/-- Constant step bound for `Link::resolution_failed` on router `Places`. -/
theorem places_resolution_failed_work (self : PlacesLinkWork)
    (hop : fictionet_core.addresses.Address) :
    Bounded (fictionet_layer_link.Counted.Link.resolution_failed Effect.Places.placesMem self hop) 12 := by
  unfold fictionet_layer_link.Counted.Link.resolution_failed
  change Bounded _ (1 + 11)
  apply Bounded.bind_tick
  cases hop with
  | V4 _ =>
    apply Bounded.bind_lift
    intro i _
    have hfail : Bounded (fictionet_layer_link.Counted.Link.failed4 Effect.Places.placesMem
        self self.now i) 10 := by
      apply fictionet_layer_link.Counted.Link.failed4.work (N := 8)
      intro rows read
      change Array.Insts.CoreConvertAsRefSlice.as_ref self.neighbours = ok rows at read
      rw [LinkLayerState.array_as_ref_eq] at read
      obtain rfl := Library.ok_inj read
      simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.neighbours.property]
      decide
    exact hfail.mono (by omega)
  | V6 _ =>
    change Bounded _ (1 + 10)
    apply Bounded.bind_storage
    intro _ _
    apply Bounded.bind_lift
    intro i _
    have hplace : Bounded (fictionet_layer_link.Counted.nd.Nd.place Effect.Places.placesMem
        self.nd i) 10 := by
      apply fictionet_layer_link.Counted.nd.Nd.place.work (N := 8)
      intro cache read
      change Array.Insts.CoreConvertAsRefSlice.as_ref self.nd.cache = ok cache at read
      rw [LinkLayerState.array_as_ref_eq] at read
      obtain rfl := Library.ok_inj read
      simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.nd.cache.property]
      decide
    refine Bounded.bind (K₂ := 0) hplace ?_
    intro _
    apply Bounded.bind_lift
    intro _ _
    bound_done

/-- Constant step bound for `Link::destination_slot` on router `Places`. -/
noncomputable def placesDestinationSlotCost : Nat :=
  1 + max (fictionet_layer_link.Counted.Link.cached_link.cost + placesLookupSlotCost + 6)
    (fictionet_layer_link.Counted.Link.ipv6_disabled.cost + 13)

theorem places_destination_slot_work (self : PlacesLinkWork)
    (hop : fictionet_core.addresses.Address)
    (hused : self.neighbours_used.val ≤ 8) (hbcast : self.broadcasts_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.destination_slot Effect.Places.placesMem self hop)
      placesDestinationSlotCost := by
  unfold fictionet_layer_link.Counted.Link.destination_slot placesDestinationSlotCost
  apply Bounded.bind_tick
  cases hop with
  | V4 _ =>
    apply Bounded.bind_lift
    intro addr _
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_sub
        (fictionet_layer_link.Counted.Link.cached_link.bounded Effect.Places.placesMem self addr
          self.now) ?_ (by omega)
      intro o _ _
      cases o with
      | some _ => exact Bounded.pure_le _ _
      | none =>
        dsimp only
        bound_ite
        · exact Bounded.pure_le _ _
        · apply Bounded.bind_lift; intro _ _
          apply Bounded.bind_lift; intro _ _
          bound_ite
          · apply Bounded.bind_lift; intro _ _
            apply Bounded.bind_lift; intro _ _
            apply Bounded.bind_lift; intro _ _
            apply Bounded.bind_lift; intro _ _
            exact Bounded.pure_le _ _
          · refine Bounded.bind_sub (places_lookup_slot_work self addr self.now hused) ?_ (by omega)
            intro o1 _ _
            cases o1 with
            | some p =>
              rcases p with ⟨_, _⟩
              dsimp only
              exact Bounded.pure_le _ _
            | none =>
              apply Bounded.bind_lift; intro _ _
              apply Bounded.bind_lift; intro _ _
              bound_ite
              · refine Bounded.bind_sub (places_broadcast4_work self addr hbcast) ?_ (by omega)
                intro _ _ _
                bound_ite <;> exact Bounded.pure_le _ _
              · exact Bounded.pure_le _ _
  | V6 _ =>
    refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self)
      ?_ (by omega)
    intro _ _ _
    bound_ite
    · exact Bounded.pure_le _ _
    · apply Bounded.bind_lift; intro _ _
      bound_ite
      · apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro _ _
        exact Bounded.pure_le _ _
      · apply Bounded.bind_lift; intro i1 _
        exact (Bounded.bind (nd_resolved_places_work self.nd i1)
          fun _ => Bounded.pure _).mono (by omega)

/-- Constant step bound for `Link::unresolved` on router `Places`. -/
noncomputable def placesUnresolvedCost : Nat :=
  1 + (12 + 2 * (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)))

theorem places_unresolved_work (self : PlacesLinkWork)
    (hop : fictionet_core.addresses.Address) :
    Bounded (fictionet_layer_link.Counted.Link.unresolved Effect.Places.placesMem self hop)
      placesUnresolvedCost := by
  unfold fictionet_layer_link.Counted.Link.unresolved placesUnresolvedCost
  apply Bounded.bind_tick
  refine Bounded.bind_sub (places_resolution_failed_work self hop) ?_ (by omega)
  intro _ _ _
  bound_ite
  · exact Bounded.pure_le _ _
  · cases hop with
    | V4 _ => dsimp only; bound_ite <;> exact Bounded.pure_le _ _
    | V6 _ =>
      refine Bounded.bind_sub (nd_assigned_source_places_work self.nd) ?_ (by omega)
      intro _ _ _
      refine Bounded.bind_sub (places_has_tentative_work self.nd) ?_ (by omega)
      intro _ _ _
      bound_ite <;> exact Bounded.pure_le _ _

/-- Constant step bound for `Link::decide` on router `Places`. -/
noncomputable def placesDecideCost : Nat :=
  1 + (fictionet_layer_link.Counted.Link.supports_family.cost +
    fictionet_layer_link.Counted.Link.fits_mtu.cost +
    max fictionet_layer_link.Counted.Link.mtu_for.cost
      (placesDestinationSlotCost + placesUnresolvedCost))

theorem places_decide_work (self : PlacesLinkWork)
    (request : fictionet_interface_packets.Frame U32)
    (hused : self.neighbours_used.val ≤ 8) (hbcast : self.broadcasts_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.decide Effect.Places.placesMem self request)
      placesDecideCost := by
  unfold fictionet_layer_link.Counted.Link.decide placesDecideCost
  apply Bounded.bind_tick
  refine Bounded.bind_sub
    (fictionet_layer_link.Counted.Link.supports_family.bounded Effect.Places.placesMem self
      request.next_hop) ?_ (by omega)
  intro _ _ _
  bound_ite
  · refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.fits_mtu.bounded Effect.Places.placesMem self request)
      ?_ (by omega)
    intro _ _ _
    bound_ite
    · cases self.medium with
      | Ip =>
        simp only [Counted.c_pure_bind_value, ↓reduceIte]
        exact Bounded.pure_le _ _
      | Ethernet =>
        simp only [Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
        have hused' : ({ self with medium := Medium.Ethernet } : PlacesLinkWork).neighbours_used.val ≤ 8 := hused
        have hbcast' : ({ self with medium := Medium.Ethernet } : PlacesLinkWork).broadcasts_len.val ≤ 4 := hbcast
        cases request.next_hop with
        | V4 _ =>
          refine Bounded.bind_sub
            (places_destination_slot_work { self with medium := Medium.Ethernet } _ hused' hbcast')
            ?_ (by omega)
          rintro ⟨dest, _⟩ _ _
          dsimp only
          cases dest with
          | some _ => exact Bounded.pure_le _ _
          | none =>
            exact (places_unresolved_work { self with medium := Medium.Ethernet } _).mono (by omega)
        | V6 _ =>
          apply Bounded.bind_lift
          intro _ _
          bound_ite
          · exact Bounded.pure_le _ _
          · refine Bounded.bind_sub
              (places_destination_slot_work { self with medium := Medium.Ethernet } _ hused' hbcast')
              ?_ (by omega)
            rintro ⟨dest, _⟩ _ _
            dsimp only
            cases dest with
            | some _ => exact Bounded.pure_le _ _
            | none =>
              exact (places_unresolved_work { self with medium := Medium.Ethernet } _).mono (by omega)
    · exact (Bounded.bind
        (fictionet_layer_link.Counted.Link.mtu_for.bounded Effect.Places.placesMem self
          request.next_hop) fun _ => Bounded.pure _).mono (by omega)
  · exact Bounded.pure_le _ _

/-- Constant step bound for `Link::header` on router `Places`. -/
noncomputable def placesHeaderCost : Nat := 1 + (1 + (placesDecideCost + 2))

theorem places_header_work (self : PlacesLinkWork)
    (request : fictionet_interface_packets.Frame U32)
    (hused : self.neighbours_used.val ≤ 8) (hbcast : self.broadcasts_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      Effect.Places.placesMem self request) placesHeaderCost := by
  have hprep : Bounded (fictionet_layer_link.Counted.Link.prepare_header Effect.Places.placesMem
      self request) (1 + (placesDecideCost + 2)) := by
    unfold fictionet_layer_link.Counted.Link.prepare_header
    apply Bounded.bind_tick
    apply Bounded.bind (places_decide_work self request hused hbcast)
    intro ans
    cases ans with
    | Now hdr =>
      rcases hdr with ⟨_, ⟨_, slot⟩, _⟩
      dsimp only
      bound_ite
      · exact Bounded.bind (K₂ := 0) (places_remember_neighbour_work self slot)
          fun _ => Bounded.pure _
      · exact Bounded.pure_le _ _
    | Later | Never _ => exact Bounded.pure_le _ _
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    placesHeaderCost
  apply Bounded.bind_tick
  refine Bounded.bind (K₂ := 0) hprep ?_
  rintro ⟨ans, _⟩
  dsimp only
  cases ans <;> exact Bounded.pure _

/-- Constant step bound for `Link::destination_for_send` on router `Places`. -/
noncomputable def placesDestinationForSendCost : Nat :=
  1 + (placesDestinationSlotCost + 2)

theorem places_destination_for_send_work (self : PlacesLinkWork)
    (hop : fictionet_core.addresses.Address)
    (hused : self.neighbours_used.val ≤ 8) (hbcast : self.broadcasts_len.val ≤ 4) :
    Bounded (fictionet_layer_link.Counted.Link.destination_for_send Effect.Places.placesMem self hop)
      placesDestinationForSendCost := by
  unfold fictionet_layer_link.Counted.Link.destination_for_send placesDestinationForSendCost
  apply Bounded.bind_tick
  apply Bounded.bind (places_destination_slot_work self hop hused hbcast)
  rintro ⟨_, slot⟩
  dsimp only
  bound_ite
  · exact Bounded.bind (K₂ := 0) (places_remember_neighbour_work self slot) fun _ => Bounded.pure _
  · exact Bounded.pure_le _ _

/-- Constant step bound for `write_header` (copies 6 + 6 + 2 bytes). -/
theorem places_write_header_work (out : Slice U8) (dst src : Std.Array U8 6#usize) (kind : U16) :
    Bounded (fictionet_layer_link.Counted.write_header out dst src kind) 18 := by
  unfold fictionet_layer_link.Counted.write_header
  change Bounded _ (1 + (7 + (7 + 3)))
  apply Bounded.bind_tick
  apply Bounded.bind_lift; rintro ⟨s, _⟩ _; dsimp only
  apply Bounded.bind_lift; intro s1 hs1
  have hs1len : s1.length = 6 := by
    simp only [Std.lift, ok.injEq] at hs1; subst hs1
    simp [Slice.length, Array.val_to_slice, dst.property]
  apply Bounded.bind ((Bounded.copy_from_slice_min core.marker.CopyU8 s s1).mono (by rw [hs1len]; omega))
  intro _
  apply Bounded.bind_lift; rintro ⟨s3, _⟩ _; dsimp only
  apply Bounded.bind_lift; intro s4 hs4
  have hs4len : s4.length = 6 := by
    simp only [Std.lift, ok.injEq] at hs4; subst hs4
    simp [Slice.length, Array.val_to_slice, src.property]
  apply Bounded.bind ((Bounded.copy_from_slice_min core.marker.CopyU8 s3 s4).mono (by rw [hs4len]; omega))
  intro _
  apply Bounded.bind_lift; rintro ⟨s6, _⟩ _; dsimp only
  apply Bounded.bind_lift; intro a _
  apply Bounded.bind_lift; intro s7 hs7
  have hs7len : s7.length = 2 := by
    simp only [Std.lift, ok.injEq] at hs7; subst hs7
    simp [Slice.length, Array.val_to_slice, a.property]
  exact Bounded.bind (K₂ := 0)
    ((Bounded.copy_from_slice_min core.marker.CopyU8 s6 s7).mono
      (show 1 + min s6.length s7.length ≤ 3 by rw [hs7len]; omega))
    fun _ => Bounded.pure _

/-- Constant step bound for `Link::wrapping6_loop` (16 iterations). -/
theorem places_wrapping6_loop_work (out : Slice U8) (dst : U128) (i : Usize) :
    Bounded (fictionet_layer_link.Counted.Link.wrapping6_loop out dst i) (16 - i.val) := by
  generalize hk : 16 - i.val = k
  induction k using Nat.strong_induction_on generalizing dst i with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_link.Counted.Link.wrapping6_loop]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i 16#usize (by scalar_tac)
      have hrem : 16 - i.val = 1 + (16 - nxt.val) := by scalar_tac
      rw [hrem]
      apply Bounded.bind_tick
      apply Bounded.bind_lift; intro _ _
      apply Bounded.bind_lift; intro _ _
      rw [← Nat.zero_add (16 - nxt.val)]
      refine Bounded.bind (K₁ := 0) (K₂ := 16 - nxt.val) ?_ ?_
      · bound_ite
        · bound_done
        · exact Bounded.pure_le _ _
      · intro _
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro dst1 _
        apply Bounded.bind_lift; intro i5 hi5
        rw [hnxt] at hi5
        obtain rfl := Library.ok_inj hi5
        exact ih _ (by scalar_tac) dst1 nxt rfl
    · exact Bounded.pure_le _ _

/-- Step bound for `Link::wrap` on router `Places`, parameterized by `sending6`. -/
noncomputable def placesWrapCost (Ksending6 : Nat) : Nat :=
  1 + (placesDestinationForSendCost +
    (1 + fictionet_core.Counted.layer.call_time.cost +
      (1 + fictionet_layer_link.Counted.Link.advance.cost + 16 + Ksending6) +
      fictionet_layer_link.Counted.ether_type.cost + 18))

theorem places_wrap_work (self : PlacesLinkWork) (now : U64)
    (request : fictionet_interface_packets.Frame U32) (out : Slice U8) {Ksending6 : Nat}
    (hused : self.neighbours_used.val ≤ 8) (hbcast : self.broadcasts_len.val ≤ 4)
    (hsending6 : ∀ (l : PlacesLinkWork) t hop dst,
      Bounded (fictionet_layer_link.Counted.discovery.Link.sending6 Effect.Places.placesMem
        l t hop dst) Ksending6) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Effect.Places.placesMem self now request out) (placesWrapCost Ksending6) := by
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
    placesWrapCost
  apply Bounded.bind_tick
  cases self.medium with
  | Ip =>
    simp only [Counted.c_pure_bind_value, ↓reduceIte]
    exact Bounded.pure_le _ _
  | Ethernet =>
    simp only [Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
    have hused' : ({ self with medium := Medium.Ethernet } : PlacesLinkWork).neighbours_used.val ≤ 8 := hused
    have hbcast' : ({ self with medium := Medium.Ethernet } : PlacesLinkWork).broadcasts_len.val ≤ 4 := hbcast
    apply Bounded.bind
      (places_destination_for_send_work { self with medium := Medium.Ethernet } request.next_hop
        hused' hbcast')
    rintro ⟨o, s1⟩
    dsimp only
    cases o with
    | none => exact Bounded.pure_le _ _
    | some to_ =>
      unfold fictionet_layer_link.Counted.Link.wrap_resolved
      refine Bounded.bind_tick_sub ?_ (by omega)
      cases s1.medium with
      | Ip =>
        simp only [Counted.c_pure_bind_value, ↓reduceIte]
        exact Bounded.pure_le _ _
      | Ethernet =>
        simp only [Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
        cases request.next_hop with
        | V4 _ =>
          refine Bounded.bind_sub (fictionet_layer_link.Counted.ether_type.bounded _) ?_ (by omega)
          intro kind _ _
          exact (Bounded.bind (places_write_header_work out to_ s1.address kind)
            fun _ => Bounded.pure _).mono (by omega)
        | V6 _ =>
          refine Bounded.bind_sub (fictionet_core.Counted.layer.call_time.bounded now) ?_ (by omega)
          intro t _ _
          apply Bounded.bind_lift; intro hop _
          have hwrap6 : Bounded (fictionet_layer_link.Counted.Link.wrapping6 Effect.Places.placesMem
              { s1 with medium := Medium.Ethernet } t hop out)
              (1 + fictionet_layer_link.Counted.Link.advance.cost + 16 + Ksending6) := by
            unfold fictionet_layer_link.Counted.Link.wrapping6
            refine Bounded.bind_tick_sub ?_ (by omega)
            refine Bounded.bind_sub
              (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem _ t)
              ?_ (by omega)
            intro s2 _ _
            refine Bounded.bind_sub
              ((places_wrapping6_loop_work out 0#u128 0#usize).mono
                (show 16 - (0#usize).val ≤ 16 by decide)) ?_ (by omega)
            intro dst _ _
            exact (hsending6 s2 s2.now hop dst).mono (by omega)
          refine Bounded.bind_sub hwrap6 ?_ (by omega)
          intro s2 _ _
          refine Bounded.bind_sub (fictionet_layer_link.Counted.ether_type.bounded _) ?_ (by omega)
          intro kind _ _
          exact (Bounded.bind (places_write_header_work out to_ s2.address kind)
            fun _ => Bounded.pure _).mono (by omega)

/-- Step bound for `Link::want` on router `Places`, parameterized by `resolve4` and `resolve6`. -/
theorem places_want_work (self : PlacesLinkWork) (now : U64)
    (request : fictionet_interface_packets.Frame U32) {Kres4 Kres6 : Nat}
    (hres4 : ∀ (l : PlacesLinkWork) t a,
      Bounded (fictionet_layer_link.Counted.Link.resolve4 Effect.Places.placesMem l t a) Kres4)
    (hres6 : ∀ (l : PlacesLinkWork) t a,
      Bounded (fictionet_layer_link.Counted.discovery.Link.resolve6 Effect.Places.placesMem l t a)
        Kres6) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Effect.Places.placesMem self now request)
      (1 + (fictionet_layer_link.Counted.Link.advance.cost + max Kres4 Kres6)) := by
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  apply Bounded.bind_tick
  cases self.medium with
  | Ip =>
    simp only [Counted.c_pure_bind_value, ↓reduceIte]
    exact Bounded.pure_le _ _
  | Ethernet =>
    simp only [Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
    apply Bounded.bind
      (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem _ now)
    intro s1
    cases request.next_hop with
    | V4 _ =>
      apply Bounded.bind_lift; intro i _
      exact (hres4 s1 s1.now i).mono (Nat.le_max_left _ _)
    | V6 _ =>
      apply Bounded.bind_lift; intro i _
      exact (hres6 s1 s1.now i).mono (Nat.le_max_right _ _)

/-- Step bound for `Link::prepare` on router `Places`, parameterized by `timers`, `prune_owed`,
`nd_ready_len`, and `request_header`. -/
noncomputable def placesPrepareCost (Ktimers Kprune KndReady KreqHdr : Nat) : Nat :=
  1 + (fictionet_layer_link.Counted.Link.advance.cost + (Ktimers + (Kprune +
    max (KndReady + fictionet_layer_link.Counted.Link.deferred_now.cost + placesDueCost + KreqHdr)
      (fictionet_layer_link.Counted.Link.deferred_now.cost + 1 +
        fictionet_layer_link.Counted.Link.owed_len_of.cost))))

theorem places_prepare_work (self : PlacesLinkWork) (now : U64)
    {Ktimers Kprune KndReady KreqHdr : Nat}
    (htimers : ∀ (l : PlacesLinkWork) t,
      Bounded (fictionet_layer_link.Counted.discovery.Link.timers Effect.Places.placesMem l t) Ktimers)
    (hprune : ∀ (l : PlacesLinkWork) t,
      Bounded (fictionet_layer_link.Counted.discovery.Link.prune_owed Effect.Places.placesMem l t) Kprune)
    (hndReady : ∀ (l : PlacesLinkWork) t,
      Bounded (fictionet_layer_link.Counted.discovery.Link.nd_ready_len Effect.Places.placesMem l t)
        KndReady)
    (hreqHdr : ∀ (l : PlacesLinkWork),
      Bounded (fictionet_layer_link.Counted.Link.request_header Effect.Places.placesMem l) KreqHdr) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem self now) (placesPrepareCost Ktimers Kprune KndReady KreqHdr) := by
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    placesPrepareCost
  apply Bounded.bind_tick
  apply Bounded.bind (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem self now)
  intro s1
  apply Bounded.bind (Bounded.ite_same (fun _ => htimers s1 s1.now) (fun _ => Bounded.pure_le s1 Ktimers))
  intro s2
  apply Bounded.bind (Bounded.ite_same (fun _ => hprune s2 s1.now) (fun _ => Bounded.pure_le s2 Kprune))
  intro s3
  bound_ite
  · bound_ite
    · refine Bounded.bind_sub (hndReady s3 s1.now) ?_ (by omega)
      intro _ _ _
      bound_ite
      · refine Bounded.bind_sub
          (fictionet_layer_link.Counted.Link.deferred_now.bounded Effect.Places.placesMem s3)
          ?_ (by omega)
        intro _ _ _
        bound_ite <;> exact Bounded.pure_le _ _
      · refine Bounded.bind_sub (places_next_due_work s3) ?_ (by omega)
        intro _ _ _
        bound_ite
        · exact Bounded.pure_le _ _
        · refine Bounded.bind_sub
            (fictionet_layer_link.Counted.Link.deferred_now.bounded Effect.Places.placesMem _)
            ?_ (by omega)
          intro _ _ _
          bound_ite
          · exact Bounded.pure_le _ _
          · exact (hreqHdr _).mono (by omega)
    · bound_ite
      · exact Bounded.pure_le _ _
      · refine Bounded.bind_sub
          (fictionet_layer_link.Counted.Link.deferred_now.bounded Effect.Places.placesMem s3)
          ?_ (by omega)
        intro _ _ _
        bound_ite
        · exact Bounded.pure_le _ _
        · exact (hreqHdr s3).mono (by omega)
  · refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.deferred_now.bounded Effect.Places.placesMem s3)
      ?_ (by omega)
    intro _ _ _
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_storage_sub ?_ (by omega)
      intro _ _
      apply Bounded.bind_lift; intro o _
      exact (Bounded.bind
        (fictionet_layer_link.Counted.Link.owed_len_of.bounded Effect.Places.placesMem o)
        fun _ => Bounded.pure _).mono (by omega)

/-- Step bound for `Link::emit` on router `Places`, parameterized by `write_nd_ready`,
`write_request`, `write_arp`, and `ndwire::write`. -/
noncomputable def placesEmitCost (N KndWrite KwriteReq KwriteArp Kndwire : Nat) : Nat :=
  1 + (fictionet_layer_link.Counted.Link.advance.cost +
    max (KndWrite + KwriteReq)
      (fictionet_layer_link.Counted.popBound N + max KwriteArp (18 + Kndwire)))

theorem places_emit_work (self : PlacesLinkWork) (now : U64) (out : Slice U8)
    {N KndWrite KwriteReq KwriteArp Kndwire : Nat}
    (held : self.owed_len.val ≤ N)
    (hndWrite : ∀ (l : PlacesLinkWork) t buf,
      Bounded (fictionet_layer_link.Counted.discovery.Link.write_nd_ready Effect.Places.placesMem
        l t buf) KndWrite)
    (hwriteReq : ∀ (l : PlacesLinkWork) buf,
      Bounded (fictionet_layer_link.Counted.Link.write_request Effect.Places.placesMem l buf) KwriteReq)
    (hwriteArp : ∀ (l : PlacesLinkWork) arp buf,
      Bounded (fictionet_layer_link.Counted.Link.write_arp Effect.Places.placesMem l arp buf) KwriteArp)
    (hndwire : ∀ msg addr buf,
      Bounded (fictionet_layer_link.Counted.ndwire.write msg addr buf) Kndwire) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem self now out) (placesEmitCost N KndWrite KwriteReq KwriteArp Kndwire) := by
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    placesEmitCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep
    (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem self now)
  intro s1 c run
  have hlen : s1.owed_len.val ≤ N := by
    have native := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem
      self now s1).mpr ⟨c, run⟩
    unfold fictionet_layer_link.Link.advance at native
    obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
    split at native
    · obtain rfl := Library.ok_inj native; exact held
    · obtain rfl := Library.ok_inj native; exact held
  bound_ite
  · refine Bounded.bind_sub (hndWrite s1 s1.now out) ?_ (by omega)
    rintro ⟨_, s2, out1⟩ _ _
    dsimp only
    bound_ite
    · exact Bounded.pure_le _ _
    · exact (hwriteReq s2 out1).mono (by omega)
  · refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.pop_owed_bounded Effect.Places.placesMem s1 0#usize hlen)
      ?_ (by omega)
    rintro ⟨owed, s2⟩ _ _
    dsimp only
    cases owed with
    | Arp arp =>
      exact (Bounded.bind (hwriteArp s2 arp out) fun _ => Bounded.pure _).mono (by omega)
    | Nd msg =>
      refine Bounded.bind_sub (places_write_header_work out msg.to s2.address IPV6) ?_ (by omega)
      intro out1 _ _
      apply Bounded.bind_lift; rintro ⟨s, _⟩ _; dsimp only
      exact (Bounded.bind (hndwire msg s2.address s) fun _ => Bounded.pure _).mono (by omega)

end RouterProofs.Work.Interface
