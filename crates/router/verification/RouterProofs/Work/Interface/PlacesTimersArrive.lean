import RouterProofs.Work.Interface.PlacesOps
import LinkWork.Loops.AddressMaintenance
import FictionetLayerLinkCounted.discovery_Link_timers_loop0
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple_arrive

/-! # Counted work bounds for router `Places` link timers and arrival

Step bounds for `discovery::Link::timers` (loops 0, 1, 2 and outer entry)
and `Link::arrive` on router `Places` arenas (`Own = 8`, `Neighbours6 = 8`,
`Routers6 = 2`, `Destinations6 = 8`). -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Work.Interface

/-- Step bound for `discovery::Link::timers_loop0` on router `Places`. -/
theorem places_timers_loop0_work (self : PlacesLinkWork) (now : U64) (at_ : Usize) {Kdad : Nat}
    (hown : self.nd.own_len.val ≤ 8)
    (hdad : ∀ (l : PlacesLinkWork) idx,
      Bounded (fictionet_layer_link.Counted.discovery.Link.dad_timer Effect.Places.placesMem l now idx)
        Kdad)
    (hkeeps : ∀ (l : PlacesLinkWork) idx l' c, l.nd.own_len.val ≤ 8 →
      (fictionet_layer_link.Counted.discovery.Link.dad_timer Effect.Places.placesMem l now idx).run =
        ok (l', c) → l'.nd.own_len.val ≤ 8) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.timers_loop0 Effect.Places.placesMem
      self now at_) ((8 - at_.val) * (2 + Kdad)) := by
  generalize hk : 8 - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop0]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ self.nd.own_len (by scalar_tac)
      have hrem : 8 - at_.val = 1 + (8 - nxt.val) := by scalar_tac
      rw [hrem, Nat.add_mul, Nat.one_mul]
      have hbud : (2 + Kdad) + (8 - nxt.val) * (2 + Kdad) =
          1 + (1 + (Kdad + (8 - nxt.val) * (2 + Kdad))) := by omega
      rw [hbud]
      apply Bounded.bind_tick
      apply Bounded.bind_storage
      intro _ _
      apply Bounded.bind_lift
      intro own _
      cases own.state with
      | Tentative =>
        simp only [Counted.c_pure_bind_value, Bool.true_and]
        apply Bounded.bind_dep (Bounded.ite_same (fun _ => hdad self at_)
          (fun _ => Bounded.pure_le self Kdad))
        intro out c run
        have hown' : out.nd.own_len.val ≤ 8 := by
          split at run
          · exact hkeeps self at_ out c hown run
          · have heq := (Counted.run_pure_value_ok run).1
            subst out
            exact hown
        apply Bounded.bind_lift
        intro idx hidx
        rw [hnxt] at hidx
        obtain rfl := Library.ok_inj hidx
        exact ih _ (by scalar_tac) out nxt hown' rfl
      | Assigned | Duplicate =>
        simp only [Counted.c_pure_bind_value, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        apply Bounded.bind_lift
        intro idx hidx
        rw [hnxt] at hidx
        obtain rfl := Library.ok_inj hidx
        exact (ih _ (by scalar_tac) self nxt hown rfl).mono (by omega)
    · exact Bounded.pure_le _ _

/-- Step bound for `discovery::Link::timers_loop1` on router `Places`. -/
theorem places_timers_loop1_work (self : PlacesLinkWork) (now : U64) (place : Usize)
    {Knb Kuns : Nat}
    (hnb : ∀ (l : PlacesLinkWork) n,
      Bounded (fictionet_layer_link.Counted.discovery.Link.neighbour_timer Effect.Places.placesMem
        l now n) Knb)
    (huns : ∀ (l : PlacesLinkWork) p,
      Bounded (fictionet_layer_link.Counted.discovery.Link.unsendable6 Effect.Places.placesMem
        l now p) Kuns) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.timers_loop1 Effect.Places.placesMem
      self now place) (2 + (8 - place.val) * (4 + Knb + Kuns)) := by
  generalize hk : 8 - place.val = k
  induction k using Nat.strong_induction_on generalizing self place with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop1]
    have hclen : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem
        self.nd) 2 := by
      unfold fictionet_layer_link.Counted.nd.Nd.cache_len
      bound_done
    refine Bounded.bind_dep (K₁ := 2) (K₂ := (8 - place.val) * (4 + Knb + Kuns)) hclen ?_
    intro cnt c run
    have native := (fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem
      self.nd cnt).mpr ⟨c, run⟩
    rw [Effect.Interface.places_cache_len_eq] at native
    obtain rfl := Library.ok_inj native
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next place 8#usize (by scalar_tac)
      have hrem : 8 - place.val = 1 + (8 - nxt.val) := by scalar_tac
      rw [hrem, Nat.add_mul, Nat.one_mul]
      have hbud : (4 + Knb + Kuns) + (8 - nxt.val) * (4 + Knb + Kuns) =
          1 + (1 + ((Knb + Kuns) + (2 + (8 - nxt.val) * (4 + Knb + Kuns)))) := by omega
      rw [hbud]
      apply Bounded.bind_tick
      apply Bounded.bind_storage
      intro _ _
      apply Bounded.bind_lift
      intro n _
      apply Bounded.bind (K₁ := Knb + Kuns)
      · bound_ite
        · cases n.want_ns with
          | Nothing =>
            simp only [Counted.c_pure_bind_value, Bool.true_and]
            apply Bounded.bind (Bounded.ite_same (fun _ => hnb self _)
              (fun _ => Bounded.pure_le self Knb))
            intro s2
            exact huns s2 place
          | Multicast | Unicast =>
            simp only [Counted.c_pure_bind_value, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact (huns self place).mono (by omega)
        · exact Bounded.pure_le _ _
      · intro s1
        apply Bounded.bind_lift
        intro idx hidx
        rw [hnxt] at hidx
        obtain rfl := Library.ok_inj hidx
        exact ih _ (by scalar_tac) s1 nxt rfl
    · exact Bounded.pure_le _ _

/-- Step bound for `discovery::Link::timers_loop2` on router `Places`. -/
theorem places_timers_loop2_work (self : PlacesLinkWork) (now : U64) (r : Usize) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.timers_loop2 Effect.Places.placesMem
      self now r)
      (2 + (2 - r.val) * (15 + fictionet_layer_link.Counted.elapsed.cost + 84)) := by
  have hdrop : ∀ (n : PlacesNdWork) addr,
      Bounded (fictionet_layer_link.Counted.nd.Nd.drop_router Effect.Places.placesMem n addr) 10 := by
    intro n addr
    unfold fictionet_layer_link.Counted.nd.Nd.drop_router
    change Bounded _ (1 + 9)
    apply Bounded.bind_tick
    bound_ite
    · exact Bounded.pure_le _ _
    · change Bounded _ (1 + 8)
      apply Bounded.bind_storage
      rintro ⟨rows, back⟩ read
      change Array.Insts.CoreConvertAsMutSlice.as_mut n.dests = ok (rows, back) at read
      rw [LinkLayerState.array_as_mut_eq] at read
      obtain rfl := (Library.ok_pair_inj read).1
      dsimp only
      have hloop := fictionet_layer_link.Counted.nd.Nd.drop_router_loop_rounds_le addr 0#usize
        n.dests.to_slice
      have h8 : (Slice.len n.dests.to_slice).val - (0#usize).val = 8 := by
        simp only [Slice.len_val, Slice.length, Array.val_to_slice, n.dests.property]; decide
      rw [h8] at hloop
      exact (Bounded.bind (K₂ := 0) hloop fun _ => Bounded.pure _).mono (by omega)
  have hrc : ∀ (l : PlacesLinkWork) d,
      Bounded (fictionet_layer_link.Counted.discovery.Link.routers_changed Effect.Places.placesMem
        l d) 84 := by
    intro _ _
    unfold fictionet_layer_link.Counted.discovery.Link.routers_changed
    change Bounded _ (1 + (38 + 45))
    apply Bounded.bind_tick
    apply Bounded.bind_lift; intro _ _
    apply Bounded.bind (places_default_router_work _)
    intro _
    bound_ite
    · exact places_owe_parameters_work _
    · exact Bounded.pure_le _ _
  generalize hk : 2 - r.val = k
  induction k using Nat.strong_induction_on generalizing self r with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop2]
    refine Bounded.bind_dep (K₁ := 2)
      (K₂ := (2 - r.val) * (15 + fictionet_layer_link.Counted.elapsed.cost + 84))
      (places_routers_len_work self.nd) ?_
    intro cnt c run
    have native := (fictionet_layer_link.Counted.nd.Nd.routers_len.erase Effect.Places.placesMem
      self.nd cnt).mpr ⟨c, run⟩
    rw [Effect.Interface.places_routers_len_eq] at native
    obtain rfl := Library.ok_inj native
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next r 2#usize (by scalar_tac)
      have hrem : 2 - r.val = 1 + (2 - nxt.val) := by scalar_tac
      rw [hrem, Nat.add_mul, Nat.one_mul]
      have hbud : (15 + fictionet_layer_link.Counted.elapsed.cost + 84) +
          (2 - nxt.val) * (15 + fictionet_layer_link.Counted.elapsed.cost + 84) =
          1 + (1 + (fictionet_layer_link.Counted.elapsed.cost +
            (1 + 10 + 84 + (2 + (2 - nxt.val) *
              (15 + fictionet_layer_link.Counted.elapsed.cost + 84)) + 0))) := by omega
      rw [hbud]
      apply Bounded.bind_tick
      apply Bounded.bind_storage
      intro _ _
      apply Bounded.bind_lift
      intro rtr _
      apply Bounded.bind (fictionet_layer_link.Counted.elapsed.bounded now rtr.since rtr.lifetime_ms)
      intro _
      refine Bounded.bind_sub (K₁ := 1 + 10 + 84) ?_ ?_ (by omega)
      · bound_ite
        · refine Bounded.bind_storage_sub ?_ (by omega)
          rintro ⟨_, _⟩ _; dsimp only
          apply Bounded.bind_lift; intro _ _
          refine Bounded.bind_sub (hdrop _ rtr.address) ?_ (by omega)
          intro _ _ _
          exact (hrc _ 1#u64).mono (by omega)
        · exact Bounded.pure_le _ _
      · intro s1 _ _
        apply Bounded.bind_lift
        intro idx hidx
        rw [hnxt] at hidx
        obtain rfl := Library.ok_inj hidx
        exact (ih _ (by scalar_tac) s1 nxt rfl).mono (by omega)
    · exact Bounded.pure_le _ _

/-- Step bound for `discovery::Link::timers` on router `Places`. -/
noncomputable def placesTimersCost (Kdad Knb Kuns : Nat) : Nat :=
  1 + (8 * (2 + Kdad) + (2 + 8 * (4 + Knb + Kuns)) +
    (2 + 2 * (15 + fictionet_layer_link.Counted.elapsed.cost + 84)) + placesDueCost)

theorem places_timers_work (self : PlacesLinkWork) (now : U64) {Kdad Knb Kuns : Nat}
    (hown : self.nd.own_len.val ≤ 8)
    (hdad : ∀ (l : PlacesLinkWork) idx,
      Bounded (fictionet_layer_link.Counted.discovery.Link.dad_timer Effect.Places.placesMem l now idx)
        Kdad)
    (hkeeps : ∀ (l : PlacesLinkWork) idx l' c, l.nd.own_len.val ≤ 8 →
      (fictionet_layer_link.Counted.discovery.Link.dad_timer Effect.Places.placesMem l now idx).run =
        ok (l', c) → l'.nd.own_len.val ≤ 8)
    (hnb : ∀ (l : PlacesLinkWork) n,
      Bounded (fictionet_layer_link.Counted.discovery.Link.neighbour_timer Effect.Places.placesMem
        l now n) Knb)
    (huns : ∀ (l : PlacesLinkWork) p,
      Bounded (fictionet_layer_link.Counted.discovery.Link.unsendable6 Effect.Places.placesMem
        l now p) Kuns) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.timers Effect.Places.placesMem self now)
      (placesTimersCost Kdad Knb Kuns) := by
  unfold fictionet_layer_link.Counted.discovery.Link.timers placesTimersCost
  have hzero : (0#usize : Usize).val = 0 := rfl
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub
    ((places_timers_loop0_work self now 0#usize hown hdad hkeeps).mono
      (show (8 - (0#usize).val) * (2 + Kdad) ≤ 8 * (2 + Kdad) by
        simp only [hzero, Nat.sub_zero, Nat.le_refl])) ?_ (by omega)
  intro p0 _ _
  repeat (cases p0 with | mk _ p0 => ?_)
  dsimp only
  refine Bounded.bind_sub
    ((places_timers_loop1_work _ now 0#usize hnb huns).mono
      (show 2 + (8 - (0#usize).val) * (4 + Knb + Kuns) ≤ 2 + 8 * (4 + Knb + Kuns) by
        simp only [hzero, Nat.sub_zero, Nat.le_refl])) ?_ (by omega)
  intro p1 _ _
  repeat (cases p1 with | mk _ p1 => ?_)
  dsimp only
  refine Bounded.bind_sub
    ((places_timers_loop2_work _ now 0#usize).mono
      (show 2 + (2 - (0#usize).val) * (15 + fictionet_layer_link.Counted.elapsed.cost + 84) ≤
          2 + 2 * (15 + fictionet_layer_link.Counted.elapsed.cost + 84) by
        simp only [hzero, Nat.sub_zero, Nat.le_refl])) ?_ (by omega)
  intro p2 _ _
  repeat (cases p2 with | mk _ p2 => ?_)
  dsimp only
  exact (Bounded.bind (places_next_due_work _) fun _ => Bounded.pure _).mono (by omega)

/-- Step bound for `Link::arrive` on router `Places`, parameterized by `arrive_short` and
`client` (each bounded on slices no longer than `below.bytes.length`). -/
noncomputable def placesArriveCost (Kshort Kclient : Nat) : Nat :=
  1 + fictionet_core.Counted.layer.call_time.cost +
    max (fictionet_layer_link.Counted.Link.ipv6_disabled.cost +
      fictionet_layer_link.Counted.arrive_ip.cost)
      (fictionet_layer_link.Counted.Link.advance.cost +
        fictionet_layer_link.Counted.Link.unicast4_here.cost +
        max Kshort
          (fictionet_layer_link.Counted.Link.longest.cost +
            fictionet_proto_link.Counted.ethernet.decode_up_to.cost +
            fictionet_layer_link.Counted.on_a_vlan.cost +
            fictionet_layer_link.Counted.cast_of.cost + Kclient))

theorem places_arrive_work (self : PlacesLinkWork) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) {Kshort Kclient : Nat}
    (hshort : ∀ (l : PlacesLinkWork),
      Bounded (fictionet_layer_link.Counted.Link.arrive_short Effect.Places.placesMem l below.bytes)
        Kshort)
    (hclient : ∀ (l : PlacesLinkWork) from_ kind cast (payload : Slice U8),
      payload.length ≤ below.bytes.length →
      Bounded (fictionet_layer_link.Counted.Link.client Effect.Places.placesMem l from_ kind cast
        payload) Kclient) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Effect.Places.placesMem self now below) (placesArriveCost Kshort Kclient) := by
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    placesArriveCost
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_core.Counted.layer.call_time.bounded now) ?_ (by omega)
  intro now1 _ _
  cases self.medium with
  | Ip =>
    simp only [Counted.c_pure_bind_value, ↓reduceIte]
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_sub
        (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem _)
        ?_ (by omega)
      intro b1 _ _
      exact (Bounded.bind (fictionet_layer_link.Counted.arrive_ip.bounded below.bytes b1)
        fun _ => Bounded.pure _).mono (by omega)
  | Ethernet =>
    simp only [Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem _ now1)
      ?_ (by omega)
    intro s1 _ _
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_sub
        (fictionet_layer_link.Counted.Link.unicast4_here.bounded Effect.Places.placesMem s1
          below.bytes) ?_ (by omega)
      intro _ _ _
      bound_ite
      · apply Bounded.bind_lift; intro _ _
        exact Bounded.pure_le _ _
      · bound_ite
        · exact (hshort s1).mono (by omega)
        · refine Bounded.bind_sub (K₁ := fictionet_layer_link.Counted.Link.longest.cost)
            (Bounded.ite_same
              (fun _ =>
                Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ =>
                Bounded.bind_le (K₁ := 0) (K₂ := fictionet_layer_link.Counted.Link.longest.cost)
                  (Bounded.ite_same (fun _ => Bounded.lift _) (fun _ => Bounded.pure _))
                  (fun i5 => fictionet_layer_link.Counted.Link.longest.bounded
                    Effect.Places.placesMem s1 i5)
                  (by omega))
              (fun _ => Bounded.pure_le _ _)) ?_ (by omega)
          intro longest _ _
          refine Bounded.bind_sub
            (fictionet_proto_link.Counted.ethernet.decode_up_to.bounded below.bytes longest)
            ?_ (by omega)
          intro r _ _
          cases r with
          | Err _ => exact Bounded.pure_le _ _
          | Ok frame =>
            dsimp only
            refine Bounded.bind_sub (K₁ := fictionet_layer_link.Counted.on_a_vlan.cost)
              (by
                cases frame.tag with
                | none => exact Bounded.pure_le _ _
                | some control =>
                  exact Bounded.bind_le (K₁ := fictionet_layer_link.Counted.on_a_vlan.cost) (K₂ := 0)
                    (fictionet_layer_link.Counted.on_a_vlan.bounded control)
                    (fun _ => Bounded.ite_same (fun _ => Bounded.pure _) (fun _ => Bounded.pure _))
                    (by omega))
              ?_ (by omega)
            intro _ _ _
            bound_ite
            · exact Bounded.pure_le _ _
            · refine Bounded.bind_sub (fictionet_layer_link.Counted.cast_of.bounded frame.destination)
                ?_ (by omega)
              intro cast _ _
              cases cast <;> simp only [Counted.c_pure_bind_value]
              all_goals
                apply Bounded.bind_lift; intro _ _
                bound_ite
                · exact Bounded.pure_le _ _
                · cases frame.payload with
                  | Llc _ => exact Bounded.pure_le _ _
                  | Typed kind span =>
                    apply Bounded.bind_lift; intro s hs
                    have hslen : s.length ≤ below.bytes.length := by
                      have := Counted.len_index_range hs
                      omega
                    exact (hclient s1 frame.source kind _ s hslen).mono (by omega)

end RouterProofs.Work.Interface
