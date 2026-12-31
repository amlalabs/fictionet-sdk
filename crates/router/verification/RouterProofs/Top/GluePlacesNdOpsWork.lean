import RouterProofs.Top.GluePlacesNdWork

/-! # Router `RouterLink` ND timers, `wrap` (IPv6), and `want` (IPv6) work bounds

Provides tight concrete step bounds for `discovery::Link::timers` (`≤ 8300`),
`discovery::Link::prune_owed` (`≤ 8600`), `Link::wrap` on IPv6 (`≤ 2000`), and
`Link::want` on IPv6 (`≤ 10000`) on `RouterLink`, all guarded by `PlacesLinkInv`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

theorem places_dad_timer_work (self : PLink) (now : U64) (at_ : Usize) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.dad_timer Effect.Places.placesMem self now at_) 25 := by
  have hcost : 10 + fictionet_layer_link.Counted.nd.dad_done.cost ≤ 25 := by cost_norm; omega
  refine Bounded.mono ?_ hcost
  have owe := Work.Interface.places_owe_up_work
  unfold fictionet_layer_link.Counted.discovery.Link.dad_timer
  bound_done_split

theorem places_neighbour_timer_work (self : PLink) (now : U64) (row : nd.Neighbour6)
    (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.neighbour_timer Effect.Places.placesMem self now row) 820 := by
  have hel : fictionet_layer_link.Counted.elapsed.cost ≤ 4 := by cost_norm; omega
  have hnud : fictionet_layer_link.Counted.nd.nud_step.cost ≤ 8 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.neighbour_timer
  refine Bounded.bind_tick_sub ?_ (by omega)
  bound_ite
  · refine Bounded.bind_sub (places_nd_place_work self.nd row.address) (fun at_ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (places_nd_cache_len_work self.nd) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · refine (places_forget6_work self at_).mono ?_; omega
    · exact Bounded.pure_le _ _
  · cases row.entry.reach with
    | Stale => exact Bounded.pure_le _ _
    | Incomplete | Reachable | Delay | Probe =>
      refine Bounded.bind_sub (fictionet_layer_link.Counted.elapsed.bounded _ _ _) (fun _ _ _ => ?_) (by omega)
      bound_ite
      · refine Bounded.bind_sub (fictionet_layer_link.Counted.nd.nud_step.bounded _ _) (fun p _ _ => ?_) (by omega)
        rcases p with ⟨after1, acts⟩; dsimp only
        refine (places_apply6_work self now row.address after1 acts .No hinv).mono ?_; omega
      · exact Bounded.pure_le _ _

theorem places_unsendable6_work (self : PLink) (now : U64) (place : Usize) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.unsendable6 Effect.Places.placesMem self now place) 120 := by
  have hcost : 1 + (1 + (fictionet_layer_link.Counted.discovery.unsendable_wait.cost +
      ((1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) +
        ((fictionet_layer_link.Counted.discovery.unsendable_base.cost +
          (fictionet_layer_link.Counted.elapsed.cost + fictionet_layer_link.Counted.discovery.Link.ns_ready.cost)) +
          ((1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) +
            (fictionet_layer_link.Counted.discovery.Link.no_source_place.cost + 64)))))) ≤ 120 := by
    cost_norm; omega
  refine Bounded.mono ?_ hcost
  have src := Work.Interface.nd_assigned_source_places_work self.nd
  have tent := Work.Interface.places_has_tentative_work self.nd
  have forget := places_forget6_work
  unfold fictionet_layer_link.Counted.discovery.Link.unsendable6
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro _ _
  apply Bounded.bind_lift
  intro n _
  apply Bounded.bind (fictionet_layer_link.Counted.discovery.unsendable_wait.bounded self.nd.retrans_ms)
  intro wait
  apply Bounded.bind tent
  intro b
  apply Bounded.bind (K₁ := fictionet_layer_link.Counted.discovery.unsendable_base.cost +
      (fictionet_layer_link.Counted.elapsed.cost + fictionet_layer_link.Counted.discovery.Link.ns_ready.cost))
    (by
      cases b with
      | true =>
        simp only [↓reduceIte]
        apply Bounded.bind (fictionet_layer_link.Counted.discovery.unsendable_base.bounded n)
        intro i
        apply Bounded.bind (fictionet_layer_link.Counted.elapsed.bounded now i wait)
        intro b1
        rw [← Nat.add_zero fictionet_layer_link.Counted.discovery.Link.ns_ready.cost]
        apply Bounded.bind (fictionet_layer_link.Counted.discovery.Link.ns_ready.bounded Effect.Places.placesMem self n.ns_spaced_from now)
        intro b2
        exact Bounded.pure _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (fictionet_layer_link.Counted.discovery.Link.ns_ready.bounded Effect.Places.placesMem self n.ns_spaced_from now).mono (by omega))
  intro due
  cases n.want_ns <;> simp only [_root_.Counted.c_pure_bind_value]
  all_goals
    apply Bounded.bind src
    intro _
    bound_done_split

private theorem places_timers_loop0_inv_work (self : PLink) (now : U64) (at_ : Usize)
    (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.timers_loop0 Effect.Places.placesMem self now at_)
      ((8 - at_.val) * 27) :=
  Work.Interface.places_timers_loop0_work self now at_ hinv.own_len_le
    (fun l idx => places_dad_timer_work l now idx)
    (fun l idx l' c hown hrun => by
      have hn := (fictionet_layer_link.Counted.discovery.Link.dad_timer.erase
        Effect.Places.placesMem l now idx l').mpr ⟨c, hrun⟩
      unfold discovery.Link.dad_timer at hn
      obtain ⟨_, _, hn⟩ := Library.bind_ok_inv hn
      obtain ⟨_, _, hn⟩ := Library.bind_ok_inv hn
      obtain ⟨_, _, hn⟩ := Library.bind_ok_inv hn
      obtain ⟨v, _, hn⟩ := Library.bind_ok_inv hn
      cases v <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hn
      · obtain rfl := Library.ok_inj hn; exact hown
      · obtain rfl := Library.ok_inj hn; exact hown
      · obtain ⟨⟨_, _⟩, _, hn⟩ := Library.bind_ok_inv hn
        obtain ⟨⟨_, _⟩, _, hn⟩ := Library.bind_ok_inv hn
        obtain ⟨⟨_, _⟩, _, hn⟩ := Library.bind_ok_inv hn
        obtain ⟨⟨_, _⟩, _, hn⟩ := Library.bind_ok_inv hn
        obtain ⟨_, _, hn⟩ := Library.bind_ok_inv hn
        obtain ⟨⟨_, after⟩, hq, hn⟩ := Library.bind_ok_inv hn
        obtain rfl := Library.ok_inj hn
        have hnd := (LinkEffect.queue_up_keeps_parts Effect.Places.placesMem
          ((LinkEffect.owe_up_run Effect.Places.placesMem).mp hq)).nd
        rw [hnd]; exact hown)

private theorem places_timers_loop1_inv_work (self : PLink) (now : U64) (place : Usize)
    (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.timers_loop1 Effect.Places.placesMem self now place)
      (2 + (8 - place.val) * 944) := by
  generalize hk : 8 - place.val = k
  induction k using Nat.strong_induction_on generalizing self place with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop1]
    refine Bounded.bind_dep (K₁ := 2) (K₂ := (8 - place.val) * 944)
      (places_nd_cache_len_work self.nd) ?_
    intro cnt c hrun
    have hnat := (fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem
      self.nd cnt).mpr ⟨c, hrun⟩
    rw [Effect.Interface.places_cache_len_eq] at hnat
    obtain rfl := Library.ok_inj hnat
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next place 8#usize (by scalar_tac)
      have hrem : 8 - place.val = 1 + (8 - nxt.val) := by scalar_tac
      rw [hrem, Nat.add_mul, Nat.one_mul]
      have hbud : 944 + (8 - nxt.val) * 944 =
          1 + (1 + ((820 + 120) + (2 + (8 - nxt.val) * 944))) := by omega
      rw [hbud]
      apply Bounded.bind_tick
      apply Bounded.bind_storage
      intro _ _
      apply Bounded.bind_lift
      intro n _
      refine Bounded.bind_dep (K₁ := 820 + 120) ?_ ?_
      · bound_ite
        · cases n.want_ns with
          | Nothing =>
            simp only [_root_.Counted.c_pure_bind_value, Bool.true_and]
            refine Bounded.bind_dep (Bounded.ite_same
              (fun _ => places_neighbour_timer_work self now _ hinv)
              (fun _ => Bounded.pure_le self 820)) ?_
            intro s2 _ _
            exact places_unsendable6_work s2 now place
          | Multicast | Unicast =>
            simp only [_root_.Counted.c_pure_bind_value, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            refine (places_unsendable6_work self now place).mono ?_; omega
        · exact Bounded.pure_le _ _
      · intro s1 c1 h1
        have hs1inv : PlacesLinkInv s1 := by
          split at h1
          · obtain ⟨⟨_, _⟩, _, _, _, h1, _⟩ := _root_.Counted.run_bind_inv_explicit h1
            dsimp only at h1
            obtain ⟨s2, _, _, h2, h3, _⟩ := _root_.Counted.run_bind_inv_explicit h1
            have hs2inv : PlacesLinkInv s2 := by
              split at h2
              · exact (places_neighbour_timer_inv hinv
                  ((fictionet_layer_link.Counted.discovery.Link.neighbour_timer.erase
                    Effect.Places.placesMem self now _ s2).mpr ⟨_, h2⟩)).1
              · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h2; exact hinv
            exact (places_unsendable6_inv hs2inv
              ((fictionet_layer_link.Counted.discovery.Link.unsendable6.erase
                Effect.Places.placesMem s2 now place s1).mpr ⟨_, h3⟩)).1
          · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h1; exact hinv
        apply Bounded.bind_lift
        intro idx hidx
        rw [hnxt] at hidx; obtain rfl := Library.ok_inj hidx
        exact ih (8 - nxt.val) (by scalar_tac) s1 nxt hs1inv rfl
    · exact Bounded.pure_le _ _

theorem places_timers_inv_work (self : PLink) (now : U64) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.timers Effect.Places.placesMem self now) 8300 := by
  have hdue : Work.Interface.placesDueCost ≤ 270 := by
    unfold Work.Interface.placesDueCost; cost_norm; omega
  have hel : fictionet_layer_link.Counted.elapsed.cost ≤ 4 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.timers
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub
    ((places_timers_loop0_inv_work self now 0#usize hinv).mono (K' := 216) (by decide))
    (fun p0 c0 h0 => ?_) (by omega)
  have hp0 : PlacesLinkInv (LinkEffect.linkOfRow49 p0) := by
    have hn := (fictionet_layer_link.Counted.discovery.Link.timers_loop0.erase
      Effect.Places.placesMem self now 0#usize p0).mpr ⟨c0, h0⟩
    have hloop : ∀ (k : Nat) (l : PLink) (at_ : Usize) (res),
        l.nd.own_len.val - at_.val = k → PlacesLinkInv l →
        discovery.Link.timers_loop0 Effect.Places.placesMem l now at_ = ok res →
        PlacesLinkInv (LinkEffect.linkOfRow49 res) := by
      intro k; induction k with
      | zero =>
        intro l at_ res hk hl hr
        rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (by scalar_tac)] at hr
        obtain rfl := Library.ok_inj hr; exact placesLinkInv_copy hl
      | succ k ih =>
        intro l at_ res hk hl hr
        rw [discovery.Link.timers_loop0.eq_1, ite_eq_left (by scalar_tac)] at hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨l1, hl1, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hl1p : PlacesLinkInv l1 ∧ l1.nd.own_len = l.nd.own_len := by
          split at hl1
          · obtain ⟨h', _, ho'⟩ := places_dad_timer_inv hl hl1; exact ⟨h', ho'⟩
          · obtain rfl := Library.ok_inj hl1; exact ⟨hl, rfl⟩
        have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
        exact ih l1 at1 res (by rw [hl1p.2]; omega) hl1p.1 hr
    exact hloop self.nd.own_len.val self 0#usize p0 (by scalar_tac) hinv hn
  repeat (cases p0 with | mk _ p0 => ?_)
  dsimp only at hp0 ⊢
  refine Bounded.bind_sub
    ((places_timers_loop1_inv_work _ now 0#usize hp0).mono (K' := 7554) (by decide))
    (fun p1 _ _ => ?_) (by omega)
  repeat (cases p1 with | mk _ p1 => ?_)
  dsimp only
  refine Bounded.bind_sub
    ((Work.Interface.places_timers_loop2_work _ now 0#usize).mono (K' := 210) (by
      have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0]; omega))
    (fun p2 _ _ => ?_) (by omega)
  repeat (cases p2 with | mk _ p2 => ?_)
  dsimp only
  refine (Bounded.bind (Work.Interface.places_next_due_work _) fun _ => Bounded.pure _).mono ?_; omega

theorem places_prune_owed_inv_work (self : PLink) (now : U64) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.prune_owed Effect.Places.placesMem self now) 8600 := by
  unfold fictionet_layer_link.Counted.discovery.Link.prune_owed
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (K₁ := 8300) (Bounded.ite_same
    (fun _ => places_timers_inv_work self now hinv)
    (fun _ => Bounded.pure_le _ _)) (fun s1 c1 h1 => ?_) (by omega)
  have hs1inv : PlacesLinkInv s1 := by
    split at h1
    · exact (places_timers_inv hinv
        ((fictionet_layer_link.Counted.discovery.Link.timers.erase
          Effect.Places.placesMem self now s1).mpr ⟨c1, h1⟩)).1
    · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h1; exact hinv
  refine (places_expire_anycast_owed_work s1 now hs1inv.owed_len_le).mono ?_; omega

theorem places_sending6_work (self : PLink) (now : U64) (addr dst : U128)
    (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.sending6 Effect.Places.placesMem self now addr dst) 1700 := by
  have hdis : fictionet_layer_link.Counted.Link.ipv6_disabled.cost ≤ 4 := by cost_norm; omega
  have hmc : fictionet_layer_link.Counted.nd.is_multicast.cost ≤ 4 := by cost_norm; omega
  have hnud : fictionet_layer_link.Counted.nd.nud_step.cost ≤ 8 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.sending6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self)
    (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (fictionet_layer_link.Counted.nd.is_multicast.bounded addr)
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (fictionet_layer_link.Counted.nd.is_multicast.bounded dst)
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (K₁ := 26) (Bounded.ite_same
      (fun _ => Bounded.bind (K₂ := 0) (places_nd_set_dest_work self.nd dst addr) fun _ => Bounded.pure _)
      (fun _ => Bounded.pure_le _ _)) (fun s1 c1 h1 => ?_) (by omega)
    have hs1inv : PlacesLinkInv s1 := by
      split at h1
      · obtain ⟨n1, c1a, _, h1a, h1b, _⟩ := _root_.Counted.run_bind_inv_explicit h1
        obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h1b
        have hsd := (fictionet_layer_link.Counted.nd.Nd.set_dest.erase
          Effect.Places.placesMem self.nd dst addr n1).mpr ⟨c1a, h1a⟩
        unfold nd.Nd.set_dest at hsd
        obtain ⟨sl, hsl, hsd⟩ := Library.bind_ok_inv hsd
        change Array.Insts.CoreConvertAsRefSlice.as_ref self.nd.dests = ok sl at hsl
        rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
        split at hsd
        · obtain rfl := Library.ok_inj hsd; exact placesLinkInv_copy hinv
        · dsimp only at hsd
          split at hsd
          · obtain rfl := Library.ok_inj hsd; exact placesLinkInv_copy hinv
          · obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
            obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
            obtain ⟨⟨i, _⟩, hi, hsd⟩ := Library.bind_ok_inv hsd
            simp only [Std.uncurry_apply_pair] at hsd
            obtain ⟨⟨_, _⟩, _, hsd⟩ := Library.bind_ok_inv hsd
            simp only [Std.uncurry_apply_pair] at hsd
            obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
            obtain rfl := Library.ok_inj hsd
            have hdn : i.val < 8 := by
              split at hi
              · obtain ⟨i1, _, hi⟩ := Library.bind_ok_inv hi
                obtain ⟨i2, hrem, hi⟩ := Library.bind_ok_inv hi
                obtain ⟨rfl, _⟩ := Library.ok_pair_inj hi
                have hcap : Slice.len self.nd.dests.to_slice = 8#usize :=
                  UScalar.eq_of_val_eq (by
                    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.nd.dests.property])
                rw [hcap] at hrem
                obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
                  (Usize.rem_spec (x := i1) (y := 8#usize) (by decide))
                obtain rfl := Library.ok_inj (hrem.symm.trans hr)
                have h8 : (8#usize).val = 8 := rfl
                rw [hrv, h8]; exact Nat.mod_lt _ (by decide)
              · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hi; exact hinv.dest_next_lt
            exact { hinv with dest_next_lt := hdn }
      · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h1; exact hinv
    refine Bounded.bind_sub (places_nd_place_work s1.nd addr) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (places_nd_cache_len_work s1.nd) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
      apply Bounded.bind_lift; intro n _
      refine Bounded.bind_sub (by cases n.entry.reach <;> exact Bounded.pure_le _ 0)
        (fun p _ _ => ?_) (by omega)
      rcases p with ⟨_, _⟩; dsimp only
      refine Bounded.bind_sub (by cases n.want_ns <;> exact Bounded.pure_le _ 0)
        (fun p2 _ _ => ?_) (by omega)
      rcases p2 with ⟨_, _⟩; dsimp only
      refine Bounded.bind_sub (K₁ := 820) (Bounded.ite_same
        (fun _ => places_neighbour_timer_work s1 now _ hs1inv)
        (fun _ => Bounded.pure_le _ _)) (fun s2 c2 h2 => ?_) (by omega)
      have hs2inv : PlacesLinkInv s2 := by
        split at h2
        · exact (places_neighbour_timer_inv hs1inv
            ((fictionet_layer_link.Counted.discovery.Link.neighbour_timer.erase
              Effect.Places.placesMem s1 now _ s2).mpr ⟨c2, h2⟩)).1
        · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h2; exact hs1inv
      refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
      apply Bounded.bind_lift; intro n1 _
      refine Bounded.bind_sub (by cases n1.entry.reach <;> exact Bounded.pure_le _ 0)
        (fun p3 _ _ => ?_) (by omega)
      rcases p3 with ⟨_, _⟩; dsimp only
      bound_ite
      · refine Bounded.bind_sub (fictionet_layer_link.Counted.nd.nud_step.bounded _ _)
          (fun p4 _ _ => ?_) (by omega)
        rcases p4 with ⟨after1, acts⟩; dsimp only
        refine (places_apply6_work s2 now addr after1 acts .No hs2inv).mono ?_; omega
      · exact Bounded.pure_le _ _

/-- Tight IPv6 `Link::wrap` step bound on `RouterLink` (`≤ 2000`). -/
theorem places_wrap_v6_work (self : PLink) (now : U64)
    (nh : Array U8 16#usize) (bytes : U32) (out : Slice U8) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Effect.Places.placesMem self now { next_hop := .V6 nh, bytes, tos := 0#u8 } out) 2000 := by
  have hcost : Work.Interface.placesWrapCost 1700 ≤ 2000 := by
    unfold Work.Interface.placesWrapCost Work.Interface.placesDestinationForSendCost
      Work.Interface.placesDestinationSlotCost Work.Interface.placesLookupSlotCost
    cost_norm; omega
  refine Bounded.mono ?_ hcost
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
    Work.Interface.placesWrapCost
  apply Bounded.bind_tick
  cases self.medium with
  | Ip =>
    simp only [_root_.Counted.c_pure_bind_value, ↓reduceIte]
    exact Bounded.pure_le _ _
  | Ethernet =>
    simp only [_root_.Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
    have hmInv : PlacesLinkInv { self with medium := Medium.Ethernet } := placesLinkInv_copy hinv
    refine Bounded.bind_dep
      (Work.Interface.places_destination_for_send_work { self with medium := Medium.Ethernet }
        (.V6 nh) hmInv.neighbours_used_le hmInv.broadcasts_len_le) ?_
    rintro ⟨o, s1⟩ c1 h1
    dsimp only
    have hs1inv : PlacesLinkInv s1 := by
      have hn := (fictionet_layer_link.Counted.Link.destination_for_send.erase
        Effect.Places.placesMem { self with medium := Medium.Ethernet } (.V6 nh) (o, s1)).mpr ⟨c1, h1⟩
      rw [Effect.Interface.places_destination_for_send_frame hn]
      exact placesLinkInv_copy hmInv
    cases o with
    | none => exact Bounded.pure_le _ _
    | some to_ =>
      have hre : 1 + (fictionet_core.Counted.layer.call_time.cost +
          ((1 + (fictionet_layer_link.Counted.Link.advance.cost + (16 + 1700))) +
            (fictionet_layer_link.Counted.ether_type.cost + 18))) ≤
          1 + fictionet_core.Counted.layer.call_time.cost +
            (1 + fictionet_layer_link.Counted.Link.advance.cost + 16 + 1700) +
            fictionet_layer_link.Counted.ether_type.cost + 18 := by
        simp only [Nat.add_assoc, Nat.le_refl]
      refine Bounded.mono ?_ hre
      unfold fictionet_layer_link.Counted.Link.wrap_resolved
      apply Bounded.bind_tick
      cases s1.medium with
      | Ip =>
        simp only [_root_.Counted.c_pure_bind_value, ↓reduceIte]
        exact Bounded.pure_le _ _
      | Ethernet =>
        simp only [_root_.Counted.c_pure_bind_value, Bool.false_eq_true, ↓reduceIte]
        apply Bounded.bind (fictionet_core.Counted.layer.call_time.bounded now)
        intro t
        apply Bounded.bind_lift; intro hop _
        have hwrap6 : Bounded (fictionet_layer_link.Counted.Link.wrapping6 Effect.Places.placesMem
            { s1 with medium := Medium.Ethernet } t hop out)
            (1 + (fictionet_layer_link.Counted.Link.advance.cost + (16 + 1700))) := by
          unfold fictionet_layer_link.Counted.Link.wrapping6
          apply Bounded.bind_tick
          refine Bounded.bind_dep
            (fictionet_layer_link.Counted.Link.advance.bounded Effect.Places.placesMem _ t) ?_
          intro s2 c2 h2
          have hs2inv : PlacesLinkInv s2 :=
            Effect.Interface.places_advance_inv (placesLinkInv_copy hs1inv)
              ((fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem _ t s2).mpr ⟨c2, h2⟩)
          apply Bounded.bind
            ((Work.Interface.places_wrapping6_loop_work out 0#u128 0#usize).mono (K' := 16) (by decide))
          intro dst
          exact places_sending6_work s2 s2.now hop dst hs2inv
        apply Bounded.bind hwrap6
        intro s2
        apply Bounded.bind (fictionet_layer_link.Counted.ether_type.bounded _)
        intro kind
        exact Bounded.bind (K₂ := 0) (Work.Interface.places_write_header_work out to_ s2.address kind)
          fun _ => Bounded.pure _

theorem places_resolve6_now_work (self : PLink) (now : U64) (addr : U128)
    (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.resolve6_now Effect.Places.placesMem self now addr) 1300 := by
  have hmc : fictionet_layer_link.Counted.nd.is_multicast.cost ≤ 4 := by cost_norm; omega
  have hown : 1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8) ≤ 16 := by cost_norm; omega
  have hnud : fictionet_layer_link.Counted.nd.nud_step.cost ≤ 8 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.resolve6_now
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.nd.is_multicast.bounded addr) (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (places_nd_place_work self.nd addr) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_sub (places_nd_cache_len_work self.nd) (fun _ _ _ => ?_) (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · apply Bounded.bind_lift; intro a _
      refine Bounded.bind_sub (places_owes_failure_work self (.V6 a) hinv.owed_up_len_le)
        (fun _ _ _ => ?_) (by omega)
      bound_ite
      · exact Bounded.pure_le _ _
      · refine Bounded.bind_sub ((Work.Interface.nd_assigned_source_places_work self.nd).mono hown)
          (fun _ _ _ => ?_) (by omega)
        bound_ite
        · exact Bounded.pure_le _ _
        · refine Bounded.bind_sub (places_has_resolution_credit_work self true)
            (fun _ _ _ => ?_) (by omega)
          bound_ite
          · refine Bounded.bind_sub (places_claim_of_work self addr nd.Solicit.Multicast)
              (fun claim _ _ => ?_) (by omega)
            refine Bounded.bind_sub (places_nd_victim_work self.nd claim) (fun _ _ _ => ?_) (by omega)
            bound_ite
            · exact Bounded.pure_le _ _
            · refine Bounded.bind_sub (places_nd_is_router_work self.nd addr) (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same
                (fun _ => Bounded.pure_le _ 0) (fun _ => Bounded.pure_le _ 0)) (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (fictionet_layer_link.Counted.nd.nud_step.bounded none _)
                (fun p _ _ => ?_) (by omega)
              rcases p with ⟨after1, acts⟩; dsimp only
              refine (places_apply6_work self now addr after1 acts .No hinv).mono ?_; omega
          · exact Bounded.pure_le _ _

theorem places_resolve6_work (self : PLink) (now : U64) (addr : U128)
    (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.discovery.Link.resolve6 Effect.Places.placesMem self now addr) 9650 := by
  have hdis : fictionet_layer_link.Counted.Link.ipv6_disabled.cost ≤ 4 := by cost_norm; omega
  have hmc : fictionet_layer_link.Counted.nd.is_multicast.cost ≤ 4 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.resolve6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self)
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (fictionet_layer_link.Counted.nd.is_multicast.bounded addr) (fun _ _ _ => ?_) (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (K₁ := 8300) (Bounded.ite_same
      (fun _ => places_timers_inv_work self now hinv)
      (fun _ => Bounded.pure_le _ _)) (fun s1 c1 h1 => ?_) (by omega)
    have hs1inv : PlacesLinkInv s1 := by
      split at h1
      · exact (places_timers_inv hinv
          ((fictionet_layer_link.Counted.discovery.Link.timers.erase
            Effect.Places.placesMem self now s1).mpr ⟨c1, h1⟩)).1
      · obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h1; exact hinv
    refine (places_resolve6_now_work s1 now addr hs1inv).mono ?_; omega

/-- Tight IPv6 `Link::want` step bound on `RouterLink` (`≤ 10000`). -/
theorem places_want_v6_work (self : PLink) (now : U64)
    (nh : Array U8 16#usize) (bytes : U32) (hinv : PlacesLinkInv self) :
    Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Effect.Places.placesMem self now { next_hop := .V6 nh, bytes, tos := 0#u8 }) 10000 := by
  have hadv : fictionet_layer_link.Counted.Link.advance.cost ≤ 12 := by cost_norm; omega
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
    refine (places_resolve6_work s1 s1.now i hs1inv).mono ?_; omega

end RouterProofs.Top
