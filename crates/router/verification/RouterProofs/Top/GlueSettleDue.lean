import RouterProofs.Top.GlueSettleInv

/-! # ND6 `next_due` bounds and `due` soundness for `RouterLink` links

Proves:
1. `places_next_due_le_dad_and_ns`: `discovery::Link::next_due` produces a `due`
   value satisfying both `due_le_dad` and `due_le_ns`.
2. `places_due_sound_of_le_now`: under `PlacesLinkInv` and `ExtraSettleInv`,
   any `t` with `s.now ≤ t` and `t < s.due` has no ready DAD, NS, or RS frame. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `next_due` lower-bound properties (`due_le_dad` and `due_le_ns`) -/

private theorem places_next_due_loop0_le (owned : Slice nd.Own) :
    ∀ (k : Nat) (due res : U64) (at_ : Usize),
      owned.length - at_.val = k → at_.val ≤ owned.length →
      discovery.Link.next_due_loop0 due owned at_ = ok res →
      res.val ≤ due.val ∧
      ∀ j, at_.val ≤ j → j < owned.length → ∀ o, owned.val[j]? = some o →
        o.state = .Tentative → res.val ≤ o.deadline.val := by
  intro k; induction k with
  | zero =>
    intro due res at_ _ _ hrun
    rw [discovery.Link.next_due_loop0.eq_1, ite_eq_right (by scalar_tac)] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨Nat.le_refl _, fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro due res at_ _ _ hrun
    rw [discovery.Link.next_due_loop0.eq_1, ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨own, hown, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨own', hown', hown'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
    obtain rfl := Library.ok_inj (hown.symm.trans hown')
    have hown_get : owned.val[at_.val]? = some own := by
      rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some hown'v.symm
    obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨due1, hdue1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    have hd1 : due1.val ≤ due.val ∧ (own.state = .Tentative → due1.val ≤ own.deadline.val) := by
      cases hs : own.state <;> rw [hs] at hb <;> obtain rfl := Library.ok_inj hb
      · by_cases hlt : own.deadline < due
        · rw [ite_eq_left (by simp [hlt])] at hdue1; obtain rfl := Library.ok_inj hdue1
          exact ⟨by scalar_tac, fun _ => Nat.le_refl _⟩
        · rw [ite_eq_right (by simp [hlt])] at hdue1; obtain rfl := Library.ok_inj hdue1
          exact ⟨Nat.le_refl _, fun _ => by scalar_tac⟩
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hdue1
        obtain rfl := Library.ok_inj hdue1; exact ⟨Nat.le_refl _, fun h => nomatch h⟩
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hdue1
        obtain rfl := Library.ok_inj hdue1; exact ⟨Nat.le_refl _, fun h => nomatch h⟩
    obtain ⟨hres_le, hrest⟩ := ih due1 res at1 (by omega) (by omega) hrun
    refine ⟨Nat.le_trans hres_le hd1.1, fun j hj1 hj2 o hget hst => ?_⟩
    by_cases hja : j = at_.val
    · subst hja; rw [hown_get] at hget; obtain rfl := Option.some.inj hget
      exact Nat.le_trans hres_le (hd1.2 hst)
    · exact hrest j (by omega) hj2 o hget hst

private theorem places_next_due_loop1_le (s : PLink) :
    ∀ (k : Nat) (due res : U64) (place : Usize),
      8 - place.val = k → place.val ≤ 8 →
      discovery.Link.next_due_loop1 Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
        s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity
        s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
        s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms
        s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits
        s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation
        s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up
        s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred
        s.last_deferral s.prior_deferral due s.nd.cache.to_slice place = ok res →
      res.val ≤ due.val ∧
      (∀ j, place.val ≤ j → j < 8 → ∀ n, s.nd.cache.val[j]? = some n →
        n.address ≠ 0#u128 → res.val ≤ n.deadline.val) ∧
      ((∃ src, nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok src ∧
        (src ≠ 0#u128 ∨ nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok false)) →
        ∀ j, place.val ≤ j → j < 8 → ∀ n, s.nd.cache.val[j]? = some n →
          n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
          (n.ns_spaced_from = .Never → res.val = 0) ∧
          (∀ f, n.ns_spaced_from = .At f →
            res.val ≤ min (f.val + s.nd.retrans_ms.val) (U64.max - 1))) ∧
      (nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 →
        nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true →
        ∀ j, place.val ≤ j → j < 8 → ∀ n, s.nd.cache.val[j]? = some n →
          n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
          res.val ≤ LinkLayerState.activeAt (LinkLayerState.unsendableTentativeAt s.nd.retrans_ms.val n)) := by
  have hclen : (Slice.len s.nd.cache.to_slice).val = 8 := by
    rw [Slice.len_val]; simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  intro k; induction k with
  | zero =>
    intro due res place _ _ hrun
    rw [discovery.Link.next_due_loop1.eq_1, ite_eq_right (by scalar_tac)] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨Nat.le_refl _, fun j hj1 hj2 => by omega, fun _ j hj1 hj2 => by omega, fun _ _ j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro due res place _ _ hrun
    rw [discovery.Link.next_due_loop1.eq_1, ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
    have hlen8 : place.val < s.nd.cache.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; omega
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place hlen8)
    obtain rfl := Library.ok_inj (hn.symm.trans hn')
    have hnget : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; scalar_tac)]
      simpa [Array.val_to_slice] using congrArg some hn'v.symm
    obtain ⟨due1, hdue1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨pl1, hpl1, hrun⟩ := Library.bind_ok_inv hrun
    have hpl1v := Library.add_val hpl1; have hone : (1#usize).val = 1 := rfl
    have hd1 : due1.val ≤ due.val ∧
        (n.address ≠ 0#u128 → due1.val ≤ n.deadline.val) ∧
        ((∃ src, nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok src ∧
          (src ≠ 0#u128 ∨ nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok false)) →
          n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
          (n.ns_spaced_from = .Never → due1.val = 0) ∧
          (∀ f, n.ns_spaced_from = .At f →
            due1.val ≤ min (f.val + s.nd.retrans_ms.val) (U64.max - 1))) ∧
        (nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 →
          nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true →
          n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
          due1.val ≤ LinkLayerState.activeAt (LinkLayerState.unsendableTentativeAt s.nd.retrans_ms.val n)) := by
      by_cases hne : n.address ≠ 0#u128
      · rw [ite_eq_left (bne_iff_ne.mpr hne)] at hdue1
        obtain ⟨due2, hdue2, hdue1⟩ := Library.bind_ok_inv hdue1
        have hd2 : due2.val ≤ due.val ∧ due2.val ≤ n.deadline.val := by
          by_cases hlt : n.deadline < due
          · rw [ite_eq_left hlt] at hdue2; obtain rfl := Library.ok_inj hdue2
            exact ⟨by scalar_tac, Nat.le_refl _⟩
          · rw [ite_eq_right hlt] at hdue2; obtain rfl := Library.ok_inj hdue2
            exact ⟨Nat.le_refl _, by scalar_tac⟩
        obtain ⟨⟨s2, b⟩, hsb, hdue1⟩ := Library.bind_ok_inv hdue1
        simp only [Std.uncurry_apply_pair] at hdue1
        cases hw : n.want_ns with
        | Nothing =>
          rw [hw] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
          simp only [↓reduceIte] at hdue1; obtain rfl := Library.ok_inj hdue1
          exact ⟨hd2.1, fun _ => hd2.2, fun _ _ hwn => absurd rfl hwn, fun _ _ _ hwn => absurd rfl hwn⟩
        | Multicast | Unicast =>
          rw [hw] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
          simp only [Bool.false_eq_true, ↓reduceIte] at hdue1
          obtain ⟨ready, hready, hdue1⟩ := Library.bind_ok_inv hdue1
          have hd1_le : due1.val ≤ due2.val ∧ due1.val ≤ ready.val := by
            by_cases hlt : ready < due2
            · rw [ite_eq_left hlt] at hdue1; obtain rfl := Library.ok_inj hdue1
              exact ⟨by scalar_tac, Nat.le_refl _⟩
            · rw [ite_eq_right hlt] at hdue1; obtain rfl := Library.ok_inj hdue1
              exact ⟨Nat.le_refl _, by scalar_tac⟩
          have hsame : { n with want_ns := n.want_ns } = n := rfl
          rw [← hw, hsame] at hready
          refine ⟨Nat.le_trans hd1_le.1 hd2.1, fun _ => Nat.le_trans hd1_le.1 hd2.2,
            fun ⟨src, hsrc, hsrc_or⟩ _ _ => ?_, fun hasrc htent _ _ => ?_⟩
          · unfold discovery.Link.ns_due at hready
            rw [hsrc, Std.bind_ok] at hready
            obtain ⟨htent, htent_eq, hready⟩ := Library.bind_ok_inv hready
            have hwait_f : ¬ (decide (src = 0#u128) && htent) = true := by
              rcases hsrc_or with hne0 | htf
              · simp [hne0]
              · obtain rfl := Library.ok_inj (htent_eq.symm.trans htf); simp
            rw [ite_eq_right hwait_f] at hready
            obtain ⟨r0, hr0, hact⟩ := Library.bind_ok_inv hready
            unfold discovery.Link.ns_ready_at at hr0
            obtain ⟨r0', hr0', hr0'v⟩ := LinkLayerState.when_ready_at_spec n.ns_spaced_from s.nd.retrans_ms
            obtain rfl := Library.ok_inj (hr0.symm.trans hr0')
            have hact_v := places_active_at_val hact
            refine ⟨fun hnev => ?_, fun f hf => ?_⟩
            · rw [hnev] at hr0'v; dsimp only at hr0'v; omega
            · rw [hf] at hr0'v; dsimp only at hr0'v; omega
          · unfold discovery.Link.ns_due at hready
            rw [hasrc, Std.bind_ok, htent, Std.bind_ok] at hready
            simp only [decide_true, Bool.and_self, ↓reduceIte] at hready
            obtain ⟨r0, hr0, hact⟩ := Library.bind_ok_inv hready
            obtain ⟨r0', hr0', hr0'v⟩ := places_unsendable_tentative_at_spec s n
            obtain rfl := Library.ok_inj (hr0.symm.trans hr0')
            have hact_v := places_active_at_val hact
            unfold LinkLayerState.activeAt; omega
      · have h0 : n.address = 0#u128 := Classical.not_not.mp hne
        simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdue1
        obtain rfl := Library.ok_inj hdue1
        exact ⟨Nat.le_refl _, fun hne' => absurd h0 hne', fun _ hne' => absurd h0 hne', fun _ _ hne' => absurd h0 hne'⟩
    obtain ⟨hres_le, hcache_rest, hrest, hrest_t⟩ := ih due1 res pl1 (by omega) (by omega) hrun
    refine ⟨Nat.le_trans hres_le hd1.1, fun j hj1 hj2 row hget hne => ?_,
      fun hsrc j hj1 hj2 row hget hne hw => ?_, fun hasrc htent j hj1 hj2 row hget hne hw => ?_⟩
    · by_cases hjp : j = place.val
      · subst hjp; rw [hnget] at hget; obtain rfl := Option.some.inj hget
        exact Nat.le_trans hres_le (hd1.2.1 hne)
      · exact hcache_rest j (by omega) hj2 row hget hne
    · by_cases hjp : j = place.val
      · subst hjp; rw [hnget] at hget; obtain rfl := Option.some.inj hget
        obtain ⟨hnev, hat⟩ := hd1.2.2.1 hsrc hne hw
        exact ⟨fun hn => Nat.eq_zero_of_le_zero (Nat.le_trans hres_le (by rw [hnev hn])),
          fun f hf => Nat.le_trans hres_le (hat f hf)⟩
      · exact hrest hsrc j (by omega) hj2 row hget hne hw
    · by_cases hjp : j = place.val
      · subst hjp; rw [hnget] at hget; obtain rfl := Option.some.inj hget
        exact Nat.le_trans hres_le (hd1.2.2.2 hasrc htent hne hw)
      · exact hrest_t hasrc htent j (by omega) hj2 row hget hne hw

private theorem places_next_due_loop2_le (routers : Slice nd.Router6) :
    ∀ (k : Nat) (due res : U64) (r : Usize),
      routers.length - r.val = k → r.val ≤ routers.length →
      discovery.Link.next_due_loop2 due routers r = ok res → res.val ≤ due.val := by
  intro k; induction k with
  | zero =>
    intro due res r _ _ hrun
    rw [discovery.Link.next_due_loop2.eq_1, ite_eq_right (by scalar_tac)] at hrun
    obtain rfl := Library.ok_inj hrun; exact Nat.le_refl _
  | succ k ih =>
    intro due res r _ _ hrun
    rw [discovery.Link.next_due_loop2.eq_1, ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨due1, hdue1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨r1, hr1, hrun⟩ := Library.bind_ok_inv hrun
    have hr1v := Library.add_val hr1; have hone : (1#usize).val = 1 := rfl
    have hd1 : due1.val ≤ due.val := by
      split at hdue1
      · rename_i hcond; obtain rfl := Library.ok_inj hdue1
        have hlt := (Bool.and_eq_true _ _ |>.mp hcond).2
        simp only [decide_eq_true_eq] at hlt; scalar_tac
      · obtain rfl := Library.ok_inj hdue1; exact Nat.le_refl _
    exact Nat.le_trans (ih due1 res r1 (by omega) (by omega) hrun) hd1

/-- `discovery::Link::next_due` produces a `due` value satisfying `due_le_dad`, `due_le_cache`, and `due_le_ns`. -/
theorem places_next_due_le_dad_and_ns {s : PLink} {d : U64}
    (hlen : s.nd.own_len.val ≤ 8)
    (h : discovery.Link.next_due Effect.Places.placesMem s = ok d) :
    (∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o → o.state = .Tentative →
      d.val ≤ o.deadline.val) ∧
    (∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 → d.val ≤ n.deadline.val) ∧
    ((∃ src, nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok src ∧
      (src ≠ 0#u128 ∨ nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok false)) →
      ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
        n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
        (n.ns_spaced_from = .Never → d.val = 0) ∧
        (∀ f, n.ns_spaced_from = .At f →
          d.val ≤ min (f.val + s.nd.retrans_ms.val) (U64.max - 1))) ∧
    (nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 →
      nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true →
      ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
        n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
        d.val ≤ LinkLayerState.activeAt (LinkLayerState.unsendableTentativeAt s.nd.retrans_ms.val n)) := by
  unfold discovery.Link.next_due at h
  obtain ⟨owned, howned, h⟩ := Library.bind_ok_inv h
  obtain ⟨hown_len, hown_get⟩ := places_nd_owned_spec hlen howned
  obtain ⟨due0, hdue0, h⟩ := Library.bind_ok_inv h
  obtain ⟨cache, hcache, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok cache at hcache
  rw [LinkLayerState.array_as_ref_eq] at hcache; obtain rfl := Library.ok_inj hcache
  obtain ⟨due1, hdue1, h⟩ := Library.bind_ok_inv h
  obtain ⟨routers, hrouters, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok routers at hrouters
  rw [LinkLayerState.array_as_ref_eq] at hrouters; obtain rfl := Library.ok_inj hrouters
  obtain ⟨_, hdad0⟩ := places_next_due_loop0_le owned owned.length s.nd.solicit_at due0 0#usize
    (by scalar_tac) (by scalar_tac) hdue0
  obtain ⟨hd1_le, hcache1, hns1, hns1_t⟩ := places_next_due_loop1_le s 8 due0 due1 0#usize rfl (by decide) hdue1
  have hrlen : s.nd.routers.to_slice.length = 2 := by
    simp [Slice.length, Array.val_to_slice, s.nd.routers.property]
  have hd2_le := places_next_due_loop2_le s.nd.routers.to_slice 2 due1 d 0#usize
    (by rw [hrlen]; rfl) (by scalar_tac) h
  refine ⟨fun j hj o hget hst => ?_, fun j hj n hget hne => ?_, fun hsrc j hj n hget hne hw => ?_,
    fun hasrc htent j hj n hget hne hw => ?_⟩
  · have hget' : owned.val[j]? = some o := by rw [hown_get j hj]; exact hget
    exact Nat.le_trans hd2_le (Nat.le_trans hd1_le (hdad0 j (Nat.zero_le _) (by omega) o hget' hst))
  · exact Nat.le_trans hd2_le (hcache1 j (Nat.zero_le _) hj n hget hne)
  · obtain ⟨hnev, hat⟩ := hns1 hsrc j (Nat.zero_le _) hj n hget hne hw
    exact ⟨fun hn => Nat.eq_zero_of_le_zero (Nat.le_trans hd2_le (by rw [hnev hn])),
      fun f hf => Nat.le_trans hd2_le (hat f hf)⟩
  · exact Nat.le_trans hd2_le (hns1_t hasrc htent j (Nat.zero_le _) hj n hget hne hw)

/-- Under `ExtraSettleInv`, `ms < s.due` implies `NdTimersQuiet ms s`. -/
theorem ndTimersQuiet_of_lt_due {ms : Nat} {s : PLink}
    (hextra : ExtraSettleInv s) (hlt : ms < s.due.val) :
    NdTimersQuiet ms s where
  dad_quiet j hj o hget hst := Or.inl (Nat.lt_of_lt_of_le hlt (hextra.due_le_dad j hj o hget hst))
  cache_deadline_gt j hj n hget hne := Nat.lt_of_lt_of_le hlt (hextra.due_le_cache j hj n hget hne)
  cache_unsendable_quiet now hnow j hj n hget hne hw hasrc htent := by
    obtain ⟨hnev, hat⟩ := hextra.due_le_ns ⟨0#u128, hasrc, Or.inr htent⟩ j hj n hget hne hw
    unfold discovery.Link.ns_ready
    rw [LinkLayerState.when_elapsed_spec]
    cases hsp : n.ns_spaced_from with
    | Never => exact absurd (hnev hsp) (by omega)
    | At f =>
      have hle := hat f hsp
      have hnot : ¬ (f.val + s.nd.retrans_ms.val ≤ now.val) := by omega
      simp [hnot]
  cache_unsendable_tentative_quiet now hnow j hj n hget hne hw hasrc htent := by
    have hle := hextra.due_le_ns_tentative hasrc htent j hj n hget hne hw
    unfold LinkLayerState.activeAt LinkLayerState.unsendableTentativeAt at hle
    by_cases hbase : ms < LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal s.nd.retrans_ms.val
    · exact Or.inr hbase
    · left
      unfold discovery.Link.ns_ready
      rw [LinkLayerState.when_elapsed_spec]
      cases hsp : n.ns_spaced_from with
      | Never => simp [hsp, LinkLayerState.whenReady] at hle; omega
      | At f =>
        simp only [hsp, LinkLayerState.whenReady] at hle ⊢
        have hnot : ¬ (f.val + s.nd.retrans_ms.val ≤ now.val) := by omega
        simp [hnot]

/-! ## 2. `due` soundness for `s.now ≤ t < s.due` -/

/-- Under `PlacesLinkInv` and `ExtraSettleInv`, any `t` with `s.now ≤ t` and `t < s.due`
has no ready DAD, NS, or RS frame. -/
theorem places_due_sound_of_le_now {s : PLink} {t : U64}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (hge : s.now ≤ t) (hlt : t < s.due) :
    discovery.Link.ready_dad Effect.Places.placesMem s t = ok s.nd.own_len ∧
    discovery.Link.ready_ns Effect.Places.placesMem s t = ok 8#usize ∧
    discovery.Link.ready_rs Effect.Places.placesMem s t = ok false := by
  have hnow_le : s.now.val ≤ t.val := hge
  have ht_lt : t.val < s.due.val := hlt
  refine ⟨?_, ?_, places_ready_rs_false hextra⟩
  · have howned : ∃ owned, nd.Nd.owned Effect.Places.placesMem s.nd = ok owned := by
      unfold nd.Nd.owned
      change ∃ sl, (do
        let a ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) a
          { «end» := s.nd.own_len }) = ok sl
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
      have hb : s.nd.own_len.val ≤ s.nd.own.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, s.nd.own.property]; exact hinv.own_len_le
      rw [ite_eq_left hb]; exact ⟨_, rfl⟩
    obtain ⟨owned, howned⟩ := howned
    obtain ⟨hown_len, hown_get⟩ := places_nd_owned_spec hinv.own_len_le howned
    unfold discovery.Link.ready_dad
    simp only [lift, Std.bind_ok, howned]
    have hloop : ∀ (k : Nat) (at_ : Usize),
        owned.length - at_.val = k → at_.val ≤ owned.length →
        discovery.Link.ready_dad_loop t (core.convert.num.FromU32U8.from s.nd.dad_transmits)
          s.nd.retrans_ms owned at_ = ok (Slice.len owned) := by
      intro k; induction k with
      | zero =>
        intro at_ _ _
        rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)]
      | succ k ih =>
        intro at_ _ _
        have hlt_at : at_ < Slice.len owned := by scalar_tac
        obtain ⟨own, hown, hownv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
        have hget : s.nd.own.val[at_.val]? = some own := by
          have hg : owned.val[at_.val]? = some own := by
            rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some hownv.symm
          rw [hown_get at_.val (by omega)] at hg; exact hg
        obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left hlt_at, hown, Std.bind_ok,
          LinkLayerState.elapsed_spec, LinkLayerState.when_elapsed_spec, Std.bind_ok, Std.bind_ok]
        cases hst : own.state with
        | Tentative =>
          have hdl_ge := hextra.due_le_dad at_.val (by omega) own hget hst
          obtain ⟨_, _, hdl_eq⟩ := hextra.own_dad_inv at_.val (by omega) own hget hst
          have hnot_el : (decide (own.dad.sent = 0#u32) || decide (own.last.val + s.nd.retrans_ms.val ≤ t.val)) = false := by
            by_cases hz : own.dad.sent = 0#u32
            · have hz_le := hextra.own_dad_zero_deadline at_.val (by omega) own hget hst hz; omega
            · have hpos : 0 < own.dad.sent.val := by
                have : own.dad.sent.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq h0); omega
              have heq := hdl_eq hpos
              have hne : ¬ (own.last.val + s.nd.retrans_ms.val ≤ t.val) := by omega
              simp [hz, hne]
          simp only [Std.bind_ok, hnot_el, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hat1]
          exact ih at1 (by scalar_tac) (by scalar_tac)
        | Assigned =>
          simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
          exact ih at1 (by scalar_tac) (by scalar_tac)
        | Duplicate =>
          simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
          exact ih at1 (by scalar_tac) (by scalar_tac)
    rw [hloop owned.length 0#usize (by scalar_tac) (by scalar_tac)]
    exact congrArg ok (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hown_len))
  · have hasrc : ∃ src, nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok src := by
      have howned : ∃ owned, nd.Nd.owned Effect.Places.placesMem s.nd = ok owned := by
        unfold nd.Nd.owned
        change ∃ sl, (do
          let a ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) a
            { «end» := s.nd.own_len }) = ok sl
        rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
        have hb : s.nd.own_len.val ≤ s.nd.own.to_slice.length := by
          simp [Slice.length, Array.val_to_slice, s.nd.own.property]; exact hinv.own_len_le
        rw [ite_eq_left hb]; exact ⟨_, rfl⟩
      obtain ⟨owned, howned⟩ := howned
      obtain ⟨hown_len, _⟩ := places_nd_owned_spec hinv.own_len_le howned
      unfold nd.Nd.assigned_source; rw [howned, Std.bind_ok]
      have hlp : ∀ (k : Nat) (at_ : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
          ∃ src, nd.Nd.assigned_source_loop owned at_ = ok src := by
        intro k; induction k with
        | zero =>
          intro at_ _ _
          rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by scalar_tac)]; exact ⟨0#u128, rfl⟩
        | succ k ih =>
          intro at_ _ _
          obtain ⟨o, ho, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
          obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
          rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by scalar_tac), ho, Std.bind_ok]
          cases o.state with
          | Assigned =>
            cases o.anycast with
            | false => exact ⟨o.address, by simp only [Std.bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]⟩
            | true =>
              simp only [Std.bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hat1]
              exact ih at1 (by scalar_tac) (by scalar_tac)
          | Tentative | Duplicate =>
            simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
            exact ih at1 (by scalar_tac) (by scalar_tac)
      exact hlp owned.length 0#usize (by scalar_tac) (by scalar_tac)
    obtain ⟨src, hsrc⟩ := hasrc
    unfold discovery.Link.ready_ns
    rw [Effect.Interface.places_cache_len_eq, Std.bind_ok, hsrc, Std.bind_ok]
    by_cases h0 : src = 0#u128
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]
      change (do
        let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
        discovery.Link.ready_ns_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
          s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity
          s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
          s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms
          s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits
          s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation
          s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
          s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up
          s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred
          s.last_deferral s.prior_deferral t 8#usize cache 0#usize) = ok 8#usize
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
      have hloop : ∀ (k : Nat) (place : Usize), 8 - place.val = k → place.val ≤ 8 →
          discovery.Link.ready_ns_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
            s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity
            s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
            s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms
            s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits
            s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation
            s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
            s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up
            s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred
            s.last_deferral s.prior_deferral t 8#usize s.nd.cache.to_slice place = ok 8#usize := by
        intro k; induction k with
        | zero =>
          intro place _ _
          rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_right (by scalar_tac)]
        | succ k ih =>
          intro place _ _
          have hlen8 : place.val < s.nd.cache.to_slice.length := by
            simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; omega
          obtain ⟨row, hrow, hrowv⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.nd.cache.to_slice place hlen8)
          have hget : s.nd.cache.val[place.val]? = some row := by
            rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; scalar_tac)]
            simpa [Array.val_to_slice] using congrArg some hrowv.symm
          obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
          rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left (by scalar_tac), hrow, Std.bind_ok]
          unfold discovery.Link.ns_ready
          rw [LinkLayerState.when_elapsed_spec]
          by_cases hne : row.address ≠ 0#u128
          · cases hw : row.want_ns with
            | Nothing =>
              simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, hpl1, Std.bind_ok]
              exact ih pl1 (by scalar_tac) (by scalar_tac)
            | Multicast | Unicast =>
              obtain ⟨hnev, hat⟩ := hextra.due_le_ns ⟨src, hsrc, Or.inl h0⟩ place.val (by omega) row hget hne
                (by rw [hw]; simp)
              cases hsp : row.ns_spaced_from with
              | Never =>
                have hz := hnev hsp; omega
              | At f =>
                have hle_f := hat f hsp
                have hnot_el : ¬ (f.val + s.nd.retrans_ms.val ≤ t.val) := by omega
                simp only [Std.bind_ok, hnot_el, decide_false, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, hpl1]
                exact ih pl1 (by scalar_tac) (by scalar_tac)
          · have hz : row.address = 0#u128 := Classical.not_not.mp hne
            cases row.want_ns <;>
              simp only [hz, bne_self_eq_false, Std.bind_ok, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, hpl1] <;>
              exact ih pl1 (by scalar_tac) (by scalar_tac)
      exact hloop 8 0#usize rfl (by decide)

end RouterProofs.Top
