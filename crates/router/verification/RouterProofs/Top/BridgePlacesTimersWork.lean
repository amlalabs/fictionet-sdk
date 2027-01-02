import RouterProofs.Top.BridgePlacesTimersNd
import FictionetLayerLinkCounted.discovery_Link_timers_loop0
import FictionetLayerLinkCounted.Link_pull_owed
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple_pull

/-! # Router `RouterLink` `timers`, `fail_due_arp`, and `Link::pull` amortized steps

Composes the leaf timer bounds from `Top/BridgePlacesTimersNd` into full
amortized work, invariant, notice-supply, and send-own monotonicity theorems
for `discovery::Link::timers`, `Link::fail_due_arp`, and `Link::pull`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem places_timers_loop0_step (t : U64) :
    ∀ (k : Nat) (at_ : Usize) (s : PLink) (tup) (c : Nat),
      8 - at_.val = k → at_.val ≤ 8 → Effect.Interface.PlacesLinkInv s → PlacesPollWorkExtra s →
      (fictionet_layer_link.Counted.discovery.Link.timers_loop0
        Effect.Places.placesMem s t at_).run = ok (tup, c) →
      ∃ s' : PLink,
        tup = (s'.medium, s'.receive_limit, s'.device_mtu, s'.address,
          s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity,
          s'.broadcasts_len, s'.neighbours, s'.neighbours_used, s'.neighbour_hint,
          s'.keep_ms, s'.unreachable_ms, s'.nd.own, s'.nd.own_len, s'.nd.cache,
          s'.nd.routers, s'.nd.base_reachable_ms, s'.nd.reachable_ms, s'.nd.retrans_ms,
          s'.nd.cur_hop_limit, s'.nd.link_mtu, s'.nd.dad_transmits, s'.nd.solicitations,
          s'.nd.solicit_at, s'.nd.random, s'.nd.nonces, s'.nd.generation,
          s'.nd.router_told, s'.nd.router_next, s'.nd.dests, s'.nd.enabled,
          s'.nd.enabled_at, s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld,
          s'.nd.dest_next, s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
          s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now, s'.due,
          s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) ∧
        c ≤ k * 20 ∧ Effect.Interface.PlacesLinkInv s' ∧ PlacesPollWorkExtra s' ∧
        owedSupply s' ≤ owedSupply s ∧ timerPot s' t = timerPot s t ∧ SendOwnMono t s s' := by
  intro k
  induction k with
  | zero =>
    intro at_ s tup c hk hle hinv hex hrun
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop0] at hrun
    have hnot : ¬ at_ < s.nd.own_len := by have := hinv.own_len_le; scalar_tac
    rw [ite_eq_right hnot] at hrun
    obtain ⟨rfl, hc⟩ := _root_.Counted.run_pure_value_ok hrun
    exact ⟨s, rfl, by omega, hinv, hex, Nat.le_refl _, rfl, SendOwnMono.refl t s⟩
  | succ k ih =>
    intro at_ s tup c hk hle hinv hex hrun
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop0] at hrun
    by_cases hlt : at_ < s.nd.own_len
    · rw [ite_eq_left hlt] at hrun
      obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
      obtain ⟨os, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc2 : c2 ≤ 1 := (Bounded.storage _).run_le h2
      obtain ⟨own, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc4 : c4 = 0 := by have := (Bounded.lift _).run_le h4; omega
      have ⟨_, hget⟩ := places_array_read_inv (_root_.Counted.run_storage_ok h2)
        (_root_.Counted.run_lift_ok h4)
      obtain ⟨b, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc6 : c6 = 0 := by
        cases hst : own.state <;> (rw [hst] at h6; exact (_root_.Counted.run_pure_value_ok h6).2)
      have hbt : b = true → own.state = .Tentative := by
        cases hst : own.state with
        | Tentative => intro _; rfl
        | Assigned | Duplicate =>
          rw [hst] at h6; obtain ⟨hb, _⟩ := _root_.Counted.run_pure_value_ok h6
          intro h; rw [hb] at h; exact Bool.noConfusion h
      obtain ⟨s1, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
      obtain ⟨hc8, hs1inv, hs1ex, hs1sup, hs1tp, hs1mo⟩ :
          c8 ≤ 18 ∧ Effect.Interface.PlacesLinkInv s1 ∧ PlacesPollWorkExtra s1 ∧
          owedSupply s1 ≤ owedSupply s ∧ timerPot s1 t = timerPot s t ∧ SendOwnMono t s s1 := by
        split at h8
        · rename_i hcond
          have hbe : b = true := by simp at hcond; exact hcond.1
          exact places_dad_timer_step hinv hex (by scalar_tac) ⟨own, hget, hbt hbe⟩ h8
        · obtain ⟨hs1', hc8⟩ := _root_.Counted.run_pure_value_ok h8; subst s1
          exact ⟨by omega, hinv, hex, Nat.le_refl _, rfl, SendOwnMono.refl t s⟩
      obtain ⟨at1, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc10 : c10 = 0 := by have := (Bounded.lift _).run_le h10; omega
      have hat1 := Library.add_val (_root_.Counted.run_lift_ok h10)
      obtain ⟨s', htup, hc11, hinv', hex', hsup', htp', hmo'⟩ :=
        ih at1 s1 tup c11 (by scalar_tac) (by scalar_tac) hs1inv hs1ex hrun
      exact ⟨s', htup, by omega, hinv', hex', Nat.le_trans hsup' hs1sup,
        htp'.trans hs1tp, hs1mo.trans hmo'⟩
    · rw [ite_eq_right hlt] at hrun
      obtain ⟨htup, hc⟩ := _root_.Counted.run_pure_value_ok hrun
      exact ⟨s, htup, by omega, hinv, hex, Nat.le_refl _, rfl, SendOwnMono.refl t s⟩

private theorem places_timers_loop1_step (t : U64) :
    ∀ (k : Nat) (place : Usize) (s : PLink) (tup) (c : Nat),
      8 - place.val = k → place.val ≤ 8 → Effect.Interface.PlacesLinkInv s → PlacesPollWorkExtra s →
      (fictionet_layer_link.Counted.discovery.Link.timers_loop1
        Effect.Places.placesMem s t place).run = ok (tup, c) →
      ∃ s' : PLink,
        tup = (s'.medium, s'.receive_limit, s'.device_mtu, s'.address,
          s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity,
          s'.broadcasts_len, s'.neighbours, s'.neighbours_used, s'.neighbour_hint,
          s'.keep_ms, s'.unreachable_ms, s'.nd, s'.owed, s'.owed_start, s'.owed_len,
          s'.owed_up, s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now,
          s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) ∧
        c + timerPot s' t ≤ timerPot s t + (2 + k * 84) ∧
        Effect.Interface.PlacesLinkInv s' ∧ PlacesPollWorkExtra s' ∧
        owedSupply s' ≤ owedSupply s ∧ SendOwnMono t s s' := by
  have hclB : ∀ n : PNd, Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len
      Effect.Places.placesMem n) 2 := fun n => by
    unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
  intro k
  induction k with
  | zero =>
    intro place s tup c hk hle hinv hex hrun
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop1] at hrun
    obtain ⟨cl, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc0 := (hclB s.nd).run_le h0
    have hcl : cl = 8#usize := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem s.nd cl).mpr
        ⟨c0, h0⟩).symm.trans (Effect.Interface.places_cache_len_eq s.nd))
    subst cl
    rw [ite_eq_right (by scalar_tac)] at hrun
    obtain ⟨htup, hc1⟩ := _root_.Counted.run_pure_value_ok hrun
    exact ⟨s, htup, by omega, hinv, hex, Nat.le_refl _, SendOwnMono.refl t s⟩
  | succ k ih =>
    intro place s tup c hk hle hinv hex hrun
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop1] at hrun
    obtain ⟨cl, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc0 := (hclB s.nd).run_le h0
    have hcl : cl = 8#usize := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem s.nd cl).mpr
        ⟨c0, h0⟩).symm.trans (Effect.Interface.places_cache_len_eq s.nd))
    subst cl
    rw [ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨_, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc2 : c2 ≤ 1 := Bounded.tick.run_le h2
    obtain ⟨cs, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc4 : c4 ≤ 1 := (Bounded.storage _).run_le h4
    obtain ⟨n, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc6 : c6 = 0 := by have := (Bounded.lift _).run_le h6; omega
    have ⟨hplt, hget⟩ := places_array_read_inv (_root_.Counted.run_storage_ok h4)
      (_root_.Counted.run_lift_ok h6)
    obtain ⟨s1, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
    obtain ⟨hc8, hs1inv, hs1ex, hs1sup, hs1mo⟩ :
        c8 + timerPot s1 t ≤ timerPot s t + 80 ∧ Effect.Interface.PlacesLinkInv s1 ∧
        PlacesPollWorkExtra s1 ∧ owedSupply s1 ≤ owedSupply s ∧ SendOwnMono t s s1 := by
      by_cases hnz : n.address = 0#u128
      · rw [hnz] at h8; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h8
        obtain ⟨hs1', hc8⟩ := _root_.Counted.run_pure_value_ok h8; subst s1
        exact ⟨by omega, hinv, hex, Nat.le_refl _, SendOwnMono.refl t s⟩
      · rw [ite_eq_left (bne_iff_ne.mpr hnz)] at h8
        obtain ⟨⟨s1w, b⟩, d0, d1, hd0, h8, hde0⟩ := _root_.Counted.run_bind_inv_explicit h8; dsimp only at h8
        have hd0' : d0 = 0 := by
          cases hwn : n.want_ns <;> (rw [hwn] at hd0; exact (_root_.Counted.run_pure_value_ok hd0).2)
        have hwns : s1w = n.want_ns ∧ (b = true → n.want_ns = .Nothing) := by
          cases hwn : n.want_ns with
          | Nothing =>
            rw [hwn] at hd0; obtain ⟨he, _⟩ := _root_.Counted.run_pure_value_ok hd0
            exact ⟨(Prod.mk.inj he).1, fun _ => rfl⟩
          | Multicast | Unicast =>
            rw [hwn] at hd0; obtain ⟨he, _⟩ := _root_.Counted.run_pure_value_ok hd0
            obtain ⟨hw1, hw2⟩ := Prod.mk.inj he
            exact ⟨hw1, fun h => by rw [hw2] at h; exact Bool.noConfusion h⟩
        obtain ⟨s2, d2, d3, hd2, h8, hde2⟩ := _root_.Counted.run_bind_inv_explicit h8
        obtain ⟨hd2b, hs2inv, hs2ex, hs2sup, hs2slot, hs2mo⟩ :
            d2 + timerPot s2 t ≤ timerPot s t + 38 ∧ Effect.Interface.PlacesLinkInv s2 ∧
            PlacesPollWorkExtra s2 ∧ owedSupply s2 ≤ owedSupply s ∧
            (∀ m, s2.nd.cache.val[place.val]? = some m → m.address ≠ 0#u128 ∨ m.want_ns = .Nothing) ∧
            SendOwnMono t s s2 := by
          split at hd2
          · rename_i hcond
            have hb : b = true := by simp at hcond; exact hcond.1
            have hneq : { n with want_ns := s1w } = n := by rw [hwns.1]
            rw [hneq] at hd2
            exact places_neighbour_timer_step hinv hex hplt hget hnz (hwns.2 hb) hd2
          · obtain ⟨hs2', hd2'⟩ := _root_.Counted.run_pure_value_ok hd2; subst s2
            exact ⟨by omega, hinv, hex, Nat.le_refl _, fun m hm => by
              rw [hget] at hm; obtain rfl := Option.some.inj hm.symm; exact Or.inl hnz,
              SendOwnMono.refl t s⟩
        cases hg2 : s2.nd.cache.val[place.val]? with
        | none =>
          exfalso; have := List.getElem?_eq_none_iff.mp hg2; rw [s2.nd.cache.property] at this; scalar_tac
        | some n2 =>
          obtain ⟨hd3, hinv1, hex1, hsup1, hmo1⟩ :=
            places_unsendable6_step hs2inv hs2ex hplt hg2 (hs2slot n2 hg2) h8
          exact ⟨by omega, hinv1, hex1, Nat.le_trans hsup1 hs2sup, hs2mo.trans hmo1⟩
    obtain ⟨pl1, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc10 : c10 = 0 := by have := (Bounded.lift _).run_le h10; omega
    have hpl1 := Library.add_val (_root_.Counted.run_lift_ok h10)
    obtain ⟨s', htup, hc11, hinv', hex', hsup', hmo'⟩ :=
      ih pl1 s1 tup c11 (by scalar_tac) (by scalar_tac) hs1inv hs1ex hrun
    exact ⟨s', htup, by omega, hinv', hex', Nat.le_trans hsup' hs1sup, hs1mo.trans hmo'⟩

private theorem places_timers_loop2_step (t : U64) :
    ∀ (k : Nat) (r : Usize) (s : PLink) (tup) (c : Nat),
      2 - r.val = k → r.val ≤ 2 → Effect.Interface.PlacesLinkInv s →
      (fictionet_layer_link.Counted.discovery.Link.timers_loop2
        Effect.Places.placesMem s t r).run = ok (tup, c) →
      tup = (s.medium, s.receive_limit, s.device_mtu, s.address,
        s.addresses, s.addresses_len, s.ipv4_broadcasts, s.broadcasts_capacity,
        s.broadcasts_len, s.neighbours, s.neighbours_used, s.neighbour_hint,
        s.keep_ms, s.unreachable_ms, s.nd, s.owed, s.owed_start, s.owed_len,
        s.owed_up, s.owed_up_start, s.owed_up_len, s.upward_notices, s.now,
        s.due, s.arp_due, s.deferred, s.last_deferral, s.prior_deferral) ∧
      c ≤ 2 + k * 6 := by
  have helC : fictionet_layer_link.Counted.elapsed.cost ≤ 2 := by cost_norm; omega
  intro k
  induction k with
  | zero =>
    intro r s tup c hk hle hinv hrun
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop2] at hrun
    obtain ⟨rl, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc0 := (Work.Interface.places_routers_len_work s.nd).run_le h0
    have hrl : rl = 2#usize := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.routers_len.erase Effect.Places.placesMem s.nd rl).mpr
        ⟨c0, h0⟩).symm.trans (Effect.Interface.places_routers_len_eq s.nd))
    subst rl
    rw [ite_eq_right (by scalar_tac)] at hrun
    obtain ⟨htup, hc1⟩ := _root_.Counted.run_pure_value_ok hrun
    exact ⟨htup, by omega⟩
  | succ k ih =>
    intro r s tup c hk hle hinv hrun
    rw [fictionet_layer_link.Counted.discovery.Link.timers_loop2] at hrun
    obtain ⟨rl, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc0 := (Work.Interface.places_routers_len_work s.nd).run_le h0
    have hrl : rl = 2#usize := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.routers_len.erase Effect.Places.placesMem s.nd rl).mpr
        ⟨c0, h0⟩).symm.trans (Effect.Interface.places_routers_len_eq s.nd))
    subst rl
    rw [ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨_, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc2 : c2 ≤ 1 := Bounded.tick.run_le h2
    obtain ⟨rs, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc4 : c4 ≤ 1 := (Bounded.storage _).run_le h4
    obtain ⟨rt, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc6 : c6 = 0 := by have := (Bounded.lift _).run_le h6; omega
    have hrt0 : rt.address = 0#u128 := by
      have ⟨_, hget⟩ := places_array_read_inv (_root_.Counted.run_storage_ok h4)
        (_root_.Counted.run_lift_ok h6)
      have he := hinv.routers_empty r.val (by omega)
      rw [hget] at he; exact Option.some.inj he
    obtain ⟨b, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc8 := ((fictionet_layer_link.Counted.elapsed.bounded _ _ _).mono helC).run_le h8
    obtain ⟨s1, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun
    simp only [hrt0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h10
    obtain ⟨hs1', hc10⟩ := _root_.Counted.run_pure_value_ok h10; subst s1
    obtain ⟨r1, c12, c13, h12, hrun, he12⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc12 : c12 = 0 := by have := (Bounded.lift _).run_le h12; omega
    have hr1 := Library.add_val (_root_.Counted.run_lift_ok h12)
    obtain ⟨htup, hc13⟩ := ih r1 s tup c13 (by scalar_tac) (by scalar_tac) hinv hrun
    exact ⟨htup, by omega⟩

/-- Amortized work, invariant, notice-supply, and send-own monotonicity for `discovery::Link::timers`. -/
theorem places_timers_step {s s' : PLink} {t : U64} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.timers
      Effect.Places.placesMem s t).run = ok (s', c)) :
    c + timerPot s' t ≤ timerPot s t + 1120 ∧ Effect.Interface.PlacesLinkInv s' ∧
    PlacesPollWorkExtra s' ∧ owedSupply s' ≤ owedSupply s ∧ SendOwnMono t s s' := by
  have hdue : Work.Interface.placesDueCost ≤ 265 := by
    unfold Work.Interface.placesDueCost; cost_norm; omega
  unfold fictionet_layer_link.Counted.discovery.Link.timers at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨t0, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨s0, ht0, hc2, hinv0, hex0, hsup0, htp0, hmo0⟩ :=
    places_timers_loop0_step t 8 0#usize s t0 c2 (by decide) (by decide) hinv hex h2
  rw [ht0] at hrun; dsimp only at hrun
  obtain ⟨t1, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨s1, ht1, hc4, hinv1, hex1, hsup1, hmo1⟩ :=
    places_timers_loop1_step t 8 0#usize s0 t1 c4 (by decide) (by decide) hinv0 hex0 h4
  rw [ht1] at hrun; dsimp only at hrun
  obtain ⟨t2, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨ht2, hc6⟩ :=
    places_timers_loop2_step t 2 0#usize s1 t2 c6 (by decide) (by decide) hinv1 h6
  rw [ht2] at hrun; dsimp only at hrun
  obtain ⟨ndue, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc8 := ((Work.Interface.places_next_due_work s1).mono hdue).run_le h8
  obtain ⟨hs', hc9⟩ := _root_.Counted.run_pure_value_ok hrun; subst s'
  have htp' : timerPot { s1 with due := ndue } t = timerPot s1 t := rfl
  exact ⟨by rw [htp']; omega, { hinv1 with device_mtu_min := hinv1.device_mtu_min },
    { reachable_pos := hex1.reachable_pos, cache_nodup := hex1.cache_nodup },
    Nat.le_trans hsup1 hsup0,
    (hmo0.trans hmo1).trans ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩

open Classical in
/-- Work, invariant, notice-supply, and send-own monotonicity for `Link::fail_due_arp`. -/
theorem places_fail_due_arp_step {s s' : PLink} {t : U64} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s)
    (hrun : (fictionet_layer_link.Counted.Link.fail_due_arp
      Effect.Places.placesMem s t).run = ok (s', c)) :
    c ≤ 160 ∧ Effect.Interface.PlacesLinkInv s' ∧ s'.nd = s.nd ∧
    timerPot s' t = timerPot s t ∧ owedSupply s' ≤ owedSupply s ∧ SendOwnMono t s s' := by
  have hbd : c ≤ 160 := by
    have hc : Work.Interface.placesFailDueArpCost ≤ 160 := by
      unfold Work.Interface.placesFailDueArpCost; cost_norm; omega
    exact ((Work.Interface.places_fail_due_arp_work s t).mono hc).run_le hrun
  have hnat := (fictionet_layer_link.Counted.Link.fail_due_arp.erase
    Effect.Places.placesMem s t s').mpr ⟨c, hrun⟩
  have hinv' := Effect.Interface.places_fail_due_arp_inv hinv hnat
  have hloop : ∀ (k : Nat) (at_ : Usize) (l l' : PLink),
      8 - at_.val = k → at_.val ≤ 8 → Effect.Interface.PlacesLinkInv l →
      Link.fail_due_arp_loop Effect.Places.placesMem l t at_ = ok l' →
      l'.nd = l.nd ∧ l'.owed_len = l.owed_len ∧ l'.now = l.now ∧ l'.addresses_len = l.addresses_len ∧
      l'.owed_up_len.val + pendingArpCount l' ≤ l.owed_up_len.val + pendingArpCount l ∧
      arpWantedCount l' t ≤ arpWantedCount l t := by
    intro k
    induction k with
    | zero =>
      intro at_ l l' hk hle hl hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr
      exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
    | succ k ih =>
      intro at_ l l' hk hle hl hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hr
      obtain ⟨ns, hns, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨bp, hbp, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨l1, hstep, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v := Library.add_val hat1
      have ⟨halt, hget⟩ := places_array_read_inv hns hn
      obtain ⟨hl1inv, hl1nd, hl1ow, hl1now, hl1al, hl1pa, hl1arp⟩ :
          Effect.Interface.PlacesLinkInv l1 ∧
          l1.nd = l.nd ∧ l1.owed_len = l.owed_len ∧ l1.now = l.now ∧ l1.addresses_len = l.addresses_len ∧
          l1.owed_up_len.val + pendingArpCount l1 ≤ l.owed_up_len.val + pendingArpCount l ∧
          arpWantedCount l1 t ≤ arpWantedCount l t := by
        split at hstep
        · rename_i hbp_t
          have hpend : n.kept = .Wanted ∨ n.kept = .Unresolved := by
            unfold pending at hbp; cases hk' : n.kept <;> rw [hk'] at hbp <;>
              (obtain rfl := Library.ok_inj hbp; first | exact Or.inl rfl | exact Or.inr rfl | cases hbp_t)
          split at hstep
          · obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
            split at hstep
            · split at hstep
              · obtain ⟨cap, hcap, hstep⟩ := Library.bind_ok_inv hstep
                rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
                obtain ⟨⟨qb, lq⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep
                simp only [Std.uncurry_apply_pair] at hstep
                have hqinv := Effect.Interface.places_queue_up_inv hl (by decide) hqu
                cases qb with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                  obtain rfl := Library.ok_inj hstep
                  cases (LinkEffect.queue_up_effect Effect.Places.placesMem l _ 32#usize false lq).mp hqu with
                  | full => exact ⟨hl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
                | true =>
                  simp only [↓reduceIte] at hstep
                  have hqf : lq.owed_up_len.val = l.owed_up_len.val + 1 ∧ lq.neighbours = l.neighbours ∧
                      lq.nd = l.nd ∧ lq.owed_len = l.owed_len ∧ lq.now = l.now ∧
                      lq.addresses_len = l.addresses_len := by
                    cases (LinkEffect.queue_up_effect Effect.Places.placesMem l _ 32#usize true lq).mp hqu with
                    | queued _ _ _ _ _ hc => exact ⟨hc, rfl, rfl, rfl, rfl, rfl⟩
                  obtain ⟨⟨ms, ab⟩, hm, hstep⟩ := Library.bind_ok_inv hstep
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨⟨n1, ib⟩, hi, hstep⟩ := Library.bind_ok_inv hstep
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
                  obtain ⟨n2, hemp, hstep⟩ := Library.bind_ok_inv hstep
                  obtain rfl := Library.ok_inj hstep
                  obtain ⟨_, _, hset⟩ := places_array_index_mut_inv hm hi
                  have hemp_kept : n2.kept = .Empty := by
                    unfold emptied at hemp; obtain rfl := Library.ok_inj hemp; simp [NO_NEIGHBOUR]
                  have hng : ∀ j < 8, (ab (ib n2)).val[j]? =
                      if j = at_.val then some n2 else l.neighbours.val[j]? := by
                    intro j hj; rw [hset, hqf.2.1]
                    by_cases hjeq : j = at_.val
                    · subst hjeq; rw [List.getElem?_set_self (by rw [l.neighbours.property]; exact halt), ite_eq_left rfl]
                    · rw [List.getElem?_set_ne (Ne.symm hjeq), ite_eq_right hjeq]
                  have hpa : pendingArpCount { lq with neighbours := ab (ib n2) } + 1 = pendingArpCount l := by
                    unfold pendingArpCount; dsimp only
                    have h := sumFin_update_eq
                      (fun j => Option.elim (l.neighbours.val[j]?) 0 (fun x => if x.kept = .Wanted ∨ x.kept = .Unresolved then 1 else 0))
                      (fun j => Option.elim ((ab (ib n2)).val[j]?) 0 (fun x => if x.kept = .Wanted ∨ x.kept = .Unresolved then 1 else 0))
                      at_.val 8 halt (fun j hj hne => by rw [hng j hj, ite_eq_right hne])
                    rw [hget, hng at_.val halt, ite_eq_left rfl] at h
                    simp only [Option.elim_some] at h
                    rw [ite_eq_left hpend, ite_eq_right (by rw [hemp_kept]; rintro (h | h) <;> cases h), Nat.add_zero] at h
                    exact h
                  have harp : arpWantedCount { lq with neighbours := ab (ib n2) } t ≤ arpWantedCount l t := by
                    unfold arpWantedCount; dsimp only; rw [hqf.2.2.2.2.2]
                    split
                    · exact Nat.le_refl _
                    · refine sumFin_mono 8 fun j hj => ?_; rw [hng j hj]
                      by_cases hjeq : j = at_.val
                      · subst hjeq; rw [ite_eq_left rfl]; simp only [Option.elim_some]
                        rw [ite_eq_right (by rw [hemp_kept]; rintro ⟨h | h, _⟩ <;> cases h)]; exact Nat.zero_le _
                      · rw [ite_eq_right hjeq]
                  exact ⟨{ hqinv with device_mtu_min := hqinv.device_mtu_min },
                    hqf.2.2.1, hqf.2.2.2.1, hqf.2.2.2.2.1, hqf.2.2.2.2.2,
                    by dsimp only; rw [hqf.1]; omega, harp⟩
              · obtain rfl := Library.ok_inj hstep; exact ⟨hl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
            · obtain rfl := Library.ok_inj hstep; exact ⟨hl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
          · obtain rfl := Library.ok_inj hstep; exact ⟨hl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
        · obtain rfl := Library.ok_inj hstep; exact ⟨hl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih at1 l1 l' (by scalar_tac) (by scalar_tac) hl1inv hr
      exact ⟨h1.trans hl1nd, h2.trans hl1ow, h3.trans hl1now, h4.trans hl1al,
        by omega, Nat.le_trans h6 hl1arp⟩
  obtain ⟨hnd, how, hnow, hal, hpa, harp⟩ := hloop 8 0#usize s s' (by decide) (by decide) hinv hnat
  have htp : timerPot s' t = timerPot s t := by
    unfold timerPot cacheTimerPot cacheNonzero slotTimerPot slotElapsed; rw [hnd]
  have hsup : owedSupply s' ≤ owedSupply s := by
    unfold owedSupply tentativeOwnCount unfailedCacheCount; rw [hnd]; omega
  refine ⟨hbd, hinv', hnd, htp, hsup,
    ⟨hnow, by rw [hnd], by rw [hnd], by rw [how],
     by unfold dadReadyCount; rw [hnd],
     by unfold nsPendingCount slotNsPending slotElapsed; rw [hnd],
     by unfold rsReadyCount; rw [hnd],
     harp⟩⟩

/-- Amortized work, invariant, and notice-supply step for `Link::pull` at fixed clock `now`. -/
theorem places_pull_step {s s' : PLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hrun : (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s now).run = ok ((p, s'), c)) :
    let t := LinkEffect.advancedNow s.now now
    LinkEffect.advancedNow s'.now now = t ∧
    c + timerPot s' t ≤ timerPot s t + 1350 ∧
    Effect.Interface.PlacesLinkInv s' ∧ PlacesPollWorkExtra s' ∧
    match p with
    | .Up _ => owedSupply s' + 1 ≤ owedSupply s
    | _ => owedSupply s' ≤ owedSupply s := by
  have hadvC : fictionet_layer_link.Counted.Link.advance.cost ≤ 8 := by cost_norm; omega
  have hafC : fictionet_layer_link.Counted.after.cost ≤ 4 := by cost_norm; omega
  dsimp only
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  split at hrun
  · obtain ⟨heq, hc1⟩ := _root_.Counted.run_pure_value_ok hrun
    obtain ⟨hp, hs'⟩ := Prod.mk.inj heq; subst p; subst s'
    exact ⟨rfl, by omega, hinv, hex, Nat.le_refl _⟩
  · unfold fictionet_layer_link.Counted.Link.pull_owed at hrun
    obtain ⟨_, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc2 : c2 ≤ 1 := Bounded.tick.run_le h2
    obtain ⟨s1, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc4 := ((fictionet_layer_link.Counted.Link.advance.bounded _ _ _).mono hadvC).run_le h4
    have hs1eq : s1 = LinkEffect.advancedLink s now := by
      have hn := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem s now s1).mpr ⟨c4, h4⟩
      rw [LinkEffect.advance_eq] at hn; exact (Library.ok_inj hn).symm
    have hs1inv : Effect.Interface.PlacesLinkInv s1 := by
      rw [hs1eq]; exact places_advancedLink_inv hinv
    have hs1ex : PlacesPollWorkExtra s1 := places_extra_of_nd_eq hex (by rw [hs1eq]; rfl)
    have ht1 : s1.now = LinkEffect.advancedNow s.now now := by rw [hs1eq]; rfl
    have htp1 : timerPot s1 (LinkEffect.advancedNow s.now now) =
        timerPot s (LinkEffect.advancedNow s.now now) := by rw [hs1eq]; rfl
    have hsup1 : owedSupply s1 = owedSupply s := by rw [hs1eq]; rfl
    obtain ⟨s2, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
    obtain ⟨hc6, hs2inv, hs2ex, hs2sup, hs2now⟩ :
        c6 + timerPot s2 (LinkEffect.advancedNow s.now now) ≤
        timerPot s1 (LinkEffect.advancedNow s.now now) + 1120 ∧
        Effect.Interface.PlacesLinkInv s2 ∧ PlacesPollWorkExtra s2 ∧
        owedSupply s2 ≤ owedSupply s1 ∧ s2.now = LinkEffect.advancedNow s.now now := by
      split at h6
      · rw [ht1] at h6
        obtain ⟨hc, hi, hx, hs, hm⟩ := places_timers_step hs1inv hs1ex h6
        exact ⟨hc, hi, hx, hs, hm.now_eq.trans ht1⟩
      · obtain ⟨hs2', hc⟩ := _root_.Counted.run_pure_value_ok h6; subst s2
        exact ⟨by omega, hs1inv, hs1ex, Nat.le_refl _, ht1⟩
    obtain ⟨s3, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
    obtain ⟨hc8, hs3inv, hs3ex, hs3tp, hs3sup, hs3now⟩ :
        c8 ≤ 160 ∧ Effect.Interface.PlacesLinkInv s3 ∧ PlacesPollWorkExtra s3 ∧
        timerPot s3 (LinkEffect.advancedNow s.now now) =
          timerPot s2 (LinkEffect.advancedNow s.now now) ∧
        owedSupply s3 ≤ owedSupply s2 ∧ s3.now = LinkEffect.advancedNow s.now now := by
      split at h8
      · rw [ht1] at h8
        obtain ⟨hc, hi, hnd3, ht, hs, hm⟩ := places_fail_due_arp_step hs2inv h8
        exact ⟨hc, hi, places_extra_of_nd_eq hs2ex hnd3, ht, hs, hm.now_eq.trans hs2now⟩
      · obtain ⟨hs3', hc⟩ := _root_.Counted.run_pure_value_ok h8; subst s3
        exact ⟨by omega, hs2inv, hs2ex, rfl, Nat.le_refl _, hs2now⟩
    split at hrun
    · obtain ⟨heq, hc9⟩ := _root_.Counted.run_pure_value_ok hrun
      obtain ⟨hp, hs'⟩ := Prod.mk.inj heq; subst p; subst s'
      exact ⟨by rw [hs3now]; exact LinkEffect.advancedNow_twice s.now now,
        by omega, hs3inv, hs3ex, by omega⟩
    · obtain ⟨_, d0, d1, hd0, hrun, hde0⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd0' : d0 ≤ 1 := (Bounded.storage _).run_le hd0
      obtain ⟨item, d2, d3, hd2, hrun, hde2⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd2' : d2 = 0 := by have := (Bounded.lift _).run_le hd2; omega
      obtain ⟨cap, d4, d5, hd4, hrun, hde4⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd4' := (Work.Interface.places_up_capacity_work s3).run_le hd4
      have hcap : cap = 32#usize := Library.ok_inj
        (((fictionet_layer_link.Counted.Link.up_capacity.erase Effect.Places.placesMem s3 cap).mpr
          ⟨d4, hd4⟩).symm.trans (Effect.Interface.places_up_capacity_eq s3))
      subst cap
      obtain ⟨i1, d6, d7, hd6, hrun, hde6⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd6' := ((fictionet_layer_link.Counted.after.bounded _ _).mono hafC).run_le hd6
      have hi1_lt : i1.val < 32 := by
        have haf := (fictionet_layer_link.Counted.after.erase s3.owed_up_start 32#usize i1).mpr ⟨d6, hd6⟩
        unfold after at haf
        obtain ⟨_, _, haf⟩ := Library.bind_ok_inv haf
        split at haf <;> (obtain rfl := Library.ok_inj haf; scalar_tac)
      obtain ⟨i2, d8, d9, hd8, hrun, hde8⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd8' : d8 = 0 := by have := (Bounded.lift _).run_le hd8; omega
      have hi2 : i2.val + 1 = s3.owed_up_len.val := by
        have hsub := Library.sub_ok_val (_root_.Counted.run_lift_ok hd8); scalar_tac
      obtain ⟨s4, d10, d11, hd10, hrun, hde10⟩ := _root_.Counted.run_bind_inv_explicit hrun
      obtain ⟨hd10b, hs4eq⟩ : d10 ≤ 40 ∧ s4 = { s3 with owed_up_start := i1, owed_up_len := i2 } := by
        split at hd10
        · obtain ⟨⟨m, bm⟩, e0, e1, he0', hd10, hee0⟩ := _root_.Counted.run_bind_inv_explicit hd10; dsimp only at hd10
          obtain ⟨he0'', hmEq⟩ : e0 = 0 ∧ m = s3.medium := by
            cases hm0 : s3.medium <;> (rw [hm0] at he0'; obtain ⟨he, h0'⟩ := _root_.Counted.run_pure_value_ok he0'; exact ⟨h0', (Prod.mk.inj he).1⟩)
          cases bm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hd10
            obtain ⟨hs4', he1⟩ := _root_.Counted.run_pure_value_ok hd10
            exact ⟨by omega, by rw [hs4', hmEq]⟩
          | true =>
            simp only [↓reduceIte] at hd10
            obtain ⟨dr, e2, e3, he2', hd10, hee2⟩ := _root_.Counted.run_bind_inv_explicit hd10
            have he2'' := (Work.Interface.places_default_router_work s3.nd).run_le he2'
            have hdr : dr = 0#u128 := Library.ok_inj
              (((fictionet_layer_link.Counted.nd.Nd.default_router.erase Effect.Places.placesMem
                s3.nd dr).mpr ⟨e2, he2'⟩).symm.trans (places_default_router_zero s3 hs3inv))
            rw [hdr, hs3inv.router_told_zero] at hd10
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hd10
            obtain ⟨hs4', he3⟩ := _root_.Counted.run_pure_value_ok hd10
            exact ⟨by omega, by rw [hs4', hmEq]⟩
        · obtain ⟨hs4', hd10'⟩ := _root_.Counted.run_pure_value_ok hd10
          exact ⟨by omega, hs4'⟩
      have hres : d11 = 0 ∧ s' = s4 ∧ ∃ rep, p = .Up rep := by
        cases item with
        | Address rep =>
          dsimp only at hrun; obtain ⟨heq, hd11⟩ := _root_.Counted.run_pure_value_ok hrun
          obtain ⟨hp, hs'⟩ := Prod.mk.inj heq; exact ⟨hd11, hs', _, hp⟩
        | Parameters par =>
          dsimp only at hrun; obtain ⟨heq, hd11⟩ := _root_.Counted.run_pure_value_ok hrun
          obtain ⟨hp, hs'⟩ := Prod.mk.inj heq; exact ⟨hd11, hs', _, hp⟩
        | Unreachable hop | NoSource hop | GivenUp hop =>
          dsimp only at hrun
          obtain ⟨_, f0, f1, hf0, hrun, hfe0⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨_, f2, f3, hf2, hrun, hfe2⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨heq, hf3⟩ := _root_.Counted.run_pure_value_ok hrun
          obtain ⟨hp, hs'⟩ := Prod.mk.inj heq
          have hf0' : f0 = 0 := by have := (Bounded.lift _).run_le hf0; omega
          have hf2' : f2 = 0 := by have := (Bounded.lift _).run_le hf2; omega
          exact ⟨by omega, hs', _, hp⟩
        | Unreachable4 hop =>
          dsimp only at hrun
          obtain ⟨_, f0, f1, hf0, hrun, hfe0⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨_, f2, f3, hf2, hrun, hfe2⟩ := _root_.Counted.run_bind_inv_explicit hrun
          obtain ⟨heq, hf3⟩ := _root_.Counted.run_pure_value_ok hrun
          obtain ⟨hp, hs'⟩ := Prod.mk.inj heq
          have hf0' : f0 = 0 := by have := (Bounded.lift _).run_le hf0; omega
          have hf2' : f2 = 0 := by have := (Bounded.lift _).run_le hf2; omega
          exact ⟨by omega, hs', _, hp⟩
      obtain ⟨hd11, hs', rep, hp⟩ := hres
      subst p; dsimp only; rw [hs', hs4eq]
      have hs4inv : Effect.Interface.PlacesLinkInv { s3 with owed_up_start := i1, owed_up_len := i2 } :=
        { hs3inv with
            owed_up_start_lt := hi1_lt,
            owed_up_len_le := (by dsimp only; have := hs3inv.owed_up_len_le; omega) }
      have hs4ex : PlacesPollWorkExtra { s3 with owed_up_start := i1, owed_up_len := i2 } :=
        places_extra_of_nd_eq hs3ex rfl
      have hsup4 : owedSupply { s3 with owed_up_start := i1, owed_up_len := i2 } + 1 = owedSupply s3 := by
        unfold owedSupply tentativeOwnCount unfailedCacheCount pendingArpCount; dsimp only; omega
      have htp4 : timerPot { s3 with owed_up_start := i1, owed_up_len := i2 } (LinkEffect.advancedNow s.now now) =
          timerPot s3 (LinkEffect.advancedNow s.now now) := rfl
      exact ⟨by dsimp only; rw [hs3now]; exact LinkEffect.advancedNow_twice s.now now,
        by rw [htp4]; omega, hs4inv, hs4ex, by omega⟩

end RouterProofs.Top
