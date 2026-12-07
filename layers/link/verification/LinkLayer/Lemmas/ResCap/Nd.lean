import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep

/-! # Pure `ResolutionCapacity` Preservation Across Native `Link` Operations -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdWire LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerResCap

/-- General capacity + `CacheNodup` preservation for `apply6` when `actions.queued ≠ .Unreachable`.
- Either every new `.Incomplete` entry already has a pending cache row for `addr` (capacity preserved directly),
- Or `s.owed_up_len + pendingArpCount s + pendingNdCount s < 32` (at most 1 new pending ND row added). -/
theorem apply6_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {conf : discovery.Confirmed}
    (hr : ResCapInv s)
    (hno_unreach : actions.queued ≠ .Unreachable)
    (hroom : (∀ en, after = some en → en.reach = .Incomplete →
        ∃ j < 8, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr) ∨
      s.owed_up_len.val + pendingArpCount s + pendingNdCount s < 32)
    (h : discovery.Link.apply6 Mem s now addr after actions conf = ok s') :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.apply6 at h
  obtain ⟨b_rm, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hs1_f : s1.neighbours = s.neighbours ∧ s1.nd.cache = s.nd.cache ∧ s1.owed_up_len = s.owed_up_len ∧
      s1.owed_len = s.owed_len ∧ s1.upward_notices = s.upward_notices := by
    cases b_rm with
    | true => simp only [↓reduceIte] at hs1; exact remove_router_fields hs1
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hr1 : ResCapInv s1 := resCapInv_frame hr hs1_f.1 hs1_f.2.1 (by rw [hs1_f.2.2.1]) hs1_f.2.2.2.2
  have hroom1 : (∀ en, after = some en → en.reach = .Incomplete →
      ∃ j < 8, ∃ nb, s1.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr) ∨
    s1.owed_up_len.val + pendingArpCount s1 + pendingNdCount s1 < 32 := by
    rcases hroom with h1 | h2
    · exact Or.inl (by rw [hs1_f.2.1]; exact h1)
    · right; unfold pendingArpCount pendingNdCount; rw [hs1_f.2.2.1, hs1_f.1, hs1_f.2.1]; exact h2
  cases hq : actions.queued with
  | Unreachable => exact absurd hq hno_unreach
  | Keep | Send =>
  simp only [hq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨pl, place_post⟩ := place_spec s1.nd addr
  have hpl := place_post.run
  have hpl_le := place_post.idx_le
  have hpl_lt := place_post.found
  have hpl_ge := place_post.no_dup
  rw [hpl, Std.bind_ok] at h
  cases after with
  | none =>
    dsimp only at h
    rw [cache_len_ok, Std.bind_ok] at h
    by_cases hlt : pl < 8#usize
    · rw [ite_eq_left hlt] at h
      simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨ev, hev, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hread⟩ := slice_index_ok_bounds s1.nd.cache pl ev hev
      obtain ⟨s2, hne, h⟩ := result_bind_eq_ok h
      have hne_f := note_ns_evicted_fields hne
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨sl2, hsl2, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hc_val⟩ := slice_update_ok_bounds s2.nd.cache pl nd.NO_NEIGHBOUR6 sl2 hsl2
      rw [ok.injEq] at h; subst h
      have hc_val' : (arrayMutBack s2.nd.cache sl2).val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
        rw [hc_val, hne_f.2.1]
      refine ⟨⟨?_, cacheNodup_set_zero hr1.2.1 hc_val', by
          change s2.upward_notices.val ≤ 16
          rw [note_ns_evicted_spec, ok.injEq] at hne; rw [← hne]; exact hr1.2.2⟩,
        hne_f.1.trans hs1_f.1, hne_f.2.2.1.trans hs1_f.2.2.1,
        by change s2.owed_len.val ≤ s.owed_len.val; rw [hne_f.2.2.2, hs1_f.2.2.2.1]⟩
      apply hr1.1.replace_nd (after := { s2 with nd := { s2.nd with cache := arrayMutBack s2.nd.cache sl2 } }) hread hne_f.1 hc_val'
      rw [hne_f.2.2.1]; simp [isPendingNd, nd.NO_NEIGHBOUR6]
    · rw [ite_eq_right hlt, ok.injEq] at h; subst h
      exact ⟨hr1, hs1_f.1, hs1_f.2.2.1, by rw [hs1_f.2.2.2.1]⟩
  | some en =>
    dsimp only at h
    rw [cache_len_ok, Std.bind_ok] at h
    by_cases hpl8 : pl = 8#usize
    · rw [ite_eq_left hpl8] at h
      obtain ⟨v, victim_post⟩ := victim_spec s1.nd
      have hv := victim_post.run
      rw [hv, Std.bind_ok] at h
      by_cases hv8 : v = 8#usize
      · rw [ite_eq_left hv8, ok.injEq] at h; subst h
        exact ⟨hr1, hs1_f.1, hs1_f.2.2.1, by rw [hs1_f.2.2.2.1]⟩
      · rw [ite_eq_right hv8] at h
        simp only [array_as_ref_eq, Std.bind_ok] at h
        obtain ⟨ev, hev, h⟩ := result_bind_eq_ok h
        obtain ⟨hvlt, hread_v⟩ := slice_index_ok_bounds s1.nd.cache v ev hev
        obtain ⟨s2, hne, h⟩ := result_bind_eq_ok h
        have hne_f : s2.neighbours = s1.neighbours ∧ s2.nd.cache = s1.nd.cache ∧ s2.owed_up_len = s1.owed_up_len ∧
            s2.owed_len = s1.owed_len ∧ s2.upward_notices = s1.upward_notices := by
          split_ifs at hne
          · have hf := note_ns_evicted_fields hne
            exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, by rw [note_ns_evicted_spec, ok.injEq] at hne; rw [← hne]⟩
          · rw [ok.injEq] at hne; subst hne; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
        obtain ⟨hs'n, hs'up, hs'ow, hv8lt, ⟨p', hc_val, hp'_a, hp'_e, hp'_f⟩, hs'unot⟩ := finish_apply6_cache_update h
        have hc_val' : s'.nd.cache.val = s1.nd.cache.val.set v.val p' := by rw [hc_val, hne_f.2.1]
        have hnodup'' : CacheNodup s' := by
          by_cases hnz : addr = 0#u128
          · intro i j hi hj hne_ij a b ha hb haz hbz
            rw [hc_val'] at ha hb
            by_cases hi' : i = v.val
            · subst hi'; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hi), Option.some.injEq] at ha
              subst ha; exact absurd (hp'_a.trans hnz) haz
            · by_cases hj' : j = v.val
              · subst hj'; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hj), Option.some.injEq] at hb
                subst hb; exact absurd (hp'_a.trans hnz) hbz
              · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
                rw [List.getElem?_set_ne (Ne.symm hj')] at hb
                exact hr1.2.1 i j hi hj hne_ij a b ha hb haz hbz
          · exact cacheNodup_set_fresh hr1.2.1 hc_val' (fun k hk8 _ nb hnb => hp'_a ▸ hpl_ge hnz k (by rw [hpl8]; exact hk8) nb hnb)
        have hcap' : ResolutionCapacity s' := by
          by_cases hinc : en.reach = .Incomplete
          · rcases hroom1 with h1 | h2
            · obtain ⟨j, hj, nb, hnb_r, hnb_p, hnb_a⟩ := h1 en rfl hinc
              have hnz : addr ≠ 0#u128 := by
                unfold isPendingNd at hnb_p; simp only [Bool.and_eq_true, bne_iff_ne] at hnb_p
                rw [← hnb_a]; exact hnb_p.1.1
              exfalso; exact hpl_ge hnz j (by rw [hpl8]; exact hj) nb hnb_r hnb_a
            · unfold ResolutionCapacity pendingArpCount pendingNdCount
              rw [hs'up, hne_f.2.2.1, hs'n, hne_f.1, hc_val']
              have hle1 := countP_set_le_add_one isPendingNd s1.nd.cache.val v.val p' (by rw [cache_len_8]; exact hv8lt)
              change s1.owed_up_len.val + pendingArpCount s1 + (s1.nd.cache.val.set v.val p').countP isPendingNd ≤ 32
              unfold pendingNdCount at h2; omega
          · apply hr1.1.replace_nd hread_v (hs'n.trans hne_f.1) hc_val'
            have hnp : isPendingNd p' = false := by
              unfold isPendingNd; rw [hp'_e]
              cases hrch : en.reach <;> simp [hrch] at hinc ⊢
            rw [hs'up, hne_f.2.2.1, hnp]; simp
        exact ⟨⟨hcap', hnodup'', by rw [hs'unot, hne_f.2.2.2.2]; exact hr1.2.2⟩,
          hs'n.trans (hne_f.1.trans hs1_f.1), hs'up.trans (hne_f.2.2.1.trans hs1_f.2.2.1),
          by rw [hne_f.2.2.2.1, hs1_f.2.2.2.1] at hs'ow; exact hs'ow⟩
    · rw [ite_eq_right hpl8] at h
      have hpl_lt8 : pl.val < 8 := by have : pl.val ≠ 8 := fun e => hpl8 (UScalar.eq_of_val_eq e); omega
      obtain ⟨haddr_nz, nb0, hread0, hnb0_a⟩ := hpl_lt hpl_lt8
      simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨cur, hcur, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hread_cur⟩ := slice_index_ok_bounds s1.nd.cache pl cur hcur
      have hcur_eq : cur = nb0 := by rw [hread0, Option.some.injEq] at hread_cur; exact hread_cur.symm
      subst cur
      obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
      have hs2_eq : s2 = s1 := by
        simp only [hpl8, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs2
        exact hs2.symm
      subst s2
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
      obtain ⟨hs'n, hs'up, hs'ow, _, ⟨p', hc_val, hp'_a, hp'_e, hp'_f⟩, hs'unot⟩ := finish_apply6_cache_update h
      have hnodup' : CacheNodup s' := cacheNodup_set_same_addr hr1.2.1 hread0 hc_val (hp'_a.trans hnb0_a.symm)
      have hcap' : ResolutionCapacity s' := by
        by_cases hinc : en.reach = .Incomplete
        · rcases hroom1 with h1 | h2
          · obtain ⟨j, hj, nb, hnb_r, hnb_p, hnb_a⟩ := h1 en rfl hinc
            have hjeq : j = pl.val := by
              by_contra hne
              exact hr1.2.1 j pl.val hj hpl_lt8 hne nb nb0 hnb_r hread0 (hnb_a ▸ haddr_nz) (hnb0_a ▸ haddr_nz) (hnb_a.trans hnb0_a.symm)
            subst hjeq
            have hnb_eq : nb = nb0 := by rw [hread0, Option.some.injEq] at hnb_r; exact hnb_r.symm
            subst hnb_eq
            apply hr1.1.replace_nd hread0 hs'n hc_val
            rw [hs'up, hnb_p]; cases isPendingNd p' <;> simp
          · unfold ResolutionCapacity pendingArpCount pendingNdCount
            rw [hs'up, hs'n, hc_val]
            have hle1 := countP_set_le_add_one isPendingNd s1.nd.cache.val pl.val p' (by rw [cache_len_8]; exact hpl_lt8)
            change s1.owed_up_len.val + pendingArpCount s1 + (s1.nd.cache.val.set pl.val p').countP isPendingNd ≤ 32
            unfold pendingNdCount at h2; omega
        · apply hr1.1.replace_nd hread0 hs'n hc_val
          have hnp : isPendingNd p' = false := by
            unfold isPendingNd; rw [hp'_e]
            cases hrch : en.reach <;> simp [hrch] at hinc ⊢
          rw [hs'up, hnp]; simp
      exact ⟨⟨hcap', hnodup', by rw [hs'unot]; exact hr1.2.2⟩, hs'n.trans hs1_f.1, hs'up.trans hs1_f.2.2.1,
        by rw [hs1_f.2.2.2.1] at hs'ow; exact hs'ow⟩

/-! ## Section 3: `neighbour_timer`, `timers`, `resolve6_now`, `resolve6`, `prune_owed` -/

theorem neighbour_timer_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {j : Nat} {n n0 : nd.Neighbour6}
    (hr : ResCapInv s) (hj : j < 8) (hread : s.nd.cache.val[j]? = some n0)
    (haddr : n.address = n0.address) (hnz : n.address ≠ 0#u128)
    (hfl : n.failed = n0.failed) (hreach : n.entry.reach = n0.entry.reach)
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.neighbour_timer at h
  cases hnf : n.failed with
  | true =>
    simp only [hnf, ↓reduceIte] at h
    exact (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq]) (Or.inl fun _ hc => by cases hc) h).1
  | false =>
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
    cases hrc : n.entry.reach with
    | Incomplete =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        by_cases below : n.sent < nd.MAX_MULTICAST_SOLICIT
        · rw [LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_resend hrc below),
            ok.injEq, Prod.mk.injEq] at hnud
          rcases hnud with ⟨rfl, rfl⟩
          have hpend : isPendingNd n0 = true := by
            unfold isPendingNd; rw [← haddr, ← hfl, ← hreach, hnf, hrc]
            simp [hnz]
          have hno_u : ({ nd.NO_ACTIONS with solicit := .Multicast } : nd.Actions).queued ≠ .Unreachable := by
            simp [LinkEffect.no_actions_eq]
          exact (apply6_resCapInv hr hno_u (Or.inl fun _ _ _ => ⟨j, hj, n0, hread, hpend, haddr.symm⟩) h).1
        · rw [LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_unreachable hrc below),
            ok.injEq, Prod.mk.injEq] at hnud
          rcases hnud with ⟨rfl, rfl⟩
          simp only [LinkEffect.no_actions_eq] at h
          unfold discovery.Link.apply6 at h
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
          have hpend : isPendingNd n0 = true := by
            unfold isPendingNd; rw [← haddr, ← hfl, ← hreach, hnf, hrc]
            simp [hnz]
          exact fail_resolution6_preserves_resCapInv hr hj hread hpend haddr.symm h
      · rw [ok.injEq] at h; subst h; exact hr
    | Reachable =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        rw [LinkEffect.nud_step_reachable_timeout hrc, ok.injEq, Prod.mk.injEq] at hnud
        rcases hnud with ⟨rfl, rfl⟩
        exact (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq])
          (Or.inl fun _ heq hinc => by cases heq; simp at hinc) h).1
      · rw [ok.injEq] at h; subst h; exact hr
    | Stale =>
      simp only [hrc, ok.injEq] at h; subst h; exact hr
    | Delay =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        rw [LinkEffect.nud_step_delay_timeout hrc, ok.injEq, Prod.mk.injEq] at hnud
        rcases hnud with ⟨rfl, rfl⟩
        exact (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq])
          (Or.inl fun _ heq hinc => by cases heq; simp at hinc) h).1
      · rw [ok.injEq] at h; subst h; exact hr
    | Probe =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        by_cases below : n.sent < nd.MAX_UNICAST_SOLICIT
        · rw [LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_resend hrc below),
            ok.injEq, Prod.mk.injEq] at hnud
          rcases hnud with ⟨rfl, rfl⟩
          have hno_u : ({ nd.NO_ACTIONS with solicit := .Unicast } : nd.Actions).queued ≠ .Unreachable := by
            simp [LinkEffect.no_actions_eq]
          exact (apply6_resCapInv hr hno_u
            (Or.inl fun _ heq hinc => by cases heq; rw [hrc] at hinc; cases hinc) h).1
        · rw [LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc below),
            ok.injEq, Prod.mk.injEq] at hnud
          rcases hnud with ⟨rfl, rfl⟩
          exact (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq]) (Or.inl fun _ hc => by cases hc) h).1
      · rw [ok.injEq] at h; subst h; exact hr

theorem timers_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    (hr : ResCapInv s) (h : discovery.Link.timers Mem s now = ok s') :
    ResCapInv s' := by
  have hloop0 : ∀ (m : Nat) (x y : ArrayLink) (k : Usize),
      k.val ≤ x.nd.own_len.val → x.nd.own_len.val - k.val = m → ResCapInv x →
      discovery.Link.timers_loop0 Mem x now k = ok
        (y.medium, y.receive_limit, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.nd.own, y.nd.own_len, y.nd.cache, y.nd.routers, y.nd.base_reachable_ms, y.nd.reachable_ms,
         y.nd.retrans_ms, y.nd.cur_hop_limit, y.nd.link_mtu, y.nd.dad_transmits, y.nd.loopback,
         y.nd.solicitations, y.nd.solicit_at, y.nd.random, y.nd.generation, y.nd.dests, y.nd.enabled,
         y.nd.enabled_at, y.nd.rs_delay, y.nd.last_rs, y.nd.ns_unheld, y.nd.dest_next, y.owed,
         y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len, y.upward_notices, y.now, y.due, y.arp_due) →
      ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hrx hl
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (show ¬ (k < x.nd.own_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨neighbours, cache, owed, upward⟩ :
          x.neighbours = y.neighbours ∧ x.nd.cache = y.nd.cache ∧
            x.owed_up_len = y.owed_up_len ∧ x.upward_notices = y.upward_notices := by
        tauto
      exact resCapInv_frame hrx neighbours.symm cache.symm (by rw [← owed]) upward.symm
    | succ m ih =>
      intro x y k hk hm hrx hl
      have hlt : k < x.nd.own_len := by scalar_tac
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
      have hx1_r : ResCapInv x1 ∧ x1.nd.own_len = x.nd.own_len := by
        split_ifs at hx1
        · exact dad_timer_preserves_resCapInv hx1 hrx
        · rw [ok.injEq] at hx1; subst hx1; exact ⟨hrx, rfl⟩
      obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hrok, ok.injEq] at hk1; subst hk1
      have h1v : (1#usize).val = 1 := rfl
      exact ih x1 y r (by rw [hx1_r.2]; omega) (by rw [hx1_r.2]; omega) hx1_r.1 hl
  have hloop1 : ∀ (m : Nat) (x y : ArrayLink) (k : Usize),
      k.val ≤ 8 → 8 - k.val = m → ResCapInv x →
      discovery.Link.timers_loop1 Mem x now k = ok
        (y.medium, y.receive_limit, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due) →
      ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hrx hl
      rw [discovery.Link.timers_loop1.eq_1, cache_len_ok, Std.bind_ok,
        ite_eq_right (show ¬ (k < 8#usize) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      rcases hl with ⟨_, _, _, _, _, _, _, _, hnb, _, _, _, _, hnd, _, _, _, _, _, houl, hun, _, _, _⟩
      exact resCapInv_frame hrx hnb.symm (congrArg nd.Nd.cache hnd.symm)
        (by rw [houl]) hun.symm
    | succ m ih =>
      intro x y k hk hm hrx hl
      have hlt : k < 8#usize := by scalar_tac
      rw [discovery.Link.timers_loop1.eq_1, cache_len_ok, Std.bind_ok, ite_eq_left hlt] at hl
      simp only [array_as_ref_eq, Std.bind_ok] at hl
      obtain ⟨n, hn, hl⟩ := result_bind_eq_ok hl
      obtain ⟨hk8, hread_n⟩ := slice_index_ok_bounds x.nd.cache k n hn
      rw [cache_len_8] at hk8
      obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
      have hrx1 : ResCapInv x1 := by
        by_cases hnz : n.address ≠ 0#u128
        · have hbnz : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
          simp only [hbnz, ↓reduceIte] at hx1
          obtain ⟨⟨s1, b⟩, hs1, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          split_ifs at hx1
          · simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hx1
            obtain ⟨⟨entry, back⟩, him, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨_, hread_e, hback⟩ := slice_index_mut_ok_bounds x.nd.cache k entry back him
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨⟨dl, bk⟩, hbk, hx1⟩ := result_bind_eq_ok hx1
            have hbk_id : bk = fun s3 => s3 := by
              split_ifs at hbk
              · obtain ⟨_, -, hbk⟩ := result_bind_eq_ok hbk
                obtain ⟨_, -, hbk⟩ := result_bind_eq_ok hbk
                rw [ok.injEq, Prod.mk.injEq] at hbk; exact hbk.2.symm
              · rw [ok.injEq, Prod.mk.injEq] at hbk; exact hbk.2.symm
            subst hbk_id
            simp only [uncurry_apply_pair, ok.injEq] at hx1; subst hx1
            refine ⟨hrx.1.replace_nd hread_e rfl (hback _) (by simp [isPendingNd]),
              cacheNodup_set_same_addr hrx.2.1 hread_e (hback _) rfl, hrx.2.2⟩
          · obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            split_ifs at hx1
            · exact neighbour_timer_preserves_resCapInv hrx hk8 hread_n rfl hnz rfl rfl hx1
            · rw [ok.injEq] at hx1; subst hx1; exact hrx
        · have hbnz : (n.address != 0#u128) = false := by rw [bne_eq_false_iff_eq]; exact Classical.not_not.mp hnz
          simp only [hbnz, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1; exact hrx
      obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hrok, ok.injEq] at hk1; subst hk1
      have h1v : (1#usize).val = 1 := rfl
      exact ih x1 y r (by omega) (by omega) hrx1 hl
  have hloop2 : ∀ (m : Nat) (x y : ArrayNd) (k : Usize),
      k.val ≤ 2 → 2 - k.val = m → discovery.Link.timers_loop2 Mem x now k = ok y → y.cache = x.cache := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hl
      rw [discovery.Link.timers_loop2.eq_1, routers_len_ok, Std.bind_ok,
        ite_eq_right (show ¬ (k < 2#usize) by scalar_tac), ok.injEq] at hl; rw [← hl]
    | succ m ih =>
      intro x y k hk hm hl
      have hlt : k < 2#usize := by scalar_tac
      rw [discovery.Link.timers_loop2.eq_1, routers_len_ok, Std.bind_ok, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r22, hr22, hl⟩ := result_bind_eq_ok hl
      rcases r22 with ⟨t, i1, t1, t2, i2, i3, i4, i5, i6, i7, l, i8, i9, i10, i11, a, e, i12, i13, w, w1, i14⟩
      have ht1 : t1 = x.cache := by
        split_ifs at hr22
        · obtain ⟨⟨_, _⟩, -, hr22⟩ := result_bind_eq_ok hr22
          obtain ⟨_, -, hr22⟩ := result_bind_eq_ok hr22
          obtain ⟨n1, hdrop, hr22⟩ := result_bind_eq_ok hr22
          obtain ⟨_, -, hr22⟩ := result_bind_eq_ok hr22
          simp only [ok.injEq, Prod.mk.injEq] at hr22
          rw [← hr22.2.2.1]; simpa using drop_router_cache hdrop
        · simp only [ok.injEq, Prod.mk.injEq] at hr22; exact hr22.2.2.1.symm
      obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hrok, ok.injEq] at hk1; subst hk1
      have h1v : (1#usize).val = 1 := rfl
      exact (ih _ y r (by omega) (by omega) hl).trans ht1
  unfold discovery.Link.timers at h
  obtain ⟨r0, hr0, h⟩ := result_bind_eq_ok h
  rcases r0 with ⟨m, rl, a, t, i, a1, bc0, bl0, t1, nu_, nh_, i1, u, t2, i2, t3, t4, i3, i4, i5, i6, i7, i8, l, i9,
    i10, i11, i12, a2, e, i13, i14, w, w1, i15, t5, i16, i17, a3, i18, i19, unot0, i20, i21, i22⟩
  let nd0 : ArrayNd := {
    own := t2, own_len := i2, cache := t3, routers := t4, base_reachable_ms := i3,
    reachable_ms := i4, retrans_ms := i5, cur_hop_limit := i6, link_mtu := i7,
    dad_transmits := i8, loopback := l, solicitations := i9, solicit_at := i10,
    random := i11, generation := i12, dests := a2, enabled := e, enabled_at := i13,
    rs_delay := i14, last_rs := w, ns_unheld := w1, dest_next := i15 }
  let s0 : ArrayLink := {
    medium := m, receive_limit := rl, address := a, addresses := t, addresses_len := i, ipv4_broadcasts := a1,
    broadcasts_capacity := bc0, broadcasts_len := bl0,
    neighbours := t1, neighbours_used := nu_, neighbour_hint := nh_, keep_ms := i1, unreachable_ms := u, nd := nd0,
    owed := t5, owed_start := i16, owed_len := i17, owed_up := a3, owed_up_start := i18,
    owed_up_len := i19, upward_notices := unot0, now := i20, due := i21, arp_due := i22 }
  have hrs0 : ResCapInv s0 := hloop0 s.nd.own_len.val s s0 0#usize (Nat.zero_le _) (by simp) hr hr0
  simp only [uncurry_apply_pair] at h
  obtain ⟨r1, hr1, h⟩ := result_bind_eq_ok h
  rcases r1 with ⟨m1, rl1, a4, t6, i23, a5, bc1, bl1, t7, nu1_, nh1_, i24, u1, n, t8, i25, i26, a6, i27, i28, unot1, i29, i30, i31⟩
  let s1 : ArrayLink := {
    medium := m1, receive_limit := rl1, address := a4, addresses := t6, addresses_len := i23, ipv4_broadcasts := a5,
    broadcasts_capacity := bc1, broadcasts_len := bl1,
    neighbours := t7, neighbours_used := nu1_, neighbour_hint := nh1_, keep_ms := i24, unreachable_ms := u1, nd := n, owed := t8, owed_start := i25, owed_len := i26,
    owed_up := a6, owed_up_start := i27, owed_up_len := i28, upward_notices := unot1, now := i29, due := i30,
    arp_due := i31 }
  have hrs1 : ResCapInv s1 := hloop1 8 s0 s1 0#usize (by decide) rfl hrs0 hr1
  simp only [uncurry_apply_pair] at h
  obtain ⟨n1, hn1, h⟩ := result_bind_eq_ok h
  have hn1_c : n1.cache = n.cache := hloop2 2 n n1 0#usize (by decide) rfl hn1
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame hrs1 rfl hn1_c (le_refl _)

private theorem resolve6_now_preserves_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    (hr : ResCapInv s) (h : discovery.Link.resolve6_now Mem s now addr = ok s') :
    ResCapInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split_ifs at h
  · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
  · obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
    rw [cache_len_ok, Std.bind_ok] at h
    split_ifs at h
    · simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨en, hen, h⟩ := result_bind_eq_ok h
      obtain ⟨hpl8, hread⟩ := slice_index_ok_bounds s.nd.cache pl en hen
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨bcr, hbcr, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
        | true =>
          simp only [↓reduceIte] at h
          rw [has_resolution_credit_spec s true (resCapInv_owed_up_len_le hr), ok.injEq, decide_eq_true_eq] at hbcr
          obtain ⟨s1, hne, h⟩ := result_bind_eq_ok h
          have hne_f := note_ns_evicted_fields hne
          simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨sl2, hsl2, h⟩ := result_bind_eq_ok h
          obtain ⟨_, hc_val⟩ := slice_update_ok_bounds s1.nd.cache pl nd.NO_NEIGHBOUR6 sl2 hsl2
          let s2 : ArrayLink := { s1 with nd := { s1.nd with cache := arrayMutBack s1.nd.cache sl2 } }
          have hc_val' : s2.nd.cache.val = s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
            change (arrayMutBack s1.nd.cache sl2).val = _; rw [hc_val, hne_f.2.1]
          have hr2 : ResCapInv s2 := ⟨hr.1.replace_nd hread hne_f.1 hc_val' (by rw [hne_f.2.2.1]; simp [isPendingNd, nd.NO_NEIGHBOUR6]),
            cacheNodup_set_zero hr.2.1 hc_val', by
              change s1.upward_notices.val ≤ 16
              rw [note_ns_evicted_spec, ok.injEq] at hne; rw [← hne]; exact hr.2.2⟩
          have hroom2 : s2.owed_up_len.val + pendingArpCount s2 + pendingNdCount s2 < 32 := by
            have hcnt : pendingNdCount s2 ≤ pendingNdCount s := by
              unfold pendingNdCount; rw [hc_val']
              have hparts : s.nd.cache.val = s.nd.cache.val.take pl.val ++ en :: s.nd.cache.val.drop (pl.val + 1) := by
                have hget : s.nd.cache.val[pl.val]'hpl8 = en := by
                  have := List.getElem?_eq_getElem hpl8; rw [hread, Option.some.injEq] at this; exact this.symm
                conv_lhs => rw [← List.take_append_drop pl.val s.nd.cache.val, List.drop_eq_getElem_cons hpl8, hget]
              have htake : (s.nd.cache.val.take pl.val).length = pl.val := by
                rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpl8)]
              have hupd : s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 =
                  s.nd.cache.val.take pl.val ++ nd.NO_NEIGHBOUR6 :: s.nd.cache.val.drop (pl.val + 1) := by
                conv_lhs => rw [hparts, List.set_append, htake, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
              rw [hupd]; conv_rhs => rw [hparts]
              simp only [List.countP_append, List.countP_cons]
              have hzero : isPendingNd nd.NO_NEIGHBOUR6 = false := by simp [isPendingNd, nd.NO_NEIGHBOUR6]
              rw [hzero]
              cases hpe : isPendingNd en <;> simp
            have hnb2 : pendingArpCount s2 = pendingArpCount s := by unfold pendingArpCount; exact congrArg (fun x => x.val.countP isPendingArp) hne_f.1
            have hup2 : s2.owed_up_len = s.owed_up_len := hne_f.2.2.1
            have hlt32 := hbcr.2
            rw [hup2, hnb2]; omega
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          rw [cache_len_ok, Std.bind_ok] at h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact ⟨hr2, by change s1.owed_len.val ≤ _; rw [hne_f.2.2.2]⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split_ifs at h
            · rw [ok.injEq] at h; subst h; exact ⟨hr2, by change s1.owed_len.val ≤ _; rw [hne_f.2.2.2]⟩
            · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              have hno_u : act.queued ≠ .Unreachable := by
                rw [LinkEffect.nud_step_none_send, ok.injEq, Prod.mk.injEq] at hnud
                rw [← hnud.2]; simp [LinkEffect.no_actions_eq]
              have hap := apply6_resCapInv hr2 hno_u (Or.inr hroom2) h
              exact ⟨hap.1, by have := hap.2.2.2; change s'.owed_len.val ≤ s1.owed_len.val at this; rw [hne_f.2.2.2] at this; exact this⟩
      · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
    · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
      · obtain ⟨bcr, hbcr, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
        | true =>
          simp only [↓reduceIte] at h
          rw [has_resolution_credit_spec s true (resCapInv_owed_up_len_le hr), ok.injEq, decide_eq_true_eq] at hbcr
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split_ifs at h
            · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
            · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              have hno_u : act.queued ≠ .Unreachable := by
                rw [LinkEffect.nud_step_none_send, ok.injEq, Prod.mk.injEq] at hnud
                rw [← hnud.2]; simp [LinkEffect.no_actions_eq]
              have hap := apply6_resCapInv hr hno_u (Or.inr (by have := hbcr.2; omega)) h
              exact ⟨hap.1, hap.2.2.2⟩

theorem resolve6_preserves_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    (hr : ResCapInv s) (h : discovery.Link.resolve6 Mem s now addr = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨bmc, -, h⟩ := result_bind_eq_ok h
  by_cases hskip : (decide (addr = 0#u128) || decide (addr = 1#u128) || bmc) = true
  · rw [ite_eq_left hskip, ok.injEq] at h; subst h; exact hr
  · rw [ite_eq_right hskip] at h
    obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
    have hr1 : ResCapInv s1 := by
      by_cases hge : now >= s.due
      · rw [ite_eq_left hge] at hs1; exact timers_preserves_resCapInv hr hs1
      · rw [ite_eq_right hge, ok.injEq] at hs1; subst hs1; exact hr
    exact (resolve6_now_preserves_resCapInv hr1 h).1

theorem prune_owed_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    (hr : ResCapInv s) (h : discovery.Link.prune_owed Mem s now = ok s') :
    ResCapInv s' := by
  have hloop0 : ∀ (m : Nat) (x y : ArrayLink) (sz k : Usize),
      x.owed_len.val - k.val ≤ m → ResCapInv x →
      discovery.Link.prune_owed_loop0 Mem x now sz k = ok
        (y.medium, y.receive_limit, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due) →
      ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y sz k hm hrx hl
      have hge : ¬ (k < x.owed_len) := by intro hlt; have : k.val < x.owed_len.val := hlt; omega
      rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hge, ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      rcases hl with ⟨_, _, _, _, _, _, _, _, hnb, _, _, _, _, hnd, _, _, _, _, _, houl, hun, _, _, _⟩
      exact resCapInv_frame hrx hnb.symm (congrArg nd.Nd.cache hnd.symm)
        (by rw [houl]) hun.symm
    | succ m ih =>
      intro x y sz k hm hrx hl
      by_cases hlt : k < x.owed_len
      · rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_left hlt] at hl
        obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
        have hx1_r : ResCapInv x1 ∧ x1.owed_len.val ≤ x.owed_len.val := by
          cases item with
          | Arp _ => simp only [ok.injEq] at hx1; subst hx1; exact ⟨hrx, le_refl _⟩
          | Nd _ =>
            dsimp only at hx1
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            split_ifs at hx1
            · exact resolve6_now_preserves_resCapInv hrx hx1
            · rw [ok.injEq] at hx1; subst hx1; exact ⟨hrx, le_refl _⟩
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hrok, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        have hltv : k.val < x.owed_len.val := hlt
        exact ih x1 y sz r (by omega) hx1_r.1 hl
      · rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hlt, ok.injEq] at hl
        simp only [Prod.mk.injEq] at hl
        rcases hl with ⟨_, _, _, _, _, _, _, _, hnb, _, _, _, _, hnd, _, _, _, _, _, houl, hun, _, _, _⟩
        exact resCapInv_frame hrx hnb.symm (congrArg nd.Nd.cache hnd.symm)
          (by rw [houl]) hun.symm
  unfold discovery.Link.prune_owed at h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := by
    split_ifs at hs1
    · exact timers_preserves_resCapInv hr hs1
    · rw [ok.injEq] at hs1; subst hs1; exact hr
  obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
  have he2 := expire_anycast_owed_fields hs2
  have hr2 : ResCapInv s2 := resCapInv_frame hr1 he2.1 (congrArg nd.Nd.cache he2.2.1) (by rw [he2.2.2.1]) he2.2.2.2
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨r, hr0, h⟩ := result_bind_eq_ok h
  rcases r with ⟨m, rl, a, t, i, a1, bc2, bl2, t1, nu_, nh_, i1, u, n, t2, i2, i3, a2, i4, i5, unot, i6, i7, i8⟩
  let s3 : ArrayLink := {
    medium := m, receive_limit := rl, address := a, addresses := t, addresses_len := i, ipv4_broadcasts := a1,
    broadcasts_capacity := bc2, broadcasts_len := bl2,
    neighbours := t1, neighbours_used := nu_, neighbour_hint := nh_, keep_ms := i1, unreachable_ms := u, nd := n, owed := t2, owed_start := i2, owed_len := i3,
    owed_up := a2, owed_up_start := i4, owed_up_len := i5, upward_notices := unot, now := i6, due := i7,
    arp_due := i8 }
  have hr3 : ResCapInv s3 := hloop0 s2.owed_len.val s2 s3 sl.len 0#usize (by simp) hr2 hr0
  simp only [uncurry_apply_pair] at h
  obtain ⟨t3, -, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame hr3 rfl rfl (le_refl _)

/-! ## Section 4: ND Receive (`discovery`) and ARP (`learn`, `arp`, `arp_frame`) -/

theorem entry_some_pending {s : ArrayLink} {addr : U128} {b : nd.Entry}
    (h : nd.Nd.entry Mem s.nd addr = ok (some b)) (hinc : b.reach = .Incomplete) :
    ∃ j < 8, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr := by
  obtain ⟨oe, hoe, hsome, -⟩ := LinkLayerNdWire.nd_entry_spec s.nd addr
  rw [h, ok.injEq] at hoe; subst hoe
  obtain ⟨hnz, j, hj, nb, hread, haddr, hen, hnf⟩ := hsome b rfl
  refine ⟨j, hj, nb, hread, ?_, haddr⟩
  unfold isPendingNd; rw [haddr, hnf, hen, hinc]; simp [hnz]

theorem advertised_preserves_resCapInv {s s' : ArrayLink} {now : U64} {target : U128}
    {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.advertised Mem s now target flags tlla = ok s') :
    ResCapInv s' := by
  have hna : ∀ (r sol ov : Bool) (hcf : Result discovery.Confirmed) (happly : (do
      let before ← nd.Nd.entry Mem s.nd target
      let (after1, actions) ← nd.na_update r sol ov tlla before
      let confirmed ← hcf
      discovery.Link.apply6 Mem s now target after1 actions confirmed) = ok s'), ResCapInv s' := by
    intro r sol ov hcf h1
    obtain ⟨before, hbef, h1⟩ := result_bind_eq_ok h1
    obtain ⟨⟨aft, act⟩, hupd, h1⟩ := result_bind_eq_ok h1
    obtain ⟨conf, -, h1⟩ := result_bind_eq_ok h1
    have hprops : act.queued ≠ .Unreachable ∧
        (∀ en, aft = some en → en.reach = .Incomplete → ∃ b, before = some b ∧ b.reach = .Incomplete) := by
      unfold nd.na_update at hupd
      cases before with
      | none =>
        rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
        exact ⟨by simp [LinkEffect.no_actions_eq], fun _ hc => by cases hc⟩
      | some b =>
        dsimp only at hupd
        obtain ⟨⟨ir, _⟩, -, hupd⟩ := result_bind_eq_ok hupd; simp only [uncurry_apply_pair] at hupd
        obtain ⟨rtrs, -, hupd⟩ := result_bind_eq_ok hupd
        obtain ⟨⟨rc, b1⟩, hrc, hupd⟩ := result_bind_eq_ok hupd; simp only [uncurry_apply_pair] at hupd
        cases hbrc : b.reach with
        | Incomplete =>
          rw [hbrc, ok.injEq, Prod.mk.injEq] at hrc; rcases hrc with ⟨rfl, rfl⟩
          simp only [↓reduceIte] at hupd
          unfold nd.na_incomplete at hupd
          cases tlla with
          | none =>
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨by simp [LinkEffect.no_actions_eq], fun _ _ _ => ⟨b, rfl, hbrc⟩⟩
          | some _ =>
            dsimp only at hupd
            obtain ⟨rch, -, hupd⟩ := result_bind_eq_ok hupd
            obtain ⟨_, -, hupd⟩ := result_bind_eq_ok hupd
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨(by intro hc; cases hc), fun _ _ _ => ⟨b, rfl, hbrc⟩⟩
        | Reachable | Stale | Delay | Probe =>
          rw [hbrc, ok.injEq, Prod.mk.injEq] at hrc; rcases hrc with ⟨rfl, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hupd
          unfold nd.na_complete at hupd
          obtain ⟨⟨en1, ch1⟩, hen1, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hen1_r : en1.reach = b.reach := by
            cases tlla with
            | none => rw [ok.injEq, Prod.mk.injEq] at hen1; rw [← hen1.1]; exact hbrc.symm
            | some _ =>
              dsimp only at hen1; obtain ⟨_, -, hen1⟩ := result_bind_eq_ok hen1
              rw [ok.injEq, Prod.mk.injEq] at hen1; rw [← hen1.1]; exact hbrc.symm
          obtain ⟨⟨en2, _⟩, hen2, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hen2_r : en2.reach = b.reach := by
            cases tlla <;> (rw [ok.injEq, Prod.mk.injEq] at hen2; rw [← hen2.1]; exact hen1_r)
          obtain ⟨act1, hact1, hupd⟩ := result_bind_eq_ok hupd
          have hno_u : act1.queued ≠ .Unreachable := by
            by_cases hcnd : ((¬ ov) && ch1) = true
            · rw [ite_eq_left hcnd, ok.injEq] at hact1; subst hact1; simp [LinkEffect.no_actions_eq]
            · rw [ite_eq_right hcnd, ok.injEq] at hact1; subst hact1; intro hc; cases hc
          obtain ⟨⟨_, rch⟩, hrch, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hrch_ni : rch ≠ .Incomplete := by
            by_cases hcnd : ((¬ ov) && ch1) = true
            · rw [ite_eq_left hcnd] at hrch
              obtain ⟨⟨r1, b2⟩, hr1, hrch⟩ := result_bind_eq_ok hrch
              simp only [uncurry_apply_pair] at hrch
              have hr1_eq : r1 = en2.reach := by
                cases h2 : en2.reach <;> rw [h2] at hr1 <;> (rw [ok.injEq, Prod.mk.injEq] at hr1; exact hr1.1.symm)
              obtain ⟨r2, hr2, hrch⟩ := result_bind_eq_ok hrch
              rw [ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]
              cases b2 with
              | true => simp only [↓reduceIte, ok.injEq] at hr2; subst hr2; intro hc; cases hc
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hr2; subst hr2; rw [hr1_eq, hen2_r, hbrc]; intro hc; cases hc
            · rw [ite_eq_right hcnd] at hrch
              cases sol with
              | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]; intro hc; cases hc
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hrch
                cases ch1 with
                | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]; intro hc; cases hc
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2, hen2_r, hbrc]; intro hc; cases hc
          obtain ⟨⟨_, _⟩, -, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          split_ifs at hupd
          · rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨hno_u, fun _ heq hinc => by cases heq; exact absurd hinc hrch_ni⟩
          · obtain ⟨_, -, hupd⟩ := result_bind_eq_ok hupd
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨hno_u, fun _ heq hinc => by cases heq; exact absurd hinc hrch_ni⟩
    exact (apply6_resCapInv hr hprops.1 (Or.inl fun en heq hinc => by
      obtain ⟨b, hb, hbinc⟩ := hprops.2 en heq hinc
      exact entry_some_pending (hb ▸ hbef) hbinc) h1).1
  unfold discovery.Link.advertised at h
  obtain ⟨at', -, h⟩ := result_bind_eq_ok h
  rcases flags with ⟨r, sol, ov⟩
  by_cases hlt : at' < s.nd.own_len
  · rw [ite_eq_left hlt] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, b0⟩, -, h⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases b0 with
    | true => simp only [↓reduceIte] at h; exact found_duplicate_preserves_resCapInv h hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | true => simp only [↓reduceIte, ok.injEq] at h; subst h; exact hr
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hna r sol ov _ h
  · rw [ite_eq_right hlt] at h; exact hna r sol ov _ h

theorem reclaim_unready_owed_fields {s s' : ArrayLink} {now : U64} {admitted : Bool}
    (h : discovery.Link.reclaim_unready_owed Mem s now = ok (admitted, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.upward_notices = s.upward_notices := by
  unfold discovery.Link.reclaim_unready_owed at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  by_cases hlt : s.owed_len < sl.len
  · rw [ite_eq_left hlt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt] at h
    obtain ⟨i1, -, h⟩ := result_bind_eq_ok h
    by_cases h1 : i1 < s.owed_len
    · rw [ite_eq_left h1, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right h1] at h
      by_cases hdue : now ≥ s.due
      · rw [ite_eq_left hdue] at h
        obtain ⟨i2, -, h⟩ := result_bind_eq_ok h
        by_cases h2 : i2 > 0#usize
        · rw [ite_eq_left h2, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right h2] at h
          obtain ⟨⟨_, s1⟩, hpop, h⟩ := result_bind_eq_ok h
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          let hf := pop_owed_fields hpop; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2⟩
      · rw [ite_eq_right hdue] at h
        obtain ⟨⟨_, s1⟩, hpop, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        let hf := pop_owed_fields hpop; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2⟩

theorem solicited_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {env : ndwire.Envelope} {target : U128} {slla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.solicited Mem s now env target slla = ok s') :
    ResCapInv s' := by
  have hns_props : ∀ (bef aft : Option nd.Entry), nd.ns_learn env.source slla bef = ok aft →
      ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
    intro bef aft hlrn en heq hinc
    unfold nd.ns_learn at hlrn
    split_ifs at hlrn
    · rw [ok.injEq] at hlrn; subst hlrn; exact ⟨en, heq, hinc⟩
    · cases slla with
      | none => rw [ok.injEq] at hlrn; subst hlrn; exact ⟨en, heq, hinc⟩
      | some _ =>
        cases bef with
        | none => rw [ok.injEq] at hlrn; subst hlrn; cases heq; cases hinc
        | some b =>
          dsimp only at hlrn
          obtain ⟨_, -, hlrn⟩ := result_bind_eq_ok hlrn
          split_ifs at hlrn
          · rw [ok.injEq] at hlrn; rw [← hlrn] at heq; cases heq; exact ⟨en, rfl, hinc⟩
          · rw [ok.injEq] at hlrn; rw [← hlrn] at heq; cases heq; cases hinc
  have hreply : ∀ (s1 : ArrayLink) (anyc : Bool) (aw : When) (drop : U128 → Result ArrayLink),
      ResCapInv s1 →
      (∀ d x, drop d = ok x → ResCapInv x) →
      (do
        let reply ← nd.na_reply false s1.address env.source env.destination target anyc false true
        let (self3, to1, target_link) ←
          if reply.destination = nd.ALL_NODES then do
            let to2 ← nd.group_link nd.ALL_NODES
            ok (s1, to2, ndwire.TargetLink.Known)
          else do
            let o ← nd.Nd.resolved Mem s1.nd reply.destination
            match o with
            | none =>
              let self4 ← drop reply.destination
              let self5 ← discovery.Link.resolve6 Mem self4 now reply.destination
              ok (self5, Array.repeat 6#usize 0#u8, ndwire.TargetLink.Resolve)
            | some link => ok (s1, link, ndwire.TargetLink.Known)
        let option ← if core.option.Option.is_some reply.tlla then ok ndwire.LinkOption.Target else ok ndwire.LinkOption.Nothing
        let (_, self4) ← discovery.Link.owe_nd Mem self3
          { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target,
            source := target, destination := reply.destination, «to» := to1, option,
            anycast_at := aw, target_link }
        ok self4) = ok s' → ResCapInv s' := by
    intro s1 anyc aw drop hr1 hdrop h1
    obtain ⟨reply, -, h1⟩ := result_bind_eq_ok h1
    obtain ⟨⟨s3, _, _⟩, hs3, h1⟩ := result_bind_eq_ok h1
    have hr3 : ResCapInv s3 := by
      split_ifs at hs3
      · obtain ⟨_, -, hs3⟩ := result_bind_eq_ok hs3
        rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]; exact hr1
      · obtain ⟨o, -, hs3⟩ := result_bind_eq_ok hs3
        cases o with
        | none =>
          dsimp only at hs3
          obtain ⟨s4, hs4, hs3⟩ := result_bind_eq_ok hs3
          have hr4 : ResCapInv s4 := hdrop reply.destination s4 hs4
          obtain ⟨s5, hs5, hs3⟩ := result_bind_eq_ok hs3
          rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]
          exact resolve6_preserves_resCapInv hr4 hs5
        | some _ => rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]; exact hr1
    simp only [uncurry_apply_pair] at h1
    obtain ⟨_, -, h1⟩ := result_bind_eq_ok h1
    obtain ⟨⟨_, s4⟩, how, h1⟩ := result_bind_eq_ok h1
    simp only [uncurry_apply_pair, ok.injEq] at h1; subst h1
    have ho := owe_nd_fields how
    exact resCapInv_frame hr3 ho.1 (congrArg nd.Nd.cache ho.2.1) (by rw [ho.2.2.1]) ho.2.2.2
  unfold discovery.Link.solicited at h
  obtain ⟨at', -, h⟩ := result_bind_eq_ok h
  by_cases heq : at' = s.nd.own_len
  · rw [ite_eq_left heq, ok.injEq] at h; subst h; exact hr
  · rw [ite_eq_right heq] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨own, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, b0⟩, -, h⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | true => simp only [↓reduceIte] at h; exact found_duplicate_preserves_resCapInv h (resCapInv_frame hr rfl rfl (le_refl _))
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact resCapInv_frame hr rfl rfl (le_refl _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨o_adm, s_adm⟩, hadm, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        have hadm_props : ResCapInv s_adm ∧
            (∀ full aft, o_adm = some (full, aft) →
              ∀ en, aft = some en → en.reach = .Incomplete →
              ∃ j < 8, ∃ nb, s_adm.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = env.source) := by
          unfold discovery.Link.admit_solicited at hadm
          obtain ⟨_, -, hadm⟩ := result_bind_eq_ok hadm
          obtain ⟨s1, hs1, hadm⟩ := result_bind_eq_ok hadm
          have hr1 : ResCapInv s1 := by
            split_ifs at hs1
            · exact prune_owed_preserves_resCapInv hr hs1
            · rw [ok.injEq] at hs1; subst hs1; exact hr
          obtain ⟨bef, hbef, hadm⟩ := result_bind_eq_ok hadm
          obtain ⟨aft, haft, hadm⟩ := result_bind_eq_ok hadm
          obtain ⟨sl1, -, hadm⟩ := result_bind_eq_ok hadm
          by_cases hfull : s1.owed_len = sl1.len
          · rw [ite_eq_left hfull] at hadm
            obtain ⟨⟨b_rep, s2⟩, hrep, hadm⟩ := result_bind_eq_ok hadm
            have hr2_f := replace_pending_reply_fields hrep
            have hr2 : ResCapInv s2 := resCapInv_frame hr1 hr2_f.1 (congrArg nd.Nd.cache hr2_f.2.1) (by rw [hr2_f.2.2.1]) hr2_f.2.2.2
            simp only [uncurry_apply_pair] at hadm
            cases b_rep with
            | true =>
              simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hadm
              rcases hadm with ⟨rfl, rfl⟩
              refine ⟨hr2, fun _ _ hopt en heq hinc => ?_⟩
              cases hopt
              obtain ⟨b, hb, hbinc⟩ := hns_props bef aft haft en heq hinc
              rw [hr2_f.2.1]
              exact entry_some_pending (hb ▸ hbef) hbinc
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hadm
              obtain ⟨⟨b_rec, s3⟩, hrec, hadm⟩ := result_bind_eq_ok hadm
              have hr3_f := reclaim_unready_owed_fields hrec
              have hr3 : ResCapInv s3 := resCapInv_frame hr2 hr3_f.1 (congrArg nd.Nd.cache hr3_f.2.1) (by rw [hr3_f.2.2.1]) hr3_f.2.2.2
              simp only [uncurry_apply_pair] at hadm
              cases b_rec with
              | true =>
                simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hadm
                rcases hadm with ⟨rfl, rfl⟩
                refine ⟨hr3, fun _ _ hopt en heq hinc => ?_⟩
                cases hopt
                obtain ⟨b, hb, hbinc⟩ := hns_props bef aft haft en heq hinc
                rw [hr3_f.2.1, hr2_f.2.1]
                exact entry_some_pending (hb ▸ hbef) hbinc
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hadm
                rcases hadm with ⟨rfl, rfl⟩
                exact ⟨hr3, fun _ _ hopt => by cases hopt⟩
          · rw [ite_eq_right hfull, ok.injEq, Prod.mk.injEq] at hadm
            rcases hadm with ⟨rfl, rfl⟩
            refine ⟨hr1, fun _ _ hopt en heq hinc => ?_⟩
            cases hopt
            obtain ⟨b, hb, hbinc⟩ := hns_props bef aft haft en heq hinc
            exact entry_some_pending (hb ▸ hbef) hbinc
        cases o_adm with
        | none => rw [ok.injEq] at h; subst h; exact hadm_props.1
        | some p =>
          rcases p with ⟨full, aft⟩
          obtain ⟨s2, hap, h⟩ := result_bind_eq_ok h
          have hr2 : ResCapInv s2 :=
            (apply6_resCapInv hadm_props.1 (by simp [LinkEffect.no_actions_eq])
              (Or.inl fun en heq hinc => hadm_props.2 full aft rfl en heq hinc) hap).1
          cases full with
          | true =>
            cases hac : own.anycast <;> (
              simp only [hac, ↓reduceIte, Bool.false_eq_true] at h
              exact hreply s2 _ _ (fun _ => ok s2) hr2 (fun _ _ hx => by rw [ok.injEq] at hx; subst hx; exact hr2) h)
          | false =>
            cases hac : own.anycast <;> (
              simp only [hac, ↓reduceIte, Bool.false_eq_true] at h
              exact hreply s2 _ _ (fun d => discovery.Link.drop_oldest_unresolved Mem s2 d) hr2
                (fun d x hx => by have hd := drop_oldest_unresolved_fields hx; exact resCapInv_frame hr2 hd.1 (congrArg nd.Nd.cache hd.2.1) (by rw [hd.2.2.1]) hd.2.2.2) h)

end LinkLayerResCap
