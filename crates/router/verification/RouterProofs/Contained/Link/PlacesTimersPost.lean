import RouterProofs.Contained.Link.PlacesTimersFrame

/-! # Post-timer Neighbor Cache postcondition on `Places`

Proves `places_timers_cache_post`: whenever `discovery::Link::timers` finishes
at `t1` with unique non-zero cache addresses and room in `owed_up`
(`t1.owed_up_len.val < 32`), every surviving pending IPv6 row `n` has:
1. if `n.want_ns = .Nothing`, then `¬ (n.deadline.val ≤ now.val ∧ n.since.val + t1.nd.retrans_ms.val ≤ now.val)`,
2. if `n.want_ns ≠ .Nothing`, `assigned_source = 0`, and `has_tentative = false`, then `when_elapsed n.ns_spaced_from now t1.nd.retrans_ms = ok false`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

private theorem places_timers_loop1_step_body {st s1 : PLink} {now : U64} {place : Usize} {row : nd.Neighbour6}
    (hlt8 : place.val < 8) (hget : st.nd.cache.val[place.val]? = some row)
    (hs1 : (if (row.address != 0#u128) = true then do
      let (s1w, b) ← match row.want_ns with
        | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
        | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
        | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
      let s2 ← if (b && decide (row.deadline ≤ now)) = true then
          discovery.Link.neighbour_timer placesMem st now ({ row with want_ns := s1w } : nd.Neighbour6)
        else ok st
      discovery.Link.unsendable6 placesMem s2 now place
     else ok st) = ok s1) :
    st.owed_up_len.val ≤ s1.owed_up_len.val ∧
    s1.nd.own = st.nd.own ∧ s1.nd.own_len = st.nd.own_len ∧ s1.nd.retrans_ms = st.nd.retrans_ms ∧
    (∀ m < 8, ∀ r0 r1, st.nd.cache.val[m]? = some r0 → s1.nd.cache.val[m]? = some r1 →
      r1.address = r0.address ∨ r1.address = 0#u128) ∧
    (∀ m < 8, m ≠ place.val → s1.nd.cache.val[m]? ≠ st.nd.cache.val[m]? →
      m < place.val ∧ row.address ≠ 0#u128 ∧ row.want_ns = .Nothing ∧
      st.nd.cache.val[m]?.map (·.address) = some row.address ∧
      (∀ i < m, ∀ ri, st.nd.cache.val[i]? = some ri → ri.address ≠ row.address) ∧
      s1.nd.cache.val[place.val]? = some row) ∧
    (s1.owed_up_len.val < 32 → ∀ n, s1.nd.cache.val[place.val]? = some n → isPending6 n = true →
      (n.want_ns = .Nothing → ¬ (n.deadline.val ≤ now.val ∧ n.since.val + s1.nd.retrans_ms.val ≤ now.val) ∨
        ∃ at' < place.val, ∃ ra, s1.nd.cache.val[at']? = some ra ∧ ra.address = n.address) ∧
      (n.want_ns ≠ .Nothing →
        nd.Nd.assigned_source placesMem s1.nd = ok 0#u128 →
        (nd.Nd.has_tentative placesMem s1.nd = ok false →
          when_elapsed n.ns_spaced_from now s1.nd.retrans_ms = ok false) ∧
        (nd.Nd.has_tentative placesMem s1.nd = ok true →
          when_elapsed n.ns_spaced_from now s1.nd.retrans_ms = ok false ∨
            now.val < LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal s1.nd.retrans_ms.val))) := by
  have h8v : (8#usize).val = 8 := rfl
  by_cases hne0 : row.address ≠ 0#u128
  · rw [ite_eq_left (bne_iff_ne.mpr hne0)] at hs1
    obtain ⟨⟨s1w, b⟩, hsb, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
    have hsb_eq : s1w = row.want_ns ∧ (b = true ↔ row.want_ns = .Nothing) := by
      cases hw : row.want_ns <;> rw [hw] at hsb <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb <;> simp
    obtain ⟨s2, hs2, huns⟩ := Library.bind_ok_inv hs1
    have h2 : st.owed_up_len.val ≤ s2.owed_up_len.val ∧
        s2.nd.own = st.nd.own ∧ s2.nd.own_len = st.nd.own_len ∧ s2.nd.retrans_ms = st.nd.retrans_ms ∧
        (∀ m < 8, ∀ r0 r2, st.nd.cache.val[m]? = some r0 → s2.nd.cache.val[m]? = some r2 →
          r2.address = r0.address ∨ r2.address = 0#u128) ∧
        (∀ m < 8, m ≠ place.val → s2.nd.cache.val[m]? ≠ st.nd.cache.val[m]? →
          m < place.val ∧ row.want_ns = .Nothing ∧
          st.nd.cache.val[m]?.map (·.address) = some row.address ∧
          (∀ i < m, ∀ ri, st.nd.cache.val[i]? = some ri → ri.address ≠ row.address) ∧
          s2.nd.cache.val[place.val]? = some row) ∧
        (s2.owed_up_len.val < 32 → ∀ n, s2.nd.cache.val[place.val]? = some n → isPending6 n = true →
          n.want_ns = .Nothing → ¬ (n.deadline.val ≤ now.val ∧ n.since.val + s2.nd.retrans_ms.val ≤ now.val) ∨
            ∃ at' < place.val, ∃ ra, s2.nd.cache.val[at']? = some ra ∧ ra.address = n.address) := by
      by_cases hcond : (b && decide (row.deadline ≤ now)) = true
      · rw [ite_eq_left hcond] at hs2
        rw [show ({ row with want_ns := s1w } : nd.Neighbour6) = row by rw [hsb_eq.1]] at hs2
        have hcp := Bool.and_eq_true _ _ |>.mp hcond
        have hrow_wn : row.want_ns = .Nothing := hsb_eq.2.mp hcp.1
        unfold discovery.Link.neighbour_timer at hs2
        cases hrf : row.failed with
        | true =>
          rw [hrf, ite_eq_left rfl] at hs2
          obtain ⟨at', hpl, hs2⟩ := Library.bind_ok_inv hs2
          rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hs2
          obtain ⟨_, hfound, hprev⟩ := Top.places_nd_place_spec hpl
          have hle_pl : at'.val ≤ place.val := by
            by_contra hgt; exact hprev hne0 place.val (by omega) row hget rfl
          rw [ite_eq_left (show at' < 8#usize by scalar_tac)] at hs2
          obtain ⟨_, how, hown, hownl, hret, hc2⟩ := places_forget6_now_and_fields hs2
          refine ⟨by rw [how], hown, hownl, hret,
            fun m _ r0 r2 h0 h2' => by
              by_cases hm : m = at'.val
              · subst hm; rw [hc2, List.getElem?_set_self (by rw [st.nd.cache.property]; omega)] at h2'
                obtain rfl := Option.some.inj h2'; exact Or.inr (by simp [LinkEffect.no_neighbour6_eq])
              · rw [hc2, List.getElem?_set_ne (Ne.symm hm), h0] at h2'; obtain rfl := Option.some.inj h2'; exact Or.inl rfl,
            fun m _ hm_ne hdiff => by
              have hm_eq : m = at'.val := by
                by_contra hne; exact hdiff (by rw [hc2, List.getElem?_set_ne (Ne.symm hne)])
              subst hm_eq
              exact ⟨by omega, hrow_wn, (hfound (by omega)).2, hprev hne0,
                by rw [hc2, List.getElem?_set_ne hm_ne, hget]⟩,
            fun _ n hn hp => by
              by_cases hat_eq : at'.val = place.val
              · rw [hc2, hat_eq, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hlt8)] at hn
                obtain rfl := Option.some.inj hn; rw [isPending6_no_neighbour6] at hp; cases hp
              · rw [hc2, List.getElem?_set_ne hat_eq, hget] at hn; obtain rfl := Option.some.inj hn
                have := ((isPending6_eq_true row).mp hp).2.1; rw [hrf] at this; cases this⟩
        | false =>
          rw [hrf, ite_eq_right Bool.false_ne_true] at hs2
          have hdone_same : s2 = st →
              st.owed_up_len.val ≤ s2.owed_up_len.val ∧ s2.nd.own = st.nd.own ∧
              s2.nd.own_len = st.nd.own_len ∧ s2.nd.retrans_ms = st.nd.retrans_ms ∧
              (∀ m < 8, ∀ r0 r2, st.nd.cache.val[m]? = some r0 → s2.nd.cache.val[m]? = some r2 →
                r2.address = r0.address ∨ r2.address = 0#u128) ∧
              (∀ m < 8, m ≠ place.val → s2.nd.cache.val[m]? ≠ st.nd.cache.val[m]? →
                m < place.val ∧ row.want_ns = .Nothing ∧
                st.nd.cache.val[m]?.map (·.address) = some row.address ∧
                (∀ i < m, ∀ ri, st.nd.cache.val[i]? = some ri → ri.address ≠ row.address) ∧
                s2.nd.cache.val[place.val]? = some row) := by
            rintro rfl
            exact ⟨le_refl _, rfl, rfl, rfl,
              fun _ _ _ _ h0 h2' => by rw [h0] at h2'; exact Or.inl (congrArg _ (Option.some.inj h2').symm),
              fun _ _ _ hd => absurd rfl hd⟩
          have hdone_app : ∀ {after actions},
              discovery.Link.apply6 placesMem st now row.address after actions .No = ok s2 →
              st.owed_up_len.val ≤ s2.owed_up_len.val ∧ s2.nd.own = st.nd.own ∧
              s2.nd.own_len = st.nd.own_len ∧ s2.nd.retrans_ms = st.nd.retrans_ms ∧
              (∀ m < 8, ∀ r0 r2, st.nd.cache.val[m]? = some r0 → s2.nd.cache.val[m]? = some r2 →
                r2.address = r0.address ∨ r2.address = 0#u128) ∧
              (∀ m < 8, m ≠ place.val → s2.nd.cache.val[m]? ≠ st.nd.cache.val[m]? →
                m < place.val ∧ row.want_ns = .Nothing ∧
                st.nd.cache.val[m]?.map (·.address) = some row.address ∧
                (∀ i < m, ∀ ri, st.nd.cache.val[i]? = some ri → ri.address ≠ row.address) ∧
                s2.nd.cache.val[place.val]? = some row) ∧
              ∃ at' : Usize, nd.Nd.place placesMem st.nd row.address = ok at' ∧ at'.val ≤ place.val ∧
                (∀ m, m ≠ at'.val → s2.nd.cache.val[m]? = st.nd.cache.val[m]?) ∧
                (s2.owed_up_len.val < 32 → actions.queued = .Unreachable →
                  ∀ r, s2.nd.cache.val[at'.val]? = some r → r.failed = true ∧ r.address = row.address) ∧
                (actions.queued ≠ .Unreachable → after = none →
                  ∀ r, s2.nd.cache.val[at'.val]? = some r → r.address = 0#u128 ∨ r.failed = true) ∧
                (actions.queued ≠ .Unreachable → ∀ en, after = some en →
                  ∀ r, s2.nd.cache.val[at'.val]? = some r →
                    r.address = row.address ∧ r.entry = en ∧ r.failed = false ∧
                    (actions.solicit ≠ .Nothing → r.want_ns ≠ .Nothing)) := by
            intro after actions happ
            obtain ⟨_, hmo, hown, hownl, hret⟩ := places_apply6_mono_fields happ
            obtain ⟨at', hpl, hle_pl, hoth, haddr_at, hunr, hnone, hkept⟩ :=
              places_apply6_existing_slot hlt8 hget rfl hne0 happ
            obtain ⟨_, hfound, hprev⟩ := Top.places_nd_place_spec hpl
            refine ⟨hmo, hown, hownl, hret,
              fun m _ r0 r2 h0 h2' => by
                by_cases hm : m = at'.val
                · subst hm; rcases haddr_at r2 h2' with ha | ha
                  · have hmap := (hfound (by omega)).2; rw [h0] at hmap; dsimp only [Option.map] at hmap
                    exact Or.inl (ha.trans (Option.some.inj hmap).symm)
                  · exact Or.inr ha
                · rw [hoth m hm, h0] at h2'; exact Or.inl (congrArg _ (Option.some.inj h2').symm),
              fun m _ hm_ne hdiff => by
                have hm_eq : m = at'.val := by by_contra hne; exact hdiff (hoth m hne)
                subst hm_eq
                exact ⟨by omega, hrow_wn, (hfound (by omega)).2, hprev hne0,
                  (hoth place.val (Ne.symm hm_ne)).trans hget⟩,
              at', hpl, hle_pl, hoth, hunr, hnone, hkept⟩
          cases hrc : row.entry.reach with
          | Incomplete =>
            rw [hrc] at hs2; dsimp only at hs2
            obtain ⟨bel, hbel, hs2⟩ := Library.bind_ok_inv hs2
            cases bel with
            | false =>
              rw [ite_eq_right Bool.false_ne_true] at hs2; obtain rfl := Library.ok_inj hs2
              have hb := hdone_same rfl
              refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
                fun _ n hn _ _ => Or.inl fun ⟨_, hle'⟩ => ?_⟩
              rw [hget] at hn; obtain rfl := Option.some.inj hn
              rw [LinkLayerState.elapsed_spec] at hbel
              have : decide (row.since.val + st.nd.retrans_ms.val ≤ now.val) = false := Library.ok_inj hbel
              simp [hle'] at this
            | true =>
              rw [ite_eq_left rfl] at hs2
              obtain ⟨⟨after, actions⟩, hnud, hs2⟩ := Library.bind_ok_inv hs2; simp only [Std.uncurry_apply_pair] at hs2
              obtain ⟨h1', h2', h3', h4', h5', h6', at', _, hle_pl, hoth, hunr, _, hkept⟩ := hdone_app hs2
              refine ⟨h1', h2', h3', h4', h5', h6', fun hlt32 n hn hp hwn => ?_⟩
              cases (LinkEffect.nud_step_effect (some row.entry) (.RetransTimeout row.sent) (after, actions)).mp hnud with
              | retrans hrt =>
                cases (LinkEffect.retrans_timeout_effect row.entry row.sent (after, actions)).mp hrt with
                | incompleteResend _ _ hsol =>
                  rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol
                  by_cases hat_eq : at'.val = place.val
                  · have hkp := hkept (by simp [LinkEffect.no_actions_eq]) row.entry rfl n (hat_eq ▸ hn)
                    exact absurd hwn (hkp.2.2.2 (by intro hc; cases hc))
                  · obtain ⟨ra, hra⟩ : ∃ ra, s2.nd.cache.val[at'.val]? = some ra := by
                      have hlt' : at'.val < s2.nd.cache.val.length := by rw [s2.nd.cache.property]; omega
                      exact ⟨_, List.getElem?_eq_getElem hlt'⟩
                    have hkp := hkept (by simp [LinkEffect.no_actions_eq]) row.entry rfl ra hra
                    rw [hoth place.val (Ne.symm hat_eq), hget] at hn; obtain rfl := Option.some.inj hn
                    exact Or.inr ⟨at'.val, by omega, ra, hra, hkp.1⟩
                | incompleteUnreachable _ _ =>
                  by_cases hat_eq : at'.val = place.val
                  · have hf := hunr hlt32 rfl n (hat_eq ▸ hn)
                    have := ((isPending6_eq_true n).mp hp).2.1; rw [hf.1] at this; cases this
                  · obtain ⟨ra, hra⟩ : ∃ ra, s2.nd.cache.val[at'.val]? = some ra := by
                      have hlt' : at'.val < s2.nd.cache.val.length := by rw [s2.nd.cache.property]; omega
                      exact ⟨_, List.getElem?_eq_getElem hlt'⟩
                    have hf := hunr hlt32 rfl ra hra
                    rw [hoth place.val (Ne.symm hat_eq), hget] at hn; obtain rfl := Option.some.inj hn
                    exact Or.inr ⟨at'.val, by omega, ra, hra, hf.2⟩
                | idle hid => rcases hid with hc | hc | hc <;> rw [hrc] at hc <;> cases hc
                | probeResend hc _ _ | probeUnreachable hc _ => rw [hrc] at hc; cases hc
          | Reachable | Stale | Delay | Probe =>
            have hnot_inc : row.entry.reach ≠ .Incomplete := by rw [hrc]; intro hc; cases hc
            have hfin_noninc : ∀ {span : U64} {ev : nd.Event} (hs2' : (do
                let b0 ← elapsed now row.since span
                if b0 = true then do
                  let (a, act) ← nd.nud_step (some row.entry) ev
                  discovery.Link.apply6 placesMem st now row.address a act .No
                else ok st) = ok s2),
                (∀ a act, nd.nud_step (some row.entry) ev = ok (a, act) →
                  ∀ en, a = some en → en.reach ≠ .Incomplete) →
                st.owed_up_len.val ≤ s2.owed_up_len.val ∧ s2.nd.own = st.nd.own ∧
                s2.nd.own_len = st.nd.own_len ∧ s2.nd.retrans_ms = st.nd.retrans_ms ∧
                (∀ m < 8, ∀ r0 r2, st.nd.cache.val[m]? = some r0 → s2.nd.cache.val[m]? = some r2 →
                  r2.address = r0.address ∨ r2.address = 0#u128) ∧
                (∀ m < 8, m ≠ place.val → s2.nd.cache.val[m]? ≠ st.nd.cache.val[m]? →
                  m < place.val ∧ row.want_ns = .Nothing ∧
                  st.nd.cache.val[m]?.map (·.address) = some row.address ∧
                  (∀ i < m, ∀ ri, st.nd.cache.val[i]? = some ri → ri.address ≠ row.address) ∧
                  s2.nd.cache.val[place.val]? = some row) ∧
                (s2.owed_up_len.val < 32 → ∀ n, s2.nd.cache.val[place.val]? = some n → isPending6 n = true →
                  n.want_ns = .Nothing → ¬ (n.deadline.val ≤ now.val ∧ n.since.val + s2.nd.retrans_ms.val ≤ now.val) ∨
                    ∃ at' < place.val, ∃ ra, s2.nd.cache.val[at']? = some ra ∧ ra.address = n.address) := by
              intro span ev hs2' hni
              obtain ⟨bel, _, hs2'⟩ := Library.bind_ok_inv hs2'
              cases bel with
              | false =>
                rw [ite_eq_right Bool.false_ne_true] at hs2'; obtain rfl := Library.ok_inj hs2'
                have hb := hdone_same rfl
                refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, fun _ n hn hp => ?_⟩
                rw [hget] at hn; obtain rfl := Option.some.inj hn
                exact absurd ((isPending6_eq_true row).mp hp).2.2 hnot_inc
              | true =>
                rw [ite_eq_left rfl] at hs2'
                obtain ⟨⟨after, actions⟩, hnud, hs2'⟩ := Library.bind_ok_inv hs2'; simp only [Std.uncurry_apply_pair] at hs2'
                obtain ⟨h1', h2', h3', h4', h5', h6', at', _, _, hoth, hunr, hnone, hkept⟩ := hdone_app hs2'
                refine ⟨h1', h2', h3', h4', h5', h6', fun hlt32 n hn hp => ?_⟩
                by_cases hat_eq : at'.val = place.val
                · by_cases hu : actions.queued = .Unreachable
                  · have hf := hunr hlt32 hu n (hat_eq ▸ hn)
                    have := ((isPending6_eq_true n).mp hp).2.1; rw [hf.1] at this; cases this
                  · cases after with
                    | none =>
                      rcases hnone hu rfl n (hat_eq ▸ hn) with ha0 | hf
                      · exact absurd ha0 ((isPending6_eq_true n).mp hp).1
                      · exact absurd hf (by rw [((isPending6_eq_true n).mp hp).2.1]; decide)
                    | some en =>
                      have hkp := hkept hu en rfl n (hat_eq ▸ hn)
                      have hinc := ((isPending6_eq_true n).mp hp).2.2
                      rw [hkp.2.1] at hinc; exact absurd hinc (hni (some en) actions hnud en rfl)
                · rw [hoth place.val (Ne.symm hat_eq), hget] at hn; obtain rfl := Option.some.inj hn
                  exact absurd ((isPending6_eq_true row).mp hp).2.2 hnot_inc
            rw [hrc] at hs2; dsimp only at hs2
            first
            | (obtain rfl := Library.ok_inj hs2; have hb := hdone_same rfl
               exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, fun _ n hn hp => by
                 rw [hget] at hn; obtain rfl := Option.some.inj hn; exact absurd ((isPending6_eq_true row).mp hp).2.2 hnot_inc⟩)
            | exact hfin_noninc hs2 (fun a act hnud en hen => by
                have hrun := (LinkEffect.nud_step_effect (some row.entry) _ (a, act)).mp hnud
                first
                | cases hrun with
                  | reachableStale _ hst =>
                    rw [LinkEffect.in_state_eq] at hst; obtain rfl := Library.ok_inj hst; obtain rfl := Option.some.inj hen; intro hc; cases hc
                  | reachableSame _ hsame =>
                    rw [LinkEffect.same_eq] at hsame; obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hsame); obtain rfl := Option.some.inj hen; exact hnot_inc
                | cases hrun with
                  | delayProbe _ hst _ =>
                    rw [LinkEffect.in_state_eq] at hst; obtain rfl := Library.ok_inj hst; obtain rfl := Option.some.inj hen; intro hc; cases hc
                  | delaySame _ hsame =>
                    rw [LinkEffect.same_eq] at hsame; obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hsame); obtain rfl := Option.some.inj hen; exact hnot_inc
                | cases hrun with
                  | retrans hrt =>
                    cases (LinkEffect.retrans_timeout_effect row.entry row.sent (a, act)).mp hrt with
                    | probeResend _ _ _ => obtain rfl := Option.some.inj hen; exact hnot_inc
                    | probeUnreachable _ _ => cases hen
                    | idle hid => rcases hid with hc | hc | hc <;> rw [hrc] at hc <;> cases hc
                    | incompleteResend hc _ _ | incompleteUnreachable hc _ => rw [hrc] at hc; cases hc)
      · rw [ite_eq_right hcond] at hs2; obtain rfl := Library.ok_inj hs2
        refine ⟨le_refl _, rfl, rfl, rfl,
          fun _ _ _ _ h0 h2' => by rw [h0] at h2'; exact Or.inl (congrArg _ (Option.some.inj h2').symm),
          fun _ _ _ hd => absurd rfl hd,
          fun _ n hn _ hwn => Or.inl fun ⟨hdl, _⟩ => by
            rw [hget] at hn; obtain rfl := Option.some.inj hn
            apply hcond; simp [hsb_eq.2.mpr hwn, UScalar.le_equiv, hdl]⟩
    obtain ⟨r2, hget2, hrun_u⟩ := Top.places_unsendable6_run huns
    cases hrun_u with
    | stays hnotuc =>
      refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
        fun m hm hne hd => let ⟨a, b, c, d, e⟩ := h2.2.2.2.2.2.1 m hm hne hd; ⟨a, hne0, b, c, d, e⟩,
        fun hlt32 n hn hp => ⟨h2.2.2.2.2.2.2 hlt32 n hn hp, fun hwn hsrc0 => by
          rw [hget2] at hn; obtain rfl := Option.some.inj hn
          have hwe_ok : ∃ b, when_elapsed r2.ns_spaced_from now s1.nd.retrans_ms = ok b := by
            rw [LinkLayerState.when_elapsed_spec]; exact ⟨_, rfl⟩
          obtain ⟨bwe, hbwe⟩ := hwe_ok
          refine ⟨fun htentf => ?_, fun htentt => ?_⟩
          · cases bwe with
            | false => exact hbwe
            | true => exact False.elim (hnotuc ⟨hwn, hsrc0, hbwe, .inl htentf⟩)
          · cases bwe with
            | false => exact Or.inl hbwe
            | true =>
              right; by_contra hnot
              exact hnotuc ⟨hwn, hsrc0, hbwe, .inr ⟨htentt, Nat.le_of_not_lt hnot⟩⟩⟩⟩
    | full _ hgive =>
      cases (LinkEffect.no_source_place_effect placesMem s1 _ false s1).mp hgive with
      | resolving _ _ hcap hqu =>
        have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s1))
        subst hcap32
        cases (LinkEffect.queue_up_effect placesMem s1 _ 32#usize false s1).mp hqu with
        | full hfull =>
          have h32 : (32#usize).val = 32 := rfl
          exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
            fun m hm hne hd => let ⟨a, b, c, d, e⟩ := h2.2.2.2.2.2.1 m hm hne hd; ⟨a, hne0, b, c, d, e⟩,
            fun hlt32 => by exfalso; omega⟩
    | @ends s3 _ huc hgive hforg =>
      have hg : s2.owed_up_len.val ≤ s3.owed_up_len.val ∧ s3.nd = s2.nd := by
        cases (LinkEffect.no_source_place_effect placesMem s2 _ true s3).mp hgive with
        | idle => exact ⟨le_refl _, rfl⟩
        | resolving _ _ _ hqu =>
          cases (LinkEffect.queue_up_effect placesMem s2 _ _ true s3).mp hqu with
          | @queued _ _ len _ _ _ _ _ _ _ _ hcnt => exact ⟨by dsimp only; omega, rfl⟩
      obtain ⟨_, how, hown, hownl, hret, hc1⟩ := places_forget6_now_and_fields hforg
      rw [hg.2] at hown hownl hret hc1
      refine ⟨by rw [how]; exact le_trans h2.1 hg.1, hown.trans h2.2.1, hownl.trans h2.2.2.1, hret.trans h2.2.2.2.1,
        fun m hm r0 r1 h0 h1 => by
          by_cases hmeq : m = place.val
          · subst hmeq; rw [hc1, List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hlt8)] at h1
            obtain rfl := Option.some.inj h1; exact Or.inr (by simp [LinkEffect.no_neighbour6_eq])
          · rw [hc1, List.getElem?_set_ne (Ne.symm hmeq)] at h1
            exact h2.2.2.2.2.1 m hm r0 r1 h0 h1,
        fun m hm hne hdiff => by
          rw [hc1, List.getElem?_set_ne (Ne.symm hne)] at hdiff
          obtain ⟨a, b, c, d, e⟩ := h2.2.2.2.2.2.1 m hm hne hdiff
          rw [hget2] at e; obtain rfl := Option.some.inj e
          exact absurd b huc.1,
        fun _ n hn hp => by
          rw [hc1, List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hlt8)] at hn
          obtain rfl := Option.some.inj hn; rw [isPending6_no_neighbour6] at hp; cases hp⟩
  · rw [ite_eq_right (by simp [hne0])] at hs1; obtain rfl := Library.ok_inj hs1
    exact ⟨le_refl _, rfl, rfl, rfl,
      fun _ _ _ _ h0 h1 => by rw [h0] at h1; exact Or.inl (congrArg _ (Option.some.inj h1).symm),
      fun _ _ _ hd => absurd rfl hd,
      fun _ n hn hp => by rw [hget] at hn; obtain rfl := Option.some.inj hn; exact absurd ((isPending6_eq_true row).mp hp).1 hne0⟩

private theorem places_timers_loop1_base (now : U64) (cache) :
    ∀ (k : Nat) (st : PLink) (place : Usize), 8 - place.val = k → place.val ≤ 8 →
      discovery.Link.timers_loop1 placesMem st now place = ok cache →
      st.owed_up_len.val ≤ (LinkEffect.linkOfRow (M := memory.RouterLink) cache).owed_up_len.val ∧
      (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.own = st.nd.own ∧
      (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.own_len = st.nd.own_len ∧
      (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.retrans_ms = st.nd.retrans_ms ∧
      (∀ m < 8, ∀ r0 rf, st.nd.cache.val[m]? = some r0 →
        (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.cache.val[m]? = some rf →
        rf.address ≠ 0#u128 → r0.address = rf.address) ∧
      (∀ i m, i < m → m < place.val → ∀ ri rm rf,
        st.nd.cache.val[i]? = some ri → st.nd.cache.val[m]? = some rm →
        (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.cache.val[i]? = some rf →
        ri.address ≠ 0#u128 → rm.address = ri.address → rf.address = ri.address →
        ∃ rfm, (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.cache.val[m]? = some rfm ∧
          rfm.address = ri.address) := by
  intro k; induction k with
  | zero =>
    intro st place _ _ hr
    rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      ite_eq_right (by scalar_tac)] at hr
    have heq : LinkEffect.linkOfRow (M := memory.RouterLink) cache = st := by rw [← Library.ok_inj hr]; rfl
    rw [heq]
    exact ⟨le_refl _, rfl, rfl, rfl,
      fun _ _ _ _ h0 hf _ => by rw [h0] at hf; exact congrArg _ (Option.some.inj hf),
      fun _ _ _ _ _ rm _ _ hm _ _ hrm _ => ⟨rm, hm, hrm⟩⟩
  | succ k ih =>
    intro st place hk hle hr
    have hlt8 : place.val < 8 := by omega
    rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      ite_eq_left (show place < 8#usize by scalar_tac)] at hr
    obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
    change Array.Insts.CoreConvertAsRefSlice.as_ref st.nd.cache = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨_, hget⟩ := places_slice_get_eq st.nd.cache hrow
    obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
    have hpl1v : pl1.val = place.val + 1 := by rw [Library.add_val hpl1]; rfl
    obtain ⟨hmo1, hown1, hownl1, hret1, haddr1, hdiff1, _⟩ := places_timers_loop1_step_body hlt8 hget hs1
    obtain ⟨hmo2, hown2, hownl2, hret2, haddr2, hdup2⟩ := ih s1 pl1 (by omega) (by omega) hr
    refine ⟨le_trans hmo1 hmo2, hown2.trans hown1, hownl2.trans hownl1, hret2.trans hret1,
      fun m hm r0 rf h0 hf hrf0 => ?_, fun i m him hm_lt ri rm rf hi hm_s hfi hri0 hrm hrf => ?_⟩
    · obtain ⟨r1, h1⟩ : ∃ r1, s1.nd.cache.val[m]? = some r1 := by
        have : m < s1.nd.cache.val.length := by rw [s1.nd.cache.property]; exact hm
        exact ⟨_, List.getElem?_eq_getElem this⟩
      have hr1f := haddr2 m hm r1 rf h1 hf hrf0
      rcases haddr1 m hm r0 r1 h0 h1 with heq | h0'
      · exact heq.symm.trans hr1f
      · exact absurd (hr1f.symm.trans h0') hrf0
    · have hne_m : m ≠ place.val := by omega
      have hm8 : m < 8 := by omega
      have hi8 : i < 8 := by omega
      have hkeep_m : s1.nd.cache.val[m]? = some rm := by
        by_contra hne
        have hdiff := hdiff1 m hm8 hne_m (by rw [hm_s]; exact hne)
        have hmap := hdiff.2.2.2.1; rw [hm_s] at hmap; dsimp only [Option.map] at hmap
        have ha_eq : row.address = ri.address := (Option.some.inj hmap).symm.trans hrm
        exact hdiff.2.2.2.2.1 i him ri hi ha_eq.symm
      obtain ⟨ri1, hi1⟩ : ∃ ri1, s1.nd.cache.val[i]? = some ri1 := by
        have : i < s1.nd.cache.val.length := by rw [s1.nd.cache.property]; exact hi8
        exact ⟨_, List.getElem?_eq_getElem this⟩
      have hri1_eq : ri1.address = ri.address := (haddr2 i hi8 ri1 rf hi1 hfi (hrf.symm ▸ hri0)).trans hrf
      have hres := hdup2 i m him (by omega) ri1 rm rf hi1 hkeep_m hfi (hri1_eq.symm ▸ hri0)
        (hrm.trans hri1_eq.symm) (hrf.trans hri1_eq.symm)
      exact ⟨hres.choose, hres.choose_spec.1, hres.choose_spec.2.trans hri1_eq⟩

private theorem places_timers_loop1_twin (now : U64) (cache) :
    ∀ (k : Nat) (st : PLink) (place : Usize), 8 - place.val = k → place.val ≤ 8 →
      discovery.Link.timers_loop1 placesMem st now place = ok cache →
      ∀ at' p0, at' < p0 → p0 < place.val → ∀ ra rp rf,
        st.nd.cache.val[at']? = some ra → st.nd.cache.val[p0]? = some rp →
        (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.cache.val[p0]? = some rf →
        rp.address ≠ 0#u128 → ra.address = rp.address → rf.address = rp.address →
        ∃ m < 8, m ≠ p0 ∧ ∃ rm,
          (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.cache.val[m]? = some rm ∧
          rm.address = rp.address := by
  intro k; induction k with
  | zero =>
    intro st place _ hle hr at' p0 hat' hp0 ra rp _ ha _ _ _ hra _
    rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      ite_eq_right (by scalar_tac)] at hr
    have heq : LinkEffect.linkOfRow (M := memory.RouterLink) cache = st := by rw [← Library.ok_inj hr]; rfl
    rw [heq]; exact ⟨at', by omega, by omega, ra, ha, hra⟩
  | succ k ih =>
    intro st place hk hle hr at' p0 hat' hp0 ra rp rf ha hp hfp hrp0 hra hrf
    have hlt8 : place.val < 8 := by omega
    have hp08 : p0 < 8 := by omega
    have hat8 : at' < 8 := by omega
    rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      ite_eq_left (show place < 8#usize by scalar_tac)] at hr
    obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
    change Array.Insts.CoreConvertAsRefSlice.as_ref st.nd.cache = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨_, hget⟩ := places_slice_get_eq st.nd.cache hrow
    obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
    have hpl1v : pl1.val = place.val + 1 := by rw [Library.add_val hpl1]; rfl
    obtain ⟨_, _, _, _, haddr1, hdiff1, _⟩ := places_timers_loop1_step_body hlt8 hget hs1
    obtain ⟨_, _, _, _, haddr2, hdup2⟩ := places_timers_loop1_base now cache k s1 pl1 (by omega) (by omega) hr
    obtain ⟨rp1, hp1⟩ : ∃ rp1, s1.nd.cache.val[p0]? = some rp1 := by
      have : p0 < s1.nd.cache.val.length := by rw [s1.nd.cache.property]; exact hp08
      exact ⟨_, List.getElem?_eq_getElem this⟩
    have hrp1_eq : rp1.address = rp.address := (haddr2 p0 hp08 rp1 rf hp1 hfp (hrf.symm ▸ hrp0)).trans hrf
    obtain ⟨ra1, ha1⟩ : ∃ ra1, s1.nd.cache.val[at']? = some ra1 := by
      have : at' < s1.nd.cache.val.length := by rw [s1.nd.cache.property]; exact hat8
      exact ⟨_, List.getElem?_eq_getElem this⟩
    rcases haddr1 at' hat8 ra ra1 ha ha1 with hstay | hzero
    · obtain ⟨m, hm, hne, rm, hrm, hrma⟩ := ih s1 pl1 (by omega) (by omega) hr at' p0 hat' (by omega)
        ra1 rp1 rf ha1 hp1 hfp (hrp1_eq.symm ▸ hrp0) (hstay.trans (hra.trans hrp1_eq.symm)) (hrf.trans hrp1_eq.symm)
      exact ⟨m, hm, hne, rm, hrm, hrma.trans hrp1_eq⟩
    · have hne_at : s1.nd.cache.val[at']? ≠ st.nd.cache.val[at']? := by
        intro heq; rw [ha, ha1] at heq; obtain rfl := Option.some.inj heq
        exact hrp0 (hra.symm.trans hzero)
      have hd := hdiff1 at' hat8 (by omega) hne_at
      have hmap := hd.2.2.2.1; rw [ha] at hmap; dsimp only [Option.map] at hmap
      have hrow_a : row.address = rp.address := (Option.some.inj hmap).symm.trans hra
      have hres := hdup2 p0 place.val hp0 (by omega) rp1 row rf hp1 hd.2.2.2.2.2 hfp
        (hrp1_eq.symm ▸ hrp0) (hrow_a.trans hrp1_eq.symm) (hrf.trans hrp1_eq.symm)
      exact ⟨place.val, hlt8, by omega, hres.choose, hres.choose_spec.1, hres.choose_spec.2.trans hrp1_eq⟩

/-- Core postcondition of `discovery::Link::timers`: whenever `t1` has room
(`t1.owed_up_len.val < 32`) and unique non-zero cache addresses (`cache_nodup`),
every surviving pending IPv6 row `n` in `t1.nd.cache` has:
1. if `n.want_ns = .Nothing`, then `¬ (n.deadline.val ≤ now.val ∧ n.since.val + t1.nd.retrans_ms.val ≤ now.val)`,
2. if `n.want_ns ≠ .Nothing`, `assigned_source = 0`, and `has_tentative = false`, then `when_elapsed n.ns_spaced_from now t1.nd.retrans_ms = ok false`. -/
theorem places_timers_cache_post {t0 t1 : PLink} {now : U64}
    (htim : discovery.Link.timers placesMem t0 now = ok t1)
    (hnd_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, t1.nd.cache.val[i]? = some n1 → t1.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n1.address ≠ n2.address)
    (hlt32 : t1.owed_up_len.val < 32) :
    ∀ j < 8, ∀ n, t1.nd.cache.val[j]? = some n → isPending6 n = true →
      (n.want_ns = .Nothing → ¬ (n.deadline.val ≤ now.val ∧ n.since.val + t1.nd.retrans_ms.val ≤ now.val)) ∧
      (n.want_ns ≠ .Nothing →
        nd.Nd.assigned_source placesMem t1.nd = ok 0#u128 →
        (nd.Nd.has_tentative placesMem t1.nd = ok false →
          when_elapsed n.ns_spaced_from now t1.nd.retrans_ms = ok false) ∧
        (nd.Nd.has_tentative placesMem t1.nd = ok true →
          when_elapsed n.ns_spaced_from now t1.nd.retrans_ms = ok false ∨
            now.val < LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal t1.nd.retrans_ms.val)) := by
  obtain ⟨own, cache, routers, due, _, hloop1, hloop2, _, ht1⟩ := LinkEffect.timers_steps placesMem htim
  obtain ⟨_, h2c, h2o, h2ol, h2r, _, h2ow⟩ := places_timers_loop2_keeps hloop2
  set fin : PLink := LinkEffect.linkOfRow cache
  have hfin_lt32 : fin.owed_up_len.val < 32 := by
    have ht1_ow : t1.owed_up_len.val = (LinkEffect.linkOfRow (M := memory.RouterLink) routers).owed_up_len.val := by rw [ht1]
    have h2le : fin.owed_up_len.val ≤ (LinkEffect.linkOfRow (M := memory.RouterLink) routers).owed_up_len.val := h2ow
    omega
  have hfin_eq : t1.nd.cache = fin.nd.cache ∧ t1.nd.own = fin.nd.own ∧ t1.nd.own_len = fin.nd.own_len ∧
      t1.nd.retrans_ms = fin.nd.retrans_ms := by
    rw [ht1]; exact ⟨h2c, h2o, h2ol, h2r⟩
  have hfin_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, fin.nd.cache.val[i]? = some n1 → fin.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n1.address ≠ n2.address := fun i j hi hj hne n1 n2 h1 h2 =>
    hnd_nodup i j hi hj hne n1 n2 (hfin_eq.1.symm ▸ h1) (hfin_eq.1.symm ▸ h2)
  have hloop1_main : ∀ (k : Nat) (st : PLink) (place : Usize), 8 - place.val = k → place.val ≤ 8 →
      discovery.Link.timers_loop1 placesMem st now place = ok cache →
      (∀ j, j < place.val → ∀ n, fin.nd.cache.val[j]? = some n → n.address ≠ 0#u128 →
        st.nd.cache.val[j]? = some n) ∧
      (∀ j, place.val ≤ j → j < 8 → ∀ n, fin.nd.cache.val[j]? = some n → isPending6 n = true →
        (n.want_ns = .Nothing → ¬ (n.deadline.val ≤ now.val ∧ n.since.val + fin.nd.retrans_ms.val ≤ now.val)) ∧
        (n.want_ns ≠ .Nothing →
          nd.Nd.assigned_source placesMem fin.nd = ok 0#u128 →
          (nd.Nd.has_tentative placesMem fin.nd = ok false →
            when_elapsed n.ns_spaced_from now fin.nd.retrans_ms = ok false) ∧
          (nd.Nd.has_tentative placesMem fin.nd = ok true →
            when_elapsed n.ns_spaced_from now fin.nd.retrans_ms = ok false ∨
              now.val < LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal fin.nd.retrans_ms.val))) := by
    intro k; induction k with
    | zero =>
      intro st place _ _ hr
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr
      have heq : fin = st := by unfold fin; rw [← Library.ok_inj hr]; rfl
      subst heq; exact ⟨fun _ _ _ h _ => h, fun j h1 h2 => by omega⟩
    | succ k ih =>
      intro st place hk hle hr
      have hlt8 : place.val < 8 := by omega
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_left (show place < 8#usize by scalar_tac)] at hr
      obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.nd.cache = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hget⟩ := places_slice_get_eq st.nd.cache hrow
      obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
      have hpl1v : pl1.val = place.val + 1 := by rw [Library.add_val hpl1]; rfl
      obtain ⟨hmo1, hown1, hownl1, hret1, haddr1, hdiff1, hpost1⟩ := places_timers_loop1_step_body hlt8 hget hs1
      obtain ⟨hmo2, hown2, hownl2, hret2, _, hdup2⟩ := places_timers_loop1_base now cache k s1 pl1 (by omega) (by omega) hr
      obtain ⟨hunch, hrest⟩ := ih s1 pl1 (by omega) (by omega) hr
      refine ⟨fun j hj n hfn hne0 => ?_, fun j hj1 hj2 n hfn hp => ?_⟩
      · have hj8 : j < 8 := by omega
        have hs1j := hunch j (by omega) n hfn hne0
        by_contra hdiff_st
        have hd := hdiff1 j hj8 (by omega) (by rw [hs1j]; exact Ne.symm hdiff_st)
        have hmap := hd.2.2.2.1
        obtain ⟨r0, hr0⟩ : ∃ r0, st.nd.cache.val[j]? = some r0 := by
          have : j < st.nd.cache.val.length := by rw [st.nd.cache.property]; exact hj8
          exact ⟨_, List.getElem?_eq_getElem this⟩
        rw [hr0] at hmap; dsimp only [Option.map] at hmap
        have hr0a : r0.address = row.address := Option.some.inj hmap
        have hna : n.address = row.address := by
          rcases haddr1 j hj8 r0 n hr0 hs1j with heq | h0
          · exact heq.trans hr0a
          · exact absurd h0 hne0
        have hres := hdup2 j place.val hj (by omega) n row n hs1j hd.2.2.2.2.2 hfn hne0 hna.symm rfl
        exact hfin_nodup j place.val hj8 hlt8 (by omega) n hres.choose hfn hres.choose_spec.1 hne0 hres.choose_spec.2.symm
      · by_cases hjeq : j = place.val
        · subst hjeq
          have hne0 := ((isPending6_eq_true n).mp hp).1
          have hs1j := hunch place.val (by omega) n hfn hne0
          have hlt32_s1 : s1.owed_up_len.val < 32 := lt_of_le_of_lt hmo2 hfin_lt32
          obtain ⟨hwn0, hwn1⟩ := hpost1 hlt32_s1 n hs1j hp
          refine ⟨fun hwn => ?_, fun hwn hsrc0 => ?_⟩
          · rcases hwn0 hwn with hok | ⟨at', hat', ra, hra, hrad⟩
            · rw [hret2]; exact hok
            · obtain ⟨m, hm, hne, rm, hrm, hrma⟩ := places_timers_loop1_twin now cache k s1 pl1 (by omega) (by omega) hr
                at' place.val hat' (by omega) ra n n hra hs1j hfn hne0 hrad rfl
              exact False.elim (hfin_nodup place.val m hlt8 hm (Ne.symm hne) n rm hfn hrm hne0 hrma.symm)
          · have hsrc1 : nd.Nd.assigned_source placesMem s1.nd = ok 0#u128 := by
              rw [Top.places_assigned_source_congr hown2.symm hownl2.symm]; exact hsrc0
            obtain ⟨hw0, hw1⟩ := hwn1 hwn hsrc1
            refine ⟨fun htentf => ?_, fun htentt => ?_⟩
            · have htent1 : nd.Nd.has_tentative placesMem s1.nd = ok false := by
                rw [Top.places_has_tentative_congr hown2.symm hownl2.symm]; exact htentf
              rw [hret2]; exact hw0 htent1
            · have htent1 : nd.Nd.has_tentative placesMem s1.nd = ok true := by
                rw [Top.places_has_tentative_congr hown2.symm hownl2.symm]; exact htentt
              rw [hret2]; exact hw1 htent1
        · exact hrest j (by omega) hj2 n hfn hp
  have hmain := (hloop1_main 8 (LinkEffect.linkOfRow49 own) 0#usize rfl (by decide) hloop1).2
  intro j hj n hgn hp
  have hgn' : fin.nd.cache.val[j]? = some n := hfin_eq.1 ▸ hgn
  obtain ⟨h1, h2⟩ := hmain j (Nat.zero_le _) hj n hgn' hp
  refine ⟨by rw [hfin_eq.2.2.2]; exact h1, fun hwn hsrc0 => ?_⟩
  obtain ⟨hw0, hw1⟩ := h2 hwn (by rw [← Top.places_assigned_source_congr hfin_eq.2.1 hfin_eq.2.2.1]; exact hsrc0)
  refine ⟨fun htentf => ?_, fun htentt => ?_⟩
  · rw [hfin_eq.2.2.2]
    exact hw0 (by rw [← Top.places_has_tentative_congr hfin_eq.2.1 hfin_eq.2.2.1]; exact htentf)
  · rw [hfin_eq.2.2.2]
    exact hw1 (by rw [← Top.places_has_tentative_congr hfin_eq.2.1 hfin_eq.2.2.1]; exact htentt)

/-- Post-timer DAD postcondition: after `discovery::Link::timers` finishes at `t1`,
any own IPv6 entry that remains `.Tentative` with a probe already sent (`o.dad.sent ≠ 0`)
cannot have reached `o.last + retrans_ms ≤ now` (when `now < U64.max - 1`). -/
theorem places_timers_dad_post {t0 t1 : PLink} {now : U64}
    (htim : discovery.Link.timers placesMem t0 now = ok t1)
    (hlt_max : now.val < U64.max - 1)
    (hdt : t1.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS)
    (hdad_inv : ∀ j < t1.nd.own_len.val, ∀ o, t1.nd.own.val[j]? = some o → o.state = .Tentative →
      o.refused = .Never ∧ o.dad.sent.val ≤ t1.nd.dad_transmits.val ∧
        (0 < o.dad.sent.val →
          o.deadline.val = min (o.last.val + t1.nd.retrans_ms.val) (U64.max - 1))) :
    ∀ j < t1.nd.own_len.val, ∀ o, t1.nd.own.val[j]? = some o → o.state = .Tentative →
      o.dad.sent ≠ 0#u32 → now.val < o.last.val + t1.nd.retrans_ms.val := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, ht1⟩ := LinkEffect.timers_steps placesMem htim
  have h1_keep : (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.own = (LinkEffect.linkOfRow49 (M := memory.RouterLink) own).nd.own ∧
      (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.own_len = (LinkEffect.linkOfRow49 (M := memory.RouterLink) own).nd.own_len ∧
      (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.retrans_ms = (LinkEffect.linkOfRow49 (M := memory.RouterLink) own).nd.retrans_ms := by
    obtain ⟨_, h1, h2, h3, _, _⟩ := places_timers_loop1_base now cache 8 (LinkEffect.linkOfRow49 own) 0#usize rfl (by decide) hl1
    exact ⟨h1, h2, h3⟩
  obtain ⟨_, _, h2o, h2ol, h2r, h2dt, _⟩ := places_timers_loop2_keeps hl2
  have hdt_keep : (LinkEffect.linkOfRow49 (M := memory.RouterLink) own).nd.dad_transmits = t1.nd.dad_transmits := by
    have h1dt : (LinkEffect.linkOfRow (M := memory.RouterLink) cache).nd.dad_transmits =
        (LinkEffect.linkOfRow49 (M := memory.RouterLink) own).nd.dad_transmits :=
      places_timers_loop1_keeps
        (P := fun _ st => st.nd.dad_transmits = (LinkEffect.linkOfRow49 (M := memory.RouterLink) own).nd.dad_transmits) rfl
        (fun st _ _ _ _ hP => ⟨fun _ => hP, fun s2 s1 _ hstep huns => by
          have hd2 : s2.nd.dad_transmits = st.nd.dad_transmits := by
            rcases hstep with ⟨_, _, hs2⟩ | ⟨_, rfl⟩
            · rcases LinkEffect.neighbour_timer_applies hs2 with rfl | ⟨_, _, _, hf⟩ | ⟨_, _, _, ha⟩
              · rfl
              · exact places_forget6_dad_transmits hf
              · exact places_apply6_dad_transmits ha
            · rfl
          have hdu : s1.nd.dad_transmits = s2.nd.dad_transmits := by
            obtain ⟨_, _, hrun_u⟩ := Top.places_unsendable6_run huns
            cases hrun_u with
            | stays _ | full _ => rfl
            | @ends sG _ _ hgive hforg =>
              have hg : sG.nd.dad_transmits = s2.nd.dad_transmits := by
                cases (LinkEffect.no_source_place_effect placesMem s2 _ true sG).mp hgive with
                | idle => rfl
                | resolving _ _ _ hqu => exact (LinkEffect.queue_up_keeps_parts placesMem hqu).nd_dad_transmits
              exact (places_forget6_dad_transmits hforg).trans hg
          exact (hdu.trans hd2).trans hP⟩) hl1
    rw [ht1]; exact (h2dt.trans h1dt).symm
  set fin0 : PLink := LinkEffect.linkOfRow49 own
  have hfin0_eq : t1.nd.own = fin0.nd.own ∧ t1.nd.own_len = fin0.nd.own_len ∧
      t1.nd.retrans_ms = fin0.nd.retrans_ms ∧ fin0.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS := by
    refine ⟨?_, ?_, ?_, hdt_keep.trans hdt⟩
    · rw [ht1]; exact h2o.trans h1_keep.1
    · rw [ht1]; exact h2ol.trans h1_keep.2.1
    · rw [ht1]; exact h2r.trans h1_keep.2.2
  have hpost0 : fin0.nd.dad_transmits = t0.nd.dad_transmits ∧
      ∀ j < fin0.nd.own_len.val, ∀ o, fin0.nd.own.val[j]? = some o →
        o.state = .Tentative → o.dad.sent ≠ 0#u32 →
        o.dad.sent.val ≤ fin0.nd.dad_transmits.val →
        fin0.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS →
        o.deadline.val = min (o.last.val + fin0.nd.retrans_ms.val) (U64.max - 1) →
        now.val < o.last.val + fin0.nd.retrans_ms.val :=
    places_timers_loop0_keeps
      (P := fun k st => st.nd.dad_transmits = t0.nd.dad_transmits ∧
        ∀ j < k, ∀ o, st.nd.own.val[j]? = some o →
          o.state = .Tentative → o.dad.sent ≠ 0#u32 →
          o.dad.sent.val ≤ st.nd.dad_transmits.val →
          st.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS →
          o.deadline.val = min (o.last.val + st.nd.retrans_ms.val) (U64.max - 1) →
          now.val < o.last.val + st.nd.retrans_ms.val)
      ⟨rfl, fun _ hj => by omega⟩
      (fun st at_ o0 _ hoget ⟨hdt_st, hprev⟩ =>
        ⟨fun hnot => ⟨hdt_st, fun j hj o hg hst hsent_ne hle_dt hdt1 hdl => by
          by_cases hja : j = at_.val
          · subst hja; rw [hoget] at hg; obtain rfl := Option.some.inj hg
            have := hnot hst; omega
          · exact hprev j (by omega) o hg hst hsent_ne hle_dt hdt1 hdl⟩,
         fun s1 _ _ hs1 => by
          obtain ⟨o1, hat8, ho1_get, hdad_res⟩ := places_dad_timer_run hs1
          obtain rfl : o1 = o0 := Option.some.inj (ho1_get.symm.trans hoget)
          rcases hdad_res with ⟨hseq, ver, hne_u, hver⟩ | ⟨_, mid, _, hmid, hown_mid, howe⟩
          · subst s1
            refine ⟨rfl, hdt_st, fun j hj o hg hst hsent_ne hle_dt hdt1 hdl => ?_⟩
            by_cases hja : j = at_.val
            · subst hja; rw [hoget] at hg; obtain rfl := Option.some.inj hg
              by_contra hge
              have hle_now : o1.last.val + st.nd.retrans_ms.val ≤ now.val := Nat.le_of_not_lt hge
              have hdt_val : (core.convert.num.FromU32U8.from st.nd.dad_transmits).val = 1 := by
                rw [hdt1]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
              have hsent_eq : o1.dad.sent = core.convert.num.FromU32U8.from st.nd.dad_transmits := by
                apply UScalar.eq_of_val_eq
                have hne0 : o1.dad.sent.val ≠ 0 := fun h0 => hsent_ne (UScalar.eq_of_val_eq h0)
                have h1 : st.nd.dad_transmits.val = 1 := by rw [hdt1]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
                omega
              unfold nd.dad_done at hver
              rw [hsent_eq, bne_self_eq_false, ite_eq_right Bool.false_ne_true,
                ite_eq_right (by scalar_tac : ¬ now < o1.last)] at hver
              obtain ⟨diff, hdiff, hver⟩ := Library.bind_ok_inv hver
              have hdv := Library.sub_val hdiff
              rw [ite_eq_left (by scalar_tac : diff ≥ st.nd.retrans_ms)] at hver
              exact hne_u (Library.ok_inj hver).symm
            · exact hprev j (by omega) o hg hst hsent_ne hle_dt hdt1 hdl
          · have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
            have hdt1' : s1.nd.dad_transmits = st.nd.dad_transmits := hkq.nd_dad_transmits.trans (by rw [hmid])
            have hret1' : s1.nd.retrans_ms = st.nd.retrans_ms := hkq.nd_retrans_ms.trans (by rw [hmid])
            refine ⟨hkq.nd_own_len.trans (by rw [hmid]), hdt1'.trans hdt_st, fun j hj o hg hst hsent_ne hle_dt hdt1 hdl => ?_⟩
            rw [hkq.nd_own, hown_mid] at hg
            by_cases hja : j = at_.val
            · subst hja; rw [List.getElem?_set_self (by rw [st.nd.own.property]; exact hat8)] at hg
              obtain rfl := Option.some.inj hg; cases hst
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hg
              rw [hdt1'] at hle_dt hdt1; rw [hret1'] at hdl ⊢
              exact hprev j (by omega) o hg hst hsent_ne hle_dt hdt1 hdl⟩) hl0
  intro j hj o hg hst hsent_ne
  obtain ⟨_, hle_dt, hdl⟩ := hdad_inv j hj o hg hst
  have hsent_pos : 0 < o.dad.sent.val := by
    have : o.dad.sent.val ≠ 0 := fun h0 => hsent_ne (UScalar.eq_of_val_eq h0); omega
  rw [hfin0_eq.1] at hg; rw [hfin0_eq.2.1] at hj; rw [hfin0_eq.2.2.1] at hdl ⊢
  rw [← hdt_keep] at hle_dt
  exact hpost0.2 j hj o hg hst hsent_ne hle_dt hfin0_eq.2.2.2 (hdl hsent_pos)

/-- When `nd_ready_len` returns zero on a router link whose tentative rows have
`refused = .Never` and `dad_transmits = DUP_ADDR_DETECT_TRANSMITS`, every
tentative own address has already sent at least one DAD probe (`dad.sent ≠ 0`). -/
theorem places_nd_ready_len_zero_dad_probed {s : PLink} {now : U64} {len : Usize}
    (hown_le : s.nd.own_len.val ≤ 8)
    (hdt : s.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS)
    (hndlen : discovery.Link.nd_ready_len placesMem s now = ok len)
    (hnotpos : ¬ len > 0#usize)
    (href : ∀ k < s.nd.own_len.val, ∀ o, s.nd.own.val[k]? = some o → o.state = .Tentative → o.refused = .Never) :
    ∀ k < s.nd.own_len.val, ∀ o, s.nd.own.val[k]? = some o → o.state = .Tentative → o.dad.sent ≠ 0#u32 := by
  intro k hk o hgo hst h0
  unfold discovery.Link.nd_ready_len at hndlen
  obtain ⟨dad, hdad, hndlen⟩ := Library.bind_ok_inv hndlen
  by_cases hlt : dad < s.nd.own_len
  · rw [ite_eq_left hlt] at hndlen
    obtain ⟨_, _, hndlen⟩ := Library.bind_ok_inv hndlen
    obtain ⟨_, _, hndlen⟩ := Library.bind_ok_inv hndlen
    obtain ⟨_, _, hndlen⟩ := Library.bind_ok_inv hndlen
    obtain ⟨_, _, hndlen⟩ := Library.bind_ok_inv hndlen
    have hlenv := Library.add_val hndlen
    rw [LinkEffect.header_eq] at hlenv
    exact hnotpos (by scalar_tac)
  · unfold discovery.Link.ready_dad at hdad
    obtain ⟨tr, htr, hdad⟩ := Library.bind_ok_inv hdad
    obtain ⟨rows, hrows, hdad⟩ := Library.bind_ok_inv hdad
    have htrv : tr.val = 1 := by
      simp only [Std.lift, ok.injEq] at htr; subst htr
      rw [core.convert.num.FromU32U8.from_val_eq, hdt]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
    obtain ⟨hrows_len, hrows_get⟩ := Top.places_nd_owned_spec hown_le hrows
    have hloop : ∀ (m : Nat) (at_ : Usize), rows.length - at_.val = m → at_.val ≤ k →
        discovery.Link.ready_dad_loop now tr s.nd.retrans_ms rows at_ = ok dad →
        dad.val < rows.length := by
      intro m; induction m with
      | zero => intro at_ hm hle _; omega
      | succ m ih =>
        intro at_ hm hle hr
        rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
        obtain ⟨o1, ho1, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨be, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨br, hbr, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨bt, hbt, hr⟩ := Library.bind_ok_inv hr
        split at hr
        · obtain rfl := Library.ok_inj hr; scalar_tac
        · rename_i hnc
          by_cases heq : at_.val = k
          · exfalso
            obtain ⟨o1', ho1', ho1v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec rows at_ (by omega))
            obtain rfl := Library.ok_inj (ho1.symm.trans ho1')
            have ho1_eq : o1 = o := by
              have h1 := hrows_get k hk
              rw [hgo, ← heq, List.getElem?_eq_getElem (by rw [← Slice.length]; omega), ← ho1v] at h1
              exact Option.some.inj h1
            rw [ho1_eq] at hbt hbr hnc
            have hbt_t : bt = true := by rw [hst] at hbt; exact Library.ok_inj hbt.symm
            have hbr_t : br = true := by
              rw [href k hk o hgo hst] at hbr
              unfold when_elapsed at hbr; exact Library.ok_inj hbr.symm
            exact hnc (by simp [hbt_t, h0, hbr_t, htrv])
          · obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
            have hat1v := Library.add_val hat1
            have hone : (1#usize).val = 1 := rfl
            exact ih at1 (by omega) (by omega) hr
    have hdad_lt := hloop rows.length 0#usize (by simp) (Nat.zero_le _) hdad
    exact hlt (by scalar_tac)

end RouterProofs.Contained.Link
