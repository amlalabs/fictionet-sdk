import RouterProofs.Contained.Link.PlacesCreditBase

/-! # Resolution credit bound across timers, ARP failure, and `Link::want`

Proves `PlacesCreditBound` preservation across `discovery::Link::timers` (along
with timer quiescence for live `Incomplete` rows with `want_ns = .Nothing`),
`Link::fail_due_arp`, `Link::resolve4`, `discovery::Link::resolve6`, and
`Link::want`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Credit-bound preservation and quiescence across `timers` and `fail_due_arp` -/

/-- `discovery::Link::timers` preserves `PlacesCreditBound` and settles every
live `Incomplete` cache row with `want_ns = .Nothing` strictly past `now`. -/
theorem placesCreditBound_timers_and_quiet {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hcb : PlacesCreditBound s)
    (hrun : discovery.Link.timers Effect.Places.placesMem s now = ok s') :
    PlacesCreditBound s' ∧
      (now.val < U64.max - 1 →
        ∀ j < 8, ∀ n, s'.nd.cache.val[j]? = some n → isPending6 n = true →
          n.want_ns = .Nothing → now.val < n.deadline.val) := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ :=
    LinkEffect.timers_steps Effect.Places.placesMem hrun
  obtain ⟨hi0, hx0, hm0, hc0⟩ :
      PlacesLinkInv (LinkEffect.linkOfRow49 own) ∧ Top.ExtraSettleInv (LinkEffect.linkOfRow49 own) ∧
      (LinkEffect.linkOfRow49 own : PLink).medium ≠ .Ip ∧ PlacesCreditBound (LinkEffect.linkOfRow49 own) :=
    places_timers_loop0_keeps
      (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.medium ≠ .Ip ∧ PlacesCreditBound st)
      ⟨hinv, hextra, hmed, hcb⟩
      (fun st _ _ _ _ ⟨hi, hx, hm, hc⟩ => ⟨fun _ => ⟨hi, hx, hm, hc⟩, fun s1 _ _ hs1 => by
        obtain ⟨hi1, _, hol1⟩ := Top.places_dad_timer_inv hi hs1
        obtain ⟨hx1, _, _, _, _, _, _, hm1, _⟩ := Top.places_dad_timer_extra_inv hx hs1
        exact ⟨hol1, hi1, hx1, by rw [hm1]; exact hm, placesCreditBound_dad_timer hi hc hs1⟩⟩) hl0
  have hnb_step : ∀ {st st1 : PLink} {place : Usize} {row : nd.Neighbour6},
      PlacesLinkInv st → Top.ExtraSettleInv st → st.medium ≠ .Ip → PlacesCreditBound st →
      place.val < 8 → st.nd.cache.val[place.val]? = some row →
      row.address ≠ 0#u128 → row.want_ns = .Nothing → row.deadline.val ≤ now.val →
      discovery.Link.neighbour_timer Effect.Places.placesMem st now row = ok st1 →
      PlacesLinkInv st1 ∧ Top.ExtraSettleInv st1 ∧ st1.medium ≠ .Ip ∧ PlacesCreditBound st1 ∧
      (∀ j, j ≠ place.val → st1.nd.cache.val[j]? = st.nd.cache.val[j]?) ∧
      (now.val < U64.max - 1 → ∀ r, st1.nd.cache.val[place.val]? = some r → isPending6 r = true → r.want_ns ≠ .Nothing) ∧
      (∀ r, st1.nd.cache.val[place.val]? = some r → r.want_ns ≠ .Nothing → r.address ≠ 0#u128) := by
    intro st st1 place row hi hx hm hc hp hget hne0 hwn hdue_le hnt
    have hinv1 := (Top.places_neighbour_timer_inv hi hnt).1
    obtain ⟨hex1, _, _, _, _, _, _, hmed1⟩ := Top.places_neighbour_timer_extra_inv hx hm
      (fun at_ n hpl hgn => by
        obtain rfl := Top.places_nd_place_eq_of_nodup hx hp hget hne0 hpl
        rw [hget] at hgn; obtain rfl := Option.some.inj hgn; exact ⟨hwn, rfl⟩) hnt
    have hmed1' : st1.medium ≠ .Ip := by rw [hmed1]; exact hm
    have happly_slot : ∀ {after : Option nd.Entry} {actions : nd.Actions} {st1 : PLink},
        row.failed = false → actions.queued ≠ .Unreachable →
        (∀ en, after = some en → en.reach = .Incomplete → row.entry.reach = .Incomplete ∧ actions.solicit ≠ .Nothing) →
        discovery.Link.apply6 Effect.Places.placesMem st now row.address after actions .No = ok st1 →
        PlacesCreditBound st1 ∧
        (∀ j, j ≠ place.val → st1.nd.cache.val[j]? = st.nd.cache.val[j]?) ∧
        (∀ r, st1.nd.cache.val[place.val]? = some r → isPending6 r = true → r.want_ns ≠ .Nothing) ∧
        (∀ r, st1.nd.cache.val[place.val]? = some r → r.want_ns ≠ .Nothing → r.address ≠ 0#u128) := by
      intro after actions st1 hff hnq hinc_sol happ
      have hcb1 : PlacesCreditBound st1 := placesCreditBound_apply6 hi hx hc (fun h => absurd h hnq)
        (fun en haeq hinc habs => (habs row (List.mem_of_getElem? hget) rfl hff (hinc_sol en haeq hinc).1).elim) happ
      have hcache_spec : (∀ j, j ≠ place.val → st1.nd.cache.val[j]? = st.nd.cache.val[j]?) ∧
          (∀ r, st1.nd.cache.val[place.val]? = some r → isPending6 r = true → r.want_ns ≠ .Nothing) ∧
          (∀ r, st1.nd.cache.val[place.val]? = some r → r.want_ns ≠ .Nothing → r.address ≠ 0#u128) := by
        cases (LinkEffect.apply6_effect Effect.Places.placesMem st now row.address after actions .No st1).mp happ with
        | unreachable _ hu _ => exact absurd hu hnq
        | @kept s1 pl len hsettle hrest =>
          have hc1 : s1.nd.cache = st.nd.cache := by
            cases hsettle.routers with
            | keep => rfl
            | remove _ hrem => exact (LinkEffect.remove_router_keeps_parts Effect.Places.placesMem hrem).nd_cache
          have hlen8 : len = 8#usize := by
            have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs; exact (Library.ok_inj hs).symm
          subst hlen8
          have hpleq : pl = place := Top.places_nd_place_eq_of_nodup hx hp hget hne0
            (by have hpl' := hsettle.place; unfold nd.Nd.place at hpl' ⊢; rw [← hc1]; exact hpl')
          subst pl
          have h8v : (8#usize).val = 8 := rfl
          cases hrest with
          | absent habs =>
            exfalso
            obtain ⟨rows0, r0, hasRef0, hidx0, hrf0⟩ := habs (show place < 8#usize by scalar_tac)
            change Array.Insts.CoreConvertAsRefSlice.as_ref st1.nd.cache = ok rows0 at hasRef0
            rw [LinkLayerState.array_as_ref_eq] at hasRef0; obtain rfl := Library.ok_inj hasRef0
            obtain ⟨_, hg0⟩ := places_slice_get_eq st1.nd.cache hidx0
            rw [hc1, hget] at hg0; obtain rfl := Option.some.inj hg0
            rw [hff] at hrf0; cases hrf0
          | full h8 _ _ => exact absurd (congrArg UScalar.val h8) (by omega)
          | fresh h8 _ _ _ _ => exact absurd (congrArg UScalar.val h8) (by omega)
          | evictRefused h8 _ _ _ _ _ _ _ _ => exact absurd (congrArg UScalar.val h8) (by omega)
          | forget _ hforg =>
            have hx1 : Top.ExtraSettleInv s1 := by
              cases hsettle.routers with
              | keep => exact hx
              | remove _ hrem => exact (Top.places_remove_router_extra_inv hx hrem).1
            have hcb1' : PlacesCreditBound s1 := by
              cases hsettle.routers with
              | keep => exact hc
              | remove _ hrem =>
                have hk := LinkEffect.remove_router_keeps_parts Effect.Places.placesMem hrem
                exact placesCreditBound_of_fields hc (by rw [(Top.places_remove_router_inv hi hrem).2.1])
                  (by unfold pending4Count; rw [hk.neighbours]) (by unfold pending6Count; rw [hk.nd_cache])
            obtain ⟨_, hcache1⟩ := placesCreditBound_forget6 hx1 hcb1' (hc1 ▸ hget) hforg
            rw [hc1] at hcache1
            exact ⟨fun j hne => by rw [hcache1, List.getElem?_set_ne (Ne.symm hne)],
              (fun r hr hrp => by
                rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hr
                obtain rfl := Option.some.inj hr; rw [isPending6_no_neighbour6] at hrp; cases hrp),
              (fun r hr hrw => by
                rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hr
                obtain rfl := Option.some.inj hr; simp [LinkEffect.no_neighbour6_eq] at hrw)⟩
          | @update en sl bef s2 same since dl sent spf _ _ hpl =>
            obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ :=
              LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
            change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (rows, back) at hmut
            rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
            have hc2 : s2.nd.cache = s1.nd.cache := by
              cases hpl.evict with
              | keep _ => rfl
              | note hf _ _ _ => cases hf
            have hlen2 : place.val < s2.nd.cache.to_slice.length := by
              simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hp
            let newRow : nd.Neighbour6 :=
              { address := row.address, entry := en, since, deadline := dl, sent, failed := false,
                want_ns := LinkEffect.apply6WantNs actions.solicit (LinkEffect.apply6Moved false bef same) bef.want_ns,
                ns_spaced_from := spf,
                confirmed := LinkEffect.apply6Confirmed now en.reach false bef
                  (LinkEffect.apply6Restamp (LinkEffect.apply6Moved false bef same) .No en.reach actions.solicit) }
            obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s2.nd.cache.to_slice place newRow hlen2)
            obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
            have hwrval : written.val = s2.nd.cache.val.set place.val newRow := by
              rw [hwr'v, Slice.set_val_eq, Array.val_to_slice]
            have hcache1 : st1.nd.cache.val = st.nd.cache.val.set place.val newRow := by
              rw [hkfin.nd_cache]; dsimp only
              rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwrval, List.length_set]; exact s2.nd.cache.property),
                hwrval, hc2, hc1]
            refine ⟨fun j hne => by rw [hcache1, List.getElem?_set_ne (Ne.symm hne)],
              (fun r hr hrp => by
                rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hr
                obtain rfl := Option.some.inj hr
                have hinc := ((isPending6_eq_true _).mp hrp).2.2
                have hsol := (hinc_sol en rfl hinc).2
                dsimp only [newRow, LinkEffect.apply6WantNs]
                cases hs : actions.solicit with
                | Nothing => exact absurd hs hsol
                | Multicast | Unicast => simp [LinkEffect.apply6Solicits]),
              (fun r hr _ => by
                rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hr
                obtain rfl := Option.some.inj hr; exact hne0)⟩
      exact ⟨hcb1, hcache_spec.1, hcache_spec.2.1, hcache_spec.2.2⟩
    cases places_neighbour_timer_run hx hp hget hne0 hnt with
    | noop hnot_inc =>
      refine ⟨hi, hx, hm, hc, fun _ _ => rfl, fun hnow_lt r hrg hrp => ?_,
        fun r hrg _ => by rw [hget] at hrg; obtain rfl := Option.some.inj hrg; exact hne0⟩
      rw [hget] at hrg; obtain rfl := Option.some.inj hrg
      obtain ⟨_, hff', hinc⟩ := (isPending6_eq_true row).mp hrp
      exfalso
      have hdl := (hx.cache_deadline_inv place.val hp row hget hne0).2.2 hff'
      rw [hinc] at hdl
      rcases hdl with hmax | ⟨_, hmin⟩
      · rw [hmax] at hdue_le; have hmv : core.num.U64.MAX.val = U64.max := LinkLayerState.u64_max_val; omega
      · exact hnot_inc hff' hinc (by omega)
    | forget _ hfg =>
      obtain ⟨hc1, hcache1⟩ := placesCreditBound_forget6 hx hc hget hfg
      refine ⟨hinv1, hex1, hmed1', hc1, fun j hne => by rw [hcache1, List.getElem?_set_ne (Ne.symm hne)],
        fun _ r hr hrp => (by
          rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hr
          obtain rfl := Option.some.inj hr; rw [isPending6_no_neighbour6] at hrp; cases hrp),
        fun r hr hrw => by
          rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hr
          obtain rfl := Option.some.inj hr; simp [LinkEffect.no_neighbour6_eq] at hrw⟩
    | reachable hff _ _ happ | delay hff _ _ happ =>
      obtain ⟨hc1, hoth, hcur, hnz⟩ := happly_slot hff (by simp [LinkEffect.no_actions_eq])
        (fun _ hen hinc => by obtain rfl := Option.some.inj hen; cases hinc) happ
      exact ⟨hinv1, hex1, hmed1', hc1, hoth, fun _ => hcur, hnz⟩
    | probeResend hff hr _ _ happ =>
      obtain ⟨hc1, hoth, hcur, hnz⟩ := happly_slot hff (by simp [LinkEffect.no_actions_eq])
        (fun _ hen hinc => by obtain rfl := Option.some.inj hen; rw [hr] at hinc; cases hinc) happ
      exact ⟨hinv1, hex1, hmed1', hc1, hoth, fun _ => hcur, hnz⟩
    | probeDrop hff _ _ _ happ =>
      obtain ⟨hc1, hoth, hcur, hnz⟩ := happly_slot hff (by simp [LinkEffect.no_actions_eq]) (fun _ hen => by cases hen) happ
      exact ⟨hinv1, hex1, hmed1', hc1, hoth, fun _ => hcur, hnz⟩
    | incompleteResend hff hr _ _ happ =>
      obtain ⟨hc1, hoth, hcur, hnz⟩ := happly_slot hff (by simp [LinkEffect.no_actions_eq]) (fun _ _ _ => ⟨hr, by simp⟩) happ
      exact ⟨hinv1, hex1, hmed1', hc1, hoth, fun _ => hcur, hnz⟩
    | incompleteFail hff hr _ _ happ =>
      obtain ⟨pl0, hpl0, _⟩ := Top.places_nd_place_ok st.nd row.address
      have hpl_eq : pl0 = place := Top.places_nd_place_eq_of_nodup hx hp hget hne0 hpl0
      subst hpl_eq
      have hrp : isPending6 row = true := (isPending6_eq_true row).mpr ⟨hne0, hff, hr⟩
      cases (LinkEffect.apply6_effect Effect.Places.placesMem st now row.address none _ .No st1).mp happ with
      | @unreachable s1 hrt' _ hfail =>
        have h1 : PlacesLinkInv s1 ∧ PlacesCreditBound s1 ∧ s1.nd.cache = st.nd.cache := by
          cases hrt' with
          | keep => exact ⟨hi, hc, rfl⟩
          | remove _ hrem =>
            have hk := LinkEffect.remove_router_keeps_parts Effect.Places.placesMem hrem
            obtain ⟨hi1, hup1, _⟩ := Top.places_remove_router_inv hi hrem
            exact ⟨hi1, placesCreditBound_of_fields hc (by rw [hup1])
              (by unfold pending4Count; rw [hk.neighbours]) (by unfold pending6Count; rw [hk.nd_cache]), hk.nd_cache⟩
        obtain ⟨hc1, _, hcache1⟩ := placesCreditBound_fail_resolution6 h1.1 h1.2.1
          (by unfold nd.Nd.place at hpl0 ⊢; rw [h1.2.2]; exact hpl0) hp (h1.2.2 ▸ hget) hrp hfail
        rw [h1.2.2] at hcache1
        refine ⟨hinv1, hex1, hmed1', hc1, fun j hne => by rw [hcache1, List.getElem?_set_ne (Ne.symm hne)],
          fun _ r hrg hrp' => by
            rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hrg
            obtain rfl := Option.some.inj hrg; simp [isPending6] at hrp',
          fun r hrg _ => by
            rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hrg
            obtain rfl := Option.some.inj hrg; exact hne0⟩
      | kept hsettle _ => exact absurd rfl hsettle.kept
  have huns_step : ∀ {st st1 : PLink} {place : Usize},
      PlacesLinkInv st → Top.ExtraSettleInv st → st.medium ≠ .Ip → PlacesCreditBound st → place.val < 8 →
      (∀ r, st.nd.cache.val[place.val]? = some r → r.want_ns ≠ .Nothing → r.address ≠ 0#u128) →
      discovery.Link.unsendable6 Effect.Places.placesMem st now place = ok st1 →
      PlacesLinkInv st1 ∧ Top.ExtraSettleInv st1 ∧ st1.medium ≠ .Ip ∧ PlacesCreditBound st1 ∧
      (∀ j, j ≠ place.val → st1.nd.cache.val[j]? = st.nd.cache.val[j]?) ∧
      (∀ r, st1.nd.cache.val[place.val]? = some r → isPending6 r = true → st.nd.cache.val[place.val]? = some r) := by
    intro st st1 place hi hx hm hc hp hnz_at huns
    have hinv1 := (Top.places_unsendable6_inv hi huns).1
    obtain ⟨hex1, _, _, _, _, _, _, hmed1, _⟩ := Top.places_unsendable6_extra_inv hx huns
    have hmed1' : st1.medium ≠ .Ip := by rw [hmed1]; exact hm
    obtain ⟨row, hget, hr⟩ := Top.places_unsendable6_run huns
    cases hr with
    | stays _ | full _ _ => exact ⟨hi, hx, hm, hc, fun _ _ => rfl, fun _ h _ => h⟩
    | @ends s1 _ huns_p hgive hforget =>
      have hne0 : row.address ≠ 0#u128 := hnz_at row hget huns_p.wants
      have hgi : (s1.owed_up_len = st.owed_up_len ∨
          (s1.owed_up_len.val = st.owed_up_len.val + 1 ∧ isPending6 row = true)) ∧
          s1.neighbours = st.neighbours ∧ s1.nd = st.nd := by
        cases (LinkEffect.no_source_place_effect Effect.Places.placesMem st row true s1).mp hgive with
        | idle => exact ⟨Or.inl rfl, rfl, rfl⟩
        | resolving hinc hlive _ hqu =>
          cases (LinkEffect.queue_up_effect Effect.Places.placesMem st _ _ true s1).mp hqu with
          | @queued _ _ qlen _ _ _ _ _ _ _ _ hqlen =>
            exact ⟨Or.inr ⟨hqlen, (isPending6_eq_true row).mpr ⟨hne0, hlive, hinc⟩⟩, rfl, rfl⟩
      obtain ⟨hfr, _⟩ := places_forget6_frame (hgi.2.2 ▸ hget) hforget
      obtain ⟨_, _, _, _, _, _, _, _, hcache1⟩ :=
        Top.places_forget6_extra_inv (Top.places_no_source_place_extra_inv hx hgive).1 hforget
      rw [hgi.2.2] at hcache1
      have hcb1 : PlacesCreditBound st1 := by
        unfold PlacesCreditBound pending4Count pending6Count at hc ⊢
        rw [show st1.owed_up_len = s1.owed_up_len by rw [hfr],
          show st1.neighbours = s1.neighbours by rw [hfr], hgi.2.1, hcache1]
        rcases hgi.1 with heq | ⟨hinc, hrp⟩
        · rw [heq]
          have := countP_set_of_imp st.nd.cache.val place.val nd.NO_NEIGHBOUR6 row isPending6 hget
            (fun h => by rw [isPending6_no_neighbour6] at h; cases h)
          omega
        · have hdec := countP_set_dec st.nd.cache.val place.val nd.NO_NEIGHBOUR6 row isPending6 hget hrp
            isPending6_no_neighbour6
          omega
      exact ⟨hinv1, hex1, hmed1', hcb1, fun j hne => by rw [hcache1, List.getElem?_set_ne (Ne.symm hne)],
        fun r hr hrp => by
          rw [hcache1, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hp)] at hr
          obtain rfl := Option.some.inj hr; rw [isPending6_no_neighbour6] at hrp; cases hrp⟩
  obtain ⟨hi1, _, _, hc1, hq1⟩ :=
    places_timers_loop1_keeps
      (P := fun k st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.medium ≠ .Ip ∧ PlacesCreditBound st ∧
        (now.val < U64.max - 1 → ∀ j < k, ∀ n, st.nd.cache.val[j]? = some n → isPending6 n = true →
          n.want_ns = .Nothing → now.val < n.deadline.val))
      ⟨hi0, hx0, hm0, hc0, fun _ j hj => by omega⟩
      (fun st place row hlt8 hget ⟨hi, hx, hm, hc, hprev⟩ =>
        ⟨fun h0 => ⟨hi, hx, hm, hc, fun hlt j hj n hgn hnp hnw => by
          by_cases hjp : j = place.val
          · subst hjp; rw [hget] at hgn; obtain rfl := Option.some.inj hgn
            exact absurd h0 ((isPending6_eq_true row).mp hnp).1
          · exact hprev hlt j (by omega) n hgn hnp hnw⟩,
         fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ s2.medium ≠ .Ip ∧ PlacesCreditBound s2 ∧
              (now.val < U64.max - 1 → ∀ j < place.val + 1, ∀ n, s2.nd.cache.val[j]? = some n → isPending6 n = true →
                n.want_ns = .Nothing → now.val < n.deadline.val) ∧
              (∀ r, s2.nd.cache.val[place.val]? = some r → r.want_ns ≠ .Nothing → r.address ≠ 0#u128) := by
            rcases hstep with ⟨hwn, hdl, hs2⟩ | ⟨hnot, rfl⟩
            · obtain ⟨hi2, hx2, hm2, hc2, hoth2, hcur2, hnz2⟩ := hnb_step hi hx hm hc hlt8 hget hne0 hwn hdl hs2
              refine ⟨hi2, hx2, hm2, hc2, fun hlt j hj n hgn hnp hnw => ?_, hnz2⟩
              by_cases hjp : j = place.val
              · subst hjp; exact absurd hnw (hcur2 hlt n hgn hnp)
              · exact hprev hlt j (by omega) n (hoth2 j hjp ▸ hgn) hnp hnw
            · refine ⟨hi, hx, hm, hc, fun hlt j hj n hgn hnp hnw => ?_,
                fun r hr _ => by rw [hget] at hr; obtain rfl := Option.some.inj hr; exact hne0⟩
              by_cases hjp : j = place.val
              · subst hjp; rw [hget] at hgn; obtain rfl := Option.some.inj hgn; exact hnot hnw
              · exact hprev hlt j (by omega) n hgn hnp hnw
          obtain ⟨hi3, hx3, hm3, hc3, hoth3, hcur3⟩ := huns_step h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 hlt8 h2.2.2.2.2.2 huns
          refine ⟨hi3, hx3, hm3, hc3, fun hlt j hj n hgn hnp hnw => ?_⟩
          by_cases hjp : j = place.val
          · subst hjp; exact h2.2.2.2.2.1 hlt place.val hj n (hcur3 n hgn hnp) hnp hnw
          · exact h2.2.2.2.2.1 hlt j hj n (hoth3 j hjp ▸ hgn) hnp hnw⟩) hl1
  have h2_eq : LinkEffect.linkOfRow routers = LinkEffect.linkOfRow cache :=
    places_timers_loop2_eq_self hi1 hl2
  rw [h2_eq]; exact ⟨hc1, hq1⟩

theorem placesCreditBound_fail_due_arp {s s' : PLink} {now : U64}
    (hcb : PlacesCreditBound s)
    (hrun : Link.fail_due_arp Effect.Places.placesMem s now = ok s') :
    PlacesCreditBound s' := by
  have hloop : ∀ (k : Nat) (st st' : PLink) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 → PlacesCreditBound st →
      Link.fail_due_arp_loop Effect.Places.placesMem st now at_ = ok st' →
      PlacesCreditBound st' := by
    intro k; induction k with
    | zero =>
      intro st st' at_ _ _ hc hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr; obtain rfl := Library.ok_inj hr; exact hc
    | succ k ih =>
      intro st st' at_ hk hle hc hr
      have hlt : at_ < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left hlt] at hr
      obtain ⟨rows, hrows, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.neighbours = ok rows at hrows
      rw [LinkLayerState.array_as_ref_eq] at hrows; obtain rfl := Library.ok_inj hrows
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hnget⟩ := places_slice_get_eq st.neighbours hn
      obtain ⟨waits, hwaits, hr⟩ := Library.bind_ok_inv hr
      rw [LinkEffect.pending_eq] at hwaits; obtain rfl := Library.ok_inj hwaits
      obtain ⟨next, hstep, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have h1 : PlacesCreditBound next := by
        by_cases hpend : LinkEffect.isPending n.kept
        · rw [ite_eq_left hpend] at hstep
          by_cases h3 : n.sent = ARP_ATTEMPTS
          · rw [ite_eq_left h3] at hstep
            obtain ⟨due, hdue, hstep⟩ := Library.bind_ok_inv hstep
            rw [LinkEffect.spaced_eq] at hdue; obtain rfl := Library.ok_inj hdue
            by_cases hsp : LinkEffect.spacedNow n.asked now = true
            · rw [ite_eq_left hsp] at hstep
              by_cases hover : now ≥ n.failed.until
              · rw [ite_eq_left hover] at hstep
                obtain ⟨cap, hcap, hstep⟩ := Library.bind_ok_inv hstep
                rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
                obtain ⟨⟨went, queued⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep
                simp only [Std.uncurry_apply_pair] at hstep
                cases (LinkEffect.queue_up_effect Effect.Places.placesMem st _ 32#usize went queued).mp hqu with
                | full => simp only [Bool.false_eq_true, ↓reduceIte] at hstep; obtain rfl := Library.ok_inj hstep; exact hc
                | @queued _ _ qlen _ _ _ _ _ _ _ _ hqlen =>
                  simp only [↓reduceIte] at hstep
                  obtain ⟨⟨s1, back⟩, hmut, hstep⟩ := Library.bind_ok_inv hstep
                  change Array.Insts.CoreConvertAsMutSlice.as_mut st.neighbours = ok (s1, back) at hmut
                  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨⟨row, put⟩, himut, hstep⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨hold, _, hstep⟩ := Library.bind_ok_inv hstep
                  obtain ⟨emp, hemp, hstep⟩ := Library.bind_ok_inv hstep
                  rw [LinkEffect.emptied_eq] at hemp; obtain rfl := Library.ok_inj hemp
                  obtain rfl := Library.ok_inj hstep
                  obtain ⟨⟨_, put'⟩, himut', _, hputv⟩ := LinkStationSend.ok_of_spec
                    (Slice.index_mut_usize_spec st.neighbours.to_slice at_ (by simp [Slice.length, Array.val_to_slice, st.neighbours.property]; exact hlt))
                  have hpeq : put = put' := (Library.ok_pair_inj (himut.symm.trans himut')).2
                  let empRow := LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }
                  have hputval : (put empRow).val = st.neighbours.val.set at_.val empRow := by
                    rw [hpeq, hputv]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
                  have hback : (LinkLayerState.arrayMutBack st.neighbours (put empRow)).val = st.neighbours.val.set at_.val empRow := by
                    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact st.neighbours.property), hputval]
                  have hdec := countP_set_dec st.neighbours.val at_.val empRow n (fun r => LinkEffect.isPending r.kept)
                    hnget hpend (by simp [empRow, LinkEffect.emptiedRow, LinkEffect.isPending])
                  unfold PlacesCreditBound pending4Count pending6Count at hc ⊢
                  dsimp only; rw [hback]; omega
              · rw [ite_eq_right hover] at hstep; obtain rfl := Library.ok_inj hstep; exact hc
            · rw [ite_eq_right hsp] at hstep; obtain rfl := Library.ok_inj hstep; exact hc
          · rw [ite_eq_right h3] at hstep; obtain rfl := Library.ok_inj hstep; exact hc
        · rw [ite_eq_right hpend] at hstep; obtain rfl := Library.ok_inj hstep; exact hc
      exact ih next st' at1 (by omega) (by omega) h1 hr
  exact hloop 8 s s' 0#usize rfl (by decide) hcb hrun

/-! ## 2. Credit-bound preservation across `resolve4`, `resolve6`, and `want` -/

theorem placesCreditBound_resolve4 {s s' : PLink} {now : U64} {address : U32}
    (hcb : PlacesCreditBound s)
    (hrun : Link.resolve4 Effect.Places.placesMem s now address = ok s') :
    PlacesCreditBound s' := by
  have hdue_cb : ∀ {s1 : PLink}, LinkEffect.Resolve4Due Effect.Places.placesMem s now s1 →
      PlacesCreditBound s1 := fun hd => by
    cases hd with
    | skip _ => exact hcb
    | fail _ r => exact placesCreditBound_fail_due_arp hcb r
  cases (LinkEffect.resolve4_effect Effect.Places.placesMem s now address s').mp hrun with
  | group _ => exact hcb
  | failed _ _ hdue | unaddressed _ _ _ hdue | held _ _ _ _ _ _ _ hdue => exact hdue_cb hdue
  | full _ _ _ _ _ _ _ _ _ hask hdue =>
    have hk := LinkEffect.ask_at_keeps_parts Effect.Places.placesMem hask
    exact placesCreditBound_of_fields (hdue_cb hdue) (by rw [hk.owed_up_len])
      (by unfold pending4Count; rw [hk.neighbours]) (by unfold pending6Count; rw [hk.nd_cache])
  | @taken s1 _ count at_ p _ _ _ _ _ _ htail hdue =>
    have hcb1 := hdue_cb hdue
    cases htail with
    | noCredit _ _ _ _ => exact hcb1
    | @write rows rowsMut before n back put used1 ready s2 _ hasRef hread hcred _ hforg hasMut hwrite _ hask =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.neighbours = ok rows at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      obtain ⟨hplt, hget⟩ := places_slice_get_eq s1.neighbours hread
      rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
      have hnb1 : (LinkEffect.forgottenHintLink { s1 with neighbours_used := LinkEffect.grownUsed s1.neighbours_used used1 } p).neighbours =
          s1.neighbours := by unfold LinkEffect.forgottenHintLink; rfl
      change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (rowsMut, back) at hasMut
      rw [hnb1, LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
      obtain ⟨⟨n', put'⟩, hwr', hn'v, hput'v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s1.neighbours.to_slice p (by simp [Slice.length, Array.val_to_slice, s1.neighbours.property]; rw [s1.neighbours.property] at hplt; exact hplt))
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hwrite.symm.trans hwr')
      have hn_eq : n = before := by
        have hg : s1.neighbours.val[p.val]? = some n := by
          rw [List.getElem?_eq_getElem hplt]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
        rw [hget] at hg; exact (Option.some.inj hg).symm
      subst hn_eq
      let newRow := LinkEffect.lookupRow at_ count (LinkEffect.pendingAt at_ count n) address n
      have hputval : (put newRow).val = s1.neighbours.val.set p.val newRow := by
        rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      have hk := LinkEffect.ask_at_keeps_parts Effect.Places.placesMem hask
      have hnb' : s'.neighbours.val = s1.neighbours.val.set p.val newRow := by
        rw [hk.neighbours]; dsimp only
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s1.neighbours.property), hputval]
      have hsplit := countP_set_split s1.neighbours.val p.val newRow n (fun r => LinkEffect.isPending r.kept) hget
      unfold PlacesCreditBound pending4Count pending6Count at hcb1 ⊢
      rw [hk.owed_up_len, hk.nd_cache, hnb']; dsimp only [LinkEffect.forgottenHintLink]
      cases hpa : LinkEffect.pendingAt at_ count n with
      | true =>
        have hbp : LinkEffect.isPending n.kept = true := by
          unfold LinkEffect.pendingAt at hpa; split at hpa
          · cases hpa
          · exact hpa
        have hnewp : LinkEffect.isPending newRow.kept = true := LinkEffect.lookupRow_pending at_ count address n
        rw [hbp, hnewp] at hsplit; simp at hsplit; omega
      | false =>
        rw [hpa] at hcred
        cases hcred with
        | credit hcr =>
          have hlt32 := places_has_resolution_credit_spec hcr rfl
          unfold pending4Count pending6Count at hlt32
          split at hsplit <;> split at hsplit <;> omega

theorem placesCreditBound_resolve6 {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hcb : PlacesCreditBound s)
    (hrun : discovery.Link.resolve6 Effect.Places.placesMem s now address = ok s') :
    PlacesCreditBound s' := by
  unfold discovery.Link.resolve6 at hrun
  obtain ⟨b, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨b1, _, hrun⟩ := Library.bind_ok_inv hrun
  split at hrun
  · obtain rfl := Library.ok_inj hrun; exact hcb
  · obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    have h1 : PlacesLinkInv s1 ∧ Top.ExtraSettleInv s1 ∧ PlacesCreditBound s1 := by
      split at hs1
      · exact ⟨(Top.places_timers_inv hinv hs1).1, (Top.places_timers_extra_inv hinv hextra hs1).1,
          (placesCreditBound_timers_and_quiet hinv hextra hmed hcb hs1).1⟩
      · obtain rfl := Library.ok_inj hs1; exact ⟨hinv, hextra, hcb⟩
    cases (LinkEffect.resolve6_now_effect Effect.Places.placesMem s1 now address s').mp hrun with
    | stays _ => exact h1.2.2
    | asks hall _ _ _ _ happ =>
      exact placesCreditBound_apply6 h1.1 h1.2.1 h1.2.2 (fun hc => by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq] at hc)
        (fun _ _ _ _ => places_has_resolution_credit_spec hall.credit rfl) happ

theorem placesCreditBound_want {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hcb : PlacesCreditBound s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Effect.Places.placesMem s now req = ok s') :
    PlacesCreditBound s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hrun
  obtain ⟨⟨m, b⟩, hmb, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  have hmeq : m = s.medium ∧ (b = true ↔ s.medium = .Ip) := by
    cases hm : s.medium <;> rw [hm] at hmb <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmb <;> simp
  cases b with
  | true => simp only [↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun; exact hcb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    have hmed : s.medium ≠ .Ip := fun hip => by have := hmeq.2.mpr hip; cases this
    obtain ⟨s1, hadv, hrun⟩ := Library.bind_ok_inv hrun
    have hi1 := Effect.Interface.places_advance_inv (Top.placesLinkInv_copy (s' := { s with medium := m }) hinv) hadv
    have hx1 := Top.places_advance_extra_inv
      (Top.extraSettleInv_copy (s' := { s with medium := m }) hextra (h11 := hmeq.1) (h14 := hextra.now_lt_max)) hadv
    have hcb1 : PlacesCreditBound s1 := by
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; exact hcb
    have hmed1 : s1.medium ≠ .Ip := by
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
      dsimp only [LinkEffect.advancedLink]; rw [hmeq.1]; exact hmed
    cases hnh : req.next_hop with
    | V4 _ => rw [hnh] at hrun; simp only [lift, Std.bind_ok] at hrun; exact placesCreditBound_resolve4 hcb1 hrun
    | V6 _ => rw [hnh] at hrun; simp only [lift, Std.bind_ok] at hrun; exact placesCreditBound_resolve6 hi1 hx1 hmed1 hcb1 hrun

end RouterProofs.Contained.Link
