import RouterProofs.Top.GlueSettleQuiet

/-! # Quiescence preservation for `sending6` and `resolve4`

Proves that under `PlacesLinkInv`, `ExtraSettleInv`, `NdTimersQuiet`, and
`ArpQuietAt`, `discovery::Link::sending6` and `Link::resolve4`
preserve `PlacesLinkInv`, `owed_up_len`, `NdTimersQuiet`, and `ArpQuietAt`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `discovery::Link::sending6` preserves quiescence -/

/-- `discovery::Link::sending6` preserves `owed_up_len`, `NdTimersQuiet`, `ArpQuietAt`, and `now`. -/
theorem places_sending6_settled {s s' : PLink} {now : U64} {ms : Nat} {address dst : U128}
    (hextra : ExtraSettleInv s) (hnow : now.val = ms) (hlt : ms < U64.max - 1)
    (hq : NdTimersQuiet ms s) (harp : ArpQuietAt ms s)
    (h : discovery.Link.sending6 Effect.Places.placesMem s now address dst = ok s') :
    s'.owed_up_len = s.owed_up_len ∧ NdTimersQuiet ms s' ∧ ArpQuietAt ms s' ∧ s'.now = s.now := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact ⟨rfl, hq, harp, rfl⟩
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have hs1_p : ExtraSettleInv s1 ∧ s1.owed_up_len = s.owed_up_len ∧ s1.nd.cache = s.nd.cache ∧
        s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧ s1.nd.retrans_ms = s.nd.retrans_ms ∧
        s1.nd.dad_transmits = s.nd.dad_transmits ∧ s1.neighbours = s.neighbours ∧
        s1.addresses_len = s.addresses_len ∧ s1.arp_due = s.arp_due ∧ s1.now = s.now := by
      split at hs1
      · obtain ⟨_, hsd, hs1⟩ := Library.bind_ok_inv hs1; obtain rfl := Library.ok_inj hs1
        unfold nd.Nd.set_dest at hsd
        obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
        split at hsd
        · obtain rfl := Library.ok_inj hsd
          exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · dsimp only at hsd
          split at hsd
          · obtain rfl := Library.ok_inj hsd
            exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
            obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
            obtain ⟨⟨_, _⟩, _, hsd⟩ := Library.bind_ok_inv hsd; simp only [Std.uncurry_apply_pair] at hsd
            obtain ⟨⟨_, _⟩, _, hsd⟩ := Library.bind_ok_inv hsd; simp only [Std.uncurry_apply_pair] at hsd
            obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd; obtain rfl := Library.ok_inj hsd
            exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain rfl := Library.ok_inj hs1
        exact ⟨hextra, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hx1, hup1, hc1, hown1, hlen1, hret1, hdt1, hnb1, had1, harpd1, hnow1⟩ := hs1_p
    have hq1 : NdTimersQuiet ms s1 :=
      { dad_quiet := by rw [hown1, hlen1, hdt1, hret1]; exact hq.dad_quiet
        cache_deadline_gt := by rw [hc1]; exact hq.cache_deadline_gt
        cache_unsendable_quiet := by
          intro t ht j hj n hget hne hw hasrc hht
          rw [hc1] at hget
          rw [places_assigned_source_congr hown1 hlen1] at hasrc
          rw [places_has_tentative_congr hown1 hlen1] at hht
          unfold discovery.Link.ns_ready; rw [hret1]
          exact hq.cache_unsendable_quiet t ht j hj n hget hne hw hasrc hht
        cache_unsendable_tentative_quiet := by
          intro t ht j hj n hget hne hw hasrc hht
          rw [hc1] at hget
          rw [places_assigned_source_congr hown1 hlen1] at hasrc
          rw [places_has_tentative_congr hown1 hlen1] at hht
          unfold discovery.Link.ns_ready; rw [hret1]
          exact hq.cache_unsendable_tentative_quiet t ht j hj n hget hne hw hasrc hht }
    have harp1 := arpQuietAt_of_eq harp had1 harpd1 hnb1
    obtain ⟨at_, hplace, h⟩ := Library.bind_ok_inv h
    obtain ⟨clen, hclen, h⟩ := Library.bind_ok_inv h
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    by_cases h8 : at_ = 8#usize
    · rw [ite_eq_left h8] at h; obtain rfl := Library.ok_inj h; exact ⟨hup1, hq1, harp1, hnow1⟩
    · rw [ite_eq_right h8] at h
      obtain ⟨hle8, hfound, _⟩ := places_nd_place_spec hplace
      have hlt8 : at_.val < 8 := by
        have : at_.val ≠ 8 := fun hc => h8 (UScalar.eq_of_val_eq hc); omega
      obtain ⟨ha0, hmap⟩ := hfound hlt8
      obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨n, hn, h⟩ := Library.bind_ok_inv h
      have hlen8 : at_.val < s1.nd.cache.to_slice.length := by
        simp only [Slice.length, Array.val_to_slice, s1.nd.cache.property]; scalar_tac
      obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s1.nd.cache.to_slice at_ hlen8)
      obtain rfl := Library.ok_inj (hn.symm.trans hn')
      have hn_get : s1.nd.cache.val[at_.val]? = some n := by
        rw [List.getElem?_eq_getElem (by rw [s1.nd.cache.property]; scalar_tac)]
        simpa [Array.val_to_slice] using congrArg some hn'v.symm
      rw [hn_get] at hmap
      have hna : n.address = address := Option.some.inj hmap
      obtain ⟨⟨r, b3⟩, hb3, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨sw, b4⟩, hb4, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
      have hs2_eq : s2 = s1 := by
        by_cases hcond : (b3 && b4) = true
        · rw [ite_eq_left hcond] at hs2
          have hr_eq : n.entry.reach = .Reachable ∧ r = .Reachable := by
            cases hr' : n.entry.reach with
            | Reachable => rw [hr'] at hb3; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hb3; exact ⟨rfl, rfl⟩
            | Incomplete | Stale | Delay | Probe =>
              rw [hr'] at hb3; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hb3; simp at hcond
          have hdl_gt : now.val < n.deadline.val := hnow ▸ hq1.cache_deadline_gt at_.val hlt8 n hn_get (hna.symm ▸ ha0)
          have hff : n.failed = false := by
            cases hf : n.failed with
            | false => rfl
            | true => exact absurd hr_eq.1 ((hx1.cache_deadline_inv at_.val hlt8 n hn_get (hna.symm ▸ ha0)).1 hf).2
          unfold discovery.Link.neighbour_timer at hs2
          rw [hff, hr_eq.2] at hs2; simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          rw [LinkLayerState.elapsed_spec] at hs2
          have hcd := (hx1.cache_deadline_inv at_.val hlt8 n hn_get (hna.symm ▸ ha0)).2.2 hff
          rw [hr_eq.1] at hcd
          have hnot_el : ¬ (n.since.val + s1.nd.reachable_ms.val ≤ now.val) := by omega
          simp only [hnot_el, decide_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hs2
          exact (Library.ok_inj hs2).symm
        · rw [ite_eq_right hcond] at hs2; exact (Library.ok_inj hs2).symm
      subst s2
      obtain ⟨sl2, hsl2, h⟩ := Library.bind_ok_inv h
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl2 at hsl2
      rw [LinkLayerState.array_as_ref_eq] at hsl2; obtain rfl := Library.ok_inj hsl2
      obtain ⟨n1, hn1, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj (hn'.symm.trans hn1)
      obtain ⟨⟨r1, b5⟩, hb5, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      by_cases hb5t : b5 = true
      · rw [ite_eq_left hb5t] at h
        have hr1_st : n.entry.reach = .Stale ∧ r1 = .Stale := by
          cases hr' : n.entry.reach with
          | Stale => rw [hr'] at hb5; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hb5; exact ⟨rfl, rfl⟩
          | Incomplete | Reachable | Delay | Probe =>
            rw [hr'] at hb5; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hb5; cases hb5t
        obtain ⟨⟨after1, actions⟩, hnud, happ⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at happ
        cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
        | sendDelay _ hst =>
          rw [LinkEffect.in_state_eq] at hst; obtain rfl := Library.ok_inj hst
          cases (LinkEffect.apply6_effect Effect.Places.placesMem s1 now address (some _) _ .No s').mp happ with
          | unreachable _ hunr _ => simp [LinkEffect.no_actions_eq] at hunr
          | @kept s1a pl len hsettle hrest =>
            have hs1a_eq : s1a = s1 := by
              cases hsettle.routers with
              | keep _ => rfl
              | remove hrem _ => simp [LinkEffect.no_actions_eq] at hrem
            subst s1a
            have hlen8a : len = 8#usize := by
              have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs
              exact (Library.ok_inj hs).symm
            subst len
            have hpl_eq : pl = at_ := Library.ok_inj (hsettle.place.symm.trans hplace)
            subst pl
            cases hrest with
            | full h8' _ _ | evictRefused h8' _ _ _ _ _ _ _ _ | fresh h8' _ _ _ _ => exact absurd h8' h8
            | @update _ _ before s2a same _ _ _ _ _ _ hpl =>
              have hs2a_eq : s2a = s1 := by
                cases hpl.evict with | keep _ => rfl | note ht _ _ _ => cases ht
              subst s2a
              have hbef_eq : before = n := by
                have hsl := hpl.slice
                change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok _ at hsl
                rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
                exact Library.ok_inj (hpl.row.symm.trans hn')
              have hsame_f : same = false := by
                have hsr := hpl.sameReach
                rw [hbef_eq, hr1_st.1] at hsr
                unfold discovery.same_reach at hsr
                exact (Library.ok_inj hsr).symm
              obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ :=
                LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
              change Array.Insts.CoreConvertAsMutSlice.as_mut s1.nd.cache = ok (rows, back) at hmut
              rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
              have hwr_eq : ∀ {x : nd.Neighbour6}, Slice.update s1.nd.cache.to_slice at_ x = ok written →
                  written.val = s1.nd.cache.val.set at_.val x := by
                intro x hx
                obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s1.nd.cache.to_slice at_ x hlen8)
                obtain rfl := Library.ok_inj (hx.symm.trans hwr')
                rw [hwr'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
              have hwrval := hwr_eq hupd
              have hback : s'.nd.cache.val = (LinkLayerState.arrayMutBack s1.nd.cache written).val := by
                rw [hkfin.nd_cache]
              rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwrval, List.length_set]; exact s1.nd.cache.property),
                hwrval] at hback
              refine ⟨hkfin.owed_up_len.trans hup1, ?_,
                arpQuietAt_of_eq harp1 hkfin.addresses_len hkfin.arp_due hkfin.neighbours,
                hkfin.now.trans hnow1⟩
              refine {
                dad_quiet := by
                  rw [hkfin.nd_own, hkfin.nd_own_len, hkfin.nd_dad_transmits, hkfin.nd_retrans_ms]
                  exact hq1.dad_quiet
                cache_deadline_gt := by
                  intro j hj m hget hm0; rw [hback] at hget
                  by_cases hja : j = at_.val
                  · subst hja; rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hget
                    obtain rfl := Option.some.inj hget
                    cases hpl.stamp with
                    | stamp _ htimer =>
                      cases htimer with
                      | delay _ hact =>
                        have hv := places_active_at_sat_add_val hact
                        have hd : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
                        dsimp only; omega
                      | incomplete hbad | reachable hbad _ | stale hbad | probe hbad => cases hbad
                    | keep hkept =>
                      simp [LinkEffect.apply6Restamp, LinkEffect.apply6Moved, hsame_f] at hkept
                  · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                    exact hq1.cache_deadline_gt j hj m hget hm0
                cache_unsendable_quiet := by
                  intro t ht j hj m hget hm0 hw hasrc' hht'
                  rw [hback] at hget
                  by_cases hja : j = at_.val
                  · subst hja; rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hget
                    obtain rfl := Option.some.inj hget
                    simp [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, LinkEffect.apply6Moved,
                      LinkEffect.no_actions_eq, hsame_f] at hw
                  · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                    rw [places_assigned_source_congr hkfin.nd_own hkfin.nd_own_len] at hasrc'
                    rw [places_has_tentative_congr hkfin.nd_own hkfin.nd_own_len] at hht'
                    unfold discovery.Link.ns_ready; rw [hkfin.nd_retrans_ms]
                    exact hq1.cache_unsendable_quiet t ht j hj m hget hm0 hw hasrc' hht'
                cache_unsendable_tentative_quiet := by
                  intro t ht j hj m hget hm0 hw hasrc' hht'
                  rw [hback] at hget
                  by_cases hja : j = at_.val
                  · subst hja; rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hget
                    obtain rfl := Option.some.inj hget
                    simp [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, LinkEffect.apply6Moved,
                      LinkEffect.no_actions_eq, hsame_f] at hw
                  · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                    rw [places_assigned_source_congr hkfin.nd_own hkfin.nd_own_len] at hasrc'
                    rw [places_has_tentative_congr hkfin.nd_own hkfin.nd_own_len] at hht'
                    unfold discovery.Link.ns_ready; rw [hkfin.nd_retrans_ms]
                    exact hq1.cache_unsendable_tentative_quiet t ht j hj m hget hm0 hw hasrc' hht' }
        | sendSame hne _ => exact absurd hr1_st.2 hne
      · rw [ite_eq_right hb5t] at h; obtain rfl := Library.ok_inj h
        exact ⟨hup1, hq1, harp1, hnow1⟩

/-! ## 2. `Link::resolve4` preserves quiescence -/

/-- `Link::resolve4` preserves `owed_up_len`, `nd`, `ArpQuietAt`, and `now`. -/
theorem places_resolve4_settled {s s' : PLink} {now : U64} {ms : Nat} {address : U32}
    (hnow : now.val = ms) (harp : ArpQuietAt ms s)
    (h : Link.resolve4 Effect.Places.placesMem s now address = ok s') :
    s'.owed_up_len = s.owed_up_len ∧ s'.nd = s.nd ∧ ArpQuietAt ms s' ∧ s'.now = s.now := by
  have hdue : ∀ {s0 : PLink}, LinkEffect.Resolve4Due Effect.Places.placesMem s now s0 → s0 = s := fun due => by
    cases due with
    | skip _ => rfl
    | fail hge r =>
      rcases harp with ⟨_, hlt⟩ | hfq
      · exact absurd hge (by scalar_tac)
      · exact places_fail_due_arp_noop_of_quiet hnow hfq r
  cases (LinkEffect.resolve4_effect Effect.Places.placesMem s now address s').mp h with
  | group _ => exact ⟨rfl, rfl, harp, rfl⟩
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due =>
    obtain rfl := (hdue due).symm; exact ⟨rfl, rfl, harp, rfl⟩
  | @full _ _ _ _ _ _ _ _ haddr _ _ _ _ _ _ hask due =>
    obtain rfl := (hdue due).symm
    have hk := LinkEffect.ask_at_keeps_parts Effect.Places.placesMem hask
    have hfq : ArpFailQuiet ms s := by
      rcases harp with ⟨h0, _⟩ | hf
      · exact absurd h0 haddr
      · exact hf
    exact ⟨hk.owed_up_len, hk.nd, Or.inr (fun t ht j hj n hget => hfq t ht j hj n (hk.neighbours ▸ hget)), hk.now⟩
  | @taken _ _ count at_ p _ _ haddr _ _ _ htail due =>
    obtain rfl := (hdue due).symm
    have hfq : ArpFailQuiet ms s := by
      rcases harp with ⟨h0, _⟩ | hf
      · exact absurd h0 haddr
      · exact hf
    cases htail with
    | noCredit _ _ _ _ => exact ⟨rfl, rfl, Or.inr hfq, rfl⟩
    | @write rows rowsMut before n back put used1 ready s1 _ hasRef hread _ _ hforg hasMut hwrite _ hask =>
      have hk := LinkEffect.ask_at_keeps_parts Effect.Places.placesMem hask
      rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok rows at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (rowsMut, back) at hasMut
      rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
      have hplt := slice_index_mut_lt hwrite
      obtain ⟨⟨n', put'⟩, hwr', hn'v, hput'v⟩ :=
        LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice p hplt)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hwrite.symm.trans hwr')
      obtain ⟨b', hb', hb'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice p hplt)
      obtain rfl := Library.ok_inj (hread.symm.trans hb')
      have hbn : before = n := hb'v.trans hn'v.symm
      have hn_get : s.neighbours.val[p.val]? = some n := by
        rw [List.getElem?_eq_getElem (by simpa [Slice.length, Array.val_to_slice] using hplt)]
        simpa [Array.val_to_slice] using congrArg some hn'v.symm
      let newRow := LinkEffect.lookupRow at_ count (LinkEffect.pendingAt at_ count before) address n
      have hputval : (put newRow).val = s.neighbours.val.set p.val newRow := by
        rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      have hback : (LinkLayerState.arrayMutBack s.neighbours (put newRow)).val =
          s.neighbours.val.set p.val newRow := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s.neighbours.property), hputval]
      refine ⟨hk.owed_up_len, hk.nd, Or.inr ?_, hk.now⟩
      intro t ht j hj r hget hp h3 hsp
      rw [hk.neighbours, hback] at hget
      by_cases hjp : j = p.val
      · subst hjp; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hplt)] at hget
        obtain rfl := Option.some.inj hget
        dsimp only [newRow] at h3 hsp ⊢
        unfold LinkEffect.lookupRow LinkEffect.roundRow LinkEffect.startRow LinkEffect.pendingAt at h3 hsp ⊢
        by_cases heq : at_ = count
        · rw [ite_eq_left heq, ite_eq_left heq] at h3
          simp [LinkEffect.arp_attempts_eq] at h3
        · rw [ite_eq_right heq, ite_eq_right heq] at h3 hsp ⊢
          rw [hbn] at h3 hsp ⊢
          by_cases hpn : LinkEffect.isPending n.kept = true
          · rw [ite_eq_left hpn] at h3 hsp ⊢
            exact hfq t ht p.val hj n hn_get hpn h3 hsp
          · rw [ite_eq_right hpn] at h3
            simp [LinkEffect.arp_attempts_eq] at h3
      · rw [List.getElem?_set_ne (Ne.symm hjp)] at hget
        exact hfq t ht j hj r hget hp h3 hsp

end RouterProofs.Top
