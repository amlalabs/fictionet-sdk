import RouterProofs.Top.GlueSettleQuiet
import LinkLayer.Lemmas.Arp.Rearm

/-! # Quiescence preservation for `sending6`, `resolve4`, and `emit`

Proves that under `PlacesLinkInv`, `ExtraSettleInv`, `NdTimersQuiet`, and
`ArpQuietAt`, `discovery::Link::sending6`, `Link::resolve4`, and `Link::emit`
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

private theorem places_assigned_source_set_tentative {s : PLink}
    {own' : Std.Array nd.Own 8#usize} {idx : Nat} {oldO newO : nd.Own}
    (hlen : s.nd.own_len.val ≤ 8) (hidx : idx < s.nd.own_len.val)
    (hback : own'.val = s.nd.own.val.set idx newO)
    (hold : s.nd.own.val[idx]? = some oldO)
    (hold_t : oldO.state = .Tentative) (hnew_t : newO.state = .Tentative)
    (hasrc' : nd.Nd.assigned_source Effect.Places.placesMem { s.nd with own := own' } = ok 0#u128) :
    nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 := by
  unfold nd.Nd.assigned_source at hasrc' ⊢
  obtain ⟨sl', hsl', hloop'⟩ := Library.bind_ok_inv hasrc'
  obtain ⟨hsl'_len, hsl'_get⟩ := places_nd_owned_spec (n := { s.nd with own := own' }) hlen hsl'
  dsimp only at hsl'_len hsl'_get
  have howned1 : ∃ sl1, nd.Nd.owned Effect.Places.placesMem s.nd = ok sl1 := by
    unfold nd.Nd.owned
    change ∃ sl1, (do
      let sr ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) sr
        { «end» := s.nd.own_len }) = ok sl1
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hb : s.nd.own_len.val ≤ s.nd.own.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.own.property]; omega
    rw [ite_eq_left hb]; exact ⟨_, rfl⟩
  obtain ⟨sl1, hsl1⟩ := howned1
  obtain ⟨hsl1_len, hsl1_get⟩ := places_nd_owned_spec hlen hsl1
  rw [hsl1, Std.bind_ok]
  have hsame : ∀ (k : Nat) (at_ : Usize),
      s.nd.own_len.val - at_.val = k → at_.val ≤ s.nd.own_len.val →
      nd.Nd.assigned_source_loop sl1 at_ = nd.Nd.assigned_source_loop sl' at_ := by
    intro k; induction k with
    | zero =>
      intro at_ _ _
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by scalar_tac),
          nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by scalar_tac)]
    | succ k ih =>
      intro at_ _ _
      have hone : (1#usize).val = 1 := rfl
      have h8v : (8#usize).val = 8 := rfl
      obtain ⟨o1, ho1, ho1v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl1 at_ (by omega))
      obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl' at_ (by omega))
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by scalar_tac), ho1, Std.bind_ok,
          nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by scalar_tac), ho', Std.bind_ok]
      have hg1 : s.nd.own.val[at_.val]? = some o1 := by
        have h := hsl1_get at_.val (by omega)
        rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)] at h
        rw [← h]; exact congrArg some ho1v.symm
      have hg' : own'.val[at_.val]? = some o' := by
        have h := hsl'_get at_.val (by omega)
        rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)] at h
        rw [← h]; exact congrArg some ho'v.symm
      rw [hback] at hg'
      by_cases hja : at_.val = idx
      · rw [hja, List.getElem?_set_self (by rw [s.nd.own.property]; omega)] at hg'
        obtain rfl := Option.some.inj hg'
        rw [hja, hold] at hg1; obtain rfl := Option.some.inj hg1
        rw [hold_t, hnew_t]
        simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih at1 (by omega) (by omega)
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'
        rw [hg1] at hg'; obtain rfl := Option.some.inj hg'
        cases o1.state with
        | Assigned =>
          cases o1.anycast with
          | false => simp only [Std.bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
          | true =>
            simp only [Std.bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hat1]
            exact ih at1 (by omega) (by omega)
        | Tentative | Duplicate =>
          simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
          exact ih at1 (by omega) (by omega)
  rw [hsame s.nd.own_len.val 0#usize (by scalar_tac) (by scalar_tac)]
  exact hloop'

/-! ## 3. `Link::emit` preserves `PlacesLinkInv` and quiescence -/

/-- `Link::emit` preserves `PlacesLinkInv`, `owed_up_len`, `NdTimersQuiet`, and `ArpQuietAt`,
and advances `now` to `ms`. -/
theorem places_emit_inv_and_settled {s s' : PLink} {now : U64} {ms : Nat} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (hnow_le : s.now.val ≤ ms) (hnow : now.val = ms) (hlt : ms < U64.max - 1)
    (hq : NdTimersQuiet ms s) (harp : ArpQuietAt ms s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s now out = ok (s', out')) :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ NdTimersQuiet ms s' ∧
      ArpQuietAt ms s' ∧ s'.now.val = ms := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
  rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
  have hi1 : PlacesLinkInv (LinkEffect.advancedLink s now) := placesLinkInv_copy hinv
  have hs1now : (LinkEffect.advancedLink s now).now.val = ms := by
    rw [LinkEffect.advancedLink, LinkEffect.advancedNow_val]; omega
  have hq1 : NdTimersQuiet ms (LinkEffect.advancedLink s now) := ndTimersQuiet_of_nd_eq hq rfl
  have harp1 : ArpQuietAt ms (LinkEffect.advancedLink s now) := arpQuietAt_of_eq harp rfl rfl rfl
  by_cases ho : s.owed_len = 0#usize
  · rw [show (LinkEffect.advancedLink s now).owed_len = 0#usize from ho, ite_eq_left rfl] at h
    obtain ⟨⟨b, s2, out1⟩, hnd, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hnd_post : (b = true → PlacesLinkInv s2 ∧ s2.owed_up_len = s.owed_up_len ∧
          NdTimersQuiet ms s2 ∧ ArpQuietAt ms s2 ∧ s2.now.val = ms) ∧
        (b = false → s2 = LinkEffect.advancedLink s now) := by
      unfold discovery.Link.write_nd_ready at hnd
      obtain ⟨dad_at, hdad, hnd⟩ := Library.bind_ok_inv hnd
      by_cases hd_lt : dad_at < s.nd.own_len
      · rw [ite_eq_left (show dad_at < (LinkEffect.advancedLink s now).nd.own_len from hd_lt)] at hnd
        obtain ⟨⟨s2', _⟩, hemit, hnd⟩ := Library.bind_ok_inv hnd; simp only [Std.uncurry_apply_pair] at hnd
        obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hnd)
        refine ⟨fun _ => ?_, fun hc => by cases hc⟩
        unfold discovery.Link.emit_dad at hemit
        obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
        simp only [lift, Std.bind_ok] at hemit
        obtain ⟨dl, hdl, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨⟨_, back⟩, hmut, hemit⟩ := Library.bind_ok_inv hemit
        change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok _ at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨⟨tested, put⟩, himut, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨i1, _, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hemit
        have hlt_at : dad_at.val < s.nd.own.to_slice.length := by
          have := hinv.own_len_le
          simp [Slice.length, Array.val_to_slice, s.nd.own.property]; scalar_tac
        obtain ⟨⟨_, put'⟩, him', ht'v, hput'v⟩ :=
          LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.own.to_slice dad_at hlt_at)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
        have hback : (LinkLayerState.arrayMutBack s.nd.own
            (put { tested with dad := { sent := i1 }, deadline := dl, last := (LinkEffect.advancedLink s now).now, refused := .Never })).val =
            s.nd.own.val.set dad_at.val { tested with dad := { sent := i1 }, deadline := dl, last := (LinkEffect.advancedLink s now).now, refused := .Never } := by
          have hp : ∀ x, (put x).val = s.nd.own.val.set dad_at.val x := by
            intro x; rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
          rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s.nd.own.property), hp]
        have hdl_val := places_active_at_sat_add_val hdl
        rw [hs1now] at hdl_val; dsimp only [LinkEffect.advancedLink] at hdl_val
        have hret_pos : 0 < s.nd.retrans_ms.val := hinv.retrans_pos
        have htent_at : tested.state = .Tentative := by
          have hloop_t : ∀ (owned : Slice nd.Own) (k : Nat) (at_ res : Usize),
              owned.length - at_.val = k → at_.val ≤ owned.length →
              discovery.Link.ready_dad_loop (LinkEffect.advancedLink s now).now
                (core.convert.num.FromU32U8.from s.nd.dad_transmits) s.nd.retrans_ms owned at_ = ok res →
              res.val < owned.length → ∃ o, owned.val[res.val]? = some o ∧ o.state = .Tentative := by
            intro owned k; induction k with
            | zero =>
              intro at_ res _ _ hr hlt'
              rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
              obtain rfl := Library.ok_inj hr; scalar_tac
            | succ k ih =>
              intro at_ res _ _ hr hlt'
              rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
              obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
              obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
              obtain rfl := Library.ok_inj (ho.symm.trans ho')
              obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
              obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
              obtain ⟨b2, hb2, hr⟩ := Library.bind_ok_inv hr
              split at hr
              · rename_i hc; obtain rfl := Library.ok_inj hr
                have hb2t : b2 = true := by
                  simp only [Bool.and_eq_true] at hc; exact hc.1.1
                have hst : o.state = .Tentative := by
                  cases hs : o.state with
                  | Tentative => rfl
                  | Assigned | Duplicate => rw [hs] at hb2; obtain rfl := Library.ok_inj hb2; cases hb2t
                exact ⟨o, by rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some ho'v.symm, hst⟩
              · obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
                have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
                exact ih at1 res (by omega) (by omega) hr hlt'
          unfold discovery.Link.ready_dad at hdad
          simp only [lift, Std.bind_ok] at hdad
          obtain ⟨owned, howned, hdad⟩ := Library.bind_ok_inv hdad
          obtain ⟨hown_len, hown_get⟩ := places_nd_owned_spec hinv.own_len_le howned
          obtain ⟨o, ho_get, ho_st⟩ := hloop_t owned owned.length 0#usize dad_at (by scalar_tac) (Nat.zero_le _) hdad (by scalar_tac)
          rw [hown_get dad_at.val (by scalar_tac)] at ho_get
          have ht_get : s.nd.own.val[dad_at.val]? = some tested := by
            rw [List.getElem?_eq_getElem (by simpa [Slice.length, Array.val_to_slice] using hlt_at)]
            simpa [Array.val_to_slice] using congrArg some ht'v.symm
          rw [ht_get] at ho_get; obtain rfl := Option.some.inj ho_get; exact ho_st
        let newOwn : nd.Own := { tested with
          dad := { sent := i1 }, deadline := dl,
          last := (LinkEffect.advancedLink s now).now, refused := .Never }
        refine ⟨placesLinkInv_copy hi1, rfl, ?_, harp1, hs1now⟩
        refine {
          dad_quiet := by
            intro j hj o hget hst; rw [hback] at hget
            by_cases hja : j = dad_at.val
            · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_at)] at hget
              obtain rfl := Option.some.inj hget; exact Or.inl (by dsimp only; omega)
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hq1.dad_quiet j hj o hget hst
          cache_deadline_gt := hq1.cache_deadline_gt
          cache_unsendable_quiet := by
            intro _ _ _ _ _ _ _ _ _ hht'
            have hht_true := places_has_tentative_of_mem
              (n := { s.nd with own := LinkLayerState.arrayMutBack s.nd.own (put newOwn) })
              (idx := dad_at.val) (o := newOwn)
              hinv.own_len_le hd_lt
              (by rw [hback, List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_at)])
              htent_at
            cases Library.ok_inj (hht_true.symm.trans hht')
          cache_unsendable_tentative_quiet := by
            intro t ht j hj n hget hne hw hasrc' _
            have htested_get : s.nd.own.val[dad_at.val]? = some tested := by
              rw [List.getElem?_eq_getElem (by simpa [Slice.length, Array.val_to_slice] using hlt_at)]
              simpa [Array.val_to_slice] using congrArg some ht'v.symm
            have hht_orig : nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true :=
              places_has_tentative_of_mem hinv.own_len_le hd_lt htested_get htent_at
            have hasrc_orig : nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 :=
              places_assigned_source_set_tentative hinv.own_len_le hd_lt hback htested_get htent_at htent_at hasrc'
            exact hq1.cache_unsendable_tentative_quiet t ht j hj n hget hne hw hasrc_orig hht_orig }
      · rw [ite_eq_right (show ¬ dad_at < (LinkEffect.advancedLink s now).nd.own_len from hd_lt)] at hnd
        obtain ⟨ns_at, _, hnd⟩ := Library.bind_ok_inv hnd
        obtain ⟨clen, hclen, hnd⟩ := Library.bind_ok_inv hnd
        rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
        by_cases hns_lt : ns_at < 8#usize
        · rw [ite_eq_left hns_lt] at hnd
          obtain ⟨⟨s2', _⟩, hemit, hnd⟩ := Library.bind_ok_inv hnd; simp only [Std.uncurry_apply_pair] at hnd
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hnd)
          refine ⟨fun _ => ?_, fun hc => by cases hc⟩
          unfold discovery.Link.emit_ns at hemit
          obtain ⟨sl, hsl, hemit⟩ := Library.bind_ok_inv hemit
          change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
          rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
          obtain ⟨n, hn, hemit⟩ := Library.bind_ok_inv hemit
          obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
          obtain ⟨⟨e, _, _⟩, he, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
          have he_eq : e = n.entry := by
            cases hw : n.want_ns <;> rw [hw] at he
            · exact (Library.ok_pair_inj he).1.symm
            · obtain ⟨_, _, he⟩ := Library.bind_ok_inv he
              obtain ⟨_, _, he⟩ := Library.bind_ok_inv he; exact (Library.ok_pair_inj he).1.symm
            · exact (Library.ok_pair_inj he).1.symm
          subst e
          obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
          obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
          obtain ⟨⟨_, dl⟩, hdl, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨⟨_, back⟩, hmut, hemit⟩ := Library.bind_ok_inv hemit
          change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.cache = ok _ at hmut
          rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
          simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨⟨entry, put⟩, himut, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
          simp only [lift, Std.bind_ok] at hemit
          obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj hemit
          have hlt_ns : ns_at.val < s.nd.cache.to_slice.length := by
            simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac
          obtain ⟨⟨en', put'⟩, him', hen'v, hput'v⟩ :=
            LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.cache.to_slice ns_at hlt_ns)
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
          obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice ns_at hlt_ns)
          obtain rfl := Library.ok_inj (hn.symm.trans hn')
          have hen_eq : entry = n := hen'v.trans hn'v.symm
          clear hen'v; subst entry
          have hdl_gt : ms < dl.val := by
            have hret_pos := hinv.retrans_pos
            have hrch_pos := hextra.reachable_pos
            have hdel_pos : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
            cases hr : n.entry.reach <;> rw [hr] at hdl
            · simp only [lift, Std.bind_ok] at hdl
              obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
              have hv := places_active_at_sat_add_val hd1
              rw [hs1now] at hv; dsimp only [LinkEffect.advancedLink] at hv; omega
            · simp only [lift, Std.bind_ok] at hdl
              obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
              have hv := places_active_at_sat_add_val hd1
              rw [hs1now] at hv; dsimp only [LinkEffect.advancedLink] at hv; omega
            · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl; rw [LinkLayerState.u64_max_val]; omega
            · simp only [lift, Std.bind_ok] at hdl
              obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
              have hv := places_active_at_sat_add_val hd1
              rw [hs1now] at hv; omega
            · simp only [lift, Std.bind_ok] at hdl
              obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
              have hv := places_active_at_sat_add_val hd1
              rw [hs1now] at hv; dsimp only [LinkEffect.advancedLink] at hv; omega
          have hback : (LinkLayerState.arrayMutBack s.nd.cache
              (put { n with
                since := (LinkEffect.advancedLink s now).now, deadline := dl,
                sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing,
                ns_spaced_from := .At (LinkEffect.advancedLink s now).now })).val =
              s.nd.cache.val.set ns_at.val { n with
                since := (LinkEffect.advancedLink s now).now, deadline := dl,
                sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing,
                ns_spaced_from := .At (LinkEffect.advancedLink s now).now } := by
            have hp : ∀ x, (put x).val = s.nd.cache.val.set ns_at.val x := by
              intro x; rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
            rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s.nd.cache.property), hp]
          refine ⟨placesLinkInv_copy hi1, rfl, ?_, harp1, hs1now⟩
          refine {
            dad_quiet := hq1.dad_quiet
            cache_deadline_gt := by
              intro j hj m hget hm0; rw [hback] at hget
              by_cases hja : j = ns_at.val
              · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_ns)] at hget
                obtain rfl := Option.some.inj hget; exact hdl_gt
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hq1.cache_deadline_gt j hj m hget hm0
            cache_unsendable_quiet := by
              intro t ht j hj m hget hm0 hw hasrc' hht'; rw [hback] at hget
              by_cases hja : j = ns_at.val
              · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_ns)] at hget
                obtain rfl := Option.some.inj hget; exact absurd rfl hw
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                exact hq1.cache_unsendable_quiet t ht j hj m hget hm0 hw hasrc' hht'
            cache_unsendable_tentative_quiet := by
              intro t ht j hj m hget hm0 hw hasrc' hht'; rw [hback] at hget
              by_cases hja : j = ns_at.val
              · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_ns)] at hget
                obtain rfl := Option.some.inj hget; exact absurd rfl hw
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                exact hq1.cache_unsendable_tentative_quiet t ht j hj m hget hm0 hw hasrc' hht' }
        · rw [ite_eq_right hns_lt] at hnd
          obtain ⟨rs, hrs, hnd⟩ := Library.bind_ok_inv hnd
          rw [places_ready_rs_false (extraSettleInv_advancedLink hextra)] at hrs
          obtain rfl := Library.ok_inj hrs
          simp only [Bool.false_eq_true, ↓reduceIte] at hnd
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hnd)
          exact ⟨fun hc => (by cases hc), fun _ => rfl⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
      exact hnd_post.1 rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := hnd_post.2 rfl
      unfold Link.write_request at h
      obtain ⟨at_, hwanted, h⟩ := Library.bind_ok_inv h
      obtain ⟨cnt, hcnt, h⟩ := Library.bind_ok_inv h
      rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt
      by_cases heq : at_ = 8#usize
      · rw [ite_eq_left heq] at h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
        exact ⟨hi1, rfl, hq1, harp1, hs1now⟩
      · rw [ite_eq_right heq] at h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨_, back⟩, hmut, h⟩ := Library.bind_ok_inv h
        change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok _ at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨⟨n1, put⟩, himut, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
        obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, hrearm, h⟩ := Library.bind_ok_inv h
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
        obtain ⟨_, rfl⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem hrearm
        have haddr_ne : s.addresses_len ≠ 0#usize := by
          cases (LinkEffect.wanted_effect Effect.Places.placesMem _ _ at_).mp hwanted with
          | unaddressed hlen _ =>
            rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
            exact absurd rfl heq
          | scan _ haddr _ => exact haddr
        have hfq : ArpFailQuiet ms s := by
          rcases harp with ⟨h0, _⟩ | hf
          · exact absurd h0 haddr_ne
          · exact hf
        have hlt_a := slice_index_mut_lt himut
        obtain ⟨⟨_, put'⟩, him', _, hput'v⟩ :=
          LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice at_ hlt_a)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
        have hback : (LinkLayerState.arrayMutBack s.neighbours
            (put { n1 with kept := .Unresolved, sent := i1, asked := .At (LinkEffect.advancedLink s now).now })).val =
            s.neighbours.val.set at_.val
              { n1 with kept := .Unresolved, sent := i1, asked := .At (LinkEffect.advancedLink s now).now } := by
          have hp : ∀ x, (put x).val = s.neighbours.val.set at_.val x := by
            intro x; rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
          rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s.neighbours.property), hp]
        refine ⟨placesLinkInv_copy hi1, rfl, ndTimersQuiet_of_nd_eq hq1 rfl, Or.inr ?_, hs1now⟩
        intro t ht j hj r hget hp h3 hsp
        rw [hback] at hget
        by_cases hja : j = at_.val
        · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_a)] at hget
          obtain rfl := Option.some.inj hget
          dsimp only at hsp
          have hwe : when_elapsed (.At (LinkEffect.advancedLink s now).now) t RETRY_MS = ok true := by
            have hs := LinkEffect.spaced_eq (.At (LinkEffect.advancedLink s now).now) t
            unfold spaced at hs; rw [hsp] at hs; exact hs
          rw [LinkLayerState.when_elapsed_spec] at hwe
          have hel : (LinkEffect.advancedLink s now).now.val + RETRY_MS.val ≤ t.val :=
            of_decide_eq_true (Library.ok_inj hwe)
          have hret : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
          omega
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
          exact hfq t ht j hj r hget hp h3 hsp
  · rw [ite_eq_right (show ¬ (LinkEffect.advancedLink s now).owed_len = 0#usize from ho)] at h
    obtain ⟨⟨owed, s2⟩, hpop, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hs2_eq : s' = s2 := by
      cases owed with
      | Arp _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; exact (Library.ok_pair_inj h).1.symm
      | Nd _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; exact (Library.ok_pair_inj h).1.symm
    subst s2
    cases (LinkEffect.pop_owed_effect Effect.Places.placesMem (LinkEffect.advancedLink s now) 0#usize owed s').mp hpop with
    | later hne _ _ _ _ _ _ => exact absurd rfl hne
    | @first ring _ start len _ hread _ _ hnext hcnt =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.owed = ok ring at hread
      rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
      have hstart_lt : start.val < 8 := by
        have hlen8 : (Slice.len s.owed.to_slice).val = 8 := by
          rw [Slice.len_val]; simp only [Slice.length, Array.val_to_slice, s.owed.property]; decide
        unfold after at hnext
        obtain ⟨_, _, hnext⟩ := Library.bind_ok_inv hnext
        split at hnext
        · obtain rfl := Library.ok_inj hnext; scalar_tac
        · obtain rfl := Library.ok_inj hnext; decide
      exact ⟨{ hi1 with owed_start_lt := hstart_lt, owed_len_le := by dsimp only; have := hi1.owed_len_le; omega },
        rfl, ndTimersQuiet_of_nd_eq hq1 rfl, arpQuietAt_of_eq harp1 rfl rfl rfl, hs1now⟩

end RouterProofs.Top
