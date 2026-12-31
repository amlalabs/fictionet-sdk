import RouterProofs.Contained.Link.PlacesOwedUpSend
import RouterProofs.Contained.Link.PlacesUnsendableGuard
import RouterProofs.Top.GlueSettle

/-! # Upward-clean and due-failure-free link invariants on `Places` -/
open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)
set_option autoImplicit false
namespace RouterProofs.Contained.Link

/-! ## 1. Universal `apply6` and `timers` preservation of `OwedUpNoUnreach ∧ NoDueFailV6` -/

theorem noDueFailV4_of_fields {ms : Nat} {s s' : PLink}
    (h : NoDueFailV4 ms s)
    (hnb : s'.neighbours = s.neighbours) (ha : s'.addresses_len = s.addresses_len)
    (hd : s'.arp_due = s.arp_due) : NoDueFailV4 ms s' := by
  rcases h with ⟨h0, hlt⟩ | hfn
  · exact Or.inl ⟨ha.trans h0, hd ▸ hlt⟩
  · exact Or.inr (by rw [hnb]; exact hfn)

theorem noUnreach4_of_fields {s s' : PLink} (h : NoUnreach4 s)
    (hou : s'.owed_up = s.owed_up) (host : s'.owed_up_start = s.owed_up_start)
    (holen : s'.owed_up_len = s.owed_up_len) : NoUnreach4 s' := by
  intro k hk a hg; rw [hou, host] at hg; rw [holen] at hk; exact h k hk a hg

private theorem same_reach_incomplete {r : nd.Reach}
    (h : discovery.same_reach r .Incomplete = ok true) : r = .Incomplete := by
  cases r <;> simp [discovery.same_reach] at h ⊢

theorem places_apply6_noUnreach {s s' : PLink} {now : U64} {ms : Nat} {addr : U128}
    {aft : Option nd.Entry} {act : nd.Actions} {cf : discovery.Confirmed}
    (hi0 : PlacesLinkInv s)
    (hnu : OwedUpNoUnreach placesMem s) (hndf : NoDueFailV6 placesMem ms s)
    (hnou : act.queued ≠ .Unreachable)
    (happ : discovery.Link.apply6 placesMem s now addr aft act cf = ok s') :
    OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
  have hrouters : ∀ {r1 : PLink}, LinkEffect.Apply6Routers placesMem s addr act.routers r1 →
      PlacesLinkInv r1 ∧ OwedUpNoUnreach placesMem r1 ∧ NoDueFailV6 placesMem ms r1 ∧
      r1.neighbours = s.neighbours ∧ r1.addresses_len = s.addresses_len ∧ r1.arp_due = s.arp_due := by
    intro r1 hrt
    cases hrt with
    | keep => exact ⟨hi0, hnu, hndf, rfl, rfl, rfl⟩
    | remove _ hr' =>
      obtain ⟨hi1, hfr⟩ := places_remove_router_frame hi0 hr'
      exact ⟨hi1, owedUpNoUnreach_iff.mpr (by rw [show r1.owed_up = s.owed_up by rw [hfr], show r1.owed_up_start = s.owed_up_start by rw [hfr], show r1.owed_up_len = s.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hnu),
        noDueFailV6_iff.mpr (by rw [show r1.nd.cache = s.nd.cache by rw [hfr]]; exact noDueFailV6_iff.mp hndf),
        by rw [hfr], by rw [hfr], by rw [hfr]⟩
  have hgive_pres : ∀ {st0 st1 : PLink} {row : nd.Neighbour6} {b : Bool},
      PlacesLinkInv st0 → OwedUpNoUnreach placesMem st0 → NoDueFailV6 placesMem ms st0 →
      discovery.Link.give_up_place placesMem st0 row = ok (b, st1) →
      OwedUpNoUnreach placesMem st1 ∧ NoDueFailV6 placesMem ms st1 ∧
      st1.neighbours = st0.neighbours ∧ st1.addresses_len = st0.addresses_len ∧ st1.arp_due = st0.arp_due := by
    intro st0 st1 row b hi h0 h1 hgive
    cases (LinkEffect.give_up_place_effect placesMem st0 row b st1).mp hgive with
    | idle _ => exact ⟨h0, h1, rfl, rfl, rfl⟩
    | resolving _ _ hcap hqu =>
      have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq st0))
      have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
      obtain ⟨_, hpush⟩ := places_queue_up_push_item hi.owed_up_start_lt hcap32 hqu
      refine ⟨owedUpNoUnreach_iff.mpr fun k' hk' x hg' => ?_,
        noDueFailV6_iff.mpr (by rw [hkq .ndCache (by decide)]; exact noDueFailV6_iff.mp h1),
        hkq .neighbours (by decide), hkq .addressesLen (by decide), hkq .arpDue (by decide)⟩
      rcases hpush k' hk' x hg' with ⟨hk0, hg0⟩ | ⟨_, _, rfl⟩
      · exact owedUpNoUnreach_iff.mp h0 k' hk0 x hg0
      · trivial
  cases (LinkEffect.apply6_effect placesMem s now addr aft act cf s').mp happ with
  | unreachable _ hu _ => exact absurd hu hnou
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨hi1, hnu1, hndf1, hnb1, hal1, had1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := Library.ok_inj (hsettle.size.symm.trans (Effect.Interface.places_cache_len_eq s1.nd))
    subst hlen8
    have hplace_ok : ∀ {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6}
        {before : nd.Neighbour6} {s2 : PLink} {same : Bool} {since deadline : U64}
        {sent : U8} {spacedFrom : When} {en : nd.Entry},
        (fresh = false → slot = pl ∧ pl ≠ 8#usize) →
        LinkEffect.Apply6Place placesMem s1 now addr en act cf fresh slot sl before s2 same since deadline sent spacedFrom s' →
        OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧
        s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
      intro fresh slot sl before s2 same since deadline sent spacedFrom en hnf hpl
      have hsr := hpl.slice
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsr
      rw [LinkLayerState.array_as_ref_eq] at hsr; obtain rfl := Library.ok_inj hsr
      obtain ⟨hslot_lt, hget_bef⟩ := places_slice_get_eq s1.nd.cache hpl.row
      have hslot8 : slot.val < 8 := by rw [s1.nd.cache.property] at hslot_lt; exact hslot_lt
      have hev : OwedUpNoUnreach placesMem s2 ∧ NoDueFailV6 placesMem ms s2 ∧
          s2.neighbours = s.neighbours ∧ s2.addresses_len = s.addresses_len ∧ s2.arp_due = s.arp_due := by
        cases hpl.evict with
        | keep _ => exact ⟨hnu1, hndf1, hnb1, hal1, had1⟩
        | note _ _ hgive hnote =>
          obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := hgive_pres hi1 hnu1 hndf1 hgive
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          exact ⟨h1a, h1b, h1c.trans hnb1, h1d.trans hal1, h1e.trans had1⟩
      obtain ⟨_, _, _, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s2.nd.cache.to_slice slot _ (by simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hslot8))
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      refine ⟨owedUpNoUnreach_iff.mpr (by rw [hkfin.owed_up, hkfin.owed_up_start, hkfin.owed_up_len]; exact owedUpNoUnreach_iff.mp hev.1),
        noDueFailV6_iff.mpr fun n hn ha0 hf hinc hwn h3 => ?_,
        hkfin.neighbours.trans hev.2.2.1, hkfin.addresses_len.trans hev.2.2.2.1, hkfin.arp_due.trans hev.2.2.2.2⟩
      rw [hkfin.nd_cache] at hn; dsimp only at hn
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwr'v, Slice.set_val_eq, List.length_set]; simp [Array.val_to_slice, s2.nd.cache.property]),
        hwr'v, Slice.set_val_eq, Array.val_to_slice] at hn
      rcases List.mem_or_eq_of_mem_set hn with hm | rfl
      · exact noDueFailV6_iff.mp hev.2.1 n hm ha0 hf hinc hwn h3
      · dsimp only at ha0 hinc hwn h3
        cases hsol : act.solicit with
        | Multicast | Unicast =>
          rw [hsol] at hwn; simp [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits] at hwn
        | Nothing =>
          cases hmov : LinkEffect.apply6Moved fresh before same with
          | true =>
            have hrestamp : LinkEffect.apply6Restamp true cf en.reach act.solicit = true := by
              simp [LinkEffect.apply6Restamp]
            have hst := hpl.stamp; rw [hmov, hrestamp] at hst
            cases hst with
            | stamp _ _ => simp at h3
            | keep hk => cases hk
          | false =>
            have hparts : fresh = false ∧ before.failed = false ∧ same = true := by
              unfold LinkEffect.apply6Moved at hmov
              cases fresh <;> cases hbf' : before.failed <;> cases same <;> rw [hbf'] at hmov <;> simp at hmov ⊢
            obtain ⟨rfl, hbf, rfl⟩ := hparts
            obtain ⟨hslot_eq, hplne⟩ := hnf rfl
            have hpl_lt : pl.val < 8 := by
              have hle := (Top.places_nd_place_spec hsettle.place).1
              have hne : pl.val ≠ 8 := fun hc => hplne (UScalar.eq_of_val_eq hc); omega
            obtain ⟨_, hmap⟩ := (Top.places_nd_place_spec hsettle.place).2.1 hpl_lt
            rw [← hslot_eq, hget_bef] at hmap
            have hba : before.address = addr := Option.some.inj hmap
            have hbreach : before.entry.reach = .Incomplete :=
              same_reach_incomplete (hinc ▸ hpl.sameReach)
            have hrestamp : LinkEffect.apply6Restamp false cf en.reach .Nothing = false := by
              simp [LinkEffect.apply6Restamp, LinkEffect.apply6IsReachable, LinkEffect.apply6Solicits, hinc]
            have hst := hpl.stamp; rw [hmov, hsol, hrestamp] at hst
            cases hst with
            | stamp hs _ => cases hs
            | keep _ =>
              have hbwn : before.want_ns = .Nothing := by
                rw [hsol, hmov] at hwn; simpa [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits] using hwn
              exact noDueFailV6_iff.mp hndf1 before (List.mem_of_getElem? hget_bef) (hba.symm ▸ ha0) hbf hbreach hbwn h3
    cases hrest with
    | absent _ | full _ _ _ => exact ⟨hnu1, hndf1, hnb1, hal1, had1⟩
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := hgive_pres hi1 hnu1 hndf1 hgive
      exact ⟨h1a, h1b, h1c.trans hnb1, h1d.trans hal1, h1e.trans had1⟩
    | forget hfound hforg =>
      obtain ⟨hfr, hcache⟩ := places_forget6_cache_frame hfound.1 hforg
      refine ⟨owedUpNoUnreach_iff.mpr (by rw [show s'.owed_up = s1.owed_up by rw [hfr], show s'.owed_up_start = s1.owed_up_start by rw [hfr], show s'.owed_up_len = s1.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hnu1),
        noDueFailV6_iff.mpr fun n hn ha0 hf hinc hwn h3 => ?_,
        (by rw [hfr] : s'.neighbours = s1.neighbours).trans hnb1,
        (by rw [hfr] : s'.addresses_len = s1.addresses_len).trans hal1,
        (by rw [hfr] : s'.arp_due = s1.arp_due).trans had1⟩
      rw [hcache] at hn
      rcases List.mem_or_eq_of_mem_set hn with hm | rfl
      · exact noDueFailV6_iff.mp hndf1 n hm ha0 hf hinc hwn h3
      · exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha0
    | fresh _ _ _ _ hpl => exact hplace_ok (fun h => by cases h) hpl
    | update hne hpl => exact hplace_ok (fun _ => ⟨rfl, hne⟩) hpl

theorem places_timers_noUnreach {s s' : PLink} {now : U64} {ms : Nat}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hnow_le : now.val ≤ ms)
    (hnu : OwedUpNoUnreach placesMem s) (hndf : NoDueFailV6 placesMem ms s)
    (hrun : discovery.Link.timers placesMem s now = ok s') :
    OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ := LinkEffect.timers_steps placesMem hrun
  obtain ⟨hi0, hx0, hnu0, hndf0, hnb0, had0, hdue0⟩ :=
    places_timers_loop0_keeps
      (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧
        OwedUpNoUnreach placesMem st ∧ NoDueFailV6 placesMem ms st ∧
        st.neighbours = s.neighbours ∧ st.addresses_len = s.addresses_len ∧ st.arp_due = s.arp_due)
      ⟨hinv, hextra, hnu, hndf, rfl, rfl, rfl⟩
      (fun st _ _ _ _ ⟨hi, hx, h0, h1, hnb, had, hdue⟩ =>
        ⟨fun _ => ⟨hi, hx, h0, h1, hnb, had, hdue⟩, fun s1 _ _ hs1 => by
          obtain ⟨hi1, _, hlen1⟩ := Top.places_dad_timer_inv hi hs1
          obtain ⟨hx1, _⟩ := Top.places_dad_timer_extra_inv hx hs1
          obtain ⟨_, _, _, ⟨rfl, _⟩ | ⟨_, mid, _, hmid, _, howe⟩⟩ := places_dad_timer_run hs1
          · exact ⟨hlen1, hi1, hx1, h0, h1, hnb, had, hdue⟩
          · have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
            exact ⟨hlen1, hi1, hx1,
              (places_owe_up_non_unreach_preserves (Top.placesLinkInv_copy (s' := mid) hi
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid])) trivial howe).1 (owedUpNoUnreach_iff.mpr (by rw [show mid.owed_up = st.owed_up by rw [hmid], show mid.owed_up_start = st.owed_up_start by rw [hmid], show mid.owed_up_len = st.owed_up_len by rw [hmid]]; exact owedUpNoUnreach_iff.mp h0)),
              noDueFailV6_iff.mpr (by rw [hkq.nd_cache, show mid.nd.cache = st.nd.cache by rw [hmid]]; exact noDueFailV6_iff.mp h1),
              hkq.neighbours.trans ((show mid.neighbours = st.neighbours by rw [hmid]).trans hnb),
              hkq.addresses_len.trans ((show mid.addresses_len = st.addresses_len by rw [hmid]).trans had),
              hkq.arp_due.trans ((show mid.arp_due = st.arp_due by rw [hmid]).trans hdue)⟩⟩) hl0
  obtain ⟨hi1, _, hnu1, hndf1, hnb1, had1, hdue1⟩ :=
    places_timers_loop1_keeps
      (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧
        OwedUpNoUnreach placesMem st ∧ NoDueFailV6 placesMem ms st ∧
        st.neighbours = s.neighbours ∧ st.addresses_len = s.addresses_len ∧ st.arp_due = s.arp_due)
      ⟨hi0, hx0, hnu0, hndf0, hnb0, had0, hdue0⟩
      (fun st place row hlt8 hget ⟨hi, hx, hnu', hndf', hnb', had', hdue'⟩ =>
        ⟨fun _ => ⟨hi, hx, hnu', hndf', hnb', had', hdue'⟩, fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧
              OwedUpNoUnreach placesMem s2 ∧ NoDueFailV6 placesMem ms s2 ∧
              s2.neighbours = s.neighbours ∧ s2.addresses_len = s.addresses_len ∧ s2.arp_due = s.arp_due := by
            rcases hstep with ⟨hwn, hdl_le, hs2⟩ | ⟨_, rfl⟩
            · have hmed_ne : st.medium ≠ .Ip := fun hc => hne0 (hx.ip_cache_empty hc place.val hlt8 row hget)
              have hi2 := (Top.places_neighbour_timer_inv hi hs2).1
              have hx2 := (Top.places_neighbour_timer_extra_inv hx hmed_ne (fun at_ n hpl hgn => by
                have hpeq := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 hpl
                rw [hpeq, hget] at hgn; obtain rfl := Option.some.inj hgn; exact ⟨hwn, rfl⟩) hs2).1
              refine ⟨hi2, hx2, ?_⟩
              cases places_neighbour_timer_run hx hlt8 hget hne0 hs2 with
              | noop _ => exact ⟨hnu', hndf', hnb', had', hdue'⟩
              | forget _ hfg =>
                obtain ⟨hfr, hcache⟩ := places_forget6_cache_frame hlt8 hfg
                refine ⟨owedUpNoUnreach_iff.mpr (by rw [show s2.owed_up = st.owed_up by rw [hfr], show s2.owed_up_start = st.owed_up_start by rw [hfr], show s2.owed_up_len = st.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hnu'),
                  noDueFailV6_iff.mpr fun n hn ha0 hf' hinc' hwn' h3' => ?_,
                  (show s2.neighbours = st.neighbours by rw [hfr]).trans hnb',
                  (show s2.addresses_len = st.addresses_len by rw [hfr]).trans had',
                  (show s2.arp_due = st.arp_due by rw [hfr]).trans hdue'⟩
                rw [hcache] at hn
                rcases List.mem_or_eq_of_mem_set hn with hm' | rfl
                · exact noDueFailV6_iff.mp hndf' n hm' ha0 hf' hinc' hwn' h3'
                · exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha0
              | reachable _ _ _ happ | delay _ _ _ happ | probeResend _ _ _ _ happ | probeDrop _ _ _ _ happ
              | incompleteResend _ _ _ _ happ =>
                obtain ⟨a1, a2, a3, a4, a5⟩ := places_apply6_noUnreach hi hnu' hndf' (by simp [LinkEffect.no_actions_eq]) happ
                exact ⟨a1, a2, a3.trans hnb', a4.trans had', a5.trans hdue'⟩
              | incompleteFail hff hrc _ hsp _ =>
                exfalso
                have hge3' : 3 ≤ row.sent.val := by
                  have : ¬ (row.sent.val < nd.MAX_MULTICAST_SOLICIT.val) := hsp
                  simp [LinkEffect.max_multicast_solicit_eq] at this; omega
                have hlt_dl := noDueFailV6_iff.mp hndf' row (List.mem_of_getElem? hget) hne0 hff hrc hwn hge3'
                omega
            · exact ⟨hi, hx, hnu', hndf', hnb', had', hdue'⟩
          have hi3 := (Top.places_unsendable6_inv h2.1 huns).1
          have hx3 := (Top.places_unsendable6_extra_inv h2.2.1 huns).1
          refine ⟨hi3, hx3, ?_⟩
          obtain ⟨row2, _, hrun_u⟩ := Top.places_unsendable6_run huns
          cases hrun_u with
          | stays _ | full _ _ => exact h2.2.2
          | @ends sG _ _ hgive hforg =>
            have hG : OwedUpNoUnreach placesMem sG ∧ NoDueFailV6 placesMem ms sG ∧
                sG.neighbours = s.neighbours ∧ sG.addresses_len = s.addresses_len ∧ sG.arp_due = s.arp_due := by
              cases (LinkEffect.no_source_place_effect placesMem s2 row2 true sG).mp hgive with
              | idle _ => exact h2.2.2
              | resolving _ _ hcap hqu =>
                have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s2))
                have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
                obtain ⟨_, hpush⟩ := places_queue_up_push_item h2.1.owed_up_start_lt hcap32 hqu
                refine ⟨owedUpNoUnreach_iff.mpr fun k' hk' x hg' => ?_,
                  noDueFailV6_iff.mpr (by rw [hkq.nd_cache]; exact noDueFailV6_iff.mp h2.2.2.2.1),
                  hkq.neighbours.trans h2.2.2.2.2.1, hkq.addresses_len.trans h2.2.2.2.2.2.1,
                  hkq.arp_due.trans h2.2.2.2.2.2.2⟩
                rcases hpush k' hk' x hg' with ⟨hk0, hg0⟩ | ⟨_, _, rfl⟩
                · exact owedUpNoUnreach_iff.mp h2.2.2.1 k' hk0 x hg0
                · trivial
            obtain ⟨hfr, hcache⟩ := places_forget6_cache_frame hlt8 hforg
            refine ⟨owedUpNoUnreach_iff.mpr (by rw [show s1.owed_up = sG.owed_up by rw [hfr], show s1.owed_up_start = sG.owed_up_start by rw [hfr], show s1.owed_up_len = sG.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hG.1),
              noDueFailV6_iff.mpr fun n hn ha0 hf' hinc' hwn' h3' => ?_,
              (by rw [hfr] : s1.neighbours = sG.neighbours).trans hG.2.2.1,
              (by rw [hfr] : s1.addresses_len = sG.addresses_len).trans hG.2.2.2.1,
              (by rw [hfr] : s1.arp_due = sG.arp_due).trans hG.2.2.2.2⟩
            rw [hcache] at hn
            rcases List.mem_or_eq_of_mem_set hn with hm' | rfl
            · exact noDueFailV6_iff.mp hG.2.1 n hm' ha0 hf' hinc' hwn' h3'
            · exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha0⟩) hl1
  rw [places_timers_loop2_eq_self hi1 hl2]
  exact ⟨hnu1, hndf1, hnb1, had1, hdue1⟩

/-! ## 2. `LinkUpCleanPoll` from `Used::unanswered = none` and preservation across poll ops -/

/-- `PlacesTimersSettled ms l` plus `PlacesLinkStateRel` implies `LinkUpCleanPoll ms l`. -/
theorem linkUpCleanPoll_of_settled {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    {ms : Nat} (h : PlacesLinkStateRel p set v l) (ht : Top.PlacesTimersSettled ms l) :
    LinkUpCleanPoll ms l := by
  refine ⟨owedUpNoUnreach_of_len_zero (UScalar.eq_of_val_eq ht.owed_up_zero),
    noDueFailV6_iff.mpr fun n hn ha0 _ _ _ _ => ?_, ?_,
    noDueForgetNoSource_of_len_zero (UScalar.eq_of_val_eq ht.owed_up_zero),
    fun _ hasrc htent n hn ha0 _ _ => ?_⟩
  · obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [l.nd.cache.property] at hj; exact hj
    exact ht.nd_quiet.cache_deadline_gt j hj8 n (by rw [← hnj]; exact List.getElem?_eq_getElem hj) ha0
  · rcases ht.arp_quiet with h0 | hfq
    · exact Or.inl h0
    · refine Or.inr fun n hn hp h3 => ?_
      cases hm : l.medium with
      | Ip =>
        rw [(h.bare_quiet hm).neighbours_empty n hn] at hp; simp [LinkEffect.isPending] at hp
      | Ethernet =>
        have hkept_or : n.kept = .Wanted ∨ n.kept = .Unresolved := by
          cases hk : n.kept <;> rw [hk] at hp <;> simp [LinkEffect.isPending] at hp ⊢
        have hne_never : n.asked ≠ .Never := by
          have hsent0 := ((h.lookup_inv hm).v4_lookups n hn hkept_or).2.2.1
          intro hnev; have h0 := hsent0 hnev; rw [h3] at h0; simp [LinkEffect.arp_attempts_eq] at h0
        cases hat : n.asked with
        | Never => exact absurd hat hne_never
        | At t =>
          refine ⟨t, rfl, ?_⟩
          have hfl := ((h.lookup_inv hm).v4_failed_le n hn).2 t hat
          by_contra hnot
          have hge : t.val + 1000 ≤ ms := Nat.le_of_not_lt hnot
          let msU : U64 := UScalar.ofNatCore ms (by
            have := ht.now_lt_max; simp only [U64.max, U64.numBits, UScalarTy.numBits] at this ⊢; omega)
          have hmsU : msU.val = ms := rfl
          have hsp : LinkEffect.spacedNow n.asked msU = true := by
            rw [hat, LinkEffect.spacedNow_iff, hmsU]; omega
          obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [l.neighbours.property] at hj; exact hj
          have hlt := hfq msU hmsU j hj8 n (by rw [← hnj]; exact List.getElem?_eq_getElem hj) hp h3 hsp
          omega
  · obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [l.nd.cache.property] at hj; exact hj
    have hget : l.nd.cache.val[j]? = some n := by rw [← hnj]; exact List.getElem?_eq_getElem hj
    refine ⟨fun _ => ht.nd_quiet.cache_deadline_gt j hj8 n hget ha0, fun hwn => ?_⟩
    let msU : U64 := UScalar.ofNatCore ms (by
      have := ht.now_lt_max; simp only [U64.max, U64.numBits, UScalarTy.numBits] at this ⊢; omega)
    rcases ht.nd_quiet.cache_unsendable_tentative_quiet msU rfl j hj8 n hget ha0 hwn hasrc htent with hnr | hlt
    · right
      unfold discovery.Link.ns_ready at hnr
      rw [LinkLayerState.when_elapsed_spec] at hnr
      cases hsp : n.ns_spaced_from with
      | Never => rw [hsp] at hnr; cases Library.ok_inj hnr
      | At f =>
        rw [hsp] at hnr
        have hf : decide (f.val + l.nd.retrans_ms.val ≤ msU.val) = false := Library.ok_inj hnr
        exact ⟨f, rfl, Nat.lt_of_not_ge (fun hge => by
          simp only [decide_eq_false_iff_not] at hf
          exact hf (by change f.val + l.nd.retrans_ms.val ≤ ms; omega))⟩
    · exact Or.inl hlt

theorem places_upCleanPoll_advance {s s' : PLink} {now : U64} {ms : Nat}
    (hc : LinkUpCleanPoll ms s) (h : Link.advance placesMem s now = ok s') :
    LinkUpCleanPoll ms s' := by
  rw [LinkEffect.advance_eq] at h; obtain rfl := Library.ok_inj h; exact hc
theorem places_upCleanPoll_deferred {s s' : PLink} {now : U64} {ms : Nat}
    (hc : LinkUpCleanPoll ms s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred placesMem s now = ok s') :
    LinkUpCleanPoll ms s' := by
  rw [LinkEffect.deferred_eq] at h; obtain rfl := Library.ok_inj h; exact hc
theorem places_upCleanPoll_unblocked {s s' : PLink} {ms : Nat}
    (hc : LinkUpCleanPoll ms s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked placesMem s = ok s') :
    LinkUpCleanPoll ms s' := by
  rw [LinkEffect.unblocked_eq] at h; obtain rfl := Library.ok_inj h; exact hc

theorem places_upCleanPoll_header {s s' : PLink} {ms : Nat}
    {req : fictionet_interface_packets.Frame U32} {res}
    (hinv : PlacesLinkInv s) (hc : LinkUpCleanPoll ms s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem s req = ok (res, s')) :
    LinkUpCleanPoll ms s' := by
  have hfr := (Top.places_header_inv_frame hinv h).2
  exact ⟨owedUpNoUnreach_iff.mpr (by rw [show s'.owed_up = s.owed_up by rw [hfr], show s'.owed_up_start = s.owed_up_start by rw [hfr], show s'.owed_up_len = s.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hc.1),
    noDueFailV6_iff.mpr (by rw [show s'.nd.cache = s.nd.cache by rw [hfr]]; exact noDueFailV6_iff.mp hc.2.1),
    noDueFailV4_of_fields hc.2.2.1 (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
    places_noDueForgetNoSource_header hc.2.2.2.1 h,
    noDueUnsendable6_of_fields hc.2.2.2.2 (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])⟩

theorem places_upCleanPoll_wrap {s s' : PLink} {now : U64} {ms : Nat}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hc : LinkUpCleanPoll ms s)
    (hnow_le : s.now.val ≤ ms) (hms : now.val = ms) (hms_lt : ms + 5000 < U64.max)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem s now req out = ok (s', out')) :
    LinkUpCleanPoll ms s' :=
  places_wrap_pres (P := LinkUpCleanPoll ms) hinv hextra hc
    (fun {a b _} _ _ hP hd => by
      have hfr := Effect.Interface.places_destination_for_send_frame hd
      exact ⟨owedUpNoUnreach_iff.mpr (by rw [show b.owed_up = a.owed_up by rw [hfr], show b.owed_up_start = a.owed_up_start by rw [hfr], show b.owed_up_len = a.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hP.1),
        noDueFailV6_iff.mpr (by rw [show b.nd.cache = a.nd.cache by rw [hfr]]; exact noDueFailV6_iff.mp hP.2.1),
        noDueFailV4_of_fields hP.2.2.1 (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
        noDueForgetNoSource_of_fields hP.2.2.2.1 (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
        noDueUnsendable6_of_fields hP.2.2.2.2 (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])⟩)
    (fun _ _ _ hP hadv => places_upCleanPoll_advance hP hadv)
    (fun _ _ _ _ hP => ⟨owedUpNoUnreach_iff.mpr (owedUpNoUnreach_iff.mp hP.1),
      noDueFailV6_iff.mpr (noDueFailV6_iff.mp hP.2.1), hP.2.2.1,
      noDueForgetNoSource_of_fields hP.2.2.2.1 rfl rfl rfl rfl,
      noDueUnsendable6_of_fields hP.2.2.2.2 rfl rfl rfl rfl⟩)
    (fun {a _ _ _ _} hi hx _ hnow hP _ _ _ hcase happ => by
      have hnow_ms : a.now.val = ms := by
        rw [hnow, LinkEffect.advancedNow_val]; unfold Machines.callNow
        rw [ite_eq_left (by omega)]; omega
      obtain ⟨hnu, hndf, hnb, had, hdue⟩ :=
        places_apply6_noUnreach hi hP.1 hP.2.1 (by simp [LinkEffect.no_actions_eq]) happ
      exact ⟨hnu, hndf, noDueFailV4_of_fields hP.2.2.1 hnb had hdue,
        places_noDueForgetNoSource_apply6 hi hP.2.2.2.1 (fun _ hae _ _ => by
          obtain rfl := Option.some.inj hae
          rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨by simp [LinkEffect.no_actions_eq], by simp, fun h => by cases h⟩
          · exact ⟨by simp [LinkEffect.no_actions_eq], by simp, fun _ => ⟨hnow_ms, hms_lt⟩⟩) happ,
        places_noDueUnsendable6_apply6 hi hx hP.2.2.2.2 (fun _ hae hinc => by
          obtain rfl := Option.some.inj hae
          rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases hinc) happ⟩)
    h

theorem places_fail_due_arp_noop_of_noDueFailV4 {s s' : PLink} {now : U64} {ms : Nat}
    (hnow : now.val ≤ ms)
    (hfn : ∀ n ∈ s.neighbours.val, LinkEffect.isPending n.kept = true →
      n.sent = ARP_ATTEMPTS → ∃ t, n.asked = .At t ∧ ms < t.val + 1000)
    (hrun : Link.fail_due_arp placesMem s now = ok s') : s' = s := by
  have hloop : ∀ (k : Nat) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      Link.fail_due_arp_loop placesMem s now at_ = ok s' → s' = s := by
    intro k; induction k with
    | zero =>
      intro at_ _ _ hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr; exact (Library.ok_inj hr).symm
    | succ k ih =>
      intro at_ _ _ hr
      have hlt : at_ < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left hlt] at hr
      obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hnget⟩ := places_slice_get_eq s.neighbours hrow
      obtain ⟨waits, hwaits, hr⟩ := Library.bind_ok_inv hr
      rw [LinkEffect.pending_eq] at hwaits; obtain rfl := Library.ok_inj hwaits
      obtain ⟨next, hstep, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have hnext : next = s := by
        by_cases hp : LinkEffect.isPending row.kept
        · rw [ite_eq_left hp] at hstep
          by_cases h3 : row.sent = ARP_ATTEMPTS
          · rw [ite_eq_left h3] at hstep
            obtain ⟨due, hdue, hstep⟩ := Library.bind_ok_inv hstep
            rw [LinkEffect.spaced_eq] at hdue; obtain rfl := Library.ok_inj hdue
            have hnsp : LinkEffect.spacedNow row.asked now = false := by
              obtain ⟨t, hat, hlt1⟩ := hfn row (List.mem_of_getElem? hnget) hp h3
              rw [hat]
              by_contra htr
              have hsp : LinkEffect.spacedNow (.At t) now = true := Bool.eq_true_of_not_eq_false htr
              rw [LinkEffect.spacedNow_iff] at hsp; omega
            rw [hnsp, ite_eq_right Bool.false_ne_true] at hstep; exact (Library.ok_inj hstep).symm
          · rw [ite_eq_right h3] at hstep; exact (Library.ok_inj hstep).symm
        · rw [ite_eq_right hp] at hstep; exact (Library.ok_inj hstep).symm
      rw [hnext] at hr
      exact ih at1 (by omega) (by omega) hr
  exact hloop 8 0#usize rfl (by decide) hrun

theorem places_resolve4Due_eq_of_noDueFailV4 {s s' : PLink} {now : U64} {ms : Nat}
    (hnow_le : now.val ≤ ms) (hndf : NoDueFailV4 ms s)
    (hdue : LinkEffect.Resolve4Due placesMem s now s') : s' = s := by
  cases hdue with
  | skip _ => rfl
  | fail hge hfail =>
    rcases hndf with ⟨_, hlt⟩ | hfn
    · have : s.arp_due.val ≤ now.val := hge; omega
    · exact places_fail_due_arp_noop_of_noDueFailV4 hnow_le hfn hfail

theorem places_upCleanPoll_want {s s' : PLink} {now : U64} {ms : Nat}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hc : LinkUpCleanPoll ms s)
    (hnow_le : s.now.val ≤ ms) (hms : now.val = ms)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s') :
    LinkUpCleanPoll ms s' := by
  have hndns' := places_noDueForgetNoSource_want hinv hextra hc.2.2.2.1 hnow_le hms h
  have huns' := places_noDueUnsendable6_want hinv hextra hc.2.2.2.2 hnow_le hms h
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  obtain ⟨⟨m, b⟩, hmb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have hmeq : m = s.medium := by cases hm : s.medium <;> rw [hm] at hmb <;> exact (Library.ok_pair_inj hmb).1.symm
  have hcopy : { s with medium := m } = s := by cases s; simp only at hmeq; subst hmeq; rfl
  rw [hcopy] at h
  cases b with
  | true => simp only [↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact hc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
    have hi1 := Effect.Interface.places_advance_inv hinv (LinkEffect.advance_eq placesMem s now)
    have hx1 := Top.places_advance_extra_inv hextra (LinkEffect.advance_eq placesMem s now)
    have hs1_now : (LinkEffect.advancedLink s now).now.val ≤ ms := by
      have hv := LinkEffect.advancedNow_val s.now now
      change (LinkEffect.advancedNow s.now now).val ≤ ms; omega
    have hdue_eq : ∀ {s2 : PLink},
        LinkEffect.Resolve4Due placesMem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now s2 →
        s2 = LinkEffect.advancedLink s now := fun hdue =>
      places_resolve4Due_eq_of_noDueFailV4 hs1_now hc.2.2.1 hdue
    cases hnh : req.next_hop with
    | V4 a =>
      rw [hnh] at h; simp only [lift, Std.bind_ok] at h
      cases (LinkEffect.resolve4_effect placesMem _ _ (core.num.U32.from_be_bytes a) s').mp h with
      | group _ => exact hc
      | failed _ _ hdue | unaddressed _ _ _ hdue | held _ _ _ _ _ _ _ hdue =>
        rw [hdue_eq hdue]; exact hc
      | full _ _ haddr _ _ _ _ _ _ hask hdue =>
        obtain rfl := hdue_eq hdue
        have hka := places_ask_at_frame hask
        rcases hc.2.2.1 with ⟨h0, _⟩ | hfn
        · exact absurd h0 haddr
        · exact ⟨owedUpNoUnreach_iff.mpr (by rw [show s'.owed_up = s.owed_up by rw [hka]; rfl, show s'.owed_up_start = s.owed_up_start by rw [hka]; rfl, show s'.owed_up_len = s.owed_up_len by rw [hka]; rfl]; exact owedUpNoUnreach_iff.mp hc.1),
            noDueFailV6_iff.mpr (by rw [show s'.nd.cache = s.nd.cache by rw [hka]; rfl]; exact noDueFailV6_iff.mp hc.2.1),
            Or.inr (by rw [show s'.neighbours = s.neighbours by rw [hka]; rfl]; exact hfn), hndns', huns'⟩
      | @taken s2 _ count at_ pSlot _ _ haddr _ _ _ htail hdue =>
        obtain rfl := hdue_eq hdue
        cases htail with
        | noCredit _ _ _ _ => exact hc
        | @write rows _ before n back put _ _ s1m _ hasRef hread _ _ hforg hmut himut _ hask =>
          have hka := places_ask_at_frame hask
          rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
          change Array.Insts.CoreConvertAsRefSlice.as_ref _ = ok rows at hasRef
          rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
          obtain ⟨_, hget_b⟩ := places_slice_get_eq (LinkEffect.advancedLink s now).neighbours hread
          change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (_, back) at hmut
          rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
          obtain ⟨_, hget_n, hback⟩ := places_slice_index_mut_set (LinkEffect.advancedLink s now).neighbours himut _
          have hbn : before = n := Option.some.inj (hget_b.symm.trans hget_n)
          subst hbn
          refine ⟨owedUpNoUnreach_iff.mpr (by rw [show s'.owed_up = s.owed_up by rw [hka]; rfl, show s'.owed_up_start = s.owed_up_start by rw [hka]; rfl, show s'.owed_up_len = s.owed_up_len by rw [hka]; rfl]; exact owedUpNoUnreach_iff.mp hc.1),
            noDueFailV6_iff.mpr (by rw [show s'.nd.cache = s.nd.cache by rw [hka]; rfl]; exact noDueFailV6_iff.mp hc.2.1), ?_, hndns', huns'⟩
          rcases hc.2.2.1 with ⟨h0, _⟩ | hfn
          · exact absurd h0 haddr
          · refine Or.inr fun r hr hp h3 => ?_
            rw [show s'.neighbours.val = (LinkEffect.advancedLink s now).neighbours.val.set pSlot.val _ by rw [hka]; exact hback] at hr
            rcases List.mem_or_eq_of_mem_set hr with hm | rfl
            · exact hfn r hm hp h3
            · unfold LinkEffect.lookupRow LinkEffect.roundRow at h3 ⊢
              by_cases hpa : LinkEffect.pendingAt at_ count before = true
              · rw [ite_eq_left hpa] at h3 ⊢
                have hne_c : at_ ≠ count := fun hc0 => by simp [LinkEffect.pendingAt, hc0] at hpa
                have hbp : LinkEffect.isPending before.kept = true := by simpa [LinkEffect.pendingAt, hne_c] using hpa
                simp only [LinkEffect.startRow, ite_eq_right hne_c] at h3 ⊢
                exact hfn before (List.mem_of_getElem? hget_b) hbp h3
              · rw [ite_eq_right hpa] at h3; simp [LinkEffect.arp_attempts_eq] at h3
    | V6 a =>
      rw [hnh] at h; simp only [lift, Std.bind_ok] at h
      unfold discovery.Link.resolve6 at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain rfl := Library.ok_inj h; exact hc
      · obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
        have h2 : PlacesLinkInv s2 ∧ OwedUpNoUnreach placesMem s2 ∧ NoDueFailV6 placesMem ms s2 ∧ NoDueFailV4 ms s2 := by
          split at hs2
          · obtain ⟨hnu2, hndf2, hnb2, had2, hdue2⟩ :=
              places_timers_noUnreach hi1 hx1 hs1_now hc.1 hc.2.1 hs2
            exact ⟨(Top.places_timers_inv hi1 hs2).1, hnu2, hndf2, noDueFailV4_of_fields hc.2.2.1 hnb2 had2 hdue2⟩
          · obtain rfl := Library.ok_inj hs2; exact ⟨hi1, hc.1, hc.2.1, hc.2.2.1⟩
        cases (LinkEffect.resolve6_now_effect placesMem s2 _ (core.num.U128.from_be_bytes a) s').mp h with
        | stays _ => exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2, hndns', huns'⟩
        | asks _ _ _ _ _ happ =>
          obtain ⟨hnu', hndf', hnb', had', hdue'⟩ :=
            places_apply6_noUnreach h2.1 h2.2.1 h2.2.2.1 (by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq]) happ
          exact ⟨hnu', hndf', noDueFailV4_of_fields h2.2.2.2 hnb' had' hdue', hndns', huns'⟩

end RouterProofs.Contained.Link
