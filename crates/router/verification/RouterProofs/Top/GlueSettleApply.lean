import RouterProofs.Top.GlueSettleRing

/-! # `discovery::Link::apply6` `ExtraSettleInv` preservation on `RouterLink`

Proves `places_apply6_extra_inv`: `discovery::Link::apply6` preserves
`ExtraSettleInv` and `medium` on Ethernet links, and never decreases `owed_up_len`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-- `discovery::Link::apply6` preserves `ExtraSettleInv` and `medium` on Ethernet links
and never decreases `owed_up_len`. -/
theorem places_apply6_extra_inv {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hextra : ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hunreach : actions.queued = .Unreachable →
      ∀ at_ n, nd.Nd.place Effect.Places.placesMem s.nd address = ok at_ →
        s.nd.cache.val[at_.val]? = some n → n.want_ns = .Nothing ∧ n.entry.reach ≠ .Reachable)
    (hsol : actions.solicit ≠ .Nothing →
      ∀ en, after = some en → en.reach = .Incomplete ∨ en.reach = .Probe)
    (h : discovery.Link.apply6 Effect.Places.placesMem s now address after actions confirmed = ok s') :
    ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.dad_transmits = s.nd.dad_transmits ∧ s'.medium = s.medium := by
  have hrouters : ∀ {s1 : PLink},
      LinkEffect.Apply6Routers Effect.Places.placesMem s address actions.routers s1 →
      ExtraSettleInv s1 ∧ s1.nd.cache = s.nd.cache ∧ s1.nd.own = s.nd.own ∧
        s1.nd.own_len = s.nd.own_len ∧ s1.nd.retrans_ms = s.nd.retrans_ms ∧
        s1.nd.reachable_ms = s.nd.reachable_ms ∧ s1.nd.dad_transmits = s.nd.dad_transmits ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧ s1.medium = s.medium := by
    intro s1 hr
    cases hr with
    | keep _ => exact ⟨hextra, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩
    | remove _ hrem =>
      obtain ⟨hx, hc, ho, hol, hret, hrch, hup⟩ := places_remove_router_extra_inv hextra hrem
      have hk := LinkEffect.remove_router_keeps_parts Effect.Places.placesMem hrem
      exact ⟨hx, hc, ho, hol, hret, hrch, hk.nd_dad_transmits, hup, hk.medium⟩
  cases (LinkEffect.apply6_effect Effect.Places.placesMem s now address after actions confirmed s').mp h with
  | @unreachable s1 hr hunr hfail =>
    obtain ⟨hx1, hc1, ho1, hol1, hret1, hrch1, hdt1, hup1, hmed1⟩ := hrouters hr
    have hwant1 : ∀ at_ n, nd.Nd.place Effect.Places.placesMem s1.nd address = ok at_ →
        s1.nd.cache.val[at_.val]? = some n → n.want_ns = .Nothing ∧ n.entry.reach ≠ .Reachable := by
      intro at_ n hpl hget
      have hpl0 : nd.Nd.place Effect.Places.placesMem s.nd address = ok at_ := by
        unfold nd.Nd.place at hpl ⊢; rw [← hc1]; exact hpl
      exact hunreach hunr at_ n hpl0 (hc1 ▸ hget)
    obtain ⟨hx', hge, _, ho', hol', hret', hrch', hdt', hmed'⟩ :=
      places_fail_resolution6_extra_inv hx1 hwant1 hfail
    exact ⟨hx', by omega, ho'.trans ho1, hol'.trans hol1, hret'.trans hret1, hrch'.trans hrch1,
      hdt'.trans hdt1, hmed'.trans hmed1⟩
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨hx1, _, ho1, hol1, hret1, hrch1, hdt1, hup1, hmed1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := by
      have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs
      exact (Library.ok_inj hs).symm
    subst hlen8
    have hplace_handle : ∀ {en : nd.Entry} {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6}
        {before : nd.Neighbour6} {s2 : PLink} {same : Bool} {since deadline : U64} {sent : U8}
        {spacedFrom : When},
        after = some en →
        (fresh = false → slot = pl ∧ pl.val < 8) →
        (fresh = true → pl = 8#usize) →
        LinkEffect.Apply6Place Effect.Places.placesMem s1 now address en actions confirmed fresh slot
          sl before s2 same since deadline sent spacedFrom s' →
        ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
          s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
          s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
          s'.nd.dad_transmits = s.nd.dad_transmits ∧ s'.medium = s.medium := by
      intro en fresh slot sl before s2 same since deadline sent spacedFrom haeq hfr_f hfr_t hpl
      obtain ⟨hx2, hc2, ho2, hol2, hret2, hrch2, hdt2, hup2, hmed2⟩ :
          ExtraSettleInv s2 ∧ s2.nd.cache = s1.nd.cache ∧ s2.nd.own = s1.nd.own ∧
          s2.nd.own_len = s1.nd.own_len ∧ s2.nd.retrans_ms = s1.nd.retrans_ms ∧
          s2.nd.reachable_ms = s1.nd.reachable_ms ∧ s2.nd.dad_transmits = s1.nd.dad_transmits ∧
          s1.owed_up_len.val ≤ s2.owed_up_len.val ∧ s2.medium = s1.medium := by
        cases hpl.evict with
        | keep _ => exact ⟨hx1, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩
        | note _ _ hgive hnote =>
          obtain ⟨hxG, hndG, hgeG, hmedG, _, _⟩ := places_give_up_place_extra_inv hx1 hgive
          obtain ⟨hxN, hcN, hoN, holN, hretN, hrchN, hupN, hmedN, _, _⟩ :=
            places_note_ns_evicted_extra_inv hxG hnote
          exact ⟨hxN, hcN.trans (congrArg nd.Nd.cache hndG), hoN.trans (congrArg nd.Nd.own hndG),
            holN.trans (congrArg nd.Nd.own_len hndG), hretN.trans (congrArg nd.Nd.retrans_ms hndG),
            hrchN.trans (congrArg nd.Nd.reachable_ms hndG),
            by rw [hxN.dad_transmits_eq, hx1.dad_transmits_eq], by rw [hupN]; exact hgeG,
            hmedN.trans hmedG⟩
      have hsl_eq : sl = s1.nd.cache.to_slice := by
        have h := hpl.slice
        change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at h
        rw [LinkLayerState.array_as_ref_eq] at h; exact (Library.ok_inj h).symm
      obtain ⟨hslot_lt, hbef_get⟩ : slot.val < 8 ∧ s1.nd.cache.val[slot.val]? = some before := by
        have hidx := hpl.row
        rw [hsl_eq] at hidx
        unfold Slice.index_usize at hidx
        split at hidx
        · simp at hidx
        · rename_i v hget
          obtain rfl := Library.ok_inj hidx
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [Array.val_to_slice, s1.nd.cache.property] at hlt
          exact ⟨by scalar_tac, by simpa [Array.val_to_slice] using hget⟩
      obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ :=
        LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
      obtain ⟨hdue_fin, hdl_fin, hns_fin, hns_fin_t⟩ := places_finish_apply6_due hpl.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (rows, back) at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      have hlen2 : slot.val < s2.nd.cache.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; scalar_tac
      let newRow : nd.Neighbour6 :=
        { address, entry := en, since, deadline, sent, failed := false,
          want_ns := LinkEffect.apply6WantNs actions.solicit
            (LinkEffect.apply6Moved fresh before same) before.want_ns,
          ns_spaced_from := spacedFrom,
          confirmed := LinkEffect.apply6Confirmed now en.reach fresh before
            (LinkEffect.apply6Restamp (LinkEffect.apply6Moved fresh before same)
              confirmed en.reach actions.solicit) }
      obtain ⟨wr', hwr', hwr'v⟩ :=
        LinkStationSend.ok_of_spec (Slice.update_spec s2.nd.cache.to_slice slot newRow hlen2)
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      have hwrval : written.val = s2.nd.cache.val.set slot.val newRow := by
        rw [hwr'v, Slice.set_val_eq, Array.val_to_slice]
      have hback : (LinkLayerState.arrayMutBack s2.nd.cache written).val =
          s1.nd.cache.val.set slot.val newRow := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwrval, List.length_set]; exact s2.nd.cache.property),
          hwrval, hc2]
      obtain ⟨_, hpl_found, hpl_skip⟩ := places_nd_place_spec hsettle.place
      have hnodup_mid : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ ni nj,
          (LinkLayerState.arrayMutBack s2.nd.cache written).val[i]? = some ni →
          (LinkLayerState.arrayMutBack s2.nd.cache written).val[j]? = some nj →
          ni.address ≠ 0#u128 → ni.address ≠ nj.address := by
        intro i j hi hj hne ni nj hgi hgj hni0
        rw [hback] at hgi hgj
        have haddr_other : ∀ m < 8, m ≠ slot.val → ∀ nm, s1.nd.cache.val[m]? = some nm →
            address ≠ 0#u128 → address ≠ nm.address := by
          intro m hm hms nm hgm ha0
          cases fresh with
          | true =>
            have hpl8 := hfr_t rfl
            exact Ne.symm (hpl_skip ha0 m (by rw [hpl8]; scalar_tac) nm hgm)
          | false =>
            obtain ⟨rfl, hplt⟩ := hfr_f rfl
            obtain ⟨_, hmap⟩ := hpl_found hplt
            rw [hbef_get] at hmap
            have hba : before.address = address := Option.some.inj hmap
            rw [← hba] at ha0 ⊢
            exact hx1.cache_nodup slot.val m hplt hm (Ne.symm hms) before nm hbef_get hgm ha0
        by_cases his : i = slot.val
        · subst his
          rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hgi
          obtain rfl := Option.some.inj hgi
          rw [List.getElem?_set_ne hne] at hgj
          exact haddr_other j hj (Ne.symm hne) nj hgj hni0
        · rw [List.getElem?_set_ne (Ne.symm his)] at hgi
          by_cases hjs : j = slot.val
          · subst hjs
            rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hgj
            obtain rfl := Option.some.inj hgj
            intro heq
            dsimp only [newRow] at heq
            exact haddr_other i hi his ni hgi (heq ▸ hni0) heq.symm
          · rw [List.getElem?_set_ne (Ne.symm hjs)] at hgj
            exact hx1.cache_nodup i j hi hj hne ni nj hgi hgj hni0
      have hdl_mid : ∀ j < 8, ∀ m,
          (LinkLayerState.arrayMutBack s2.nd.cache written).val[j]? = some m → m.address ≠ 0#u128 →
          (m.failed = true → m.want_ns = .Nothing ∧ m.entry.reach ≠ .Reachable) ∧
          (m.want_ns ≠ .Nothing → m.entry.reach = .Incomplete ∨ m.entry.reach = .Probe) ∧
          (m.failed = false → match m.entry.reach with
            | .Stale => m.deadline = core.num.U64.MAX
            | .Reachable =>
              m.deadline.val = min (m.since.val + s2.nd.reachable_ms.val) (U64.max - 1)
            | .Delay =>
              m.deadline.val = min (m.since.val + nd.DELAY_FIRST_PROBE_TIME_MS.val) (U64.max - 1)
            | .Incomplete | .Probe =>
              m.deadline = core.num.U64.MAX ∨
                (m.want_ns = .Nothing ∧
                  m.deadline.val = min (m.since.val + s2.nd.retrans_ms.val) (U64.max - 1))) := by
        intro j hj m hget hm0
        rw [hback] at hget
        by_cases hjs : j = slot.val
        · subst hjs
          rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hget
          obtain rfl := Option.some.inj hget
          dsimp only [newRow] at hm0 ⊢
          refine ⟨(fun hf => nomatch hf), ?_, ?_⟩
          · intro hw
            unfold LinkEffect.apply6WantNs at hw
            cases hsolc : actions.solicit with
            | Multicast | Unicast => exact hsol (by rw [hsolc]; simp) en haeq
            | Nothing =>
              simp only [hsolc, LinkEffect.apply6Solicits, Bool.false_eq_true, ↓reduceIte] at hw
              cases hmv : LinkEffect.apply6Moved fresh before same with
              | true => simp [hmv] at hw
              | false =>
                simp only [hmv, Bool.false_eq_true, ↓reduceIte] at hw
                unfold LinkEffect.apply6Moved at hmv
                simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hmv
                obtain ⟨⟨hff, _⟩, hsame_t⟩ := hmv
                have hreach_eq : before.entry.reach = en.reach :=
                  (places_same_reach_true_iff hpl.sameReach).mp hsame_t
                obtain ⟨rfl, hplt⟩ := hfr_f hff
                obtain ⟨_, hmap⟩ := hpl_found hplt
                rw [hbef_get] at hmap
                have hba : before.address = address := Option.some.inj hmap
                rw [← hreach_eq]
                exact (hx1.cache_deadline_inv slot.val hplt before hbef_get (hba.symm ▸ hm0)).2.1 hw
          · intro _
            cases hpl.stamp with
            | stamp _ htimer =>
              cases htimer with
              | incomplete hr => rw [hr]; exact Or.inl rfl
              | stale hr => rw [hr]
              | probe hr => rw [hr]; exact Or.inl rfl
              | reachable hr hact => rw [hr]; exact places_active_at_sat_add_val hact
              | delay hr hact => rw [hr]; exact places_active_at_sat_add_val hact
            | keep hkept =>
              have hmv_f : LinkEffect.apply6Moved fresh before same = false := by
                unfold LinkEffect.apply6Restamp at hkept
                cases hm : LinkEffect.apply6Moved fresh before same with
                | false => rfl | true => simp [hm] at hkept
              have hsol_f : LinkEffect.apply6Solicits actions.solicit = false := by
                unfold LinkEffect.apply6Restamp at hkept
                rw [hmv_f] at hkept
                cases hs : LinkEffect.apply6Solicits actions.solicit with
                | false => rfl | true => simp [hs] at hkept
              have hwant_eq : LinkEffect.apply6WantNs actions.solicit
                  (LinkEffect.apply6Moved fresh before same) before.want_ns = before.want_ns := by
                unfold LinkEffect.apply6WantNs; rw [hsol_f, hmv_f]
                simp only [Bool.false_eq_true, ↓reduceIte]
              unfold LinkEffect.apply6Moved at hmv_f
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hmv_f
              obtain ⟨⟨hff, hbf_f⟩, hsame_t⟩ := hmv_f
              have hreach_eq : before.entry.reach = en.reach :=
                (places_same_reach_true_iff hpl.sameReach).mp hsame_t
              obtain ⟨rfl, hplt⟩ := hfr_f hff
              obtain ⟨_, hmap⟩ := hpl_found hplt
              rw [hbef_get] at hmap
              have hba : before.address = address := Option.some.inj hmap
              have hcd := (hx1.cache_deadline_inv slot.val hplt before hbef_get (hba.symm ▸ hm0)).2.2 hbf_f
              rw [hret2, hrch2, hwant_eq, ← hreach_eq]
              exact hcd
        · rw [List.getElem?_set_ne (Ne.symm hjs)] at hget
          rw [hret2, hrch2]
          exact hx1.cache_deadline_inv j hj m hget hm0
      have hmed_eq : s'.medium = s.medium :=
        hkfin.medium.trans (hmed2.trans hmed1)
      have hmed_fin : s'.medium ≠ .Ip := hmed_eq.symm ▸ hmed
      refine ⟨{
        enabled_yes := by rw [hkfin.nd_enabled]; exact hx2.enabled_yes
        solicit_at_max := by rw [hkfin.nd_solicit_at]; exact hx2.solicit_at_max
        dad_transmits_eq := by rw [hkfin.nd_dad_transmits]; exact hx2.dad_transmits_eq
        arp_sent_le := by rw [hkfin.neighbours]; exact hx2.arp_sent_le
        hint_at_lt := by rw [hkfin.neighbour_hint]; exact hx2.hint_at_lt
        cache_nodup := by rw [hkfin.nd_cache]; exact hnodup_mid
        own_dad_inv := by
          rw [hkfin.nd_own, hkfin.nd_own_len, hkfin.nd_dad_transmits, hkfin.nd_retrans_ms]
          exact hx2.own_dad_inv
        cache_deadline_inv := by
          rw [hkfin.nd_cache, hkfin.nd_retrans_ms, hkfin.nd_reachable_ms]
          exact hdl_mid
        ip_cache_empty := fun hm => absurd hm hmed_fin
        own_dad_zero_deadline := by
          rw [hkfin.nd_own, hkfin.nd_own_len, hkfin.now]
          exact hx2.own_dad_zero_deadline
        due_le_dad := by
          intro j hj o hget hst
          rw [hkfin.nd_own_len] at hj; rw [hkfin.nd_own] at hget
          exact Nat.le_trans hdue_fin (hx2.due_le_dad j hj o hget hst)
        due_le_cache := by
          intro j hj m hget hm0
          rw [hkfin.nd_cache] at hget; dsimp only at hget; rw [hback] at hget
          by_cases hjs : j = slot.val
          · subst hjs
            rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hget
            obtain rfl := Option.some.inj hget
            exact hdl_fin
          · rw [List.getElem?_set_ne (Ne.symm hjs)] at hget
            have hget2 : s2.nd.cache.val[j]? = some m := by rw [hc2]; exact hget
            exact Nat.le_trans hdue_fin (hx2.due_le_cache j hj m hget2 hm0)
        due_le_ns := by
          intro hsrc j hj m hget hm0 hw
          have hown_fin : s'.nd.own = s2.nd.own := hkfin.nd_own
          have hlen_fin : s'.nd.own_len = s2.nd.own_len := hkfin.nd_own_len
          rw [places_assigned_source_congr hown_fin hlen_fin,
              places_has_tentative_congr hown_fin hlen_fin] at hsrc
          rw [hkfin.nd_cache] at hget; dsimp only at hget; rw [hback] at hget
          by_cases hjs : j = slot.val
          · subst hjs
            rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hget
            obtain rfl := Option.some.inj hget
            rw [hkfin.nd_retrans_ms]
            exact hns_fin hw hsrc
          · rw [List.getElem?_set_ne (Ne.symm hjs)] at hget
            have hget2 : s2.nd.cache.val[j]? = some m := by rw [hc2]; exact hget
            obtain ⟨hnev, hat⟩ := hx2.due_le_ns hsrc j hj m hget2 hm0 hw
            rw [hkfin.nd_retrans_ms]
            exact ⟨fun hn => Nat.eq_zero_of_le_zero (Nat.le_trans hdue_fin (by rw [hnev hn])),
              fun f hf => Nat.le_trans hdue_fin (hat f hf)⟩
        due_le_ns_tentative := by
          intro hasrc htent j hj m hget hm0 hw
          have hown_fin : s'.nd.own = s2.nd.own := hkfin.nd_own
          have hlen_fin : s'.nd.own_len = s2.nd.own_len := hkfin.nd_own_len
          rw [places_assigned_source_congr hown_fin hlen_fin] at hasrc
          rw [places_has_tentative_congr hown_fin hlen_fin] at htent
          rw [hkfin.nd_cache] at hget; dsimp only at hget; rw [hback] at hget
          by_cases hjs : j = slot.val
          · subst hjs
            rw [List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hget
            obtain rfl := Option.some.inj hget
            rw [hkfin.nd_retrans_ms]
            exact hns_fin_t hw hasrc htent
          · rw [List.getElem?_set_ne (Ne.symm hjs)] at hget
            have hget2 : s2.nd.cache.val[j]? = some m := by rw [hc2]; exact hget
            rw [hkfin.nd_retrans_ms]
            exact Nat.le_trans hdue_fin (hx2.due_le_ns_tentative hasrc htent j hj m hget2 hm0 hw)
        arp_sent_want := by rw [hkfin.neighbours]; exact hx2.arp_sent_want
        arp_due_le_pending := by
          intro haddr j hj m hget hp hw
          rw [hkfin.addresses_len] at haddr; rw [hkfin.neighbours] at hget
          rw [hkfin.arp_due, hkfin.now]
          exact hx2.arp_due_le_pending haddr j hj m hget hp hw
        now_lt_max := by rw [hkfin.now]; exact hx2.now_lt_max
        reachable_pos := by rw [hkfin.nd_reachable_ms]; exact hx2.reachable_pos
      }, by rw [hkfin.owed_up_len]; dsimp only; exact Nat.le_trans hup1 hup2,
        hkfin.nd_own.trans (ho2.trans ho1),
        hkfin.nd_own_len.trans (hol2.trans hol1),
        hkfin.nd_retrans_ms.trans (hret2.trans hret1),
        hkfin.nd_reachable_ms.trans (hrch2.trans hrch1),
        hkfin.nd_dad_transmits.trans (hdt2.trans hdt1), hmed_eq⟩
    cases hrest with
    | absent _ => exact ⟨hx1, hup1, ho1, hol1, hret1, hrch1, hdt1, hmed1⟩
    | full _ _ _ => exact ⟨hx1, hup1, ho1, hol1, hret1, hrch1, hdt1, hmed1⟩
    | forget _ hforg =>
      obtain ⟨hx', hup', ho', hol', hret', hrch', hdt', hmed', _⟩ := places_forget6_extra_inv hx1 hforg
      exact ⟨hx', by rw [hup']; exact hup1, ho'.trans ho1, hol'.trans hol1, hret'.trans hret1,
        hrch'.trans hrch1, hdt'.trans hdt1, hmed'.trans hmed1⟩
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      obtain ⟨hxG, hndG, hgeG, hmedG, _, _⟩ := places_give_up_place_extra_inv hx1 hgive
      exact ⟨hxG, Nat.le_trans hup1 hgeG, (congrArg nd.Nd.own hndG).trans ho1,
        (congrArg nd.Nd.own_len hndG).trans hol1, (congrArg nd.Nd.retrans_ms hndG).trans hret1,
        (congrArg nd.Nd.reachable_ms hndG).trans hrch1, (congrArg nd.Nd.dad_transmits hndG).trans hdt1,
        hmedG.trans hmed1⟩
    | fresh hmiss _ _ _ hpl =>
      exact hplace_handle (fresh := true) rfl (fun hc => nomatch hc) (fun _ => hmiss) hpl
    | update hfound hpl =>
      have hplt : pl.val < 8 := by
        obtain ⟨hle, _, _⟩ := places_nd_place_spec hsettle.place
        have hne : pl.val ≠ 8 := fun heq => hfound (UScalar.eq_of_val_eq (by scalar_tac))
        omega
      exact hplace_handle (fresh := false) rfl (fun _ => ⟨rfl, hplt⟩) (fun hc => nomatch hc) hpl

end RouterProofs.Top
