import RouterProofs.Effect.Interface.PlacesAsks
import RouterProofs.Top.BridgePlacesEmitRun
import LinkLayer.Lemmas.Arp.Rearm

/-! # Router `RouterLink` `Link::emit` rank-decrease and work step

Proves that every `Link::emit` on a `RouterLink` link at fixed effective
time `t = s.now` preserves `PlacesLinkInv` and, when the link has a frame to send, lowers `sendOwnPot` by `5640` (ND
ready), `3950` (ARP wanted) or `6490` (owed), which is more than its steps. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

variable {s l' : PLink} {out out' : Slice U8} {c : Nat}

open Classical in
private theorem places_write_nd_ready_step (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hwnr : discovery.Link.write_nd_ready Effect.Places.placesMem s s.now out = ok (true, l', out')) :
    Effect.Interface.PlacesLinkInv l' ∧ PlacesPollWorkExtra l' ∧ l'.now = s.now ∧ l'.owed_len = s.owed_len ∧
      ¬ NoNd s.now s ∧ sendOwnPot s.now l' + 5640 = sendOwnPot s.now s := by
  unfold discovery.Link.write_nd_ready at hwnr
  obtain ⟨dad, hdad, hwnr⟩ := Library.bind_ok_inv hwnr
  by_cases hdl : dad < s.nd.own_len
  · rw [ite_eq_left hdl] at hwnr
    obtain ⟨⟨s3, o3⟩, hed, hwnr⟩ := Library.bind_ok_inv hwnr
    simp only [Std.uncurry_apply_pair] at hwnr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj hwnr)).2
    unfold discovery.Link.emit_dad at hed
    obtain ⟨_, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨_, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨_, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨_, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨_, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨⟨_, _⟩, _, hed⟩ := Library.bind_ok_inv hed
    simp only [Std.uncurry_apply_pair] at hed
    obtain ⟨_, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨_, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨dl, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨⟨ms1, ab⟩, hm, hed⟩ := Library.bind_ok_inv hed
    simp only [Std.uncurry_apply_pair] at hed
    obtain ⟨⟨tested, ib⟩, hi, hed⟩ := Library.bind_ok_inv hed
    simp only [Std.uncurry_apply_pair] at hed
    obtain ⟨sent1, hsent1, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨due1, _, hed⟩ := Library.bind_ok_inv hed
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj hed
    obtain ⟨hlt8, hget, hset⟩ := places_array_index_mut_inv hm hi
    have hsent1v := Library.add_val hsent1
    have hdadR : tested.state = .Tentative ∧ tested.dad.sent.val < s.nd.dad_transmits.val ∧
        (tested.dad.sent = 0#u32 ∨ (tested.last.val ≤ s.now.val ∧ s.nd.retrans_ms.val ≤ s.now.val - tested.last.val)) := by
      unfold discovery.Link.ready_dad at hdad
      obtain ⟨tr, htr, hdad⟩ := Library.bind_ok_inv hdad
      obtain ⟨rows, hrows, hdad⟩ := Library.bind_ok_inv hdad
      have htrv : tr.val = s.nd.dad_transmits.val := by
        simp only [Std.lift, ok.injEq] at htr; subst htr; rw [core.convert.num.FromU32U8.from_val_eq]
      have hrl : rows.length = s.nd.own_len.val := by
        have hlen : s.nd.own_len.val ≤ 8 := (Work.Interface.places_owned_success_bounds s.nd rows hrows).1
        unfold nd.Nd.owned at hrows
        change (do
          let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) sl
            { «end» := s.nd.own_len }) = ok rows at hrows
        rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hrows
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hrows
        have hbounds : s.nd.own_len.val ≤ s.nd.own.to_slice.length := by
          simp [Slice.length, Array.val_to_slice, s.nd.own.property]; exact hlen
        rw [ite_eq_left hbounds] at hrows
        obtain rfl := Library.ok_inj hrows
        simp [Slice.length, List.slice, Array.val_to_slice, s.nd.own.property, hlen]
      have hloop : ∀ (k : Nat) (at_ : Usize), rows.length - at_.val = k → at_.val ≤ rows.length →
          discovery.Link.ready_dad_loop s.now tr s.nd.retrans_ms rows at_ = ok dad →
          ∃ o, rows.val[dad.val]? = some o ∧ o.state = .Tentative ∧ o.dad.sent.val < tr.val ∧
            (o.dad.sent = 0#u32 ∨ (o.last.val ≤ s.now.val ∧ s.nd.retrans_ms.val ≤ s.now.val - o.last.val)) := by
        intro k; induction k with
        | zero =>
          intro at_ hk hle hr
          rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
          obtain rfl := Library.ok_inj hr
          have := Slice.len_val rows; scalar_tac
        | succ k ih =>
          intro at_ hk hle hr
          rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
          obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨be, hbe, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨bt, hbt, hr⟩ := Library.bind_ok_inv hr
          split at hr
          · rename_i hcond
            obtain rfl := Library.ok_inj hr
            have hoget : rows.val[at_.val]? = some o := by
              have hlt_at : at_.val < rows.length := by scalar_tac
              obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec rows at_ hlt_at)
              obtain rfl := Library.ok_inj (ho.symm.trans ho')
              rw [List.getElem?_eq_getElem hlt_at]; exact congrArg some ho'v.symm
            have hst : o.state = .Tentative := by
              cases hs' : o.state with
              | Tentative => rfl
              | Assigned | Duplicate => rw [hs'] at hbt; obtain rfl := Library.ok_inj hbt; simp at hcond
            have hlt : o.dad.sent.val < tr.val := by simp at hcond; scalar_tac
            have hor : o.dad.sent = 0#u32 ∨ (o.last.val ≤ s.now.val ∧ s.nd.retrans_ms.val ≤ s.now.val - o.last.val) := by
              simp at hcond
              rcases hcond.2.2.1 with h0 | hbe_t
              · exact Or.inl h0
              · rw [hbe_t] at hbe
                exact Or.inr (of_decide_eq_true ((elapsed_iff s.now o.last s.nd.retrans_ms true).mp hbe).symm)
            exact ⟨o, hoget, hst, hlt, hor⟩
          · obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
            have := Library.add_val hat1; exact ih at1 (by scalar_tac) (by scalar_tac) hr
      obtain ⟨o, ho, h1, h2, h3⟩ := hloop rows.length 0#usize (by scalar_tac) (by scalar_tac) hdad
      have hoEq : o = tested := by
        unfold nd.Nd.owned at hrows
        obtain ⟨asR, hasR, hrows⟩ := Library.bind_ok_inv hrows
        change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok asR at hasR
        rw [LinkLayerState.array_as_ref_eq] at hasR; obtain rfl := Library.ok_inj hasR
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hrows
        split at hrows
        · obtain rfl := Library.ok_inj hrows
          simp only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
            List.getElem?_take, Array.val_to_slice] at ho
          have : dad.val < s.nd.own_len.val := by scalar_tac
          simp [this, hget] at ho; exact ho.symm
        · simp at hrows
      subst hoEq; rw [htrv] at h2; exact ⟨h1, h2, h3⟩
    let newOwn : nd.Own :=
      { tested with dad := { sent := sent1 }, deadline := dl, last := s.now, refused := When.Never }
    have hog : ∀ j < 8, (ab (ib newOwn)).val[j]? =
        if j = dad.val then some newOwn else s.nd.own.val[j]? := by
      intro j hj; rw [hset]
      by_cases hjeq : j = dad.val
      · subst hjeq; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hlt8)]; simp
      · rw [List.getElem?_set_ne (Ne.symm hjeq)]; simp [hjeq]
    have hdadDrop : dadReadyCount { s with nd := { s.nd with own := ab (ib newOwn) }, due := due1 } s.now + 1 =
        dadReadyCount s s.now := by
      unfold dadReadyCount; dsimp only
      have h := sumFin_update_eq
        (fun j => Option.elim (s.nd.own.val[j]?) 0 (fun o => if j < s.nd.own_len.val ∧ o.state = .Tentative ∧
          o.dad.sent.val < s.nd.dad_transmits.val ∧ (o.dad.sent = 0#u32 ∨
            (o.last.val ≤ s.now.val ∧ s.nd.retrans_ms.val ≤ s.now.val - o.last.val)) then 1 else 0))
        (fun j => Option.elim ((ab (ib newOwn)).val[j]?) 0 (fun o => if j < s.nd.own_len.val ∧ o.state = .Tentative ∧
          o.dad.sent.val < s.nd.dad_transmits.val ∧ (o.dad.sent = 0#u32 ∨
            (o.last.val ≤ s.now.val ∧ s.nd.retrans_ms.val ≤ s.now.val - o.last.val)) then 1 else 0))
        dad.val 8 hlt8 (fun j hj hne => by rw [hog j hj, ite_eq_right hne])
      rw [hget, hog dad.val hlt8, ite_eq_left rfl] at h
      have h1 : dad.val < s.nd.own_len.val := by scalar_tac
      have hne0 : sent1 ≠ 0#u32 := fun hz' => by subst hz'; scalar_tac
      have hretrans := hinv.retrans_pos
      simpa [newOwn, h1, hdadR.1, hdadR.2.1, hdadR.2.2, hne0, Nat.not_le.mpr hretrans] using h
    have hnotAll : ¬ NoNd s.now s := by
      intro ⟨h1, _, _⟩
      have := Library.ok_inj (hdad.symm.trans h1); subst this; scalar_tac
    have hnsEq : nsPendingCount { s with nd := { s.nd with own := ab (ib newOwn) }, due := due1 } s.now =
        nsPendingCount s s.now := by unfold nsPendingCount slotNsPending slotElapsed; rfl
    have hrsEq : rsReadyCount { s with nd := { s.nd with own := ab (ib newOwn) }, due := due1 } s.now =
        rsReadyCount s s.now := rfl
    have harpEq : arpWantedCount { s with nd := { s.nd with own := ab (ib newOwn) }, due := due1 } s.now =
        arpWantedCount s s.now := rfl
    have htpEq : timerPot { s with nd := { s.nd with own := ab (ib newOwn) }, due := due1 } s.now =
        timerPot s s.now := by unfold timerPot cacheTimerPot cacheNonzero slotTimerPot slotElapsed; rfl
    refine ⟨{ hinv with device_mtu_min := hinv.device_mtu_min },
      ⟨hex.reachable_pos, hex.cache_nodup⟩, rfl, rfl, hnotAll, ?_⟩
    unfold sendOwnPot; rw [hnsEq, hrsEq, harpEq, htpEq, ← hdadDrop]; dsimp only [newOwn]; omega
  · rw [ite_eq_right hdl] at hwnr
    obtain ⟨ns, hns, hwnr⟩ := Library.bind_ok_inv hwnr
    obtain ⟨cl, hcl, hwnr⟩ := Library.bind_ok_inv hwnr
    rw [Effect.Interface.places_cache_len_eq] at hcl; obtain rfl := Library.ok_inj hcl
    by_cases hnl : ns < 8#usize
    · rw [ite_eq_left hnl] at hwnr
      obtain ⟨⟨s3, o3⟩, hens, hwnr⟩ := Library.bind_ok_inv hwnr
      simp only [Std.uncurry_apply_pair] at hwnr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj hwnr)).2
      unfold discovery.Link.emit_ns at hens
      obtain ⟨_, _, hens⟩ := Library.bind_ok_inv hens
      obtain ⟨_, _, hens⟩ := Library.bind_ok_inv hens
      obtain ⟨_, _, hens⟩ := Library.bind_ok_inv hens
      obtain ⟨⟨_, _, _⟩, _, hens⟩ := Library.bind_ok_inv hens
      simp only [Std.uncurry_apply_pair] at hens
      obtain ⟨_, _, hens⟩ := Library.bind_ok_inv hens
      obtain ⟨⟨_, _⟩, _, hens⟩ := Library.bind_ok_inv hens
      simp only [Std.uncurry_apply_pair] at hens
      obtain ⟨_, _, hens⟩ := Library.bind_ok_inv hens
      obtain ⟨⟨_, dl⟩, _, hens⟩ := Library.bind_ok_inv hens
      simp only [Std.uncurry_apply_pair] at hens
      obtain ⟨⟨ms1, ab⟩, hm, hens⟩ := Library.bind_ok_inv hens
      simp only [Std.uncurry_apply_pair] at hens
      obtain ⟨⟨en, ib⟩, hi, hens⟩ := Library.bind_ok_inv hens
      simp only [Std.uncurry_apply_pair] at hens
      obtain ⟨sent1, _, hens⟩ := Library.bind_ok_inv hens
      obtain ⟨due1, _, hens⟩ := Library.bind_ok_inv hens
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj hens
      obtain ⟨hlt8, hget, hset⟩ := places_array_index_mut_inv hm hi
      have hnsR : en.address ≠ 0#u128 ∧ en.want_ns ≠ .Nothing := by
        obtain ⟨_, n, row, used, wants, _⟩ := Effect.Interface.places_ready_ns_row hns hnl
        cases hget.symm.trans row
        exact ⟨used, wants⟩
      let newRow : nd.Neighbour6 :=
        { en with
          since := s.now, deadline := dl, sent := sent1,
          want_ns := nd.Solicit.Nothing, ns_spaced_from := When.At s.now }
      have hcg : ∀ j < 8, (ab (ib newRow)).val[j]? =
          if j = ns.val then some newRow else s.nd.cache.val[j]? := by
        intro j hj; rw [hset]
        by_cases hjeq : j = ns.val
        · subst hjeq; rw [List.getElem?_set_self (by rw [s.nd.cache.property]; exact hlt8)]; simp
        · rw [List.getElem?_set_ne (Ne.symm hjeq)]; simp [hjeq]
      have helF : slotElapsed s s.now newRow = false := by
        unfold slotElapsed; dsimp only [newRow]
        have h1 := hinv.retrans_pos; have h2 := hex.reachable_pos
        have h3 : 0 < nd.DELAY_FIRST_PROBE_TIME_MS.val := by rw [LinkEffect.delay_first_probe_time_ms_eq]; decide
        cases en.entry.reach <;> simp [Nat.not_le.mpr h1, Nat.not_le.mpr h2, Nat.not_le.mpr h3]
      have hinv' : Effect.Interface.PlacesLinkInv { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } :=
        { hinv with device_mtu_min := hinv.device_mtu_min }
      have hex' : PlacesPollWorkExtra { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } :=
        { reachable_pos := hex.reachable_pos
          cache_nodup := by
            intro i j hi hj hdiff a b ha hb ha0
            rw [hcg i hi] at ha; rw [hcg j hj] at hb
            by_cases hi' : i = ns.val <;> by_cases hj' : j = ns.val
            · exact absurd (hi'.trans hj'.symm) hdiff
            · simp [hi'] at ha; simp [hj'] at hb; subst ha
              exact hex.cache_nodup ns.val j hlt8 hj (by omega) en b hget hb hnsR.1
            · simp [hi'] at ha; simp [hj'] at hb; subst hb
              exact hex.cache_nodup i ns.val hi hlt8 (by omega) a en ha hget ha0
            · simp [hi'] at ha; simp [hj'] at hb
              exact hex.cache_nodup i j hi hj hdiff a b ha hb ha0 }
      have htp : timerPot { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now =
          timerPot s s.now := by
        have h1 : cacheTimerPot { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now =
            cacheTimerPot s s.now := by
          unfold cacheTimerPot; dsimp only
          refine sumFin_congr 8 fun j hj => ?_
          rw [hcg j hj]
          by_cases hjeq : j = ns.val
          · subst hjeq; rw [ite_eq_left rfl, hget]; dsimp only [Option.elim]
            have hne : en.address ≠ 0#u128 := hnsR.1
            have hne' : newRow.address ≠ 0#u128 := hnsR.1
            have hel' : slotElapsed { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now newRow = false := helF
            unfold slotTimerPot
            rw [ite_eq_right hne', ite_eq_right hne]
            cases en.failed with
            | true => simp only [↓reduceIte]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [show newRow.want_ns = nd.Solicit.Nothing from rfl]
              dsimp only
              rw [hel']
              cases hw' : en.want_ns with
              | Nothing => exact absurd hw' hnsR.2
              | Multicast | Unicast => simp
          · rw [ite_eq_right hjeq]; unfold slotTimerPot slotElapsed; rfl
        have h2 : cacheNonzero { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } =
            cacheNonzero s := by
          unfold cacheNonzero; dsimp only
          refine sumFin_congr 8 fun j hj => ?_
          rw [hcg j hj]
          by_cases hjeq : j = ns.val
          · subst hjeq; simp [hget, newRow]
          · simp [hjeq]
        unfold timerPot; rw [h1, h2]
      have hnsDrop : nsPendingCount { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now + 1 =
          nsPendingCount s s.now := by
        unfold nsPendingCount; dsimp only
        have h := sumFin_update_eq
          (fun j => Option.elim (s.nd.cache.val[j]?) 0 (slotNsPending s s.now))
          (fun j => Option.elim ((ab (ib newRow)).val[j]?) 0 (slotNsPending s s.now))
          ns.val 8 hlt8 (fun j hj hne => by rw [hcg j hj, ite_eq_right hne])
        rw [hget, hcg ns.val hlt8, ite_eq_left rfl] at h
        have hbef : slotNsPending s s.now en = 1 := by
          unfold slotNsPending; simp only [hnsR.1, ↓reduceIte]
          cases hw' : en.want_ns with
          | Nothing => exact absurd hw' hnsR.2
          | Multicast | Unicast => rfl
        have haft : slotNsPending s s.now newRow = 0 := by
          have hne : newRow.address ≠ 0#u128 := hnsR.1
          unfold slotNsPending
          rw [ite_eq_right hne]
          change (if ¬ newRow.failed ∧ slotElapsed s s.now newRow = true then 1 else 0) = 0
          rw [helF]; simp
        have hcongr : ∀ j < 8, Option.elim ((ab (ib newRow)).val[j]?) 0
            (slotNsPending { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now) =
            Option.elim ((ab (ib newRow)).val[j]?) 0 (slotNsPending s s.now) := by
          intro j _; unfold slotNsPending slotElapsed; rfl
        rw [sumFin_congr 8 hcongr]
        dsimp only [Option.elim] at h
        rw [hbef, haft, Nat.add_zero] at h; exact h
      have hnotAll : ¬ NoNd s.now s := by
        intro ⟨_, h2, _⟩
        have := Library.ok_inj (hns.symm.trans h2); subst this; scalar_tac
      have hdadEq : dadReadyCount { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now =
          dadReadyCount s s.now := rfl
      have hrsEq : rsReadyCount { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now =
          rsReadyCount s s.now := rfl
      have harpEq : arpWantedCount { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now =
          arpWantedCount s s.now := rfl
      refine ⟨hinv', hex', rfl, rfl, hnotAll, ?_⟩
      unfold sendOwnPot; rw [hdadEq, hrsEq, harpEq, htp, ← hnsDrop]; dsimp only [newRow]; omega
    · rw [ite_eq_right hnl] at hwnr
      obtain ⟨brs, hbrs, hwnr⟩ := Library.bind_ok_inv hwnr
      cases brs with
      | true =>
        simp only [↓reduceIte] at hwnr
        obtain ⟨⟨s3, o3⟩, hers, hwnr⟩ := Library.bind_ok_inv hwnr
        simp only [Std.uncurry_apply_pair] at hwnr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj hwnr)).2
        have hrs1 : rsReadyCount s s.now = 1 := by
          unfold discovery.Link.ready_rs at hbrs
          unfold rsReadyCount
          split at hbrs
          · obtain hbad := Library.ok_inj hbrs; cases hbad
          · rename_i hok
            have h1 : s.nd.solicit_at ≠ core.num.U64.MAX ∧ s.nd.solicitations < nd.MAX_RTR_SOLICITATIONS := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
              exact ⟨hok.1, by have := hok.2; scalar_tac⟩
            split at hbrs
            · rename_i hs0
              have he := (elapsed_iff s.now s.nd.enabled_at s.nd.rs_delay true).mp hbrs
              have hpos : nd.MAX_RTR_SOLICITATIONS.val ≠ 0 := by
                have := h1.2; rw [hs0] at this; scalar_tac
              simp [h1.1, hs0, hpos, of_decide_eq_true he.symm]
            · rename_i hsne
              unfold when_elapsed at hbrs
              cases hlr : s.nd.last_rs with
              | Never => simp [h1.1, h1.2, hsne]
              | At a =>
                rw [hlr] at hbrs
                have he := (elapsed_iff s.now a nd.RTR_SOLICITATION_INTERVAL_MS true).mp hbrs
                simp [h1.1, h1.2, hsne, of_decide_eq_true he.symm]
        unfold discovery.Link.emit_rs at hers
        obtain ⟨_, _, hers⟩ := Library.bind_ok_inv hers
        obtain ⟨_, _, hers⟩ := Library.bind_ok_inv hers
        obtain ⟨_, _, hers⟩ := Library.bind_ok_inv hers
        obtain ⟨_, _, hers⟩ := Library.bind_ok_inv hers
        obtain ⟨⟨_, _⟩, _, hers⟩ := Library.bind_ok_inv hers
        simp only [Std.uncurry_apply_pair] at hers
        obtain ⟨_, _, hers⟩ := Library.bind_ok_inv hers
        obtain ⟨_, _, hers⟩ := Library.bind_ok_inv hers
        obtain ⟨sol1, hsol1, hers⟩ := Library.bind_ok_inv hers
        obtain ⟨⟨_, sa1⟩, _, hers⟩ := Library.bind_ok_inv hers
        simp only [Std.uncurry_apply_pair] at hers
        obtain ⟨due1, _, hers⟩ := Library.bind_ok_inv hers
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hers
        have hsol1v := Library.add_val hsol1
        have hsolne : sol1 ≠ 0#u8 := fun hz' => by subst hz'; scalar_tac
        have hrs0 : rsReadyCount { s with
            nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now = 0 := by
          unfold rsReadyCount; dsimp only
          have h4000 : 0 < nd.RTR_SOLICITATION_INTERVAL_MS.val := by
            unfold nd.RTR_SOLICITATION_INTERVAL_MS; decide
          simp [hsolne, Nat.not_le.mpr h4000]
        have hnotAll : ¬ NoNd s.now s := by
          intro ⟨_, _, h3⟩
          have := Library.ok_inj (hbrs.symm.trans h3); cases this
        have hdadEq : dadReadyCount { s with
            nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now =
            dadReadyCount s s.now := rfl
        have hnsEq : nsPendingCount { s with
            nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now =
            nsPendingCount s s.now := by unfold nsPendingCount slotNsPending slotElapsed; rfl
        have harpEq : arpWantedCount { s with
            nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now =
            arpWantedCount s s.now := rfl
        have htpEq : timerPot { s with
            nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now =
            timerPot s s.now := by unfold timerPot cacheTimerPot cacheNonzero slotTimerPot slotElapsed; rfl
        refine ⟨{ hinv with device_mtu_min := hinv.device_mtu_min },
          ⟨hex.reachable_pos, hex.cache_nodup⟩, rfl, rfl, hnotAll, ?_⟩
        unfold sendOwnPot; rw [hdadEq, hnsEq, harpEq, htpEq, hrs1, hrs0]; dsimp only; omega
      | false => cases (Prod.mk.inj (Library.ok_inj hwnr)).1

open Classical in
private theorem places_write_request_step (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hnat : Link.write_request Effect.Places.placesMem s out = ok (true, l', out')) :
    Effect.Interface.PlacesLinkInv l' ∧ PlacesPollWorkExtra l' ∧ l'.now = s.now ∧ l'.owed_len = s.owed_len ∧
      sendOwnPot s.now l' + 3950 = sendOwnPot s.now s := by
  unfold Link.write_request at hnat
  obtain ⟨at_, hat_, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨nlen, hnlen, hnat⟩ := Library.bind_ok_inv hnat
  rw [Effect.Interface.places_neighbours_len_eq] at hnlen; obtain rfl := Library.ok_inj hnlen
  by_cases ha8 : at_ = 8#usize
  · rw [ite_eq_left ha8] at hnat
    cases (Prod.mk.inj (Library.ok_inj hnat)).1
  · rw [ite_eq_right ha8] at hnat
    obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨⟨ms1, ab⟩, hm, hnat⟩ := Library.bind_ok_inv hnat
    simp only [Std.uncurry_apply_pair] at hnat
    obtain ⟨⟨n1, ib⟩, hi, hnat⟩ := Library.bind_ok_inv hnat
    simp only [Std.uncurry_apply_pair] at hnat
    obtain ⟨sent1, _, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨_, hrearm, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj hnat)).2
    obtain ⟨adue, rfl⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem hrearm
    obtain ⟨hlt8, hget, hset⟩ := places_array_index_mut_inv hm hi
    let newNb : Neighbour :=
      { n1 with kept := Kept.Unresolved, sent := sent1, asked := When.At s.now }
    have hdadEq : dadReadyCount { s with neighbours := ab (ib newNb), arp_due := adue } s.now =
        dadReadyCount s s.now := rfl
    have hnsEq : nsPendingCount { s with neighbours := ab (ib newNb), arp_due := adue } s.now =
        nsPendingCount s s.now := by unfold nsPendingCount slotNsPending slotElapsed; rfl
    have hrsEq : rsReadyCount { s with neighbours := ab (ib newNb), arp_due := adue } s.now =
        rsReadyCount s s.now := rfl
    have htpEq : timerPot { s with neighbours := ab (ib newNb), arp_due := adue } s.now =
        timerPot s s.now := by unfold timerPot cacheTimerPot cacheNonzero slotTimerPot slotElapsed; rfl
    refine ⟨{ hinv with device_mtu_min := hinv.device_mtu_min },
      ⟨hex.reachable_pos, hex.cache_nodup⟩, rfl, rfl, ?_⟩
    have hwR : s.addresses_len ≠ 0#usize ∧ (n1.kept = .Wanted ∨ n1.kept = .Unresolved) ∧
        n1.want = .Yes ∧ n1.sent < ARP_ATTEMPTS ∧
        (match n1.asked with | .Never => true | .At a => a.val ≤ s.now.val ∧ RETRY_MS.val ≤ s.now.val - a.val) := by
      obtain ⟨addressed, asks⟩ :=
        Effect.Interface.places_wanted_row hat_ (Effect.Interface.places_neighbours_len_eq s) ha8 hget
      obtain ⟨waits, wants, left, spaced⟩ := (LinkEffect.asksNow_eq_true n1 s.now).mp asks
      refine ⟨addressed, by cases kept : n1.kept <;> simp_all [LinkEffect.isPending], wants,
        by simpa [UScalar.lt_equiv, LinkEffect.arp_attempts_eq] using left, ?_⟩
      have second : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
      rw [LinkEffect.spacedNow_iff] at spaced
      cases asked : n1.asked with
      | Never => rfl
      | At a => rw [asked] at spaced; dsimp only at spaced ⊢; omega
    have hng : ∀ j < 8, (ab (ib newNb)).val[j]? =
        if j = at_.val then some newNb else s.neighbours.val[j]? := by
      intro j hj; rw [hset]
      by_cases hjeq : j = at_.val
      · subst hjeq; rw [List.getElem?_set_self (by rw [s.neighbours.property]; exact hlt8)]; simp
      · rw [List.getElem?_set_ne (Ne.symm hjeq)]; simp [hjeq]
    have harpDrop : arpWantedCount { s with neighbours := ab (ib newNb), arp_due := adue } s.now + 1 =
        arpWantedCount s s.now := by
      unfold arpWantedCount; dsimp only; rw [ite_eq_right hwR.1, ite_eq_right hwR.1]
      let slotArp (n : Neighbour) : Nat :=
        if (n.kept = .Wanted ∨ n.kept = .Unresolved) ∧ n.want = .Yes ∧ n.sent < ARP_ATTEMPTS ∧
            (match n.asked with
              | .Never => true
              | .At a => a.val ≤ s.now.val ∧ RETRY_MS.val ≤ s.now.val - a.val)
        then 1 else 0
      have h := sumFin_update_eq
        (fun j => Option.elim (s.neighbours.val[j]?) 0 slotArp)
        (fun j => Option.elim ((ab (ib newNb)).val[j]?) 0 slotArp)
        at_.val 8 hlt8 (fun j hj hne => by rw [hng j hj, ite_eq_right hne])
      rw [hget, hng at_.val hlt8, ite_eq_left rfl] at h
      dsimp only [Option.elim] at h
      have hbef : slotArp n1 = 1 := by
        dsimp only [slotArp]
        exact ite_eq_left ⟨hwR.2.1, hwR.2.2.1, hwR.2.2.2.1, hwR.2.2.2.2⟩
      have haft : slotArp newNb = 0 := by
        dsimp only [slotArp, newNb]
        have h1000 : 0 < RETRY_MS.val := by rw [LinkEffect.retry_ms_eq]; decide
        exact ite_eq_right (fun hc => by
          obtain ⟨_, hge⟩ : s.now.val ≤ s.now.val ∧ RETRY_MS.val ≤ s.now.val - s.now.val := hc.2.2.2
          omega)
      rw [hbef, haft, Nat.add_zero] at h
      exact h
    unfold sendOwnPot; rw [hdadEq, hnsEq, hrsEq, htpEq, ← harpDrop]; dsimp only [newNb]; omega

open Classical in
/-- State-transition and rank-decrease lemma for `Link::emit` at fixed clock `t = s.now`. -/
theorem places_emit_step {ms : U64}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hnow : s.now = LinkEffect.advancedNow s.now ms) (hout : out.length ≤ 102) (own : OwnReady s.now s)
    (hrun : (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s ms out).run = ok ((l', out'), c)) :
    Effect.Interface.PlacesLinkInv l' ∧ PlacesPollWorkExtra l' ∧ l'.now = s.now ∧
      c + 3 + sendOwnPot s.now l' + (if OwnNd s.now s then 2710 else 3404) ≤ sendOwnPot s.now s := by
  cases places_emit_run hinv hout hnow hrun with
  | nd due run cost =>
    obtain ⟨hinv', hex', now, _, ready, drop⟩ := places_write_nd_ready_step hinv hex run
    exact ⟨hinv', hex', now, by rw [ite_eq_left ⟨due, ready⟩]; omega⟩
  | arp nd run cost =>
    obtain ⟨hinv', hex', now, _, drop⟩ := places_write_request_step hinv hex run
    exact ⟨hinv', hex', now, by rw [ite_eq_right nd]; omega⟩
  | owed nd arp run cost =>
    obtain ⟨hinv', drop, now, hnd, hnb, hal, _⟩ := places_pop_owed_step hinv run
    refine ⟨hinv', places_extra_of_nd_eq hex hnd, now, ?_⟩
    rw [ite_eq_right nd]
    unfold sendOwnPot dadReadyCount nsPendingCount slotNsPending slotElapsed rsReadyCount arpWantedCount timerPot
      cacheTimerPot cacheNonzero slotTimerPot slotElapsed
    rw [hnd, hnb, hal]
    omega
  | nothing none_ => exact absurd own none_

end RouterProofs.Top
