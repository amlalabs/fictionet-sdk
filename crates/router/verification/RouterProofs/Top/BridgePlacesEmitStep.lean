import RouterProofs.Top.BridgePlacesPrepareStep
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_emit
import LinkLayer.Lemmas.Arp.Rearm

/-! # Router `RouterLink` `Link::emit` rank-decrease and work step

Proves that every `Link::emit` on a `RouterLink` link at fixed effective
time `t = s.now` preserves `PlacesLinkInv` and `timerPot`, and strictly
decreases `sendOwnPot` by `5400` (owed), `4460` (ND ready), or `2600` (ARP
wanted), matching its exact concrete step bound (`2540`, `2920`, or `475`). -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

open Classical in
/-- State-transition and rank-decrease lemma for `Link::emit` at fixed clock `t = s.now`. -/
theorem places_emit_step {s l' : PLink} {ms : U64} {out out' : Slice U8} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hnow : s.now = LinkEffect.advancedNow s.now ms) (hout : out.length ≤ 102)
    (hrun : (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s ms out).run = ok ((l', out'), c)) :
    let t := s.now
    Effect.Interface.PlacesLinkInv l' ∧ PlacesPollWorkExtra l' ∧ l'.now = t ∧ timerPot l' t = timerPot s t ∧
    ((s.owed_len ≠ 0#usize ∧ c ≤ 2540 ∧ sendOwnPot t l' + 5400 = sendOwnPot t s) ∨
     (s.owed_len = 0#usize ∧ c ≤ 2920 ∧ sendOwnPot t l' + 4460 = sendOwnPot t s ∧
       ¬ (discovery.Link.ready_dad Effect.Places.placesMem s t = ok s.nd.own_len ∧
          discovery.Link.ready_ns Effect.Places.placesMem s t = ok 8#usize ∧
          discovery.Link.ready_rs Effect.Places.placesMem s t = ok false)) ∨
     (s.owed_len = 0#usize ∧ c ≤ 475 ∧
       discovery.Link.ready_dad Effect.Places.placesMem s t = ok s.nd.own_len ∧
       discovery.Link.ready_ns Effect.Places.placesMem s t = ok 8#usize ∧
       discovery.Link.ready_rs Effect.Places.placesMem s t = ok false ∧
       ((∃ w, Link.wanted Effect.Places.placesMem s t = ok w ∧ w.val < 8) →
         sendOwnPot t l' + 2600 = sendOwnPot t s))) := by
  dsimp only
  have hnat := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit.erase
    Effect.Places.placesMem s ms out (l', out')).mpr ⟨c, hrun⟩
  have hadvId : LinkEffect.advancedLink s ms = s := by
    unfold LinkEffect.advancedLink; cases s; simp only [← hnow]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hnat
  rw [LinkEffect.advance_eq, hadvId, Std.bind_ok] at hnat
  by_cases hz : s.owed_len = 0#usize
  · rw [ite_eq_left hz] at hnat
    obtain ⟨⟨wrote, s2, out1⟩, hwnr, hnat⟩ := Library.bind_ok_inv hnat
    simp only [Std.uncurry_apply_pair] at hnat
    unfold discovery.Link.write_nd_ready at hwnr
    obtain ⟨dad, hdad, hwnr⟩ := Library.bind_ok_inv hwnr
    by_cases hdl : dad < s.nd.own_len
    · rw [ite_eq_left hdl] at hwnr
      obtain ⟨⟨s3, o3⟩, hed, hwnr⟩ := Library.bind_ok_inv hwnr
      simp only [Std.uncurry_apply_pair] at hwnr
      obtain ⟨hwrote, hrest⟩ := Prod.mk.inj (Library.ok_inj hwnr)
      obtain ⟨hs2, hout1⟩ := Prod.mk.inj hrest
      subst wrote; subst s2; subst out1
      simp only [↓reduceIte] at hnat
      obtain ⟨hs3, ho3⟩ := Library.ok_pair_inj hnat
      subst s3; subst o3
      have hbd := (places_emit_work_nd_ready s ms out hz hout).run_le hrun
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
      obtain ⟨hl', _⟩ := Library.ok_pair_inj hed; subst l'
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
            o.dad.sent.val < s.nd.dad_transmits.val ∧ (o.dad.sent = 0#u32 ∨ (o.last.val ≤ s.now.val ∧ s.nd.retrans_ms.val ≤ s.now.val - o.last.val)) then 1 else 0))
          (fun j => Option.elim ((ab (ib newOwn)).val[j]?) 0 (fun o => if j < s.nd.own_len.val ∧ o.state = .Tentative ∧
            o.dad.sent.val < s.nd.dad_transmits.val ∧ (o.dad.sent = 0#u32 ∨ (o.last.val ≤ s.now.val ∧ s.nd.retrans_ms.val ≤ s.now.val - o.last.val)) then 1 else 0))
          dad.val 8 hlt8 (fun j hj hne => by rw [hog j hj, ite_eq_right hne])
        rw [hget, hog dad.val hlt8, ite_eq_left rfl] at h
        have h1 : dad.val < s.nd.own_len.val := by scalar_tac
        have hne0 : sent1 ≠ 0#u32 := fun hz' => by subst hz'; scalar_tac
        have hretrans := hinv.retrans_pos
        simpa [newOwn, h1, hdadR.1, hdadR.2.1, hdadR.2.2, hne0, Nat.not_le.mpr hretrans] using h
      have hnotAll : ¬ (discovery.Link.ready_dad Effect.Places.placesMem s s.now = ok s.nd.own_len ∧
          discovery.Link.ready_ns Effect.Places.placesMem s s.now = ok 8#usize ∧
          discovery.Link.ready_rs Effect.Places.placesMem s s.now = ok false) := by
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
        ⟨hex.reachable_pos, hex.cache_nodup⟩, rfl, htpEq, Or.inr (Or.inl ⟨hz, hbd, ?_, hnotAll⟩)⟩
      unfold sendOwnPot; rw [hnsEq, hrsEq, harpEq, htpEq, ← hdadDrop]; dsimp only [newOwn]; omega
    · rw [ite_eq_right hdl] at hwnr
      obtain ⟨ns, hns, hwnr⟩ := Library.bind_ok_inv hwnr
      obtain ⟨cl, hcl, hwnr⟩ := Library.bind_ok_inv hwnr
      rw [Effect.Interface.places_cache_len_eq] at hcl; obtain rfl := Library.ok_inj hcl
      by_cases hnl : ns < 8#usize
      · rw [ite_eq_left hnl] at hwnr
        obtain ⟨⟨s3, o3⟩, hens, hwnr⟩ := Library.bind_ok_inv hwnr
        simp only [Std.uncurry_apply_pair] at hwnr
        obtain ⟨hwrote, hrest⟩ := Prod.mk.inj (Library.ok_inj hwnr)
        obtain ⟨hs2, hout1⟩ := Prod.mk.inj hrest
        subst wrote; subst s2; subst out1
        simp only [↓reduceIte] at hnat
        obtain ⟨hs3, ho3⟩ := Library.ok_pair_inj hnat
        subst s3; subst o3
        have hbd := (places_emit_work_nd_ready s ms out hz hout).run_le hrun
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
        obtain ⟨hl', _⟩ := Library.ok_pair_inj hens; subst l'
        obtain ⟨hlt8, hget, hset⟩ := places_array_index_mut_inv hm hi
        have hnsR : en.address ≠ 0#u128 ∧ en.want_ns ≠ .Nothing := by
          unfold discovery.Link.ready_ns at hns
          obtain ⟨cl2, hcl2, hns⟩ := Library.bind_ok_inv hns
          rw [Effect.Interface.places_cache_len_eq] at hcl2; obtain rfl := Library.ok_inj hcl2
          obtain ⟨_, _, hns⟩ := Library.bind_ok_inv hns
          split at hns
          · obtain rfl := Library.ok_inj hns; scalar_tac
          · obtain ⟨cs, hcs, hns⟩ := Library.bind_ok_inv hns
            change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok cs at hcs
            rw [LinkLayerState.array_as_ref_eq] at hcs; obtain rfl := Library.ok_inj hcs
            have hloop : ∀ (k : Nat) (pl : Usize), 8 - pl.val = k → pl.val ≤ 8 →
                readyNsLoop s s.now 8#usize s.nd.cache.to_slice pl = ok ns →
                ∃ row, s.nd.cache.val[ns.val]? = some row ∧ row.address ≠ 0#u128 ∧ row.want_ns ≠ .Nothing := by
              intro k; induction k with
              | zero =>
                intro pl hk hle hr
                unfold readyNsLoop at hr
                rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
                obtain rfl := Library.ok_inj hr; scalar_tac
              | succ k ih =>
                intro pl hk hle hr
                unfold readyNsLoop at hr
                rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
                obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
                obtain ⟨bw, hbw, hr⟩ := Library.bind_ok_inv hr
                obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
                split at hr
                · rename_i hcond
                  obtain rfl := Library.ok_inj hr
                  have ⟨_, hrg⟩ := places_array_read_inv (LinkLayerState.array_as_ref_eq s.nd.cache) hrow
                  have hne0 : row.address ≠ 0#u128 := by
                    simp at hcond; exact fun hz' => hcond.1 (congrArg UScalar.val hz')
                  have hwne : row.want_ns ≠ .Nothing := by
                    cases hwn : row.want_ns with
                    | Nothing => rw [hwn] at hbw; obtain rfl := Library.ok_inj hbw; simp at hcond
                    | Multicast | Unicast => intro h; cases h
                  exact ⟨row, hrg, hne0, hwne⟩
                · obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
                  have := Library.add_val hpl1; exact ih pl1 (by scalar_tac) (by scalar_tac) hr
            obtain ⟨row, hrg, h1, h2⟩ := hloop 8 0#usize (by decide) (by decide) hns
            rw [hget] at hrg; obtain rfl := Option.some.inj hrg; exact ⟨h1, h2⟩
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
        have hnotAll : ¬ (discovery.Link.ready_dad Effect.Places.placesMem s s.now = ok s.nd.own_len ∧
            discovery.Link.ready_ns Effect.Places.placesMem s s.now = ok 8#usize ∧
            discovery.Link.ready_rs Effect.Places.placesMem s s.now = ok false) := by
          intro ⟨_, h2, _⟩
          have := Library.ok_inj (hns.symm.trans h2); subst this; scalar_tac
        have hdadEq : dadReadyCount { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now =
            dadReadyCount s s.now := rfl
        have hrsEq : rsReadyCount { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now =
            rsReadyCount s s.now := rfl
        have harpEq : arpWantedCount { s with nd := { s.nd with cache := ab (ib newRow) }, due := due1 } s.now =
            arpWantedCount s s.now := rfl
        refine ⟨hinv', hex', rfl, htp, Or.inr (Or.inl ⟨hz, hbd, ?_, hnotAll⟩)⟩
        unfold sendOwnPot; rw [hdadEq, hrsEq, harpEq, htp, ← hnsDrop]; dsimp only [newRow]; omega
      · rw [ite_eq_right hnl] at hwnr
        obtain ⟨brs, hbrs, hwnr⟩ := Library.bind_ok_inv hwnr
        cases brs with
        | true =>
          simp only [↓reduceIte] at hwnr
          obtain ⟨⟨s3, o3⟩, hers, hwnr⟩ := Library.bind_ok_inv hwnr
          simp only [Std.uncurry_apply_pair] at hwnr
          obtain ⟨hwrote, hrest⟩ := Prod.mk.inj (Library.ok_inj hwnr)
          obtain ⟨hs2, hout1⟩ := Prod.mk.inj hrest
          subst wrote; subst s2; subst out1
          simp only [↓reduceIte] at hnat
          obtain ⟨hs3, ho3⟩ := Library.ok_pair_inj hnat
          subst s3; subst o3
          have hbd := (places_emit_work_nd_ready s ms out hz hout).run_le hrun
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
          obtain ⟨hl', _⟩ := Library.ok_pair_inj hers; subst l'
          have hsol1v := Library.add_val hsol1
          have hsolne : sol1 ≠ 0#u8 := fun hz' => by subst hz'; scalar_tac
          have hrs0 : rsReadyCount { s with nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now = 0 := by
            unfold rsReadyCount; dsimp only
            have h4000 : 0 < nd.RTR_SOLICITATION_INTERVAL_MS.val := by
              unfold nd.RTR_SOLICITATION_INTERVAL_MS; decide
            simp [hsolne, Nat.not_le.mpr h4000]
          have hnotAll : ¬ (discovery.Link.ready_dad Effect.Places.placesMem s s.now = ok s.nd.own_len ∧
              discovery.Link.ready_ns Effect.Places.placesMem s s.now = ok 8#usize ∧
              discovery.Link.ready_rs Effect.Places.placesMem s s.now = ok false) := by
            intro ⟨_, _, h3⟩
            have := Library.ok_inj (hbrs.symm.trans h3); cases this
          have hdadEq : dadReadyCount { s with nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now =
              dadReadyCount s s.now := rfl
          have hnsEq : nsPendingCount { s with nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now =
              nsPendingCount s s.now := by unfold nsPendingCount slotNsPending slotElapsed; rfl
          have harpEq : arpWantedCount { s with nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now =
              arpWantedCount s s.now := rfl
          have htpEq : timerPot { s with nd := { s.nd with solicitations := sol1, solicit_at := sa1, last_rs := When.At s.now }, due := due1 } s.now =
              timerPot s s.now := by unfold timerPot cacheTimerPot cacheNonzero slotTimerPot slotElapsed; rfl
          refine ⟨{ hinv with device_mtu_min := hinv.device_mtu_min },
            ⟨hex.reachable_pos, hex.cache_nodup⟩, rfl, htpEq, Or.inr (Or.inl ⟨hz, hbd, ?_, hnotAll⟩)⟩
          unfold sendOwnPot; rw [hdadEq, hnsEq, harpEq, htpEq, hrs1, hrs0]; dsimp only; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hwnr
          obtain ⟨hwrote, hrest⟩ := Prod.mk.inj (Library.ok_inj hwnr)
          obtain ⟨hs2, hout1⟩ := Prod.mk.inj hrest
          subst wrote; subst s2; subst out1
          simp only [Bool.false_eq_true, ↓reduceIte] at hnat
          have hdeq : dad = s.nd.own_len := UScalar.eq_of_val_eq (by have := places_ready_dad_le hdad; scalar_tac)
          have hnseq : ns = 8#usize := UScalar.eq_of_val_eq (by have := places_ready_ns_le hns; scalar_tac)
          have hnoNd : ∀ s1, s1 = LinkEffect.advancedLink s ms →
              discovery.Link.ready_dad Effect.Places.placesMem s1 s1.now = ok s1.nd.own_len ∧
              discovery.Link.ready_ns Effect.Places.placesMem s1 s1.now = ok 8#usize ∧
              discovery.Link.ready_rs Effect.Places.placesMem s1 s1.now = ok false := by
            intro s1 hs1; rw [hs1, hadvId]; exact ⟨hdeq ▸ hdad, hnseq ▸ hns, hbrs⟩
          have hbd := (places_emit_work_arp_only s ms out hz hout hnoNd).run_le hrun
          unfold Link.write_request at hnat
          obtain ⟨at_, hat_, hnat⟩ := Library.bind_ok_inv hnat
          obtain ⟨nlen, hnlen, hnat⟩ := Library.bind_ok_inv hnat
          rw [Effect.Interface.places_neighbours_len_eq] at hnlen; obtain rfl := Library.ok_inj hnlen
          by_cases ha8 : at_ = 8#usize
          · rw [ite_eq_left ha8] at hnat
            obtain ⟨hl', ho'⟩ := Library.ok_pair_inj hnat; subst l'; subst out'
            refine ⟨hinv, hex, rfl, rfl, Or.inr (Or.inr ⟨hz, hbd, hdeq ▸ hdad, hnseq ▸ hns, hbrs, fun hw => ?_⟩)⟩
            obtain ⟨w, hw, hwlt⟩ := hw
            have := Library.ok_inj (hat_.symm.trans hw); subst this; subst ha8; scalar_tac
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
            obtain ⟨hl', _⟩ := Library.ok_pair_inj hnat; subst l'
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
              ⟨hex.reachable_pos, hex.cache_nodup⟩, rfl, htpEq,
              Or.inr (Or.inr ⟨hz, hbd, hdeq ▸ hdad, hnseq ▸ hns, hbrs, fun _ => ?_⟩)⟩
            have hwR : s.addresses_len ≠ 0#usize ∧ (n1.kept = .Wanted ∨ n1.kept = .Unresolved) ∧
                n1.want = .Yes ∧ n1.sent < ARP_ATTEMPTS ∧
                (match n1.asked with | .Never => true | .At a => a.val ≤ s.now.val ∧ RETRY_MS.val ≤ s.now.val - a.val) := by
              unfold Link.wanted at hat_
              obtain ⟨cnt, hcnt, hat_⟩ := Library.bind_ok_inv hat_
              rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt
              by_cases hal0 : s.addresses_len = 0#usize
              · rw [ite_eq_left hal0] at hat_; exact absurd (Library.ok_inj hat_).symm ha8
              · rw [ite_eq_right hal0] at hat_
                have hloop : ∀ (k : Nat) (p : Usize), 8 - p.val = k → p.val ≤ 8 →
                    Link.wanted_loop Effect.Places.placesMem s.neighbours s.now 8#usize p = ok at_ →
                    ∃ row, s.neighbours.val[at_.val]? = some row ∧ (row.kept = .Wanted ∨ row.kept = .Unresolved) ∧
                      row.want = .Yes ∧ row.sent < ARP_ATTEMPTS ∧
                      (match row.asked with | .Never => true | .At a => a.val ≤ s.now.val ∧ RETRY_MS.val ≤ s.now.val - a.val) := by
                  intro k; induction k with
                  | zero =>
                    intro p hk hle hr; rw [Link.wanted_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
                    exact absurd (Library.ok_inj hr).symm ha8
                  | succ k ih =>
                    intro p hk hle hr; rw [Link.wanted_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
                    obtain ⟨rs, hrs, hr⟩ := Library.bind_ok_inv hr
                    obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
                    obtain ⟨bp, hbp, hr⟩ := Library.bind_ok_inv hr
                    obtain ⟨bw, hbw, hr⟩ := Library.bind_ok_inv hr
                    obtain ⟨bs, hbs, hr⟩ := Library.bind_ok_inv hr
                    split at hr
                    · rename_i hcond
                      obtain rfl := Library.ok_inj hr
                      have ⟨_, hrg⟩ := places_array_read_inv hrs hrow
                      have hpk : row.kept = .Wanted ∨ row.kept = .Unresolved := by
                        unfold pending at hbp; cases hk' : row.kept <;> rw [hk'] at hbp <;>
                          (obtain rfl := Library.ok_inj hbp; first | exact Or.inl rfl | exact Or.inr rfl | simp at hcond)
                      have hwy : row.want = .Yes := by
                        cases hwt : row.want with
                        | Yes => rfl
                        | No => rw [hwt] at hbw; obtain rfl := Library.ok_inj hbw; simp at hcond
                      have hsnt : row.sent < ARP_ATTEMPTS := by simp at hcond; exact hcond.2.2.1
                      have hsp : match row.asked with | .Never => true | .At a => a.val ≤ s.now.val ∧ RETRY_MS.val ≤ s.now.val - a.val := by
                        have hbst : bs = true := by simp at hcond; exact hcond.2.2.2
                        rw [hbst] at hbs; unfold spaced when_elapsed at hbs
                        cases ha : row.asked with
                        | Never => rfl
                        | At a =>
                          rw [ha] at hbs
                          exact of_decide_eq_true ((elapsed_iff s.now a RETRY_MS true).mp hbs).symm
                      exact ⟨row, hrg, hpk, hwy, hsnt, hsp⟩
                    · obtain ⟨p1, hp1, hr⟩ := Library.bind_ok_inv hr
                      have := Library.add_val hp1; exact ih p1 (by scalar_tac) (by scalar_tac) hr
                obtain ⟨row, hrg, h1, h2, h3, h4⟩ := hloop 8 0#usize (by decide) (by decide) hat_
                rw [hget] at hrg; obtain rfl := Option.some.inj hrg; exact ⟨hal0, h1, h2, h3, h4⟩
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
  · rw [ite_eq_right hz] at hnat
    have hbd := (places_emit_work_owed s ms out hinv hz hout).run_le hrun
    obtain ⟨⟨owed, s2⟩, hpop, hnat⟩ := Library.bind_ok_inv hnat
    simp only [Std.uncurry_apply_pair] at hnat
    obtain ⟨hs2inv, hdec, hnow2, hnd2, hnb2, hal2, _⟩ := places_pop_owed_step hinv hpop
    have hs'eq : l' = s2 := by
      cases owed with
      | Arp _ =>
        obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
        exact (Library.ok_pair_inj hnat).1.symm
      | Nd _ =>
        obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
        obtain ⟨⟨_, _⟩, _, hnat⟩ := Library.bind_ok_inv hnat
        simp only [Std.uncurry_apply_pair] at hnat
        obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
        exact (Library.ok_pair_inj hnat).1.symm
    subst l'
    have htp2 : timerPot s2 s.now = timerPot s s.now := by
      unfold timerPot cacheTimerPot cacheNonzero slotTimerPot slotElapsed; rw [hnd2]
    refine ⟨hs2inv, places_extra_of_nd_eq hex hnd2, hnow2, htp2, Or.inl ⟨hz, hbd, ?_⟩⟩
    unfold sendOwnPot dadReadyCount nsPendingCount slotNsPending slotElapsed rsReadyCount arpWantedCount
    rw [hnd2, hnb2, hal2, htp2]; omega

end RouterProofs.Top
