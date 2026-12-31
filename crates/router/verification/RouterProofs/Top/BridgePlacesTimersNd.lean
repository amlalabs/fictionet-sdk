import RouterProofs.Top.BridgePlacesTimersBase
import RouterProofs.Top.GluePlacesNdWork
import FictionetLayerLinkCounted.discovery_Link_fail_resolution6
import FictionetLayerLinkCounted.discovery_Link_finish_apply6
import FictionetLayerLinkCounted.discovery_Link_apply6
import FictionetLayerLinkCounted.discovery_Link_unsendable6
import FictionetLayerLinkCounted.discovery_Link_neighbour_timer

/-! # Router `RouterLink` IPv6 neighbour timer amortized work steps

Proves amortized step bounds, invariant preservation, notice-supply
monotonicity, and send-own monotonicity for `pass_router`, `fail_resolution6`,
`finish_apply6`, `unsendable6`, present-slot `apply6`, and `neighbour_timer`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem queue_up_false_eq {s s1 : PLink} {item : OwedUp} {lim : Usize}
    (h : Link.queue_up Effect.Places.placesMem s item lim = ok (false, s1)) : s1 = s := by
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s item lim false s1).mp h with
  | full => rfl

private theorem queue_up_true_fields {s s1 : PLink} {item : OwedUp} {lim : Usize}
    (h : Link.queue_up Effect.Places.placesMem s item lim = ok (true, s1)) :
    s1.owed_up_len.val = s.owed_up_len.val + 1 ∧ s1.nd = s.nd ∧
    s1.neighbours = s.neighbours ∧ s1.owed_len = s.owed_len ∧
    s1.now = s.now ∧ s1.addresses_len = s.addresses_len := by
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s item lim true s1).mp h with
  | queued _ _ _ _ _ hc => exact ⟨by dsimp only; exact hc, rfl, rfl, rfl, rfl, rfl⟩

private theorem places_pass_router_empty_step {s s' : PLink} {router : U128} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hrouter : router ≠ 0#u128)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.pass_router
      Effect.Places.placesMem s router).run = ok (s', c)) :
    c ≤ 12 ∧ s' = s := by
  have hloop : ∀ (k : Nat) (at_ : Usize), 2 - at_.val = k → at_.val ≤ 2 →
      ∀ r cr, (fictionet_layer_link.Counted.discovery.Link.router_place_loop router
        s.nd.routers.to_slice at_).run = ok (r, cr) → r = 2#usize ∧ cr ≤ k := by
    intro k
    induction k with
    | zero =>
      intro at_ hk hle r cr hr
      rw [fictionet_layer_link.Counted.discovery.Link.router_place_loop] at hr
      have hlen2 : Slice.len s.nd.routers.to_slice = 2#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.routers.property])
      rw [hlen2, ite_eq_right (by scalar_tac)] at hr
      obtain ⟨rfl, rfl⟩ := _root_.Counted.run_pure_value_ok hr
      exact ⟨rfl, Nat.le_refl _⟩
    | succ k ih =>
      intro at_ hk hle r cr hr
      rw [fictionet_layer_link.Counted.discovery.Link.router_place_loop] at hr
      have hlen2 : Slice.len s.nd.routers.to_slice = 2#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.routers.property])
      rw [hlen2, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨_, c0, c1, h0, hr, he0⟩ := _root_.Counted.run_bind_inv_explicit hr
      have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
      obtain ⟨rt, c2, c3, h2, hr, he2⟩ := _root_.Counted.run_bind_inv_explicit hr
      have hc2 : c2 = 0 := by have := (Bounded.lift _).run_le h2; omega
      have hrt0 : rt.address = 0#u128 := by
        have hread := _root_.Counted.run_lift_ok h2
        have ⟨_, hget⟩ := places_array_read_inv (LinkLayerState.array_as_ref_eq s.nd.routers) hread
        have he := hinv.routers_empty at_.val (by omega)
        rw [hget] at he; exact Option.some.inj he
      rw [hrt0, ite_eq_right hrouter.symm] at hr
      obtain ⟨at1, c4, c5, h4, hr, he4⟩ := _root_.Counted.run_bind_inv_explicit hr
      have hc4 : c4 = 0 := by have := (Bounded.lift _).run_le h4; omega
      have ha1 := Library.add_val (_root_.Counted.run_lift_ok h4)
      obtain ⟨rfl, hc5⟩ := ih at1 (by scalar_tac) (by scalar_tac) r c5 hr
      exact ⟨rfl, by omega⟩
  unfold fictionet_layer_link.Counted.discovery.Link.pass_router at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨cnt, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc2 := (Work.Interface.places_routers_len_work s.nd).run_le h2
  have hcnt : cnt = 2#usize := Library.ok_inj
    (((fictionet_layer_link.Counted.nd.Nd.routers_len.erase Effect.Places.placesMem s.nd cnt).mpr
      ⟨c2, h2⟩).symm.trans (Effect.Interface.places_routers_len_eq s.nd))
  subst cnt
  obtain ⟨pl, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
  unfold fictionet_layer_link.Counted.discovery.Link.router_place at h4
  obtain ⟨_, d0, d1, hd0, h4, hde0⟩ := _root_.Counted.run_bind_inv_explicit h4; have hd0' : d0 ≤ 1 := Bounded.tick.run_le hd0
  obtain ⟨rs, d2, d3, hd2, h4, hde2⟩ := _root_.Counted.run_bind_inv_explicit h4; have hd2' : d2 ≤ 1 := (Bounded.storage _).run_le hd2
  have hrs : rs = s.nd.routers.to_slice := by
    have hs := _root_.Counted.run_storage_ok hd2
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok rs at hs
    rw [LinkLayerState.array_as_ref_eq] at hs; exact (Library.ok_inj hs).symm
  subst rs
  obtain ⟨rfl, hd3⟩ := hloop 2 0#usize rfl (by scalar_tac) pl d3 h4
  simp only [le_refl, decide_true, Bool.or_true, ↓reduceIte] at hrun
  obtain ⟨hs', hc5⟩ := _root_.Counted.run_pure_value_ok hrun
  exact ⟨by omega, hs'⟩

private theorem places_fail_resolution6_step {s s' : PLink} {t : U64} {place : Usize}
    {n : nd.Neighbour6} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s) (hplt : place.val < 8)
    (hget : s.nd.cache.val[place.val]? = some n) (hne : n.address ≠ 0#u128) (hnf : ¬ n.failed)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.fail_resolution6
      Effect.Places.placesMem s t n.address).run = ok (s', c)) :
    (c ≤ 24 ∧ s' = s) ∨
    (c ≤ 320 ∧ Effect.Interface.PlacesLinkInv s' ∧ PlacesPollWorkExtra s' ∧
      owedSupply s' ≤ owedSupply s ∧
      cacheNonzero s' = cacheNonzero s ∧
      cacheTimerPot s' t + slotTimerPot s t n = cacheTimerPot s t + 1 ∧
      (∀ m, s'.nd.cache.val[place.val]? = some m → m.address ≠ 0#u128) ∧
      SendOwnMono t s s') := by
  unfold fictionet_layer_link.Counted.discovery.Link.fail_resolution6 at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨at_, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc2 := (places_nd_place_work s.nd n.address).run_le h2
  have hat_eq : at_ = place := Library.ok_inj
    (((fictionet_layer_link.Counted.nd.Nd.place.erase Effect.Places.placesMem s.nd n.address at_).mpr
      ⟨c2, h2⟩).symm.trans (places_timers_nd_place_spec s hex hplt hget hne))
  subst at_
  obtain ⟨cap, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc4 := (Work.Interface.places_up_capacity_work s).run_le h4
  have hcap : cap = 32#usize := Library.ok_inj
    (((fictionet_layer_link.Counted.Link.up_capacity.erase Effect.Places.placesMem s cap).mpr
      ⟨c4, h4⟩).symm.trans (Effect.Interface.places_up_capacity_eq s))
  subst cap
  obtain ⟨⟨qb, s1⟩, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun; dsimp only at hrun
  have hc6 := (Work.Interface.places_queue_up_work s (.Unreachable n.address) 32#usize).run_le h6
  have hqnat := (fictionet_layer_link.Counted.Link.queue_up.erase Effect.Places.placesMem s
    (.Unreachable n.address) 32#usize (qb, s1)).mpr ⟨c6, h6⟩
  cases qb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨hs', hc7⟩ := _root_.Counted.run_pure_value_ok hrun
    exact Or.inl ⟨by omega, hs'.trans (queue_up_false_eq hqnat)⟩
  | true =>
    right; simp only [↓reduceIte] at hrun
    have hqinv : Effect.Interface.PlacesLinkInv s1 :=
      Effect.Interface.places_queue_up_inv hinv (by scalar_tac) hqnat
    have hqfields := queue_up_true_fields hqnat
    obtain ⟨s2, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
    obtain ⟨hc8, hs2inv, hs2owed, hs2now, hs2nd, hs2nb, hs2al, hs2up⟩ :=
      places_drop_owed_na_to_step hqinv h8
    obtain ⟨cl, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc10 : c10 ≤ 2 := by
      have hb : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem s2.nd) 2 := by
        unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
      exact hb.run_le h10
    have hcl : cl = 8#usize := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem s2.nd cl).mpr
        ⟨c10, h10⟩).symm.trans (Effect.Interface.places_cache_len_eq s2.nd))
    subst cl
    have hlt8 : place < 8#usize := by scalar_tac
    obtain ⟨s3, c12, c13, h12, hrun, he12⟩ := _root_.Counted.run_bind_inv_explicit hrun
    rw [ite_eq_left hlt8] at h12
    obtain ⟨_, d0, d1, hd0, h12, hde0⟩ := _root_.Counted.run_bind_inv_explicit h12
    have hd0' : d0 = 0 := by have := (Bounded.lift _).run_le hd0; omega
    obtain ⟨dl, d2, d3, hd2, h12, hde2⟩ := _root_.Counted.run_bind_inv_explicit h12
    have hd2' : d2 ≤ 2 := by
      have hc : fictionet_layer_link.Counted.discovery.active_at.cost ≤ 2 := by cost_norm; omega
      exact ((fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hc).run_le hd2
    obtain ⟨⟨cs, ab⟩, d4, d5, hd4, h12, hde4⟩ := _root_.Counted.run_bind_inv_explicit h12; dsimp only at h12
    have hd4' : d4 ≤ 1 := (Bounded.storage _).run_le hd4
    obtain ⟨⟨fn, ib⟩, d6, d7, hd6, h12, hde6⟩ := _root_.Counted.run_bind_inv_explicit h12; dsimp only at h12
    have hd6' : d6 = 0 := by have := (Bounded.lift _).run_le hd6; omega
    have hd7' : d7 ≤ 3 := by
      have hc : fictionet_layer_link.Counted.Link.schedule.cost ≤ 3 := by cost_norm; omega
      exact ((fictionet_layer_link.Counted.Link.schedule.bounded _ _ _).mono hc).run_le h12
    have hsch := (fictionet_layer_link.Counted.Link.schedule.erase Effect.Places.placesMem _ dl s3).mpr ⟨d7, h12⟩
    have hs3eq : s3 = { s2 with
        nd := { s2.nd with cache := ab (ib { fn with deadline := dl, failed := true }) },
        due := s3.due } := by
      unfold Link.schedule at hsch; split at hsch <;> (obtain rfl := Library.ok_inj hsch; rfl)
    obtain ⟨_, hfnget, hfnset⟩ := places_array_index_mut_inv (_root_.Counted.run_storage_ok hd4)
      (_root_.Counted.run_lift_ok hd6)
    have hfnEq : fn = n := by
      rw [hs2nd, hqfields.2.1, hget] at hfnget; exact Option.some.inj hfnget.symm
    have hcg : ∀ j < 8, (ab (ib { fn with deadline := dl, failed := true })).val[j]? =
        if j = place.val then some { n with deadline := dl, failed := true } else s.nd.cache.val[j]? := by
      intro j hj; rw [hfnset, hfnEq, hs2nd, hqfields.2.1]
      by_cases hjeq : j = place.val
      · subst hjeq; rw [List.getElem?_set_self (by rw [s.nd.cache.property]; exact hplt), ite_eq_left rfl]
      · rw [List.getElem?_set_ne (Ne.symm hjeq), ite_eq_right hjeq]
    have hs3inv : Effect.Interface.PlacesLinkInv s3 := by
      rw [hs3eq]; exact { hs2inv with device_mtu_min := hs2inv.device_mtu_min }
    have hs3ex : PlacesPollWorkExtra s3 := by
      rw [hs3eq]
      exact {
        reachable_pos := by dsimp only; rw [hs2nd, hqfields.2.1]; exact hex.reachable_pos
        cache_nodup := by
          intro i j hi hj hdiff a b ha hb ha0
          rw [hcg i hi] at ha; rw [hcg j hj] at hb
          by_cases hi' : i = place.val <;> by_cases hj' : j = place.val
          · exact absurd (hi'.trans hj'.symm) hdiff
          · simp [hi'] at ha; simp [hj'] at hb; subst ha
            exact hex.cache_nodup place.val j hplt hj (by omega) n b hget hb hne
          · simp [hi'] at ha; simp [hj'] at hb; subst hb
            exact hex.cache_nodup i place.val hi hplt (by omega) a n ha hget ha0
          · simp [hi'] at ha; simp [hj'] at hb
            exact hex.cache_nodup i j hi hj hdiff a b ha hb ha0 }
    obtain ⟨hc13, hs'⟩ := places_pass_router_empty_step hs3inv hne hrun; subst s'
    have huf : unfailedCacheCount s3 + 1 = unfailedCacheCount s := by
      unfold unfailedCacheCount; rw [hs3eq]; dsimp only
      have h := sumFin_update_eq
        (fun j => Option.elim (s.nd.cache.val[j]?) 0 (fun x => if x.address ≠ 0#u128 ∧ ¬ x.failed then 1 else 0))
        (fun j => Option.elim ((ab (ib { fn with deadline := dl, failed := true })).val[j]?) 0
          (fun x => if x.address ≠ 0#u128 ∧ ¬ x.failed then 1 else 0))
        place.val 8 hplt (fun j hj hdiff => by rw [hcg j hj, ite_eq_right hdiff])
      rw [hget, hcg place.val hplt, ite_eq_left rfl] at h
      simp only [Option.elim_some] at h
      rw [ite_eq_left ⟨hne, hnf⟩, ite_eq_right (fun hc => hc.2 trivial), Nat.add_zero] at h
      exact h
    have hnz : cacheNonzero s3 = cacheNonzero s := by
      unfold cacheNonzero; rw [hs3eq]; dsimp only
      refine sumFin_congr 8 fun j hj => ?_; rw [hcg j hj]
      by_cases hjeq : j = place.val
      · subst hjeq; simp [hget]
      · simp [hjeq]
    have htp : cacheTimerPot s3 t + slotTimerPot s t n = cacheTimerPot s t + 1 := by
      unfold cacheTimerPot; rw [hs3eq]; dsimp only
      have h := sumFin_update_eq
        (fun j => Option.elim (s.nd.cache.val[j]?) 0 (slotTimerPot s t))
        (fun j => Option.elim ((ab (ib { fn with deadline := dl, failed := true })).val[j]?) 0
          (slotTimerPot s t))
        place.val 8 hplt (fun j hj hdiff => by rw [hcg j hj, ite_eq_right hdiff])
      rw [hget, hcg place.val hplt, ite_eq_left rfl] at h
      simp only [Option.elim_some] at h
      have h1 : slotTimerPot s t { n with deadline := dl, failed := true } = 1 := by
        unfold slotTimerPot; simp [hne]
      have hcongr : ∀ j < 8, Option.elim ((ab (ib { fn with deadline := dl, failed := true })).val[j]?) 0
          (slotTimerPot { s2 with nd := { s2.nd with cache := ab (ib { fn with deadline := dl, failed := true }) }, due := s3.due } t) =
          Option.elim ((ab (ib { fn with deadline := dl, failed := true })).val[j]?) 0 (slotTimerPot s t) := by
        intro j _; congr 1; funext x; unfold slotTimerPot slotElapsed; dsimp only; rw [hs2nd, hqfields.2.1]
      rw [sumFin_congr 8 hcongr]; rw [h1] at h; exact h
    have hns : nsPendingCount s3 t ≤ nsPendingCount s t := by
      unfold nsPendingCount; rw [hs3eq]; dsimp only
      refine sumFin_mono 8 fun j hj => ?_; rw [hcg j hj]
      by_cases hjeq : j = place.val
      · subst hjeq; rw [ite_eq_left rfl, hget]
        unfold slotNsPending slotElapsed; rw [hs2nd, hqfields.2.1]
        simp only [Option.elim_some, hne, ↓reduceIte]; cases n.want_ns <;> simp
      · rw [ite_eq_right hjeq]; unfold slotNsPending slotElapsed; rw [hs2nd, hqfields.2.1]
    have hsup : owedSupply s3 ≤ owedSupply s := by
      unfold owedSupply
      have hto : tentativeOwnCount s3 = tentativeOwnCount s := by
        unfold tentativeOwnCount; rw [hs3eq]; dsimp only; rw [hs2nd, hqfields.2.1]
      have hpa : pendingArpCount s3 = pendingArpCount s := by
        unfold pendingArpCount; rw [hs3eq]; dsimp only; rw [hs2nb, hqfields.2.2.1]
      have hup3 : s3.owed_up_len.val = s.owed_up_len.val + 1 := by
        rw [hs3eq]; dsimp only; rw [hs2up, hqfields.1]
      omega
    have hmnz : ∀ m, s3.nd.cache.val[place.val]? = some m → m.address ≠ 0#u128 := by
      intro m hm; rw [hs3eq] at hm; dsimp only at hm
      rw [hcg place.val hplt, ite_eq_left rfl] at hm
      obtain rfl := Option.some.inj hm.symm; exact hne
    refine ⟨by omega, hs3inv, hs3ex, hsup, hnz, htp, hmnz,
      ⟨by rw [hs3eq]; exact hs2now.trans hqfields.2.2.2.2.1,
       by rw [hs3eq]; dsimp only; rw [hs2nd, hqfields.2.1],
       by rw [hs3eq]; dsimp only; rw [hs2nd, hqfields.2.1],
       by rw [hs3eq]; exact hs2owed.trans (by rw [hqfields.2.2.2.1]),
       by unfold dadReadyCount; rw [hs3eq]; dsimp only; rw [hs2nd, hqfields.2.1], hns,
       by unfold rsReadyCount; rw [hs3eq]; dsimp only; rw [hs2nd, hqfields.2.1],
       by unfold arpWantedCount; rw [hs3eq]; dsimp only; rw [hs2al, hqfields.2.2.2.2.2, hs2nb, hqfields.2.2.1]⟩⟩

private theorem places_finish_apply6_step {s s' : PLink} {t : U64} {at_ : Usize}
    {old row : nd.Neighbour6} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s) (hat : at_.val < 8)
    (hget : s.nd.cache.val[at_.val]? = some old) (hne : old.address ≠ 0#u128) (hnf : ¬ old.failed)
    (haddr : row.address = old.address) (hrnf : row.failed = false)
    (holdNs : slotNsPending s t old = 1) (hnewPot : slotTimerPot s t row = 0)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.finish_apply6
      Effect.Places.placesMem s t at_ row).run = ok (s', c)) :
    c ≤ 345 ∧ Effect.Interface.PlacesLinkInv s' ∧ PlacesPollWorkExtra s' ∧
    owedSupply s' ≤ owedSupply s ∧
    cacheNonzero s' = cacheNonzero s ∧
    cacheTimerPot s' t + slotTimerPot s t old = cacheTimerPot s t ∧
    (∀ m, s'.nd.cache.val[at_.val]? = some m → m.address ≠ 0#u128) ∧
    SendOwnMono t s s' := by
  have hnsDue : ∀ l : PLink, ∀ r, Bounded (fictionet_layer_link.Counted.discovery.Link.ns_due
      Effect.Places.placesMem l r) 32 := fun l r => by
    have hown : ∀ rows, nd.Nd.owned Effect.Places.placesMem l.nd = ok rows → (Slice.len rows).val ≤ 8 :=
      fun rows h => (Work.Interface.places_owned_success_bounds l.nd rows h).2
    have hns := fictionet_layer_link.Counted.discovery.Link.ns_due.work (O := 8)
      Effect.Places.placesMem l r hown
    have hc : 4 + 2 * fictionet_layer_link.Counted.nd.Nd.owned.cost + 2 * 8 +
        fictionet_layer_link.Counted.discovery.unsendable_wait.cost +
        fictionet_layer_link.Counted.discovery.unsendable_base.cost +
        fictionet_layer_link.Counted.discovery.Link.ns_ready_at.cost +
        fictionet_layer_link.Counted.discovery.active_at.cost ≤ 32 := by cost_norm; omega
    exact hns.mono hc
  unfold fictionet_layer_link.Counted.discovery.Link.finish_apply6 at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨⟨cs, ab⟩, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun; dsimp only at hrun
  have hc2 : c2 ≤ 1 := (Bounded.storage _).run_le h2
  obtain ⟨cs1, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc4 : c4 = 0 := by have := (Bounded.lift _).run_le h4; omega
  obtain ⟨s1, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc6 : c6 ≤ 3 := by
    have hc : fictionet_layer_link.Counted.Link.schedule.cost ≤ 3 := by cost_norm; omega
    exact ((fictionet_layer_link.Counted.Link.schedule.bounded _ _ _).mono hc).run_le h6
  obtain ⟨⟨wns, b⟩, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun; dsimp only at hrun
  have hc8 : c8 = 0 := by cases hw : row.want_ns <;> (rw [hw] at h8; exact (_root_.Counted.run_pure_value_ok h8).2)
  obtain ⟨s2, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc10 : c10 ≤ 35 := by
    cases b with
    | true => simp only [↓reduceIte] at h10; have := (_root_.Counted.run_pure_value_ok h10).2; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h10
      obtain ⟨_, e0, e1, he0', he1, hee⟩ := _root_.Counted.run_bind_inv_explicit h10
      have hhe0 := (hnsDue s1 _).run_le he0'
      have hhe1 : e1 ≤ 3 := by
        have hc : fictionet_layer_link.Counted.Link.schedule.cost ≤ 3 := by cost_norm; omega
        exact ((fictionet_layer_link.Counted.Link.schedule.bounded _ _ _).mono hc).run_le he1
      omega
  obtain ⟨hlt, hval⟩ := places_array_update_inv (_root_.Counted.run_storage_ok h2) (_root_.Counted.run_lift_ok h4)
  have hcg : ∀ j < 8, (ab cs1).val[j]? =
      if j = at_.val then some row else s.nd.cache.val[j]? := by
    intro j hj; rw [hval]
    by_cases hjeq : j = at_.val
    · subst hjeq; rw [List.getElem?_set_self (by rw [s.nd.cache.property]; exact hlt)]; simp
    · rw [List.getElem?_set_ne (Ne.symm hjeq)]; simp [hjeq]
  have hs1eq : s1 = { s with nd := { s.nd with cache := ab cs1 }, due := s1.due } := by
    have hs := (fictionet_layer_link.Counted.Link.schedule.erase Effect.Places.placesMem _ _ s1).mpr ⟨c6, h6⟩
    unfold Link.schedule at hs; split at hs <;> (obtain rfl := Library.ok_inj hs; rfl)
  have hs2eq : s2 = { s with nd := { s.nd with cache := ab cs1 }, due := s2.due } := by
    cases b with
    | true =>
      simp only [↓reduceIte] at h10; obtain ⟨rfl, _⟩ := _root_.Counted.run_pure_value_ok h10; exact hs1eq
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h10
      obtain ⟨_, _, _, _, he1, _⟩ := _root_.Counted.run_bind_inv_explicit h10
      have hs := (fictionet_layer_link.Counted.Link.schedule.erase Effect.Places.placesMem _ _ s2).mpr ⟨_, he1⟩
      unfold Link.schedule at hs; split at hs <;> (obtain rfl := Library.ok_inj hs; rw [hs1eq])
  have hs2inv : Effect.Interface.PlacesLinkInv s2 := by
    rw [hs2eq]; exact { hinv with device_mtu_min := hinv.device_mtu_min }
  have hs2ex : PlacesPollWorkExtra s2 := by
    rw [hs2eq]
    exact {
      reachable_pos := hex.reachable_pos
      cache_nodup := by
        intro i j hi hj hdiff a b ha hb ha0
        rw [hcg i hi] at ha; rw [hcg j hj] at hb
        by_cases hi' : i = at_.val <;> by_cases hj' : j = at_.val
        · exact absurd (hi'.trans hj'.symm) hdiff
        · simp [hi'] at ha; simp [hj'] at hb; subst ha; rw [haddr]
          exact hex.cache_nodup at_.val j hat hj (by omega) old b hget hb hne
        · simp [hi'] at ha; simp [hj'] at hb; subst hb; rw [haddr]
          exact hex.cache_nodup i at_.val hi hat (by omega) a old ha hget ha0
        · simp [hi'] at ha; simp [hj'] at hb
          exact hex.cache_nodup i j hi hj hdiff a b ha hb ha0 }
  obtain ⟨hc11, hs'inv, hs'owed, hs'now, hs'nd, hs'nb, hs'al, hs'up⟩ :=
    places_resolve_owed_na_step hs2inv hrun
  have hs'ex : PlacesPollWorkExtra s' := places_extra_of_nd_eq hs2ex hs'nd
  have huf : unfailedCacheCount s' = unfailedCacheCount s := by
    unfold unfailedCacheCount; rw [hs'nd, hs2eq]; dsimp only
    refine sumFin_congr 8 fun j hj => ?_; rw [hcg j hj]
    by_cases hjeq : j = at_.val
    · subst hjeq; simp [hget, haddr, hnf, hrnf]
    · simp [hjeq]
  have hnz : cacheNonzero s' = cacheNonzero s := by
    unfold cacheNonzero; rw [hs'nd, hs2eq]; dsimp only
    refine sumFin_congr 8 fun j hj => ?_; rw [hcg j hj]
    by_cases hjeq : j = at_.val
    · subst hjeq; simp [hget, haddr]
    · simp [hjeq]
  have htp : cacheTimerPot s' t + slotTimerPot s t old = cacheTimerPot s t := by
    unfold cacheTimerPot; rw [hs'nd, hs2eq]; dsimp only
    have h := sumFin_update_eq
      (fun j => Option.elim (s.nd.cache.val[j]?) 0 (slotTimerPot s t))
      (fun j => Option.elim ((ab cs1).val[j]?) 0 (slotTimerPot s t))
      at_.val 8 hat (fun j hj hdiff => by rw [hcg j hj, ite_eq_right hdiff])
    rw [hget, hcg at_.val hat, ite_eq_left rfl] at h
    simp only [Option.elim_some] at h
    rw [hnewPot, Nat.add_zero] at h
    have hcongr : ∀ j < 8, Option.elim ((ab cs1).val[j]?) 0 (slotTimerPot s' t) =
        Option.elim ((ab cs1).val[j]?) 0 (slotTimerPot s t) := by
      intro j _; congr 1; funext x; unfold slotTimerPot slotElapsed; rw [hs'nd, hs2eq]
    rw [sumFin_congr 8 hcongr]; exact h
  have hns : nsPendingCount s' t ≤ nsPendingCount s t := by
    unfold nsPendingCount; rw [hs'nd, hs2eq]; dsimp only
    refine sumFin_mono 8 fun j hj => ?_; rw [hcg j hj]
    by_cases hjeq : j = at_.val
    · subst hjeq; rw [ite_eq_left rfl, hget]; simp only [Option.elim_some]
      have hle1 : slotNsPending s' t row ≤ 1 := by
        unfold slotNsPending; split <;> first | omega | (split <;> first | omega | (split <;> omega))
      omega
    · rw [ite_eq_right hjeq]; unfold slotNsPending slotElapsed; rw [hs'nd, hs2eq]
  have hsup : owedSupply s' ≤ owedSupply s := by
    unfold owedSupply
    have hto : tentativeOwnCount s' = tentativeOwnCount s := by unfold tentativeOwnCount; rw [hs'nd, hs2eq]
    have hpa : pendingArpCount s' = pendingArpCount s := by unfold pendingArpCount; rw [hs'nb, hs2eq]
    have hup' : s'.owed_up_len.val = s.owed_up_len.val := by rw [hs'up, hs2eq]
    omega
  have hmnz : ∀ m, s'.nd.cache.val[at_.val]? = some m → m.address ≠ 0#u128 := by
    intro m hm; rw [hs'nd, hs2eq] at hm; dsimp only at hm
    rw [hcg at_.val hat, ite_eq_left rfl] at hm
    obtain rfl := Option.some.inj hm.symm; rw [haddr]; exact hne
  refine ⟨by omega, hs'inv, hs'ex, hsup, hnz, htp, hmnz,
    ⟨by rw [hs'now, hs2eq], by rw [hs'nd, hs2eq], by rw [hs'nd, hs2eq],
     by rw [hs2eq] at hs'owed; exact hs'owed,
     by unfold dadReadyCount; rw [hs'nd, hs2eq], hns,
     by unfold rsReadyCount; rw [hs'nd, hs2eq],
     by unfold arpWantedCount; rw [hs'al, hs'nb, hs2eq]⟩⟩

theorem places_unsendable6_step {s s' : PLink} {t : U64} {place : Usize}
    {n : nd.Neighbour6} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s) (hplt : place.val < 8)
    (hget : s.nd.cache.val[place.val]? = some n)
    (hpre : n.address ≠ 0#u128 ∨ n.want_ns = .Nothing)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.unsendable6
      Effect.Places.placesMem s t place).run = ok (s', c)) :
    c + timerPot s' t ≤ timerPot s t + 42 ∧ Effect.Interface.PlacesLinkInv s' ∧
    PlacesPollWorkExtra s' ∧ owedSupply s' ≤ owedSupply s ∧ SendOwnMono t s s' := by
  have hown : ∀ rows, nd.Nd.owned Effect.Places.placesMem s.nd = ok rows → (Slice.len rows).val ≤ 8 :=
    fun rows h => (Work.Interface.places_owned_success_bounds s.nd rows h).2
  have has := (fictionet_layer_link.Counted.nd.Nd.assigned_source.work (N := 8)
    Effect.Places.placesMem s.nd hown).mono (by cost_norm; omega : _ ≤ 12)
  have hht := (fictionet_layer_link.Counted.nd.Nd.has_tentative.work (N := 8)
    Effect.Places.placesMem s.nd hown).mono (by cost_norm; omega : _ ≤ 12)
  have hnsr : Bounded (fictionet_layer_link.Counted.discovery.Link.ns_ready
      Effect.Places.placesMem s n.ns_spaced_from t) 4 := by
    have hc : fictionet_layer_link.Counted.discovery.Link.ns_ready.cost ≤ 4 := by cost_norm; omega
    exact (fictionet_layer_link.Counted.discovery.Link.ns_ready.bounded _ _ _ _).mono hc
  have hwait_b : Bounded (fictionet_layer_link.Counted.discovery.unsendable_wait s.nd.retrans_ms) 1 := by
    have hc : fictionet_layer_link.Counted.discovery.unsendable_wait.cost ≤ 1 := by cost_norm; omega
    exact (fictionet_layer_link.Counted.discovery.unsendable_wait.bounded _).mono hc
  have hbase_b : Bounded (fictionet_layer_link.Counted.discovery.unsendable_base n) 1 := by
    have hc : fictionet_layer_link.Counted.discovery.unsendable_base.cost ≤ 1 := by cost_norm; omega
    exact (fictionet_layer_link.Counted.discovery.unsendable_base.bounded _).mono hc
  have hel_b : ∀ base wait, Bounded (fictionet_layer_link.Counted.elapsed t base wait) 1 := fun base wait => by
    have hc : fictionet_layer_link.Counted.elapsed.cost ≤ 1 := by cost_norm; omega
    exact (fictionet_layer_link.Counted.elapsed.bounded _ _ _).mono hc
  unfold fictionet_layer_link.Counted.discovery.Link.unsendable6 at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun; have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨cs, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun; have hc2 : c2 ≤ 1 := (Bounded.storage _).run_le h2
  obtain ⟨n1, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun; have hc4 : c4 = 0 := by have := (Bounded.lift _).run_le h4; omega
  have hn1 : n1 = n := by
    have ⟨_, hg⟩ := places_array_read_inv (_root_.Counted.run_storage_ok h2) (_root_.Counted.run_lift_ok h4)
    rw [hget] at hg; exact Option.some.inj hg.symm
  subst n1
  obtain ⟨wait, cw, c5', hw, hrun, hew⟩ := _root_.Counted.run_bind_inv_explicit hrun; have hcw := hwait_b.run_le hw
  obtain ⟨b_tent, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun; have hc10 := hht.run_le h10
  obtain ⟨due, cdue, c11', hdue, hrun, hedue⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hcdue : cdue ≤ 6 := by
    cases b_tent with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdue
      have := hnsr.run_le hdue; omega
    | true =>
      simp only [↓reduceIte] at hdue
      obtain ⟨base, cb, cb', hb, hdue, heb⟩ := _root_.Counted.run_bind_inv_explicit hdue; have hcb := hbase_b.run_le hb
      obtain ⟨be, ce, ce', he, hdue, hee⟩ := _root_.Counted.run_bind_inv_explicit hdue; have hce := (hel_b base wait).run_le he
      obtain ⟨bn, cn, cn', hn_, hdue, hen⟩ := _root_.Counted.run_bind_inv_explicit hdue; have hcn := hnsr.run_le hn_
      have hcp := (_root_.Counted.run_pure_value_ok hdue).2
      omega
  obtain ⟨b, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc6 : c6 = 0 := by cases hw' : n.want_ns <;> (rw [hw'] at h6; exact (_root_.Counted.run_pure_value_ok h6).2)
  have hb_nothing : n.want_ns = .Nothing → b = true := by
    intro hw'; rw [hw'] at h6
    exact (_root_.Counted.run_pure_value_ok h6).1
  obtain ⟨src, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun; have hc8 := has.run_le h8
  split at hrun
  · rename_i hcond
    have hnb : b = false := by simp at hcond; exact hcond.1
    have hne : n.address ≠ 0#u128 := by
      rcases hpre with h | hw'
      · exact h
      · rw [hb_nothing hw'] at hnb; cases hnb
    obtain ⟨⟨b3, s1⟩, c14, c15, h14, hrun, he14⟩ := _root_.Counted.run_bind_inv_explicit hrun; dsimp only at hrun
    have hc14 : c14 ≤ 8 := by
      have hc : fictionet_layer_link.Counted.discovery.Link.no_source_place.cost ≤ 8 := by cost_norm; omega
      exact ((fictionet_layer_link.Counted.discovery.Link.no_source_place.bounded _ _ _).mono hc).run_le h14
    have hgup := (fictionet_layer_link.Counted.discovery.Link.no_source_place.erase
      Effect.Places.placesMem s n (b3, s1)).mpr ⟨c14, h14⟩
    unfold discovery.Link.no_source_place at hgup
    obtain ⟨bi, _, hgup⟩ := Library.bind_ok_inv hgup
    have hgu : (b3 = false ∧ s1 = s) ∨
        (b3 = true ∧ Effect.Interface.PlacesLinkInv s1 ∧
          s1.owed_up_len.val ≤ s.owed_up_len.val + (if n.address ≠ 0#u128 ∧ ¬ n.failed then 1 else 0) ∧
          s1.nd = s.nd ∧ s1.neighbours = s.neighbours ∧ s1.owed_len = s.owed_len ∧
          s1.now = s.now ∧ s1.addresses_len = s.addresses_len) := by
      split at hgup
      · rename_i hinc
        have hnf : ¬ n.failed := by simp at hinc; simp [hinc.2]
        obtain ⟨cap, hcap, hgup⟩ := Library.bind_ok_inv hgup
        rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
        have hqi := Effect.Interface.places_queue_up_inv hinv (by scalar_tac) hgup
        cases b3 with
        | false => exact Or.inl ⟨rfl, queue_up_false_eq hgup⟩
        | true =>
          obtain ⟨hc, hnd, hnb', how, hnow, hal⟩ := queue_up_true_fields hgup
          exact Or.inr ⟨rfl, hqi, by simp [hne, hnf]; omega, hnd, hnb', how, hnow, hal⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hgup
        exact Or.inr ⟨rfl, hinv, by omega, rfl, rfl, rfl, rfl, rfl⟩
    rcases hgu with ⟨hb3, hs1⟩ | ⟨hb3, hs1inv, hs1up, hs1nd, hs1nb, hs1ow, hs1now, hs1al⟩
    · rw [hb3, hs1] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨hs', hc15⟩ := _root_.Counted.run_pure_value_ok hrun; subst s'
      exact ⟨by omega, hinv, hex, Nat.le_refl _, SendOwnMono.refl t s⟩
    · rw [hb3] at hrun; simp only [↓reduceIte] at hrun
      have hget1 : s1.nd.cache.val[place.val]? = some n := by rw [hs1nd]; exact hget
      have hs1ex : PlacesPollWorkExtra s1 := places_extra_of_nd_eq hex hs1nd
      obtain ⟨hc15, hs'inv, hs'ex, hs'up, hs'ow, hs'now, hs'ret, hs'rch, hs'to, hs'pa, hs'uf, hs'tp, hs'nz, _, hs'mo⟩ :=
        places_forget6_step (t := t) hs1inv hs1ex hplt hget1 hrun
      rw [ite_eq_left hne] at hs'nz
      have htp1 : timerPot s1 t = timerPot s t := by
        unfold timerPot cacheTimerPot cacheNonzero slotTimerPot slotElapsed; rw [hs1nd]
      have hpot : c15 + timerPot s' t + 45 ≤ timerPot s t + 40 := by
        rw [← htp1]; unfold timerPot; omega
      have hsup : owedSupply s' ≤ owedSupply s := by
        unfold owedSupply; rw [hs'up, hs'to, hs'pa]
        have hto : tentativeOwnCount s1 = tentativeOwnCount s := by unfold tentativeOwnCount; rw [hs1nd]
        have hpa : pendingArpCount s1 = pendingArpCount s := by unfold pendingArpCount; rw [hs1nb]
        have huf : unfailedCacheCount s1 = unfailedCacheCount s := by unfold unfailedCacheCount; rw [hs1nd]
        omega
      have hmono1 : SendOwnMono t s s1 :=
        ⟨hs1now, by rw [hs1nd], by rw [hs1nd], by rw [hs1ow],
         by unfold dadReadyCount; rw [hs1nd],
         by unfold nsPendingCount slotNsPending slotElapsed; rw [hs1nd],
         by unfold rsReadyCount; rw [hs1nd],
         by unfold arpWantedCount; rw [hs1al, hs1nb]⟩
      exact ⟨by omega, hs'inv, hs'ex, hsup, hmono1.trans hs'mo⟩
  · obtain ⟨hs', hc13⟩ := _root_.Counted.run_pure_value_ok hrun; subst s'
    exact ⟨by omega, hinv, hex, Nat.le_refl _, SendOwnMono.refl t s⟩

private theorem places_apply6_present_step {s s' : PLink} {t : U64} {place : Usize}
    {n : nd.Neighbour6} {after1 : Option nd.Entry} {actions : nd.Actions} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s) (hplt : place.val < 8)
    (hget : s.nd.cache.val[place.val]? = some n) (hne : n.address ≠ 0#u128)
    (hkeep : actions.routers = .Keep)
    (hpre : ¬ n.failed ∧ n.want_ns = .Nothing ∧ slotElapsed s t n = true ∧
      (actions.queued = .Unreachable ∨ after1 = none ∨
        (∃ en, after1 = some en ∧ (en.reach = .Stale ∨ actions.solicit ≠ .Nothing))))
    (hrun : (fictionet_layer_link.Counted.discovery.Link.apply6
      Effect.Places.placesMem s t n.address after1 actions .No).run = ok (s', c)) :
    c + timerPot s' t ≤ timerPot s t + 30 ∧ Effect.Interface.PlacesLinkInv s' ∧
    PlacesPollWorkExtra s' ∧ owedSupply s' ≤ owedSupply s ∧
    (∀ m, s'.nd.cache.val[place.val]? = some m → m.address ≠ 0#u128 ∨ m.want_ns = .Nothing) ∧
    SendOwnMono t s s' := by
  unfold fictionet_layer_link.Counted.discovery.Link.apply6 at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  rw [hkeep] at hrun; dsimp only at hrun
  obtain ⟨b, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨hb, hc2⟩ := _root_.Counted.run_pure_value_ok h2; subst b
  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨s1, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨hs1, hc4⟩ := _root_.Counted.run_pure_value_ok h4; subst s1
  obtain ⟨b1, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc6 : c6 = 0 := by cases hq0 : actions.queued <;> (rw [hq0] at h6; exact (_root_.Counted.run_pure_value_ok h6).2)
  cases hq : actions.queued with
  | Unreachable =>
    rw [hq] at h6; obtain ⟨hb1, _⟩ := _root_.Counted.run_pure_value_ok h6; subst b1
    simp only [↓reduceIte] at hrun
    obtain ⟨hnf, hwns, hel, _⟩ := hpre
    have hpot2 : slotTimerPot s t n = 2 := by unfold slotTimerPot; simp [hne, hnf, hwns, hel]
    rcases places_fail_resolution6_step hinv hex hplt hget hne hnf hrun with
      ⟨hc7, hs'⟩ | ⟨hc7, hinv', hex', hsup, hnz, htp, hmnz, hmo⟩
    · subst s'; exact ⟨by omega, hinv, hex, Nat.le_refl _, fun m hm => by
        rw [hget] at hm; obtain rfl := Option.some.inj hm.symm; exact Or.inl hne, SendOwnMono.refl t s⟩
    · rw [hpot2] at htp
      refine ⟨?_, hinv', hex', hsup, fun m hm => Or.inl (hmnz m hm), hmo⟩
      unfold timerPot; omega
  | Keep | Send =>
    rw [hq] at h6; obtain ⟨hb1, _⟩ := _root_.Counted.run_pure_value_ok h6; subst b1
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨at_, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc8 := (places_nd_place_work s.nd n.address).run_le h8
    have hat_eq : at_ = place := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.place.erase Effect.Places.placesMem s.nd n.address at_).mpr
        ⟨c8, h8⟩).symm.trans (places_timers_nd_place_spec s hex hplt hget hne))
    subst at_
    cases after1 with
    | none =>
      dsimp only at hrun
      obtain ⟨cl, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc10 : c10 ≤ 2 := by
        have hb : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem s.nd) 2 := by
          unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
        exact hb.run_le h10
      have hcl : cl = 8#usize := Library.ok_inj
        (((fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem s.nd cl).mpr
          ⟨c10, h10⟩).symm.trans (Effect.Interface.places_cache_len_eq s.nd))
      subst cl
      rw [ite_eq_left (by scalar_tac)] at hrun
      obtain ⟨_, c12, c13, h12, hrun, he12⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc12 : c12 ≤ 1 := (Bounded.storage _).run_le h12
      obtain ⟨m, c14, c15, h14, hrun, he14⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc14 : c14 = 0 := by have := (Bounded.lift _).run_le h14; omega
      have hm_eq : m = n := by
        have ⟨_, hg⟩ := places_array_read_inv (_root_.Counted.run_storage_ok h12)
          (_root_.Counted.run_lift_ok h14)
        rw [hget] at hg; exact Option.some.inj hg.symm
      subst m
      rw [Bool.eq_false_iff.mpr hpre.1] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨hc15, hinv', hex', hs'up, _, _, _, _, hs'to, hs'pa, hs'uf, hs'tp, hs'nz, hmwn, hs'mo⟩ :=
        places_forget6_step (t := t) hinv hex hplt hget hrun
      have hpot2 : slotTimerPot s t n = 2 := by
        unfold slotTimerPot; simp [hne, hpre.1, hpre.2.1, hpre.2.2.1]
      have hsup : owedSupply s' ≤ owedSupply s := by unfold owedSupply; rw [hs'up, hs'to, hs'pa]; omega
      refine ⟨?_, hinv', hex', hsup, fun m hm => Or.inr (hmwn m hm), hs'mo⟩
      unfold timerPot; omega
    | some en =>
      dsimp only at hrun
      obtain ⟨hnf, hwns, hel, hgoal⟩ : ¬ n.failed ∧ n.want_ns = .Nothing ∧ slotElapsed s t n = true ∧
          (en.reach = .Stale ∨ actions.solicit ≠ .Nothing) := by
        obtain ⟨h1, h2, h3, h4⟩ := hpre
        rcases h4 with hbad | hbad | ⟨en', heq, hg⟩
        · rw [hq] at hbad; cases hbad
        · cases hbad
        · obtain rfl := Option.some.inj heq; exact ⟨h1, h2, h3, hg⟩
      obtain ⟨cl, c10, c11, h10, hrun, he10⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc10 : c10 ≤ 2 := by
        have hb : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem s.nd) 2 := by
          unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
        exact hb.run_le h10
      have hcl : cl = 8#usize := Library.ok_inj
        (((fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem s.nd cl).mpr
          ⟨c10, h10⟩).symm.trans (Effect.Interface.places_cache_len_eq s.nd))
      subst cl
      have hne8 : place ≠ 8#usize := fun h => by subst h; scalar_tac
      rw [ite_eq_right hne8] at hrun
      obtain ⟨cs, c12, c13, h12, hrun, he12⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc12 : c12 ≤ 1 := (Bounded.storage _).run_le h12
      obtain ⟨bef, c14, c15, h14, hrun, he14⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc14 : c14 = 0 := by have := (Bounded.lift _).run_le h14; omega
      have hbef : bef = n := by
        have ⟨_, hg⟩ := places_array_read_inv (_root_.Counted.run_storage_ok h12)
          (_root_.Counted.run_lift_ok h14)
        rw [hget] at hg; exact Option.some.inj hg.symm
      subst bef
      obtain ⟨b2, c16, c17, h16, hrun, he16⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc16 : c16 ≤ 2 := by
        have hc : fictionet_layer_link.Counted.discovery.same_reach.cost ≤ 2 := by cost_norm; omega
        exact ((fictionet_layer_link.Counted.discovery.same_reach.bounded _ _).mono hc).run_le h16
      simp only [hne8, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨nsp, c18, c19, h18, hrun, he18⟩ := _root_.Counted.run_bind_inv_explicit hrun
      obtain ⟨_, hc18⟩ := _root_.Counted.run_pure_value_ok h18
      obtain ⟨⟨wns, b3⟩, c20, c21, h20, hrun, he20⟩ := _root_.Counted.run_bind_inv_explicit hrun; dsimp only at hrun
      have hc20 : c20 = 0 := by cases hsol : actions.solicit <;> (rw [hsol] at h20; exact (_root_.Counted.run_pure_value_ok h20).2)
      have hwns_ne : actions.solicit ≠ .Nothing → wns = actions.solicit ∧ b3 = false := by
        intro hsne
        cases hsol : actions.solicit with
        | Nothing => exact absurd hsol hsne
        | Multicast | Unicast =>
          rw [hsol] at h20; obtain ⟨he, _⟩ := _root_.Counted.run_pure_value_ok h20; exact Prod.mk.inj he
      obtain ⟨wns1, c22, c23, h22, hrun, he22⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc22 : c22 = 0 := by
        split at h22
        · split at h22 <;> exact (_root_.Counted.run_pure_value_ok h22).2
        · exact (_root_.Counted.run_pure_value_ok h22).2
      have hwns1_nz : actions.solicit ≠ .Nothing → wns1 ≠ .Nothing := by
        intro hsne; obtain ⟨hw, hb3f⟩ := hwns_ne hsne
        rw [hb3f] at h22; simp only [Bool.false_eq_true, ↓reduceIte] at h22
        obtain ⟨hw1, _⟩ := _root_.Counted.run_pure_value_ok h22; rw [hw1, hw]; exact hsne
      obtain ⟨sent1, c24, c25, h24, hrun, he24⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc24 : c24 = 0 := by split at h24 <;> exact (_root_.Counted.run_pure_value_ok h24).2
      obtain ⟨w0, c26, c27, h26, hrun, he26⟩ := _root_.Counted.run_bind_inv_explicit hrun
      obtain ⟨_, hc26⟩ := _root_.Counted.run_pure_value_ok h26
      obtain ⟨b4, c28, c29, h28, hrun, he28⟩ := _root_.Counted.run_bind_inv_explicit hrun
      obtain ⟨_, hc28⟩ := _root_.Counted.run_pure_value_ok h28
      obtain ⟨⟨rr, b5⟩, c30, c31, h30, hrun, he30⟩ := _root_.Counted.run_bind_inv_explicit hrun; dsimp only at hrun
      have hc30 : c30 = 0 := by cases hrr : en.reach <;> (rw [hrr] at h30; exact (_root_.Counted.run_pure_value_ok h30).2)
      obtain ⟨b6, c32, c33, h32, hrun, he32⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc32 : c32 = 0 := by cases hwn : wns <;> (rw [hwn] at h32; exact (_root_.Counted.run_pure_value_ok h32).2)
      obtain ⟨⟨sn1, dl1, w1⟩, c34, c35, h34, hrun, he34⟩ := _root_.Counted.run_bind_inv_explicit hrun; dsimp only at hrun
      have hc34 : c34 ≤ 3 := by
        have hac : fictionet_layer_link.Counted.discovery.active_at.cost ≤ 2 := by cost_norm; omega
        split at h34
        · obtain ⟨_, e0, e1, he0', h34, hee0⟩ := _root_.Counted.run_bind_inv_explicit h34
          have hhe0 : e0 = 0 := by cases hrr : rr <;> (rw [hrr] at he0'; exact (_root_.Counted.run_pure_value_ok he0').2)
          obtain ⟨_, e2, e3, he2', h34, hee2⟩ := _root_.Counted.run_bind_inv_explicit h34
          have hhe2 : e2 = 0 := by split at he2' <;> exact (_root_.Counted.run_pure_value_ok he2').2
          obtain ⟨_, e4, e5, he4', h34, hee4⟩ := _root_.Counted.run_bind_inv_explicit h34
          have hhe4 : e4 ≤ 2 := by
            cases hrr : rr <;> rw [hrr] at he4'
            · exact (_root_.Counted.run_pure_value_ok he4').2 ▸ Nat.zero_le _
            · obtain ⟨_, f0, f1, hf0, hf1, hfe⟩ := _root_.Counted.run_bind_inv_explicit he4'
              have hf0' : f0 = 0 := by have := (Bounded.lift _).run_le hf0; omega
              have hf1' := ((fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hac).run_le hf1
              omega
            · exact (_root_.Counted.run_pure_value_ok he4').2 ▸ Nat.zero_le _
            · obtain ⟨_, f0, f1, hf0, hf1, hfe⟩ := _root_.Counted.run_bind_inv_explicit he4'
              have hf0' : f0 = 0 := by have := (Bounded.lift _).run_le hf0; omega
              have hf1' := ((fictionet_layer_link.Counted.discovery.active_at.bounded _).mono hac).run_le hf1
              omega
            · exact (_root_.Counted.run_pure_value_ok he4').2 ▸ Nat.zero_le _
          have he5' := (_root_.Counted.run_pure_value_ok h34).2; omega
        · have := (_root_.Counted.run_pure_value_ok h34).2; omega
      have holdNs : slotNsPending s t n = 1 := by unfold slotNsPending; simp [hne, hwns, hnf, hel]
      let newRow : nd.Neighbour6 :=
        { address := n.address, entry := en, since := sn1, deadline := dl1,
          sent := sent1, failed := false, want_ns := wns1, ns_spaced_from := nsp, confirmed := w1 }
      have hnewPot : slotTimerPot s t newRow = 0 := by
        unfold slotTimerPot slotElapsed
        simp only [newRow, hne, ↓reduceIte, Bool.false_eq_true]
        rcases hgoal with hst | hsne
        · cases wns1 with | Nothing => simp [hst] | Multicast | Unicast => rfl
        · have hwne := hwns1_nz hsne
          cases hwn : wns1 with | Nothing => exact absurd hwn hwne | Multicast | Unicast => rfl
      have hpot2 : slotTimerPot s t n = 2 := by unfold slotTimerPot; simp [hne, hnf, hwns, hel]
      obtain ⟨hc35, hinv', hex', hsup, hnz, htp, hmnz, hmo⟩ :=
        places_finish_apply6_step (row := newRow) hinv hex hplt hget hne hnf rfl rfl holdNs hnewPot hrun
      rw [hpot2] at htp
      refine ⟨?_, hinv', hex', hsup, fun m hm => Or.inl (hmnz m hm), hmo⟩
      unfold timerPot; omega

theorem places_neighbour_timer_step {s s' : PLink} {t : U64} {place : Usize}
    {n : nd.Neighbour6} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s) (hplt : place.val < 8)
    (hget : s.nd.cache.val[place.val]? = some n) (hne : n.address ≠ 0#u128)
    (hwns : n.want_ns = .Nothing)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.neighbour_timer
      Effect.Places.placesMem s t n).run = ok (s', c)) :
    c + timerPot s' t ≤ timerPot s t + 38 ∧ Effect.Interface.PlacesLinkInv s' ∧
    PlacesPollWorkExtra s' ∧ owedSupply s' ≤ owedSupply s ∧
    (∀ m, s'.nd.cache.val[place.val]? = some m → m.address ≠ 0#u128 ∨ m.want_ns = .Nothing) ∧
    SendOwnMono t s s' := by
  have helC : fictionet_layer_link.Counted.elapsed.cost ≤ 2 := by cost_norm; omega
  have hnudC : fictionet_layer_link.Counted.nd.nud_step.cost ≤ 5 := by cost_norm; omega
  have hkeepSlot : ∀ m, s.nd.cache.val[place.val]? = some m → m.address ≠ 0#u128 ∨ m.want_ns = .Nothing := by
    intro m hm; rw [hget] at hm; obtain rfl := Option.some.inj hm.symm; exact Or.inl hne
  unfold fictionet_layer_link.Counted.discovery.Link.neighbour_timer at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  cases hf : n.failed with
  | true =>
    simp only [hf, ↓reduceIte] at hrun
    obtain ⟨at_, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc2 := (places_nd_place_work s.nd n.address).run_le h2
    have hat_eq : at_ = place := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.place.erase Effect.Places.placesMem s.nd n.address at_).mpr
        ⟨c2, h2⟩).symm.trans (places_timers_nd_place_spec s hex hplt hget hne))
    subst at_
    obtain ⟨cl, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc4 : c4 ≤ 2 := by
      have hb : Bounded (fictionet_layer_link.Counted.nd.Nd.cache_len Effect.Places.placesMem s.nd) 2 := by
        unfold fictionet_layer_link.Counted.nd.Nd.cache_len; bound_done
      exact hb.run_le h4
    have hcl : cl = 8#usize := Library.ok_inj
      (((fictionet_layer_link.Counted.nd.Nd.cache_len.erase Effect.Places.placesMem s.nd cl).mpr
        ⟨c4, h4⟩).symm.trans (Effect.Interface.places_cache_len_eq s.nd))
    subst cl
    rw [ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨hc5, hinv', hex', hs'up, _, _, _, _, hs'to, hs'pa, hs'uf, hs'tp, hs'nz, hmwn, hs'mo⟩ :=
      places_forget6_step (t := t) hinv hex hplt hget hrun
    have hpot1 : 1 ≤ slotTimerPot s t n := by unfold slotTimerPot; simp [hne, hf]
    have hsup : owedSupply s' ≤ owedSupply s := by unfold owedSupply; rw [hs'up, hs'to, hs'pa]; omega
    refine ⟨?_, hinv', hex', hsup, fun m hm => Or.inr (hmwn m hm), hs'mo⟩
    unfold timerPot; omega
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrun
    have hnf : ¬ n.failed := by simp [hf]
    cases hr : n.entry.reach with
    | Stale =>
      rw [hr] at hrun; dsimp only at hrun
      obtain ⟨hs', hc1⟩ := _root_.Counted.run_pure_value_ok hrun; subst s'
      exact ⟨by omega, hinv, hex, Nat.le_refl _, hkeepSlot, SendOwnMono.refl t s⟩
    | Incomplete | Reachable | Delay | Probe =>
      rw [hr] at hrun; dsimp only at hrun
      obtain ⟨b, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc2 := ((fictionet_layer_link.Counted.elapsed.bounded _ _ _).mono helC).run_le h2
      have hb_nat := (fictionet_layer_link.Counted.elapsed.erase _ _ _ b).mpr ⟨c2, h2⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨hs', hc3⟩ := _root_.Counted.run_pure_value_ok hrun; subst s'
        exact ⟨by omega, hinv, hex, Nat.le_refl _, hkeepSlot, SendOwnMono.refl t s⟩
      | true =>
        simp only [↓reduceIte] at hrun
        have hel : slotElapsed s t n = true := by
          unfold slotElapsed; rw [hr]
          exact ((elapsed_iff _ _ _ true).mp hb_nat).symm
        obtain ⟨⟨after1, acts⟩, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun; dsimp only at hrun
        have hc4 := ((fictionet_layer_link.Counted.nd.nud_step.bounded _ _).mono hnudC).run_le h4
        have hnud := (fictionet_layer_link.Counted.nd.nud_step.erase _ _ (after1, acts)).mpr ⟨c4, h4⟩
        have hspec : acts.routers = .Keep ∧
            (acts.queued = .Unreachable ∨ after1 = none ∨
              ∃ en, after1 = some en ∧ (en.reach = .Stale ∨ acts.solicit ≠ .Nothing)) := by
          unfold nd.nud_step at hnud; dsimp only at hnud
          first
          | (unfold nd.retrans_timeout at hnud; rw [hr] at hnud; dsimp only at hnud; split at hnud
             · unfold nd.soliciting at hnud; simp only [Std.bind_ok] at hnud
               obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
               exact ⟨rfl, Or.inr (Or.inr ⟨n.entry, rfl, Or.inr (by intro h; cases h)⟩)⟩
             · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
               first
               | exact ⟨rfl, Or.inl rfl⟩
               | exact ⟨by simp [nd.NO_ACTIONS], Or.inr (Or.inl rfl)⟩)
          | (rw [hr] at hnud; dsimp only at hnud
             first
             | (simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, nd.in_state] at hnud
                obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
                exact ⟨by simp [nd.NO_ACTIONS], Or.inr (Or.inr ⟨_, rfl, Or.inl rfl⟩)⟩)
             | (simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, nd.in_state, nd.soliciting] at hnud
                obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
                exact ⟨rfl, Or.inr (Or.inr ⟨_, rfl, Or.inr (by intro h; cases h)⟩)⟩))
        obtain ⟨hc5, hinv', hex', hsup, hslot, hmo⟩ := places_apply6_present_step hinv hex hplt hget hne hspec.1
          ⟨hnf, hwns, hel, hspec.2⟩ hrun
        exact ⟨by omega, hinv', hex', hsup, hslot, hmo⟩

end RouterProofs.Top
