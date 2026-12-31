import RouterProofs.Top.BridgePlacesNd6Core
import LinkLayer.Effect.Nd.NudStep

/-! # Router `RouterLink` `sending6` frame and full IPv6 `Link` invariant corollaries

Proves `PlacesLinkInv`, `owed_up_len`, and `now` preservation for
`discovery::Link::sending6` on `RouterLink`, and discharges the full
`PlacesLinkInv` preservation corollaries for `Link::{wrap,want,pull,prepare}`
and `Used::unanswered`, plus the non-due `Link::pull` `owed_up_len` decrease. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem places_cache_slice_len (n : PNd) : n.cache.to_slice.len = 8#usize :=
  UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.cache.property])

private theorem places_dests_slice_len (n : PNd) : n.dests.to_slice.len = 8#usize :=
  UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.dests.property])

/-! ## 1. `nd::Nd::set_dest`, `nd::Nd::place`, and `discovery::Link::sending6` -/

private theorem places_set_dest_inv {s : PLink} {n' : PNd} {dst hop : U128}
    (hinv : PlacesLinkInv s)
    (h : nd.Nd.set_dest Effect.Places.placesMem s.nd dst hop = ok n') :
    PlacesLinkInv { s with nd := n' } := by
  unfold nd.Nd.set_dest at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.dests = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  split at h
  · obtain rfl := Library.ok_inj h; exact placesLinkInv_copy hinv
  · dsimp only at h
    split at h
    · obtain rfl := Library.ok_inj h; exact placesLinkInv_copy hinv
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨i, _⟩, hi, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj h
      have hlt : i.val < 8 := by
        split at hi
        · obtain ⟨i1, _, hi⟩ := Library.bind_ok_inv hi
          obtain ⟨i2, hrem, hi⟩ := Library.bind_ok_inv hi
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj hi
          rw [places_dests_slice_len] at hrem
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
            (Usize.rem_spec (x := i1) (y := 8#usize) (by decide))
          obtain rfl := Library.ok_inj (hrem.symm.trans hr)
          have h8 : (8#usize).val = 8 := rfl
          rw [hrv, h8]; exact Nat.mod_lt _ (by decide)
        · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hi; exact hinv.dest_next_lt
      exact { hinv with dest_next_lt := hlt }

private theorem places_nd_place_loop_total (addr : U128) (cache : Slice nd.Neighbour6) :
    ∀ (m : Nat) (j : Usize), cache.length - j.val = m → j.val ≤ cache.length →
      ∃ idx, nd.Nd.place_loop addr cache j = ok idx := by
  intro m; induction m with
  | zero =>
    intro j hm hj
    exact ⟨Slice.len cache, by rw [nd.Nd.place_loop.eq_1, ite_eq_right (by scalar_tac)]⟩
  | succ m ih =>
    intro j hm hj
    have hlt : j < Slice.len cache := by scalar_tac
    obtain ⟨e, he, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cache j (by omega))
    by_cases heq : e.address = addr
    · exact ⟨j, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, he, Std.bind_ok, ite_eq_left heq]⟩
    · obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      obtain ⟨idx, hidx⟩ := ih j1 (by scalar_tac) (by scalar_tac)
      exact ⟨idx, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, he, Std.bind_ok,
        ite_eq_right heq, hj1, Std.bind_ok]; exact hidx⟩

private theorem places_nd_place_total (n : PNd) (addr : U128) :
    ∃ idx, nd.Nd.place Effect.Places.placesMem n addr = ok idx := by
  unfold nd.Nd.place
  change ∃ idx, (do
    let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref n.cache
    if addr = 0#u128 then ok (Slice.len cache) else nd.Nd.place_loop addr cache 0#usize) = ok idx
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  by_cases h0 : addr = 0#u128
  · exact ⟨Slice.len n.cache.to_slice, by simp [h0]⟩
  · simp only [h0, ↓reduceIte]
    exact places_nd_place_loop_total addr n.cache.to_slice n.cache.to_slice.length 0#usize
      (by scalar_tac) (by scalar_tac)

private theorem places_nd_place_loop_found (addr : U128) (cache : Slice nd.Neighbour6) :
    ∀ (k : Nat) (j idx : Usize),
      cache.length - j.val = k → j.val ≤ cache.length →
      nd.Nd.place_loop addr cache j = ok idx → idx ≠ Slice.len cache →
      idx.val < cache.length ∧ (cache.val[idx.val]?).map (·.address) = some addr := by
  intro k; induction k with
  | zero =>
    intro j idx hk hle hrun hne
    rw [nd.Nd.place_loop.eq_1, ite_eq_right (by scalar_tac)] at hrun
    exact absurd (Library.ok_inj hrun).symm hne
  | succ k ih =>
    intro j idx hk hle hrun hne
    have hlt : j < Slice.len cache := by scalar_tac
    rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨en, hen, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨en', hen', hen'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cache j (by omega))
    obtain rfl := Library.ok_inj (hen.symm.trans hen')
    split at hrun
    · rename_i heq
      obtain rfl := Library.ok_inj hrun
      exact ⟨by omega, by rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega), ← hen'v]; simp [heq]⟩
    · obtain ⟨j1, hj1, hrun⟩ := Library.bind_ok_inv hrun
      have hj1v := Library.add_val hj1; have hone : (1#usize).val = 1 := rfl
      exact ih j1 idx (by omega) (by omega) hrun hne

private theorem places_nd_place_loop_ne_len (addr : U128) (cache : Slice nd.Neighbour6)
    {at_ : Usize} (hat : at_.val < cache.length)
    (hmem : (cache.val[at_.val]?).map (·.address) = some addr) :
    ∀ (k : Nat) (j idx : Usize),
      cache.length - j.val = k → j.val ≤ at_.val →
      nd.Nd.place_loop addr cache j = ok idx → idx ≠ Slice.len cache := by
  intro k; induction k with
  | zero => intro j _ hk hle _; omega
  | succ k ih =>
    intro j idx hk hle hrun
    have hlt : j < Slice.len cache := by scalar_tac
    rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨en, hen, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨en', hen', hen'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cache j (by omega))
    obtain rfl := Library.ok_inj (hen.symm.trans hen')
    split at hrun
    · obtain rfl := Library.ok_inj hrun
      intro hbad; have : j.val = cache.length := by
        have hv := congrArg UScalar.val hbad; rw [Slice.len_val] at hv; exact hv
      omega
    · rename_i hne
      have hjne : j.val ≠ at_.val := by
        intro heq
        rw [← heq, List.getElem?_eq_getElem (by rw [← Slice.length]; omega), ← hen'v] at hmem
        exact hne (Option.some.inj hmem)
      obtain ⟨j1, hj1, hrun⟩ := Library.bind_ok_inv hrun
      have hj1v := Library.add_val hj1; have hone : (1#usize).val = 1 := rfl
      exact ih j1 idx (by omega) (by omega) hrun

private theorem places_nd_place_found {n : PNd} {addr : U128} {at_ : Usize}
    (h : nd.Nd.place Effect.Places.placesMem n addr = ok at_) (hne : at_ ≠ 8#usize) :
    addr ≠ 0#u128 ∧ at_.val < 8 ∧ (n.cache.val[at_.val]?).map (·.address) = some addr := by
  unfold nd.Nd.place at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref n.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  have h8 : n.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, n.cache.property]
  split at h
  · obtain rfl := Library.ok_inj h; rw [places_cache_slice_len] at hne; exact absurd rfl hne
  · rename_i hnz
    obtain ⟨hlt, hget⟩ := places_nd_place_loop_found addr n.cache.to_slice 8 0#usize at_
      (by scalar_tac) (by scalar_tac) h (by rw [places_cache_slice_len]; exact hne)
    exact ⟨hnz, by omega, by simpa [Array.val_to_slice] using hget⟩

private theorem places_nd_place_ne_8 {n : PNd} {addr : U128} {at_ pl : Usize}
    (hnz : addr ≠ 0#u128) (hat : at_.val < 8)
    (hmem : (n.cache.val[at_.val]?).map (·.address) = some addr)
    (h : nd.Nd.place Effect.Places.placesMem n addr = ok pl) :
    pl ≠ 8#usize := by
  unfold nd.Nd.place at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref n.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  rw [ite_eq_right hnz] at h
  have h8 : n.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, n.cache.property]
  have hne := places_nd_place_loop_ne_len addr n.cache.to_slice (at_ := at_) (by omega)
    (by simpa [Array.val_to_slice] using hmem) 8 0#usize pl (by scalar_tac) (by scalar_tac) h
  rwa [places_cache_slice_len] at hne

private theorem slice_update_val {α : Type} {s s' : Slice α} {i : Usize} {v : α}
    (hlt : i.val < s.length) (h : Slice.update s i v = ok s') :
    s'.val = s.val.set i.val v := by
  obtain ⟨s'', h', hv⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s i v hlt)
  obtain rfl := Library.ok_inj (h.symm.trans h')
  rw [hv, Slice.set_val_eq]

private theorem places_apply6_keep_owed_up {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {at_ : Usize}
    (hinv : PlacesLinkInv s)
    (hpl : nd.Nd.place Effect.Places.placesMem s.nd address = ok at_) (hne : at_ ≠ 8#usize)
    (h : discovery.Link.apply6 Effect.Places.placesMem s now address after nd.NO_ACTIONS .No = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now ∧
      (∀ en, after = some en → (s'.nd.cache.val[at_.val]?).map (·.address) = some address) := by
  have hq : nd.NO_ACTIONS.queued ≠ .Unreachable := by
    intro hbad; unfold nd.NO_ACTIONS at hbad; cases hbad
  have hr : nd.NO_ACTIONS.routers = .Keep := by unfold nd.NO_ACTIONS; rfl
  cases LinkEffect.apply6_to_run Effect.Places.placesMem s now address after nd.NO_ACTIONS .No s' h with
  | unreachable _ hu _ => exact absurd hu hq
  | @kept _ pl len settle rest =>
    rcases settle with ⟨hrouters, _, hplace, hsize⟩
    cases hrouters with
    | remove hrem _ => rw [hr] at hrem; cases hrem
    | keep _ =>
      have hplen : len = 8#usize := Library.ok_inj (hsize.symm.trans (Effect.Interface.places_cache_len_eq s.nd))
      have hpat : pl = at_ := Library.ok_inj (hplace.symm.trans hpl)
      subst hplen; subst pl
      cases rest with
      | forget _ hfg =>
        obtain ⟨h1, hup1, hnow1⟩ := places_forget6_inv hinv hfg
        exact ⟨h1, hup1, hnow1, fun _ hbad => nomatch hbad⟩
      | absent _ =>
        exact ⟨hinv, rfl, rfl, fun _ hbad => nomatch hbad⟩
      | full hm _ _ | evictRefused hm _ _ _ _ _ _ _ _ | fresh hm _ _ _ _ => exact absurd hm hne
      | update _ place =>
        rcases place with ⟨_, _, evict, _, _, _, finish⟩
        cases evict with
        | note hbad _ _ _ => cases hbad
        | keep _ =>
          obtain ⟨h1, hup1, hnow1⟩ := places_finish_apply6_inv hinv finish
          have haddr : (s'.nd.cache.val[at_.val]?).map (·.address) = some address := by
            obtain ⟨rows, back, written, hmut, hupd, hrest, _⟩ :=
              LinkEffect.finish_apply6_writes Effect.Places.placesMem finish
            change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.cache = ok (rows, back) at hmut
            rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
            have hat8 : at_.val < 8 := (places_nd_place_found hpl hne).2.1
            have hb := slice_update_val
              (by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac) hupd
            rw [Array.val_to_slice] at hb
            have hval := (LinkLayerState.arrayMutBack_val s.nd.cache written
              (by rw [hb, List.length_set, s.nd.cache.property])).trans hb
            rw [hrest.nd_cache, hval, List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)]
            simp
          exact ⟨h1, hup1, hnow1, fun _ _ => haddr⟩

/-- `discovery::Link::sending6` preserves `PlacesLinkInv`, `owed_up_len`, and `now` on router
`RouterLink`. -/
theorem places_sending6_inv_owed_up {s s' : PLink} {now : U64} {address destination : U128}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.sending6 Effect.Places.placesMem s now address destination = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact ⟨hinv, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have h1 : PlacesLinkInv s1 ∧ s1.owed_up_len = s.owed_up_len ∧ s1.now = s.now := by
      split at hs1
      · obtain ⟨n', hset, hs1⟩ := Library.bind_ok_inv hs1
        obtain rfl := Library.ok_inj hs1
        exact ⟨places_set_dest_inv hinv hset, rfl, rfl⟩
      · obtain rfl := Library.ok_inj hs1; exact ⟨hinv, rfl, rfl⟩
    obtain ⟨at_, hpl, h⟩ := Library.bind_ok_inv h
    obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
    rw [Effect.Interface.places_cache_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    split at h
    · obtain rfl := Library.ok_inj h; exact h1
    · rename_i hne
      obtain ⟨hnz, hat8, haddr1⟩ := places_nd_place_found hpl hne
      obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨n, hn, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, hn', hn'v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.cache.to_slice at_
          (by simp [Slice.length, Array.val_to_slice, s1.nd.cache.property]; exact hat8))
      obtain rfl := Library.ok_inj (hn.symm.trans hn')
      have hn_addr : n.address = address := by
        rw [List.getElem?_eq_getElem (by rw [s1.nd.cache.property]; exact hat8)] at haddr1
        have hnv : n = s1.nd.cache.val[at_.val]'(by rw [s1.nd.cache.property]; exact hat8) := by
          simpa [Array.val_to_slice] using hn'v
        rw [hnv]; exact Option.some.inj haddr1
      obtain ⟨⟨r, b3⟩, hr, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
      have h2 : PlacesLinkInv s2 ∧ s2.owed_up_len = s1.owed_up_len ∧ s2.now = s1.now ∧
          (∀ n1, s2.nd.cache.val[at_.val]? = some n1 → n1.entry.reach = .Stale →
            (s2.nd.cache.val[at_.val]?).map (·.address) = some address) := by
        split at hs2
        · rename_i hboth
          have hr_eq : r = .Reachable := by
            cases hnr : n.entry.reach <;> rw [hnr] at hr
            · rw [← (Library.ok_pair_inj hr).2] at hboth; simp at hboth
            · exact (Library.ok_pair_inj hr).1.symm
            · rw [← (Library.ok_pair_inj hr).2] at hboth; simp at hboth
            · rw [← (Library.ok_pair_inj hr).2] at hboth; simp at hboth
            · rw [← (Library.ok_pair_inj hr).2] at hboth; simp at hboth
          rw [hr_eq] at hs2
          unfold discovery.Link.neighbour_timer at hs2
          dsimp only at hs2
          rw [hn_addr] at hs2
          cases hf : n.failed with
          | true =>
            rw [hf] at hs2
            simp only [↓reduceIte, hpl, Effect.Interface.places_cache_len_eq, Std.bind_ok] at hs2
            rw [ite_eq_left (show at_ < 8#usize by scalar_tac)] at hs2
            obtain ⟨ha, hupa, hnowa⟩ := places_forget6_inv h1.1 hs2
            have hreach : (s2.nd.cache.val[at_.val]?).map (·.entry.reach) = some .Incomplete := by
              unfold discovery.Link.forget6 at hs2
              obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
              obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
              obtain ⟨sf1, _, hs2⟩ := Library.bind_ok_inv hs2
              obtain ⟨⟨sl1, back⟩, hmut, hs2⟩ := Library.bind_ok_inv hs2; simp only [Std.uncurry_apply_pair] at hs2
              change Array.Insts.CoreConvertAsMutSlice.as_mut sf1.nd.cache = ok (sl1, back) at hmut
              rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
              obtain ⟨sl2, hupd, hs2⟩ := Library.bind_ok_inv hs2; obtain rfl := Library.ok_inj hs2
              have hb := slice_update_val
                (by simp [Slice.length, Array.val_to_slice, sf1.nd.cache.property]; scalar_tac) hupd
              rw [Array.val_to_slice] at hb
              have hval := (LinkLayerState.arrayMutBack_val sf1.nd.cache sl2
                (by rw [hb, List.length_set, sf1.nd.cache.property])).trans hb
              have hno_r : nd.NO_NEIGHBOUR6.entry.reach = .Incomplete := by unfold nd.NO_NEIGHBOUR6; rfl
              rw [hval, List.getElem?_set_self (by rw [sf1.nd.cache.property]; scalar_tac)]; simp [hno_r]
            exact ⟨ha, hupa, hnowa, fun n1 hg hst => by rw [hg] at hreach; simp [hst] at hreach⟩
          | false =>
            rw [hf] at hs2; simp only [Bool.false_eq_true, ↓reduceIte] at hs2
            obtain ⟨bel, _, hs2⟩ := Library.bind_ok_inv hs2
            cases bel with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs2
              obtain rfl := Library.ok_inj hs2; exact ⟨h1.1, rfl, rfl, fun _ _ _ => haddr1⟩
            | true =>
              simp only [↓reduceIte] at hs2
              obtain ⟨⟨_, _⟩, hnud, hs2⟩ := Library.bind_ok_inv hs2; simp only [Std.uncurry_apply_pair] at hs2
              rw [LinkEffect.nud_step_reachable_timeout rfl] at hnud
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
              obtain ⟨ha, hupa, hnowa, hka⟩ := places_apply6_keep_owed_up h1.1 hpl hne hs2
              exact ⟨ha, hupa, hnowa, fun _ _ _ => hka _ rfl⟩
        · obtain rfl := Library.ok_inj hs2; exact ⟨h1.1, rfl, rfl, fun _ _ _ => haddr1⟩
      obtain ⟨sl2, hsl2, h⟩ := Library.bind_ok_inv h
      change Array.Insts.CoreConvertAsRefSlice.as_ref s2.nd.cache = ok sl2 at hsl2
      rw [LinkLayerState.array_as_ref_eq] at hsl2; obtain rfl := Library.ok_inj hsl2
      obtain ⟨n1, hn1, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, hn1', hn1'v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s2.nd.cache.to_slice at_
          (by simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hat8))
      obtain rfl := Library.ok_inj (hn1.symm.trans hn1')
      have hn1_get : s2.nd.cache.val[at_.val]? = some n1 := by
        rw [List.getElem?_eq_getElem (by rw [s2.nd.cache.property]; exact hat8)]
        simpa [Array.val_to_slice] using congrArg some hn1'v.symm
      obtain ⟨⟨r1, b5⟩, hr1, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      cases b5 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain rfl := Library.ok_inj h
        exact ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2⟩
      | true =>
        simp only [↓reduceIte] at h
        have hr1_eq : r1 = .Stale ∧ n1.entry.reach = .Stale := by
          cases hnr1 : n1.entry.reach <;> rw [hnr1] at hr1
          · cases (Library.ok_pair_inj hr1).2
          · cases (Library.ok_pair_inj hr1).2
          · exact ⟨(Library.ok_pair_inj hr1).1.symm, rfl⟩
          · cases (Library.ok_pair_inj hr1).2
          · cases (Library.ok_pair_inj hr1).2
        have haddr2 := h2.2.2.2 n1 hn1_get hr1_eq.2
        obtain ⟨⟨_, _⟩, hnud, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
        rw [LinkEffect.nud_step_send_stale n1.entry.router hr1_eq.1] at hnud
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
        obtain ⟨pl2, hpl2⟩ := places_nd_place_total s2.nd address
        have hne2 := places_nd_place_ne_8 hnz hat8 haddr2 hpl2
        obtain ⟨h3, hup3, hnow3, _⟩ := places_apply6_keep_owed_up h2.1 hpl2 hne2 h
        exact ⟨h3, hup3.trans (h2.2.1.trans h1.2.1), hnow3.trans (h2.2.2.1.trans h1.2.2)⟩

/-! ## 2. `resolve6_now` `owed_up_len` preservation via `Claim::Send` -/

private theorem places_is_router_loop_false (addr : U128) (rows : Slice nd.Router6)
    (hemp : ∀ j < rows.length, (rows.val[j]?).map (·.address) = some 0#u128) :
    ∀ (k : Nat) (at_ : Usize) (b : Bool),
      rows.length - at_.val = k → at_.val ≤ rows.length →
      nd.Nd.is_router_loop addr rows at_ = ok b → b = false := by
  intro k; induction k with
  | zero =>
    intro at_ b hk hle hrun
    have hnot : ¬ at_ < Slice.len rows := by scalar_tac
    rw [nd.Nd.is_router_loop.eq_1, ite_eq_right hnot] at hrun
    exact (Library.ok_inj hrun).symm
  | succ k ih =>
    intro at_ b hk hle hrun
    have hlt : at_ < Slice.len rows := by scalar_tac
    rw [nd.Nd.is_router_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨r, hr, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨r', hr', hr'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec rows at_ (by omega))
    obtain rfl := Library.ok_inj (hr.symm.trans hr')
    have hr0 : r.address = 0#u128 := by
      have hget := hemp at_.val (by omega)
      rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega), ← hr'v] at hget
      exact Option.some.inj hget
    have hcond : ¬ (((r.address = addr) && (addr != 0#u128)) = true) := by
      rw [hr0]; intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
      exact hc.2 hc.1.symm
    rw [ite_eq_right hcond] at hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    exact ih at1 b (by omega) (by omega) hrun

private theorem places_is_router_false {s : PLink} {addr : U128} {b : Bool}
    (hinv : PlacesLinkInv s)
    (h : nd.Nd.is_router Effect.Places.placesMem s.nd addr = ok b) : b = false := by
  unfold nd.Nd.is_router at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  have hlen2 : s.nd.routers.to_slice.length = 2 := by
    simp [Slice.length, Array.val_to_slice, s.nd.routers.property]
  exact places_is_router_loop_false addr s.nd.routers.to_slice
    (fun j hj => by simpa [Array.val_to_slice] using hinv.routers_empty j (by omega))
    2 0#usize b (by scalar_tac) (by scalar_tac) h

private theorem places_claim_of_multicast {s : PLink} {addr : U128} {claim : nd.Claim}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.claim_of Effect.Places.placesMem s addr .Multicast = ok claim) :
    claim = .Send := by
  unfold discovery.Link.claim_of at h
  obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
  rw [places_is_router_false hinv hb] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at h
  exact (Library.ok_inj h).symm

private theorem places_first_empty_loop_zero (cache : Slice nd.Neighbour6) :
    ∀ (k : Nat) (at_ v : Usize),
      cache.length - at_.val = k → at_.val ≤ cache.length →
      nd.Nd.first_empty_loop cache at_ = ok v → v < Slice.len cache →
      ∀ n, Slice.index_usize cache v = ok n → n.address = 0#u128 := by
  intro k; induction k with
  | zero =>
    intro at_ v hk hle hrun hvlt
    have hnot : ¬ at_ < Slice.len cache := by scalar_tac
    rw [nd.Nd.first_empty_loop.eq_1, ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun
    exact absurd hvlt (by scalar_tac)
  | succ k ih =>
    intro at_ v hk hle hrun hvlt
    have hlt : at_ < Slice.len cache := by scalar_tac
    rw [nd.Nd.first_empty_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨e, he, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · rename_i he0
      obtain rfl := Library.ok_inj hrun
      intro n hn
      obtain rfl := Library.ok_inj (he.symm.trans hn)
      exact he0
    · obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
      exact ih at1 v (by omega) (by omega) hrun hvlt

private theorem nd_place_rank_of_resolving {n : nd.Neighbour6}
    (hr : n.entry.reach = .Incomplete) (hf : n.failed = false) :
    nd.place_rank n = ok 2#u8 := by
  unfold nd.place_rank
  rw [hf]
  cases n.want_ns <;> simp [hr]

private theorem places_victim_loop_send_not_resolving (s : PLink) (cache : Slice nd.Neighbour6) :
    ∀ (k : Nat) (best : Usize) (bestRank : U8) (bestAge : U64) (at_ v : Usize),
      8 - at_.val = k → at_.val ≤ 8 →
      (best ≠ 8#usize → ∀ n, Slice.index_usize cache best = ok n →
        ¬ (n.entry.reach = .Incomplete ∧ n.failed = false)) →
      nd.Nd.victim_loop Effect.Places.placesMem
        s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms
        s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations
        s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next
        s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld
        s.nd.dest_next .Send 8#usize cache best bestRank bestAge at_ = ok v →
      v ≠ 8#usize → ∀ n, Slice.index_usize cache v = ok n →
        ¬ (n.entry.reach = .Incomplete ∧ n.failed = false) := by
  intro k; induction k with
  | zero =>
    intro best _ _ at_ v hk hle hbest hrun hvne
    have hnot : ¬ at_ < 8#usize := by scalar_tac
    rw [nd.Nd.victim_loop.eq_1, ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun
    exact hbest hvne
  | succ k ih =>
    intro best _ _ at_ v hk hle hbest hrun hvne
    have hlt : at_ < 8#usize := by scalar_tac
    rw [nd.Nd.victim_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨e, he, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨rank, hrank, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨b1, hb1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨best1, bestRank1, bestAge1⟩, hsel, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hbest1 : best1 ≠ 8#usize → ∀ n, Slice.index_usize cache best1 = ok n →
        ¬ (n.entry.reach = .Incomplete ∧ n.failed = false) := by
      split at hsel
      · rename_i htake
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hsel
        simp only [Bool.and_eq_true] at htake
        have hb1t : b1 = true := htake.1.2
        unfold nd.may_take at hb1
        have hne2 : rank ≠ 2#u8 := bne_iff_ne.mp ((Library.ok_inj hb1).trans hb1t)
        intro _ n hn ⟨hr, hf⟩
        obtain rfl := Library.ok_inj (he.symm.trans hn)
        exact hne2 (Library.ok_inj (hrank.symm.trans (nd_place_rank_of_resolving hr hf)))
      · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hsel
        exact hbest
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    exact ih best1 bestRank1 bestAge1 at1 v (by omega) (by omega) hbest1 hrun hvne

private theorem places_victim_send_safe {s : PLink} {v : Usize} {sl : Slice nd.Neighbour6}
    {before : nd.Neighbour6}
    (hv : nd.Nd.victim Effect.Places.placesMem s.nd .Send = ok v) (hne : v ≠ 8#usize)
    (hsl : Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl)
    (hrow : Slice.index_usize sl v = ok before) :
    before.address = 0#u128 ∨ ¬ (before.entry.reach = .Incomplete ∧ before.failed = false) := by
  unfold nd.Nd.victim at hv
  rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hv
  obtain ⟨empty, hemp, hv⟩ := Library.bind_ok_inv hv
  split at hv
  · rename_i hlt
    obtain rfl := Library.ok_inj hv
    unfold nd.Nd.first_empty at hemp
    obtain ⟨sl0, hsl0, hemp⟩ := Library.bind_ok_inv hemp
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl0 at hsl0
    rw [LinkLayerState.array_as_ref_eq] at hsl hsl0
    obtain rfl := Library.ok_inj hsl; obtain rfl := Library.ok_inj hsl0
    have hlen8 : s.nd.cache.to_slice.length = 8 := by
      simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
    exact Or.inl (places_first_empty_loop_zero s.nd.cache.to_slice 8 0#usize empty
      (by scalar_tac) (by scalar_tac) hemp (by rw [places_cache_slice_len]; exact hlt) before hrow)
  · obtain ⟨sl0, hsl0, hv⟩ := Library.bind_ok_inv hv
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl0 at hsl0
    rw [LinkLayerState.array_as_ref_eq] at hsl hsl0
    obtain rfl := Library.ok_inj hsl; obtain rfl := Library.ok_inj hsl0
    exact Or.inr (places_victim_loop_send_not_resolving s s.nd.cache.to_slice 8 8#usize
      nd.PLACE_RANKS core.num.U64.MAX 0#usize v (by decide) (by decide)
      (fun h => absurd rfl h) hv hne before hrow)

/-- `discovery::Link::resolve6_now` preserves `PlacesLinkInv`, `owed_up_len`, and `now` on router
`RouterLink` (since `routers_empty` forces `Claim::Send`, which never evicts a resolving row). -/
theorem places_resolve6_now_inv_owed_up {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.resolve6_now Effect.Places.placesMem s now address = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  cases (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now address s').mp h with
  | stays => exact ⟨hinv, rfl, rfl⟩
  | asks _ _ _ _ _ run =>
    have hq : LinkEffect.lookupActions.queued ≠ .Unreachable := by
      intro hbad; unfold LinkEffect.lookupActions nd.NO_ACTIONS at hbad; cases hbad
    have hr : LinkEffect.lookupActions.routers = .Keep := by
      unfold LinkEffect.lookupActions nd.NO_ACTIONS; rfl
    cases LinkEffect.apply6_to_run Effect.Places.placesMem s now address _ LinkEffect.lookupActions
        .No s' run with
    | unreachable _ hu _ => exact absurd hu hq
    | @kept _ _ len settle rest =>
      rcases settle with ⟨hrouters, _, _, hsize⟩
      cases hrouters with
      | remove hrem _ => rw [hr] at hrem; cases hrem
      | keep _ =>
        have hlen8 : len = 8#usize :=
          Library.ok_inj (hsize.symm.trans (Effect.Interface.places_cache_len_eq s.nd))
        subst hlen8
        cases rest with
        | full _ _ _ => exact ⟨hinv, rfl, rfl⟩
        | evictRefused _ claimOf victim spare hsl hrow _ held hgive =>
          dsimp only [LinkEffect.lookupActions] at claimOf
          have hsend := places_claim_of_multicast hinv claimOf
          subst hsend
          have hsafe := places_victim_send_safe victim spare hsl hrow
          rcases hsafe with h0 | hnot
          · exact absurd h0 held
          · cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s _ false _).mp hgive with
            | resolving hi hf _ _ => exact absurd ⟨hi, hf⟩ hnot
        | fresh _ claimOf victim spare place =>
          dsimp only [LinkEffect.lookupActions] at claimOf
          have hsend := places_claim_of_multicast hinv claimOf
          subst hsend
          rcases place with ⟨hsl, hrow, evict, _, _, _, finish⟩
          cases evict with
          | keep => exact places_finish_apply6_inv hinv finish
          | note _ held hgive hnote =>
            have hsafe := places_victim_send_safe victim spare hsl hrow
            rcases hsafe with h0 | hnot
            · exact absurd h0 held
            · cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s _ true _).mp hgive with
              | resolving hi hf _ _ => exact absurd ⟨hi, hf⟩ hnot
              | idle =>
                obtain ⟨h2, hup2, hnow2⟩ := places_note_ns_evicted_inv hinv hnote
                obtain ⟨h3, hup3, hnow3⟩ := places_finish_apply6_inv h2 finish
                exact ⟨h3, hup3.trans hup2, hnow3.trans hnow2⟩
        | update _ place =>
          rcases place with ⟨_, _, evict, _, _, _, finish⟩
          cases evict with
          | note hbad _ _ _ => cases hbad
          | keep _ => exact places_finish_apply6_inv hinv finish

/-! ## 3. Fully discharged `RouterLink` `Link` invariant corollaries -/

/-- `Link::wrap` unconditionally preserves `PlacesLinkInv`, `owed_up_len`, and `now ≤ s'.now`
on `RouterLink`. -/
theorem places_wrap_inv_owed_up_full {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hinv : PlacesLinkInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Effect.Places.placesMem s now req out = ok (s', out')) :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s.now.val ≤ s'.now.val :=
  places_wrap_inv_owed_up hinv (fun _ _ _ _ _ hl hs6 => places_sending6_inv_owed_up hl hs6) h

/-- `discovery::Link::resolve6` preserves `PlacesLinkInv`, `owed_up_len`, and `now` on router
`RouterLink` whenever IPv6 timers are not due at `now`. -/
theorem places_resolve6_inv_owed_up_when_not_due {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s) (hdue : now.val < s.due.val)
    (h : discovery.Link.resolve6 Effect.Places.placesMem s now address = ok s') :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact ⟨hinv, rfl, rfl⟩
  · obtain ⟨s1, hs1, hnow⟩ := Library.bind_ok_inv h
    have hnot : ¬ now ≥ s.due := by scalar_tac
    rw [ite_eq_right hnot] at hs1
    obtain rfl := Library.ok_inj hs1
    exact places_resolve6_now_inv_owed_up hinv hnow

/-- `Link::want` preserves `PlacesLinkInv`, `owed_up_len`, and `now ≤ s'.now` on `RouterLink`
whenever IPv6 timers are not due at `advancedNow s.now now`. -/
theorem places_want_inv_owed_up_when_not_due {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s)
    (hdue : (LinkEffect.advancedNow s.now now).val < s.due.val)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Effect.Places.placesMem s now req = ok s') :
    PlacesLinkInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧ s.now.val ≤ s'.now.val := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h
    exact ⟨placesLinkInv_copy hinv, le_refl _, le_refl _⟩
  | Ethernet =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    have hs1inv := Effect.Interface.places_advance_inv (placesLinkInv_copy hinv) hadv
    have hadv_eq : s1 = LinkEffect.advancedLink { s with medium := .Ethernet } now := by
      rw [LinkEffect.advance_eq] at hadv; exact (Library.ok_inj hadv).symm
    have hs1now : s.now.val ≤ s1.now.val := by
      rw [hadv_eq]; unfold LinkEffect.advancedLink LinkEffect.advancedNow; dsimp only; split <;> scalar_tac
    have hs1up : s1.owed_up_len = s.owed_up_len := by rw [hadv_eq]; rfl
    cases hnh : req.next_hop with
    | V4 _ =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h
      obtain ⟨hinv', hup', hnow'⟩ := places_resolve4_inv_owed_up hs1inv h
      exact ⟨hinv', by rw [← hs1up]; exact hup', by rw [hnow']; exact hs1now⟩
    | V6 _ =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h
      have hs1due : s1.now.val < s1.due.val := by rw [hadv_eq]; exact hdue
      obtain ⟨hinv', hup', hnow'⟩ := places_resolve6_inv_owed_up_when_not_due hs1inv hs1due h
      exact ⟨hinv', by rw [hup', hs1up], by rw [hnow']; exact hs1now⟩

/-- `Link::want` unconditionally preserves `PlacesLinkInv` and `now ≤ s'.now` on `RouterLink`. -/
theorem places_want_inv_full {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Effect.Places.placesMem s now req = ok s') :
    PlacesLinkInv s' ∧ s.now.val ≤ s'.now.val := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h
    exact ⟨placesLinkInv_copy hinv, le_refl _⟩
  | Ethernet =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    have hs1inv := Effect.Interface.places_advance_inv (placesLinkInv_copy hinv) hadv
    have hadv_eq : s1 = LinkEffect.advancedLink { s with medium := .Ethernet } now := by
      rw [LinkEffect.advance_eq] at hadv; exact (Library.ok_inj hadv).symm
    have hs1now : s.now.val ≤ s1.now.val := by
      rw [hadv_eq]; unfold LinkEffect.advancedLink LinkEffect.advancedNow; dsimp only; split <;> scalar_tac
    cases hnh : req.next_hop with
    | V4 _ =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h
      obtain ⟨hinv', _, hnow'⟩ := places_resolve4_inv_owed_up hs1inv h
      exact ⟨hinv', by rw [hnow']; exact hs1now⟩
    | V6 _ =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h
      obtain ⟨hinv', hnow'⟩ := places_resolve6_inv hs1inv h
      exact ⟨hinv', by rw [hnow']; exact hs1now⟩

/-- `Link::pull` unconditionally preserves `PlacesLinkInv` on `RouterLink`. -/
theorem places_pull_inv_full {s s' : PLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (hinv : PlacesLinkInv s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s now = ok (p, s')) :
    PlacesLinkInv s' :=
  places_pull_inv_of_timers hinv (fun _ _ _ hl ht => (places_timers_inv hl ht).1) h

/-- `Link::prepare` unconditionally preserves `PlacesLinkInv` on `RouterLink`. -/
theorem places_prepare_inv_full {s s' : PLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (hinv : PlacesLinkInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem s now = ok (o, s')) :
    PlacesLinkInv s' :=
  Effect.Interface.places_prepare_inv hinv
    (fun _ _ _ hl ht => (places_timers_inv hl ht).1)
    (fun _ _ _ hl hp => (places_prune_owed_inv hl hp).1) h

/-- `Used::unanswered` unconditionally preserves `PlacesLinkInv` on `RouterLink`. -/
theorem places_used_unanswered_inv_full {D : Type _} {self after : interface.Used D} {now : U64}
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)}
    (hinv : PlacesLinkInv self.link)
    (h : interface.Used.unanswered self now = ok (o, after)) :
    PlacesLinkInv after.link :=
  Effect.Interface.used_unanswered_inv hinv (fun _ _ _ hl hp => places_pull_inv_full hl hp) h

/-- Whenever neither IPv6 nor ARP timers are due at `advancedNow s.now now`, popping an upward
notice via `Link::pull` strictly decreases `owed_up_len`. -/
theorem places_pull_up_decreases_owed_up_when_not_due {s s' : PLink} {now : U64}
    {report : fictionet_interface_packets.ToIp (Slice U8)}
    (hinv : PlacesLinkInv s)
    (hdue : (LinkEffect.advancedNow s.now now).val < s.due.val)
    (harp : (LinkEffect.advancedNow s.now now).val < s.arp_due.val)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s now = ok (.Up report, s')) :
    s'.owed_up_len.val < s.owed_up_len.val := by
  by_cases hq : LinkEffect.Quiet s now
  · rw [Effect.Interface.places_pull_quiet s now hq] at h
    obtain ⟨hbad, _⟩ := Library.ok_pair_inj h; cases hbad
  · rw [LinkEffect.pull_busy Effect.Places.placesMem hq] at h
    cases (LinkEffect.pull_owed_effect Effect.Places.placesMem s now (.Up report) s').mp h with
    | @up _ _ _ _ _ _ start len passes _ _ _ _ hcount hretry =>
      have ht := passes.timers
      have hnot_due : ¬ (LinkEffect.advancedLink s now).now ≥ (LinkEffect.advancedLink s now).due := by
        show ¬ (LinkEffect.advancedNow s.now now).val ≥ s.due.val; omega
      rw [ite_eq_right hnot_due] at ht
      obtain rfl := Library.ok_inj ht
      have ha := passes.arp
      have hnot_arp : ¬ (LinkEffect.advancedLink s now).now ≥ (LinkEffect.advancedLink s now).arp_due := by
        show ¬ (LinkEffect.advancedNow s.now now).val ≥ s.arp_due.val; omega
      rw [ite_eq_right hnot_arp] at ha
      obtain rfl := Library.ok_inj ha
      let popped : PLink :=
        { LinkEffect.advancedLink s now with owed_up_start := start, owed_up_len := len }
      have hpop_eq : s' = popped := by
        cases hmed : (LinkEffect.advancedLink s now).medium with
        | Ip =>
          rw [LinkEffect.retryAfterPop_bare Effect.Places.placesMem (popped := popped) hmed rfl] at hretry
          exact (Library.ok_inj hretry).symm
        | Ethernet =>
          rw [LinkEffect.retryAfterPop_ethernet Effect.Places.placesMem (popped := popped) hmed rfl] at hretry
          split at hretry
          · have hrt0 : (LinkEffect.advancedLink s now).nd.router_told = 0#u128 := hinv.router_told_zero
            rw [places_default_router_zero (LinkEffect.advancedLink s now) (placesLinkInv_copy hinv),
              Std.bind_ok, hrt0] at hretry
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hretry
            exact (Library.ok_inj hretry).symm
          · exact (Library.ok_inj hretry).symm
      rw [hpop_eq]
      change len.val < s.owed_up_len.val
      dsimp only [LinkEffect.advancedLink] at hcount
      omega

end RouterProofs.Top
