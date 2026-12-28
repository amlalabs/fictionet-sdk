import RouterProofs.Top.GluePlacesEmit
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.ArriveIp
import LinkLayer.Effect.LongestFrame
import LinkLayer.Lemmas.Eth.Arrive
import LinkLayer.Lemmas.Receive.Read.NdpFeed

/-! # Router `Places` `Link::arrive` totality, invariant, and clock proofs

Proves totality, `PlacesLinkInv`, and clock bounds on router `Places` for:
- `Link::{learn,owe,arp,arp_frame}`,
- `ndwire::read`, `nd::Nd::listens`, `discovery::Link::{solicited,advertised,discovery}`
  (with `router_advertised` and `redirected` immediate no-ops since `IS_ROUTER = true`),
- `Link::{client,arrive_short,arrive}`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `Link::{learn,owe,arp,arp_frame}` totality, invariant, and clock -/

private theorem places_ours_ok (s : PLink) (addr : U32) (hlen : s.addresses_len.val ≤ 4) :
    ∃ b, Link.ours Effect.Places.placesMem s addr = ok b := by
  have h4 : s.addresses.to_slice.length = 4 := by simp [Slice.length, Array.val_to_slice, s.addresses.property]
  have hloop : ∀ (m : Nat) (at_ : Usize), s.addresses_len.val - at_.val = m → at_.val ≤ s.addresses_len.val →
      ∃ b, Link.ours_loop s.addresses_len addr s.addresses.to_slice at_ = ok b := by
    intro m; induction m with
    | zero => intro at_ _ _; exact ⟨false, by rw [Link.ours_loop.eq_1, ite_eq_right (by scalar_tac)]⟩
    | succ m ih =>
      intro at_ hm hle
      have hlt : at_ < s.addresses_len := by scalar_tac
      obtain ⟨v, hv, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.addresses.to_slice at_ (by omega))
      rw [Link.ours_loop.eq_1, ite_eq_left hlt, hv, Std.bind_ok]
      by_cases he : v = addr
      · exact ⟨true, by simp [he]⟩
      · obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        simp only [he, ↓reduceIte, hat1, Std.bind_ok]; exact ih at1 (by scalar_tac) (by scalar_tac)
  unfold Link.ours
  change ∃ b, (do
    let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.addresses
    Link.ours_loop s.addresses_len addr sl 0#usize) = ok b
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  exact hloop s.addresses_len.val 0#usize (by scalar_tac) (by scalar_tac)

private theorem places_forget_failure_ok_inv_now (s : PLink) (addr : U32) (hinv : PlacesLinkInv s) :
    ∃ s', Link.forget_failure Effect.Places.placesMem s addr = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hloop : ∀ (m : Nat) (nbs : Slice Neighbour) (at_ : Usize),
      nbs.length - at_.val = m → at_.val ≤ nbs.length →
      ∃ nbs', Link.forget_failure_loop addr nbs at_ = ok nbs' := by
    intro m; induction m with
    | zero => intro nbs at_ _ _; exact ⟨nbs, by rw [Link.forget_failure_loop.eq_1, ite_eq_right (by scalar_tac)]⟩
    | succ m ih =>
      intro nbs at_ hm hle
      have hlt : at_ < Slice.len nbs := by scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs at_ (by omega))
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [Link.forget_failure_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok]
      by_cases he : n.failed.address = addr
      · obtain ⟨⟨n1, put⟩, hmut, _, hput⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec nbs at_ (by omega))
        have hlen' : (put { n1 with failed := NO_NEIGHBOUR.failed }).length = nbs.length := by
          rw [hput]; simp only [Slice.length, Slice.set_val_eq, List.length_set]
        simp only [he, ↓reduceIte, hmut, hat1, Std.bind_ok, Std.uncurry_apply_pair]
        exact ih _ at1 (by scalar_tac) (by scalar_tac)
      · simp only [he, ↓reduceIte, hat1, Std.bind_ok]
        exact ih nbs at1 (by scalar_tac) (by scalar_tac)
  unfold Link.forget_failure
  obtain ⟨nbs1, hnbs1⟩ := hloop s.neighbours.to_slice.length s.neighbours.to_slice 0#usize (by scalar_tac) (by scalar_tac)
  let t := LinkLayerState.arrayMutBack s.neighbours nbs1
  obtain ⟨due, hdue⟩ := Effect.Interface.places_next_arp_ok { s with neighbours := t }
  dsimp only [t] at hdue
  change ∃ s', (do
    let (nbs, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours
    let nbs1 ← Link.forget_failure_loop addr nbs 0#usize
    let t := back nbs1
    let due ← Link.next_arp Effect.Places.placesMem { s with neighbours := t }
    if due < s.arp_due then ok { s with neighbours := t, arp_due := due }
    else ok { s with neighbours := t }) = ok s' ∧ _
  simp only [LinkLayerState.array_as_mut_eq, hnbs1, hdue, Std.bind_ok, Std.uncurry_apply_pair]
  by_cases hlt : due < s.arp_due
  · exact ⟨{ s with neighbours := t, arp_due := due }, by rw [ite_eq_left hlt], placesLinkInv_copy hinv, rfl⟩
  · exact ⟨{ s with neighbours := t }, by rw [ite_eq_right hlt], placesLinkInv_copy hinv, rfl⟩

private theorem places_first_wanted_ok (s : PLink) (now : U64) :
    ∃ idx, Link.first_wanted Effect.Places.placesMem s now = ok idx ∧ idx.val ≤ 8 := by
  have h8 : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  have hloop : ∀ (m : Nat) (at_ : Usize), 8 - at_.val = m → at_.val ≤ 8 →
      ∃ idx, Link.first_wanted_loop now s.neighbours.to_slice at_ = ok idx ∧ idx.val ≤ 8 := by
    intro m; induction m with
    | zero =>
      intro at_ _ _
      exact ⟨Slice.len s.neighbours.to_slice,
        by rw [Link.first_wanted_loop.eq_1, ite_eq_right (by have := Slice.len_val s.neighbours.to_slice; scalar_tac)],
        by rw [Slice.len_val, h8]⟩
    | succ m ih =>
      intro at_ hm hle
      have hlt : at_ < Slice.len s.neighbours.to_slice := by have := Slice.len_val s.neighbours.to_slice; scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [Link.first_wanted_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok]
      cases n.kept with
      | Empty | Unresolved | Resolved =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih at1 (by scalar_tac) (by scalar_tac)
      | Wanted =>
        obtain ⟨sp, hsp⟩ : ∃ sp, spaced n.asked now = ok sp :=
          ⟨_, LinkLayerArp.spaced_spec n.asked now⟩
        simp only [Std.bind_ok, ↓reduceIte, hsp]
        cases sp with
        | true => exact ⟨at_, rfl, hle⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hat1, Std.bind_ok]
          exact ih at1 (by scalar_tac) (by scalar_tac)
  unfold Link.first_wanted
  change ∃ idx, (do
    let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
    Link.first_wanted_loop now nbs 0#usize) = ok idx ∧ idx.val ≤ 8
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  exact hloop 8 0#usize rfl (by decide)

private theorem places_place_to_teach_ok (s : PLink) (now : U64) :
    ∃ idx, Link.place_to_teach Effect.Places.placesMem s now = ok idx ∧ idx.val ≤ 8 := by
  unfold Link.place_to_teach
  obtain ⟨fp, hfp, _⟩ := places_free_place_ok s now
  obtain ⟨fw, hfw, hfwle⟩ := places_first_wanted_ok s now
  obtain ⟨pf, hpf, hpfle⟩ := places_place_for_ok s now .Peer
  simp only [Effect.Interface.places_neighbours_len_eq, hfp, Std.bind_ok]
  split
  · simp only [hfw, Std.bind_ok]
    split
    · exact ⟨fw, rfl, hfwle⟩
    · exact ⟨pf, hpf, hpfle⟩
  · exact ⟨pf, hpf, hpfle⟩

private theorem places_place_to_add_ok (s : PLink) (addr : U32) (now : U64)
    (hinv : PlacesLinkInv s) :
    ∃ idx, Link.place_to_add Effect.Places.placesMem s addr now = ok idx ∧ idx.val ≤ 8 := by
  unfold Link.place_to_add
  by_cases h0 : addr = 0#u32
  · rw [ite_eq_left h0, Effect.Interface.places_neighbours_len_eq]; exact ⟨8#usize, rfl, by decide⟩
  · rw [ite_eq_right h0]
    obtain ⟨bo, hbo⟩ := places_ours_ok s addr hinv.addresses_len_le
    rw [hbo, Std.bind_ok]
    cases bo with
    | true =>
      simp only [↓reduceIte, Effect.Interface.places_neighbours_len_eq]
      exact ⟨8#usize, rfl, by decide⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact places_place_for_ok s now .Peer

theorem places_learn_ok_inv_now (s : PLink) (addr : U32) (link : Std.Array U8 6#usize)
    (now : U64) (ins : Insert) (ann : Announced)
    (hinv : PlacesLinkInv s) (hhint : s.neighbour_hint.at.val < 8) :
    ∃ b s', Link.learn Effect.Places.placesMem s addr link now ins ann = ok (b, s') ∧
      PlacesLinkInv s' ∧ s'.now = s.now ∧ s'.neighbour_hint.at.val < 8 := by
  unfold Link.learn
  obtain ⟨grp, hgrp⟩ := places_arp_group4_ok s addr
  rw [hgrp, Std.bind_ok]
  cases grp with
  | true => exact ⟨false, s, rfl, hinv, rfl, hhint⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok, Effect.Interface.places_neighbours_len_eq]
    obtain ⟨at_, hat, hatle⟩ := places_place_of_ok_le s addr hinv.neighbours_used_le hhint
    obtain ⟨bh, hbh, hbhlt⟩ := places_held_ok s at_ now
    rw [hat, Std.bind_ok, hbh, Std.bind_ok]
    cases bh with
    | true =>
      simp only [↓reduceIte]
      have hatlt := hbhlt rfl
      have h8 : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
      obtain ⟨⟨n, put⟩, hmut, _, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice at_ (by omega))
      have hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 n.link link =
          ok (decide (n.link.val ≠ link.val)) := LinkStationSend.array_ne n.link link
      rw [LinkLayerState.array_as_mut_eq, Std.bind_ok]
      simp only [Std.uncurry_apply_pair, hmut, Std.bind_ok]
      have hcond_step : ∀ (b2 : Bool),
          ∃ b s',
            (do
              let b3 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 n.link link
              if (b2 && b3 && decide (now < core.num.U64.saturating_add n.updated LOCK_MS)) = true then
                ok (true, { s with neighbours := LinkLayerState.arrayMutBack s.neighbours (put n) })
              else do
                let self1 ← Link.remember_neighbour Effect.Places.placesMem
                  { s with
                    neighbours := LinkLayerState.arrayMutBack s.neighbours
                      (put { n with
                        link := link,
                        «until» := core.num.U64.saturating_add now s.keep_ms,
                        updated := now }) } at_
                ok (true, self1)) = ok (b, s') ∧
            PlacesLinkInv s' ∧ s'.now = s.now ∧ s'.neighbour_hint.at.val < 8 := by
        intro b2
        rw [hne, Std.bind_ok]
        by_cases hlock : (b2 && decide (n.link.val ≠ link.val) &&
            decide (now < core.num.U64.saturating_add n.updated LOCK_MS)) = true
        · exact ⟨true, { s with neighbours := LinkLayerState.arrayMutBack s.neighbours (put n) },
            by rw [ite_eq_left hlock], placesLinkInv_copy hinv, rfl, hhint⟩
        · rw [ite_eq_right hlock]
          obtain ⟨s1, hrem, hfr⟩ := places_remember_neighbour_ok
            { s with
              neighbours := LinkLayerState.arrayMutBack s.neighbours
                (put { n with
                  link := link,
                  «until» := core.num.U64.saturating_add now s.keep_ms,
                  updated := now }) } at_ hatlt
          have h1hint : s1.neighbour_hint.at.val < 8 := by
            cases (LinkEffect.remember_neighbour_effect Effect.Places.placesMem _ _ _).mp hrem
            exact hatlt
          exact ⟨true, s1, by rw [hrem, Std.bind_ok], by rw [hfr]; exact placesLinkInv_copy hinv,
            by rw [hfr], h1hint⟩
      cases ann with
      | No => rw [Std.bind_ok]; exact hcond_step true
      | Yes => rw [Std.bind_ok]; exact hcond_step false
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot_no : ∀ (at1 : Usize) (s1 : PLink) (asked : When) (orig : Origin),
          PlacesLinkInv s1 → s1.now = s.now → s1.neighbour_hint.at.val < 8 → at1.val ≤ 8 →
          ∃ b s',
            (if at1 = 8#usize then ok (false, s1)
              else do
                let i ← at1 + 1#usize
                let i1 ← if i > s1.neighbours_used then ok i else ok s1.neighbours_used
                let (sl, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s1.neighbours
                let (n, put) ← Slice.index_mut_usize sl at1
                let self3 ← Link.remember_neighbour Effect.Places.placesMem
                  { s1 with
                    neighbours := back (put { n with
                      kept := Kept.Resolved, address := addr, link := link,
                      «until» := core.num.U64.saturating_add now s.keep_ms,
                      updated := now, sent := 0#u8, want := Want.No, asked := asked, origin := orig }),
                    neighbours_used := i1 } at1
                ok (false, self3)) = ok (b, s') ∧
            PlacesLinkInv s' ∧ s'.now = s.now ∧ s'.neighbour_hint.at.val < 8 := by
        intro at1 s1 asked orig h1inv h1now h1hint hat1le
        by_cases hfull : at1 = 8#usize
        · exact ⟨false, s1, by rw [ite_eq_left hfull], h1inv, h1now, h1hint⟩
        · have hat1lt : at1.val < 8 := by
            have : at1.val ≠ 8 := fun h => hfull (UScalar.eq_of_val_eq h); omega
          have h81 : s1.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s1.neighbours.property]
          obtain ⟨i, hi, hiv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at1) (y := 1#usize) (by scalar_tac))
          set i1 : Usize := if i > s1.neighbours_used then i else s1.neighbours_used
          have hi1 : (if i > s1.neighbours_used then ok i else ok s1.neighbours_used) = ok i1 := by
            dsimp only [i1]; split <;> rfl
          have hi1le : i1.val ≤ 8 := by dsimp only [i1]; split; scalar_tac; exact h1inv.neighbours_used_le
          obtain ⟨⟨n, put⟩, hmut, _, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s1.neighbours.to_slice at1 (by omega))
          let row : Neighbour :=
            { n with
              kept := Kept.Resolved, address := addr, link := link,
              «until» := core.num.U64.saturating_add now s.keep_ms,
              updated := now, sent := 0#u8, want := Want.No, asked := asked, origin := orig }
          let base : PLink :=
            { s1 with
              neighbours := LinkLayerState.arrayMutBack s1.neighbours (put row),
              neighbours_used := i1 }
          obtain ⟨s3, hrem, hfr⟩ := places_remember_neighbour_ok base at1 hat1lt
          dsimp only [base, row] at hrem
          have h3hint : s3.neighbour_hint.at.val < 8 := by
            cases (LinkEffect.remember_neighbour_effect Effect.Places.placesMem _ _ _).mp hrem
            exact hat1lt
          exact ⟨false, s3, by simp only [hfull, ↓reduceIte, hi, hi1, LinkLayerState.array_as_mut_eq,
            hmut, hrem, Std.bind_ok, Std.uncurry_apply_pair],
            by rw [hfr]; exact { h1inv with neighbours_used_le := hi1le },
            by rw [hfr]; exact h1now, h3hint⟩
      have hprep_s1 : ∃ s1 asked orig,
          Link.forget_failure Effect.Places.placesMem s addr = ok s1 ∧
          (if at_ < 8#usize then do
            let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s1.neighbours
            let bef ← Slice.index_usize sl at_
            ok (s1, bef.asked, bef.origin)
          else ok (s1, When.Never, Origin.Peer)) = ok (s1, asked, orig) ∧
          PlacesLinkInv s1 ∧ s1.now = s.now ∧ s1.neighbour_hint.at.val < 8 := by
        obtain ⟨s1, hfg, h1inv, h1now⟩ := places_forget_failure_ok_inv_now s addr hinv
        have h81 : s1.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s1.neighbours.property]
        have h1hint : s1.neighbour_hint.at.val < 8 := by
          unfold Link.forget_failure at hfg
          obtain ⟨⟨_, _⟩, _, hfg⟩ := Library.bind_ok_inv hfg; simp only [Std.uncurry_apply_pair] at hfg
          obtain ⟨_, _, hfg⟩ := Library.bind_ok_inv hfg
          obtain ⟨_, _, hfg⟩ := Library.bind_ok_inv hfg
          split at hfg <;> (obtain rfl := Library.ok_inj hfg; exact hhint)
        by_cases hlt : at_ < 8#usize
        · obtain ⟨bef, hbef, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s1.neighbours.to_slice at_ (by scalar_tac))
          exact ⟨s1, bef.asked, bef.origin, hfg,
            by simp only [hlt, ↓reduceIte, LinkLayerState.array_as_ref_eq, hbef, Std.bind_ok],
            h1inv, h1now, h1hint⟩
        · exact ⟨s1, When.Never, Origin.Peer, hfg, by rw [ite_eq_right hlt], h1inv, h1now, h1hint⟩
      cases ins with
      | No => exact ⟨false, s, by simp only [Std.bind_ok, ↓reduceIte], hinv, rfl, hhint⟩
      | Peer =>
        obtain ⟨s1, asked, orig, hfg, hpre, h1inv, h1now, h1hint⟩ := hprep_s1
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hfg, hpre, Std.uncurry_apply_pair]
        by_cases he : at_ = 8#usize
        · obtain ⟨at1, hat1, hat1le⟩ := places_place_to_add_ok s1 addr now h1inv
          rw [ite_eq_left he, hat1, Std.bind_ok]
          exact hnot_no at1 s1 asked orig h1inv h1now h1hint hat1le
        · rw [ite_eq_right he, Std.bind_ok]
          exact hnot_no at_ s1 asked orig h1inv h1now h1hint hatle
      | Yes =>
        obtain ⟨s1, asked, orig, hfg, hpre, h1inv, h1now, h1hint⟩ := hprep_s1
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hfg, hpre, Std.uncurry_apply_pair]
        by_cases he : at_ = 8#usize
        · obtain ⟨at1, hat1, hat1le⟩ := places_place_to_teach_ok s1 now
          rw [ite_eq_left he, hat1, Std.bind_ok]
          exact hnot_no at1 s1 asked orig h1inv h1now h1hint hat1le
        · rw [ite_eq_right he, Std.bind_ok]
          exact hnot_no at_ s1 asked orig h1inv h1now h1hint hatle

theorem places_owe_ok_inv_now (s : PLink) (item : Owed) (hinv : PlacesLinkInv s) :
    ∃ b s', Link.owe Effect.Places.placesMem s item = ok (b, s') ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have h8 : s.owed.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.owed.property]
  have h8len : Slice.len s.owed.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, h8]; rfl)
  unfold Link.owe
  change ∃ b s', (do
    let (places, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.owed
    let size := Slice.len places
    if s.owed_len < size then do
      let at_ ← s.owed_start + s.owed_len
      let at1 ← if at_ >= size then at_ - size else ok at_
      let places1 ← Slice.update places at1 item
      let i ← s.owed_len + 1#usize
      ok (true, { s with owed := back places1, owed_len := i })
    else ok (false, { s with owed := back places })) = ok (b, s') ∧ _
  simp only [LinkLayerState.array_as_mut_eq, h8len, Std.bind_ok, Std.uncurry_apply_pair]
  by_cases hlt : s.owed_len < 8#usize
  · have hs := hinv.owed_start_lt
    obtain ⟨at_, hat, hatv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s.owed_start) (y := s.owed_len) (by scalar_tac))
    obtain ⟨at1, hat1, hat1lt⟩ : ∃ at1, (if at_ >= 8#usize then at_ - 8#usize else ok at_) = ok at1 ∧ at1.val < 8 := by
      by_cases hge : at_ >= 8#usize
      · obtain ⟨d, hd, hdv⟩ := Library.sub_ok at_ 8#usize (by scalar_tac)
        exact ⟨d, by simp [hge, hd], by scalar_tac⟩
      · exact ⟨at_, by simp [hge], by scalar_tac⟩
    obtain ⟨pl1, hupd, _⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s.owed.to_slice at1 item (by omega))
    obtain ⟨i, hi, hiv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
    exact ⟨true, { s with owed := LinkLayerState.arrayMutBack s.owed pl1, owed_len := i },
      by simp only [hlt, ↓reduceIte, hat, hat1, hupd, hi, Std.bind_ok],
      { hinv with owed_len_le := by scalar_tac }, rfl⟩
  · exact ⟨false, { s with owed := LinkLayerState.arrayMutBack s.owed s.owed.to_slice },
      by simp only [hlt, ↓reduceIte], placesLinkInv_copy hinv, rfl⟩

theorem places_arp_ok_inv_now (s : PLink) (now : U64) (p : Slice U8)
    (hinv : PlacesLinkInv s) (hhint : s.neighbour_hint.at.val < 8) :
    ∃ s', Link.arp Effect.Places.placesMem s now p = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hsix : ∀ (at_ : Usize), at_.val + 6 ≤ p.length → ∃ a, six p at_ = ok a := by
    intro at_ hle; unfold six
    obtain ⟨i0, hi0, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p at_ (by omega))
    obtain ⟨a1, ha1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨i1, hi1, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a1 (by scalar_tac))
    obtain ⟨a2, ha2, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
    obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a2 (by scalar_tac))
    obtain ⟨a3, ha3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 3#usize) (by scalar_tac))
    obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a3 (by scalar_tac))
    obtain ⟨a4, ha4, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 4#usize) (by scalar_tac))
    obtain ⟨i4, hi4, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a4 (by scalar_tac))
    obtain ⟨a5, ha5, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 5#usize) (by scalar_tac))
    obtain ⟨i5, hi5, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a5 (by scalar_tac))
    exact ⟨_, by simp only [hi0, ha1, hi1, ha2, hi2, ha3, hi3, ha4, hi4, ha5, hi5, Std.bind_ok]; rfl⟩
  have hbe32 : ∀ (at_ : Usize), at_.val + 4 ≤ p.length → ∃ v, be32 p at_ = ok v := by
    intro at_ hle; unfold be32
    obtain ⟨i0, hi0, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p at_ (by omega))
    have hs0 : ((UScalar.cast .U32 i0 : U32) <<< 24#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨v0, hv0, _⟩ := LinkStationSend.ok_of_spec hs0
    obtain ⟨a1, ha1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨i1, hi1, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a1 (by scalar_tac))
    have hs1 : ((UScalar.cast .U32 i1 : U32) <<< 16#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨v1, hv1, _⟩ := LinkStationSend.ok_of_spec hs1
    obtain ⟨a2, ha2, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
    obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a2 (by scalar_tac))
    have hs2 : ((UScalar.cast .U32 i2 : U32) <<< 8#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨v2, hv2, _⟩ := LinkStationSend.ok_of_spec hs2
    obtain ⟨a3, ha3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 3#usize) (by scalar_tac))
    obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a3 (by scalar_tac))
    exact ⟨_, by simp only [hi0, lift, hv0, ha1, hi1, hv1, ha2, hi2, hv2, ha3, hi3, Std.bind_ok]; rfl⟩
  unfold Link.arp
  obtain ⟨r, hr, _⟩ := LinkRfc.arp_decode_rfc p
  rw [hr, Std.bind_ok]
  cases r with
  | Err _ => exact ⟨s, rfl, hinv, rfl⟩
  | Ok dec =>
    simp only [Pz.u16_get, Std.bind_ok]
    by_cases hbad : (((LinkPz.num16 dec.header.hardware != 1#u16) ||
        (LinkPz.num16 dec.header.protocol != IPV4)) ||
        (dec.header.hardware_len != 6#u8)) || (dec.header.protocol_len != 4#u8)
    · exact ⟨s, by rw [ite_eq_left hbad], hinv, rfl⟩
    · rw [ite_eq_right hbad]
      have hhl : dec.header.hardware_len.val = 6 := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
        rw [hbad.1.2]; rfl
      have hpl : dec.header.protocol_len.val = 4 := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
        rw [hbad.2]; rfl
      by_cases haddr0 : s.addresses_len = 0#usize
      · exact ⟨s, by rw [ite_eq_left haddr0], hinv, rfl⟩
      · rw [ite_eq_right haddr0]
        have hsp := LinkLayerArp.arp_decode_spans p dec hr
        obtain ⟨sl, hsl⟩ := hsix dec.sender_hardware.start (by have := hsp.2.2.2.2.1; rw [hhl] at this; exact this)
        obtain ⟨b0, hb0, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec sl 0#usize (by scalar_tac))
        simp only [hsl, hb0, lift, LinkStationSend.array_eq, Std.bind_ok]
        by_cases hbadmac : (b0 &&& 1#u8 != 0#u8 || decide (sl.val = (Array.repeat 6#usize 0#u8).val) ||
            decide (sl.val = s.address.val)) = true
        · exact ⟨s, by rw [ite_eq_left hbadmac], hinv, rfl⟩
        · rw [ite_eq_right hbadmac]
          obtain ⟨snd, hsnd⟩ := hbe32 dec.sender_protocol.start (by have := hsp.2.2.2.2.2.2.1; rw [hpl] at this; exact this)
          obtain ⟨tgt, htgt⟩ := hbe32 dec.target_protocol.start (by have := hsp.2.2.2.2.2.2.2.2.1; rw [hpl] at this; exact this)
          obtain ⟨g1, hg1⟩ := places_arp_group4_ok s snd
          obtain ⟨g2, hg2⟩ := places_arp_group4_ok s tgt
          simp only [hsnd, htgt, hg1, Std.bind_ok]
          cases g1 with
          | true => exact ⟨s, rfl, hinv, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hg2, Std.bind_ok]
            cases g2 with
            | true => exact ⟨s, rfl, hinv, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              set ann : Announced := if snd = tgt then .Yes else .No
              have hann : (if snd = tgt then ok Announced.Yes else ok Announced.No) = ok ann := by
                dsimp only [ann]; split <;> rfl
              obtain ⟨m, s1, hl1, h1inv, h1now, h1hint⟩ := places_learn_ok_inv_now s snd sl now .No ann hinv hhint
              obtain ⟨bo, hbo⟩ := places_ours_ok s1 tgt h1inv.addresses_len_le
              simp only [hann, hl1, hbo, Std.bind_ok, Std.uncurry_apply_pair]
              cases bo with
              | false => exact ⟨s1, rfl, h1inv, h1now⟩
              | true =>
                simp only [↓reduceIte]
                obtain ⟨s2, hl2, h2inv, h2now⟩ : ∃ s2,
                    (if m then ok s1 else do
                      let (_, s3) ← Link.learn Effect.Places.placesMem s1 snd sl now .Peer ann
                      ok s3) = ok s2 ∧ PlacesLinkInv s2 ∧ s2.now = s1.now := by
                  cases m with
                  | true => exact ⟨s1, rfl, h1inv, rfl⟩
                  | false =>
                    obtain ⟨_, s3, h3, h3inv, h3now, _⟩ := places_learn_ok_inv_now s1 snd sl now .Peer ann h1inv h1hint
                    exact ⟨s3, by simp only [Bool.false_eq_true, ↓reduceIte, h3, Std.bind_ok, Std.uncurry_apply_pair],
                      h3inv, h3now⟩
                rw [hl2, Std.bind_ok]
                by_cases hop : core.num.U16.from_be_bytes dec.header.operation = 1#u16
                · rw [ite_eq_left hop]
                  obtain ⟨_, s3, howe, h3inv, h3now⟩ := places_owe_ok_inv_now s2
                    (Owed.Arp { operation := 2#u16, target_link := sl, target := snd, sender := tgt }) h2inv
                  exact ⟨s3, by simp only [howe, Std.bind_ok, Std.uncurry_apply_pair],
                    h3inv, h3now.trans (h2now.trans h1now)⟩
                · exact ⟨s2, by rw [ite_eq_right hop], h2inv, h2now.trans h1now⟩

private theorem places_dad_timer_hint {s s' : PLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_timer Effect.Places.placesMem s now at_ = ok s') :
    s'.neighbour_hint = s.neighbour_hint := by
  unfold discovery.Link.dad_timer at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; rfl
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, s1⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain rfl := Library.ok_inj h
    exact (LinkEffect.queue_up_keeps_parts Effect.Places.placesMem
      ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe)).neighbour_hint

private theorem places_give_up_place_hint {s s' : PLink} {evicted : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place Effect.Places.placesMem s evicted = ok (b, s')) :
    s'.neighbour_hint = s.neighbour_hint := by
  cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s evicted b s').mp h with
  | idle => rfl
  | resolving _ _ _ hq =>
    exact (LinkEffect.queue_up_keeps_parts Effect.Places.placesMem hq).neighbour_hint

private theorem places_note_ns_evicted_hint {s s' : PLink} {evicted : nd.Neighbour6}
    (h : discovery.Link.note_ns_evicted Effect.Places.placesMem s evicted = ok s') :
    s'.neighbour_hint = s.neighbour_hint := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h; rfl

private theorem places_forget6_hint {s s' : PLink} {at_ : Usize}
    (h : discovery.Link.forget6 Effect.Places.placesMem s at_ = ok s') :
    s'.neighbour_hint = s.neighbour_hint := by
  unfold discovery.Link.forget6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s1, hnote, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  dsimp only
  exact places_note_ns_evicted_hint hnote

private theorem places_fail_resolution6_hint {s s' : PLink} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 Effect.Places.placesMem s now address = ok s') :
    s'.neighbour_hint = s.neighbour_hint := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨b, s1⟩, hq, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have h1 := (LinkEffect.queue_up_keeps_parts Effect.Places.placesMem hq).neighbour_hint
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact h1
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨s2, hdrop, h⟩ := Library.bind_ok_inv h
    have h2 := (LinkEffect.drop_owed_na_to_keeps_parts Effect.Places.placesMem hdrop).neighbour_hint
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s3, h3run, hpass⟩ := Library.bind_ok_inv h
    have h3 : s3.neighbour_hint = s2.neighbour_hint := by
      split at h3run
      · obtain ⟨_, _, h3run⟩ := Library.bind_ok_inv h3run
        obtain ⟨_, _, h3run⟩ := Library.bind_ok_inv h3run
        obtain ⟨⟨_, _⟩, _, h3run⟩ := Library.bind_ok_inv h3run; simp only [Std.uncurry_apply_pair] at h3run
        obtain ⟨⟨_, _⟩, _, h3run⟩ := Library.bind_ok_inv h3run; simp only [Std.uncurry_apply_pair] at h3run
        exact (LinkEffect.schedule_keeps_parts Effect.Places.placesMem h3run).neighbour_hint
      · obtain rfl := Library.ok_inj h3run; rfl
    have h4 := (LinkEffect.pass_router_keeps_parts Effect.Places.placesMem hpass).neighbour_hint
    exact h4.trans (h3.trans (h2.trans h1))

private theorem places_apply6_hint {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : discovery.Link.apply6 Effect.Places.placesMem s now address after actions confirmed = ok s') :
    s'.neighbour_hint = s.neighbour_hint := by
  have hrt : ∀ {s1}, LinkEffect.Apply6Routers Effect.Places.placesMem s address actions.routers s1 →
      s1.neighbour_hint = s.neighbour_hint := by
    intro s1 hr
    cases hr with
    | keep => rfl
    | remove _ run => exact (LinkEffect.remove_router_keeps_parts Effect.Places.placesMem run).neighbour_hint
  cases LinkEffect.apply6_to_run Effect.Places.placesMem s now address after actions confirmed s' h with
  | unreachable routers _ fail => exact (places_fail_resolution6_hint fail).trans (hrt routers)
  | kept settle rest =>
    have h1 := hrt settle.routers
    cases rest with
    | forget _ hfg => exact (places_forget6_hint hfg).trans h1
    | absent _ | full _ _ _ => exact h1
    | evictRefused _ _ _ _ _ _ _ _ hgive => exact (places_give_up_place_hint hgive).trans h1
    | fresh _ _ _ _ place | update _ place =>
      rcases place with ⟨_, _, evict, _, _, _, finish⟩
      have h3 := (LinkEffect.finish_apply6_keeps_parts Effect.Places.placesMem finish).neighbour_hint
      cases evict with
      | keep => exact h3.trans h1
      | note _ _ hgive hnote =>
        exact h3.trans ((places_note_ns_evicted_hint hnote).trans ((places_give_up_place_hint hgive).trans h1))

private theorem places_unsendable6_hint {s s' : PLink} {now : U64} {place : Usize}
    (h : discovery.Link.unsendable6 Effect.Places.placesMem s now place = ok s') :
    s'.neighbour_hint = s.neighbour_hint := by
  unfold discovery.Link.unsendable6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨⟨b3, s1⟩, hgive, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have h1 := places_give_up_place_hint hgive
    cases b3 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact h1
    | true => simp only [↓reduceIte] at h; exact (places_forget6_hint h).trans h1
  · obtain rfl := Library.ok_inj h; rfl

private theorem places_timers_hint {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.timers Effect.Places.placesMem s now = ok s') :
    s'.neighbour_hint = s.neighbour_hint := by
  have hloop0 : ∀ (k : Nat) (x : PLink) (at_ : Usize) (res),
      x.nd.own_len.val - at_.val = k → at_.val ≤ x.nd.own_len.val →
      PlacesLinkInv x →
      discovery.Link.timers_loop0 Effect.Places.placesMem x now at_ = ok res →
      PlacesLinkInv (LinkEffect.linkOfRow49 res) ∧
        (LinkEffect.linkOfRow49 (M := places.Places) res).neighbour_hint = x.neighbour_hint := by
    intro k; induction k with
    | zero =>
      intro x at_ res _ _ hx hrun
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (by scalar_tac)] at hrun
      obtain rfl := Library.ok_inj hrun; exact ⟨placesLinkInv_copy hx, rfl⟩
    | succ k ih =>
      intro x at_ res _ _ hx hrun
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_left (by scalar_tac)] at hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨x1, hx1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      have h1 : PlacesLinkInv x1 ∧ x1.nd.own_len = x.nd.own_len ∧ x1.neighbour_hint = x.neighbour_hint := by
        split at hx1
        · obtain ⟨hi1, _, ho1⟩ := places_dad_timer_inv hx hx1
          exact ⟨hi1, ho1, places_dad_timer_hint hx1⟩
        · obtain rfl := Library.ok_inj hx1; exact ⟨hx, rfl, rfl⟩
      have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
      obtain ⟨hres, hh⟩ := ih x1 at1 res (by rw [h1.2.1]; omega) (by rw [h1.2.1]; omega) h1.1 hrun
      exact ⟨hres, hh.trans h1.2.2⟩
  have hloop1 : ∀ (k : Nat) (x : PLink) (place : Usize) (res),
      8 - place.val = k → place.val ≤ 8 →
      PlacesLinkInv x →
      discovery.Link.timers_loop1 Effect.Places.placesMem x now place = ok res →
      PlacesLinkInv (LinkEffect.linkOfRow res) ∧
        (LinkEffect.linkOfRow res).neighbour_hint = x.neighbour_hint := by
    intro k; induction k with
    | zero =>
      intro x place res _ _ hx hrun
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hrun
      obtain rfl := Library.ok_inj hrun; exact ⟨placesLinkInv_copy hx, rfl⟩
    | succ k ih =>
      intro x place res _ _ hx hrun
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨x1, hx1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨pl1, hpl1, hrun⟩ := Library.bind_ok_inv hrun
      have h1 : PlacesLinkInv x1 ∧ x1.neighbour_hint = x.neighbour_hint := by
        split at hx1
        · obtain ⟨⟨_, _⟩, _, hx1⟩ := Library.bind_ok_inv hx1; simp only [Std.uncurry_apply_pair] at hx1
          obtain ⟨x2, hx2, hx1⟩ := Library.bind_ok_inv hx1
          have h2 : PlacesLinkInv x2 ∧ x2.neighbour_hint = x.neighbour_hint := by
            split at hx2
            · refine ⟨(places_neighbour_timer_inv hx hx2).1, ?_⟩
              rcases LinkEffect.neighbour_timer_applies hx2 with rfl | ⟨_, _, _, hfg⟩ | ⟨_, _, _, happ⟩
              · rfl
              · exact places_forget6_hint hfg
              · exact places_apply6_hint happ
            · obtain rfl := Library.ok_inj hx2; exact ⟨hx, rfl⟩
          exact ⟨(places_unsendable6_inv h2.1 hx1).1, (places_unsendable6_hint hx1).trans h2.2⟩
        · obtain rfl := Library.ok_inj hx1; exact ⟨hx, rfl⟩
      have hpl1v := Library.add_val hpl1; have hone : (1#usize).val = 1 := rfl
      obtain ⟨hres, hh⟩ := ih x1 pl1 res (by omega) (by omega) h1.1 hrun
      exact ⟨hres, hh.trans h1.2⟩
  have hloop2 : ∀ (k : Nat) (x : PLink) (r : Usize) (res),
      2 - r.val = k → r.val ≤ 2 →
      PlacesLinkInv x →
      discovery.Link.timers_loop2 Effect.Places.placesMem x now r = ok res →
      LinkEffect.linkOfRow res = x := by
    intro k; induction k with
    | zero =>
      intro x r res _ _ _ hrun
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hrun
      obtain rfl := Library.ok_inj hrun; rfl
    | succ k ih =>
      intro x r res _ _ hx hrun
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hrun
      obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
      change Array.Insts.CoreConvertAsRefSlice.as_ref x.nd.routers = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨rt, hrt, hrun⟩ := Library.bind_ok_inv hrun
      have hlen2 : r.val < x.nd.routers.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, x.nd.routers.property]; omega
      obtain ⟨rt', hrt', hrt'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.nd.routers.to_slice r hlen2)
      obtain rfl := Library.ok_inj (hrt.symm.trans hrt')
      have hrt0 : rt.address = 0#u128 := by
        have hget := hx.routers_empty r.val (by omega)
        have hidx : x.nd.routers.val[r.val]? = some rt := by
          have hl : r.val < x.nd.routers.val.length := by simp [x.nd.routers.property]; omega
          rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrt'v.symm
        rw [hidx] at hget; exact Option.some.inj hget
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨x1, hx1, hrun⟩ := Library.bind_ok_inv hrun
      simp only [hrt0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx1
      obtain rfl := Library.ok_inj hx1
      obtain ⟨r1, hr1, hrun⟩ := Library.bind_ok_inv hrun
      have hr1v := Library.add_val hr1; have hone : (1#usize).val = 1 := rfl
      exact ih x r1 res (by omega) (by omega) hx hrun
  obtain ⟨own, cache, routers, _, hl0, hl1, hl2, _, rfl⟩ :=
    LinkEffect.timers_steps Effect.Places.placesMem h
  obtain ⟨h0, hh0⟩ := hloop0 s.nd.own_len.val s 0#usize own (by scalar_tac) (by scalar_tac) hinv hl0
  obtain ⟨h1, hh1⟩ := hloop1 8 (LinkEffect.linkOfRow49 own) 0#usize cache (by decide) (by decide) h0 hl1
  have h2 := hloop2 2 (LinkEffect.linkOfRow cache) 0#usize routers (by decide) (by decide) h1 hl2
  change (LinkEffect.linkOfRow routers).neighbour_hint = s.neighbour_hint
  rw [h2]; exact hh1.trans hh0

private theorem places_asked_by_ok (s : PLink) (p : Slice U8) (hinv : PlacesLinkInv s) :
    ∃ b, Link.asked_by Effect.Places.placesMem s p = ok b := by
  have hbe32 : ∀ (at_ : Usize), at_.val + 4 ≤ p.length → ∃ v, be32 p at_ = ok v := by
    intro at_ hle; unfold be32
    obtain ⟨i0, hi0, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p at_ (by omega))
    have hs0 : ((UScalar.cast .U32 i0 : U32) <<< 24#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨v0, hv0, _⟩ := LinkStationSend.ok_of_spec hs0
    obtain ⟨a1, ha1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨i1, hi1, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a1 (by scalar_tac))
    have hs1 : ((UScalar.cast .U32 i1 : U32) <<< 16#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨v1, hv1, _⟩ := LinkStationSend.ok_of_spec hs1
    obtain ⟨a2, ha2, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
    obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a2 (by scalar_tac))
    have hs2 : ((UScalar.cast .U32 i2 : U32) <<< 8#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨v2, hv2, _⟩ := LinkStationSend.ok_of_spec hs2
    obtain ⟨a3, ha3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 3#usize) (by scalar_tac))
    obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec p a3 (by scalar_tac))
    exact ⟨_, by simp only [hi0, lift, hv0, ha1, hi1, hv1, ha2, hi2, hv2, ha3, hi3, Std.bind_ok]; rfl⟩
  unfold Link.asked_by
  obtain ⟨r, hr, _⟩ := LinkRfc.arp_decode_rfc p
  rw [hr, Std.bind_ok]
  cases r with
  | Err _ => exact ⟨false, rfl⟩
  | Ok dec =>
    simp only [Pz.u16_get, Std.bind_ok]
    by_cases hop : core.num.U16.from_be_bytes dec.header.operation = 1#u16
    · rw [ite_eq_left hop]
      by_cases hpl : dec.header.protocol_len = 4#u8
      · rw [ite_eq_left hpl]
        have hsp := LinkLayerArp.arp_decode_spans p dec hr
        have hplv : dec.header.protocol_len.val = 4 := by rw [hpl]; rfl
        obtain ⟨tgt, htgt⟩ := hbe32 dec.target_protocol.start (by have := hsp.2.2.2.2.2.2.2.2.1; rw [hplv] at this; exact this)
        obtain ⟨bo, hbo⟩ := places_ours_ok s tgt hinv.addresses_len_le
        exact ⟨bo, by rw [htgt, Std.bind_ok, hbo]⟩
      · exact ⟨false, by rw [ite_eq_right hpl]⟩
    · exact ⟨false, by rw [ite_eq_right hop]⟩

theorem places_arp_frame_ok_inv_now (s : PLink) (p : Slice U8)
    (hinv : PlacesLinkInv s) (hhint : s.neighbour_hint.at.val < 8) :
    ∃ s', Link.arp_frame Effect.Places.placesMem s p = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have h8 : s.owed.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.owed.property]
  have h8len : Slice.len s.owed.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, h8]; rfl)
  unfold Link.arp_frame
  change ∃ s', (do
    let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.owed
    let self1 ← if s.owed_len = Slice.len sl then do
      let self2 ← if s.now >= s.due then discovery.Link.timers Effect.Places.placesMem s s.now else ok s
      discovery.Link.prune_owed Effect.Places.placesMem self2 s.now
    else ok s
    let sl1 ← Array.Insts.CoreConvertAsRefSlice.as_ref self1.owed
    if self1.owed_len = Slice.len sl1 then do
      let b ← Link.asked_by Effect.Places.placesMem self1 p
      if b then ok self1
      else Link.arp Effect.Places.placesMem self1 s.now p
    else Link.arp Effect.Places.placesMem self1 s.now p) = ok s' ∧ _
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok, h8len]
  obtain ⟨s1, hs1, h1inv, h1now, h1hint⟩ : ∃ s1,
      (if s.owed_len = 8#usize then do
        let self2 ← if s.now >= s.due then discovery.Link.timers Effect.Places.placesMem s s.now else ok s
        discovery.Link.prune_owed Effect.Places.placesMem self2 s.now
      else ok s) = ok s1 ∧ PlacesLinkInv s1 ∧ s1.now = s.now ∧ s1.neighbour_hint.at.val < 8 := by
    by_cases hfull : s.owed_len = 8#usize
    · simp only [hfull, ↓reduceIte]
      have hpr_hint : ∀ x t y, PlacesLinkInv x → discovery.Link.prune_owed Effect.Places.placesMem x t = ok y →
          y.neighbour_hint = x.neighbour_hint := by
        intro x t y hxinv hp
        unfold discovery.Link.prune_owed at hp
        obtain ⟨x1, hx1, hexp⟩ := Library.bind_ok_inv hp
        have hx1h : x1.neighbour_hint = x.neighbour_hint := by
          split at hx1
          · exact places_timers_hint hxinv hx1
          · obtain rfl := Library.ok_inj hx1; rfl
        exact ((LinkEffect.expire_anycast_owed_keeps_parts Effect.Places.placesMem hexp).neighbour_hint).trans hx1h
      obtain ⟨s2, hs2, h2inv, h2now, h2h⟩ : ∃ s2,
          (if s.now >= s.due then discovery.Link.timers Effect.Places.placesMem s s.now else ok s) = ok s2 ∧
          PlacesLinkInv s2 ∧ s2.now = s.now ∧ s2.neighbour_hint.at.val < 8 := by
        split
        · obtain ⟨s2, ht, h2i, h2n⟩ := places_timers_ok_inv_now s s.now hinv
          exact ⟨s2, ht, h2i, h2n, by rw [places_timers_hint hinv ht]; exact hhint⟩
        · exact ⟨s, rfl, hinv, rfl, hhint⟩
      obtain ⟨s1, hp, h1i, h1n⟩ := places_prune_owed_ok_inv_now s2 s.now h2inv
      exact ⟨s1, by rw [hs2, Std.bind_ok, hp], h1i, h1n.trans h2now, by rw [hpr_hint s2 s.now s1 h2inv hp]; exact h2h⟩
    · exact ⟨s, by simp [hfull], hinv, rfl, hhint⟩
  rw [hs1, Std.bind_ok, LinkLayerState.array_as_ref_eq, Std.bind_ok]
  split
  · obtain ⟨b, hb⟩ := places_asked_by_ok s1 p h1inv
    rw [hb, Std.bind_ok]
    cases b with
    | true => exact ⟨s1, rfl, h1inv, h1now⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s', ha, hinv', hnow'⟩ := places_arp_ok_inv_now s1 s.now p h1inv h1hint
      exact ⟨s', ha, hinv', hnow'.trans h1now⟩
  · obtain ⟨s', ha, hinv', hnow'⟩ := places_arp_ok_inv_now s1 s.now p h1inv h1hint
    exact ⟨s', ha, hinv', hnow'.trans h1now⟩

end RouterProofs.Top
