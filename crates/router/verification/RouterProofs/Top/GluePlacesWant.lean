import RouterProofs.Top.GluePlacesTimers

/-! # Router `RouterLink` `resolve4`, `resolve6`, and `want` proofs

Proves totality, `PlacesLinkInv`, and clock preservation for
`Link::resolve4`, `discovery::Link::{resolve6_now,resolve6}`, and `Link::want`
on `RouterLink` arenas. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 3. `Link::resolve4`, `discovery::Link::resolve6`, and `Link::want` totality -/

theorem places_arp_group4_ok (s : PLink) (addr : U32) :
    ∃ b, Link.arp_group4 Effect.Places.placesMem s addr = ok b := by
  unfold Link.arp_group4
  have hsh : (addr >>> 28#i32) ⦃ fun _ => True ⦄ := by step
  obtain ⟨i, hi, _⟩ := LinkStationSend.ok_of_spec hsh
  rw [hi, Std.bind_ok]
  by_cases h14 : i = 14#u32
  · exact ⟨true, by simp [h14]⟩
  · simp only [h14, ↓reduceIte]; exact places_broadcast4_ok s addr

theorem places_free_place_ok (s : PLink) (now : U64) :
    ∃ idx, Link.free_place Effect.Places.placesMem s now = ok idx ∧ idx.val ≤ 8 := by
  have h8 : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  have hfe : ∀ (m : Nat) (at_ : Usize), 8 - at_.val = m → at_.val ≤ 8 →
      ∃ idx, Link.first_empty_loop s.neighbours.to_slice at_ = ok idx ∧ idx.val ≤ 8 := by
    intro m; induction m with
    | zero =>
      intro at_ hm hle
      exact ⟨Slice.len s.neighbours.to_slice,
        by rw [Link.first_empty_loop.eq_1, ite_eq_right (by have := Slice.len_val s.neighbours.to_slice; scalar_tac)],
        by rw [Slice.len_val, h8]⟩
    | succ m ih =>
      intro at_ hm hle
      have hlt : at_ < Slice.len s.neighbours.to_slice := by have := Slice.len_val s.neighbours.to_slice; scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
      rw [Link.first_empty_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok]
      cases n.kept with
      | Empty => exact ⟨at_, by simp only [Std.bind_ok, ↓reduceIte], hle⟩
      | Wanted | Unresolved | Resolved =>
        obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih at1 (by scalar_tac) (by scalar_tac)
  have hasref :
      Effect.Places.placesMem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours =
        ok s.neighbours.to_slice :=
    LinkLayerState.array_as_ref_eq s.neighbours
  have hfree : ∀ (at_ : Usize), at_.val < 8 →
      ∃ b, Link.free Effect.Places.placesMem s at_ now = ok b := by
    intro at_ hlt
    unfold Link.free
    obtain ⟨bh, hbh, _⟩ := places_held_ok s at_ now
    rw [hbh, Std.bind_ok]
    cases bh with
    | true => exact ⟨false, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok, hn, Std.bind_ok]
      cases n.kept with
      | Empty => exact ⟨true, rfl⟩
      | Wanted | Unresolved => exact ⟨false, rfl⟩
      | Resolved => exact ⟨_, LinkLayerArp.spaced_spec n.asked now⟩
  have hff : ∀ (m : Nat) (at_ : Usize), 8 - at_.val = m → at_.val ≤ 8 →
      ∃ idx, Link.first_free_loop Effect.Places.placesMem s now 8#usize at_ = ok idx ∧ idx.val ≤ 8 := by
    intro m; induction m with
    | zero =>
      intro at_ hm hle
      exact ⟨8#usize, by rw [Link.first_free_loop.eq_1, ite_eq_right (by scalar_tac)], by decide⟩
    | succ m ih =>
      intro at_ hm hle
      have hlt : at_ < 8#usize := by scalar_tac
      obtain ⟨b, hb⟩ := hfree at_ (by omega)
      rw [Link.first_free_loop.eq_1, ite_eq_left hlt, hb, Std.bind_ok]
      cases b with
      | true => exact ⟨at_, rfl, hle⟩
      | false =>
        obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        simp only [Bool.false_eq_true, ↓reduceIte, hat1, Std.bind_ok]
        exact ih at1 (by scalar_tac) (by scalar_tac)
  unfold Link.free_place Link.first_empty Link.first_free
  obtain ⟨e, he, hele⟩ := hfe 8 0#usize rfl (by decide)
  obtain ⟨f, hf, hfle⟩ := hff 8 0#usize rfl (by decide)
  rw [hasref, Std.bind_ok, he, Std.bind_ok, Effect.Interface.places_neighbours_len_eq, Std.bind_ok]
  by_cases hlt : e < 8#usize
  · exact ⟨e, by rw [ite_eq_left hlt], hele⟩
  · exact ⟨f, by rw [ite_eq_right hlt, Std.bind_ok, hf], hfle⟩

theorem places_oldest_of_ok (s : PLink) (now : U64) (orig : Origin) :
    ∃ idx, Link.oldest_of Effect.Places.placesMem s now orig = ok idx ∧ idx.val ≤ 8 := by
  have h8 : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  have h8len : Slice.len s.neighbours.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, h8]; rfl)
  have hloop : ∀ (m : Nat) (best : Usize) (bu : U64) (at_ : Usize),
      8 - at_.val = m → at_.val ≤ 8 → best.val ≤ 8 →
      ∃ idx, Link.oldest_of_loop now orig s.neighbours.to_slice 8#usize best bu at_ = ok idx ∧ idx.val ≤ 8 := by
    intro m; induction m with
    | zero =>
      intro best bu at_ hm hle hb
      exact ⟨best, by rw [Link.oldest_of_loop.eq_1, ite_eq_right (by scalar_tac)], hb⟩
    | succ m ih =>
      intro best bu at_ hm hle hb
      have hlt : at_ < 8#usize := by scalar_tac
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
      obtain ⟨so, hso⟩ : ∃ so, same_origin n.origin orig = ok so := by
        unfold same_origin; cases n.origin <;> cases orig <;> exact ⟨_, rfl⟩
      obtain ⟨sp, hsp⟩ : ∃ sp, spaced n.asked now = ok sp :=
        ⟨_, LinkLayerArp.spaced_spec n.asked now⟩
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [Link.oldest_of_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok]
      cases n.kept <;> simp only [Std.bind_ok, hso, hsp]
      all_goals
        split
        · simp only [Std.bind_ok, Std.uncurry_apply_pair, hat1]; exact ih at_ n.until at1 (by scalar_tac) (by scalar_tac) hle
        · simp only [Std.bind_ok, Std.uncurry_apply_pair, hat1]; exact ih best bu at1 (by scalar_tac) (by scalar_tac) hb
  unfold Link.oldest_of
  change ∃ idx, (do
    let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
    let cnt := Slice.len nbs
    Link.oldest_of_loop now orig nbs cnt cnt core.num.U64.MAX 0#usize) = ok idx ∧ idx.val ≤ 8
  simp only [LinkLayerState.array_as_ref_eq, h8len, Std.bind_ok]
  exact hloop 8 8#usize core.num.U64.MAX 0#usize rfl (by decide) (by decide)

theorem places_place_for_ok (s : PLink) (now : U64) (orig : Origin) :
    ∃ idx, Link.place_for Effect.Places.placesMem s now orig = ok idx ∧ idx.val ≤ 8 := by
  unfold Link.place_for
  obtain ⟨f, hf, hfle⟩ := places_free_place_ok s now
  obtain ⟨p, hp, hple⟩ := places_oldest_of_ok s now .Peer
  obtain ⟨o, ho, hole⟩ := places_oldest_of_ok s now .Ours
  simp only [Effect.Interface.places_neighbours_len_eq, hf, Std.bind_ok]
  split
  · exact ⟨f, rfl, hfle⟩
  · simp only [hp, Std.bind_ok]
    cases orig <;> simp only [Std.bind_ok, Bool.or_true, Bool.or_false, ↓reduceIte]
    · split
      · exact ⟨p, rfl, hple⟩
      · exact ⟨o, ho, hole⟩
    · exact ⟨p, rfl, hple⟩

theorem places_freed_at_ok (s : PLink) :
    ∃ t, Link.freed_at Effect.Places.placesMem s = ok t := by
  have h8 : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  have hloop : ∀ (m : Nat) (earl : U64) (at_ : Usize), 8 - at_.val = m → at_.val ≤ 8 →
      ∃ t, Link.freed_at_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu s.address
        s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
        s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd
        s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices
        s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral
        s.neighbours.to_slice earl at_ = ok t := by
    intro m; induction m with
    | zero =>
      intro earl at_ hm hle
      exact ⟨earl, by rw [Link.freed_at_loop.eq_1, ite_eq_right (by have := Slice.len_val s.neighbours.to_slice; scalar_tac)]⟩
    | succ m ih =>
      intro earl at_ hm hle
      have hlt : at_ < Slice.len s.neighbours.to_slice := by have := Slice.len_val s.neighbours.to_slice; scalar_tac
      obtain ⟨n1, hn1, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
      obtain ⟨fa, hfa, _⟩ := LinkLayerArp.spaced_from_spec n1.asked
      obtain ⟨bp, hbp⟩ : ∃ bp, pending n1.kept = ok bp := by unfold pending; cases n1.kept <;> exact ⟨_, rfl⟩
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [Link.freed_at_loop.eq_1, ite_eq_left hlt, hn1, Std.bind_ok, hfa, Std.bind_ok, hbp, Std.bind_ok]
      cases bp with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        split <;> (simp only [hat1, Std.bind_ok]; exact ih _ at1 (by scalar_tac) (by scalar_tac))
      | true =>
        simp only [↓reduceIte, lift, Std.bind_ok]
        have hrem : (core.convert.num.FromU64U8.from (core.num.U8.saturating_sub ARP_ATTEMPTS n1.sent)).val ≤ 3 := by
          rw [core.convert.num.FromU64U8.from_val_eq]
          unfold core.num.U8.saturating_sub UScalar.saturating_sub ARP_ATTEMPTS
          change max 0 (3 - n1.sent.val) % 256 ≤ 3
          simp only [Nat.zero_le, max_eq_right]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hrm : RETRY_MS.val = 1000 := by unfold RETRY_MS; decide
        have hmax : U64.max = 2^64 - 1 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
        obtain ⟨rm, hrm_ok, _⟩ := LinkStationSend.ok_of_spec
          (U64.mul_spec (x := core.convert.num.FromU64U8.from (core.num.U8.saturating_sub ARP_ATTEMPTS n1.sent))
            (y := RETRY_MS) (by rw [hrm, hmax]; omega))
        have hrdy : Link.ready_at Effect.Places.placesMem s at_ = ok (LinkEffect.readyTime n1) :=
          (LinkEffect.ready_at_effect Effect.Places.placesMem s at_ _).mpr
            (.ready (LinkLayerState.array_as_ref_eq s.neighbours) hn1)
        have hrdy' : Link.ready_at Effect.Places.placesMem _ at_ = ok (LinkEffect.readyTime n1) := hrdy
        rw [hrm_ok, Std.bind_ok, hrdy', Std.bind_ok]
        by_cases hf1 : n1.failed.until > core.num.U64.saturating_add (LinkEffect.readyTime n1) rm
        · rw [ite_eq_left hf1, Std.bind_ok]
          by_cases hf2 : n1.failed.until < earl
          · rw [ite_eq_left hf2, Std.bind_ok, hat1, Std.bind_ok]
            exact ih _ at1 (by scalar_tac) (by scalar_tac)
          · rw [ite_eq_right hf2, Std.bind_ok, hat1, Std.bind_ok]
            exact ih _ at1 (by scalar_tac) (by scalar_tac)
        · rw [ite_eq_right hf1, Std.bind_ok]
          by_cases hf2 : core.num.U64.saturating_add (LinkEffect.readyTime n1) rm < earl
          · rw [ite_eq_left hf2, Std.bind_ok, hat1, Std.bind_ok]
            exact ih _ at1 (by scalar_tac) (by scalar_tac)
          · rw [ite_eq_right hf2, Std.bind_ok, hat1, Std.bind_ok]
            exact ih _ at1 (by scalar_tac) (by scalar_tac)
  unfold Link.freed_at
  change ∃ t, (do
    let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
    Link.freed_at_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu s.address
      s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
      s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd
      s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices
      s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral nbs core.num.U64.MAX 0#usize) = ok t
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  exact hloop 8 core.num.U64.MAX 0#usize rfl (by decide)

private theorem places_ask_at_ok (s : PLink) (at_ : U64) :
    ∃ s', Link.ask_at Effect.Places.placesMem s at_ = ok s' := by
  unfold Link.ask_at
  by_cases h : at_ = core.num.U64.MAX
  · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by simp [core.num.U64.MAX, U64.rMax]))
    rw [ite_eq_left h, hr, Std.bind_ok]
    by_cases hlt : r < s.arp_due
    · exact ⟨{ s with arp_due := r }, by rw [ite_eq_left hlt]⟩
    · exact ⟨s, by rw [ite_eq_right hlt]⟩
  · rw [ite_eq_right h, Std.bind_ok]
    by_cases hlt : at_ < s.arp_due
    · exact ⟨{ s with arp_due := at_ }, by rw [ite_eq_left hlt]⟩
    · exact ⟨s, by rw [ite_eq_right hlt]⟩

/-- `Link::resolve4` is total and preserves `PlacesLinkInv` and `now` given `neighbour_hint.at < 8`. -/
theorem places_resolve4_ok_inv_now (s : PLink) (now : U64) (addr : U32)
    (hinv : PlacesLinkInv s) (hhint : s.neighbour_hint.at.val < 8) :
    ∃ s', Link.resolve4 Effect.Places.placesMem s now addr = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hok : ∃ s', Link.resolve4 Effect.Places.placesMem s now addr = ok s' := by
    obtain ⟨grp, hgrp⟩ := places_arp_group4_ok s addr
    cases grp with
    | true => exact ⟨s, (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s).mpr (.group hgrp)⟩
    | false =>
      obtain ⟨s0, hdue0, hinv0, hhint0⟩ : ∃ s0, LinkEffect.Resolve4Due Effect.Places.placesMem s now s0 ∧
          PlacesLinkInv s0 ∧ s0.neighbour_hint.at.val < 8 := by
        by_cases hge : now ≥ s.arp_due
        · obtain ⟨s0, hf0, hinv0, _⟩ := places_fail_due_arp_ok_inv_now s now hinv
          have hfr0 := LinkEffect.fail_due_arp_frame Effect.Places.placesMem hf0
          exact ⟨s0, .fail hge hf0, hinv0, by rw [hfr0]; exact hhint⟩
        · exact ⟨s, .skip hge, hinv, hhint⟩
      have hf4 : ∃ b, Link.failed4 Effect.Places.placesMem s0 now addr = ok b := by
        unfold Link.failed4
        have hloop : ∀ (nbs : Slice Neighbour) (m : Nat) (j : Usize), nbs.length - j.val = m → j.val ≤ nbs.length →
            ∃ b, Link.failed4_loop now addr nbs j = ok b := by
          intro nbs m; induction m with
          | zero => intro j _ _; exact ⟨false, by rw [Link.failed4_loop.eq_1, ite_eq_right (by scalar_tac)]⟩
          | succ m ih =>
            intro j hm hj
            have hlt : j < Slice.len nbs := by scalar_tac
            obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs j (by omega))
            obtain ⟨j1, hj1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
            rw [Link.failed4_loop.eq_1, ite_eq_left hlt, hn, Std.bind_ok]
            by_cases he : n.failed.address = addr
            · by_cases hnow : now < n.failed.until
              · exact ⟨true, by simp [he, hnow]⟩
              · simp only [he, ↓reduceIte, hnow, hj1, Std.bind_ok]; exact ih j1 (by scalar_tac) (by scalar_tac)
            · simp only [he, ↓reduceIte, hj1, Std.bind_ok]; exact ih j1 (by scalar_tac) (by scalar_tac)
        change ∃ b, (do let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s0.neighbours; Link.failed4_loop now addr nbs 0#usize) = ok b
        rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
        exact hloop s0.neighbours.to_slice s0.neighbours.to_slice.length 0#usize (by scalar_tac) (by scalar_tac)
      obtain ⟨bf, hbf⟩ := hf4
      cases bf with
      | true => exact ⟨s0, (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s0).mpr (.failed hgrp (.cooling hbf) hdue0)⟩
      | false =>
        obtain ⟨ow, how⟩ := places_owes_failure_ok s0 (.V4 (core.num.U32.to_be_bytes addr)) hinv0
        cases ow with
        | true => exact ⟨s0, (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s0).mpr (.failed hgrp (.owed hbf how) hdue0)⟩
        | false =>
          have hopen : LinkEffect.Resolve4Open Effect.Places.placesMem s0 now addr := ⟨hbf, how⟩
          by_cases haddr0 : s0.addresses_len = 0#usize
          · exact ⟨s0, (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s0).mpr (.unaddressed hgrp hopen haddr0 hdue0)⟩
          · obtain ⟨at_, hat, hatle⟩ := places_place_of_ok_le s0 addr hinv0.neighbours_used_le hhint0
            have htail : ∀ (p : Usize), p.val < 8 →
                LinkEffect.Resolve4Spot Effect.Places.placesMem s0 now at_ 8#usize p →
                ∃ s', LinkEffect.Resolve4Tail Effect.Places.placesMem s0 addr at_ 8#usize p s' := by
              intro p hplt _
              have h8 : s0.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s0.neighbours.property]
              obtain ⟨bef, hbef, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s0.neighbours.to_slice p (by omega))
              have hwr : LinkEffect.Resolve4Credit Effect.Places.placesMem s0 (LinkEffect.pendingAt at_ 8#usize bef) →
                  ∃ s', LinkEffect.Resolve4Tail Effect.Places.placesMem s0 addr at_ 8#usize p s' := by
                intro hcr
                obtain ⟨u1, hu1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
                let s0a : PLink := { s0 with neighbours_used := LinkEffect.grownUsed s0.neighbours_used u1 }
                let s1 : PLink := LinkEffect.forgottenHintLink s0a p
                have hfg : Link.forget_neighbour_hint Effect.Places.placesMem s0a p = ok s1 :=
                  LinkEffect.forget_neighbour_hint_eq Effect.Places.placesMem s0a p
                have h81 : s1.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s1.neighbours.property]
                obtain ⟨⟨n, put⟩, hmut, _, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s1.neighbours.to_slice p (by omega))
                let s2 : PLink :=
                  { s1 with
                    neighbours := LinkLayerState.arrayMutBack s1.neighbours
                      (put (LinkEffect.lookupRow at_ 8#usize (LinkEffect.pendingAt at_ 8#usize bef) addr n)) }
                have h82 : s2.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s2.neighbours.property]
                obtain ⟨n2, hn2, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s2.neighbours.to_slice p (by omega))
                have hrdy : Link.ready_at Effect.Places.placesMem s2 p = ok (LinkEffect.readyTime n2) :=
                  (LinkEffect.ready_at_effect Effect.Places.placesMem s2 p _).mpr
                    (.ready (LinkLayerState.array_as_ref_eq s2.neighbours) hn2)
                obtain ⟨s', hs'⟩ := places_ask_at_ok s2 (LinkEffect.readyTime n2)
                exact ⟨s', .write (LinkLayerState.array_as_ref_eq s0.neighbours) hbef hcr hu1 hfg
                  (LinkLayerState.array_as_mut_eq s1.neighbours) hmut hrdy hs'⟩
              cases hp : LinkEffect.pendingAt at_ 8#usize bef with
              | true => exact hwr (by rw [hp]; exact .pending)
              | false =>
                obtain ⟨cr, hcr⟩ := places_has_resolution_credit_ok s0 false hinv0
                cases cr with
                | true => exact hwr (by rw [hp]; exact .credit hcr)
                | false => exact ⟨s0, .noCredit (LinkLayerState.array_as_ref_eq s0.neighbours) hbef hp hcr⟩
            by_cases hlacks : at_ = 8#usize
            · obtain ⟨p, hp, hple⟩ := places_place_for_ok s0 now .Ours
              by_cases hfull : p = 8#usize
              · obtain ⟨fr, hfr⟩ := places_freed_at_ok s0
                obtain ⟨nx, hnx⟩ := Effect.Interface.places_next_arp_ok s0
                obtain ⟨s', hs'⟩ := places_ask_at_ok { s0 with arp_due := nx } fr
                exact ⟨s', (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s').mpr
                  (.full hgrp hopen haddr0 (Effect.Interface.places_neighbours_len_eq s0) hat hlacks
                    (hfull ▸ hp) hfr hnx hs' hdue0)⟩
              · have hplt : p.val < 8 := by
                  have hne : p.val ≠ 8 := fun h => hfull (UScalar.eq_of_val_eq h); omega
                have hspot : LinkEffect.Resolve4Spot Effect.Places.placesMem s0 now at_ 8#usize p :=
                  .fresh hlacks hp hfull
                obtain ⟨s', ht⟩ := htail p hplt hspot
                exact ⟨s', (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s').mpr
                  (.taken hgrp hopen haddr0 (Effect.Interface.places_neighbours_len_eq s0) hat hspot ht hdue0)⟩
            · obtain ⟨bh, hbh, _⟩ := places_held_ok s0 at_ now
              cases bh with
              | true =>
                exact ⟨s0, (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s0).mpr
                  (.held hgrp hopen haddr0 (Effect.Interface.places_neighbours_len_eq s0) hat hlacks hbh hdue0)⟩
              | false =>
                have hatlt : at_.val < 8 := by
                  have hne : at_.val ≠ 8 := fun h => hlacks (UScalar.eq_of_val_eq h); omega
                have hspot : LinkEffect.Resolve4Spot Effect.Places.placesMem s0 now at_ 8#usize at_ :=
                  .own hlacks hbh
                obtain ⟨s', ht⟩ := htail at_ hatlt hspot
                exact ⟨s', (LinkEffect.resolve4_effect Effect.Places.placesMem s now addr s').mpr
                  (.taken hgrp hopen haddr0 (Effect.Interface.places_neighbours_len_eq s0) hat hspot ht hdue0)⟩
  obtain ⟨s', hs'⟩ := hok
  obtain ⟨hinv', _, hnow'⟩ := places_resolve4_inv_owed_up hinv hs'
  exact ⟨s', hs', hinv', hnow'⟩

/-- `discovery::Link::resolve6_now` is total and preserves `PlacesLinkInv` and `now`. -/
theorem places_resolve6_now_ok_inv_now (s : PLink) (now : U64) (addr : U128)
    (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.resolve6_now Effect.Places.placesMem s now addr = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hok : ∃ s', discovery.Link.resolve6_now Effect.Places.placesMem s now addr = ok s' := by
    have hmcast : ∃ b, nd.is_multicast addr = ok b := by
      unfold nd.is_multicast
      have hsp : (addr >>> 120#i32) ⦃ fun _ => True ⦄ := by step
      obtain ⟨i, hi, _⟩ := LinkStationSend.ok_of_spec hsp
      exact ⟨i = 255#u128, by simp [hi]⟩
    obtain ⟨grp, hgrp⟩ := hmcast
    by_cases hbad : addr = 0#u128 ∨ addr = 1#u128 ∨ grp = true
    · exact ⟨s, (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now addr s).mpr
        (.stays (.unaskable hgrp hbad))⟩
    · push Not at hbad
      obtain ⟨hne0, hne1, hngrp⟩ := hbad
      have hgrp_f : nd.is_multicast addr = ok false := by
        cases grp with | true => exact absurd rfl hngrp | false => exact hgrp
      obtain ⟨at_, hat⟩ : ∃ at_, nd.Nd.place Effect.Places.placesMem s.nd addr = ok at_ := by
        unfold nd.Nd.place
        have h8 : s.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
        change ∃ at_, (do
          let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
          if addr = 0#u128 then ok (Slice.len cache) else nd.Nd.place_loop addr cache 0#usize) = ok at_
        simp only [LinkLayerState.array_as_ref_eq, hne0, ↓reduceIte, Std.bind_ok]
        have hl : ∀ (m : Nat) (j : Usize), 8 - j.val = m → j.val ≤ 8 →
            ∃ idx, nd.Nd.place_loop addr s.nd.cache.to_slice j = ok idx := by
          intro m; induction m with
          | zero => intro j _ _; exact ⟨Slice.len s.nd.cache.to_slice, by rw [nd.Nd.place_loop.eq_1, ite_eq_right (by have := Slice.len_val s.nd.cache.to_slice; scalar_tac)]⟩
          | succ m ih =>
            intro j hm hj
            have hlt : j < Slice.len s.nd.cache.to_slice := by have := Slice.len_val s.nd.cache.to_slice; scalar_tac
            obtain ⟨e, he, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice j (by omega))
            by_cases heq : e.address = addr
            · exact ⟨j, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, he, Std.bind_ok, ite_eq_left heq]⟩
            · obtain ⟨j1, hj1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
              obtain ⟨idx, hidx⟩ := ih j1 (by scalar_tac) (by scalar_tac)
              exact ⟨idx, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, he, Std.bind_ok, ite_eq_right heq, hj1, Std.bind_ok]; exact hidx⟩
        exact hl 8 0#usize rfl (by decide)
      by_cases hlt : at_ < 8#usize
      · exact ⟨s, (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now addr s).mpr
          (.stays (.held hgrp_f hat (Effect.Interface.places_cache_len_eq s.nd) hlt))⟩
      · obtain ⟨ow, how⟩ := places_owes_failure_ok s (.V6 (core.num.U128.to_be_bytes addr)) hinv
        cases ow with
        | true =>
          exact ⟨s, (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now addr s).mpr
            (.stays (.owed hne0 hne1 hgrp_f hat (Effect.Interface.places_cache_len_eq s.nd) hlt how))⟩
        | false =>
          have hwanted : LinkEffect.Resolve6Wanted Effect.Places.placesMem s addr 8#usize :=
            ⟨hne0, hne1, hgrp_f, Effect.Interface.places_cache_len_eq s.nd, ⟨at_, hat, hlt⟩, how⟩
          obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok s.nd hinv.own_len_le
          by_cases hsrc0 : src = 0#u128
          · exact ⟨s, (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now addr s).mpr
              (.stays (.noSource hwanted (hsrc0 ▸ hsrc)))⟩
          · obtain ⟨cr, hcr⟩ := places_has_resolution_credit_ok s true hinv
            cases cr with
            | false =>
              exact ⟨s, (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now addr s).mpr
                (.stays (.noCredit hwanted hsrc hsrc0 hcr))⟩
            | true =>
              have hallow : LinkEffect.Resolve6Allowed Effect.Places.placesMem s addr 8#usize :=
                ⟨hwanted, ⟨src, hsrc, hsrc0⟩, hcr⟩
              obtain ⟨cl, hcl⟩ := places_claim_of_ok s addr .Multicast hinv
              obtain ⟨v, hv, _⟩ := places_nd_victim_ok s cl hinv
              by_cases hfull : v = 8#usize
              · exact ⟨s, (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now addr s).mpr
                  (.stays (.full hallow hcl (hfull ▸ hv)))⟩
              · obtain ⟨s', hs', _, _⟩ := places_apply6_ok_inv_now s now addr
                  (some (LinkEffect.lookupEntry false)) LinkEffect.lookupActions .No hinv
                exact ⟨s', (LinkEffect.resolve6_now_effect Effect.Places.placesMem s now addr s').mpr
                  (.asks hallow hcl hv hfull (places_nd_is_router_false s addr hinv) hs')⟩
  obtain ⟨s', hs'⟩ := hok
  obtain ⟨hinv', hnow'⟩ := places_resolve6_now_inv hinv hs'
  exact ⟨s', hs', hinv', hnow'⟩

/-- `discovery::Link::resolve6` is total and preserves `PlacesLinkInv` and `now`. -/
theorem places_resolve6_ok_inv_now (s : PLink) (now : U64) (addr : U128)
    (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.resolve6 Effect.Places.placesMem s now addr = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  unfold discovery.Link.resolve6
  have hdis : ∃ b, Link.ipv6_disabled Effect.Places.placesMem s = ok b := by
    unfold Link.ipv6_disabled; exact ⟨_, rfl⟩
  have hmcast : ∃ b, nd.is_multicast addr = ok b := by
    unfold nd.is_multicast
    have hsp : (addr >>> 120#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨i, hi, _⟩ := LinkStationSend.ok_of_spec hsp
    exact ⟨i = 255#u128, by simp [hi]⟩
  obtain ⟨dis, hdis⟩ := hdis
  obtain ⟨mc, hmc⟩ := hmcast
  rw [hdis, Std.bind_ok, hmc, Std.bind_ok]
  by_cases hskip : (dis || decide (addr = 0#u128) || decide (addr = 1#u128) || mc) = true
  · exact ⟨s, by rw [ite_eq_left hskip], hinv, rfl⟩
  · rw [ite_eq_right hskip]
    by_cases hdue : now >= s.due
    · obtain ⟨s1, ht, h1inv, h1now⟩ := places_timers_ok_inv_now s now hinv
      obtain ⟨s2, hr, h2inv, h2now⟩ := places_resolve6_now_ok_inv_now s1 now addr h1inv
      exact ⟨s2, by rw [ite_eq_left hdue, ht, Std.bind_ok, hr], h2inv, h2now.trans h1now⟩
    · obtain ⟨s2, hr, h2inv, h2now⟩ := places_resolve6_now_ok_inv_now s now addr hinv
      exact ⟨s2, by rw [ite_eq_right hdue, Std.bind_ok, hr], h2inv, h2now⟩

/-- Complete `want_ok` field of `PollPlacesContract` on `RouterLink` given `neighbour_hint.at < 8`. -/
theorem places_want_ok (l : PLink) (ms : U64) (f : fictionet_interface_packets.Frame U32)
    (hinv : PlacesLinkInv l) (hhint : l.neighbour_hint.at.val < 8) :
    ∃ l',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        Effect.Places.placesMem l ms f = ok l' ∧
      PlacesLinkInv l' ∧ l'.now.val ≤ max l.now.val ms.val := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  cases hm : l.medium with
  | Ip =>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact ⟨{ l with medium := .Ip }, rfl, placesLinkInv_copy hinv, Nat.le_max_left _ _⟩
  | Ethernet =>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      LinkEffect.advance_eq]
    let adv := LinkEffect.advancedLink { l with medium := .Ethernet } ms
    have hadv_inv : PlacesLinkInv adv := placesLinkInv_copy hinv
    have hadv_now : adv.now.val ≤ max l.now.val ms.val := places_advancedNow_le l.now ms
    cases f.next_hop with
    | V4 a =>
      obtain ⟨l', hr, hl'inv, hl'now⟩ :=
        places_resolve4_ok_inv_now adv adv.now (core.num.U32.from_be_bytes a) hadv_inv hhint
      exact ⟨l', by simp only [lift, Std.bind_ok]; exact hr, hl'inv, by rw [hl'now]; exact hadv_now⟩
    | V6 a =>
      obtain ⟨l', hr, hl'inv, hl'now⟩ :=
        places_resolve6_ok_inv_now adv adv.now (core.num.U128.from_be_bytes a) hadv_inv
      exact ⟨l', by simp only [lift, Std.bind_ok]; exact hr, hl'inv, by rw [hl'now]; exact hadv_now⟩

end RouterProofs.Top
