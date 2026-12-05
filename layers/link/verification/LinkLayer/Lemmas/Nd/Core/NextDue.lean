import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `next_due_loop0_spec`, `ns_ready_at_spec`, `next_due_loop1_spec`, `next_due_loop2_spec`, `next_due_spec`, `remove_router_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqTargetLink_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-! ## Part 3: ND state transitions and API calls -/

/-! ### `next_due` -/

/-- What `next_due_loop0_spec` gives about `d`. -/
structure NextDueLoop0SpecPost (sl : Slice nd.Own) (due : U64) (at' : Usize) (d : Aeneas.Std.U64) : Prop where
  run : discovery.Link.next_due_loop0 due sl at' = ok d
  d_le : d.val ≤ due.val
  bound : (∀ j, at'.val ≤ j → j < sl.val.length → ∀ o, sl.val[j]? = some o → o.state = .Tentative →
      d.val ≤ o.deadline.val)
  found : (d = due ∨ ∃ j, at'.val ≤ j ∧ j < sl.val.length ∧ ∃ o, sl.val[j]? = some o ∧
      o.state = .Tentative ∧ d = o.deadline)

theorem next_due_loop0_spec (sl : Slice nd.Own) (hlen : sl.val.length ≤ 4) :
    ∀ (k : Nat) (due : U64) (at' : Usize), sl.val.length - at'.val = k → at'.val ≤ sl.val.length →
      ∃ d, NextDueLoop0SpecPost sl due at' d := by
  intro k
  induction k with
  | zero =>
    intro due at' hk hle
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hnot : ¬ (at' < sl.len) := by scalar_tac
    exact ⟨due, { run := (by rw [discovery.Link.next_due_loop0.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]),
                  d_le := le_refl _, bound := fun j h1 h2 => by omega, found := Or.inl rfl }⟩
  | succ k ih =>
    intro due at' hk hle
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hlt : at' < sl.len := by scalar_tac
    have hat_lt : at'.val < sl.val.length := by omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at' (by simp [Slice.length]; omega))
    have hget : sl.val[at'.val]? = some o := by rw [List.getElem?_eq_getElem hat_lt, hov]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    have hb_eq : (match o.state with
        | nd.OwnState.Tentative => ok true
        | nd.OwnState.Assigned => ok false
        | nd.OwnState.Duplicate => ok false) = ok (decide (o.state = .Tentative)) := by
      cases o.state <;> rfl
    have hstep : ∃ due1 : U64,
        (if (decide (o.state = .Tentative) && decide (o.deadline < due)) = true then ok o.deadline else ok due) = ok due1 ∧
        due1.val ≤ due.val ∧
        (o.state = .Tentative → due1.val ≤ o.deadline.val) ∧
        (due1 = due ∨ (o.state = .Tentative ∧ due1 = o.deadline)) := by
      by_cases ht : o.state = .Tentative
      · simp only [ht, decide_true, Bool.true_and]
        by_cases hdl : o.deadline < due
        · simp only [hdl, decide_true, ↓reduceIte]
          exact ⟨o.deadline, rfl, by scalar_tac, fun _ => le_refl _, Or.inr ⟨trivial, rfl⟩⟩
        · simp only [hdl, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨due, rfl, le_refl _, fun _ => by scalar_tac, Or.inl rfl⟩
      · simp only [ht, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨due, rfl, le_refl _, fun h => False.elim h, Or.inl rfl⟩
    obtain ⟨due1, hdue1, hle1, hdl1, hcase1⟩ := hstep
    obtain ⟨d, d_post⟩ := ih due1 at1 (by omega) (by omega)
    have hd := d_post.run
    have hd_le := d_post.d_le
    have hd_all := d_post.bound
    have hd_wit := d_post.found
    refine ⟨d, { run := ?_, d_le := by omega, bound := fun j hj1 hj2 o' ho' ht => ?_, found := ?_ }⟩
    · rw [discovery.Link.next_due_loop0.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt), ho, Std.bind_ok]
      refine Eq.trans (congrArg (· >>= _) hb_eq) ?_
      rw [bind_tc_ok]
      refine Eq.trans (congrArg (· >>= _) hdue1) ?_
      simp only [bind_tc_ok, Std.bind_ok, hat1, hd]
    · by_cases hj : j = at'.val
      · subst hj; rw [hget] at ho'; cases ho'; exact Nat.le_trans hd_le (hdl1 ht)
      · exact hd_all j (by omega) hj2 o' ho' ht
    · rcases hd_wit with rfl | ⟨j, hj1, hj2, o', ho', ht, rfl⟩
      · rcases hcase1 with rfl | ⟨ht, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨at'.val, le_refl _, hat_lt, o, hget, ht, rfl⟩
      · exact Or.inr ⟨j, by omega, hj2, o', ho', ht, rfl⟩

theorem ns_ready_at_spec (s : ArrayLink) (ns_spaced_from : When) :
    ∃ r, discovery.Link.ns_ready_at Mem s ns_spaced_from = ok r ∧
      r.val = whenReady ns_spaced_from s.nd.retrans_ms.val := by
  unfold discovery.Link.ns_ready_at
  obtain ⟨r, hr, hrv⟩ := when_ready_at_spec ns_spaced_from s.nd.retrans_ms
  exact ⟨r, hr, by cases h : ns_spaced_from <;> simpa [whenReady, h] using hrv⟩

/-- What `next_due_loop1_spec` gives about `d`. -/
structure NextDueLoop1SpecPost (s : ArrayLink) (due : U64) (place : Usize) (d : Aeneas.Std.U64) : Prop where
  run : discovery.Link.next_due_loop1 Mem
      s.medium s.address s.addresses s.addresses_len s.ipv4_broadcasts s.neighbours s.keep_ms
      s.nd.own s.nd.own_len s.nd.cache s.nd.routers
      s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms
      s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits
      s.nd.loopback s.nd.solicitations s.nd.solicit_at s.nd.random
      s.nd.generation s.nd.dests s.nd.enabled s.nd.enabled_at
      s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next
      s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
      s.owed_up_len s.now s.due s.unheld_since s.arp_due due s.nd.cache.to_slice place = ok d
  d_le : d.val ≤ due.val
  cache_ge : (∀ j, place.val ≤ j → j < 8 → ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 →
      d.val ≤ n.deadline.val ∧
      (n.want_ns ≠ .Nothing →
        d.val ≤ activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)))
  d_wit : (d = due ∨ ∃ j, place.val ≤ j ∧ j < 8 ∧ ∃ n, s.nd.cache.val[j]? = some n ∧ n.address ≠ 0#u128 ∧
      (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
        d.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))))

theorem next_due_loop1_spec (s : ArrayLink) :
    ∀ (k : Nat) (due : U64) (place : Usize), 8 - place.val = k → place.val ≤ 8 →
      ∃ d, NextDueLoop1SpecPost s due place d := by
  intro k
  induction k with
  | zero =>
    intro due place hk hle
    have hlen8 : s.nd.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    have hnot : ¬ (place < 8#usize) := by scalar_tac
    exact ⟨due, { run := (by rw [discovery.Link.next_due_loop1.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]),
                  d_le := le_refl _, cache_ge := fun j h1 h2 => by omega, d_wit := Or.inl rfl }⟩
  | succ k ih =>
    intro due place hk hle
    have hlen8 : s.nd.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    have hlt : place < 8#usize := by scalar_tac
    have hpl8 : place.val < s.nd.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    have hget : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem hpl8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨p1, hp1, hp1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
    have hp1e : p1.val = place.val + 1 := by rw [hp1v, h1v]
    have hstep : ∃ due1 : U64,
        (if n.address != 0#u128 then do
          let due2 ← if n.deadline < due then ok n.deadline else ok due
          let b ← match n.want_ns with
            | nd.Solicit.Nothing => ok true | nd.Solicit.Multicast => ok false | nd.Solicit.Unicast => ok false
          if b then ok due2
          else do
            let i24 ← discovery.Link.ns_ready_at Mem s n.ns_spaced_from
            let ready ← discovery.active_at i24
            if ready < due2 then ok ready else ok due2
        else ok due) = ok due1 ∧
        due1.val ≤ due.val ∧
        (n.address ≠ 0#u128 →
          due1.val ≤ n.deadline.val ∧
          (n.want_ns ≠ .Nothing →
            due1.val ≤ activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))) ∧
        (due1 = due ∨ (n.address ≠ 0#u128 ∧
          (due1 = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
            due1.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))))) := by
      by_cases hnz : n.address ≠ 0#u128
      · have hnzb : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        rw [ite_eq_left_of_eq_true _ _ (eq_true hnzb)]
        have hdue2 : ∃ due2 : U64, (if n.deadline < due then ok n.deadline else ok due) = ok due2 ∧
            due2.val ≤ due.val ∧ due2.val ≤ n.deadline.val ∧ (due2 = due ∨ due2 = n.deadline) := by
          by_cases hdl : n.deadline < due
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hdl)]
            exact ⟨n.deadline, rfl, by scalar_tac, le_refl _, Or.inr rfl⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hdl)]
            exact ⟨due, rfl, le_refl _, by scalar_tac, Or.inl rfl⟩
        obtain ⟨due2, hdue2_eq, hle2_d, hle2_n, hcase2⟩ := hdue2
        rw [hdue2_eq, Std.bind_ok]
        cases hwn : n.want_ns with
        | Nothing =>
          simp only [Std.bind_ok, ↓reduceIte]
          exact ⟨due2, rfl, hle2_d, fun _ => ⟨hle2_n, fun h => absurd rfl h⟩,
            hcase2.imp id (fun h => ⟨hnz, Or.inl h⟩)⟩
        | Multicast | Unicast =>
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨r, hr, hrv⟩ := ns_ready_at_spec s n.ns_spaced_from
          obtain ⟨ready, hready, hreadyv, _⟩ := active_at_val r
          rw [hr, Std.bind_ok, hready, Std.bind_ok]
          have hrv_act : ready.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) := by
            unfold activeAt; rw [hreadyv, hrv]
          by_cases hrlt : ready < due2
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hrlt)]
            exact ⟨ready, rfl, by scalar_tac, fun _ => ⟨by scalar_tac, fun _ => by omega⟩,
              Or.inr ⟨hnz, Or.inr ⟨by simp [hwn], hrv_act⟩⟩⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hrlt)]
            have hle_rd : due2.val ≤ ready.val := by scalar_tac
            exact ⟨due2, rfl, hle2_d, fun _ => ⟨hle2_n, fun _ => by omega⟩,
              hcase2.imp id (fun h => ⟨hnz, Or.inl h⟩)⟩
      · have hnzb : ¬ ((n.address != 0#u128) = true) := by simp [hnz]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnzb)]
        exact ⟨due, rfl, le_refl _, fun h => absurd h hnz, Or.inl rfl⟩
    obtain ⟨due1, hdue1, hle1, hbound1, hcase1⟩ := hstep
    obtain ⟨d, d_post⟩ := ih due1 p1 (by omega) (by omega)
    have hd := d_post.run
    have hd_le := d_post.d_le
    have hd_all := d_post.cache_ge
    have hd_wit := d_post.d_wit
    refine ⟨d, { run := ?_, d_le := by omega, cache_ge := fun j hj1 hj2 n' hn' hnz => ?_, d_wit := ?_ }⟩
    · rw [discovery.Link.next_due_loop1.eq_1, hlen8, ite_eq_left_of_eq_true _ _ (eq_true hlt), hn, Std.bind_ok]
      refine Eq.trans (congrArg (· >>= _) hdue1) ?_
      simp [hp1, hd]
    · by_cases hj : j = place.val
      · subst hj; rw [hget] at hn'; cases hn'
        obtain ⟨hb1, hb2⟩ := hbound1 hnz
        exact ⟨by omega, fun hwn => Nat.le_trans hd_le (hb2 hwn)⟩
      · exact hd_all j (by omega) hj2 n' hn' hnz
    · rcases hd_wit with rfl | ⟨j, hj1, hj2, n', hn', hnz, hwc⟩
      · rcases hcase1 with rfl | ⟨hnz, hwc⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨place.val, le_refl _, by omega, n, hget, hnz, hwc⟩
      · exact Or.inr ⟨j, by omega, hj2, n', hn', hnz, hwc⟩

/-- What `next_due_loop2_spec` gives about `d`. -/
structure NextDueLoop2SpecPost (sl : Slice nd.Router6) (due : U64) (r : Usize) (d : Aeneas.Std.U64) : Prop where
  run : discovery.Link.next_due_loop2 due sl r = ok d
  d_le : d.val ≤ due.val
  routers_ge : (∀ j, r.val ≤ j → j < 2 → ∀ rt, sl.val[j]? = some rt → rt.address ≠ 0#u128 → d.val ≤ rt.until.val)
  d_wit : (d = due ∨ ∃ j, r.val ≤ j ∧ j < 2 ∧ ∃ rt, sl.val[j]? = some rt ∧ rt.address ≠ 0#u128 ∧ d = rt.until)

theorem next_due_loop2_spec (sl : Slice nd.Router6) (hlen : sl.val.length = 2) :
    ∀ (k : Nat) (due : U64) (r : Usize), 2 - r.val = k → r.val ≤ 2 →
      ∃ d, NextDueLoop2SpecPost sl due r d := by
  intro k
  induction k with
  | zero =>
    intro due r hk hle
    have hsl : sl.len.val = 2 := by simp [Slice.len, Slice.length, hlen]
    have hnot : ¬ (r < sl.len) := by scalar_tac
    exact ⟨due, { run := (by rw [discovery.Link.next_due_loop2.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]),
                  d_le := le_refl _, routers_ge := fun j h1 h2 => by omega, d_wit := Or.inl rfl }⟩
  | succ k ih =>
    intro due r hk hle
    have hsl : sl.len.val = 2 := by simp [Slice.len, Slice.length, hlen]
    have hlt : r < sl.len := by scalar_tac
    have hr2 : r.val < sl.val.length := by omega
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl r (by simp [Slice.length]; omega))
    have hget : sl.val[r.val]? = some rt := by rw [List.getElem?_eq_getElem hr2, hrtv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
    have hr1e : r1.val = r.val + 1 := by rw [hr1v, h1v]
    by_cases hcond : ((rt.address != 0#u128) && (rt.until < due)) = true
    · have hrun : ∀ d, discovery.Link.next_due_loop2 rt.until sl r1 = ok d →
          discovery.Link.next_due_loop2 due sl r = ok d := by
        intro d hd
        rw [discovery.Link.next_due_loop2.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt), hrt, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hcond), Std.bind_ok, hr1, Std.bind_ok, hd]
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
      obtain ⟨d, d_post⟩ := ih rt.until r1 (by omega) (by omega)
      have hd_le := d_post.d_le
      have hd_all := d_post.routers_ge
      have hd_wit := d_post.d_wit
      refine ⟨d, { run := hrun d d_post.run, d_le := by scalar_tac,
                   routers_ge := fun j hj1 hj2 rt' hrt' hnz => ?_, d_wit := ?_ }⟩
      · by_cases hj : j = r.val
        · subst hj; rw [hget] at hrt'; cases hrt'; exact hd_le
        · exact hd_all j (by omega) hj2 rt' hrt' hnz
      · rcases hd_wit with rfl | ⟨j, hj1, hj2, rt', hrt', hnz, rfl⟩
        · exact Or.inr ⟨r.val, le_refl _, by omega, rt, hget, hcond.1, rfl⟩
        · exact Or.inr ⟨j, by omega, hj2, rt', hrt', hnz, rfl⟩
    · obtain ⟨d, d_post⟩ := ih due r1 (by omega) (by omega)
      have hd_le := d_post.d_le
      have hd_all := d_post.routers_ge
      have hd_wit := d_post.d_wit
      refine ⟨d, { run := ?_, d_le := hd_le, routers_ge := fun j hj1 hj2 rt' hrt' hnz => ?_, d_wit := ?_ }⟩
      · rw [discovery.Link.next_due_loop2.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt), hrt, Std.bind_ok,
          ite_eq_right_of_eq_false _ _ (eq_false hcond), Std.bind_ok, hr1, Std.bind_ok, d_post.run]
      · by_cases hj : j = r.val
        · subst hj; rw [hget] at hrt'; cases hrt'
          have hge : ¬ (rt.until < due) := fun hc => hcond (by simp [hnz, hc])
          have : due.val ≤ rt.until.val := by scalar_tac
          omega
        · exact hd_all j (by omega) hj2 rt' hrt' hnz
      · rcases hd_wit with rfl | ⟨j, hj1, hj2, rt', hrt', hnz, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, hj2, rt', hrt', hnz, rfl⟩

/-- Exact minimum and `dueBound` characterization of `discovery.Link.next_due`. -/
theorem next_due_spec (s : ArrayLink) (hown : s.nd.own_len.val ≤ 4) :
    ∃ d, discovery.Link.next_due Mem s = ok d ∧
      dueBound { s with due := d } ∧
      (d = s.nd.solicit_at ∨
        (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Tentative ∧ d = o.deadline) ∨
        (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧
          (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
            d.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)))) ∨
        (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ d = r.until)) := by
  unfold discovery.Link.next_due
  obtain ⟨sl, hsl, hsl_val, hsl_len'⟩ := owned_spec s.nd hown
  have hsl_len : sl.val.length = s.nd.own_len.val := by
    rw [hsl_val, List.length_take, own_len_4]; omega
  rw [hsl, Std.bind_ok]
  obtain ⟨d0, next_due_loop0_post⟩ :=
    next_due_loop0_spec sl (by omega) sl.val.length s.nd.solicit_at 0#usize (by simp) (Nat.zero_le _)
  have hd0 := next_due_loop0_post.run
  have hd0_le := next_due_loop0_post.d_le
  have hd0_all := next_due_loop0_post.bound
  have hd0_wit := next_due_loop0_post.found
  rw [hd0, Std.bind_ok, mem_cache_ref, Std.bind_ok]
  obtain ⟨d1, next_due_loop1_post⟩ :=
    next_due_loop1_spec s 8 d0 0#usize (by decide) (by decide)
  have hd1 := next_due_loop1_post.run
  have hd1_le := next_due_loop1_post.d_le
  have hd1_all := next_due_loop1_post.cache_ge
  have hd1_wit := next_due_loop1_post.d_wit
  rw [hd1, Std.bind_ok, mem_routers_ref, Std.bind_ok]
  obtain ⟨d2, next_due_loop2_post⟩ :=
    next_due_loop2_spec s.nd.routers.to_slice (by simp [Array.val_to_slice, routers_len_2]) 2 d1 0#usize (by decide) (by decide)
  have hd2 := next_due_loop2_post.run
  have hd2_le := next_due_loop2_post.d_le
  have hd2_all := next_due_loop2_post.routers_ge
  have hd2_wit := next_due_loop2_post.d_wit
  rw [hd2]
  refine ⟨d2, rfl, ⟨by dsimp only; omega, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi o ho ht
    dsimp only at hi ho ⊢
    have hget : sl.val[i]? = some o := by rw [hsl_val, List.getElem?_take_of_lt hi, ho]
    exact Nat.le_trans (Nat.le_trans hd2_le hd1_le) (hd0_all i (Nat.zero_le _) (by omega) o hget ht)
  · intro n hn hnz
    dsimp only at hn ⊢
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    obtain ⟨h1, h2⟩ := hd1_all j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hnz
    exact ⟨by omega, fun hwn => Nat.le_trans hd2_le (h2 hwn)⟩
  · intro r hr hnz
    dsimp only at hr ⊢
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj2 : j < 2 := by rw [routers_len_2] at hj; exact hj
    exact hd2_all j (Nat.zero_le _) hj2 _ (by simp [Array.val_to_slice, List.getElem?_eq_getElem hj]) hnz
  · rcases hd2_wit with rfl | ⟨j, -, hj2, rt, hrt, hnz, rfl⟩
    · rcases hd1_wit with rfl | ⟨j, -, hj8, n, hn, hnz, hwc⟩
      · rcases hd0_wit with rfl | ⟨j, -, hjl, o, ho, ht, rfl⟩
        · exact Or.inl rfl
        · rw [hsl_val, List.getElem?_take_of_lt (by omega)] at ho
          exact Or.inr (Or.inl ⟨j, by omega, o, ho, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨n, List.mem_of_getElem? hn, hnz, hwc⟩))
    · simp only [Array.val_to_slice] at hrt
      exact Or.inr (Or.inr (Or.inr ⟨rt, List.mem_of_getElem? hrt, hnz, rfl⟩))

/-! ### `remove_router`, `found_duplicate`, `refresh_deadlines`, `router_place`, `router_victim`, `router_lifetime` -/

/-- What `remove_router_loop_spec` gives about `sl'`, `rem'`. -/
structure RemoveRouterLoopSpecPost (router : U128) (sl : Slice nd.Router6) (removed : U64) (at' : Usize) (sl' : Aeneas.Std.Slice fictionet_layer_link.nd.Router6) (rem' : Aeneas.Std.U64) : Prop where
  run : discovery.Link.remove_router_loop router sl removed at' = ok (sl', rem')
  len_eq : sl'.val.length = 2
  slots : (∀ j < 2, sl'.val[j]? =
      if at'.val ≤ j then (sl.val[j]?).map (fun r => if r.address = router then nd.NO_ROUTER6 else r)
      else sl.val[j]?)

theorem remove_router_loop_spec (router : U128) :
    ∀ (k : Nat) (sl : Slice nd.Router6) (removed : U64) (at' : Usize),
      sl.val.length = 2 → 2 - at'.val = k → at'.val ≤ 2 → removed.val ≤ at'.val →
      ∃ sl' rem', RemoveRouterLoopSpecPost router sl removed at' sl' rem' := by
  intro k
  induction k with
  | zero =>
    intro sl removed at' hsl hk hle hrem
    have hlen2 : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, hsl]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    refine ⟨sl, removed, { run := ?_, len_eq := hsl, slots := fun j hj => ?_ }⟩
    · rw [discovery.Link.remove_router_loop.eq_1, hlen2, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hge : ¬ (at'.val ≤ j) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro sl removed at' hsl hk hle hrem
    have hlen2 : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, hsl]
    have hlt : at' < 2#usize := by scalar_tac
    have hat2 : at'.val < sl.val.length := by omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at' (by simp [Slice.length]; omega))
    have hget : sl.val[at'.val]? = some r := by rw [List.getElem?_eq_getElem hat2, hrv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    by_cases heq : r.address = router
    · obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec sl at' nd.NO_ROUTER6 (by simp [Slice.length]; omega))
      obtain ⟨rem1, hrem1, hrem1v⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := removed) (y := 1#u64) (by scalar_tac))
      have hsl1_val : sl1.val = sl.val.set at'.val nd.NO_ROUTER6 := by rw [hsl1v, slice_set_val]
      have hsl1_len : sl1.val.length = 2 := by rw [hsl1_val, List.length_set, hsl]
      obtain ⟨sl', rem', post⟩ := ih sl1 rem1 at1 hsl1_len (by omega) (by omega) (by scalar_tac)
      have hgets := post.slots
      refine ⟨sl', rem', { run := ?_, len_eq := post.len_eq, slots := fun j hj => ?_ }⟩
      · rw [discovery.Link.remove_router_loop.eq_1, hlen2, ite_eq_left_of_eq_true _ _ (eq_true hlt), hr, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true heq), hsl1, Std.bind_ok, hrem1, Std.bind_ok, hat1, Std.bind_ok, post.run]
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)),
            hsl1_val, List.getElem?_set_self hat2, hget]
        simp [heq]
      · by_cases hjgt : at'.val ≤ j
        · have hge1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hge1), ite_eq_left_of_eq_true _ _ (eq_true hjgt),
              hsl1_val, List.getElem?_set_ne (Ne.symm hjeq)]
        · have hlt1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1), ite_eq_right_of_eq_false _ _ (eq_false hjgt),
              hsl1_val, List.getElem?_set_ne (Ne.symm hjeq)]
    · obtain ⟨sl', rem', post⟩ := ih sl removed at1 hsl (by omega) (by omega) (by omega)
      have hgets := post.slots
      refine ⟨sl', rem', { run := ?_, len_eq := post.len_eq, slots := fun j hj => ?_ }⟩
      · rw [discovery.Link.remove_router_loop.eq_1, hlen2, ite_eq_left_of_eq_true _ _ (eq_true hlt), hr, Std.bind_ok,
          ite_eq_right_of_eq_false _ _ (eq_false heq), hat1, Std.bind_ok, post.run]
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)), hget]
        simp [heq]
      · by_cases hjgt : at'.val ≤ j
        · have hge1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hge1), ite_eq_left_of_eq_true _ _ (eq_true hjgt)]
        · have hlt1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1), ite_eq_right_of_eq_false _ _ (eq_false hjgt)]

theorem routers_find?_remove (l : List nd.Router6) (router : U128) (l' : List nd.Router6)
    (hlen : l.length = 2) (hlen' : l'.length = 2)
    (hgets : ∀ j < 2, l'[j]? = (l[j]?).map (fun r => if r.address = router then nd.NO_ROUTER6 else r))
    (a : _root_.Link.Nd.Ip6) :
    (l'.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map (fun r => r.since.val + r.lifetime_ms.val) =
      if a = ip6Of router then none
      else (l.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map (fun r => r.since.val + r.lifetime_ms.val) := by
  have hmap : l' = l.map (fun r => if r.address = router then nd.NO_ROUTER6 else r) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 2
    · rw [hgets j hj, List.getElem?_map]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hlen]; omega)]
  rw [hmap]
  clear hmap hgets hlen hlen' l'
  have hnr0 : nd.NO_ROUTER6.address = 0#u128 := by simp [nd.NO_ROUTER6]
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases ha : a = ip6Of router
    · subst ha
      simp only [↓reduceIte] at ih ⊢
      by_cases hrr : r.address = router
      · simp only [hrr, ↓reduceIte, hnr0, bne_self_eq_false, Bool.false_and, ih, Option.map_none]
      · have hne : ip6Of r.address ≠ ip6Of router := fun e => hrr (ip6Of_inj e)
        simp only [hrr, ↓reduceIte, hne, decide_false, Bool.and_false, ih, Option.map_none]
    · simp only [ha, ↓reduceIte] at ih ⊢
      by_cases hrr : r.address = router
      · have hne : ip6Of router ≠ a := fun e => ha e.symm
        simp only [hrr, ↓reduceIte, hnr0, bne_self_eq_false, Bool.false_and, hne, decide_false, Bool.and_false, ih, Option.map_none]
      · simp only [hrr, ↓reduceIte]
        cases h : (r.address != 0#u128 && decide (ip6Of r.address = a)) <;> simp only [ih, Option.map_some]

/-- What `remove_router_spec` gives about `s'`. -/
structure RemoveRouterSpecPost (s : ArrayLink) (router : U128) (s' : ArrayLink) : Prop where
  run : discovery.Link.remove_router Mem s router = ok s'
  frame : s' = { s with nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests, generation := s'.nd.generation } }
  routers : (∀ j < 2, s'.nd.routers.val[j]? =
      if router = 0#u128 then s.nd.routers.val[j]?
      else (s.nd.routers.val[j]?).map (fun r => if r.address = router then nd.NO_ROUTER6 else r))
  dests : (∀ j < 8, s'.nd.dests.val[j]? =
      if router = 0#u128 then s.nd.dests.val[j]?
      else (s.nd.dests.val[j]?).map (fun d => if d.hop = router then nd.NO_DEST6 else d))

/-- Pure spec for `discovery.Link.remove_router` (updating `routers`, `dests`, `generation`,
no overflow because `generation` uses `wrapping_add`). -/
theorem remove_router_spec (s : ArrayLink) (router : U128) :
    ∃ s', RemoveRouterSpecPost s router s' := by
  by_cases hz : router = 0#u128
  · exact ⟨s, { run := (by unfold discovery.Link.remove_router; rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]),
                frame := rfl, routers := fun j _ => by simp [hz], dests := fun j _ => by simp [hz] }⟩
  · obtain ⟨sl', rem', loop_post⟩ :=
      remove_router_loop_spec router 2 s.nd.routers.to_slice 0#u64 0#usize
        (by simp [Array.val_to_slice, routers_len_2]) (by decide) (by decide) (by decide)
    have hloop := loop_post.run
    have hsl'_len := loop_post.len_eq
    have hgets_r := loop_post.slots
    let n0 : ArrayNd := { s.nd with routers := arrayMutBack s.nd.routers sl' }
    obtain ⟨n1, drop_post⟩ := drop_router_spec n0 router
    have hdrop := drop_post.run
    have hn1_eq := drop_post.frame
    have hdrop_map := drop_post.dests_map
    let s' : ArrayLink := { s with nd := { n1 with generation := core.num.U64.wrapping_add n1.generation rem' } }
    have hn1_r : n1.routers = arrayMutBack s.nd.routers sl' := by rw [hn1_eq]
    have hr_val : s'.nd.routers.val = sl'.val := by
      change n1.routers.val = sl'.val
      rw [hn1_r, arrayMutBack_val s.nd.routers sl' (by rw [hsl'_len]; rfl)]
    refine ⟨s', { run := ?_, frame := ?_, routers := fun j hj => ?_, dests := fun j hj => ?_ }⟩
    · unfold discovery.Link.remove_router
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      simp only [mem_routers_mut, array_as_mut_eq, Std.bind_ok]
      change (do
        let (routers1, removed) ← discovery.Link.remove_router_loop router s.nd.routers.to_slice 0#u64 0#usize
        let n ← nd.Nd.drop_router Mem { s.nd with routers := arrayMutBack s.nd.routers routers1 } router
        let i ← lift (core.num.U64.wrapping_add n.generation removed)
        ok { s with nd := { n with generation := i } }) = ok s'
      rw [hloop, Std.bind_ok]
      change (do let n ← nd.Nd.drop_router Mem n0 router; let i ← lift (core.num.U64.wrapping_add n.generation rem'); ok { s with nd := { n with generation := i } }) = ok s'
      rw [hdrop, Std.bind_ok]; simp only [lift, bind_tc_ok, Std.bind_ok]; rfl
    · change s' = { s with nd := { s.nd with routers := n1.routers, dests := n1.dests, generation := s'.nd.generation } }
      simp only [s']; congr 1; rw [hn1_eq]
    · simp only [hz, ↓reduceIte, hr_val, hgets_r j hj]
      simp [Array.val_to_slice]
    · simp only [hz, ↓reduceIte]
      change n1.dests.val[j]? = _
      rw [hdrop_map hz, List.getElem?_map]

/-- Pure spec for `discovery.Link.found_duplicate` (marks `own[at']` as `Duplicate` with
`deadline = U64.MAX`, increments `generation` with `wrapping_add`, pushes `AddressReport.Duplicate`). -/
theorem found_duplicate_spec (s : ArrayLink) (at' : Usize) (o : nd.Own)
    (hat : at'.val < 4) (ho : s.nd.own.val[at'.val]? = some o)
    (hup_st : s.owed_up_start.val < 32) (hup_len : s.owed_up_len.val ≤ 32) :
    ∃ s', FoundDuplicateSpecPost s at' o s' := by
  have hat_len : at'.val < s.nd.own.val.length := by rw [own_len_4]; exact hat
  obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat))
  have ho0_eq : o0 = o := by
    have h := List.getElem?_eq_getElem hat_len; rw [ho] at h
    simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
  obtain ⟨⟨o1, back1⟩, hmut1, ho1v, hback1⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat))
  have ho1_eq : o1 = o := by
    simp only [Array.val_to_slice] at ho0v ho1v; rw [ho1v, ← ho0v, ho0_eq]
  rw [ho0_eq] at ho0
  rw [ho1_eq] at hmut1
  let t : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (back1 { o with state := .Duplicate })
  have ht_val : t.val = s.nd.own.val.set at'.val { o with state := .Duplicate } := by
    have hb : (back1 { o with state := .Duplicate }).val = s.nd.own.val.set at'.val { o with state := .Duplicate } := by
      rw [hback1, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, own_len_4]; rfl)).trans hb
  obtain ⟨⟨o2, back2⟩, hmut2, ho2v, hback2⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec t.to_slice at' (by simp [Slice.length, Array.val_to_slice, t.property]; exact hat))
  have ho2_eq : o2 = { o with state := .Duplicate } := by
    simp only [Array.val_to_slice] at ho2v
    have hget : t.val[at'.val]'(by rw [t.property]; exact hat) = { o with state := .Duplicate } := by
      simp [ht_val]
    exact ho2v.trans hget
  let t1 : Std.Array nd.Own 4#usize := arrayMutBack t (back2 { o2 with deadline := core.num.U64.MAX })
  have ht1_val : t1.val = s.nd.own.val.set at'.val { o with state := .Duplicate, deadline := core.num.U64.MAX } := by
    have hb : (back2 { o2 with deadline := core.num.U64.MAX }).val =
        t.val.set at'.val { o2 with deadline := core.num.U64.MAX } := by
      rw [hback2, slice_set_val, Array.val_to_slice]
    rw [arrayMutBack_val t _ (by rw [hb, List.length_set, t.property]), hb, ht_val, ho2_eq, List.set_set]
  let s0 : ArrayLink := { s with nd := { s.nd with own := t1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
  obtain ⟨_, s', owe_post⟩ :=
    owe_up_any_spec s0 (OwedUp.Address (.Duplicate o.address false)) hup_st hup_len
  have hs' := owe_post.run
  have hs'_eq := owe_post.frame
  refine ⟨s', { run := ?_, frame := ?_, own_set := ?_, len_le := owe_post.len_le, ring := owe_post.ring }⟩
  · unfold discovery.Link.found_duplicate
    rw [mem_own_ref, Std.bind_ok, ho0, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
    change (do
      let (o1, index_mut_back) ← s.nd.own.to_slice.index_mut_usize at'
      let s2 := index_mut_back { o1 with state := .Duplicate }
      let t_ := arrayMutBack s.nd.own s2
      let (s3, as_mut_back1) ← Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut t_
      let (o2, index_mut_back1) ← s3.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := as_mut_back1 s4
      let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      ok self1) = ok s'
    rw [hmut1, Std.bind_ok]
    change (do
      let (s3, as_mut_back1) ← Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut t
      let (o2, index_mut_back1) ← s3.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := as_mut_back1 s4
      let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      ok self1) = ok s'
    rw [mem_own_mut, array_as_mut_eq, Std.bind_ok]
    change (do
      let (o2, index_mut_back1) ← t.to_slice.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := arrayMutBack t s4
      let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      ok self1) = ok s'
    rw [hmut2, Std.bind_ok]; simp only [lift, bind_tc_ok, Std.bind_ok]
    change (do let (_, self1) ← Link.owe_up Mem s0 (OwedUp.Address (.Duplicate o.address false)); ok self1) = ok s'
    rw [hs', Std.bind_ok]; rfl
  · rw [hs'_eq]
  · have : s'.nd = s0.nd := by rw [hs'_eq]
    rw [this]; exact ht1_val

private theorem bind_pair_ok_nd {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [Std.bind_ok]; rfl

theorem dad_deadline_spec (o : nd.Own) (retrans_ms : U64) :
    ∃ d, discovery.dad_deadline o retrans_ms = ok d ∧ d.val = dadDeadlineVal o retrans_ms := by
  unfold discovery.dad_deadline dadDeadlineVal
  cases hr : o.refused with
  | At t =>
    simp only [lift, Std.bind_ok]
    obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add t retrans_ms)
    refine ⟨dl, hdl, ?_⟩
    rw [hdlv, u64_saturating_add_val]; unfold activeAt; omega
  | Never =>
    by_cases h0 : o.dad.sent = 0#u32
    · have h0v : o.dad.sent.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte, h0v]
      exact ⟨o.deadline, rfl, rfl⟩
    · have h0v : o.dad.sent.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp only [h0, ↓reduceIte, h0v, lift, Std.bind_ok]
      obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add o.last retrans_ms)
      refine ⟨dl, hdl, ?_⟩
      rw [hdlv, u64_saturating_add_val]; unfold activeAt; omega

theorem refresh_deadlines_loop0_spec (retrans_ms : U64) (own_len : Usize) (hlen : own_len.val ≤ 4) :
    ∀ (k : Nat) (arr : Std.Array nd.Own 4#usize) (at' : Usize),
      own_len.val - at'.val = k → at'.val ≤ own_len.val →
      ∃ arr', discovery.Link.refresh_deadlines_loop0 Mem arr retrans_ms own_len at' = ok arr' ∧
        ∀ j < 4, ∀ o, arr.val[j]? = some o →
          ∃ o', arr'.val[j]? = some o' ∧
            o' = { o with deadline := o'.deadline } ∧
            (at'.val ≤ j ∧ j < own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o retrans_ms) ∧
            (¬ (at'.val ≤ j ∧ j < own_len.val ∧ o.state = .Tentative) → o' = o) := by
  intro k
  induction k with
  | zero =>
    intro arr at' hk hle
    rw [discovery.Link.refresh_deadlines_loop0.eq_1]
    have hnot : ¬ (at' < own_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨arr, rfl, fun j hj o ho => ⟨o, ho, rfl, fun h => by omega, fun _ => rfl⟩⟩
  | succ k ih =>
    intro arr at' hk hle
    rw [discovery.Link.refresh_deadlines_loop0.eq_1]
    have hlt : at' < own_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok]
    have hat4 : at'.val < arr.val.length := by
      have h4 : arr.val.length = 4 := arr.property
      omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec arr.to_slice at' (by simp [Slice.length, Array.val_to_slice, arr.property]; omega))
    rw [ho, Std.bind_ok]
    have hget : arr.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem hat4]; simp only [Array.val_to_slice] at hov; rw [hov]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    cases hs : o.state
    case Tentative =>
      have ht : o.state = .Tentative := hs
      simp only [Std.bind_ok]
      obtain ⟨dl, hdl, hdl_val⟩ := dad_deadline_spec { o with state := .Tentative } retrans_ms
      have hdl_val' : dl.val = dadDeadlineVal o retrans_ms := hdl_val
      obtain ⟨⟨o1, back1⟩, hmut1, ho1v, hback1⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec arr.to_slice at' (by simp [Slice.length, Array.val_to_slice, arr.property]; omega))
      have ho1_eq : o1 = o := by simp only [Array.val_to_slice] at hov ho1v; rw [ho1v, ← hov]
      let arr1 : Std.Array nd.Own 4#usize := arrayMutBack arr (back1 { o1 with deadline := dl })
      have harr1_val : arr1.val = arr.val.set at'.val { o with deadline := dl } := by
        have hb : (back1 { o1 with deadline := dl }).val = arr.val.set at'.val { o1 with deadline := dl } := by
          rw [hback1, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val arr _ (by rw [hb, List.length_set, arr.property])).trans (by rw [hb, ho1_eq])
      obtain ⟨arr', harr', hgets⟩ := ih arr1 at1 (by omega) (by omega)
      refine ⟨arr', ?_, fun j hj m hm => ?_⟩
      · simp only [uncurry_apply_pair, ↓reduceIte]
        rw [hdl, Std.bind_ok]
        (try rw [mem_own_mut])
        rw [array_as_mut_eq, bind_pair_ok_nd, hmut1, bind_pair_ok_nd, hat1, Std.bind_ok]
        exact harr'
      · by_cases hjeq : j = at'.val
        · subst hjeq
          rw [hget] at hm; cases hm
          have hm1 : arr1.val[at'.val]? = some { o with deadline := dl } := by
            rw [harr1_val, List.getElem?_set_self hat4]
          obtain ⟨m', hm', hm'_eq, _, hm'_id⟩ := hgets at'.val hj { o with deadline := dl } hm1
          have hmeq : m' = { o with deadline := dl } := hm'_id (by omega)
          subst hmeq
          exact ⟨{ o with deadline := dl }, hm', rfl, fun _ => hdl_val',
            fun h => absurd ⟨le_refl _, by omega, ht⟩ h⟩
        · have hm1 : arr1.val[j]? = some m := by rw [harr1_val, List.getElem?_set_ne (Ne.symm hjeq), hm]
          obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j hj m hm1
          exact ⟨m', hm', hm'_eq, fun ⟨h1, h2, h3⟩ => hupd ⟨by omega, h2, h3⟩,
            fun hnot => hkeep (fun ⟨h1, h2, h3⟩ => hnot ⟨by omega, h2, h3⟩)⟩
    all_goals
      have ht : o.state ≠ .Tentative := by rw [hs]; decide
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hat1]
      obtain ⟨arr', harr', hgets⟩ := ih arr at1 (by omega) (by omega)
      refine ⟨arr', harr', fun j hj m hm => ?_⟩
      obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j hj m hm
      by_cases hjeq : j = at'.val
      · subst hjeq
        rw [hget] at hm; have hmo : m = o := Option.some.inj hm.symm; subst m
        have hmeq : m' = o := hkeep (by omega)
        subst m'
        exact ⟨o, hm', rfl, fun ⟨_, _, h3⟩ => absurd h3 ht, fun _ => rfl⟩
      · exact ⟨m', hm', hm'_eq, fun ⟨h1, h2, h3⟩ => hupd ⟨by omega, h2, h3⟩,
          fun hnot => hkeep (fun ⟨h1, h2, h3⟩ => hnot ⟨by omega, h2, h3⟩)⟩

theorem refresh_deadlines_loop1_spec (retrans_ms reachable_ms : U64) :
    ∀ (k : Nat) (arr : Std.Array nd.Neighbour6 8#usize) (place : Usize),
      8 - place.val = k → place.val ≤ 8 →
      ∃ arr', discovery.Link.refresh_deadlines_loop1 Mem arr retrans_ms reachable_ms 8#usize place = ok arr' ∧
        ∀ j < 8, ∀ n, arr.val[j]? = some n →
          ∃ n', arr'.val[j]? = some n' ∧
            n' = { n with deadline := n'.deadline } ∧
            (place.val ≤ j ∧ n.address ≠ 0#u128 ∧ n.failed = false →
              n'.deadline.val = match n.entry.reach with
                | .Reachable => activeAt (n.since.val + reachable_ms.val)
                | .Delay => activeAt (n.since.val + 5000)
                | .Incomplete | .Probe =>
                    match n.want_ns with | .Nothing => activeAt (n.since.val + retrans_ms.val) | _ => U64.max
                | .Stale => U64.max) ∧
            (¬ (place.val ≤ j ∧ n.address ≠ 0#u128 ∧ n.failed = false) → n' = n) := by
  intro k
  induction k with
  | zero =>
    intro arr place hk hle
    rw [discovery.Link.refresh_deadlines_loop1.eq_1]
    have hnot : ¬ (place < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨arr, rfl, fun j hj n hn => ⟨n, hn, rfl, fun h => by omega, fun _ => rfl⟩⟩
  | succ k ih =>
    intro arr place hk hle
    rw [discovery.Link.refresh_deadlines_loop1.eq_1]
    have hlt : place < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
    have hpl8 : place.val < arr.val.length := by
      have h8 : arr.val.length = 8 := arr.property; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec arr.to_slice place (by simp [Slice.length, Array.val_to_slice, arr.property]; omega))
    rw [hn, Std.bind_ok]
    have hget : arr.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem hpl8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨p1, hp1, hp1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
    have hp1e : p1.val = place.val + 1 := by rw [hp1v, h1v]
    by_cases normal : n.address ≠ 0#u128 ∧ n.failed = false
    · have guard : ((n.address != 0#u128) && decide (¬ n.failed = true)) = true := by simp [normal.1, normal.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true guard)]
      have hdl : ∃ dl : U64,
          (match n.entry.reach with
           | nd.Reach.Incomplete => do
               let b ← match n.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
               if b then let i ← lift (core.num.U64.saturating_add n.since retrans_ms); discovery.active_at i
               else ok core.num.U64.MAX
           | nd.Reach.Reachable => do
               let i ← lift (core.num.U64.saturating_add n.since reachable_ms); discovery.active_at i
           | nd.Reach.Stale => ok core.num.U64.MAX
           | nd.Reach.Delay => do
               let i ← lift (core.num.U64.saturating_add n.since nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i
           | nd.Reach.Probe => do
               let b ← match n.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
               if b then let i ← lift (core.num.U64.saturating_add n.since retrans_ms); discovery.active_at i
               else ok core.num.U64.MAX) = ok dl ∧
          dl.val = match n.entry.reach with
            | .Reachable => activeAt (n.since.val + reachable_ms.val)
            | .Delay => activeAt (n.since.val + 5000)
            | .Incomplete | .Probe =>
                match n.want_ns with | .Nothing => activeAt (n.since.val + retrans_ms.val) | _ => U64.max
            | .Stale => U64.max := by
        cases hrc : n.entry.reach with
        | Stale => exact ⟨core.num.U64.MAX, rfl, u64_max_val⟩
        | Reachable =>
          obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add n.since reachable_ms)
          refine ⟨dl, by simp [lift, hdl], ?_⟩
          dsimp only; rw [hdlv, u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
        | Delay =>
          obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add n.since nd.DELAY_FIRST_PROBE_TIME_MS)
          refine ⟨dl, by simp [lift, hdl], ?_⟩
          dsimp only; rw [hdlv, u64_saturating_add_val]; unfold activeAt
          have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
          have := u64_max_nat; omega
        | Incomplete | Probe =>
          cases hwn : n.want_ns with
          | Nothing =>
            obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add n.since retrans_ms)
            refine ⟨dl, by simp [lift, hdl], ?_⟩
            dsimp only; rw [hdlv, u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
          | Multicast | Unicast =>
            exact ⟨core.num.U64.MAX, by simp, u64_max_val⟩
      obtain ⟨dl, hdl_eq, hdl_val⟩ := hdl
      obtain ⟨⟨n1, back1⟩, hmut1, hn1v, hback1⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec arr.to_slice place (by simp [Slice.length, Array.val_to_slice, arr.property]; omega))
      have hn1_eq : n1 = n := by simp only [Array.val_to_slice] at hnv hn1v; rw [hn1v, ← hnv]
      let arr1 : Std.Array nd.Neighbour6 8#usize := arrayMutBack arr (back1 { n1 with deadline := dl })
      have harr1_val : arr1.val = arr.val.set place.val { n with deadline := dl } := by
        have hb : (back1 { n1 with deadline := dl }).val = arr.val.set place.val { n1 with deadline := dl } := by
          rw [hback1, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val arr _ (by rw [hb, List.length_set, arr.property])).trans (by rw [hb, hn1_eq])
      obtain ⟨arr', harr', hgets⟩ := ih arr1 p1 (by omega) (by omega)
      refine ⟨arr', ?_, fun j hj m hm => ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdl_eq) ?_
        simp [mem_cache_mut, array_as_mut_eq, hmut1, hp1, arr1, harr']
      · by_cases hjeq : j = place.val
        · subst hjeq
          rw [hget] at hm; have hmn : m = n := Option.some.inj hm.symm; subst m
          have hm1 : arr1.val[place.val]? = some { n with deadline := dl } := by
            rw [harr1_val, List.getElem?_set_self hpl8]
          obtain ⟨m', hm', hm'_eq, _, hm'_id⟩ := hgets place.val hj { n with deadline := dl } hm1
          have hmeq : m' = { n with deadline := dl } := hm'_id (by omega)
          subst m'
          exact ⟨{ n with deadline := dl }, hm', rfl, fun _ => hdl_val, fun h => absurd ⟨le_refl _, normal.1, normal.2⟩ h⟩
        · have hm1 : arr1.val[j]? = some m := by rw [harr1_val, List.getElem?_set_ne (Ne.symm hjeq), hm]
          obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j hj m hm1
          exact ⟨m', hm', hm'_eq, fun ⟨hge, hnz, live⟩ => hupd ⟨by omega, hnz, live⟩,
            fun hnot => hkeep (fun ⟨hge, hnz, live⟩ => hnot ⟨by omega, hnz, live⟩)⟩
    · have guard : ¬ (((n.address != 0#u128) && decide (¬ n.failed = true)) = true) := by simpa using normal
      rw [ite_eq_right_of_eq_false _ _ (eq_false guard), hp1, Std.bind_ok]
      obtain ⟨arr', harr', hgets⟩ := ih arr p1 (by omega) (by omega)
      refine ⟨arr', harr', fun j hj m hm => ?_⟩
      obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j hj m hm
      by_cases hjeq : j = place.val
      · subst hjeq
        rw [hget] at hm; have hmn : m = n := Option.some.inj hm.symm; subst m
        have hmeq : m' = n := hkeep (by omega)
        subst m'
        exact ⟨n, hm', rfl, fun ⟨_, hnz, live⟩ => absurd ⟨hnz, live⟩ normal, fun _ => rfl⟩
      · exact ⟨m', hm', hm'_eq, fun ⟨hge, hnz, live⟩ => hupd ⟨by omega, hnz, live⟩,
          fun hnot => hkeep (fun ⟨hge, hnz, live⟩ => hnot ⟨by omega, hnz, live⟩)⟩

/-- Recomputes tentative address deadlines and live Neighbor Cache deadlines using the current
retransmit and reachable parameters. Empty rows and rows in failure cooldown stay unchanged. -/
theorem refresh_deadlines_spec (s : ArrayLink) (hown : s.nd.own_len.val ≤ 4) :
    ∃ s', RefreshDeadlinesSpecPost s s' := by
  obtain ⟨own', hown', hown'_gets⟩ :=
    refresh_deadlines_loop0_spec s.nd.retrans_ms s.nd.own_len hown s.nd.own_len.val s.nd.own 0#usize (by simp) (Nat.zero_le _)
  obtain ⟨cache', hcache', hcache'_gets⟩ :=
    refresh_deadlines_loop1_spec s.nd.retrans_ms s.nd.reachable_ms 8 s.nd.cache 0#usize (by decide) (by decide)
  refine ⟨{ s with nd := { s.nd with own := own', cache := cache' } },
    { run := ?_, frame := rfl, own_deadlines := ?_, cache_deadlines := ?_ }⟩
  · unfold discovery.Link.refresh_deadlines
    rw [hown', Std.bind_ok, cache_len_eq, Std.bind_ok, hcache', Std.bind_ok]
  · intro j hj o ho
    obtain ⟨o', ho', ho'_eq, hupd, hkeep⟩ := hown'_gets j hj o ho
    exact ⟨o', ho', ho'_eq, fun ⟨h1, h2⟩ => hupd ⟨Nat.zero_le _, h1, h2⟩,
      fun hnot => hkeep (fun ⟨_, h1, h2⟩ => hnot ⟨h1, h2⟩)⟩
  · intro j hj n hn
    obtain ⟨n', hn', hn'_eq, hupd, hkeep⟩ := hcache'_gets j hj n hn
    refine ⟨n', hn', hn'_eq, fun ⟨hnz, live⟩ => hupd ⟨Nat.zero_le _, hnz, live⟩, ?_⟩
    intro skipped
    apply hkeep
    rintro ⟨_, hnz, live⟩
    rcases skipped with zero | failed
    · exact hnz zero
    · exact Bool.noConfusion (failed.symm.trans live)

/-- Refreshing reachability timers preserves each retained failure deadline. -/
theorem refresh_deadlines_cooldown {s s' : ArrayLink} {before after : _root_.Link.Calls.NdState}
    (hown : s.nd.own_len.val ≤ 4) (run : discovery.Link.refresh_deadlines Mem s = ok s')
    (inv : NdCooldownInv s.nd.cache.val s.now.val before)
    (kept : after.failedUntil = before.failedUntil) :
    NdCooldownInv s'.nd.cache.val s'.now.val after := by
  obtain ⟨refresh, refresh_deadlines_post⟩ := refresh_deadlines_spec s hown
  have hrun := refresh_deadlines_post.run
  have hframe := refresh_deadlines_post.frame
  have hcache := refresh_deadlines_post.cache_deadlines
  rw [run, ok.injEq] at hrun
  subst refresh
  have hclock : s'.now = s.now := by rw [hframe]
  rw [hclock]
  intro address valid deadline live
  rw [kept, inv address valid deadline live]
  constructor
  · rintro ⟨row, member, same, failed, time⟩
    obtain ⟨i, inside, hrow⟩ := List.getElem_of_mem member
    have hi : i < 8 := by simpa [cache_len_8] using inside
    obtain ⟨row', hrow', _, _, skip⟩ :=
      hcache i hi row (List.getElem?_eq_some_iff.mpr ⟨inside, hrow⟩)
    have exactRow := skip (Or.inr failed)
    rw [exactRow] at hrow'
    exact ⟨row, List.mem_of_getElem? hrow', same, failed, time⟩
  · rintro ⟨row', member, same, failed, time⟩
    obtain ⟨i, inside, hrow'⟩ := List.getElem_of_mem member
    have hi : i < 8 := by simpa [cache_len_8] using inside
    have oldIndex : i < s.nd.cache.val.length := by simpa [cache_len_8] using hi
    let row := s.nd.cache.val[i]
    have hrow : s.nd.cache.val[i]? = some row := List.getElem?_eq_getElem oldIndex
    obtain ⟨row'', hrow'', changes, _, skip⟩ := hcache i hi row hrow
    have eq : row'' = row' := Option.some.inj (hrow''.symm.trans
      (List.getElem?_eq_some_iff.mpr ⟨inside, hrow'⟩))
    subst row''
    have sameFlag := congrArg (fun n : nd.Neighbour6 => n.failed) changes
    change row'.failed = row.failed at sameFlag
    have oldFailed : row.failed = true := sameFlag.symm.trans failed
    have exactRow := skip (Or.inr oldFailed)
    exact ⟨row, List.mem_of_getElem? hrow, exactRow ▸ same, oldFailed, exactRow ▸ time⟩

/-- What `router_place_loop_spec` gives about `idx`. -/
structure RouterPlaceLoopSpecPost (sl : Slice nd.Router6) (router : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.router_place_loop router sl at' = ok idx
  ge : at'.val ≤ idx.val
  le : idx.val ≤ 2
  found : (idx.val < 2 → ∃ r, sl.val[idx.val]? = some r ∧ r.address = router)
  skipped : (∀ j, at'.val ≤ j → j < idx.val → ∀ r, sl.val[j]? = some r → r.address ≠ router)

theorem router_place_loop_spec (sl : Slice nd.Router6) (router : U128) (hlen : sl.val.length = 2) :
    ∀ (k : Nat) (at' : Usize), 2 - at'.val = k → at'.val ≤ 2 →
      ∃ idx, RouterPlaceLoopSpecPost sl router at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hsl : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, hlen]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    have h2v : (2#usize).val = 2 := rfl
    exact ⟨2#usize, { run := (by rw [discovery.Link.router_place_loop.eq_1, hsl, ite_eq_right_of_eq_false _ _ (eq_false hnot)]),
                      ge := by omega, le := by omega, found := fun h => by omega, skipped := fun j h1 h2 => by omega }⟩
  | succ k ih =>
    intro at' hk hle
    have hsl : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, hlen]
    have hlt : at' < 2#usize := by scalar_tac
    have hat2 : at'.val < sl.val.length := by omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at' (by simp [Slice.length]; omega))
    have hget : sl.val[at'.val]? = some r := by rw [List.getElem?_eq_getElem hat2, hrv]
    by_cases heq : r.address = router
    · exact ⟨at', { run := (by rw [discovery.Link.router_place_loop.eq_1, hsl, ite_eq_left_of_eq_true _ _ (eq_true hlt),
                        hr, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true heq)]),
                    ge := le_refl _, le := hle, found := fun _ => ⟨r, hget, heq⟩, skipped := fun j h1 h2 => by omega }⟩
    · have h1v : (1#usize).val = 1 := rfl
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
      obtain ⟨idx, idx_post⟩ := ih at1 (by omega) (by omega)
      have h1 := idx_post.ge
      have h4 := idx_post.skipped
      refine ⟨idx, { run := ?_, ge := by omega, le := idx_post.le, found := idx_post.found,
                     skipped := fun j hj1 hj2 r' hr' => ?_ }⟩
      · rw [discovery.Link.router_place_loop.eq_1, hsl, ite_eq_left_of_eq_true _ _ (eq_true hlt),
          hr, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false heq), hat1, Std.bind_ok, idx_post.run]
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hr'; cases hr'; exact heq
      · exact h4 j (by omega) hj2 r' hr'

end LinkLayerNdCore
