import LinkLayer.Effect.Discovery.RemoveRouter
import LinkLayer.Effect.Discovery.Unsendable6
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

/-! # Neighbor Discovery core proofs for a host's link

This file: `next_due_loop0_spec`, `ns_ready_at_spec`, `next_due_loop1_spec`, `next_due_loop2_spec`, `next_due_spec`, `remove_router_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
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

theorem next_due_loop0_spec (sl : Slice nd.Own) :
    ∀ (k : Nat) (due : U64) (at' : Usize), sl.val.length - at'.val = k → at'.val ≤ sl.val.length →
      ∃ d, NextDueLoop0SpecPost sl due at' d := by
  intro k
  induction k with
  | zero =>
    intro due at' hk hle
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len]
    have hnot : ¬ (at' < sl.len) := by scalar_tac
    exact ⟨due, { run := (by rw [discovery.Link.next_due_loop0.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]),
                  d_le := le_refl _, bound := fun j h1 h2 => by omega, found := Or.inl rfl }⟩
  | succ k ih =>
    intro due at' hk hle
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len]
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

theorem ns_ready_at_spec (s : lm.State) (ns_spaced_from : When) :
    ∃ r, discovery.Link.ns_ready_at lm.mem s ns_spaced_from = ok r ∧
      r.val = whenReady ns_spaced_from s.nd.retrans_ms.val := by
  unfold discovery.Link.ns_ready_at
  obtain ⟨r, hr, hrv⟩ := when_ready_at_spec ns_spaced_from s.nd.retrans_ms
  exact ⟨r, hr, by cases h : ns_spaced_from <;> simpa [whenReady, h] using hrv⟩

theorem unsendable_tentative_at_spec (s : lm.State) (n : nd.Neighbour6) :
    ∃ r, discovery.Link.unsendable_tentative_at lm.mem s n = ok r ∧
      r.val = unsendableTentativeAt s.nd.retrans_ms.val n := by
  obtain ⟨wait, hwait, hwaitv⟩ := LinkEffect.unsendable_wait_spec s.nd.retrans_ms
  obtain ⟨base, hbase, hbasev⟩ := LinkEffect.unsendable_base_spec n
  obtain ⟨ready, hready, hreadyv⟩ := ns_ready_at_spec s n.ns_spaced_from
  unfold discovery.Link.unsendable_tentative_at unsendableTentativeAt
  rw [hwait, Std.bind_ok, hbase, Std.bind_ok]
  simp only [lift, Std.bind_ok, hready]
  by_cases hgt : core.num.U64.saturating_add base wait > ready
  · refine ⟨core.num.U64.saturating_add base wait, by simp [hgt], ?_⟩
    have h1 : (core.num.U64.saturating_add base wait).val = min U64.max (unsendableBaseVal n + unsendableWaitVal s.nd.retrans_ms.val) := by
      rw [Library.u64_saturating_add_val, hbasev, hwaitv]
    have hlt : ready.val < (core.num.U64.saturating_add base wait).val := hgt
    rw [h1] at hlt ⊢; rw [hreadyv] at hlt; omega
  · refine ⟨ready, by simp [hgt], ?_⟩
    have h1 : (core.num.U64.saturating_add base wait).val = min U64.max (unsendableBaseVal n + unsendableWaitVal s.nd.retrans_ms.val) := by
      rw [Library.u64_saturating_add_val, hbasev, hwaitv]
    have hle : (core.num.U64.saturating_add base wait).val ≤ ready.val := by scalar_tac
    rw [h1] at hle; rw [hreadyv] at hle ⊢; omega

/-- What `discovery.Link.ns_due` answers: the timer of the solicitation that row `n` wants. -/
theorem ns_due_spec (s : lm.State) (n : nd.Neighbour6) (small : s.nd.own_len.val ≤ 4) :
    ∃ r, discovery.Link.ns_due lm.mem s n = ok r ∧ r.val = nsDueAt s.nd n := by
  obtain ⟨tested, test, isTested⟩ := has_tentative_spec s.nd small
  obtain ⟨tentAt, htentAt, htentAtv⟩ := unsendable_tentative_at_spec s n
  obtain ⟨dueTent, hactiveTent, hdueTentv, -⟩ := active_at_val tentAt
  obtain ⟨ready, spaced, readyValue⟩ := ns_ready_at_spec s n.ns_spaced_from
  obtain ⟨due, active, dueValue, -⟩ := active_at_val ready
  unfold discovery.Link.ns_due nsDueAt awaitsTest
  rw [assigned_source_eq s.nd small, Std.bind_ok, test, Std.bind_ok, ← isTested]
  by_cases waits : sourceIn (s.nd.own.val.take s.nd.own_len.val) = 0#u128 ∧ tested = true
  · exact ⟨dueTent, by simp [waits, htentAt, hactiveTent], by simp [waits, hdueTentv, htentAtv, activeAt]⟩
  · exact ⟨due, by simp [waits, spaced, active], by simp [waits, dueValue, readyValue, activeAt]⟩

/-- What `next_due_loop1_spec` gives about `d`. -/
structure NextDueLoop1SpecPost (s : lm.State) (due : U64) (place : Usize) (d : Aeneas.Std.U64) : Prop where
  run : discovery.Link.next_due_loop1 lm.mem
      s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms
      s.nd.own s.nd.own_len s.nd.cache s.nd.routers
      s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms
      s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits
      s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces
      s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at
      s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next
      s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
      s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral due s.nd.cache.to_slice place = ok d
  d_le : d.val ≤ due.val
  cache_ge : (∀ j, place.val ≤ j → j < s.nd.cache.val.length → ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 →
      d.val ≤ n.deadline.val ∧
      (n.want_ns ≠ .Nothing →
        d.val ≤ nsDueAt s.nd n))
  d_wit : (d = due ∨ ∃ j, place.val ≤ j ∧ j < s.nd.cache.val.length ∧ ∃ n, s.nd.cache.val[j]? = some n ∧ n.address ≠ 0#u128 ∧
      (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
        d.val = nsDueAt s.nd n)))

theorem next_due_loop1_spec (s : lm.State) (small : s.nd.own_len.val ≤ 4) :
    ∀ (k : Nat) (due : U64) (place : Usize), s.nd.cache.val.length - place.val = k → place.val ≤ s.nd.cache.val.length →
      ∃ d, NextDueLoop1SpecPost s due place d := by
  intro k
  induction k with
  | zero =>
    intro due place hk hle
    have hnot : ¬ (place < s.nd.cache.to_slice.len) := by scalar_tac
    exact ⟨due, { run := (by rw [discovery.Link.next_due_loop1.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]),
                  d_le := le_refl _, cache_ge := fun j h1 h2 => by omega, d_wit := Or.inl rfl }⟩
  | succ k ih =>
    intro due place hk hle
    have hlt : place < s.nd.cache.to_slice.len := by scalar_tac
    have hpl8 : place.val < s.nd.cache.val.length := by omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, cache_slice_val]; omega))
    have hget : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem hpl8]; simp only [cache_slice_val] at hnv; rw [hnv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨p1, hp1, hp1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
    have hp1e : p1.val = place.val + 1 := by rw [hp1v, h1v]
    have hstep : ∃ due1 : U64,
        (if n.address != 0#u128 then do
          let due2 ← if n.deadline < due then ok n.deadline else ok due
          let (wanted, b) ← match n.want_ns with
            | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
            | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
            | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
          if b then ok due2
          else do
            let ready ← discovery.Link.ns_due lm.mem s { n with want_ns := wanted }
            if ready < due2 then ok ready else ok due2
        else ok due) = ok due1 ∧
        due1.val ≤ due.val ∧
        (n.address ≠ 0#u128 →
          due1.val ≤ n.deadline.val ∧
          (n.want_ns ≠ .Nothing →
            due1.val ≤ nsDueAt s.nd n)) ∧
        (due1 = due ∨ (n.address ≠ 0#u128 ∧
          (due1 = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
            due1.val = nsDueAt s.nd n)))) := by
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
        simp only [show ∀ wanted, discovery.Link.ns_due lm.mem s { n with want_ns := wanted } = discovery.Link.ns_due lm.mem s n
          from fun _ => by unfold discovery.Link.ns_due discovery.Link.unsendable_tentative_at discovery.unsendable_base; rfl]
        cases hwn : n.want_ns with
        | Nothing =>
          simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
          exact ⟨due2, rfl, hle2_d, fun _ => ⟨hle2_n, fun h => absurd rfl h⟩,
            hcase2.imp id (fun h => ⟨hnz, Or.inl h⟩)⟩
        | Multicast | Unicast =>
          simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ready, hready, hrv_act⟩ := ns_due_spec s n small
          rw [hready, Std.bind_ok]
          by_cases hrlt : ready < due2
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hrlt)]
            exact ⟨ready, rfl, by scalar_tac, fun _ => ⟨by scalar_tac, fun _ => by omega⟩,
              Or.inr ⟨hnz, Or.inr ⟨by simp, hrv_act⟩⟩⟩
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
    · rw [discovery.Link.next_due_loop1.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt), hn, Std.bind_ok]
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
    have hsl : sl.len.val = 2 := by simp [Slice.len, hlen]
    have hnot : ¬ (r < sl.len) := by scalar_tac
    exact ⟨due, { run := (by rw [discovery.Link.next_due_loop2.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]),
                  d_le := le_refl _, routers_ge := fun j h1 h2 => by omega, d_wit := Or.inl rfl }⟩
  | succ k ih =>
    intro due r hk hle
    have hsl : sl.len.val = 2 := by simp [Slice.len, hlen]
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
theorem next_due_spec (s : lm.State) (hown : s.nd.own_len.val ≤ 4) :
    ∃ d, discovery.Link.next_due lm.mem s = ok d ∧
      dueBound { s with due := d } ∧
      (d = s.nd.solicit_at ∨
        (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Tentative ∧ d = o.deadline) ∨
        (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧
          (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
            d.val = nsDueAt s.nd n))) ∨
        (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ d = r.until)) := by
  unfold discovery.Link.next_due
  obtain ⟨sl, hsl, hsl_val, hsl_len'⟩ := owned_spec s.nd hown
  have hsl_len : sl.val.length = s.nd.own_len.val := by
    rw [hsl_val, List.length_take, own_len_4]; omega
  rw [hsl, Std.bind_ok]
  obtain ⟨d0, next_due_loop0_post⟩ :=
    next_due_loop0_spec sl sl.val.length s.nd.solicit_at 0#usize (by simp) (Nat.zero_le _)
  have hd0 := next_due_loop0_post.run
  have hd0_le := next_due_loop0_post.d_le
  have hd0_all := next_due_loop0_post.bound
  have hd0_wit := next_due_loop0_post.found
  rw [hd0, Std.bind_ok, mem_cache_ref, Std.bind_ok]
  obtain ⟨d1, next_due_loop1_post⟩ :=
    next_due_loop1_spec s hown s.nd.cache.val.length d0 0#usize (by simp) (by simp)
  have hd1 := next_due_loop1_post.run
  have hd1_le := next_due_loop1_post.d_le
  have hd1_all := next_due_loop1_post.cache_ge
  have hd1_wit := next_due_loop1_post.d_wit
  rw [hd1, Std.bind_ok, mem_routers_ref, Std.bind_ok]
  obtain ⟨d2, next_due_loop2_post⟩ :=
    next_due_loop2_spec s.nd.routers.to_slice (by simp [Array.val_to_slice]) 2 d1 0#usize (by decide) (by decide)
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
    have hj8 : j < s.nd.cache.val.length := hj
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
    have hlen2 : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hsl]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    refine ⟨sl, removed, { run := ?_, len_eq := hsl, slots := fun j hj => ?_ }⟩
    · rw [discovery.Link.remove_router_loop.eq_1, hlen2, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hge : ¬ (at'.val ≤ j) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro sl removed at' hsl hk hle hrem
    have hlen2 : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hsl]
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
  have hnr0 : nd.NO_ROUTER6.address = 0#u128 := by simp [LinkEffect.no_router6_eq]
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases ha : a = ip6Of router
    · subst ha
      simp only [↓reduceIte] at ih ⊢
      by_cases hrr : r.address = router
      · simp only [hrr, ↓reduceIte, hnr0, bne_self_eq_false, Bool.false_and, ih]
      · have hne : ip6Of r.address ≠ ip6Of router := fun e => hrr (ip6Of_inj e)
        simp only [hrr, ↓reduceIte, hne, decide_false, Bool.and_false, ih]
    · simp only [ha, ↓reduceIte] at ih ⊢
      by_cases hrr : r.address = router
      · have hne : ip6Of router ≠ a := fun e => ha e.symm
        simp only [hrr, ↓reduceIte, hnr0, bne_self_eq_false, Bool.false_and, hne, decide_false, Bool.and_false, ih]
      · simp only [hrr, ↓reduceIte]
        cases h : (r.address != 0#u128 && decide (ip6Of r.address = a)) <;> simp only [ih, Option.map_some]

/-- What `remove_router_spec` gives about `s'`. -/
structure RemoveRouterSpecPost (s : lm.State) (router : U128) (s' : lm.State) : Prop where
  run : discovery.Link.remove_router lm.mem s router = ok s'
  frame : s' = { s with
    nd := { s.nd with
      routers := s'.nd.routers
      dests := s'.nd.dests
      generation := s'.nd.generation
      router_told := s'.nd.router_told }
    owed_up := s'.owed_up
    owed_up_len := s'.owed_up_len }
  len_le : s'.owed_up_len.val ≤ s'.owed_up.val.length
  /-- The address zero is no router: nothing changes. -/
  zero : router = 0#u128 → s' = s
  /-- Otherwise the router list changed (`routers_changed`) after the router
  and the destinations through it were taken off. -/
  changed : router ≠ 0#u128 → ∃ count, RoutersChangedPost
    { s with nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests } } count s'
  routers : (∀ j < 2, s'.nd.routers.val[j]? =
      if router = 0#u128 then s.nd.routers.val[j]?
      else (s.nd.routers.val[j]?).map (fun r => if r.address = router then nd.NO_ROUTER6 else r))
  dests : (∀ j < 8, s'.nd.dests.val[j]? =
      if router = 0#u128 then s.nd.dests.val[j]?
      else (s.nd.dests.val[j]?).map (fun d => if d.hop = router then nd.NO_DEST6 else d))

/-- Removing a router updates its slots, invalidates destinations using it, and records any newly selected router. -/
theorem remove_router_spec (s : lm.State) (router : U128)
    (head : s.owed_up_start.val < s.owed_up.val.length) (length : s.owed_up_len.val ≤ s.owed_up.val.length)
    (limit : s.upward_notices.val ≤ s.owed_up.val.length) (next : s.nd.router_next.val < 2) :
    ∃ s', RemoveRouterSpecPost s router s' := by
  by_cases hz : router = 0#u128
  · exact ⟨s, { run := (LinkEffect.remove_router_effect lm.mem _ _ _).mpr (.none hz),
                frame := rfl, len_le := length
                zero := fun _ => rfl
                changed := fun h => absurd hz h
                routers := fun j _ => by simp [hz]
                dests := fun j _ => by simp [hz] }⟩
  · obtain ⟨sl', rem', loop_post⟩ :=
      remove_router_loop_spec router 2 s.nd.routers.to_slice 0#u64 0#usize
        (by simp [Array.val_to_slice]) (by decide) (by decide) (by decide)
    have hloop := loop_post.run
    have hsl'_len := loop_post.len_eq
    have hgets_r := loop_post.slots
    let n0 : lm.NdState := { s.nd with routers := arrayMutBack s.nd.routers sl' }
    obtain ⟨n1, drop_post⟩ := drop_router_spec n0 router
    have hdrop := drop_post.run
    have hn1_eq := drop_post.frame
    have hdrop_map := drop_post.dests_map
    obtain ⟨s', changed⟩ := routers_changed_spec { s with nd := n1 } rem' head length limit
      (by change n1.router_next.val < 2; rw [hn1_eq]; exact next)
    have hn1_r : n1.routers = arrayMutBack s.nd.routers sl' := by rw [hn1_eq]
    have hr_val : s'.nd.routers.val = sl'.val := by
      rw [changed.frame]
      change n1.routers.val = sl'.val
      rw [hn1_r, arrayMutBack_val s.nd.routers sl' (by rw [hsl'_len]; rfl)]
    have selectedEq : selectedRouter s'.nd = selectedRouter n1 := by rw [changed.frame]; rfl
    have told : n1.router_told = s.nd.router_told := by rw [hn1_eq]
    have nonzero : (router ≠ 0#u128) ↔ True := iff_true_intro hz
    refine ⟨s', ⟨?_, ?_, changed.len_le, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩⟩
    · exact (LinkEffect.remove_router_effect lm.mem _ _ _).mpr
        (.removed hz (array_as_mut_eq _) hloop hdrop ((LinkEffect.routers_changed_effect lm.mem _ _ _).mp changed.run))
    · conv_lhs => rw [changed.frame]
      generalize s'.nd.router_told = told
      generalize s'.owed_up = owed
      generalize s'.owed_up_len = owedLen
      have destinations : s'.nd.dests = n1.dests := by rw [changed.frame]
      have generation : s'.nd.generation = core.num.U64.wrapping_add n1.generation rem' := by rw [changed.frame]
      have routers : s'.nd.routers = n1.routers := by rw [changed.frame]
      rw [destinations, generation, routers, hn1_eq]
    · exact fun h => absurd h hz
    · intro _
      refine ⟨rem', ?_⟩
      have routers : s'.nd.routers = n1.routers := by rw [changed.frame]
      have destinations : s'.nd.dests = n1.dests := by rw [changed.frame]
      have prior : ({ s with nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests } } : lm.State) =
          { s with nd := n1 } := by
        rw [routers, destinations, hn1_eq]
      rw [prior]
      exact changed
    · simp only [hz, ↓reduceIte, hr_val, hgets_r j hj]
      simp [Array.val_to_slice]
    · simp only [hz, ↓reduceIte]
      have destinations : s'.nd.dests = n1.dests := by rw [changed.frame]
      rw [destinations, hdrop_map hz, List.getElem?_map]

/-- Updating a router lifetime can change the reported default router only after a router-set change. -/
structure RouterLifetimeReadback (s after : lm.State) : Prop where
  router_told : after.nd.router_told =
    if after.nd.generation ≠ s.nd.generation ∧ selectedRouter after.nd ≠ s.nd.router_told then
      toldOnceOwed s (selectedRouter after.nd) else s.nd.router_told
  ring : (ringElems after.owed_up.val after.owed_up_start.val after.owed_up_len.val after.owed_up.val.length).map readOwedUp =
    _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
      ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp)
      (if after.nd.generation ≠ s.nd.generation ∧ selectedRouter after.nd ≠ s.nd.router_told then
        [.parameters (readParameters
          { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := selectedRouter after.nd })]
      else [])

private theorem router_generation_advance_ne (generation : U64) :
    core.num.U64.wrapping_add generation 1#u64 ≠ generation := by
  intro same
  have values := congrArg UScalar.val same
  have one : (1#u64).val = 1 := rfl
  have size : UScalar.size .U64 = (2 : Nat) ^ 64 := by simp only [UScalar.size, UScalarTy.U64_numBits_eq]
  rw [core.num.U64.wrapping_add_val_eq, one, size] at values
  have within : generation.val < 2 ^ 64 := generation.hBounds
  by_cases room : generation.val + 1 < (2 : Nat) ^ 64
  · rw [Nat.mod_eq_of_lt room] at values
    omega
  · have wraps : generation.val + 1 = (2 : Nat) ^ 64 := by omega
    rw [wraps, Nat.mod_self] at values
    omega

/-- The native lifetime update reports exactly the newly selected router and parameters, subject to ring capacity. -/
theorem router_lifetime_readback {s after : lm.State} {now : U64} {router : U128} {seconds : U16}
    (head : s.owed_up_start.val < s.owed_up.val.length) (length : s.owed_up_len.val ≤ s.owed_up.val.length) (limit : s.upward_notices.val ≤ s.owed_up.val.length)
    (next : s.nd.router_next.val < 2)
    (run : discovery.Link.router_lifetime lm.mem s now router seconds = ok after) : RouterLifetimeReadback s after := by
  have unchanged {rows : Std.Array nd.Router6 2#usize} :
      RouterLifetimeReadback s { s with nd := { s.nd with routers := rows } } := by
    constructor <;> simp [_root_.Link.Calls.pushOwedUp]
  have dropped {n out : lm.NdState} {address : U128} (h : nd.Nd.drop_router lm.mem n address = ok out) :
      out = { n with dests := out.dests } := by
    obtain ⟨_, result⟩ := drop_router_spec n address
    rw [result.run, ok.injEq] at h
    subst h
    exact result.frame
  have notify {rows : Std.Array nd.Router6 2#usize} {dests : Std.Array nd.Dest6 8#usize}
      {out : lm.State}
      (h : discovery.Link.routers_changed lm.mem { s with nd := { s.nd with routers := rows, dests := dests } } 1#u64 = ok out) :
      RouterLifetimeReadback s out := by
    let prior : lm.State := { s with nd := { s.nd with routers := rows, dests := dests } }
    obtain ⟨notified, report⟩ := routers_changed_spec prior 1#u64 head length limit next
    change discovery.Link.routers_changed lm.mem prior 1#u64 = ok out at h
    rw [report.run, ok.injEq] at h
    subst out
    have selectedEq : selectedRouter notified.nd = selectedRouter prior.nd := by rw [report.frame]; rfl
    have genEq : notified.nd.generation = core.num.U64.wrapping_add s.nd.generation 1#u64 := by rw [report.frame]
    have advanced : (notified.nd.generation ≠ s.nd.generation) ↔ True := by
      rw [genEq]
      exact iff_true_intro (router_generation_advance_ne s.nd.generation)
    constructor
    · simp only [advanced, true_and, selectedEq]
      exact report.router_told
    · simpa only [advanced, true_and, selectedEq] using report.ring
  have scheduled {before out : lm.State} {due : U64}
      (reads : RouterLifetimeReadback s before) (h : Link.schedule lm.mem before due = ok out) :
      RouterLifetimeReadback s out := by
    rw [schedule_spec, ok.injEq] at h
    rw [← h]
    exact ⟨reads.router_told, reads.ring⟩
  unfold discovery.Link.router_lifetime at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, drop, run⟩ := Library.bind_ok_inv run
      rw [dropped drop] at run
      exact notify run
    · rw [ok.injEq] at run; rw [← run]
      exact unchanged
  · iterate 5
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · rw [ok.injEq] at run; rw [← run]
        exact unchanged
      · iterate 2
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨nd1, drop, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, notice, run⟩ := Library.bind_ok_inv run
        have ndEq : nd1 = { s.nd with dests := nd1.dests } := by
          split at drop
          · exact dropped drop
          · rw [ok.injEq] at drop; rw [← drop]
        rw [ndEq] at notice
        exact scheduled (notify notice) run
    · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, refresh, run⟩ := Library.bind_ok_inv run
      rw [ok.injEq] at refresh
      rw [← refresh] at run
      exact scheduled unchanged run

end LinkLayerNdCore
