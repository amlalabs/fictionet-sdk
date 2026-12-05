import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.StationSend

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `LiveRowQuiet`, `liveRowQuiet_mono`, `neighbour_timer_quiescent_pure`, `neighbour_timer_inactive_slot`, `timers_loop1_quiescent_pure`, `timers_loop2_pure`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge

attribute [local instance] LinkLayerNdBridge.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqReach_linkLayer

/-- Quiescence of a live (`failed = false`, `want_ns = .Nothing`) neighbor cache row, accounting for
the upward-queue capacity boundary (`owed_up_len = 32`) where an exhausted `Incomplete` row stays
live unchanged via `fail_resolution6_full`. -/
def LiveRowQuiet (s : ArrayLink) (n : nd.Neighbour6) : Prop :=
  (n.entry.reach = .Reachable → s.now.val < n.since.val + s.nd.reachable_ms.val) ∧
  (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
  ((n.entry.reach = .Incomplete ∧ (n.sent.val < 3 ∨ s.owed_up_len.val < 32)) ∨
    n.entry.reach = .Probe → s.now.val < n.since.val + s.nd.retrans_ms.val)

theorem liveRowQuiet_mono {s s' : ArrayLink} {n : nd.Neighbour6}
    (hq : LiveRowQuiet s n) (hnow : s'.now = s.now)
    (hret : s'.nd.retrans_ms = s.nd.retrans_ms) (hrch : s'.nd.reachable_ms = s.nd.reachable_ms)
    (hup : s.owed_up_len.val ≤ s'.owed_up_len.val) : LiveRowQuiet s' n := by
  refine ⟨fun h => by rw [hnow, hrch]; exact hq.1 h,
    fun h => by rw [hnow]; exact hq.2.1 h,
    fun h => by
      rw [hnow, hret]
      exact hq.2.2 (h.imp_left fun ⟨hr, hs⟩ => ⟨hr, hs.imp_right fun hlt => by omega⟩)⟩

/-- What `neighbour_timer_quiescent_pure` gives about `s1`. -/
structure NeighbourTimerQuiescentPurePost (s : ArrayLink) (place : Usize) (n : nd.Neighbour6) (s1 : ArrayLink) : Prop where
  run : discovery.Link.neighbour_timer Mem s s.now n = ok s1
  cache_pure : CachePure s1
  now_eq : s1.now = s.now
  own_eq : s1.nd.own = s.nd.own
  own_len_eq : s1.nd.own_len = s.nd.own_len
  retrans_ms_eq : s1.nd.retrans_ms = s.nd.retrans_ms
  reachable_ms_eq : s1.nd.reachable_ms = s.nd.reachable_ms
  owed_up_len_ge : s.owed_up_len.val ≤ s1.owed_up_len.val
  others_kept : (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?)
  quiet_row : (∀ nb, s1.nd.cache.val[place.val]? = some nb →
      nb.address ≠ 0#u128 → nb.failed = false → nb.want_ns = .Nothing → LiveRowQuiet s1 nb)
  failed_row : (∀ nb, s1.nd.cache.val[place.val]? = some nb →
      nb.address ≠ 0#u128 → nb.failed = true → s.now.val + 1 < U64.max → s.now.val < nb.deadline.val)
  want_row : (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → ∀ nb, s1.nd.cache.val[place.val]? = some nb →
      nb.address ≠ 0#u128 → nb.want_ns = .Nothing)
  failed_clear : (n.failed = true →
      s1.nd.cache.val[place.val]? = some nd.NO_NEIGHBOUR6 ∧
      s1 = { s with nd := { s.nd with cache := s1.nd.cache, ns_unheld := whenMax s.nd.ns_unheld n.ns_spaced_from } })
  noop : (n.failed = false → LiveRowQuiet s n → s1 = s)
  active : (n.failed = false →
      (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
        (n.entry.reach = .Probe ∧ (n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val))) →
      s.owed_up_len.val < 32 →
      s1.owed_up_len.val = s.owed_up_len.val →
      ∃ nb, s1.nd.cache.val[place.val]? = some nb ∧ nb.address ≠ 0#u128 ∧ nb.failed = false ∧
        (nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Delay ∨
          (nb.entry.reach = .Probe ∧ (nb.want_ns ≠ .Nothing ∨ nb.sent.val < 3 ∨ s.now.val < nb.since.val + s.nd.retrans_ms.val))))

/-- Pure quiescent + noop + active-preservation spec for `discovery.Link.neighbour_timer`. -/
theorem neighbour_timer_quiescent_pure (s : ArrayLink) (hcp : CachePure s)
    (place : Usize) (hpl8 : place.val < 8)
    (n : nd.Neighbour6) (hn_get : s.nd.cache.val[place.val]? = some n)
    (hnz : n.address ≠ 0#u128) (hn_wn0 : n.want_ns = .Nothing) :
    ∃ s1 : ArrayLink, NeighbourTimerQuiescentPurePost s place n s1 := by
  have hret_pos : 0 < s.nd.retrans_ms.val := hcp.retrans_pos
  have hreach_pos : 0 < s.nd.reachable_ms.val := hcp.reachable_pos
  have hou_le : s.owed_up_len.val ≤ 32 := hcp.owed_up_len_le
  cases hfl : n.failed with
  | true =>
    obtain ⟨s1, a6⟩ :=
      apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 none nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
        (by simp)
        ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
        (fun _ h => by cases h)
    obtain ⟨hslot0, hs1_eq⟩ := a6.none_slot (by simp [nd.NO_ACTIONS]) rfl
    refine ⟨s1, {
      run := ?_
      cache_pure := a6.cache_pure
      now_eq := a6.now_eq
      own_eq := a6.own_eq
      own_len_eq := a6.own_len_eq
      retrans_ms_eq := a6.retrans_ms_eq
      reachable_ms_eq := a6.reachable_ms_eq
      owed_up_len_ge := a6.owed_up_len_ge
      others_kept := a6.others_kept
      quiet_row := ?_
      failed_row := ?_
      want_row := ?_
      failed_clear := (fun _ => ⟨hslot0, hs1_eq⟩)
      noop := (fun h => by rw [hfl] at h; cases h)
      active := (fun h => by rw [hfl] at h; cases h) }⟩
    · unfold discovery.Link.neighbour_timer; simp only [hfl, ↓reduceIte]; exact a6.run
    · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
    · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
    · intro _ nb hnb hnbz; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
  | false =>
    cases hrc : n.entry.reach with
    | Stale =>
      refine ⟨s, {
        run := (by unfold discovery.Link.neighbour_timer; simp [hfl, hrc])
        cache_pure := hcp
        now_eq := rfl
        own_eq := rfl
        own_len_eq := rfl
        retrans_ms_eq := rfl
        reachable_ms_eq := rfl
        owed_up_len_ge := le_refl _
        others_kept := (fun _ _ _ => rfl)
        quiet_row := ?_
        failed_row := ?_
        want_row := ?_
        failed_clear := (fun h => by rw [hfl] at h; cases h)
        noop := (fun _ _ => rfl)
        active := (fun _ h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> rw [hrc] at h <;> cases h) }⟩
      · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
        exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h),
          (fun h => by rcases h with ⟨h, _⟩ | h <;> rw [hrc] at h <;> cases h)⟩
      · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
      · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
    | Reachable =>
      by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
      · let en' : nd.Entry := { n.entry with reach := .Stale }
        have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some en', nd.NO_ACTIONS) := by
          unfold nd.nud_step nd.in_state
          cases he : n.entry with
          | mk rc lk rt =>
            simp only [he] at hrc; subst hrc; simp [en', he, nd.NO_ACTIONS, Std.bind_ok]
        obtain ⟨s1, a6⟩ :=
          apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
            (fun _ => hfl)
            ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
            (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp [en'] at h2)
        obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, _, hnb1_w0⟩ := a6.some_slot (by simp [nd.NO_ACTIONS]) en' rfl
        refine ⟨s1, {
          run := ?_
          cache_pure := a6.cache_pure
          now_eq := a6.now_eq
          own_eq := a6.own_eq
          own_len_eq := a6.own_len_eq
          retrans_ms_eq := a6.retrans_ms_eq
          reachable_ms_eq := a6.reachable_ms_eq
          owed_up_len_ge := a6.owed_up_len_ge
          others_kept := a6.others_kept
          quiet_row := ?_
          failed_row := ?_
          want_row := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := ?_
          active := (fun _ h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> rw [hrc] at h <;> cases h) }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
            Std.bind_ok, bind_tc_ok, uncurry_apply_pair]
          exact a6.run
        · intro nb hnb _ _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; unfold LiveRowQuiet; rw [hnb1_e]
          exact ⟨fun h => by simp [en'] at h, fun h => by simp [en'] at h, fun h => by rcases h with ⟨h, _⟩ | h <;> simp [en'] at h⟩
        · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
        · intro has0 nb hnb _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; exact hnb1_w0 has0
        · intro _ hq; exfalso; have := hq.1 hrc; omega
      · refine ⟨s, {
          run := ?_
          cache_pure := hcp
          now_eq := rfl
          own_eq := rfl
          own_len_eq := rfl
          retrans_ms_eq := rfl
          reachable_ms_eq := rfl
          owed_up_len_ge := le_refl _
          others_kept := (fun _ _ _ => rfl)
          quiet_row := ?_
          failed_row := ?_
          want_row := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := (fun _ _ => rfl)
          active := (fun _ h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> rw [hrc] at h <;> cases h) }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel]
        · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
          exact ⟨fun _ => by omega, (fun h => by rw [hrc] at h; cases h), (fun h => by rcases h with ⟨h, _⟩ | h <;> rw [hrc] at h <;> cases h)⟩
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
    | Delay =>
      have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
      by_cases hel : n.since.val + 5000 ≤ s.now.val
      · let en' : nd.Entry := { n.entry with reach := .Probe }
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
        have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some en', acts) := by
          unfold nd.nud_step nd.in_state nd.soliciting
          cases he : n.entry with
          | mk rc lk rt =>
            simp only [he] at hrc; subst hrc; simp [en', he, acts, nd.NO_ACTIONS, Std.bind_ok]
        obtain ⟨s1, a6⟩ :=
          apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') acts (by simp [acts, nd.NO_ACTIONS])
            (fun _ => hfl)
            ⟨fun h => by simp [acts] at h, fun _ => ⟨en', rfl, rfl⟩⟩
            (fun _ _ _ _ h => by simp [acts] at h)
        obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, hnb1_s, hnb1_w0⟩ := a6.some_slot (by simp [acts, nd.NO_ACTIONS]) en' rfl
        have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
        refine ⟨s1, {
          run := ?_
          cache_pure := a6.cache_pure
          now_eq := a6.now_eq
          own_eq := a6.own_eq
          own_len_eq := a6.own_len_eq
          retrans_ms_eq := a6.retrans_ms_eq
          reachable_ms_eq := a6.reachable_ms_eq
          owed_up_len_ge := a6.owed_up_len_ge
          others_kept := a6.others_kept
          quiet_row := ?_
          failed_row := ?_
          want_row := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := ?_
          active := ?_ }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, h5000, decide_eq_true hel, hnud,
            Std.bind_ok, bind_tc_ok, uncurry_apply_pair]
          exact a6.run
        · intro nb hnb _ _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; unfold LiveRowQuiet; rw [hnb1_e, hnb1_since, a6.now_eq, a6.retrans_ms_eq]
          exact ⟨fun h => by simp [en'] at h, fun h => by simp [en'] at h, fun _ => by omega⟩
        · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
        · intro has0 nb hnb _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; exact hnb1_w0 has0
        · intro _ hq; exfalso; have := hq.2.1 hrc; omega
        · intro _ _ _ _
          exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, hnb1_fl, Or.inr (Or.inr ⟨by rw [hnb1_e], Or.inr (Or.inr (by rw [hnb1_since]; omega))⟩)⟩
      · refine ⟨s, {
          run := ?_
          cache_pure := hcp
          now_eq := rfl
          own_eq := rfl
          own_len_eq := rfl
          retrans_ms_eq := rfl
          reachable_ms_eq := rfl
          owed_up_len_ge := le_refl _
          others_kept := (fun _ _ _ => rfl)
          quiet_row := ?_
          failed_row := ?_
          want_row := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := (fun _ _ => rfl)
          active := ?_ }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, h5000, Std.bind_ok, decide_eq_false hel]
        · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
          exact ⟨(fun h => by rw [hrc] at h; cases h), fun _ => by omega, (fun h => by rcases h with ⟨h, _⟩ | h <;> rw [hrc] at h <;> cases h)⟩
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
        · intro _ _ _ _; exact ⟨n, hn_get, hnz, hfl, Or.inr (Or.inl hrc)⟩
    | Incomplete =>
      by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
      · by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
        · have hlt3_nat : n.sent.val < 3 := by simpa [nd.MAX_MULTICAST_SOLICIT] using hlt3
          let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
            unfold nd.nud_step nd.retrans_timeout nd.soliciting
            cases he : n.entry with
            | mk rc lk rt =>
              simp only [he] at hrc; subst hrc; simp [hlt3, acts, nd.NO_ACTIONS, Std.bind_ok]
          obtain ⟨s1, a6⟩ :=
            apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some n.entry) acts (by simp [acts, nd.NO_ACTIONS])
              (fun _ => hfl)
              ⟨fun _ => ⟨n.entry, rfl, hrc⟩, fun h => by simp [acts] at h⟩
              (fun _ _ _ _ h => by simp [acts] at h)
          obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, hnb1_s, hnb1_w0⟩ := a6.some_slot (by simp [acts, nd.NO_ACTIONS]) n.entry rfl
          have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
          refine ⟨s1, {
            run := ?_
            cache_pure := a6.cache_pure
            now_eq := a6.now_eq
            own_eq := a6.own_eq
            own_len_eq := a6.own_len_eq
            retrans_ms_eq := a6.retrans_ms_eq
            reachable_ms_eq := a6.reachable_ms_eq
            owed_up_len_ge := a6.owed_up_len_ge
            others_kept := a6.others_kept
            quiet_row := ?_
            failed_row := ?_
            want_row := ?_
            failed_clear := (fun h => by rw [hfl] at h; cases h)
            noop := ?_
            active := ?_ }⟩
          · unfold discovery.Link.neighbour_timer
            simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
              Std.bind_ok, bind_tc_ok, uncurry_apply_pair]
            exact a6.run
          · intro nb hnb _ _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; unfold LiveRowQuiet; rw [hnb1_e, hnb1_since, a6.now_eq, a6.retrans_ms_eq]
            exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
          · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
          · intro has0 nb hnb _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; exact hnb1_w0 has0
          · intro _ hq; exfalso; have := hq.2.2 (Or.inl ⟨hrc, Or.inl hlt3_nat⟩); omega
          · intro _ _ _ _; exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, hnb1_fl, Or.inl (by rw [hnb1_e, hrc])⟩
        · have hge3 : ¬ (n.sent.val < 3) := fun h => hlt3 (by simpa [nd.MAX_MULTICAST_SOLICIT] using h)
          let acts : nd.Actions := { nd.NO_ACTIONS with queued := .Unreachable }
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, acts) := by
            unfold nd.nud_step nd.retrans_timeout
            cases he : n.entry with
            | mk rc lk rt =>
              simp only [he] at hrc; subst hrc; simp [hlt3, acts, nd.NO_ACTIONS, Std.bind_ok]
          obtain ⟨s1, a6⟩ :=
            apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 none acts (by simp [acts, nd.NO_ACTIONS])
              (by simp)
              ⟨fun h => by simp [acts, nd.NO_ACTIONS] at h, fun h => by simp [acts, nd.NO_ACTIONS] at h⟩
              (fun _ h => by cases h)
          obtain ⟨hroom_case, hfull_case⟩ := a6.unreachable_slot rfl
          refine ⟨s1, {
            run := ?_
            cache_pure := a6.cache_pure
            now_eq := a6.now_eq
            own_eq := a6.own_eq
            own_len_eq := a6.own_len_eq
            retrans_ms_eq := a6.retrans_ms_eq
            reachable_ms_eq := a6.reachable_ms_eq
            owed_up_len_ge := a6.owed_up_len_ge
            others_kept := a6.others_kept
            quiet_row := ?_
            failed_row := ?_
            want_row := ?_
            failed_clear := (fun h => by rw [hfl] at h; cases h)
            noop := ?_
            active := (fun _ _ hlt16 heq => by have := a6.unreachable_len rfl hlt16; omega) }⟩
          · unfold discovery.Link.neighbour_timer
            simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
              Std.bind_ok, bind_tc_ok, uncurry_apply_pair]
            exact a6.run
          · intro nb hnb _ hblive _
            by_cases hroom : s.owed_up_len.val < 32
            · obtain ⟨dl, _, hslot⟩ := hroom_case hroom
              rw [hslot, Option.some.injEq] at hnb; subst hnb; cases hblive
            · have hs1_eq := hfull_case hroom; subst hs1_eq
              rw [hn_get, Option.some.injEq] at hnb; subst hnb
              refine ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun h => ?_⟩
              rcases h with ⟨_, hlt | hlt16⟩ | hp
              · exact absurd hlt hge3
              · exact absurd hlt16 hroom
              · rw [hrc] at hp; cases hp
          · intro nb hnb _ hbf hnsat
            by_cases hroom : s.owed_up_len.val < 32
            · obtain ⟨dl, hdlv, hslot⟩ := hroom_case hroom
              rw [hslot, Option.some.injEq] at hnb; subst hnb
              dsimp only; rw [hdlv]; unfold activeAt
              have hums : UNREACHABLE_MS.val = 3000 := by simp [UNREACHABLE_MS]
              omega
            · have hs1_eq := hfull_case hroom; subst hs1_eq
              rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
          · intro _ nb hnb _
            by_cases hroom : s.owed_up_len.val < 32
            · obtain ⟨dl, _, hslot⟩ := hroom_case hroom
              rw [hslot, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
            · have hs1_eq := hfull_case hroom; subst hs1_eq
              rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
          · intro _ hq
            by_cases hroom : s.owed_up_len.val < 32
            · exfalso; have := hq.2.2 (Or.inl ⟨hrc, Or.inr hroom⟩); omega
            · exact hfull_case hroom
      · refine ⟨s, {
          run := ?_
          cache_pure := hcp
          now_eq := rfl
          own_eq := rfl
          own_len_eq := rfl
          retrans_ms_eq := rfl
          reachable_ms_eq := rfl
          owed_up_len_ge := le_refl _
          others_kept := (fun _ _ _ => rfl)
          quiet_row := ?_
          failed_row := ?_
          want_row := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := (fun _ _ => rfl)
          active := ?_ }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel]
        · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
          exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
        · intro _ _ _ _; exact ⟨n, hn_get, hnz, hfl, Or.inl hrc⟩
    | Probe =>
      by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
      · by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
        · have hlt3_nat : n.sent.val < 3 := by simpa [nd.MAX_UNICAST_SOLICIT] using hlt3
          let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
            unfold nd.nud_step nd.retrans_timeout nd.soliciting
            cases he : n.entry with
            | mk rc lk rt =>
              simp only [he] at hrc; subst hrc; simp [hlt3, acts, nd.NO_ACTIONS, Std.bind_ok]
          obtain ⟨s1, a6⟩ :=
            apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some n.entry) acts (by simp [acts, nd.NO_ACTIONS])
              (fun _ => hfl)
              ⟨fun h => by simp [acts] at h, fun _ => ⟨n.entry, rfl, hrc⟩⟩
              (fun _ _ _ _ h => by simp [acts] at h)
          obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, hnb1_s, hnb1_w0⟩ := a6.some_slot (by simp [acts, nd.NO_ACTIONS]) n.entry rfl
          have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
          refine ⟨s1, {
            run := ?_
            cache_pure := a6.cache_pure
            now_eq := a6.now_eq
            own_eq := a6.own_eq
            own_len_eq := a6.own_len_eq
            retrans_ms_eq := a6.retrans_ms_eq
            reachable_ms_eq := a6.reachable_ms_eq
            owed_up_len_ge := a6.owed_up_len_ge
            others_kept := a6.others_kept
            quiet_row := ?_
            failed_row := ?_
            want_row := ?_
            failed_clear := (fun h => by rw [hfl] at h; cases h)
            noop := ?_
            active := ?_ }⟩
          · unfold discovery.Link.neighbour_timer
            simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
              Std.bind_ok, bind_tc_ok, uncurry_apply_pair]
            exact a6.run
          · intro nb hnb _ _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; unfold LiveRowQuiet; rw [hnb1_e, hnb1_since, a6.now_eq, a6.retrans_ms_eq]
            exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
          · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
          · intro has0 nb hnb _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; exact hnb1_w0 has0
          · intro _ hq; exfalso; have := hq.2.2 (Or.inr hrc); omega
          · intro _ _ _ _; exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, hnb1_fl, Or.inr (Or.inr ⟨by rw [hnb1_e, hrc], Or.inr (Or.inr (by rw [hnb1_since]; omega))⟩)⟩
        · have hge3 : ¬ (n.sent.val < 3) := fun h => hlt3 (by simpa [nd.MAX_UNICAST_SOLICIT] using h)
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
            unfold nd.nud_step nd.retrans_timeout
            cases he : n.entry with
            | mk rc lk rt =>
              simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
          obtain ⟨s1, a6⟩ :=
            apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 none nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
              (by simp)
              ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
              (fun _ h => by cases h)
          obtain ⟨hslot0, _⟩ := a6.none_slot (by simp [nd.NO_ACTIONS]) rfl
          refine ⟨s1, {
            run := ?_
            cache_pure := a6.cache_pure
            now_eq := a6.now_eq
            own_eq := a6.own_eq
            own_len_eq := a6.own_len_eq
            retrans_ms_eq := a6.retrans_ms_eq
            reachable_ms_eq := a6.reachable_ms_eq
            owed_up_len_ge := a6.owed_up_len_ge
            others_kept := a6.others_kept
            quiet_row := ?_
            failed_row := ?_
            want_row := ?_
            failed_clear := (fun h => by rw [hfl] at h; cases h)
            noop := ?_
            active := ?_ }⟩
          · unfold discovery.Link.neighbour_timer
            simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
              Std.bind_ok, bind_tc_ok, uncurry_apply_pair]
            exact a6.run
          · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
          · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
          · intro _ nb hnb hnbz; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
          · intro _ hq; exfalso; have := hq.2.2 (Or.inr hrc); omega
          · intro _ hlive _ _; exfalso
            rcases hlive with h | h | ⟨_, hlt_or⟩
            · rw [hrc] at h; cases h
            · rw [hrc] at h; cases h
            · rcases hlt_or with h3 | hns <;> omega
      · refine ⟨s, {
          run := ?_
          cache_pure := hcp
          now_eq := rfl
          own_eq := rfl
          own_len_eq := rfl
          retrans_ms_eq := rfl
          reachable_ms_eq := rfl
          owed_up_len_ge := le_refl _
          others_kept := (fun _ _ _ => rfl)
          quiet_row := ?_
          failed_row := ?_
          want_row := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := (fun _ _ => rfl)
          active := ?_ }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel]
        · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
          exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
        · intro _ _ _ _; exact ⟨n, hn_get, hnz, hfl, Or.inr (Or.inr ⟨hrc, Or.inr (Or.inr (by omega))⟩)⟩

/-- What `neighbour_timer_inactive_slot` gives about `nb'`. -/
structure NeighbourTimerInactiveSlotPost (place : Usize) (n : nd.Neighbour6) (s1 : ArrayLink) (nb' : fictionet_layer_link.nd.Neighbour6) : Prop where
  slot : s1.nd.cache.val[place.val]? = some nb'
  address_eq : nb'.address = n.address
  failed_eq : nb'.failed = false
  reach : (nb'.entry.reach = .Stale ∨ nb'.entry.reach = .Reachable)

/-- The timer of a live `Stale` or `Reachable` entry leaves its slot holding a live entry of the same
address, still `Stale` or `Reachable`. -/
theorem neighbour_timer_inactive_slot (s : ArrayLink) (hcp : CachePure s)
    (place : Usize) (hpl8 : place.val < 8)
    (n : nd.Neighbour6) (hn_get : s.nd.cache.val[place.val]? = some n)
    (hnz : n.address ≠ 0#u128) (hn_live : n.failed = false) (hn_wn0 : n.want_ns = .Nothing)
    (hinact : n.entry.reach = .Stale ∨ n.entry.reach = .Reachable) (s1 : ArrayLink)
    (hnt : discovery.Link.neighbour_timer Mem s s.now n = ok s1) :
    ∃ nb', NeighbourTimerInactiveSlotPost place n s1 nb' := by
  rcases hinact with hrc | hrc
  · unfold discovery.Link.neighbour_timer at hnt
    simp only [hn_live, Bool.false_eq_true, ↓reduceIte, hrc, ok.injEq] at hnt
    subst hnt
    exact ⟨n, hn_get, rfl, hn_live, Or.inl hrc⟩
  · by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
    · let en' : nd.Entry := { n.entry with reach := .Stale }
      have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some en', nd.NO_ACTIONS) := by
        unfold nd.nud_step nd.in_state
        cases he : n.entry with
        | mk rc lk rt =>
          simp only [he] at hrc; subst hrc; simp [en', he, nd.NO_ACTIONS, Std.bind_ok]
      obtain ⟨s1', apply6_existing_slot_pure_post⟩ :=
        apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
          (fun _ => hn_live)
          ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
          (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp [en'] at h2)
      have happ := apply6_existing_slot_pure_post.run
      have hpl1 := apply6_existing_slot_pure_post.some_slot
      obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, _, _⟩ := hpl1 (by simp [nd.NO_ACTIONS]) en' rfl
      have hexec : discovery.Link.neighbour_timer Mem s s.now n = ok s1' := by
        unfold discovery.Link.neighbour_timer
        simp only [hn_live, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
          Std.bind_ok, bind_tc_ok, uncurry_apply_pair]
        exact happ
      rw [hexec, ok.injEq] at hnt
      subst hnt
      exact ⟨nb1, hnb1_get, hnb1_a, hnb1_fl, Or.inl (by simp [hnb1_e, en'])⟩
    · unfold discovery.Link.neighbour_timer at hnt
      simp only [hn_live, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel,
        ok.injEq] at hnt
      subst hnt
      exact ⟨n, hn_get, rfl, hn_live, Or.inr hrc⟩

/-- What `timers_loop1_quiescent_pure` gives about `s'`. -/
structure TimersLoop1QuiescentPurePost (s : ArrayLink) (place : Usize) (s' : ArrayLink) : Prop where
  run : discovery.Link.timers_loop1 Mem s s.now place =
      ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
          s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
          s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
          s'.now, s'.due, s'.unheld_since, s'.arp_due)
  cache_pure : CachePure s'
  now_eq : s'.now = s.now
  nd_own_eq : s'.nd.own = s.nd.own
  own_len_eq : s'.nd.own_len = s.nd.own_len
  retrans_ms_eq : s'.nd.retrans_ms = s.nd.retrans_ms
  reachable_ms_eq : s'.nd.reachable_ms = s.nd.reachable_ms
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  before_place : (∀ j < place.val, s'.nd.cache.val[j]? = s.nd.cache.val[j]?)
  after_place : (∀ j, place.val ≤ j → j < 8 →
      ∀ nb, s'.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 → nb.failed = false → nb.want_ns = .Nothing →
        LiveRowQuiet s' nb)
  failed_place : (∀ j, place.val ≤ j → j < 8 →
      ∀ nb, s'.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 → nb.failed = true →
        s.now.val + 1 < U64.max → s.now.val < nb.deadline.val)
  want_place : (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → ∀ j, place.val ≤ j → j < 8 →
      ∀ nb, s'.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 → nb.want_ns = .Nothing)
  noop : ((∀ j, place.val ≤ j → j < 8 → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 →
      (nb.failed = false → nb.want_ns = .Nothing → LiveRowQuiet s nb) ∧
      (nb.failed = true → s.now.val < nb.deadline.val) ∧
      (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → nb.want_ns = .Nothing)) → s' = s)
  up_len_eq : (s'.owed_up_len.val < 32 → s'.owed_up_len.val = s.owed_up_len.val → ∀ j, place.val ≤ j → j < 8 →
      ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 →
      ((n.failed = true ∧ s.now.val < n.deadline.val) ∨
       (n.failed = false ∧
        (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
          (n.entry.reach = .Probe ∧ (n.want_ns ≠ .Nothing ∨ n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val))))) →
      ∃ nb, s'.nd.cache.val[j]? = some nb ∧ nb.address ≠ 0#u128 ∧
        ((nb.failed = true ∧ s.now.val < nb.deadline.val) ∨
         (nb.failed = false ∧
          (nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Delay ∨
            (nb.entry.reach = .Probe ∧ (nb.want_ns ≠ .Nothing ∨ nb.sent.val < 3 ∨ s.now.val < nb.since.val + s.nd.retrans_ms.val))))))

/-- Pure loop spec for `discovery.Link.timers_loop1`: establishes `LiveRowQuiet` on every live
(`failed = false`) cache slot, clears due `failed = true` slots, clears all `want_ns` when
`assigned_source = 0`, modifies only `cache`/`ns_unheld` (clearing due failed rows) when already
live-quiescent (and is a complete no-op when no failed row is due), and preserves live-active
(including non-due failed) slots whenever `owed_up_len` does not increase. -/
theorem timers_loop1_quiescent_pure :
    ∀ (m : Nat) (s : ArrayLink) (hcp : CachePure s) (place : Usize),
      place.val ≤ 8 → 8 - place.val = m →
      ∃ s' : ArrayLink, TimersLoop1QuiescentPurePost s place s' := by
  intro m; induction m with
  | zero =>
    intro s hcp place hle hm
    have hnot : ¬ (place < 8#usize) := by scalar_tac
    refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ => rfl,
      fun j hj1 hj2 => by omega, fun j hj1 hj2 => by omega, fun _ j hj1 hj2 => by omega,
      fun _ => rfl, fun _ _ j hj1 hj2 => by omega⟩
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_right hnot]
  | succ m ih =>
    intro s hcp place hle hm
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have hret_pos : 0 < s.nd.retrans_ms.val := hcp.retrans_pos
    have hreach_pos : 0 < s.nd.reachable_ms.val := hcp.reachable_pos
    obtain ⟨asrc, hasrc⟩ := assigned_source_pure s.nd hcp.own_len_le
    have hstep1 : ∃ s1 : ArrayLink,
        (if n.address != 0#u128 then do
           let (s1_, b) ← match n.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
           let i1 ← nd.Nd.assigned_source Mem s.nd
           if (¬ b) && (i1 = 0#u128) then do
             let (s2, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
             let (entry, index_mut_back) ← Slice.index_mut_usize s2 place
             let i2 ← lift (core.num.U8.saturating_add entry.sent 1#u8)
             let b1 ← match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true
             let (i3, back) ← if b1 then do let i4 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms); let i5 ← discovery.active_at i4; ok (i5, fun s3 => s3)
               else ok (entry.deadline, fun s3 => s3)
             let s3 := index_mut_back { entry with since := s.now, deadline := i3, sent := i2, want_ns := nd.Solicit.Nothing }
             let s4 := back s3
             let t := as_mut_back s4
             ok { s with nd := { s.nd with cache := t } }
           else do
             let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
             if b1 && (n.deadline ≤ s.now) then discovery.Link.neighbour_timer Mem s s.now { n with want_ns := s1_ }
             else ok s
         else ok s) = ok s1 ∧
        CachePure s1 ∧
        s1.now = s.now ∧ s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∀ nb, s1.nd.cache.val[place.val]? = some nb →
          nb.address ≠ 0#u128 → nb.failed = false → nb.want_ns = .Nothing → LiveRowQuiet s1 nb) ∧
        (∀ nb, s1.nd.cache.val[place.val]? = some nb →
          nb.address ≠ 0#u128 → nb.failed = true → s.now.val + 1 < U64.max → s.now.val < nb.deadline.val) ∧
        (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → ∀ nb, s1.nd.cache.val[place.val]? = some nb →
          nb.address ≠ 0#u128 → nb.want_ns = .Nothing) ∧
        ((n.address ≠ 0#u128 →
          (n.failed = false → n.want_ns = .Nothing → LiveRowQuiet s n) ∧
          (n.failed = true → s.now.val < n.deadline.val) ∧
          (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → n.want_ns = .Nothing)) → s1 = s) ∧
        (n.address ≠ 0#u128 →
          ((n.failed = true ∧ s.now.val < n.deadline.val) ∨
           (n.failed = false ∧
            (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
              (n.entry.reach = .Probe ∧ (n.want_ns ≠ .Nothing ∨ n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val))))) →
          s.owed_up_len.val < 32 →
          s1.owed_up_len.val = s.owed_up_len.val →
          ∃ nb, s1.nd.cache.val[place.val]? = some nb ∧ nb.address ≠ 0#u128 ∧
            ((nb.failed = true ∧ s.now.val < nb.deadline.val) ∨
             (nb.failed = false ∧
              (nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Delay ∨
                (nb.entry.reach = .Probe ∧ (nb.want_ns ≠ .Nothing ∨ nb.sent.val < 3 ∨ s.now.val < nb.since.val + s.nd.retrans_ms.val)))))) := by
      by_cases hnz : n.address ≠ 0#u128
      · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
        have hd_nt : decide (¬ true = true) = false := by decide
        have hd_nf : decide (¬ false = true) = true := by decide
        cases hwn : n.want_ns with
        | Nothing =>
          have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
          by_cases hdl : n.deadline ≤ s.now
          · obtain ⟨s1, neighbour_timer_quiescent_pure_post⟩ :=
              neighbour_timer_quiescent_pure s hcp place hpl8 n hn_get hnz hwn
            have hnt := neighbour_timer_quiescent_pure_post.run
            have hcp1 := neighbour_timer_quiescent_pure_post.cache_pure
            have hnow1 := neighbour_timer_quiescent_pure_post.now_eq
            have hown1 := neighbour_timer_quiescent_pure_post.own_eq
            have hownl1 := neighbour_timer_quiescent_pure_post.own_len_eq
            have hret1 := neighbour_timer_quiescent_pure_post.retrans_ms_eq
            have hreach1 := neighbour_timer_quiescent_pure_post.reachable_ms_eq
            have hup1 := neighbour_timer_quiescent_pure_post.owed_up_len_ge
            have hoth1 := neighbour_timer_quiescent_pure_post.others_kept
            have hq1 := neighbour_timer_quiescent_pure_post.quiet_row
            have hfl1 := neighbour_timer_quiescent_pure_post.failed_row
            have hw01 := neighbour_timer_quiescent_pure_post.want_row
            have hnoop1 := neighbour_timer_quiescent_pure_post.noop
            have hact1 := neighbour_timer_quiescent_pure_post.active
            refine ⟨s1, ?_, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, hq1, hfl1, hw01, ?_, ?_⟩
            · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc,
                hd_nt, Bool.false_and, Bool.false_eq_true, decide_eq_true hdl, Bool.true_and, hn_eq]
              exact hnt
            · intro h
              cases hfl : n.failed with
              | true =>
                have hlt_dl := (h hnz).2.1 hfl
                have hle_dl : n.deadline.val ≤ s.now.val := hdl
                omega
              | false => exact hnoop1 hfl ((h hnz).1 hfl rfl)
            · intro _ hr hlt16 heq
              rcases hr with ⟨_, hlt_dl⟩ | ⟨hlive, hlive_r⟩
              · have hle_dl : n.deadline.val ≤ s.now.val := hdl; omega
              · obtain ⟨nb, hnb_get, hnbz, hnb_fl, hnbr⟩ := hact1 hlive
                  (by rcases hlive_r with h | h | ⟨h, hlivep⟩
                      · exact Or.inl h
                      · exact Or.inr (Or.inl h)
                      · exact Or.inr (Or.inr ⟨h, hlivep.elim (fun hw => absurd rfl hw) id⟩)) hlt16 heq
                exact ⟨nb, hnb_get, hnbz, Or.inr ⟨hnb_fl, hnbr⟩⟩
          · have hlt_dl : s.now.val < n.deadline.val := by by_contra hge; exact hdl (by scalar_tac)
            refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl, ?_, ?_, ?_, fun _ => rfl,
              fun _ hr _ _ => ⟨n, hn_get, hnz, by simpa only [hwn] using hr⟩⟩
            · simp [hnz_b, hasrc, hdl, uncurry_apply_pair]
            · intro nb hnb _ hlive _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
              have hdl_eq := hcp.cache_deadline_eq n (List.mem_of_getElem? hn_get) hnz hlive hwn
              refine ⟨?_, ?_, ?_⟩
              · intro hr; simp only [cacheDeadline, hr] at hdl_eq; have := activeAt_le (n.since.val + s.nd.reachable_ms.val); omega
              · intro hr; simp only [cacheDeadline, hr] at hdl_eq; have := activeAt_le (n.since.val + 5000); omega
              · intro hr; rcases hr with ⟨hr, _⟩ | hr <;> simp only [cacheDeadline, hr, hwn] at hdl_eq <;>
                  have := activeAt_le (n.since.val + s.nd.retrans_ms.val) <;> omega
            · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hlt_dl
            · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hwn
        | Multicast | Unicast =>
          have hwn_nz : n.want_ns ≠ .Nothing := by rw [hwn]; intro h; cases h
          obtain ⟨hn_live, hrc_ip⟩ := hcp.want_ns_live n (List.mem_of_getElem? hn_get) hnz hwn_nz
          by_cases has0 : asrc = 0#u128
          · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
            have hdl_ns_val : dl_ns.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
              rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
            obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
            have hentry_n : entry = n := by
              simp only [Array.val_to_slice] at hentry_eq hnv; rw [hentry_eq, ← hnv]
            let nb1 : nd.Neighbour6 :=
              { n with since := s.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
            let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s.nd.cache (back_mut nb1)
            have hc_val : c_arr.val = s.nd.cache.val.set place.val nb1 := by
              have hb : (back_mut nb1).val = s.nd.cache.val.set place.val nb1 := by
                rw [hback_val, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
            let s1 : ArrayLink := { s with nd := { s.nd with cache := c_arr } }
            have hb1_true : (match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true) = ok true := by
              rcases hrc_ip with hr | hr <;> simp [hr]
            have hcp1 : CachePure s1 := by
              obtain ⟨hr1, hr2, ho, hos, hol, hus, hul, hnd, hdl, hwni⟩ := hcp
              refine ⟨hr1, hr2, ho, hos, hol, hus, hul, ?_, ?_, ?_⟩
              · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                rw [hc_val] at hn1 hn2
                by_cases hip : i = place.val
                · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                  rw [List.getElem?_set_ne hij] at hn2
                  exact hnd place.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
                · by_cases hjp : j = place.val
                  · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                    rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
                    exact hnd i place.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
                  · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                    exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
              · intro nb hnb hnbz hlive hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = place.val
                · subst hjp; rw [List.getElem_set_self] at hnbw ⊢
                  unfold cacheDeadline; rcases hrc_ip with hr | hr <;> simp [nb1, s1, hr, hdl_ns_val]
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hlive hnbw ⊢
                  exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz hlive hnbw
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = place.val
                · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd rfl hnbw
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
                  exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
            refine ⟨s1, ?_, hcp1, rfl, rfl, rfl, rfl, rfl, le_refl _,
              fun j hj hjne => by change c_arr.val[j]? = _; rw [hc_val, List.getElem?_set_ne (Ne.symm hjne)],
              ?_, ?_, ?_, ?_, ?_⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc, has0,
                decide_true, hd_nf, Bool.and_self, mem_cache_mut, array_as_mut_eq, hidx_mut, lift,
                hentry_n, hb1_true, hdl_ns, s1, c_arr, nb1]
            · intro nb hnb _ _ _; change c_arr.val[place.val]? = some nb at hnb
              rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb
              refine ⟨(fun hr => by rcases hrc_ip with h | h <;> rw [h] at hr <;> cases hr),
                (fun hr => by rcases hrc_ip with h | h <;> rw [h] at hr <;> cases hr),
                fun _ => by simp only [s1, nb1]; omega⟩
            · intro nb hnb _ hbf _; change c_arr.val[place.val]? = some nb at hnb
              rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb
              dsimp only [nb1] at hbf; rw [hn_live] at hbf; cases hbf
            · intro _ nb hnb _; change c_arr.val[place.val]? = some nb at hnb
              rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb; rfl
            · intro hq; exfalso; exact absurd ((hq hnz).2.2 (has0 ▸ hasrc)) (by simp)
            · intro _ hr _ _; refine ⟨nb1, ?_, hnz, Or.inr ⟨hn_live, ?_⟩⟩
              · change c_arr.val[place.val]? = some nb1; rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)]
              · rcases hr with ⟨hfl, _⟩ | ⟨_, h | h | ⟨h, _⟩⟩
                · rw [hn_live] at hfl; cases hfl
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inr (by simp only [nb1]; omega))⟩)
          · refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl, ?_, ?_, ?_, fun _ => rfl,
              fun _ hr _ _ => ⟨n, hn_get, hnz, by simpa only [hwn] using hr⟩⟩
            · simp [hnz_b, hasrc, has0, uncurry_apply_pair]
            · intro nb hnb _ _ hnbw; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact absurd hnbw hwn_nz
            · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hn_live] at hbf; cases hbf
            · intro has0'; rw [hasrc, ok.injEq] at has0'; exact absurd has0' has0
      · have hnz_eq : n.address = 0#u128 := Classical.not_not.mp hnz
        have hnz_f : (n.address != 0#u128) = false := by simp [hnz_eq]
        refine ⟨s, by simp [hnz_f], hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl,
          fun nb hnb hnbz _ _ => by rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact absurd hnbz hnz,
          fun nb hnb hnbz _ _ => by rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact absurd hnbz hnz,
          fun _ nb hnb hnbz => by rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact absurd hnbz hnz,
          fun _ => rfl, fun h _ _ _ => absurd h hnz⟩
    obtain ⟨s1, hs1_exec, hcp1, hs1_now, hs1_own, hs1_ownl, hs1_ret, hs1_reach, hs1_up,
      hs1_oth, hs1_q, hs1_fl, hs1_w0, hs1_noop, hs1_act⟩ := hstep1
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1_val : pl1.val = place.val + 1 := by simpa using hpl1v
    have hasrc1 : nd.Nd.assigned_source Mem s1.nd = nd.Nd.assigned_source Mem s.nd := by
      unfold nd.Nd.assigned_source nd.Nd.owned; simp only [hs1_own, hs1_ownl]
    obtain ⟨s', hloop', hcp', hs'_now, hs'_own, hs'_ownl, hs'_ret, hs'_reach, hs'_up,
      hs'_prev, hs'_q, hs'_fl, hs'_w0, hs'_noop, hs'_act⟩ := ih s1 hcp1 pl1 (by omega) (by omega)
    refine ⟨s', ?_, hcp', hs'_now.trans hs1_now, hs'_own.trans hs1_own, hs'_ownl.trans hs1_ownl,
      hs'_ret.trans hs1_ret, hs'_reach.trans hs1_reach, Nat.le_trans hs1_up hs'_up, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
        ite_eq_left hlt, mem_cache_ref, Std.bind_ok, hn, Std.bind_ok]
      have hbind_eq : ∀ (x : Result ArrayLink), x = ok s1 →
          (do let self1 ← x; let place1 ← place + 1#usize; discovery.Link.timers_loop1 Mem self1 s.now place1) =
            ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
              s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
              s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
              s'.now, s'.due, s'.unheld_since, s'.arp_due) := by
        intro x hx; rw [hx, Std.bind_ok, hpl1, Std.bind_ok, ← hs1_now]; exact hloop'
      apply hbind_eq
      rw [← hs1_exec]
      cases n.want_ns <;> cases n.entry.reach <;> simp only [Std.bind_ok, bind_tc_ok] <;> rfl
    · intro j hj
      rw [hs'_prev j (by omega), hs1_oth j (by omega) (by omega)]
    · intro j hj1 hj2 nb hnb hnbz hlive hnbw
      by_cases hje : j = place.val
      · subst hje; rw [hs'_prev place.val (by omega)] at hnb
        exact liveRowQuiet_mono (hs1_q nb hnb hnbz hlive hnbw) hs'_now hs'_ret hs'_reach hs'_up
      · exact hs'_q j (by omega) hj2 nb hnb hnbz hlive hnbw
    · intro j hj1 hj2 nb hnb hnbz hfl hnsat
      by_cases hje : j = place.val
      · subst hje; rw [hs'_prev place.val (by omega)] at hnb
        exact hs1_fl nb hnb hnbz hfl hnsat
      · exact hs1_now ▸ hs'_fl j (by omega) hj2 nb hnb hnbz hfl (hs1_now.symm ▸ hnsat)
    · intro has0 j hj1 hj2 nb hnb hnbz
      by_cases hje : j = place.val
      · subst hje; rw [hs'_prev place.val (by omega)] at hnb; exact hs1_w0 has0 nb hnb hnbz
      · exact hs'_w0 (hasrc1.trans has0) j (by omega) hj2 nb hnb hnbz
    · intro hall
      have hs1_id : s1 = s := hs1_noop (fun hnz => hall place.val (le_refl _) hpl8 n hn_get hnz)
      subst hs1_id
      exact hs'_noop (fun j hj1 hj2 => hall j (by omega) hj2)
    · intro hlt16 hup_eq j hj1 hj2 n0 hn0 h0nz h0r
      have hup1_eq : s1.owed_up_len.val = s.owed_up_len.val := by omega
      have hup2_eq : s'.owed_up_len.val = s1.owed_up_len.val := by omega
      by_cases hje : j = place.val
      · subst hje; rw [hn_get, Option.some.injEq] at hn0; subst hn0
        obtain ⟨nb, hnb, hnbz, hnbr⟩ := hs1_act h0nz h0r (by omega) hup1_eq
        exact ⟨nb, by rw [hs'_prev place.val (by omega)]; exact hnb, hnbz, hnbr⟩
      · have := hs'_act hlt16 hup2_eq j (by omega) hj2 n0 (by rw [hs1_oth j hj2 hje]; exact hn0) h0nz (by rwa [hs1_now, hs1_ret])
        rwa [hs1_now, hs1_ret] at this
/-- Pure noop spec for `discovery.Link.timers_loop2` when all routers are strictly live. -/
theorem timers_loop2_noop :
    ∀ (m : Nat) (n : ArrayNd) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = m →
      (∀ j, r.val ≤ j → j < 2 → ∀ rt, n.routers.val[j]? = some rt →
        rt.address ≠ 0#u128 → now.val < rt.since.val + rt.lifetime_ms.val) →
      discovery.Link.timers_loop2 Mem n now r = ok n := by
  intro m; induction m with
  | zero =>
    intro n now r hle hm _
    have hnot : ¬ (r < 2#usize) := by scalar_tac
    rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right hnot]
  | succ m ih =>
    intro n now r hle hm hlive
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
    have hrt_get : n.routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem (by rw [routers_len_2]; exact hr2)]; simp only [Array.val_to_slice] at hrtv; rw [hrtv]
    have hcond_f : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = false := by
      by_cases hnz : rt.address ≠ 0#u128
      · have := hlive r.val (le_refl _) hr2 rt hrt_get hnz
        simp [hnz, show ¬ (rt.since.val + rt.lifetime_ms.val ≤ now.val) by omega]
      · simp [hnz]
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    rw [discovery.Link.timers_loop2.eq_1]
    simp only [routers_len_eq, Std.bind_ok, bind_tc_ok,
      ite_eq_left hlt, mem_routers_ref, array_as_ref_eq, hrt, elapsed_spec, hcond_f,
      Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, hr1]
    exact ih n now r1 (by omega) (by omega) (fun j hj1 hj2 => hlive j (by omega) hj2)

/-- What `timers_loop2_pure` gives about `nd1`. -/
structure TimersLoop2PurePost (nd0 : ArrayNd) (now : U64) (r : Usize) (nd1 : ArrayNd) : Prop where
  run : discovery.Link.timers_loop2 Mem nd0 now r = ok nd1
  own_eq : nd1.own = nd0.own
  own_len_eq : nd1.own_len = nd0.own_len
  cache_eq : nd1.cache = nd0.cache
  retrans_ms_eq : nd1.retrans_ms = nd0.retrans_ms
  reachable_ms_eq : nd1.reachable_ms = nd0.reachable_ms
  solicitations_eq : nd1.solicitations = nd0.solicitations
  solicit_at_eq : nd1.solicit_at = nd0.solicit_at
  enabled_at_eq : nd1.enabled_at = nd0.enabled_at

/-- Pure totality and field-preservation spec for `discovery.Link.timers_loop2`. -/
theorem timers_loop2_pure :
    ∀ (m : Nat) (nd0 : ArrayNd) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = m →
      ∃ nd1 : ArrayNd, TimersLoop2PurePost nd0 now r nd1 := by
  intro m; induction m with
  | zero =>
    intro nd0 now r hle hm
    have hnot : ¬ (r < 2#usize) := by scalar_tac
    exact ⟨nd0,
      { run := by rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right hnot]
        own_eq := rfl, own_len_eq := rfl, cache_eq := rfl, retrans_ms_eq := rfl, reachable_ms_eq := rfl
        solicitations_eq := rfl, solicit_at_eq := rfl, enabled_at_eq := rfl }⟩
  | succ m ih =>
    intro nd0 now r hle hm
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    obtain ⟨rt, hrt, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec nd0.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    by_cases hcond : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = true
    · obtain ⟨sl2, hsl2, -⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec nd0.routers.to_slice r nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
      obtain ⟨nd_dr, hdr, hdr_eq, -, -⟩ := drop_router_spec { nd0 with routers := arrayMutBack nd0.routers sl2 } rt.address
      let nd_dr' : ArrayNd := { nd_dr with generation := core.num.U64.wrapping_add nd_dr.generation 1#u64 }
      obtain ⟨nd1, hf⟩ := ih nd_dr' now r1 (by omega) (by omega)
      refine ⟨nd1,
        { run := ?_
          own_eq := hf.own_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          own_len_eq := hf.own_len_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          cache_eq := hf.cache_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          retrans_ms_eq := hf.retrans_ms_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          reachable_ms_eq := hf.reachable_ms_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          solicitations_eq := hf.solicitations_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          solicit_at_eq := hf.solicit_at_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          enabled_at_eq := hf.enabled_at_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq]) }⟩
      rw [discovery.Link.timers_loop2.eq_1]
      simp only [routers_len_eq, Std.bind_ok, bind_tc_ok,
        ite_eq_left hlt, mem_routers_ref, array_as_ref_eq, hrt, elapsed_spec, hcond, ↓reduceIte,
        mem_routers_mut, array_as_mut_eq, hsl2, hdr, lift, uncurry_apply_pair, hr1]
      have hnd_repack : ({
          own := nd_dr.own, own_len := nd_dr.own_len, cache := nd_dr.cache, routers := nd_dr.routers,
          base_reachable_ms := nd_dr.base_reachable_ms, reachable_ms := nd_dr.reachable_ms,
          retrans_ms := nd_dr.retrans_ms, cur_hop_limit := nd_dr.cur_hop_limit,
          link_mtu := nd_dr.link_mtu, dad_transmits := nd_dr.dad_transmits,
          loopback := nd_dr.loopback, solicitations := nd_dr.solicitations,
          solicit_at := nd_dr.solicit_at, random := nd_dr.random,
          generation := core.num.U64.wrapping_add nd_dr.generation 1#u64,
          dests := nd_dr.dests, enabled := nd_dr.enabled, enabled_at := nd_dr.enabled_at,
          rs_delay := nd_dr.rs_delay, last_rs := nd_dr.last_rs, ns_unheld := nd_dr.ns_unheld,
          dest_next := nd_dr.dest_next } : ArrayNd) = nd_dr' := by cases nd_dr; rfl
      simpa only [hnd_repack] using hf.run
    · obtain ⟨nd1, hf⟩ := ih nd0 now r1 (by omega) (by omega)
      refine ⟨nd1, { hf with run := ?_ }⟩
      rw [discovery.Link.timers_loop2.eq_1]
      simp only [routers_len_eq, Std.bind_ok, bind_tc_ok,
        ite_eq_left hlt, mem_routers_ref, array_as_ref_eq, hrt, elapsed_spec, hcond,
        Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, hr1]
      exact hf.run

/-- Full quiescence predicate established unconditionally by `discovery.Link.timers`:
all DAD timers, all live (`failed = false`) non-capacity-blocked Neighbor Cache rows,
and all Default Router List timers are strictly in the future relative to `s.now`. -/
def TimersQuiescentFull (s : ArrayLink) : Prop :=
  (∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    o.dad.sent.val = 1 → s.now.val < o.last.val + s.nd.retrans_ms.val) ∧
  (∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.want_ns = .Nothing →
    LiveRowQuiet s n) ∧
  (∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)

theorem timersQuiescentFull_of_timersQuiescent {s : ArrayLink} (hq : TimersQuiescent s) :
    TimersQuiescentFull s := hq

end LinkLayerNdBridge
