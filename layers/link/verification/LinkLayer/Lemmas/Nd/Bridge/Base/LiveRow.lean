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
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersLoop2
import LinkLayer.Effect.Constants

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `LiveRowQuiet`, `liveRowQuiet_mono`, `neighbour_timer_quiescent_pure`, `neighbour_timer_inactive_slot`, `timers_loop1_quiescent_pure`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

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
  notices_eq : s1.upward_notices = s.upward_notices
  owed_up_len_ge : s.owed_up_len.val ≤ s1.owed_up_len.val
  others_kept : (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?)
  quiet_row : (∀ nb, s1.nd.cache.val[place.val]? = some nb →
      nb.address ≠ 0#u128 → nb.failed = false → nb.want_ns = .Nothing → LiveRowQuiet s1 nb)
  failed_row : (∀ nb, s1.nd.cache.val[place.val]? = some nb →
      nb.address ≠ 0#u128 → nb.failed = true → s.now.val + 1 < U64.max → s.now.val < nb.deadline.val)
  failed_row_end : (∀ nb, s1.nd.cache.val[place.val]? = some nb →
      nb.address ≠ 0#u128 → nb.failed = true → U64.max ≤ s.now.val + 1 → U64.max - 1 ≤ nb.deadline.val)
  failed_clear : (n.failed = true →
      s1.nd.cache.val[place.val]? = some nd.NO_NEIGHBOUR6 ∧
      s1 = { s with nd := { s.nd with cache := s1.nd.cache, ns_unheld := noted s.nd.ns_unheld n } })
  noop : (n.failed = false → LiveRowQuiet s n → s1 = s)
  active : (n.failed = false →
      (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
        (n.entry.reach = .Probe ∧ (n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val))) →
      s.owed_up_len.val < 32 →
      s1.owed_up_len.val = s.owed_up_len.val →
      ∃ nb, s1.nd.cache.val[place.val]? = some nb ∧ nb.address ≠ 0#u128 ∧ nb.failed = false ∧
        (nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Delay ∨
          (nb.entry.reach = .Probe ∧ (nb.want_ns ≠ .Nothing ∨ nb.sent.val < 3 ∨ s.now.val < nb.since.val + s.nd.retrans_ms.val))) ∧
        (n.entry.reach = .Incomplete → nb.entry.reach = .Incomplete))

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
      apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 none nd.NO_ACTIONS (by simp [LinkEffect.no_actions_eq])
        (by simp)
        ⟨fun h => by simp [LinkEffect.no_actions_eq] at h, fun h => by simp [LinkEffect.no_actions_eq] at h⟩
        (fun _ h => by cases h)
        (by simp)
    obtain ⟨hslot0, hs1_eq⟩ := a6.none_slot (by simp [LinkEffect.no_actions_eq]) rfl
    refine ⟨s1, {
      run := ?_
      cache_pure := a6.cache_pure
      now_eq := a6.now_eq
      own_eq := a6.own_eq
      own_len_eq := a6.own_len_eq
      retrans_ms_eq := a6.retrans_ms_eq
      reachable_ms_eq := a6.reachable_ms_eq
      notices_eq := a6.notices_eq
      owed_up_len_ge := a6.owed_up_len_ge
      others_kept := a6.others_kept
      quiet_row := ?_
      failed_row := ?_
      failed_row_end := ?_
      failed_clear := (fun _ => ⟨hslot0, hs1_eq⟩)
      noop := (fun h => by rw [hfl] at h; cases h)
      active := (fun h => by rw [hfl] at h; cases h) }⟩
    · unfold discovery.Link.neighbour_timer; simp only [hfl, ↓reduceIte]; exact a6.run
    · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [LinkEffect.no_neighbour6_eq] at hnbz
    · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [LinkEffect.no_neighbour6_eq] at hnbz
    · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [LinkEffect.no_neighbour6_eq] at hnbz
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
        notices_eq := rfl
        owed_up_len_ge := le_refl _
        others_kept := (fun _ _ _ => rfl)
        quiet_row := ?_
        failed_row := ?_
        failed_row_end := ?_
        failed_clear := (fun h => by rw [hfl] at h; cases h)
        noop := (fun _ _ => rfl)
        active := (fun _ h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> rw [hrc] at h <;> cases h) }⟩
      · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
        exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h),
          (fun h => by rcases h with ⟨h, _⟩ | h <;> rw [hrc] at h <;> cases h)⟩
      · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
      · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
    | Reachable =>
      by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
      · let en' : nd.Entry := { n.entry with reach := .Stale }
        have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some en', nd.NO_ACTIONS) := by
          exact LinkEffect.nud_step_reachable_timeout hrc
        obtain ⟨s1, a6⟩ :=
          apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') nd.NO_ACTIONS (by simp [LinkEffect.no_actions_eq])
            (fun _ => hfl)
            ⟨fun h => by simp [LinkEffect.no_actions_eq] at h, fun h => by simp [LinkEffect.no_actions_eq] at h⟩
            (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp [en'] at h2)
            (by simp [en'])
        obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, _⟩ := a6.some_slot (by simp [LinkEffect.no_actions_eq]) en' rfl
        refine ⟨s1, {
          run := ?_
          cache_pure := a6.cache_pure
          now_eq := a6.now_eq
          own_eq := a6.own_eq
          own_len_eq := a6.own_len_eq
          retrans_ms_eq := a6.retrans_ms_eq
          reachable_ms_eq := a6.reachable_ms_eq
          notices_eq := a6.notices_eq
          owed_up_len_ge := a6.owed_up_len_ge
          others_kept := a6.others_kept
          quiet_row := ?_
          failed_row := ?_
          failed_row_end := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := ?_
          active := (fun _ h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> rw [hrc] at h <;> cases h) }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
            Std.bind_ok, uncurry_apply_pair]
          exact a6.run
        · intro nb hnb _ _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; unfold LiveRowQuiet; rw [hnb1_e]
          exact ⟨fun h => by simp [en'] at h, fun h => by simp [en'] at h, fun h => by rcases h with ⟨h, _⟩ | h <;> simp [en'] at h⟩
        · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
        · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
        · intro _ hq; exfalso; have := hq.1 hrc; omega
      · refine ⟨s, {
          run := ?_
          cache_pure := hcp
          now_eq := rfl
          own_eq := rfl
          own_len_eq := rfl
          retrans_ms_eq := rfl
          reachable_ms_eq := rfl
          notices_eq := rfl
          owed_up_len_ge := le_refl _
          others_kept := (fun _ _ _ => rfl)
          quiet_row := ?_
          failed_row := ?_
          failed_row_end := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := (fun _ _ => rfl)
          active := (fun _ h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> rw [hrc] at h <;> cases h) }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel]
        · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
          exact ⟨fun _ => by omega, (fun h => by rw [hrc] at h; cases h), (fun h => by rcases h with ⟨h, _⟩ | h <;> rw [hrc] at h <;> cases h)⟩
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
    | Delay =>
      have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
      by_cases hel : n.since.val + 5000 ≤ s.now.val
      · let en' : nd.Entry := { n.entry with reach := .Probe }
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
        have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some en', acts) := by
          exact LinkEffect.nud_step_delay_timeout hrc
        obtain ⟨s1, a6⟩ :=
          apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') acts (by simp [acts, LinkEffect.no_actions_eq])
            (fun _ => hfl)
            ⟨fun h => by simp [acts] at h, fun _ => ⟨en', rfl, rfl⟩⟩
            (fun _ _ _ _ h => by simp [acts] at h)
            (by simp [en'])
        obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, hnb1_s⟩ := a6.some_slot (by simp [acts, LinkEffect.no_actions_eq]) en' rfl
        have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
        refine ⟨s1, {
          run := ?_
          cache_pure := a6.cache_pure
          now_eq := a6.now_eq
          own_eq := a6.own_eq
          own_len_eq := a6.own_len_eq
          retrans_ms_eq := a6.retrans_ms_eq
          reachable_ms_eq := a6.reachable_ms_eq
          notices_eq := a6.notices_eq
          owed_up_len_ge := a6.owed_up_len_ge
          others_kept := a6.others_kept
          quiet_row := ?_
          failed_row := ?_
          failed_row_end := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := ?_
          active := ?_ }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, h5000, decide_eq_true hel, hnud,
            Std.bind_ok, uncurry_apply_pair]
          exact a6.run
        · intro nb hnb _ _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; unfold LiveRowQuiet; rw [hnb1_e, hnb1_since, a6.now_eq, a6.retrans_ms_eq]
          exact ⟨fun h => by simp [en'] at h, fun h => by simp [en'] at h, fun _ => by omega⟩
        · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
        · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
        · intro _ hq; exfalso; have := hq.2.1 hrc; omega
        · intro _ _ _ _
          exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, hnb1_fl, Or.inr (Or.inr ⟨by rw [hnb1_e], Or.inr (Or.inr (by rw [hnb1_since]; omega))⟩), fun looked => by rw [hrc] at looked; cases looked⟩
      · refine ⟨s, {
          run := ?_
          cache_pure := hcp
          now_eq := rfl
          own_eq := rfl
          own_len_eq := rfl
          retrans_ms_eq := rfl
          reachable_ms_eq := rfl
          notices_eq := rfl
          owed_up_len_ge := le_refl _
          others_kept := (fun _ _ _ => rfl)
          quiet_row := ?_
          failed_row := ?_
          failed_row_end := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := (fun _ _ => rfl)
          active := ?_ }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, h5000, Std.bind_ok, decide_eq_false hel]
        · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
          exact ⟨(fun h => by rw [hrc] at h; cases h), fun _ => by omega, (fun h => by rcases h with ⟨h, _⟩ | h <;> rw [hrc] at h <;> cases h)⟩
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro _ _ _ _; exact ⟨n, hn_get, hnz, hfl, Or.inr (Or.inl hrc), id⟩
    | Incomplete =>
      by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
      · by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
        · have hlt3_nat : n.sent.val < 3 := by simpa [LinkEffect.max_multicast_solicit_eq] using hlt3
          let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
            exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_resend hrc hlt3)
          obtain ⟨s1, a6⟩ :=
            apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some n.entry) acts (by simp [acts, LinkEffect.no_actions_eq])
              (fun _ => hfl)
              ⟨fun _ => ⟨n.entry, rfl, hrc⟩, fun h => by simp [acts] at h⟩
              (fun _ _ _ _ h => by simp [acts] at h)
              (fun _ proposal incomplete => Option.some.inj proposal ▸ incomplete)
          obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, hnb1_s⟩ := a6.some_slot (by simp [acts, LinkEffect.no_actions_eq]) n.entry rfl
          have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
          refine ⟨s1, {
            run := ?_
            cache_pure := a6.cache_pure
            now_eq := a6.now_eq
            own_eq := a6.own_eq
            own_len_eq := a6.own_len_eq
            retrans_ms_eq := a6.retrans_ms_eq
            reachable_ms_eq := a6.reachable_ms_eq
            notices_eq := a6.notices_eq
            owed_up_len_ge := a6.owed_up_len_ge
            others_kept := a6.others_kept
            quiet_row := ?_
            failed_row := ?_
            failed_row_end := ?_
            failed_clear := (fun h => by rw [hfl] at h; cases h)
            noop := ?_
            active := ?_ }⟩
          · unfold discovery.Link.neighbour_timer
            simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
              Std.bind_ok, uncurry_apply_pair]
            exact a6.run
          · intro nb hnb _ _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; unfold LiveRowQuiet; rw [hnb1_e, hnb1_since, a6.now_eq, a6.retrans_ms_eq]
            exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
          · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
          · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
          · intro _ hq; exfalso; have := hq.2.2 (Or.inl ⟨hrc, Or.inl hlt3_nat⟩); omega
          · intro _ _ _ _; exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, hnb1_fl, Or.inl (by rw [hnb1_e, hrc]), fun _ => by rw [hnb1_e, hrc]⟩
        · have hge3 : ¬ (n.sent.val < 3) := fun h => hlt3 (by simpa [LinkEffect.max_multicast_solicit_eq] using h)
          let acts : nd.Actions := { nd.NO_ACTIONS with queued := .Unreachable }
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, acts) := by
            exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_unreachable hrc hlt3)
          obtain ⟨s1, a6⟩ :=
            apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 none acts (by simp [acts, LinkEffect.no_actions_eq])
              (by simp)
              ⟨fun h => by simp [acts, LinkEffect.no_actions_eq] at h, fun h => by simp [acts, LinkEffect.no_actions_eq] at h⟩
              (fun _ h => by cases h)
              (by simp)
          obtain ⟨hroom_case, hfull_case⟩ := a6.unreachable_slot rfl
          refine ⟨s1, {
            run := ?_
            cache_pure := a6.cache_pure
            now_eq := a6.now_eq
            own_eq := a6.own_eq
            own_len_eq := a6.own_len_eq
            retrans_ms_eq := a6.retrans_ms_eq
            reachable_ms_eq := a6.reachable_ms_eq
            notices_eq := a6.notices_eq
            owed_up_len_ge := a6.owed_up_len_ge
            others_kept := a6.others_kept
            quiet_row := ?_
            failed_row := ?_
            failed_row_end := ?_
            failed_clear := (fun h => by rw [hfl] at h; cases h)
            noop := ?_
            active := (fun _ _ hlt16 heq => by have := a6.unreachable_len rfl hlt16; split at this <;> omega) }⟩
          · unfold discovery.Link.neighbour_timer
            simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
              Std.bind_ok, uncurry_apply_pair]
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
              have := hcp.unreachable_pos
              omega
            · have hs1_eq := hfull_case hroom; subst hs1_eq
              rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
          · intro nb hnb _ hbf hnsat
            by_cases hroom : s.owed_up_len.val < 32
            · obtain ⟨dl, hdlv, hslot⟩ := hroom_case hroom
              rw [hslot, Option.some.injEq] at hnb; subst hnb
              dsimp only; rw [hdlv]; unfold activeAt
              have := hcp.unreachable_pos
              omega
            · have hs1_eq := hfull_case hroom; subst hs1_eq
              rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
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
          notices_eq := rfl
          owed_up_len_ge := le_refl _
          others_kept := (fun _ _ _ => rfl)
          quiet_row := ?_
          failed_row := ?_
          failed_row_end := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := (fun _ _ => rfl)
          active := ?_ }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel]
        · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
          exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro _ _ _ _; exact ⟨n, hn_get, hnz, hfl, Or.inl hrc, id⟩
    | Probe =>
      by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
      · by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
        · have hlt3_nat : n.sent.val < 3 := by simpa [LinkEffect.max_unicast_solicit_eq] using hlt3
          let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
            exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_resend hrc hlt3)
          obtain ⟨s1, a6⟩ :=
            apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some n.entry) acts (by simp [acts, LinkEffect.no_actions_eq])
              (fun _ => hfl)
              ⟨fun h => by simp [acts] at h, fun _ => ⟨n.entry, rfl, hrc⟩⟩
              (fun _ _ _ _ h => by simp [acts] at h)
              (fun _ proposal incomplete => Option.some.inj proposal ▸ incomplete)
          obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, hnb1_s⟩ := a6.some_slot (by simp [acts, LinkEffect.no_actions_eq]) n.entry rfl
          have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
          refine ⟨s1, {
            run := ?_
            cache_pure := a6.cache_pure
            now_eq := a6.now_eq
            own_eq := a6.own_eq
            own_len_eq := a6.own_len_eq
            retrans_ms_eq := a6.retrans_ms_eq
            reachable_ms_eq := a6.reachable_ms_eq
            notices_eq := a6.notices_eq
            owed_up_len_ge := a6.owed_up_len_ge
            others_kept := a6.others_kept
            quiet_row := ?_
            failed_row := ?_
            failed_row_end := ?_
            failed_clear := (fun h => by rw [hfl] at h; cases h)
            noop := ?_
            active := ?_ }⟩
          · unfold discovery.Link.neighbour_timer
            simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
              Std.bind_ok, uncurry_apply_pair]
            exact a6.run
          · intro nb hnb _ _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; unfold LiveRowQuiet; rw [hnb1_e, hnb1_since, a6.now_eq, a6.retrans_ms_eq]
            exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
          · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
          · intro nb hnb _ hbf _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_fl] at hbf; cases hbf
          · intro _ hq; exfalso; have := hq.2.2 (Or.inr hrc); omega
          · intro _ _ _ _; exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, hnb1_fl, Or.inr (Or.inr ⟨by rw [hnb1_e, hrc], Or.inr (Or.inr (by rw [hnb1_since]; omega))⟩), fun looked => by rw [hrc] at looked; cases looked⟩
        · have hge3 : ¬ (n.sent.val < 3) := fun h => hlt3 (by simpa [LinkEffect.max_unicast_solicit_eq] using h)
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
            exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc hlt3)
          obtain ⟨s1, a6⟩ :=
            apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 none nd.NO_ACTIONS (by simp [LinkEffect.no_actions_eq])
              (by simp)
              ⟨fun h => by simp [LinkEffect.no_actions_eq] at h, fun h => by simp [LinkEffect.no_actions_eq] at h⟩
              (fun _ h => by cases h)
              (by simp)
          obtain ⟨hslot0, _⟩ := a6.none_slot (by simp [LinkEffect.no_actions_eq]) rfl
          refine ⟨s1, {
            run := ?_
            cache_pure := a6.cache_pure
            now_eq := a6.now_eq
            own_eq := a6.own_eq
            own_len_eq := a6.own_len_eq
            retrans_ms_eq := a6.retrans_ms_eq
            reachable_ms_eq := a6.reachable_ms_eq
            notices_eq := a6.notices_eq
            owed_up_len_ge := a6.owed_up_len_ge
            others_kept := a6.others_kept
            quiet_row := ?_
            failed_row := ?_
            failed_row_end := ?_
            failed_clear := (fun h => by rw [hfl] at h; cases h)
            noop := ?_
            active := ?_ }⟩
          · unfold discovery.Link.neighbour_timer
            simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
              Std.bind_ok, uncurry_apply_pair]
            exact a6.run
          · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [LinkEffect.no_neighbour6_eq] at hnbz
          · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [LinkEffect.no_neighbour6_eq] at hnbz
          · intro nb hnb hnbz _ _; rw [hslot0, Option.some.injEq] at hnb; subst hnb; simp [LinkEffect.no_neighbour6_eq] at hnbz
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
          notices_eq := rfl
          owed_up_len_ge := le_refl _
          others_kept := (fun _ _ _ => rfl)
          quiet_row := ?_
          failed_row := ?_
          failed_row_end := ?_
          failed_clear := (fun h => by rw [hfl] at h; cases h)
          noop := (fun _ _ => rfl)
          active := ?_ }⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel]
        · intro nb hnb _ _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
          exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro nb hnb _ hbf _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; rw [hfl] at hbf; cases hbf
        · intro _ _ _ _; exact ⟨n, hn_get, hnz, hfl, Or.inr (Or.inr ⟨hrc, Or.inr (Or.inr (by omega))⟩), id⟩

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
        exact LinkEffect.nud_step_reachable_timeout hrc
      obtain ⟨s1', apply6_existing_slot_pure_post⟩ :=
        apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') nd.NO_ACTIONS (by simp [LinkEffect.no_actions_eq])
          (fun _ => hn_live)
          ⟨fun h => by simp [LinkEffect.no_actions_eq] at h, fun h => by simp [LinkEffect.no_actions_eq] at h⟩
          (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp [en'] at h2)
          (by simp [en'])
      have happ := apply6_existing_slot_pure_post.run
      have hpl1 := apply6_existing_slot_pure_post.some_slot
      obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_fl, _⟩ := hpl1 (by simp [LinkEffect.no_actions_eq]) en' rfl
      have hexec : discovery.Link.neighbour_timer Mem s s.now n = ok s1' := by
        unfold discovery.Link.neighbour_timer
        simp only [hn_live, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, decide_eq_true hel, hnud,
          Std.bind_ok, uncurry_apply_pair]
        exact happ
      rw [hexec, ok.injEq] at hnt
      subst hnt
      exact ⟨nb1, hnb1_get, hnb1_a, hnb1_fl, Or.inl (by simp [hnb1_e, en'])⟩
    · unfold discovery.Link.neighbour_timer at hnt
      simp only [hn_live, Bool.false_eq_true, ↓reduceIte, hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel,
        ok.injEq] at hnt
      subst hnt
      exact ⟨n, hn_get, rfl, hn_live, Or.inr hrc⟩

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
