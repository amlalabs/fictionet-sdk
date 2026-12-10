import LinkLayer.Effect.Wake
import LinkLayer.Lemmas.Deferred.Settle
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed

/-! # The link while the layer below deferred a frame at its time

Before its timers are due, a `prepare` that reads a deferral at the advanced
clock answers nothing and leaves the link as it was, the clock advanced, except
for owed anycast advertisements past their reply window, which it expires
(native `discovery.rs` `expire_anycast_owed`). Its `wake` while a frame is owed
is the next time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerDeferred

/-- A quiet `prepare` before the timers are due, with the deferral mark at the
advanced clock: only the clock and the owed ring change, the ring only by
expiring anycast advertisements past their reply window. -/
theorem prepare_held_before_due {c : _root_.Link.Calls.Config} {s next : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (early : max s.now.val (min now.val (U64.max - 1)) < s.due.val)
    (deferred : ∃ x : U64, s.deferred = .At x ∧ x.val = max s.now.val (min now.val (U64.max - 1)))
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (none, next)) :
    next = { s with now := next.now, owed := next.owed, owed_start := next.owed_start,
                    owed_len := next.owed_len } ∧
    next.now.val = max s.now.val (min now.val (U64.max - 1)) ∧
    ((∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
        ∀ t0 : U64, out.anycast_at = .At t0 →
          max s.now.val (min now.val (U64.max - 1)) < t0.val + 1001) →
      next = { s with now := next.now }) := by
  obtain ⟨x, hx, hxv⟩ := deferred
  have prun := (LinkEffect.prepare_effect Mem s now none next).mp run
  have heldAt : ∀ {s1 s2 s3 : ArrayLink}, LinkEffect.PrepareSettle Mem s now s1 s2 s3 →
      LinkEffect.deferredAt s3.deferred s3.now = true := by
    intro s1 s2 s3 settle
    have k := settle_keeps inv settle
    rw [LinkEffect.deferredAt_true, k.deferred_eq, hx]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [k.now_eq, k.now_val, hxv])
  cases prun with
  | due settle hdef => rw [heldAt settle] at hdef; cases hdef
  | idle settle hdef => rw [heldAt settle] at hdef; cases hdef
  | @held s1 s2 s3 _ settle _ tail =>
    have hadv := settle.advance
    rw [advance_spec, ok.injEq] at hadv
    have hs1_now : s1.now.val = max s.now.val (min now.val (U64.max - 1)) := by
      rw [← hadv]; exact advance_now_val s now
    have inv1 : StateInv c s1 (q.at s1.now.val) := by
      have h := inv.tick s1.now (by rw [hs1_now]; exact Nat.le_max_left _ _)
      have e : ({ s with now := s1.now } : ArrayLink) = s1 := by rw [← hadv]
      rw [e] at h; exact h
    have hs1_due : s1.due = s.due := by rw [← hadv]
    have hnot_due : ¬ (s1.now >= s1.due) := by
      intro h
      have : s1.due.val ≤ s1.now.val := h
      rw [hs1_due] at this; omega
    have h12 : s1 = s2 := settle.timers.eq_of hnot_due
    subst h12
    obtain ⟨s', _, _, hexp⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
    have h3 : s3 = s' := by
      by_cases hpos : s1.owed_len > 0#usize
      · have hpr := settle.prune.run_of hpos
        rw [LinkEffect.prune_owed_eq, ite_eq_right hnot_due, Std.bind_ok, hexp.run] at hpr
        exact (Result.ok_injective hpr).symm
      · have h13 := settle.prune.eq_of hpos
        subst h13
        have hlen : s'.owed_len = s1.owed_len := by
          have hle := hexp.owed_len_le
          have h0 : ¬ (0 < s1.owed_len.val) := hpos
          exact UScalar.eq_of_val_eq (by omega)
        exact (hexp.kept (Or.inr hlen)).symm
    subst h3
    have hs3_due : s3.due = s.due := by rw [hexp.frame]; exact hs1_due
    have hnext : next = s3 := by
      refine tail.eq_of_not_due ?_
      intro h
      have : s3.due.val ≤ s1.now.val := h
      rw [hs3_due] at this; omega
    subst hnext
    have hs3_now : next.now = s1.now := by rw [hexp.frame]
    refine ⟨?_, by rw [hs3_now, hs1_now], ?_⟩
    · rw [hexp.frame, ← hadv]
    · intro fresh
      have hfresh : LinkLayerNdCore.AnycastOwedFresh s1 := by
        intro out hout t0 hat
        rw [hs1_now]
        rw [← hadv] at hout
        exact fresh out hout t0 hat
      rw [hexp.kept (Or.inl hfresh), ← hadv]

/-- `wake` while a frame is deferred at the link's time and a frame is owed,
with no record owed up: the next time, at most `u64::MAX - 1`. -/
theorem wake_deferred_owed (s : ArrayLink) (hdef : s.deferred = .At s.now)
    (hup : s.owed_up_len = 0#usize) (howed : s.owed_len > 0#usize) :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s = ok w ∧
      w.val = min (s.now.val + 1) (U64.max - 1) := by
  obtain ⟨w, hw, run⟩ := LinkEffect.wake_effect Mem s
  refine ⟨w, hw, ?_⟩
  cases run with
  | plain h => simp [hdef, LinkEffect.deferredAt] at h
  | held _ d =>
    cases d with
    | up h => rw [hup] at h; exact absurd h (by decide)
    | next _ _ hv => exact hv
    | timer _ hno => exact (hno (Or.inl howed)).elim

/-- Before the timers are due, with the deferral mark at the advanced clock,
`prepare` answers: nothing. -/
theorem prepare_held_exists {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (early : max s.now.val (min now.val (U64.max - 1)) < s.due.val)
    (deferred : ∃ x : U64, s.deferred = .At x ∧ x.val = max s.now.val (min now.val (U64.max - 1))) :
    ∃ next, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (none, next) := by
  obtain ⟨x, hx, hxv⟩ := deferred
  let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now }
  have hadv : Link.advance Mem s now = ok s1 := advance_spec s now
  have hs1_now : s1.now.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have inv1 : StateInv c s1 (q.at s1.now.val) :=
    inv.tick s1.now (by rw [hs1_now]; exact Nat.le_max_left _ _)
  have hnot_due : ¬ (s1.now >= s1.due) := by
    intro h
    have : s1.due.val ≤ s1.now.val := h
    change s.due.val ≤ s1.now.val at this
    omega
  obtain ⟨s', _, _, hexp⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
  obtain ⟨s3, hprune, hs3⟩ : ∃ s3, LinkEffect.PreparePrune Mem s1 s1.now s3 ∧
      s3 = { s1 with owed := s3.owed, owed_start := s3.owed_start, owed_len := s3.owed_len } := by
    by_cases hpos : s1.owed_len > 0#usize
    · refine ⟨s', .owed hpos ?_, hexp.frame⟩
      rw [LinkEffect.prune_owed_eq, ite_eq_right hnot_due, Std.bind_ok]
      exact hexp.run
    · exact ⟨s1, .empty hpos, rfl⟩
  have settle : LinkEffect.PrepareSettle Mem s now s1 s1 s3 :=
    { advance := hadv, timers := .early hnot_due, prune := hprune }
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = true := by
    rw [hs3, LinkEffect.deferredAt_true]
    change s.deferred = .At s1.now
    rw [hx]
    exact congrArg _ (UScalar.eq_of_val_eq (by rw [hxv, hs1_now]))
  have hnot_due3 : ¬ (s1.now >= s3.due) := by
    rw [hs3]; exact hnot_due
  by_cases hz : s3.owed_len = 0#usize
  · exact ⟨s3, (LinkEffect.prepare_effect Mem s now none s3).mpr (.held settle hdef (.idle hz hnot_due3))⟩
  · exact ⟨s3, (LinkEffect.prepare_effect Mem s now none s3).mpr (.held settle hdef (.owed hz))⟩

end LinkLayerDeferred
