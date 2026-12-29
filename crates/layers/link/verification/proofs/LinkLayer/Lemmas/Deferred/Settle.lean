import LinkLayer.Lemmas.Nd.Core.PruneOwed

/-! # What `prepare`'s prefix does to the deferral mark

The clock step, the timers and the prune keep the deferral mark, so the mark
`prepare` reads is the one it was called with, read at the advanced clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerDeferred

variable {lm : _root_.Link.Calls.LinkMemory}

/-- No deferral mark at the time `t`. -/
def Undeferred (s : lm.State) (t : Nat) : Prop :=
  ∀ x : U64, s.deferred = .At x → x.val ≠ t

/-- `prepare`'s prefix keeps the mark, and leaves the advanced clock. -/
structure SettleKeeps (s s1 s3 : lm.State) (now : U64) : Prop where
  deferred_eq : s3.deferred = s.deferred
  now_eq : s3.now = s1.now
  now_val : s1.now.val = max s.now.val (min now.val (U64.max - 1))

theorem settle_keeps {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {now : U64} {s1 s2 s3 : lm.State}
    (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3) : SettleKeeps s s1 s3 now := by
  have hadv := settle.advance
  rw [advance_spec, ok.injEq] at hadv
  have hnow1 : s1.now.val = max s.now.val (min now.val (U64.max - 1)) := by
    rw [← hadv]; dsimp only; rw [advance_now_val]
  have hle : s.now.val ≤ s1.now.val := by rw [hnow1]; exact Nat.le_max_left _ _
  have inv1 : StateInv c s1 (q.at s1.now.val) := by
    have h := inv.tick s1.now hle
    have e : ({ s with now := s1.now } : lm.State) = s1 := by rw [← hadv]
    rw [e] at h; exact h
  have hd1 : s1.deferred = s.deferred := by rw [← hadv]
  have h2 : s2.deferred = s.deferred ∧ s2.now = s1.now ∧ ∃ q2, StateInv c s2 q2 := by
    cases settle.timers with
    | due hdue run =>
      obtain ⟨s', es, q', post⟩ := LinkLayerNdCore.timers_spec inv1
      rw [post.run, ok.injEq] at run
      subst run
      exact ⟨post.deferred_eq.trans hd1, post.now_eq, q', post.inv⟩
    | early _ => exact ⟨hd1, rfl, _, inv1⟩
  obtain ⟨hd2, hn2, q2, inv2⟩ := h2
  have h3 : s3.deferred = s2.deferred ∧ s3.now = s2.now := by
    cases settle.prune with
    | owed _ run =>
      obtain ⟨s', es, q', post⟩ := LinkLayerNdCore.prune_owed_spec inv2
      have hp := post.run
      rw [hn2] at hp
      rw [hp, ok.injEq] at run
      subst run
      exact ⟨post.deferred_eq, post.now_eq⟩
    | empty _ => exact ⟨rfl, rfl⟩
  exact { deferred_eq := h3.1.trans hd2, now_eq := h3.2.trans hn2,
          now_val := hnow1 }

/-- With no mark at the advanced clock, `prepare` reads no deferral. -/
theorem settle_not_deferred {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {now : U64} {s1 s2 s3 : lm.State}
    (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3)
    (und : Undeferred s (max s.now.val (min now.val (U64.max - 1)))) :
    LinkEffect.deferredAt s3.deferred s3.now = false := by
  have k := settle_keeps inv settle
  cases hd : LinkEffect.deferredAt s3.deferred s3.now
  · rfl
  · rw [LinkEffect.deferredAt_true, k.deferred_eq, k.now_eq] at hd
    exact absurd (by rw [← k.now_val]) (und _ hd)

end LinkLayerDeferred
