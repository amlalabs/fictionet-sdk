import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.NewTick

/-! # The prefix of `prepare` does not raise a weight of the tentative addresses

`prepare` first moves the clock, then runs the timers when they are due and
the prune when frames are owed (`LinkEffect.PrepareSettle`). Of the own
addresses, the timers only end a test (the address leaves `Tentative`), and
the clock and the prune touch none. So any weight `f` of the own addresses
that is zero on every address not tentative (`TentOnly f`) does not rise
(`settle_ownSum_le`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **The prefix of `prepare` does not raise a weight of the tentative
addresses.** -/
theorem settle_ownSum_le {c : _root_.Link.Calls.Config} {s s1 s2 s3 : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} (inv : StateInv c s q)
    (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3)
    (f : nd.Own → Nat) (hf : TentOnly f) :
    ownSum f s3 ≤ ownSum f s := by
  obtain ⟨a, tm, pr⟩ := settle
  rw [LinkEffect.advance_eq, ok.injEq] at a
  subst a
  have le : s.now.val ≤ (LinkEffect.advancedLink s now).now.val := by
    change s.now.val ≤ (LinkEffect.advancedNow s.now now).val
    rw [LinkEffect.advancedNow_val]; exact le_max_right _ _
  have inva : StateInv c (LinkEffect.advancedLink s now)
      (q.at (LinkEffect.advancedLink s now).now.val) := inv.tick _ le
  have h1 : ownSum f (LinkEffect.advancedLink s now) = ownSum f s := rfl
  obtain ⟨q2, inv2, n2, b2⟩ : ∃ q2, StateInv c s2 q2 ∧
      s2.now = (LinkEffect.advancedLink s now).now ∧
      ownSum f s2 ≤ ownSum f (LinkEffect.advancedLink s now) := by
    cases tm with
    | due hge htm =>
      have hdue : (LinkEffect.advancedLink s now).due.val ≤
          (LinkEffect.advancedLink s now).now.val := hge
      obtain ⟨t, es, q', post⟩ := LinkLayerNdCore.timers_spec inva
      rw [post.run, ok.injEq] at htm
      subst htm
      exact ⟨q', post.inv, post.now_eq, (linkBurst_timers_le inva post.run).2.2.2 f hf⟩
    | early _ => exact ⟨_, inva, rfl, le_refl _⟩
  cases pr with
  | owed _ hpr =>
    rw [← n2] at hpr
    exact ((linkBurst_prune_owed_le inv2 hpr).2 f hf).trans (b2.trans h1.le)
  | empty _ => exact b2.trans h1.le

#print axioms settle_ownSum_le

/-- **The prefix of `prepare` does not raise the frames the link can still
offer** (`tightCore`): the clock touches none of them, and the timers and
the prune raise none (`timers_parts`, `prune_owed_parts`). -/
theorem settle_tightCore_le {c : _root_.Link.Calls.Config} {s s1 s2 s3 : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} (inv : StateInv c s q)
    (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3) :
    tightCore s3 ≤ tightCore s := by
  obtain ⟨a, tm, pr⟩ := settle
  rw [LinkEffect.advance_eq, ok.injEq] at a
  subst a
  have le : s.now.val ≤ (LinkEffect.advancedLink s now).now.val := by
    change s.now.val ≤ (LinkEffect.advancedNow s.now now).val
    rw [LinkEffect.advancedNow_val]; exact le_max_right _ _
  have inva : StateInv c (LinkEffect.advancedLink s now)
      (q.at (LinkEffect.advancedLink s now).now.val) := inv.tick _ le
  have h1 : tightCore (LinkEffect.advancedLink s now) = tightCore s := rfl
  have core_of : ∀ {a b : lm.State}, TimersParts a b → tightCore b ≤ tightCore a := by
    intro a b parts
    have := parts.owed_le
    have := parts.rs_le
    have := parts.arp_eq
    have := parts.ns_le
    unfold tightCore
    omega
  obtain ⟨q2, inv2, n2, b2⟩ : ∃ q2, StateInv c s2 q2 ∧
      s2.now = (LinkEffect.advancedLink s now).now ∧
      tightCore s2 ≤ tightCore (LinkEffect.advancedLink s now) := by
    cases tm with
    | due hge htm =>
      have hdue : (LinkEffect.advancedLink s now).due.val ≤
          (LinkEffect.advancedLink s now).now.val := hge
      obtain ⟨t, es, q', post⟩ := LinkLayerNdCore.timers_spec inva
      rw [post.run, ok.injEq] at htm
      subst htm
      exact ⟨q', post.inv, post.now_eq, core_of (timers_parts inva post.run)⟩
    | early _ => exact ⟨_, inva, rfl, le_refl _⟩
  cases pr with
  | owed _ hpr =>
    rw [← n2] at hpr
    exact (core_of (prune_owed_parts inv2 hpr)).trans (b2.trans h1.le)
  | empty _ => exact b2.trans h1.le

#print axioms settle_tightCore_le

end LinkNoHangs
