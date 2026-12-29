import LinkLayer.Lemmas.NoHangs.Defs
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Lemmas.NoHangs.PullKeeps
import LinkLayer.Lemmas.NoHangs.WakeAbove
import LinkLayer.Lemmas.NoHangs.RestTimers
import CoreProofs.Lemmas.NoHangs

/-! # A link that offers nothing and owes nothing up wakes later

A `prepare` at a time `now` before `u64::MAX / 2` that offers nothing, with
nothing owed up, leaves a wake after `now` (`prepared_wake_later`). Either the
layer below deferred a frame at the link's clock, or no frame is owed and both
timers are after `now` (`prepared_quiet`): before `u64::MAX / 2` they are after
the clock (`rest_timers_after`), and from there on they are at least the clock
(`prepare_none_read`), itself past `now`.

So does a rest (`rest_wake_later`), since its `pull` finds nothing: it keeps the
mark of the deferred frame, or takes its fast path and keeps the link. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls
open LinkLayerWakeProgress (SolicitAtInv)

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What a `prepare` that offers nothing leaves while nothing is owed up. -/
theorem prepared_quiet {s s₁ : lm.State} {now : U64} (g : NhGround s) (early : now.val < U64.max / 2)
    (run : lm.layer.prepare s now = ok (none, s₁)) (up : s₁.owed_up_len = 0#usize) :
    now.val ≤ s₁.now.val ∧ (LinkEffect.deferredAt s₁.deferred s₁.now = true ∨
      (s₁.owed_len = 0#usize ∧ now.val < s₁.arp_due.val ∧ now.val < s₁.due.val)) := by
  have hmax := u64_max_nat
  obtain ⟨c, q, inv, hsol, -⟩ := g
  obtain ⟨-, clock, left⟩ := prepare_none_read inv hsol run
  have clockv : s₁.now.val = max s.now.val (min now.val (U64.max - 1)) := by
    rw [clock, LinkEffect.advancedNow_val]
    omega
  refine ⟨by omega, or_iff_not_imp_left.mpr fun held => ?_⟩
  obtain ⟨owed, timers⟩ := left.resolve_left held
  obtain ⟨arp, due⟩ := timers (by rw [up]; rfl)
  by_cases low : s₁.now.val < U64.max / 2
  · obtain ⟨-, arp, due⟩ := rest_timers_after inv hsol run up clockv low (Bool.eq_false_iff.mpr held)
    exact ⟨owed, by omega, by omega⟩
  · exact ⟨owed, by omega, by omega⟩

/-- **A link that offers nothing and owes nothing up wakes after the call's time.** No premise says that no
frame is held back. -/
theorem prepared_wake_later {s s₁ : lm.State} {now w : U64} (g : NhGround s) (early : now.val < U64.max / 2)
    (run : lm.layer.prepare s now = ok (none, s₁)) (up : s₁.owed_up_len = 0#usize)
    (read : lm.layer.wake s₁ = ok w) : now.val < w.val := by
  obtain ⟨behind, quiet⟩ := prepared_quiet g early run up
  exact wake_gt up behind (by have := u64_max_nat; omega) quiet read

/-- **A poll of the link that finds nothing leaves a wake after the call's
time.** -/
theorem rest_wake_later {s s' : lm.State} {now w : U64} (g : NhGround s)
    (early : now.val < U64.max / 2)
    (rest : Rest lm.takes now s s')
    (ew : lm.takes.LayerInst.wake s' = ok w) : now.val < w.val := by
  have hmax := u64_max_nat
  obtain ⟨s₁, run, pulled⟩ := rest
  have ⟨c, q, inv, hsol, _⟩ := g
  obtain ⟨⟨_, inv₁⟩, clock, -⟩ := prepare_none_read inv hsol run
  have reached : min now.val (U64.max - 1) ≤ s₁.now.val := by rw [clock, LinkEffect.advancedNow_val]; omega
  have up := LinkLayerNdCore.owed_up_zero_of_pull_nothing inv₁ reached pulled
  obtain ⟨behind, quiet⟩ := prepared_quiet g early run up
  rcases quiet with held | ⟨owed, arp, due⟩
  · obtain ⟨mark, now', up'⟩ := pull_nothing_keeps inv₁ reached pulled
    exact wake_gt up' (by rw [now']; exact behind) (by omega) (.inl (by rw [mark, now']; exact held)) ew
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj ((LinkEffect.pull_fast lm.mem s₁ now up due arp).symm.trans pulled))
    exact wake_gt up behind (by omega) (.inr ⟨owed, arp, due⟩) ew

#print axioms prepared_wake_later
#print axioms rest_wake_later

end LinkNoHangs
