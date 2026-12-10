import LinkLayer.Lemmas.NoHangs.Defs
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Lemmas.NoHangs.PullKeeps
import LinkLayer.Lemmas.NoHangs.WakeAbove
import LinkLayer.Lemmas.WakeProgress.WakeStep
import CoreProofs.Lemmas.NoHangs

/-! # A poll of the link that finds nothing wakes later

A rest (`prepare` offers nothing, then `pull` finds nothing) at a time
`now` before `u64::MAX / 2` leaves a wake after `now` (`rest_wake_later`):

* the layer below deferred a frame at the link's clock: the pull keeps the
  mark (`pull_nothing_keeps`), and the wake is the next time or a timer to
  come;
* otherwise no frame is owed, and both timers are after `now`: before
  `u64::MAX / 2` they are after the clock (`wake_step_progress`), and from
  there on they are at least the clock (`prepare_none_read`), itself past
  `now`. So the pull takes its fast path and keeps the link, and the wake
  is the earlier timer (`wake_gt`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls
open LinkLayerWakeProgress (SolicitAtInv)

set_option autoImplicit false

namespace LinkNoHangs

/-- Before `u64::MAX / 2`, with nothing deferred at the clock, a rest leaves
no frame owed and both timers after the clock. -/
theorem rest_timers_after {c : _root_.Link.Calls.Config} {s s₁ s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hp : linkLayer.prepare s now = ok (none, s₁))
    (hpull : linkTakes.pull s₁ now = ok (.Nothing, s'))
    (up : s₁.owed_up_len = 0#usize)
    (clock : s₁.now.val = max s.now.val (min now.val (U64.max - 1)))
    (low : s₁.now.val < U64.max / 2)
    (hdef : LinkEffect.deferredAt s₁.deferred s₁.now = false) :
    s₁.owed_len = 0#usize ∧ s₁.now.val < s₁.arp_due.val ∧ s₁.now.val < s₁.due.val := by
  have hmax := u64_max_nat
  have plain := LinkEffect.wake_plain Mem s₁ hdef
  have big : (LinkEffect.plainWake s₁).val = U64.max ∨
      s₁.now.val < (LinkEffect.plainWake s₁).val := by
    by_cases hm : (LinkEffect.plainWake s₁).val = U64.max
    · exact .inl hm
    · have := (LinkLayerWakeProgress.wake_step_progress now s₁ s' (LinkEffect.plainWake s₁)
        inv hsol hp hpull plain hm (by omega)).1
      exact .inr (by omega)
  have owed : s₁.owed_len = 0#usize := by
    by_contra ho
    have hpos : s₁.owed_len > 0#usize := by
      have : s₁.owed_len.val ≠ 0 := fun z => ho (UScalar.eq_of_val_eq z)
      change 0 < s₁.owed_len.val
      omega
    have e : LinkEffect.plainWake s₁ = 0#u64 := by simp [LinkEffect.plainWake, hpos]
    rw [e] at big
    simp at big
    omega
  have e : LinkEffect.plainWake s₁ = (if s₁.arp_due < s₁.due then s₁.arp_due else s₁.due) := by
    simp [LinkEffect.plainWake, owed, up]
  rw [e] at big
  have ba := s₁.arp_due.hmax
  have bd := s₁.due.hmax
  refine ⟨owed, ?_⟩
  split at big
  · rename_i lt
    have : s₁.arp_due.val < s₁.due.val := lt
    omega
  · rename_i nlt
    have : ¬ (s₁.arp_due.val < s₁.due.val) := nlt
    omega

/-- **A poll of the link that finds nothing leaves a wake after the call's
time.** -/
theorem rest_wake_later {s s' : ArrayLink} {now w : U64} (g : NhGround s)
    (early : now.val < U64.max / 2)
    (rest : Rest linkTakes now s s')
    (ew : linkTakes.LayerInst.wake s' = ok w) : now.val < w.val := by
  have hmax := u64_max_nat
  obtain ⟨c, q, inv, hsol, -⟩ := g
  obtain ⟨s₁, hp, hpull⟩ := rest
  have hp' : linkLayer.prepare s now = ok (none, s₁) := hp
  have ew' : linkLayer.wake s' = ok w := ew
  obtain ⟨⟨q₁, inv₁⟩, clock, cases₁⟩ := prepare_none_read inv hsol hp'
  have clockv : s₁.now.val = max s.now.val (min now.val (U64.max - 1)) := by
    rw [clock, LinkEffect.advancedNow_val]
    omega
  have nowle : now.val ≤ s₁.now.val := by omega
  have top : now.val < U64.max - 1 := by omega
  have le' : min now.val (U64.max - 1) ≤ s₁.now.val := by omega
  by_cases hdef : LinkEffect.deferredAt s₁.deferred s₁.now = true
  · obtain ⟨d, n, up⟩ := pull_nothing_keeps inv₁ le' hpull
    exact wake_gt up (by rw [n]; exact nowle) top (.inl (by rw [d, n]; exact hdef)) ew'
  · have hdef' : LinkEffect.deferredAt s₁.deferred s₁.now = false := by simpa using hdef
    have up₁ : s₁.owed_up_len = 0#usize :=
      LinkLayerNdCore.owed_up_zero_of_pull_nothing inv₁ le' hpull
    have bounds : s₁.owed_len = 0#usize ∧ now.val < s₁.arp_due.val ∧ now.val < s₁.due.val := by
      by_cases low : s₁.now.val < U64.max / 2
      · obtain ⟨owed, ha, hd⟩ := rest_timers_after inv hsol hp' hpull up₁ clockv low hdef'
        exact ⟨owed, by omega, by omega⟩
      · rcases cases₁ with h | ⟨owed, b⟩
        · rw [h] at hdef'
          cases hdef'
        · obtain ⟨ba, bd⟩ := b (by rw [up₁]; rfl)
          exact ⟨owed, by omega, by omega⟩
    obtain ⟨owed, ha, hd⟩ := bounds
    have fast := LinkEffect.pull_fast Mem s₁ now up₁ hd
    have hpull' : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem s₁ now = ok (.Nothing, s') := hpull
    rw [fast, ok.injEq, Prod.mk.injEq] at hpull'
    obtain ⟨-, e⟩ := hpull'
    subst e
    exact wake_gt up₁ nowle top (.inr ⟨owed, ha, hd⟩) ew'

#print axioms rest_wake_later

end LinkNoHangs
