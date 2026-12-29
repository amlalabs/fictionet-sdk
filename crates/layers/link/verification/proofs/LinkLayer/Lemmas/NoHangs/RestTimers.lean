import LinkLayer.Lemmas.WakeProgress.WakeStep
import LinkLayer.Effect.Wake
import LinkLayer.Inv.State.Memory

/-! # A `prepare` below `u64::MAX / 2` that offers nothing leaves both timers after the clock

Before `u64::MAX / 2`, with nothing deferred at the clock and nothing owed
up, a `prepare` that offers nothing leaves no frame owed and both timers
after the clock (`rest_timers_after`): the wake is past the clock by
the progress proof (`wake_step_progress`), and with a frame owed it would be
0. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls
open LinkLayerWakeProgress (SolicitAtInv)

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Before `u64::MAX / 2`, with nothing deferred at the clock and nothing owed
up, a `prepare` that offers nothing leaves no frame owed and both timers after
the clock. -/
theorem rest_timers_after {c : _root_.Link.Calls.Config} {s s₁ : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hp : lm.layer.prepare s now = ok (none, s₁))
    (up : s₁.owed_up_len = 0#usize)
    (clock : s₁.now.val = max s.now.val (min now.val (U64.max - 1)))
    (low : s₁.now.val < U64.max / 2)
    (hdef : LinkEffect.deferredAt s₁.deferred s₁.now = false) :
    s₁.owed_len = 0#usize ∧ s₁.now.val < s₁.arp_due.val ∧ s₁.now.val < s₁.due.val := by
  have hmax := u64_max_nat
  have plain := LinkEffect.wake_plain lm.mem s₁ hdef
  have big : (LinkEffect.plainWake s₁).val = U64.max ∨
      s₁.now.val < (LinkEffect.plainWake s₁).val := by
    by_cases hm : (LinkEffect.plainWake s₁).val = U64.max
    · exact .inl hm
    · have := (LinkLayerWakeProgress.wake_step_progress now s₁ (LinkEffect.plainWake s₁)
        inv hsol hp up plain hm (by omega)).1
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

end LinkNoHangs
