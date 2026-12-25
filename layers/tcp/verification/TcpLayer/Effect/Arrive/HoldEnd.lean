import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Max64

/-! # When the hold of an ECN-Echo ends

The hold of an ECN-Echo ends one RTO after the echo (RFC 3168 section 6.1.2). An echo that finds an
older hold does not end it earlier: `holdEndFrom before deadline` is the later of the two ends. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The end of the hold after an echo whose own end is `deadline`; `before` is the ECN state ahead
of the echo. -/
def holdEndFrom (before : conn.EcnState) (deadline : U64) : U64 :=
  if before.timer_hold then greater before.hold_end deadline else deadline

/-- Without an older hold the end is that of this echo. -/
theorem holdEndFrom_free {before : conn.EcnState} (free : before.timer_hold = false)
    (deadline : U64) : holdEndFrom before deadline = deadline := by
  unfold holdEndFrom
  rw [free]
  rfl

/-- The hold runs at least to the end of this echo. -/
theorem le_holdEndFrom (before : conn.EcnState) (deadline : U64) :
    deadline.val ≤ (holdEndFrom before deadline).val := by
  unfold holdEndFrom
  split
  · rw [greater_val]; exact Nat.le_max_right _ _
  · exact Nat.le_refl _

/-- An older hold is not cut short. -/
theorem holdEndFrom_kept {before : conn.EcnState} {deadline : U64}
    (held : before.timer_hold = true) :
    before.hold_end.val ≤ (holdEndFrom before deadline).val := by
  unfold holdEndFrom
  rw [ite_eq_left held, greater_val]
  exact Nat.le_max_left _ _

/-- The end is the end of this echo or that of the older hold. -/
theorem holdEndFrom_cases (before : conn.EcnState) (deadline : U64) :
    holdEndFrom before deadline = deadline ∨
      (before.timer_hold = true ∧ holdEndFrom before deadline = before.hold_end) := by
  unfold holdEndFrom greater
  cases before.timer_hold
  · exact Or.inl rfl
  · simp only [↓reduceIte]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨trivial, rfl⟩

end TcpEffect
