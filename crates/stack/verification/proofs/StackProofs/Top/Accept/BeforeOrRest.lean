import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.WakeLeast

/-! # An answer is in time for `t`, or the stack is at rest at `t`

`before_or_rest`, for both questions about the next poll: what `WakesFor` asks of a time `t` from the question on
is given by the answer, or is a fact of a stack at rest at `t`, whose clock is not past the question. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

theorem before_or_rest (reached : PublicReached p before m) {wake : U64}
    (selected : PublicWakeSelected p.tcp p.udp before.ifaceState before.sockets wake) {asked : fictionet_core.Time}
    {due : Option fictionet_core.Time} {delay : Option core.time.Duration}
    (read : PublicWakeAnswer before.ifaceState.stack.last_now asked wake due delay) {t : Nat}
    (from_ : msOf (readMicros before.ifaceState.stack.last_now asked) ≤ t) :
    Before (readMicros before.ifaceState.stack.last_now asked) (due.map (·.micros.val)) (t + 1) ∨
      (before.ifaceState.stack.last_now.val ≤ msOf (readMicros before.ifaceState.stack.last_now asked) ∧
        AtRest before t) := by
  rcases now_or_past read reached.lower.maxTime with same | ⟨clock, past⟩
  · rw [same]
    exact .inl ⟨_, rfl, by split <;> first | assumption | rfl⟩
  by_cases early : wake.val ≠ U64.max ∧ wake.val < t + 1
  · exact .inl (before_under read (Nat.le_refl _) early)
  · exact .inr ⟨clock, clock.trans from_, fun _ also => by rw [wake_selected_one also selected]; omega⟩

end StackAccept
