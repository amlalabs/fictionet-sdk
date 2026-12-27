import StackProofs.Acceptance.NotAlone
import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # No public call moves the stack's clock back

The interface's clock is after a call the later of what it was and the time asked, or what it was (`now_after`), and
the stack's clock is that time in milliseconds (`last_now_eq_msOf`). -/

open fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

theorem last_now_grows {p : PublicProfile} {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (call : PublicCall p before after) :
    before.ifaceState.stack.last_now ≤ after.ifaceState.stack.last_now := by
  obtain ⟨_, _, -, there⟩ := public_call_steps call reached
  have later : before.ifaceState.now.micros.val ≤ after.ifaceState.now.micros.val := by
    rw [now_after reached call]
    split <;> first | exact Int.le_max_left _ _ | exact Int.le_refl _
  have ms := msOf_mono later
  rwa [← last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead,
    ← last_now_eq_msOf there.lower.maxTime there.lower.timeRead] at ms

#print axioms last_now_grows

end StackAcceptJoin
