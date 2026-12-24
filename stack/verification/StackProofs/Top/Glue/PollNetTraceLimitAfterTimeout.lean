import StackProofs.Acceptance.PublicProfile
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollEgressState

/-! # The receive limit after `set_reassembly_timeout`

The call stores the timeout in IP's host, or leaves the stack as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- `setReassemblyTimeout` keeps the receive limit Link holds. -/
theorem PublicCall.setReassemblyTimeout_limit {timeout : time.Duration} {answer : Bool} {next : Stack p.R p.MB}
    (ran : Stack.set_reassembly_timeout before.ifaceState.stack timeout = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
  rcases StackEffect.set_reassembly_timeout_cases ran with ⟨-, -, same⟩ | ⟨-, -, same⟩
  · rw [same]; rfl
  · rw [same]

#print axioms PublicCall.setReassemblyTimeout_limit

end StackGlue.Poll
