import FictionetStack.Groups.Stack_receive_limit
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
theorem PublicCall.setReassemblyTimeout_limit {timeout : core.time.Duration} {answer : Bool} {next : stackOn! p.link p.ip}
    (ran : Stack.set_reassembly_timeout p.link.mem p.ip.mem before.ifaceState.stack timeout = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack := by
  rcases StackEffect.set_reassembly_timeout_cases ran with ⟨-, -, same⟩ | ⟨-, -, same⟩
  · rw [same]; rfl
  · rw [same]

end StackGlue.Poll
