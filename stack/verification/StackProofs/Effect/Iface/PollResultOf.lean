module

public import FictionetStack.Groups.iface_PollResult
import all FictionetStack.Groups.iface_PollResult

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- What a poll reports: whether a socket changed. -/
theorem poll_result_of_eq (changed : Bool) :
    iface.poll_result_of changed = ok (if changed then .SocketStateChanged else .None) := by
  cases changed <;> rfl

end StackEffect
