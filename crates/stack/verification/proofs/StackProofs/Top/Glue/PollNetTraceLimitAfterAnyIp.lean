import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_receive_limit
import StackProofs.Acceptance.PublicProfile
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

/-! # The receive limit after `set_any_ip`

The call ends with the stack's copy of IP's settings, which keeps Link. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- `setAnyIp` keeps the receive limit Link holds. -/
theorem PublicCall.setAnyIp_limit {on : Bool} {next : stackOn! p.link p.R p.MB}
    (ran : Stack.set_any_ip p.link.mem before.ifaceState.stack on = ok next) :
    Stack.receive_limit p.link.mem next = Stack.receive_limit p.link.mem before.ifaceState.stack := by
  obtain ⟨last, copy⟩ := set_any_ip_copies ran
  have same := congrArg
    (fun l : p.link.State => Stack.receive_limit p.link.mem { before.ifaceState.stack with link := l })
    (copied_preserves_layers copy).1
  exact same

end StackGlue.Poll
