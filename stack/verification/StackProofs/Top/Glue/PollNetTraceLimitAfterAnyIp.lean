import StackProofs.Top.Glue.PollNetTraceProfile
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

/-! # The receive limit after `set_any_ip`

The call ends with the stack's copy of IP's settings, which keeps Link. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- `setAnyIp` keeps the receive limit Link holds. -/
theorem PublicCall.setAnyIp_limit {on : Bool} {next : Stack p.R p.MB}
    (ran : Stack.set_any_ip before.ifaceState.stack on = ok next) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
  obtain ⟨last, copy⟩ := set_any_ip_copies ran
  exact congrArg (fun l : StackDriven.LinkState => l.receive_limit) (copied_preserves_layers copy).1

#print axioms PublicCall.setAnyIp_limit

end StackGlue.Poll
