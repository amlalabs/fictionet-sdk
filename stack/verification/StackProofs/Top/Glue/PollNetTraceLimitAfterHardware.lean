import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceStationCallStep

/-! # The receive limit after `set_hardware_addr`

At a reached state the call writes Link's station address, or leaves the state as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

variable {model : PublicModel p}

/-- `setHardwareAddr` keeps the receive limit Link holds. -/
theorem PublicCall.setHardwareAddr_limit (reached : PublicReached p before model)
    {address : Option (Std.Array U8 6#usize)} {answer : Bool} {next : Stack p.R p.MB}
    (ran : Stack.set_hardware_addr before.ifaceState.stack address = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
  rcases stack_set_hardware_addr_moves reached ran with ⟨station, -, -, -, -, same, -⟩ | ⟨-, -, same, -⟩
  · exact congrArg (fun s : p.State => s.ifaceState.stack.link.receive_limit) same
  · exact congrArg (fun s : p.State => s.ifaceState.stack.link.receive_limit) same

#print axioms PublicCall.setHardwareAddr_limit

end StackGlue.Poll
