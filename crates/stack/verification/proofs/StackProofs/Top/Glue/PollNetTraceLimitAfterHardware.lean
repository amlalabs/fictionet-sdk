import FictionetStack.Groups.Stack_receive_limit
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
    {address : Option (Std.Array U8 6#usize)} {answer : Bool} {next : stackOn! p.link p.ip}
    (ran : Stack.set_hardware_addr p.link.mem p.ip.mem before.ifaceState.stack address = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack := by
  rcases stack_set_hardware_addr_moves reached ran with ⟨station, -, -, -, -, same, -⟩ | ⟨-, -, same, -⟩
  · have kept := congrArg (fun s : p.State => Stack.receive_limit p.link.mem p.ip.mem s.ifaceState.stack) same
    exact kept
  · have kept := congrArg (fun s : p.State => Stack.receive_limit p.link.mem p.ip.mem s.ifaceState.stack) same
    exact kept

end StackGlue.Poll
