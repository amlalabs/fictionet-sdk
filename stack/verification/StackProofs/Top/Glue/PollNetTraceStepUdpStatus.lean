import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `udpStatus` moves a reached state to a reached state. -/
theorem PublicCall.udpStatus_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result sockets.udp.UdpStatus
      sockets.InvalidHandle}
      (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok answer) :
    (PublicCall.udpStatus (p := p) (before := before) handle minted answer ran : PublicCall p before before).StepsSaw
      model := .quiet rfl reached

#print axioms PublicCall.udpStatus_steps

end StackGlue.Poll
