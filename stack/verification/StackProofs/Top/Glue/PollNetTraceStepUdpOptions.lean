import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `udpOptions` moves a reached state to a reached state. -/
theorem PublicCall.udpOptions_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result sockets.udp.UdpOptions
      sockets.InvalidHandle}
      (ran : sockets.udp_calls.UdpSockets.options p.udp before.sockets.udp handle = ok answer) :
    (PublicCall.udpOptions (p := p) (before := before) handle minted answer ran : PublicCall p before
      before).StepsSaw model := .quiet rfl reached

#print axioms PublicCall.udpOptions_steps

end StackGlue.Poll
