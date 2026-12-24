import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpStatus` moves a reached state to a reached state. -/
theorem PublicCall.tcpStatus_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result sockets.tcp.TcpStatus
      sockets.InvalidHandle}
      (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok answer) :
    (PublicCall.tcpStatus (p := p) (before := before) handle minted answer ran : PublicCall p before before).StepsSaw
      model := .quiet rfl reached

#print axioms PublicCall.tcpStatus_steps

end StackGlue.Poll
