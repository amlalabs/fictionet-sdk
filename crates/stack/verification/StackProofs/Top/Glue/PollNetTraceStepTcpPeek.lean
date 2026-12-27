import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpPeek` moves a reached state to a reached state. -/
theorem PublicCall.tcpPeek_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {max : Usize} {answer : core.result.Result
    (Slice U8) sockets.tcp.RecvError}
      (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle max = ok answer) :
    (PublicCall.tcpPeek (p := p) (before := before) handle minted max answer ran : PublicCall p before
      before).StepsSaw model := .quiet rfl reached

#print axioms PublicCall.tcpPeek_steps

end StackGlue.Poll
