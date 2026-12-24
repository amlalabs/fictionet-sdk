import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpPeekSlice` moves a reached state to a reached state. -/
theorem PublicCall.tcpPeekSlice_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError} {filled : Slice U8}
      (ran : sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, filled)) :
    (PublicCall.tcpPeekSlice (p := p) (before := before) handle minted out answer filled ran : PublicCall p before
      before).StepsSaw model := .quiet rfl reached

#print axioms PublicCall.tcpPeekSlice_steps

end StackGlue.Poll
