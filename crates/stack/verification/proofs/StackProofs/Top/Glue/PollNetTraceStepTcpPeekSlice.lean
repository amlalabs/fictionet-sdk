import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Effect.Sockets.TcpPeekSlice

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpPeekSlice` moves a reached state to a reached state. -/
theorem PublicCall.tcpPeekSlice_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError} {next : p.TcpTable} {filled : Slice U8}
      (ran : sockets.calls.TcpCallsMutATcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    (PublicCall.tcpPeekSlice (p := p) (before := before) handle minted out answer next filled ran : PublicCall p before
      (before.withTcp next)).StepsSaw model :=
  .quiet rfl (reached.tcpFacade (StackEffect.tcpSockets_peek_slice_effect.mp
    (StackEffect.tcp_view_peek_slice _ ▸ ran)).host)

#print axioms PublicCall.tcpPeekSlice_steps

end StackGlue.Poll
