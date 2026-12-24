import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `udpPeekSlice` moves a reached state to a reached state. -/
theorem PublicCall.udpPeekSlice_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8} {answer : core.result.Result
    (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError} {filled : Slice U8}
      (ran : sockets.udp_calls.UdpSockets.peek_slice p.udp before.sockets.udp handle out = ok (answer, filled)) :
    (PublicCall.udpPeekSlice (p := p) (before := before) handle minted out answer filled ran : PublicCall p before
      before).StepsSaw model := .quiet rfl reached

#print axioms PublicCall.udpPeekSlice_steps

end StackGlue.Poll
