import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `udpPeek` moves a reached state to a reached state. -/
theorem PublicCall.udpPeek_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result
    (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
      (ran : sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok answer) :
    (PublicCall.udpPeek (p := p) (before := before) handle minted answer ran : PublicCall p before before).StepsSaw
      model := .quiet rfl reached

#print axioms PublicCall.udpPeek_steps

end StackGlue.Poll
