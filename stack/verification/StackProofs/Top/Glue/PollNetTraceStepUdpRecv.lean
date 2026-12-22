import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceUdpRecv
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `udpRecv` moves a reached state to a reached state. It shows no step of Link, none of IP, and of
UDP none that copies the configuration. -/
theorem PublicCall.udpRecv_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result
    (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError} {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.recv p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.udpRecv (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withUdp next)).SocketSteps model := by
  have native := native_udp_recv_of_run p.storage.udpLayer (reached.udp.carrier.rows.readable p.storage.udpLayer)
    ran
  cases answer with
  | Ok _ =>
    obtain ⟨_, _, _, _, _, _, _, _, head, popped, rfl, _, _⟩ := native
    exact .udpTaken rfl reached head popped
  | Err _ => exact .udpNothing rfl reached native

#print axioms PublicCall.udpRecv_socket_steps

end StackGlue.Poll
