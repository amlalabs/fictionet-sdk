import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceUdpRecv

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `udpRecvSlice` moves a reached state to a reached state. -/
theorem PublicCall.udpRecvSlice_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8} {answer : core.result.Result
    (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError} {next : p.UdpTable} {filled : Slice U8}
      (ran : sockets.calls.UdpCallsMutAUdpSockets.recv_slice p.udp before.sockets.udp handle out = ok
      (answer, next, filled)) :
    (PublicCall.udpRecvSlice (p := p) (before := before) handle minted out answer next filled ran : PublicCall p
      before (before.withUdp next)).StepsSaw model := by
  rw [StackEffect.udp_view_recv_slice] at ran
  have native := native_udp_recv_slice_of_run p.storage.udpLayer
    (reached.udp.carrier.rows.readable p.storage.udpLayer) ran
  cases answer with
  | Ok _ =>
    obtain ⟨_, _, _, _, _, _, _, _, head, popped, rfl, _, _⟩ := native
    exact .udpTaken rfl reached head popped fun _ named => named
  | Err why =>
    cases why with
    | Truncated =>
      obtain ⟨_, _, _, _, _, _, _, _, head, _, rfl⟩ := native
      exact .udpSameRows rfl reached rfl (.of_row_write_same p.storage.udpLayer.rows head.read head.access) rfl
    | InvalidHandle | WouldBlock => exact .udpNothing rfl reached native.2 rfl

#print axioms PublicCall.udpRecvSlice_steps

end StackGlue.Poll
