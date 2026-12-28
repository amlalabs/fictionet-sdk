import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpRecvSlice` moves a reached state to a reached state. -/
theorem PublicCall.tcpRecvSlice_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError} {next : p.TcpTable} {filled : Slice U8}
      (ran : sockets.calls.TcpCallsMutATcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok
      (answer, next, filled)) :
    (PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out answer next filled ran : PublicCall p
      before (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_recv_slice] at ran
  obtain ⟨calls, named, done⟩ := public_tcp_recv_slice_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (fun _ _ place => (open_resolution_rows_ringWf reached.tcp.1 place).2) ran
  exact .tcpRan rfl reached named done

#print axioms PublicCall.tcpRecvSlice_steps

end StackGlue.Poll
