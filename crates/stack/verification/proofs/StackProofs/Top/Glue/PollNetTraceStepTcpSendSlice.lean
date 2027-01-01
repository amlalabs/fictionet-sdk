import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanSendSlice
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Join.Released

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpSendSlice` moves a reached state to a reached state. -/
theorem PublicCall.tcpSendSlice_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {data : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.SendError} {next : p.TcpTable}
      (ran : sockets.calls.TcpCallsMutATcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
    (PublicCall.tcpSendSlice (p := p) (before := before) handle minted data answer next ran : PublicCall p before
    (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_send_slice] at ran
  obtain ⟨calls, named, done⟩ := public_tcp_send_slice_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) p.storage.tcpBuffers (fun _ _ place => ⟨fun owned => (TcpTop.row_wf_of_rel reached.tcp.1 place owned).1,
      reached.tcp.1.owned_of_send place⟩) ran
  exact .tcpRan rfl reached named done

#print axioms PublicCall.tcpSendSlice_steps

end StackGlue.Poll
