import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanSendWritten
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Top.Calls.IoAnswersCore

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpSendWritten` moves a reached state to a reached state. -/
theorem PublicCall.tcpSendWritten_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.SendError} {next : p.TcpTable}
      (ran : sockets.calls.TcpCallsMutATcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpSendWritten (p := p) (before := before) handle minted count answer next ran : PublicCall p
      before (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_send_written] at ran
  obtain ⟨calls, named, done⟩ := public_tcp_send_written_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) p.storage.tcpEntries p.storage.tcpBuffers
    (fun _ _ read owned => (TcpTop.row_wf_of_rel reached.tcp.1 read owned).1) ran
  exact .tcpRan rfl reached named done

#print axioms PublicCall.tcpSendWritten_steps

end StackGlue.Poll
