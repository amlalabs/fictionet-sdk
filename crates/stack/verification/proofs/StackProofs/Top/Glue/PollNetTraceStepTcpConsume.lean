import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanConsume

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpConsume` moves a reached state to a reached state. -/
theorem PublicCall.tcpConsume_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.RecvError} {next : p.TcpTable}
      (ran : sockets.calls.TcpCallsMutATcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran : PublicCall p before
    (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_consume] at ran
  obtain ⟨calls, named, done⟩ := public_tcp_consume_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) ran
  exact .tcpRan rfl reached named done

#print axioms PublicCall.tcpConsume_steps

end StackGlue.Poll
