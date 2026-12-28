import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanClose

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `abortTcp` moves a reached state to a reached state. -/
theorem PublicCall.abortTcp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.TcpTable}
      (ran : sockets.calls.TcpCallsMutATcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.abortTcp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_abort] at ran
  obtain ⟨calls, named, done⟩ := public_tcp_abort_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows ran
  exact .tcpRan rfl reached named done

#print axioms PublicCall.abortTcp_steps

end StackGlue.Poll
