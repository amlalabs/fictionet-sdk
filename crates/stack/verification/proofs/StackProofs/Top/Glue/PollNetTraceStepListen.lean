import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanOpen

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `listen` moves a reached state to a reached state. -/
theorem PublicCall.listen_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.tcp.ListenError} {next : p.TcpTable}
      (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)) :
    (PublicCall.listen (p := p) (before := before) handle minted endpoint answer next ran : PublicCall p before
    (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_listen] at ran
  obtain ⟨calls, named, done⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  exact .tcpRan rfl reached named done

#print axioms PublicCall.listen_steps

end StackGlue.Poll
