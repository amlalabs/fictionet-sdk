import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanOpen

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `listen` moves a reached state to a reached state. -/
theorem PublicCall.listen_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.tcp.ListenError} {next : p.TcpTable}
      (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)) :
    (PublicCall.listen (p := p) (before := before) handle minted endpoint answer next ran : PublicCall p before
    (before.withTcp next)).Steps model := by
  obtain ⟨⟨calls, done⟩, mtu⟩ := public_tcp_listen_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  exact .tcpRan rfl reached done mtu

#print axioms PublicCall.listen_steps

end StackGlue.Poll
