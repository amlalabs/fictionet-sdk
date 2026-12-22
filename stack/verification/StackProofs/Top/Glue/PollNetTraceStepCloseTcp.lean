import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `closeTcp` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.closeTcp_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.TcpTable}
      (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.closeTcp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withTcp next)).SocketSteps model := by
  obtain ⟨⟨calls, done⟩, mtu⟩ := public_tcp_close_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    p.storage.tcpLayer.rows ran
  exact .tcpRan rfl reached done mtu

#print axioms PublicCall.closeTcp_socket_steps

end StackGlue.Poll
