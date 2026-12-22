import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanConsume
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpConsume` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.tcpConsume_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.RecvError} {next : p.TcpTable}
      (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran : PublicCall p before
    (before.withTcp next)).SocketSteps model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_consume_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu) ran
  exact .tcpRan rfl reached done mtu

#print axioms PublicCall.tcpConsume_socket_steps

end StackGlue.Poll
