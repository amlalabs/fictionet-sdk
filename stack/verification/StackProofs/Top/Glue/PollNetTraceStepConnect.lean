import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanConnect
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `connect` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.connect_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {remote : sockets.Endpoint}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.tcp.ConnectError}
    {next : p.TcpTable} {context : iface.context.Context}
      (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx remote
        endpoint = ok (answer, next, context)) :
    (PublicCall.connect (p := p) (before := before) handle minted remote endpoint answer next context ran :
      PublicCall p before ({ before with ifaceState := { before.ifaceState with cx := context }, sockets :=
      { before.sockets with tcp := next } })).SocketSteps model := by
  obtain ⟨⟨calls, done⟩, mtu⟩ := public_tcp_connect_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    p.storage.tcpLayer.rows reached.lower.deviceMtu ran
  have lower : PublicLowerReached p { before.ifaceState with cx := context } model :=
    (reached.sameStack (next := { before.ifaceState with cx := context }) rfl rfl (tcp_connect_keeps_device_mtu ran)).lower
  exact .tcpRanOn (call := .connect handle minted remote endpoint answer next context ran) lower rfl reached done mtu

#print axioms PublicCall.connect_socket_steps

end StackGlue.Poll
