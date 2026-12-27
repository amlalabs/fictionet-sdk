import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedOps
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanConnect

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `connect` moves a reached state to a reached state. -/
theorem PublicCall.connect_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {remote : sockets.Endpoint}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.tcp.ConnectError}
    {next : p.TcpTable} {context : iface.context.Context}
      (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx before.ifaceState.stack remote
        endpoint = ok (answer, next, context)) :
    (PublicCall.connect (p := p) (before := before) handle minted remote endpoint answer next context ran :
      PublicCall p before ({ before with ifaceState := { before.ifaceState with cx := context }, sockets :=
      { before.sockets with tcp := next } })).StepsSaw model := by
  obtain ⟨calls, named, done⟩ := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows reached.lower.deviceMtu (fun _ _ => trivial) ran
  have lower : PublicLowerReached p { before.ifaceState with cx := context } model :=
    (reached.sameStack (next := { before.ifaceState with cx := context }) rfl rfl (tcp_connect_keeps_device_mtu ran)
      (reached.lower.held.same_link rfl (context := tcpSockets_connect_moves_ports ran))).lower
  exact .tcpRanOn (call := .connect handle minted remote endpoint answer next context ran) lower rfl reached named done

#print axioms PublicCall.connect_steps

end StackGlue.Poll
