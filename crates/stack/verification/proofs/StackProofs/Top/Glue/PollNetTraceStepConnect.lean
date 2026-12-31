import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanConnect

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `connect` moves a reached state to a reached state. -/
theorem PublicCall.connect_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {remote : addresses.Endpoint}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.tcp.ConnectError}
    {next : p.TcpTable} {nextIface : p.Iface}
      (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState remote
        endpoint = ok (answer, next, nextIface)) :
    (PublicCall.connect (p := p) (before := before) handle minted remote endpoint answer next nextIface ran :
      PublicCall p before ({ before with ifaceState := nextIface, sockets :=
      { before.sockets with tcp := next } })).StepsSaw model := by
  obtain ⟨calls, named, done⟩ := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows reached.lower.deviceMtu (fun _ _ => trivial)
      (StackEffect.tcp_view_connect _ ▸ ran)
  have frame := StackEffect.tcpSockets_connect_frame (StackEffect.tcp_view_connect _ ▸ ran)
  have cx := congrArg (·.cx) frame
  have lower : PublicLowerReached p nextIface model :=
    (reached.sameStack (congrArg (·.stack) frame) (congrArg (·.now) frame) (tcp_connect_keeps_device_mtu
      (StackEffect.tcp_view_connect _ ▸ ran))
      (reached.lower.held.same_link (congrArg (·.stack.link) frame) (congrArg (liveAddrs4 ·.stack.ip) frame)
        (congrArg (givenGateways ·.stack.ip) frame) cx (congrArg (·.changed) frame)
        (congrArg (ipConfiguredCidrs6 ·.stack.ip) frame))).lower
  exact .tcpRanOn (call := .connect handle minted remote endpoint answer next nextIface ran) lower rfl reached named
    (.same p.storage.tcpLayer.rows _) done

#print axioms PublicCall.connect_steps

end StackGlue.Poll
