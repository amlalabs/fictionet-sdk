import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `add_tcp` writes the set's own entries and leaves the TCP layer alone. -/
private theorem add_tcp_keeps_host {p : PublicProfile} {sockets_ next : p.Sockets}
    {answer : core.result.Result sockets.TcpHandle sockets.Full}
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp sockets_ = ok (answer, next)) :
    next = { sockets_ with tcp := next.tcp } ∧ next.tcp.host = sockets_.tcp.host := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at ran
  obtain ⟨⟨_, _⟩, added, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  obtain ⟨_, _, added⟩ := Library.bind_ok_inv added
  obtain ⟨⟨_, _, _⟩, _, added⟩ := Library.bind_ok_inv added
  simp only [Std.uncurry_apply_pair] at added
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj added
  exact ⟨rfl, rfl⟩

/-- `addTcp` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.addTcp_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : core.result.Result sockets.TcpHandle sockets.Full} {next : p.Sockets}
      (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (answer, next)) :
    (PublicCall.addTcp (p := p) (before := before) answer next ran : PublicCall p before
    (before.withSockets next)).SocketSteps model := by
  obtain ⟨same, host⟩ := add_tcp_keeps_host ran
  refine .quiet rfl ?_
  rw [show before.withSockets next = before.withTcp next.tcp from congrArg before.withSockets same]
  exact reached.tcpFacade host

#print axioms PublicCall.addTcp_socket_steps

end StackGlue.Poll
