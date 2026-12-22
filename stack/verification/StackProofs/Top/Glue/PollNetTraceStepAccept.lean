import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `accept` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.accept_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {listener : sockets.listener.Listening} {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError} {next : p.Sockets}
    {kept : sockets.listener.Listening}
      (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
    (PublicCall.accept (p := p) (before := before) listener minted answer next kept ran : PublicCall p before
    (before.withSockets next)).SocketSteps model := by
  obtain ⟨⟨⟨calls, done⟩, mtu⟩, alone⟩ :=
    public_tcp_accept_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu) p.storage.tcpLayer.rows ran
  generalize next.tcp = table at alone done mtu
  subst alone
  exact .tcpRan rfl reached done mtu

#print axioms PublicCall.accept_socket_steps

end StackGlue.Poll
