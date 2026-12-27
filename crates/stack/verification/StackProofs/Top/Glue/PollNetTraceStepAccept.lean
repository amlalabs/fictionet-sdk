import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanAccept

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `accept` moves a reached state to a reached state. -/
theorem PublicCall.accept_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {listener : sockets.listener.Listening} {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError} {next : p.Sockets}
    {kept : sockets.listener.Listening}
      (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
    (PublicCall.accept (p := p) (before := before) listener minted answer next kept ran : PublicCall p before
    (before.withSockets next)).StepsSaw model := by
  obtain ⟨calls, named, done, alone⟩ :=
    public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu) p.storage.tcpLayer.rows ran
  have named' : (PublicCall.accept (p := p) (before := before) listener minted answer next kept ran).TcpCallsOf calls :=
    named
  generalize next.tcp = table at alone done
  subst alone
  exact .tcpRan rfl reached named' done

#print axioms PublicCall.accept_steps

end StackGlue.Poll
