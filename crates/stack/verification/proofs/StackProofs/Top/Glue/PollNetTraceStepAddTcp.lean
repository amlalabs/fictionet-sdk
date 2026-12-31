import StackProofs.Top.Glue.PollNetTraceSaw

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `addTcp` moves a reached state to a reached state. -/
theorem PublicCall.addTcp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {buffers : sockets.layout.TcpBuffers} {answer : core.result.Result sockets.TcpHandle sockets.Full} {next : p.Sockets}
      (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (answer, next)) :
    (PublicCall.addTcp (p := p) (before := before) buffers answer next ran : PublicCall p before
    (before.withSockets next)).StepsSaw model := by
  obtain ⟨_, _, _, calls, grown, named, -, -, done⟩ := public_tcp_add_calls (laws := p.storage.tcpLayer)
    (mtu := model.base.mtu) p.storage.tcpMemory p.storage.tcpEntries ran
  have named' : (PublicCall.addTcp (p := p) (before := before) buffers answer next ran).TcpCallsOf calls := named
  have alone := tcp_add_only ran
  generalize next.tcp = table at alone done
  subst alone
  exact .tcpRanOn (iface := before.ifaceState) (next := table) reached.lower rfl reached named' grown done

#print axioms PublicCall.addTcp_steps

end StackGlue.Poll
