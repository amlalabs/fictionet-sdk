import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `releaseTcp` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.releaseTcp_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.Sockets}
      (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.releaseTcp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withSockets next)).SocketSteps model := by
  obtain ⟨⟨calls, done⟩, mtu⟩ := public_tcp_release_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu) p.storage.tcpLayer.rows ran
  have alone := tcp_release_only ran
  generalize next.tcp = table at alone done mtu
  subst alone
  exact .tcpRan rfl reached done mtu

#print axioms PublicCall.releaseTcp_socket_steps

end StackGlue.Poll
