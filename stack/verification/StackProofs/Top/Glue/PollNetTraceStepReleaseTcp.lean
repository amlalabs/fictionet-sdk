import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanClose

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `releaseTcp` moves a reached state to a reached state. -/
theorem PublicCall.releaseTcp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.Sockets}
      (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.releaseTcp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withSockets next)).StepsSaw model := by
  obtain ⟨calls, named, done⟩ := public_tcp_release_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (timed := true) p.storage.tcpLayer.rows ran
  have alone := tcp_release_only ran
  generalize next.tcp = table at alone done
  subst alone
  exact .tcpRan rfl reached named done

#print axioms PublicCall.releaseTcp_steps

end StackGlue.Poll
