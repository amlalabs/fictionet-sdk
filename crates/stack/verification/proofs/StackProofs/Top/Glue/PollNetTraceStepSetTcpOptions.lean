import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRanSettings

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setTcpOptions` moves a reached state to a reached state. -/
theorem PublicCall.setTcpOptions_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {options : sockets.tcp.TcpOptions}
    {answer : core.result.Result Unit sockets.tcp.OptionsError} {next : p.TcpTable}
      (ran : sockets.calls.TcpCallsMutATcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)) :
    (PublicCall.setTcpOptions (p := p) (before := before) handle minted options answer next ran : PublicCall p
      before (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_set_options] at ran
  obtain ⟨calls, named, done⟩ :=
    public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) ran
  exact .tcpRan rfl reached named done

#print axioms PublicCall.setTcpOptions_steps

end StackGlue.Poll
