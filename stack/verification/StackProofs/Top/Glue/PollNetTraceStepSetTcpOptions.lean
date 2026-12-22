import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanSettings
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setTcpOptions` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.setTcpOptions_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {options : sockets.tcp.TcpOptions}
    {answer : core.result.Result Unit sockets.tcp.OptionsError} {next : p.TcpTable}
      (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)) :
    (PublicCall.setTcpOptions (p := p) (before := before) handle minted options answer next ran : PublicCall p
      before (before.withTcp next)).SocketSteps model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_set_options_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu) ran
  exact .tcpRan rfl reached done mtu

#print axioms PublicCall.setTcpOptions_socket_steps

end StackGlue.Poll
