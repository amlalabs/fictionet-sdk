import StackProofs.Top.Glue.PollNetTraceStepCloseUdp
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `removeUdp` moves a reached state to a reached state. It shows no step of Link, none of IP, and
of UDP none that copies the configuration. -/
theorem PublicCall.removeUdp_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.Sockets}
      (ran : sockets.SocketSet.remove_udp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.removeUdp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withSockets next)).SocketSteps model := by
  obtain ⟨close, rest⟩ := socketSet_remove_udp_closes ran
  obtain ⟨us, rfl⟩ : ∃ us, next = { before.sockets with udp := us } := ⟨_, rest⟩
  obtain ⟨after, seen, valid, noLink, noIp, noUdp, there⟩ := PublicCall.closeUdp_socket_steps reached (minted := minted) close
  exact ⟨after, seen, ⟨valid.follows, valid.device, valid.ipSteps, valid.frames, valid.bypass, valid.read, valid.overLimit⟩, noLink, noIp, noUdp, there⟩

#print axioms PublicCall.removeUdp_socket_steps

end StackGlue.Poll
