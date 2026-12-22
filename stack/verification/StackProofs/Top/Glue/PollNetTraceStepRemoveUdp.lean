import StackProofs.Top.Glue.PollNetTraceStepCloseUdp
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `removeUdp` moves a reached state to a reached state. -/
theorem PublicCall.removeUdp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.Sockets}
      (ran : sockets.SocketSet.remove_udp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.removeUdp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withSockets next)).Steps model := by
  obtain ⟨close, rest⟩ := socketSet_remove_udp_closes ran
  obtain ⟨us, rfl⟩ : ∃ us, next = { before.sockets with udp := us } := ⟨_, rest⟩
  obtain ⟨after, seen, valid, there⟩ := PublicCall.closeUdp_steps reached (minted := minted) close
  exact ⟨after, seen, ⟨valid.follows, valid.device, valid.ipSteps, valid.frames, valid.bypass, valid.read, valid.overLimit⟩, there⟩

#print axioms PublicCall.removeUdp_steps

end StackGlue.Poll
