import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setUdpOptions` moves a reached state to a reached state. -/
theorem PublicCall.setUdpOptions_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {options : sockets.udp.UdpOptions}
    {answer : core.result.Result Unit sockets.udp.UdpOptionsError} {next : p.UdpTable}
      (ran : sockets.calls.UdpCallsMutAUdpSockets.set_options p.udp before.sockets.udp handle options = ok
      (answer, next)) :
    (PublicCall.setUdpOptions (p := p) (before := before) handle minted options answer next ran : PublicCall p
      before (before.withUdp next)).StepsSaw model := by
  rw [StackEffect.udp_view_set_options] at ran
  have table := reached.udp.carrier.table
  have kept := (udpSockets_set_options_steady p.storage.udpEntries table minted ran).occupied table p.storage.udpLayer.rows
  obtain ⟨set, fields⟩ := udp_set_options_of_run p.storage.udpEntries ran
  refine .quiet rfl (reached.udpFacade (by rw [fields]) kept ?_)
  cases set with
  | stale _ same | zeroHop _ _ _ same => rw [same]; exact reached.udp.rooms
  | set _ _ _ _ _ written => exact reached.udp.rooms.entryWritten fields written rfl

#print axioms PublicCall.setUdpOptions_steps

end StackGlue.Poll
