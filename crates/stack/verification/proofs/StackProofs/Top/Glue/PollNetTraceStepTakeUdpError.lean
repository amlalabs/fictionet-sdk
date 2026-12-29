import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceUdpFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `takeUdpError` moves a reached state to a reached state. -/
theorem PublicCall.takeUdpError_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result
    (Option sockets.udp.UdpError) sockets.InvalidHandle} {next : p.UdpTable}
      (ran : sockets.calls.UdpCallsMutAUdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.takeUdpError (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withUdp next)).StepsSaw model := by
  rw [StackEffect.udp_view_take_error] at ran
  obtain ⟨taken, fields⟩ := udp_take_error_of_run p.storage.udpEntries ran
  refine .quiet rfl (reached.udpFacade (by rw [fields]) ?_ ?_ (by rw [fields]; exact ⟨rfl, rfl⟩))
  · have table := reached.udp.carrier.table
    cases taken with
    | stale _ same => rw [same]; exact table
    | taken _ _ _ _ written => exact table.settings fields written rfl rfl rfl rfl (.inr rfl)
  · cases taken with
    | stale _ same => rw [same]; exact reached.udp.rooms
    | taken _ _ _ _ written => exact reached.udp.rooms.entryWritten fields written rfl

#print axioms PublicCall.takeUdpError_steps

end StackGlue.Poll
