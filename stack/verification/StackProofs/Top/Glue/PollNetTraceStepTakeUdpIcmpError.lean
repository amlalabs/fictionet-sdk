import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceUdpFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `takeUdpIcmpError` moves a reached state to a reached state. -/
theorem PublicCall.takeUdpIcmpError_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result
    (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle} {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.take_icmp_error p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.takeUdpIcmpError (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withUdp next)).Steps model := by
  obtain ⟨taken, fields⟩ := udp_take_icmp_error_of_run p.storage.udpEntries ran
  refine .quiet rfl (reached.udpFacade (by rw [fields]) ?_ ?_)
  · have table := reached.udp.carrier.table
    cases taken with
    | stale _ same => rw [same]; exact table
    | taken _ _ _ _ written => exact table.settings fields written rfl rfl rfl rfl (.inr rfl)
  · cases taken with
    | stale _ same => rw [same]; exact reached.udp.rooms
    | taken _ _ _ _ written => exact reached.udp.rooms.entryWritten fields written rfl

#print axioms PublicCall.takeUdpIcmpError_steps

end StackGlue.Poll
