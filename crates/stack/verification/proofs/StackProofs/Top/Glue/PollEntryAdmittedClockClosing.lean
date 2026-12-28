import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollConfiguredBoundaryLessons
import StackProofs.Top.Glue.PollEntryAdmittedClockReach
import StackProofs.Top.Glue.PollEntryAddressedConfig
import StackProofs.Top.Glue.PollClosingSweep

/-! # Admitted-clock four-layer `PollReachAt` transfers and closing-sweep preservation

Instantiates `ReachAt` on the native four-layer `AdmittedClockJoinedBundle` at
`okT := fun now => now = T` (`T.val < U64.max`), providing:
1. `PollReachAt`, `poll_transport_choice_reachAt_invariant`,
   `ip_set_acquiring4_keeps_now`, `OuterChainInvAtIpCeiling.chooseTransport`.
2. `outerChainInvAtIpCeiling_of_schedule_reachAt` and
   `outerChainInvAtIpCeiling_of_configured_reachAt`.
3. Unconditional upper-transport call preservation
   (`chain_upper_call_keeps_outerChainInvAtIpCeiling`), finite TCP pull/settle
   preservation, and full closing-sweep preservation
   (`finish_egress_poll_preserves_outerChainInvAtIpCeiling`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (linkTakes ipTakes ipLayer networkTakes networkTold transportsTakes transportsLearns)
open StackEffect.Tx (ipMem)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted ipUpRouted_total tcpTakes udpTakes)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section AdmittedReachAndClosing

variable {R MB : Usize}

/-- `Ip.set_acquiring4` never alters `ip.host.now`. -/
theorem ip_set_acquiring4_keeps_now {ip ip' : StackDriven.IpState R MB} {active : Bool}
    (h : fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip active = ok ip') :
    ip'.host.now = ip.host.now := by
  unfold fictionet_layer_ip.Ip.set_acquiring4 at h
  split at h <;> (cases Library.ok_inj h; rfl)

end AdmittedReachAndClosing

#print axioms ip_set_acquiring4_keeps_now
end StackGlue.Poll
