import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome

/-! # Marking a failed IPv6 lookup under any number of queued cold wildcards

`ColdWildcardManyBody.mark_failed` is the frame for the native marking loop: only
`wait_v6` changes in the table and only resolutions change in the run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyFailedMark

/-- What a queued entry sends does not depend on its packet's resolution. -/
theorem RetainedSendOf.with_resolution {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {packet : Udp.Host.PendingSend}
    (sent : RetainedSendOf c ports boots pay m packet) (r : Udp.Host.SendResolution) :
    RetainedSendOf c ports boots pay m { packet with resolution := r } :=
  { sent with accepted := ⟨sent.accepted.reported, sent.accepted.accepted, sent.accepted.origin⟩ }

end ColdWildcardManyFailedMark

#print axioms RetainedSendOf.with_resolution
end StackGlue.Poll
