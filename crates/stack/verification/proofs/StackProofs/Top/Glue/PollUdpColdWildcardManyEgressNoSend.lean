import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendWait
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop

/-! # A native `udp_step` that sent nothing, with any number of cold wildcards

`coldWildcardMany_udp_step_no_send_of_run` follows the literal calls of every
successful `InterfaceOf.udp_step` whose result is not `.Sent`. Three cases are
left as `ColdWildcardNoSendBoundary`: an ordinary packet that IP or Link refused,
an ordinary packet that waits for an IPv6 lookup, and a wildcard that waits for
one. After the last, no history is `At` the returned sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

local notation "UdpState" => Udp UM U P Rows Addr

/-- The history after `events`, with these wildcards and this refusal. -/
def ColdWildcardEgressHistory.next (history : ColdWildcardEgressHistory) (events : ColdWildcardEgressEvents)
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    ColdWildcardEgressHistory :=
  ⟨history.events.append events, tracked, refusal⟩

/-- The source native code resolves for `occ`. -/
abbrev coldWildcardSource (occ : ColdWildcardOccurrence) (s : UdpState) : addresses.Address :=
  coldWildcardResolvedAddr occ.family s.source4 s.source6

end StackGlue.Poll
