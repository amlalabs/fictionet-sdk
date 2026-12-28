import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSend
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome

/-! # What native steps do while a cold UDP wildcard waits for an IPv6 lookup

The outcomes of `udp_step`, of `failed_v6`, and of the pull that hands a SEND
error up, for any lookups. No lookup included, so a first wait is
`ColdWildcardResolvingNoSend.wildcardWaits` from a history with no lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The history after `events` and `log`, with these wildcards, refusal and lookups. -/
def ColdWildcardResolvingHistory.next (history : ColdWildcardResolvingHistory)
    (events : ColdWildcardEgressEvents) (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (lookups : ColdWildcardLookups) (log : List ColdWildcardLookupEvent) : ColdWildcardResolvingHistory :=
  ⟨history.base.next events tracked refusal, lookups, history.log ++ log⟩

end StackGlue.Poll
