import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingState
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

/-! # The table of a waiting wildcard, read without its lookup

`ColdWildcardManyResolvingBody.with_waits` is the frame for a change of nothing
but `wait_v6`. A proof can therefore read a resolving table as the old body on
the same table with those lookups taken off (`ready`), use the frames proved
there, and put the lookups back (`of_ready`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

@[simp] theorem ColdWildcardLookups.set_same (lookups : ColdWildcardLookups) (i : Usize)
    (l : ColdWildcardLookup) : lookups.set i l i = l := Function.update_self ..

theorem ColdWildcardLookups.set_other {lookups : ColdWildcardLookups} {i j : Usize}
    (l : ColdWildcardLookup) (other : j ≠ i) : lookups.set i l j = lookups j := Function.update_of_ne other ..

end StackGlue.Poll
