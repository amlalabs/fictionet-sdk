import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySelected
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendWait
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendNative

/-! # An ordinary IPv6 send waits for its next hop, next to queued cold wildcards

Native `waiting_for_v6` stores the lookup on the chosen row, and `deferred` then
puts the row off. The ordinary run records that the packet waits for that lookup.
The packet stays first on its row, and every tracked wildcard keeps its index. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ordinary run starts to wait for the lookup `hop`. -/
abbrev udpWaitingEvent (hop : U128) : RetainedUdpEvent :=
  .configured (.pull (.base (.notice (.waiting hop.val))))

/-- The run with the packets `tagged'` queued, one of them now waiting. -/
abbrev udpRunWaiting (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) : RunWithConfig :=
  { res := { q.res with pending := tagged'.map Prod.snd }, live := q.live }

end StackGlue.Poll
