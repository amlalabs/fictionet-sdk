import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingQuietPull

/-! # A finite run of `Udp.pull` while cold wildcards wait for a lookup: the trace

`ColdWildcardPullReadMove` is one native pull: its answer, the send the answer
reports, the failed wildcard that takes the report slot next, and the whole
history at the state it left. A pull with nothing owed is
`ColdWildcardResolvingPullMove`. `ColdWildcardPullAllTrace` puts the
pulls in order. With no lookup it is the ordinary or owing stage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native UDP state with everything the resolving stage says about it. -/
structure ColdWildcardPullAt (UM U P Rows Addr : Type) where
  table : ColdWildcardManyAt UM U P Rows Addr
  lookups : ColdWildcardLookups
  log : List ColdWildcardLookupEvent

/-- One native pull: the answer, the send it reports, the wildcard whose failed
lookup `hop` takes the report slot in the same call, and the state it left. -/
structure ColdWildcardPullRead (UM U P Rows Addr : Type) where
  answer : layer.Pulled Ab
  source : ColdWildcardPullSource
  refilled : Option (ColdWildcardOccurrence × U128)
  after : Udp UM U P Rows Addr

/-- What the wildcard log gains. -/
def ColdWildcardPullRead.logItems {UM U P Rows Addr : Type}
    (r : ColdWildcardPullRead UM U P Rows Addr) : List ColdWildcardEvent :=
  r.source.logItems ++ r.refilled.toList.map fun w => .unsentRefusal w.1 .AddressUnreachable6

/-- What the lookup log gains. -/
def ColdWildcardPullRead.lookupItems {UM U P Rows Addr : Type}
    (r : ColdWildcardPullRead UM U P Rows Addr) : List ColdWildcardLookupEvent :=
  r.refilled.toList.map fun w => .refused w.1 w.2

/-- The wildcards that leave their queues. -/
def ColdWildcardPullRead.leaves {UM U P Rows Addr : Type}
    (r : ColdWildcardPullRead UM U P Rows Addr) : List ColdWildcardOccurrence :=
  r.source.leaves.toList ++ r.refilled.toList.map (·.1)

end StackGlue.Poll
