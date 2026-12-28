import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietSelect

/-! # What `Udp.pull` leaves with any number of queued cold wildcards

A drop takes the first native entry of one row (`ColdWildcardHeadDropped`). The
wildcards behind it on that row move up one place and have their source checked
again; every other wildcard stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The wildcard with a source chosen by an earlier `prepare` forgotten: a pull
may choose another row. Any other wildcard is unchanged. -/
def ColdWildcardTracked.settled (t : ColdWildcardTracked) : ColdWildcardTracked :=
  { t with phase := match t.phase with | .prepared _ => .syncedHeld | phase => phase }

/-- The wildcard after the head of row `i` is dropped and the row's sources are
checked at `c`. -/
def ColdWildcardTracked.afterHead (c : Cfg) (i : Usize) (t : ColdWildcardTracked) : ColdWildcardTracked :=
  if t.occ.slot = i then ⟨t.occ, t.pos - 1, t.occ.recheckedPhase c⟩ else t

end StackGlue.Poll
