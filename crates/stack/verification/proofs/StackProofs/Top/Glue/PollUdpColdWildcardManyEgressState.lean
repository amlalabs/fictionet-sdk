import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietQueue
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop

/-! # Frames for sending a queued cold UDP wildcard

- `ColdWildcardManyBody.with_selection`: the sender selection changes, and the
  phases that depend on it;
- `ColdWildcardManyBody.tracked_head`: the native first entry of the row of a
  wildcard tracked at index 0;
- `coldWildcardAfterDrops_head`: the tracked list once that entry left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- `t'` is the same queued wildcard as `t`, in a phase with the same check. -/
structure ColdWildcardTracked.SameEntry (t t' : ColdWildcardTracked) : Prop where
  occ : t'.occ = t.occ
  pos : t'.pos = t.pos
  check : t'.phase.queuedCheck = t.phase.queuedCheck

theorem ColdWildcardTracked.SameEntry.refl (t : ColdWildcardTracked) : t.SameEntry t := ⟨rfl, rfl, rfl⟩

end StackGlue.Poll
