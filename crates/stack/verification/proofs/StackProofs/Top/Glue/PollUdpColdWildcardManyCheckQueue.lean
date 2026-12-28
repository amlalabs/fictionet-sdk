import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpConfiguredCheck

/-! # One row's queue with tracked wildcards, after a native source check

Given that a native check rewrote each entry's source check in its place, the
tracked wildcards are still the entries at their indexes, with the check the
native run wrote, and the other entries still stand, in order, for the same
ordinary packets. Two tracked wildcards may be equal in every octet: only their
indexes are read. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The tracked wildcard after a native source check at `s4`, `s6`: the same
occurrence at the same index, held when the host has a source in its family and
unchecked when it has none, whatever the check was before. -/
def ColdWildcardTracked.rechecked (s4 : U32) (s6 : U128) (t : ColdWildcardTracked) :
    ColdWildcardTracked :=
  { t with phase := if coldWildcardFallbackOk t.occ.family s4 s6 then .syncedHeld else .unchecked }

theorem ColdWildcardTracked.rechecked_check (s4 : U32) (s6 : U128) (t : ColdWildcardTracked) :
    (t.rechecked s4 s6).phase.queuedCheck =
      some (if coldWildcardFallbackOk t.occ.family s4 s6 then .Held else .Unchecked) := by
  unfold ColdWildcardTracked.rechecked
  dsimp only
  split <;> rfl

/-- The phase a check leaves is true of the configuration it was made at. -/
theorem ColdWildcardTracked.rechecked_queuedPhase (c : Cfg) (chosen : Usize)
    (err : Option fictionet_interface_datagrams.SendRefusal) (t : ColdWildcardTracked) :
    (t.rechecked c.s4 c.s6).QueuedPhase c chosen err := by
  unfold ColdWildcardTracked.QueuedPhase ColdWildcardTracked.rechecked
  by_cases held : coldWildcardFallbackOk t.occ.family c.s4 c.s6 = true <;> simp [held]

end StackGlue.Poll
