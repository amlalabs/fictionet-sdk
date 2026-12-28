import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollUdpConfiguredCheck

/-! # A queued wildcard after a native source check -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The wildcard after a native source check at `s4`, `s6`: held when the host has a source in its family,
unchecked when it has none, whatever the check was before. -/
def ColdWildcardTracked.rechecked (s4 : U32) (s6 : U128) (t : ColdWildcardTracked) : ColdWildcardTracked :=
  { t with check := if coldWildcardFallbackOk t.occ.family s4 s6 then .Held else .Unchecked }

/-- The check is true of the configuration it was made at. -/
theorem ColdWildcardTracked.rechecked_queuedPhase (c : Cfg) (t : ColdWildcardTracked) :
    (t.rechecked c.s4 c.s6).QueuedPhase c := by
  unfold ColdWildcardTracked.QueuedPhase ColdWildcardTracked.rechecked
  by_cases held : coldWildcardFallbackOk t.occ.family c.s4 c.s6 = true <;> simp [held]

end StackGlue.Poll
