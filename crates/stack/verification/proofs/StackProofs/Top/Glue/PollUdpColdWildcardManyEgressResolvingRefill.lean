import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst

/-! # Native `queue_failed_v6` with wildcards whose lookup failed

With the SEND error slot empty the native scan takes the first row whose lookup
failed. Its first entry may be an ordinary packet or a tracked wildcard. The
wildcard's refusal does not enter the ordinary run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem ColdWildcardLookup.native_failed {l : ColdWildcardLookup} (failed : l.native = .Failed) :
    ∃ hop, l = .failed hop := by
  cases l with
  | failed hop => exact ⟨hop, rfl⟩
  | none | resolving _ => cases failed

end StackGlue.Poll
