import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTrace
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts

/-! # What a run of pulls did with the histories, the wildcards and their lookups -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Two wildcards first on the same row are one. -/
theorem coldWildcard_first_unique {tracked : List ColdWildcardTracked}
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    {t t' : ColdWildcardTracked} (ht : t ∈ tracked) (ht' : t' ∈ tracked) (slot : t.occ.slot = t'.occ.slot)
    (pos : t.pos = 0) (pos' : t'.pos = 0) : t = t' := by
  induction ordered with
  | nil => cases ht
  | cons first _ ih =>
    rcases List.mem_cons.mp ht with rfl | h <;> rcases List.mem_cons.mp ht' with rfl | h'
    · rfl
    · have := first _ h' slot; omega
    · have := first _ h slot.symm; omega
    · exact ih h h'

end StackGlue.Poll
