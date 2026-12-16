import StackProofs.Top.Glue.PollNetTraceUdpEnds

/-! # What keeps the ends read off the crossing list -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- Items that finish no datagram. -/
theorem UdpEndsRead.quiet {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {crossed added : List PublicUdpHistoryItem} (reads : UdpEndsRead accepted ended crossed)
    (passes : ∀ item ∈ added, item.finish = none) : UdpEndsRead accepted ended (crossed ++ added) := by
  unfold UdpEndsRead at *
  rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr passes, List.append_nil]
  exact reads

/-- One more accepted datagram. -/
theorem UdpEndsRead.born {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {crossed : List PublicUdpHistoryItem} (reads : UdpEndsRead accepted ended crossed) (new : PublicUdpOrdinalEntry) :
    UdpEndsRead (accepted ++ [new]) ended crossed := by
  refine List.Forall₂.imp (fun _ _ one => ?_) reads
  obtain ⟨entry, at_, shown⟩ := one
  exact ⟨entry, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_, shown⟩

#print axioms UdpEndsRead.quiet
#print axioms UdpEndsRead.born

end StackGlue.Poll
