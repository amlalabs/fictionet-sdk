import LinkLayer.Top.NeighbourWake
import StackProofs.Top.Accept.Full6Release

/-! # Link wakes when a full IPv6 neighbour cache releases a hop -/

open Aeneas Aeneas.Std Result
open LinkLayerForm LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackAccept

/-- For a nonzero hop, the end of the wait for a cache place bounds Link's wake. -/
theorem wake_by_full6_release
    {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {clock : U64} {log : List LinkConfigEv}
    {crossed : LinkCrossed} {cs : LinkConfigState} {config : fictionet_layer_link.memory.Config}
    (rel : LinkClockRelBody c₀ s clock log crossed cs)
    (called : LinkCalled config False s) (assigned : ∃ a, cs.state.nd.assigned a = true)
    {hop : U128} (nonzero : hop ≠ 0#u128) {from_ t : Nat} (clock_le : clock.val ≤ from_)
    (time : from_ < t)
    (full : Full6 cs.state.nd from_ (ip6Of hop).toList)
    (room : ¬ Full6 cs.state.nd t (ip6Of hop).toList) :
    ∃ w, linkLayer.wake s = ok w ∧ w.val ≠ U64.max ∧ w.val ≤ t := by
  rcases full.release time.le room with ⟨a, named, cooling, expired⟩ | ⟨_, _, cached, incomplete, due⟩
  · obtain rfl : a = ip6Of hop := Vector.toList_inj.mp named
    exact rel.wake_by_cooldown called nonzero clock_le cooling expired
  · exact rel.wake_by_retransmission called assigned cached incomplete due

end StackAccept
