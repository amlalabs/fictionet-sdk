import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.NeighbourWake
import LinkLayer.Top.NotCooling
import StackProofs.Top.Accept.Full6Keeps

/-! # Link wakes when a full IPv6 neighbour cache releases a hop -/

open Aeneas Aeneas.Std Result
open LinkLayerForm LinkLayerState LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

/-- For a nonzero hop, the end of the wait for a cache place bounds Link's wake. -/
theorem wake_by_full6_release
    {c₀ : _root_.Link.Calls.Config} {s : lm.State} {clock : U64} {log : List LinkConfigEv}
    {crossed : LinkCrossed} {cs : LinkConfigState} {config : fictionet_layer_link.memory.Config}
    (rel : LinkClockRelBody c₀ s clock log crossed cs)
    (called : LinkCalled config False s) (assigned : ∃ a, cs.state.nd.assigned a = true)
    (asks : ∀ b, AsksFirst cs.state.nd b)
    {hop : U128} (nonzero : hop ≠ 0#u128) {from_ t : Nat} (clock_le : clock.val ≤ from_)
    (time : from_ < t)
    (full : Full6 cs.state.nd from_ (ip6Of hop).toList)
    (room : ¬ Full6 cs.state.nd t (ip6Of hop).toList) :
    ∃ w, lm.layer.wake s = ok w ∧ w.val ≠ U64.max ∧ w.val ≤ t := by
  by_contra later
  obtain ⟨a, named, missing, unlisted, others, distinct, eight, held⟩ := full
  obtain rfl : a = ip6Of hop := Vector.toList_inj.mp named
  refine room ⟨_, rfl, missing, unlisted, others, distinct, eight, fun b member => ?_⟩
  obtain ⟨e, cached, listed | ⟨looks, -⟩ | ⟨answers, cooling, -⟩⟩ := held b member
  · exact ⟨e, cached, .inl listed⟩
  all_goals have warm := rel.not_cooling cached (clock_le.trans time.le)
  · exact ⟨e, cached, .inr (.inl ⟨looks, full6_keeps (asks b) warm ⟨e, cached, looks⟩
      ((rel.lookup_keeps_or_wakes called assigned cached looks t).resolve_right later)⟩)⟩
  · exact ⟨e, cached, .inr (.inr ⟨answers, by_contra fun ended =>
      later (rel.wake_by_cooldown called nonzero clock_le cooling ended), warm⟩)⟩

end StackAccept
