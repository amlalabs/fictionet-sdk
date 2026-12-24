import StackProofs.Acceptance.LinkRules

/-! # The count of ARP requests after the program teaches a pair (#1498)

A host that gives up on an address for requests it sent before the program taught the pair is refused. The count for every
other address goes on. -/

set_option autoImplicit false

namespace StackAccept

open _root_.Link.Calls

variable (address mac other : _root_.Link.Bytes) (q : State)

theorem gives_up_after_taught_refuted : ¬ (withNeighbour address mac q).ArpRetriesExhausted address := by
  rintro ⟨three, -⟩
  rw [withNeighbour, List.length_map, List.filter_filter, List.filter_eq_nil_iff.mpr (by grind)] at three
  cases three

theorem taught_keeps_others (differs : other ≠ address) :
    (withNeighbour address mac q).ArpRetriesExhausted other ↔ q.ArpRetriesExhausted other := by
  have same : ∀ since, (withNeighbour address mac q).arp.unanswered.filter (fun x => decide (x.1 = other ∧ since ≤ x.2)) =
      q.arp.unanswered.filter fun x => decide (x.1 = other ∧ since ≤ x.2) := fun since => by
    rw [withNeighbour, List.filter_filter]
    exact List.filter_congr fun x _ => by grind
  simp only [State.ArpRetriesExhausted, same]
  rfl

end StackAccept
