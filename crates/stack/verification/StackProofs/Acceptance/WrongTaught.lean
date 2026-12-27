import StackProofs.Acceptance.LinkRules

/-! # A failed lookup and the pair the program teaches

A host that gives up on an address for requests it sent before the program taught the pair is refused, and so is one that
still holds the address as failed. The count and the hold of every other address go on. -/

set_option autoImplicit false

namespace StackAccept

open _root_.Link.Calls

variable (address mac other : _root_.Link.Bytes) (q : State)

theorem gives_up_after_taught_refuted : ¬ (withNeighbour address mac q).ArpRetriesExhausted address := by
  rintro ⟨three, -⟩
  rw [withNeighbour, List.length_map, List.filter_filter, List.filter_eq_nil_iff.mpr (by grind)] at three
  cases three

theorem held_after_taught_refuted : ¬ (withNeighbour address mac q).ArpCoolingDown address := by
  simp [State.ArpCoolingDown, withNeighbour]

theorem taught_keeps_other_holds (differs : other ≠ address) :
    (withNeighbour address mac q).ArpCoolingDown other ↔ q.ArpCoolingDown other := by
  simp [State.ArpCoolingDown, withNeighbour, differs]

theorem taught_keeps_others (differs : other ≠ address) :
    (withNeighbour address mac q).ArpRetriesExhausted other ↔ q.ArpRetriesExhausted other := by
  have same : ∀ since, (withNeighbour address mac q).arp.unanswered.filter (fun x => decide (x.1 = other ∧ since ≤ x.2)) =
      q.arp.unanswered.filter fun x => decide (x.1 = other ∧ since ≤ x.2) := fun since => by
    rw [withNeighbour, List.filter_filter]
    exact List.filter_congr fun x _ => by grind
  have hold : (withNeighbour address mac q).failed4.find? (fun row => row.1 == other) =
      q.failed4.find? fun row => row.1 == other := by
    rw [withNeighbour, List.find?_filter]
    congr 1; grind
  simp only [State.ArpRetriesExhausted, same, hold]
  rfl

end StackAccept
