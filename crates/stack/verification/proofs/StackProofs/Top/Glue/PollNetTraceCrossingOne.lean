import StackProofs.Top.Glue.PollNetTraceCrossing

/-! # A log of UDP crossed in one way

Each event of the log says what it passed, field by field, so two lists that crossed with one log are the same. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section Ends

variable {α : Type} {l l' : List α} {w x y z : α}

private theorem one_one : l ++ [x] = l' ++ [y] ↔ l = l' ∧ x = y :=
  ⟨fun is_ => by simpa using List.append_inj' is_ rfl, by rintro ⟨rfl, rfl⟩; rfl⟩

private theorem one_two : l ++ [x] = l' ++ [y, z] ↔ l = l' ++ [y] ∧ x = z := by
  rw [show l' ++ [y, z] = (l' ++ [y]) ++ [z] by simp]; exact one_one

private theorem two_one : l ++ [y, z] = l' ++ [x] ↔ l ++ [y] = l' ∧ z = x := by
  rw [show l ++ [y, z] = (l ++ [y]) ++ [z] by simp]; exact one_one

private theorem two_two : l ++ [w, x] = l' ++ [y, z] ↔ (l = l' ∧ w = y) ∧ x = z := by
  rw [show l ++ [w, x] = (l ++ [w]) ++ [x] by simp, one_two, one_one]

end Ends

/-- An event that wrote a datagram neither refused one nor handed up a report. -/
private theorem PublicSourceEvent.wrote_alone {event : PublicSourceEvent} {sent} (wrote : event.wrote = some sent) :
    event.refusedBelow = none ∧ event.passedUp = none := by
  unfold PublicSourceEvent.wrote at wrote
  split at wrote <;> first | exact ⟨rfl, rfl⟩ | cases wrote

/-- Nor does one that refused a datagram hand up a report. -/
private theorem PublicSourceEvent.refused_alone {event : PublicSourceEvent} {refused} (below : event.refusedBelow = some refused) :
    event.passedUp = none := by
  unfold PublicSourceEvent.refusedBelow at below
  split at below <;> first | rfl | cases below

theorem PublicUdpCrossing.unique {old : List PublicUdpSend} {log : PublicUdpLog} {a b : List PublicUdpHistoryItem}
    (first : PublicUdpCrossing old log a) (second : PublicUdpCrossing old log b) : a = b := by
  induction first generalizing b with
  | nil =>
    generalize is_ : ([] : PublicUdpLog) = log at second
    cases second <;> first | rfl | simp at is_
  | _ =>
    rename_i ih
    generalize is_ : (_ ++ _ : List PublicUdpEvent) = log at second
    cases second <;> simp only [one_one, one_two, two_one, two_two, List.append_eq_nil_iff, List.cons_ne_nil, and_false] at is_
    all_goals first
      | (cases is_.2; have alone := PublicSourceEvent.wrote_alone ‹_›; simp_all; done)
      | (cases is_.2; have alone := PublicSourceEvent.refused_alone ‹_›; simp_all; done)
      | grind [PublicSourceOccurrence.Asks.unique, PublicSourceEvent.wrote, PublicSourceEvent.refusedBelow,
          PublicSourceEvent.passedUp]

#print axioms PublicUdpCrossing.unique

end StackGlue.Poll
