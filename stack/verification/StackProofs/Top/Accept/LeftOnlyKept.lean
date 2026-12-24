import StackProofs.Acceptance.ControlOwed

/-! # What keeps `LeftOnly`

`LeftOnly` (Acceptance/ControlOwed.lean) is the form of `RecordsHold.linkLeft`, `ipLeft` and `tcpLeft` of the
whole-stack statement: every packet a layer was given and left alone is one its rules let it leave. It speaks of
each such packet at the moment it was left, so it is kept by everything that leaves no packet alone
(`LeftOnly.append`), and one packet more asks for what the clause says of that packet (`LeftOnly.offered`).

These are for any rules, reading and records. NOT here: any of the three clauses. Each waits for a fact of its layer
about the call that leaves a packet alone. -/

open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackAccept

variable {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {busy : List E → B → Prop}

/-- With nothing passed, no packet was left alone. -/
theorem leftOnly_nil (log : List E) : LeftOnly r rd busy log ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by
  intro before b after eq
  cases before <;> cases eq

/-- The log grows, and what passed since holds no packet left alone. -/
theorem LeftOnly.append {log more : List E} {events added : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log events) (taken : ∀ b, .offered b ∉ added) :
    LeftOnly r rd busy (log ++ more) (events ++ added) := by
  intro before b after eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest, rfl, later⟩ | ⟨rest, earlier, later⟩
  · exact (taken b (by rw [later]; simp)).elim
  · cases rest with
    | nil =>
      have here : added = .offered b :: after := later.symm
      exact (taken b (by rw [here]; simp)).elim
    | cons first rest =>
      obtain ⟨rfl, -⟩ := List.cons.inj later
      obtain ⟨done, since, split, kept, control, held⟩ := left before b rest earlier
      exact ⟨done, since ++ more, by rw [split, List.append_assoc], kept, control, held⟩

/-- One packet more is left alone, at a log whose rules were kept, when the rules let it be left and the
layer was busy. -/
theorem LeftOnly.offered {log more : List E} {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl}
    (left : LeftOnly r rd busy log events) (kept : Kept r rd log events)
    (control : r.controlOnly log (rd.below (downs events) (.record b)))
    (held : busy log (rd.below (downs events) (.record b))) :
    LeftOnly r rd busy (log ++ more) (events ++ [.offered b]) := by
  intro before b' after eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest, rfl, later⟩ | ⟨rest, earlier, later⟩
  · cases rest with
    | nil =>
      obtain ⟨same, -⟩ := List.cons.inj later
      cases same
      exact ⟨log, more, rfl, by simpa using kept, by simpa using control, by simpa using held⟩
    | cons first rest =>
      obtain ⟨-, empty⟩ := List.cons.inj later
      cases rest <;> cases empty
  · cases rest with
    | nil =>
      obtain ⟨same, -⟩ := List.cons.inj later
      cases same
      rw [List.append_nil] at earlier
      subst earlier
      exact ⟨log, more, rfl, kept, control, held⟩
    | cons first rest =>
      obtain ⟨rfl, -⟩ := List.cons.inj later
      obtain ⟨done, since, split, kept', control', held'⟩ := left before b' rest earlier
      exact ⟨done, since ++ more, by rw [split, List.append_assoc], kept', control', held'⟩

#print axioms leftOnly_nil
#print axioms LeftOnly.append
#print axioms LeftOnly.offered

end StackAcceptJoin
