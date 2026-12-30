import StackProofs.Acceptance.LeftOnly
import StackProofs.Lemmas.OneCall

/-! # What a layer may leave alone, kept by its calls

`LeftOnly` is the clause of the whole-stack statement on the packets a layer left alone. `LeftOnly.grows` is what
`MeetsRfc.beside` asks to keep it beside the relation of a layer, for every layer. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Rfc Machines.Calls

set_option autoImplicit false

namespace StackAccept

section Generic

variable {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {busy : List E → B → Prop}

/-- With nothing passed, no packet was left alone. -/
theorem LeftOnly.nil (log : List E) : LeftOnly r rd busy log ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by
  intro before b after eq
  cases before <;> cases eq

/-- What a layer answers to an arrival is no packet left alone. -/
@[simp] theorem offered_not_mem_answer (b : Bl) (a : layer.Arrival Ab Rf) :
    (.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N) ∉ answer a := by
  cases a <;> simp [answer]

/-- A packet left for one reason was left for a weaker one. -/
theorem LeftOnly.mono {busy' : List E → B → Prop} {log : List E} {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log events) (weaker : ∀ l b, busy l b → busy' l b) : LeftOnly r rd busy' log events :=
  fun before b after is =>
    have ⟨done, later, same, kept, control, held⟩ := left before b after is
    ⟨done, later, same, kept, control, weaker _ _ held⟩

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

/-- No call leaves a packet alone but an arrival. -/
theorem LeftOnly.grows {log more : List E} {events added : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (_ : Kept r rd log events) (_ : Kept r rd (log ++ more) (events ++ added)) (call : OneCall added)
    (left : LeftOnly r rd busy log events) : LeftOnly r rd busy (log ++ more) (events ++ added) :=
  left.append call.none_offered

/-- The log grows while what crossed stays as it was. -/
theorem LeftOnly.append_log {log more : List E} {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log events) :
    LeftOnly r rd busy (log ++ more) events := by
  simpa using left.append (more := more) (added := []) (fun _ h => nomatch h)

/-- The log stays as it was, and what passed since holds no packet left alone. -/
theorem LeftOnly.append_events {log : List E} {events added : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log events) (taken : ∀ b, .offered b ∉ added) :
    LeftOnly r rd busy log (events ++ added) := by
  simpa using left.append (more := []) taken

/-- The first of what crossed keeps the clause. -/
theorem LeftOnly.of_append {log : List E} {events added : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log (events ++ added)) : LeftOnly r rd busy log events := by
  rintro before b after rfl
  exact left before b (after ++ added) (by simp)

/-- One packet more is left alone, at a log whose rules were kept, when the rules let it be left
and `busy` holds. -/
theorem LeftOnly.leave {log : List E} {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl}
    (left : LeftOnly r rd busy log events) (kept : Kept r rd log events)
    (control : r.controlOnly log (rd.below (downs events) (.record b)))
    (held : busy log (rd.below (downs events) (.record b))) :
    LeftOnly r rd busy log (events ++ [.offered b]) := by
  have at_ : ∃ done later, log = done ++ later ∧ Kept r rd done events ∧
      r.controlOnly done (rd.below (downs events) (.record b)) ∧ busy done (rd.below (downs events) (.record b)) :=
    ⟨log, [], (List.append_nil log).symm, kept, control, held⟩
  intro before b' after eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest, rfl, later⟩ | ⟨rest, earlier, later⟩
  · cases rest with
    | nil =>
      obtain ⟨same, -⟩ := List.cons.inj later
      cases same
      simpa using at_
    | cons first rest =>
      obtain ⟨-, empty⟩ := List.cons.inj later
      cases rest <;> cases empty
  · cases rest with
    | nil =>
      obtain ⟨same, -⟩ := List.cons.inj later
      cases same
      rw [List.append_nil] at earlier
      subst earlier
      exact at_
    | cons first rest =>
      obtain ⟨rfl, -⟩ := List.cons.inj later
      exact left before b' rest earlier

/-- A packet left alone takes nothing from the rules. -/
theorem _root_.Machines.Calls.Kept.offered {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (kept : Kept r rd l h) (b : Bl) : Kept r rd l (h ++ [.offered b]) where
  allowed := kept.allowed
  below := by simpa [tookBelow_append, tookBelow] using kept.below
  above := by simpa [tookAbove_append, tookAbove] using kept.above
  up := by simpa [ups_append, ups, Ev.asUp, List.filterMap_cons] using kept.up
  down := by simpa [downs_append, downs, Ev.asDown, List.filterMap_cons] using kept.down

/-- Dropping a trailing `.offered` marker leaves `Kept` intact. -/
theorem kept_of_offered {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl}
    (kept : Kept r rd l (h ++ [.offered b])) : Kept r rd l h where
  allowed := kept.allowed
  below := by simpa [tookBelow_append, tookBelow] using kept.below
  above := by simpa [tookAbove_append, tookAbove] using kept.above
  up := by
    have up := kept.up
    rw [ups_append, show ups [(.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N)] = [] from rfl, List.append_nil] at up
    exact up
  down := by
    have down := kept.down
    rw [downs_append, show downs [(.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N)] = [] from rfl, List.append_nil] at down
    exact down

end Generic

end StackAccept
