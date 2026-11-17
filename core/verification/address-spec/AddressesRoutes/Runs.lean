module

public import AddressesRoutes.Satisfiable

@[expose] public section

/-!
Runs of the shared route table. The executable model is checked against the
independent insertion, erasure and longest-match relations in AddressesRoutes.
Capacity limits rows; the next-hop values and aggregate declarations come
from trusted configuration and have no additional cap.
-/

namespace AddressesRoutes

namespace Runs

inductive Input (α : Type) where
  | insert (row : Route α)
  | erase (index : Nat)
  | lookup (destination : Address)

inductive Output (α : Type) where
  | inserted (accepted : Bool)
  | erased
  | selected (row : Option (Route α))

/-- What each caller accepts, including refusal and absent-route answers. -/
def Handles : Input α → Output α → Prop
  | .insert _, .inserted _ => True
  | .erase _, .erased => True
  | .lookup _, .selected _ => True
  | _, _ => False

/-- The protocol's table transitions, independent of the executable model. -/
def Allowed (capacity : Nat) (before : List (Route α)) :
    Input α → Output α → List (Route α) → Prop
  | .insert row, .inserted accepted, after => InsertResult capacity before row accepted after
  | .erase index, .erased, after => after = eraseRow before index
  | .lookup destination, .selected row, after => after = before ∧ LongestMatch before destination row
  | _, _, _ => False

def step (capacity : Nat) (before : List (Route α)) : Input α → Output α × List (Route α)
  | .insert row =>
      if before.length < capacity then (.inserted true, before ++ [row])
      else (.inserted false, before)
  | .erase index => (.erased, eraseRow before index)
  | .lookup destination => (.selected (Satisfiable.best before destination), before)

def run (capacity : Nat) (before : List (Route α)) : List (Input α) → List (Route α)
  | [] => before
  | input :: inputs => run capacity (step capacity before input).2 inputs

/-- A complete trace of protocol transitions, retaining every reply. -/
inductive Trace (capacity : Nat) : List (Route α) → List (Input α × Output α) →
    List (Route α) → Prop
  | nil (rows) : Trace capacity rows [] rows
  | cons {before middle after input output history} :
      Allowed capacity before input output middle → Trace capacity middle history after →
      Trace capacity before ((input, output) :: history) after

def replies (capacity : Nat) (before : List (Route α)) : List (Input α) → List (Input α × Output α)
  | [] => []
  | input :: inputs =>
      (input, (step capacity before input).1) :: replies capacity (step capacity before input).2 inputs

theorem step_allowed (capacity : Nat) (before : List (Route α)) (input : Input α) :
    Allowed capacity before input (step capacity before input).1 (step capacity before input).2 := by
  cases input with
  | insert row =>
      by_cases room : before.length < capacity <;> simp [step, room, Allowed, InsertResult]
  | erase index => rfl
  | lookup destination => exact ⟨rfl, Satisfiable.best_longest before destination⟩

/-- Every answer has the constructor expected by the caller, for every input. -/
theorem step_handles (capacity : Nat) (before : List (Route α)) (input : Input α) :
    Handles input (step capacity before input).1 := by
  cases input with
  | insert row => simp [step]; split <;> trivial
  | erase index => trivial
  | lookup destination => trivial

theorem step_bound (capacity : Nat) (before : List (Route α)) (input : Input α)
    (bound : before.length ≤ capacity) : (step capacity before input).2.length ≤ capacity := by
  cases input with
  | insert row =>
      simp only [step]
      split
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · exact bound
  | erase index => exact Nat.le_trans (Satisfiable.eraseRow_length_le before index) bound
  | lookup destination => exact bound

/-- Memory bound over arbitrary input sequences, including unsuccessful inserts. -/
theorem run_bound (capacity : Nat) (before : List (Route α)) (inputs : List (Input α))
    (bound : before.length ≤ capacity) : (run capacity before inputs).length ≤ capacity := by
  induction inputs generalizing before with
  | nil => exact bound
  | cons input inputs ih => exact ih _ (step_bound capacity before input bound)

/-- The executable table's entire trace is allowed by the protocol relations. -/
theorem run_refines (capacity : Nat) (before : List (Route α)) (inputs : List (Input α)) :
    Trace capacity before (replies capacity before inputs) (run capacity before inputs) := by
  induction inputs generalizing before with
  | nil => exact .nil before
  | cons input inputs ih => exact .cons (step_allowed capacity before input) (ih _)

/-- Every command has a legal, handled answer; refusal is an answer too. -/
theorem progress (capacity : Nat) (before : List (Route α)) (input : Input α) :
    ∃ output after, Allowed capacity before input output after ∧ Handles input output :=
  ⟨_, _, step_allowed capacity before input, step_handles capacity before input⟩

/-- Freeing one row of a nonempty, bounded table makes an insertion fit. -/
theorem erase_releases (capacity : Nat) (before : List (Route α)) (index : Nat)
    (present : index < before.length) (bound : before.length ≤ capacity) (row : Route α) :
    step capacity (eraseRow before index) (.insert row) =
      (.inserted true, eraseRow before index ++ [row]) := by
  have shorter : (eraseRow before index).length < capacity := by
    simp only [eraseRow, List.length_append, List.length_take, List.length_drop]
    omega
  simp [step, shorter]

/-! The shared operation interface implements precisely the step above. -/

theorem insert_agrees (capacity : Nat) (before : List (Route α)) (row : Route α) :
    (Satisfiable.table capacity).insert ([], before) row =
      match step capacity before (.insert row) with
      | (.inserted accepted, after) => .ok (accepted, ([], after))
      | _ => .error () := by
  simp only [Satisfiable.table, step]; split <;> rfl

theorem erase_agrees (capacity : Nat) (before : List (Route α)) (index : Nat) :
    (Satisfiable.table capacity).erase ([], before) index =
      .ok ([], (step capacity before (.erase index)).2) := rfl

theorem lookup_agrees (capacity : Nat) (before : List (Route α)) (destination : Address) :
    (Satisfiable.table capacity).lookup ([], before) destination =
      .ok (Satisfiable.best (step capacity before (.lookup destination)).2 destination) := rfl

/-! Aggregate declarations are fixed by trusted configuration across all updates. -/

def replaceAll (capacity : Nat) (before : List (Route α)) : List (List (Route α)) → List (Route α)
  | [] => before
  | rows :: updates =>
      replaceAll capacity (if rows.length ≤ capacity then rows else before) updates

theorem replaceAll_bound (capacity : Nat) (before : List (Route α))
    (updates : List (List (Route α))) (bound : before.length ≤ capacity) :
    (replaceAll capacity before updates).length ≤ capacity := by
  induction updates generalizing before with
  | nil => exact bound
  | cons rows updates ih =>
      apply ih
      split
      · assumption
      · exact bound

theorem replaceAll_safe [DecidableEq α] (capacity : Nat) (generated : List Prefix)
    (before : List (Route α)) (updates : List (List (Route α))) (destination : Address) :
    ∃ result, (Satisfiable.aggregates capacity).lookup
      (generated, replaceAll capacity before updates) destination = .ok result ∧
      ∀ p ∈ generated, AggregateSafe p destination result := by
  let rows := replaceAll capacity before updates
  by_cases safe : ∀ p ∈ generated, AggregateSafe p destination (Satisfiable.best rows destination)
  · refine ⟨Satisfiable.best rows destination, ?_, safe⟩
    change Except.ok (if ∀ p ∈ generated, AggregateSafe p destination (Satisfiable.best rows destination)
      then Satisfiable.best rows destination else none) = _
    rw [ite_eq_left safe]
  · refine ⟨none, ?_, ?_⟩
    · change Except.ok (if ∀ p ∈ generated, AggregateSafe p destination (Satisfiable.best rows destination)
        then Satisfiable.best rows destination else none) = _
      rw [ite_eq_right safe]
    · intro p _ _
      trivial

#print axioms run_bound
#print axioms run_refines
#print axioms progress
#print axioms erase_releases
#print axioms replaceAll_bound
#print axioms replaceAll_safe

end Runs

end AddressesRoutes
