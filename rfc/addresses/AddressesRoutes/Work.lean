module

public import AddressesRoutes.Runs

@[expose] public section

set_option autoImplicit false

/-! Work of the list-backed route evaluator. Costs count list cells and
scalar address operations (on the 32/128-bit address domains). The longest
match recursion visits each row once. Erasure charges take, drop and append;
insertion charges both the length test and append, including refusal. -/

namespace AddressesRoutes.Runs.Work

def lookup {α : Type} : List (Route α) → Nat
  | [] => 1
  | _ :: rest => 10 + lookup rest

theorem lookup_bound {α : Type} (rows : List (Route α)) :
    lookup rows = 10 * rows.length + 1 := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp only [lookup, ih, List.length_cons]; omega

def step {α : Type} (capacity : Nat) (rows : List (Route α)) : Input α → Nat
  | .insert _ => rows.length + 2 + if rows.length < capacity then rows.length + 1 else 0
  | .erase index => min index rows.length + min (index + 1) rows.length + min index rows.length + 3
  | .lookup _ => lookup rows

theorem step_bound {α : Type} (capacity : Nat) (rows : List (Route α)) (input : Input α)
    (bounded : rows.length ≤ capacity) : step capacity rows input ≤ 10 * capacity + 3 := by
  cases input with
  | insert row => simp only [step]; split <;> omega
  | erase index =>
    have := Nat.min_le_right index rows.length
    have := Nat.min_le_right (index + 1) rows.length
    simp only [step]; omega
  | lookup destination => simp only [step, lookup_bound]; omega

def Transition {α : Type} (capacity : Nat) (before : List (Route α))
    (input : Input α) (output : Output α) (after : List (Route α)) (cost : Nat) : Prop :=
  Runs.step capacity before input = (output, after) ∧ cost = step capacity before input

theorem transition_bound {α : Type} {capacity cost : Nat} {before after : List (Route α)}
    {input : Input α} {output : Output α}
    (transition : Transition capacity before input output after cost)
    (bounded : before.length ≤ capacity) :
    Allowed capacity before input output after ∧ cost ≤ 10 * capacity + 3 := by
  have allowed := step_allowed capacity before input
  rw [transition.1] at allowed
  exact ⟨allowed, transition.2 ▸ step_bound capacity before input bounded⟩

def run {α : Type} (capacity : Nat) (rows : List (Route α)) : List (Input α) → Nat
  | [] => 0
  | input :: rest => step capacity rows input + run capacity (Runs.step capacity rows input).2 rest

theorem run_bound {α : Type} (capacity : Nat) (rows : List (Route α)) (inputs : List (Input α))
    (bounded : rows.length ≤ capacity) : run capacity rows inputs ≤ inputs.length * (10 * capacity + 3) := by
  induction inputs generalizing rows with
  | nil => simp [run]
  | cons input rest ih =>
    have head := step_bound capacity rows input bounded
    have tail := ih _ (Runs.step_bound capacity rows input bounded)
    change step capacity rows input + run capacity (Runs.step capacity rows input).2 rest ≤
      (rest.length + 1) * (10 * capacity + 3)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The longest match is evaluated once before checking trusted aggregate
declarations. Every declaration costs at most ten scalar address operations.
The guard can stop on the first unsafe declaration. -/
def aggregateGuard {α : Type} [DecidableEq α] (destination : Address) (selected : Option (Route α)) :
    List Prefix → Nat
  | [] => 1
  | aggregate :: rest =>
      10 + if AggregateSafe aggregate destination selected then aggregateGuard destination selected rest else 0

theorem aggregateGuard_bound {α : Type} [DecidableEq α] (destination : Address)
    (selected : Option (Route α)) (generated : List Prefix) :
    aggregateGuard destination selected generated ≤ 10 * generated.length + 1 := by
  induction generated with
  | nil => simp [aggregateGuard]
  | cons aggregate rest ih => simp only [aggregateGuard, List.length_cons]; split <;> omega

def aggregateLookup {α : Type} [DecidableEq α] (generated : List Prefix)
    (rows : List (Route α)) (destination : Address) : Nat :=
  lookup rows + aggregateGuard destination (Satisfiable.best rows destination) generated + 1

theorem aggregateLookup_bound {α : Type} [DecidableEq α] (generated : List Prefix)
    (rows : List (Route α)) (destination : Address) {capacity : Nat} (bounded : rows.length ≤ capacity) :
    aggregateLookup generated rows destination ≤ 10 * capacity + 10 * generated.length + 3 := by
  have table := lookup_bound rows
  have guard := aggregateGuard_bound destination (Satisfiable.best rows destination) generated
  unfold aggregateLookup
  omega

#print axioms run_bound
#print axioms aggregateLookup_bound

end AddressesRoutes.Runs.Work
