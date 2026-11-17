import Satisfiable

/-! Work of the reference QUIC packet-number field selector, measured in
scalar arithmetic, comparisons and option inspections. Width thresholds are
fixed (8/16/24/32 bits). This instruments each branch of the actual selector;
an arbitrary `Operations` implementation is not assigned this cost.
-/

namespace SerialArithmetic.Satisfiable.Work

open Quic

def fieldFor (value : Nat) : Option Nat × Nat :=
  if value < 2 ^ 8 then (some 1, 1)
  else if value < 2 ^ 16 then (some 2, 2)
  else if value < 2 ^ 24 then (some 3, 3)
  else if value < 2 ^ 32 then (some 4, 4)
  else (none, 4)

theorem fieldFor_result (value : Nat) : (fieldFor value).1 = Satisfiable.fieldFor value := by
  unfold fieldFor Satisfiable.fieldFor
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem fieldFor_bound (value : Nat) : (fieldFor value).2 ≤ 4 := by
  unfold fieldFor
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split <;> decide

def chooseLength (largestAcked : Option Nat) (number : Nat) : Option Nat × Nat :=
  if number < quicLimit then
    match largestAcked with
    | none => let result := fieldFor number; (result.1, result.2 + 2)
    | some acked =>
      if acked < number then
        let result := fieldFor (2 * (number - acked))
        (result.1, result.2 + 5)
      else (none, 3)
  else (none, 1)

theorem chooseLength_result (largestAcked : Option Nat) (number : Nat) :
    (chooseLength largestAcked number).1 = Satisfiable.chooseLength largestAcked number := by
  by_cases below : number < quicLimit
  · cases largestAcked with
    | none => simpa only [chooseLength, Satisfiable.chooseLength, below, ↓reduceIte] using fieldFor_result number
    | some acked =>
      by_cases precedes : acked < number
      · simpa only [chooseLength, Satisfiable.chooseLength, below, precedes, ↓reduceIte] using
          fieldFor_result (2 * (number - acked))
      · simp only [chooseLength, Satisfiable.chooseLength, below, precedes, ↓reduceIte]
  · simp only [chooseLength, Satisfiable.chooseLength, below, ↓reduceIte]

theorem chooseLength_bound (largestAcked : Option Nat) (number : Nat) :
    (chooseLength largestAcked number).2 ≤ 9 := by
  by_cases below : number < quicLimit
  · cases largestAcked with
    | none =>
      have := fieldFor_bound number
      simp only [chooseLength, below, ↓reduceIte]
      omega
    | some acked =>
      by_cases precedes : acked < number
      · have := fieldFor_bound (2 * (number - acked))
        simp only [chooseLength, below, precedes, ↓reduceIte]
        omega
      · simp only [chooseLength, below, precedes, ↓reduceIte]; decide
  · simp only [chooseLength, below, ↓reduceIte]; decide

/-- The cost-labelled operation returns exactly the existing selector's
result, including busy/refusal, with a history-independent work bound. -/
theorem chooseLength_work (largestAcked : Option Nat) (number : Nat) :
    ∃ cost, chooseLength largestAcked number =
      (Satisfiable.chooseLength largestAcked number, cost) ∧ cost ≤ 9 := by
  refine ⟨(chooseLength largestAcked number).2, ?_, chooseLength_bound _ _⟩
  exact Prod.ext (chooseLength_result _ _) rfl

end SerialArithmetic.Satisfiable.Work
