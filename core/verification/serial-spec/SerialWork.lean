import Satisfiable

set_option autoImplicit false

/-! Work of concrete reference serial arithmetic and QUIC packet-number
selection/reconstruction, measured in scalar arithmetic, comparisons and
option inspections. The arithmetic primitives include masks, shifts and
powers at the configured width; this is not a bignum bit-operation or CPU
instruction bound. The instrumented functions preserve their reference
results. An arbitrary `Operations` implementation is not assigned this cost.
-/

namespace SerialArithmetic.Satisfiable.Work

open Quic

/-- Both validity checks, the modulus, subtraction, addition and mask are
charged. Refusal still pays for both domain checks, even if short-circuited. -/
def machineDistance (bits first last : Nat) : Option Nat × Nat :=
  if Satisfiable.inSpace bits first && Satisfiable.inSpace bits last then
    (some (Satisfiable.lowBits bits (last + (2 ^ bits - first))), 16)
  else (none, 9)

theorem machineDistance_result (bits first last : Nat) :
    (machineDistance bits first last).1 = Satisfiable.machineDistance bits first last := by
  unfold machineDistance Satisfiable.machineDistance
  split <;> rfl

theorem machineDistance_bound (bits first last : Nat) : (machineDistance bits first last).2 ≤ 16 := by
  unfold machineDistance
  split
  · change 16 ≤ 16; omega
  · change 9 ≤ 16; omega

def machineWrapAdd (bits value increment : Nat) : Option Nat × Nat :=
  if Satisfiable.inSpace bits value then
    (some (Satisfiable.lowBits bits (value + increment)), 10)
  else (none, 5)

theorem machineWrapAdd_result (bits value increment : Nat) :
    (machineWrapAdd bits value increment).1 = Satisfiable.machineWrapAdd bits value increment := by
  unfold machineWrapAdd Satisfiable.machineWrapAdd
  split <;> rfl

theorem machineWrapAdd_bound (bits value increment : Nat) :
    (machineWrapAdd bits value increment).2 ≤ 10 := by
  unfold machineWrapAdd
  split
  · change 10 ≤ 10; omega
  · change 5 ≤ 10; omega

def machineAdd (bits value increment : Nat) : Option Nat × Nat :=
  if increment < Satisfiable.halfCycle bits then
    let result := machineWrapAdd bits value increment
    (result.1, result.2 + 3)
  else (none, 3)

theorem machineAdd_result (bits value increment : Nat) :
    (machineAdd bits value increment).1 = Satisfiable.machineAdd bits value increment := by
  unfold machineAdd Satisfiable.machineAdd
  split
  · exact machineWrapAdd_result _ _ _
  · rfl

theorem machineAdd_bound (bits value increment : Nat) : (machineAdd bits value increment).2 ≤ 13 := by
  have wrapping := machineWrapAdd_bound bits value increment
  unfold machineAdd
  split
  · change (machineWrapAdd bits value increment).2 + 3 ≤ 13
    omega
  · change 3 ≤ 13; omega

/-- Reuse the charged distance. Both half-cycle computations are included
when the first half-cycle comparison fails. The antipode is handled too. -/
def machineCompare (bits first last : Nat) : Option Comparison × Nat :=
  let distance := machineDistance bits first last
  match distance.1 with
  | none => (none, distance.2 + 1)
  | some value =>
    if value = 0 then (some .equal, distance.2 + 2)
    else if value < Satisfiable.halfCycle bits then (some .less, distance.2 + 5)
    else if Satisfiable.halfCycle bits < value then (some .greater, distance.2 + 8)
    else (some .undefined, distance.2 + 8)

theorem machineCompare_result (bits first last : Nat) :
    (machineCompare bits first last).1 = Satisfiable.machineCompare bits first last := by
  cases distance : (machineDistance bits first last).1 with
  | none =>
    have original := (machineDistance_result bits first last).symm.trans distance
    simp only [machineCompare, distance, Satisfiable.machineCompare, original]
  | some value =>
    have original := (machineDistance_result bits first last).symm.trans distance
    simp only [machineCompare, distance, Satisfiable.machineCompare, original]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem machineCompare_bound (bits first last : Nat) : (machineCompare bits first last).2 ≤ 24 := by
  have distanceBound := machineDistance_bound bits first last
  cases distance : (machineDistance bits first last).1 with
  | none => simp only [machineCompare, distance]; omega
  | some value =>
    simp only [machineCompare, distance]
    split
    · omega
    · split
      · omega
      · split <;> omega

def machineSigned (bits first last : Nat) : Option Int × Nat :=
  let distance := machineDistance bits first last
  match distance.1 with
  | none => (none, distance.2 + 1)
  | some value =>
    if value < Satisfiable.halfCycle bits then (some (Int.ofNat value), distance.2 + 5)
    else if Satisfiable.halfCycle bits < value then
      (some (Int.ofNat value - Int.ofNat (2 ^ bits)), distance.2 + 12)
    else (none, distance.2 + 8)

theorem machineSigned_result (bits first last : Nat) :
    (machineSigned bits first last).1 = Satisfiable.machineSigned bits first last := by
  cases distance : (machineDistance bits first last).1 with
  | none =>
    have original := (machineDistance_result bits first last).symm.trans distance
    simp only [machineSigned, distance, Satisfiable.machineSigned, original]
  | some value =>
    have original := (machineDistance_result bits first last).symm.trans distance
    simp only [machineSigned, distance, Satisfiable.machineSigned, original]
    split
    · rfl
    · split <;> rfl

theorem machineSigned_bound (bits first last : Nat) : (machineSigned bits first last).2 ≤ 28 := by
  have distanceBound := machineDistance_bound bits first last
  cases distance : (machineDistance bits first last).1 with
  | none => simp only [machineSigned, distance]; omega
  | some value =>
    simp only [machineSigned, distance]
    split
    · omega
    · split <;> omega

def machineInWindow (bits start length value : Nat) : Bool × Nat :=
  let distance := machineDistance bits start value
  match distance.1 with
  | none => (false, distance.2 + 1)
  | some offset =>
    (decide (length ≤ 2 ^ bits) && decide (offset < length), distance.2 + 6)

theorem machineInWindow_result (bits start length value : Nat) :
    (machineInWindow bits start length value).1 = Satisfiable.machineInWindow bits start length value := by
  cases distance : (machineDistance bits start value).1 with
  | none =>
    have original := (machineDistance_result bits start value).symm.trans distance
    simp only [machineInWindow, distance, Satisfiable.machineInWindow, original]
  | some offset =>
    have original := (machineDistance_result bits start value).symm.trans distance
    simp only [machineInWindow, distance, Satisfiable.machineInWindow, original]

theorem machineInWindow_bound (bits start length value : Nat) :
    (machineInWindow bits start length value).2 ≤ 22 := by
  have distanceBound := machineDistance_bound bits start value
  cases distance : (machineDistance bits start value).1 <;>
    simp only [machineInWindow, distance] <;> omega

def machineTruncate (number octets : Nat) : Option Nat × Nat :=
  if number < quicLimit ∧ FieldLength octets then
    (some (number &&& (2 ^ (8 * octets) - 1)), 12)
  else (none, 6)

theorem machineTruncate_result (number octets : Nat) :
    (machineTruncate number octets).1 = Satisfiable.machineTruncate number octets := by
  unfold machineTruncate Satisfiable.machineTruncate
  split <;> rfl

theorem machineTruncate_bound (number octets : Nat) : (machineTruncate number octets).2 ≤ 12 := by
  unfold machineTruncate
  split
  · change 12 ≤ 12; omega
  · change 6 ≤ 12; omega

/-- Every candidate is considered exactly once. Each separation has two
subtractions and one addition; the two guards and all candidate arithmetic
are charged even when conjunction short-circuiting avoids part of them. -/
def nearestPick (next win candidate : Nat) : Nat × Nat :=
  let base := if candidate < quicLimit then candidate else candidate - win
  let up :=
    if candidate + win < quicLimit ∧
        separation (candidate + win) next ≤ separation base next then candidate + win
    else base
  let result :=
    if win ≤ candidate ∧ separation (candidate - win) next < separation up next then candidate - win
    else up
  (result, (if candidate < quicLimit then 1 else 2) + 24)

theorem nearestPick_result (next win candidate : Nat) :
    (nearestPick next win candidate).1 = Satisfiable.nearest.pick next win candidate := rfl

theorem nearestPick_bound (next win candidate : Nat) : (nearestPick next win candidate).2 ≤ 26 := by
  change (if candidate < quicLimit then 1 else 2) + 24 ≤ 26
  split <;> decide

def nearest (next win truncated : Nat) : Nat × Nat :=
  let result := nearestPick next win (next / win * win + truncated)
  (result.1, result.2 + 3)

theorem nearest_result (next win truncated : Nat) :
    (nearest next win truncated).1 = Satisfiable.nearest next win truncated :=
  nearestPick_result next win _

theorem nearest_bound (next win truncated : Nat) : (nearest next win truncated).2 ≤ 29 := by
  have := nearestPick_bound next win (next / win * win + truncated)
  change (nearestPick next win (next / win * win + truncated)).2 + 3 ≤ 29
  omega

/-- Domain checks precede reconstruction, including invalid widths and
histories. The twelve scalar operations include both window computations
and `expected`'s option inspection and increment. -/
def machineDecode (largest : Option Nat) (octets truncated : Nat) : Option Nat × Nat :=
  if LargestValid largest ∧ FieldLength octets ∧ truncated < window octets then
    let result := nearest (expected largest) (window octets) truncated
    (some result.1, result.2 + 12)
  else (none, 8)

theorem machineDecode_result (largest : Option Nat) (octets truncated : Nat) :
    (machineDecode largest octets truncated).1 = Satisfiable.machineDecode largest octets truncated := by
  unfold machineDecode Satisfiable.machineDecode
  split
  · exact congrArg some (nearest_result _ _ _)
  · rfl

theorem machineDecode_bound (largest : Option Nat) (octets truncated : Nat) :
    (machineDecode largest octets truncated).2 ≤ 41 := by
  have reconstruction := nearest_bound (expected largest) (window octets) truncated
  unfold machineDecode
  split
  · change (nearest (expected largest) (window octets) truncated).2 + 12 ≤ 41
    omega
  · decide

theorem machineCompare_work (bits first last : Nat) :
    (machineCompare bits first last).1 = classify bits first last ∧
      (machineCompare bits first last).2 ≤ 24 :=
  ⟨(machineCompare_result _ _ _).trans (Satisfiable.machineCompare_eq _ _ _), machineCompare_bound _ _ _⟩

theorem machineDecode_work (largest : Option Nat) (octets truncated : Nat) :
    DecodingAllowed largest octets truncated (machineDecode largest octets truncated).1 ∧
      (machineDecode largest octets truncated).2 ≤ 41 := by
  refine ⟨?_, machineDecode_bound _ _ _⟩
  rw [machineDecode_result]
  exact Satisfiable.machineDecodingAllowed _ _ _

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
