module

public import JsonProofs.Lemmas.NumberSignificand
public import JsonProofs.Lemmas.DecimalMagnitude
import all FictionetProtoJson.Groups.lex_BINARY64_MAX_DIGITS
import all FictionetProtoJson.Groups.lex_BINARY64_MIN_DIGITS

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std fictionet_proto_json

/-- Interpret the first octet as a units digit and the rest as fractional
digits in their source order. -/
def significandMagnitude : List U8 → ℚ
  | [] => 0
  | digit :: rest => ((digit.val - 48 : Nat) : ℚ) + significandMagnitude rest / 10

private theorem significandMagnitude_bounds (digits : List U8)
    (decimal : ∀ digit ∈ digits, 48 ≤ digit.val ∧ digit.val ≤ 57) :
    0 ≤ significandMagnitude digits ∧ significandMagnitude digits < 10 := by
  induction digits with
  | nil => norm_num [significandMagnitude]
  | cons head tail ih =>
    have headBound : ((head.val - 48 : Nat) : ℚ) ≤ 9 := by
      exact_mod_cast (show head.val - 48 ≤ 9 from by have := (decimal head (by simp)).2; omega)
    have nonnegative : (0 : ℚ) ≤ ((head.val - 48 : Nat) : ℚ) := by positivity
    have bounds := ih (fun digit member => decimal digit (List.mem_cons_of_mem _ member))
    simp only [significandMagnitude]
    constructor <;> linarith [bounds.1, bounds.2]

private theorem significandMagnitude_pos (digits : List U8)
    (decimal : ∀ digit ∈ digits, 48 ≤ digit.val ∧ digit.val ≤ 57)
    (last : ∀ digit, digits.getLast? = some digit → 48 < digit.val)
    (nonempty : digits ≠ []) : 0 < significandMagnitude digits := by
  induction digits with
  | nil => contradiction
  | cons head tail ih =>
    simp only [significandMagnitude]
    by_cases empty : tail = []
    · subst tail
      have nonzero := last head rfl
      have positive : (0 : ℚ) < ((head.val - 48 : Nat) : ℚ) := by exact_mod_cast (show 0 < head.val - 48 by omega)
      simp [significandMagnitude, positive]
    · have positive := ih (fun digit member => decimal digit (List.mem_cons_of_mem _ member))
        (fun digit ending => last digit (by simp [List.getLast?_cons, ending])) empty
      exact add_pos_of_nonneg_of_pos (by positivity) (div_pos positive (by norm_num))

/-- For decimal sequences ending in nonzero digits, the octet comparison
orders their exact rational significands, including when one is a prefix. -/
theorem compareSignificantOctets_magnitude (left right : List U8)
    (leftDecimal : ∀ digit ∈ left, 48 ≤ digit.val ∧ digit.val ≤ 57)
    (rightDecimal : ∀ digit ∈ right, 48 ≤ digit.val ∧ digit.val ≤ 57)
    (leftLast : ∀ digit, left.getLast? = some digit → 48 < digit.val)
    (rightLast : ∀ digit, right.getLast? = some digit → 48 < digit.val) :
    ((compareSignificantOctets left right).val < 0 ↔ significandMagnitude left < significandMagnitude right) ∧
    (0 < (compareSignificantOctets left right).val ↔ significandMagnitude right < significandMagnitude left) := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => norm_num [compareSignificantOctets, significandMagnitude]
    | cons head tail =>
      have positive := significandMagnitude_pos (head :: tail) rightDecimal rightLast (by simp)
      constructor
      · change (-1 : Int) < 0 ↔ 0 < significandMagnitude (head :: tail)
        simp [positive]
      · change (0 : Int) < -1 ↔ significandMagnitude (head :: tail) < 0
        simp [not_lt_of_ge positive.le]
  | cons lhs leftTail ih =>
    cases right with
    | nil =>
      have positive := significandMagnitude_pos (lhs :: leftTail) leftDecimal leftLast (by simp)
      constructor
      · change (1 : Int) < 0 ↔ significandMagnitude (lhs :: leftTail) < 0
        simp [not_lt_of_ge positive.le]
      · change (0 : Int) < 1 ↔ 0 < significandMagnitude (lhs :: leftTail)
        simp [positive]
    | cons rhs rightTail =>
      have leftTailDecimal : ∀ digit ∈ leftTail, 48 ≤ digit.val ∧ digit.val ≤ 57 :=
        fun digit member => leftDecimal digit (List.mem_cons_of_mem _ member)
      have rightTailDecimal : ∀ digit ∈ rightTail, 48 ≤ digit.val ∧ digit.val ≤ 57 :=
        fun digit member => rightDecimal digit (List.mem_cons_of_mem _ member)
      have leftBounds := significandMagnitude_bounds leftTail leftTailDecimal
      have rightBounds := significandMagnitude_bounds rightTail rightTailDecimal
      have leftHead := (leftDecimal lhs (by simp)).1
      have rightHead := (rightDecimal rhs (by simp)).1
      have less : ∀ {a b : U8} {xs ys : List U8}, 48 ≤ a.val → a.val < b.val →
          significandMagnitude xs < 10 → 0 ≤ significandMagnitude ys →
          significandMagnitude (a :: xs) < significandMagnitude (b :: ys) := by
        intro a b xs ys lower ordered xBound yBound
        have gap : ((a.val - 48 : Nat) : ℚ) + 1 ≤ ((b.val - 48 : Nat) : ℚ) := by
          exact_mod_cast (show a.val - 48 + 1 ≤ b.val - 48 by omega)
        simp only [significandMagnitude]
        linarith
      by_cases lt : lhs.val < rhs.val
      · have ordered := less leftHead lt leftBounds.2 rightBounds.1
        simp [compareSignificantOctets, lt, ordered, not_lt_of_ge ordered.le,
          show ((-1)#i8).val = -1 from rfl]
      · by_cases gt : rhs.val < lhs.val
        · have ordered := less rightHead gt rightBounds.2 leftBounds.1
          simp [compareSignificantOctets, lt, gt, ordered, not_lt_of_ge ordered.le,
            show (1#i8).val = 1 from rfl]
        · have same : lhs.val = rhs.val := by omega
          have tailLast : ∀ {hd : U8} {tail : List U8},
              (∀ digit, (hd :: tail).getLast? = some digit → 48 < digit.val) →
              ∀ digit, tail.getLast? = some digit → 48 < digit.val := by
            intro hd tail last digit found
            apply last digit
            simp [List.getLast?_cons, found]
          obtain ⟨forward, reverse⟩ := ih rightTail leftTailDecimal rightTailDecimal
            (tailLast leftLast) (tailLast rightLast)
          simpa [compareSignificantOctets, lt, gt, significandMagnitude, same,
            div_lt_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10)] using ⟨forward, reverse⟩

private theorem digit_fold_fraction (digits : List U8) (initial : Nat) :
    ((digits.foldl (fun n byte => 10 * n + (byte.val - 48)) initial : Nat) : ℚ) /
        (10 : ℚ) ^ digits.length = (initial : ℚ) + significandMagnitude digits / 10 := by
  induction digits generalizing initial with
  | nil => simp [significandMagnitude]
  | cons digit tail ih =>
    rw [List.length_cons, pow_succ, ← div_div, List.foldl_cons, ih]
    push_cast
    simp only [significandMagnitude]
    ring

/-- For a nonempty significant run, the rational significand is the exact
integer coefficient divided by ten for every digit after the first. -/
theorem significandMagnitude_coefficient (digits : List U8) (nonempty : digits ≠ []) :
    significandMagnitude digits = (decimalDigits digits : ℚ) / 10 ^ (digits.length - 1) := by
  have fraction := digit_fold_fraction digits 0
  change (decimalDigits digits : ℚ) / 10 ^ digits.length = (0 : ℚ) +
    significandMagnitude digits / 10 at fraction
  have lengthSplit : digits.length = (digits.length - 1) + 1 := by
    have := List.length_pos_iff.mpr nonempty
    omega
  rw [lengthSplit, pow_succ, ← div_div, zero_add] at fraction
  have scaled := congrArg (fun value : ℚ => value * 10) fraction
  simpa only [div_mul_cancel₀ _ (by norm_num : (10 : ℚ) ≠ 0)] using scaled.symm

/-- Restoring the scientific exponent gives the exact coefficient and
scale used by the decimal interface. -/
theorem significandMagnitude_scaled (digits : List U8) (nonempty : digits ≠ []) (adjusted : Int) :
    significandMagnitude digits * (10 : ℚ) ^ adjusted =
      (decimalDigits digits : ℚ) * (10 : ℚ) ^ (adjusted - ((digits.length - 1 : Nat) : Int)) := by
  rw [significandMagnitude_coefficient digits nonempty, zpow_sub₀ (by norm_num), zpow_natCast]
  ring

private theorem significandMagnitude_normalized {digits : List U8}
    (decimal : ∀ digit ∈ digits, 48 ≤ digit.val ∧ digit.val ≤ 57)
    (first : ∃ digit, digits.head? = some digit ∧ 48 < digit.val) :
    1 ≤ significandMagnitude digits ∧ significandMagnitude digits < 10 := by
  have limits := significandMagnitude_bounds digits decimal
  refine ⟨?_, limits.2⟩
  obtain ⟨digit, found, nonzero⟩ := first
  cases digits with
  | nil => simp at found
  | cons head tail =>
    have same : head = digit := Option.some.inj found
    subst head
    have one : (1 : ℚ) ≤ ((digit.val - 48 : Nat) : ℚ) := by
      exact_mod_cast (show 1 ≤ digit.val - 48 from by omega)
    have tailLimits := significandMagnitude_bounds tail
      (fun byte member => decimal byte (List.mem_cons_of_mem digit member))
    simp only [significandMagnitude]
    linarith [tailLimits.1]

private theorem min_endpoint_magnitude :
    significandMagnitude lex.BINARY64_MIN_DIGITS.val * (10 : ℚ) ^ (-324 : Int) =
      1 / (2 : ℚ) ^ (1074 : Nat) := by
  have present : lex.BINARY64_MIN_DIGITS.val ≠ [] := by
    have length := lex.BINARY64_MIN_DIGITS.property
    intro empty
    rw [empty] at length
    contradiction
  rw [significandMagnitude_scaled _ present, lexerBinary64MinDigits]
  have scale : (-324 : Int) - ((lex.BINARY64_MIN_DIGITS.val.length - 1 : Nat) : Int) = -1074 := by
    have length := lex.BINARY64_MIN_DIGITS.property
    norm_num at length ⊢
  rw [scale]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [show (-1074 : Int) = -(1074 : Nat) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [one_mul, ← mul_pow]
  rw [show (5 : ℚ) * 2 = 10 by norm_num]

private theorem max_endpoint_magnitude :
    significandMagnitude lex.BINARY64_MAX_DIGITS.val * (10 : ℚ) ^ (308 : Int) =
      ((2 : ℚ) ^ (53 : Nat) - 1) * 2 ^ (971 : Nat) := by
  have present : lex.BINARY64_MAX_DIGITS.val ≠ [] := by
    have length := lex.BINARY64_MAX_DIGITS.property
    intro empty
    rw [empty] at length
    contradiction
  rw [significandMagnitude_scaled _ present, lexerBinary64MaxDigits]
  have scale : (308 : Int) - ((lex.BINARY64_MAX_DIGITS.val.length - 1 : Nat) : Int) = 0 := by
    have length := lex.BINARY64_MAX_DIGITS.property
    norm_num at length ⊢
  rw [scale, zpow_zero, mul_one]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  norm_num

/-- A normalized coefficient has only decimal digits and no leading or
trailing zeroes. -/
structure NormalizedOctets (digits : List U8) : Prop where
  decimal : ∀ digit ∈ digits, 48 ≤ digit.val ∧ digit.val ≤ 57
  first : ∃ digit, digits.head? = some digit ∧ 48 < digit.val
  last : ∀ digit, digits.getLast? = some digit → 48 < digit.val

private theorem normalized_of_tests {digits : List U8}
    (decimal : digits.all decimalOctet = true)
    (first : 48 < (digits.head?.getD 0#u8).val)
    (last : 48 < (digits.getLast?.getD 0#u8).val) : NormalizedOctets digits := by
  refine ⟨?_, ?_, ?_⟩
  · intro digit member
    simpa only [decimalOctet, decide_eq_true_eq] using List.all_eq_true.mp decimal digit member
  · cases head : digits.head? with
    | none => simp [head, show (0#u8).val = 0 from rfl] at first
    | some digit => exact ⟨digit, rfl, by simpa [head] using first⟩
  · intro digit ending
    simpa [ending] using last

private theorem min_digits_normalized : NormalizedOctets lex.BINARY64_MIN_DIGITS.val := by
  apply normalized_of_tests <;> decide +kernel

private theorem max_digits_normalized : NormalizedOctets lex.BINARY64_MAX_DIGITS.val := by
  apply normalized_of_tests <;> decide +kernel

/-- The octet-based binary64 test agrees with the decimal interface's exact
magnitude test for any normalized coefficient and scientific exponent. -/
theorem binary64RangeOctets_interoperable {digits : List U8} (normalized : NormalizedOctets digits)
    (negative : Bool) (adjusted : Int) :
    binary64RangeOctets digits adjusted =
      (Decimal.nonzero negative (decimalDigits digits) (adjusted - (digits.length - 1 : Nat))).interoperable := by
  have present : digits ≠ [] := by
    obtain ⟨_, first, _⟩ := normalized.first
    intro empty
    simp [empty] at first
  have limits := significandMagnitude_normalized normalized.decimal normalized.first
  have lower := significandMagnitude_normalized min_digits_normalized.decimal min_digits_normalized.first
  have upper := significandMagnitude_normalized max_digits_normalized.decimal max_digits_normalized.first
  have lowerComparison := (compareSignificantOctets_magnitude digits _ normalized.decimal
    min_digits_normalized.decimal normalized.last min_digits_normalized.last).1
  have upperComparison := (compareSignificantOctets_magnitude digits _ normalized.decimal
    max_digits_normalized.decimal normalized.last max_digits_normalized.last).2
  apply Bool.eq_iff_iff.mpr
  rw [Decimal.interoperable_nonzero_iff, ← significandMagnitude_scaled digits present,
    ← min_endpoint_magnitude, ← max_endpoint_magnitude]
  by_cases tooLow : adjusted < -324
  · have below := decimalDecade_lt limits.2 lower.1 tooLow
    simp only [binary64RangeOctets, tooLow, true_or, ↓reduceIte, Bool.false_eq_true,
      not_le_of_gt below, false_and]
  by_cases tooHigh : 308 < adjusted
  · have above := decimalDecade_lt upper.2 limits.1 tooHigh
    simp only [binary64RangeOctets, tooHigh, or_true, ↓reduceIte, Bool.false_eq_true,
      not_le_of_gt above, and_false]
  by_cases atLower : adjusted = -324
  · subst adjusted
    have belowMax := decimalDecade_lt limits.2 upper.1 (by decide : (-324 : Int) < 308)
    simp only [binary64RangeOctets, Int.lt_irrefl, Int.reduceLT, or_self, ↓reduceIte,
      decide_eq_true_eq, belowMax.le, and_true, mul_le_mul_iff_of_pos_right
        (zpow_pos (by norm_num : (0 : ℚ) < 10) (-324 : Int))]
    simpa only [not_lt] using not_congr lowerComparison
  by_cases atUpper : adjusted = 308
  · subst adjusted
    have aboveMin := decimalDecade_lt lower.2 limits.1 (by decide : (-324 : Int) < 308)
    simp only [binary64RangeOctets, Int.lt_irrefl, Int.reduceLT, or_self, ↓reduceIte,
      decide_eq_true_eq, Int.reduceEq, aboveMin.le, true_and, mul_le_mul_iff_of_pos_right
        (zpow_pos (by norm_num : (0 : ℚ) < 10) (308 : Int))]
    simpa only [not_lt] using not_congr upperComparison
  have aboveMin := decimalDecade_lt lower.2 limits.1 (show -324 < adjusted by omega)
  have belowMax := decimalDecade_lt limits.2 upper.1 (show adjusted < 308 by omega)
  simp only [binary64RangeOctets, tooLow, tooHigh, atLower, atUpper, or_self, ↓reduceIte,
    aboveMin.le, belowMax.le, and_self]

end JsonProtoSpec
