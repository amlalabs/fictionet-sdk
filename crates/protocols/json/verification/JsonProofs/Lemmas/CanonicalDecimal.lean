module

public import JsonProofs.Lemmas.InterfaceLexical
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import Mathlib.Data.List.TakeWhile

public section

namespace JsonProtoSpec

/-- Canonical zero has its unique one-character spelling. -/
theorem canonicalNumber_zero : canonicalNumber ['0'] = some .zero := by
  simp [canonicalNumber]

/-- The optional scientific exponent of a canonical number lexeme. -/
inductive CanonicalExponentText : List Char → Int → Prop where
  | omitted : CanonicalExponentText [] 0
  | positive {digit : Char} {digits : List Char}
      (nonzero : digit ≠ '0') (digitBounds : '0' ≤ digit ∧ digit ≤ '9')
      (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') :
      CanonicalExponentText ('e' :: digit :: digits)
        (List.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 (digit :: digits) : Nat)
  | negative {digit : Char} {digits : List Char}
      (nonzero : digit ≠ '0') (digitBounds : '0' ≤ digit ∧ digit ≤ '9')
      (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') :
      CanonicalExponentText ('e' :: '-' :: digit :: digits)
        (-(List.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 (digit :: digits) : Nat))

private theorem decimalDigit_iff (c : Char) : decimalDigit c = true ↔ '0' ≤ c ∧ c ≤ '9' := by
  simp only [decimalDigit, Bool.and_eq_true, decide_eq_true_eq]

private theorem CanonicalExponentText.parses {text : List Char} {adjusted : Int}
    (wellFormed : CanonicalExponentText text adjusted) : exponent text = some adjusted := by
  cases wellFormed with
  | omitted => rfl
  | @positive digit digits nonzero digitBounds decimal =>
    have notMinus : digit ≠ '-' := by
      intro same
      cases same
      exact (by decide : ¬ '0' ≤ '-') digitBounds.1
    have signed : sign (digit :: digits) = (false, digit :: digits) := by
      unfold sign
      split <;> simp_all
    have allDigits : (digit :: digits).all decimalDigit = true :=
      List.all_eq_true.mpr (fun c member => (decimalDigit_iff c).mpr (by
        rcases List.mem_cons.mp member with rfl | member
        · exact digitBounds
        · exact decimal _ member))
    simp only [exponent, signed]
    split
    · contradiction
    · rename_i same
      exact (nonzero (List.cons.inj same).1).elim
    · simp [allDigits, digitsValue, digitValue]
  | @negative digit digits nonzero digitBounds decimal =>
    have allDigits : (digit :: digits).all decimalDigit = true :=
      List.all_eq_true.mpr (fun c member => (decimalDigit_iff c).mpr (by
        rcases List.mem_cons.mp member with rfl | member
        · exact digitBounds
        · exact decimal _ member))
    simp only [exponent, sign]
    split
    · contradiction
    · rename_i same
      exact (nonzero (List.cons.inj same).1).elim
    · simp [allDigits, digitsValue, digitValue]

private theorem canonical_exponent_head {text : List Char} {adjusted : Int}
    (wellFormed : CanonicalExponentText text adjusted) :
    text = [] ∨ ∃ suffix, text = 'e' :: suffix := by
  cases wellFormed
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

private theorem fraction_parses (digits text : List Char) (adjusted : Int)
    (exponentText : CanonicalExponentText text adjusted)
    (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') :
    fraction ((if digits.isEmpty then [] else '.' :: digits) ++ text) = some (digits, text) := by
  cases digits with
  | nil =>
    rcases canonical_exponent_head exponentText with rfl | ⟨suffix, rfl⟩ <;> rfl
  | cons head tail =>
    have takes : ((head :: tail) ++ text).takeWhile decimalDigit = head :: tail := by
      rw [List.takeWhile_append_of_pos (fun c member => (decimalDigit_iff c).mpr (decimal c member))]
      rcases canonical_exponent_head exponentText with rfl | ⟨suffix, rfl⟩ <;> simp [decimalDigit]
    change (if ((head :: tail) ++ text).takeWhile decimalDigit |>.isEmpty then none
      else some (((head :: tail) ++ text).takeWhile decimalDigit,
        ((head :: tail) ++ text).drop (((head :: tail) ++ text).takeWhile decimalDigit).length)) =
      some (head :: tail, text)
    rw [takes, List.drop_left]
    rfl

/-- The independent canonical number parser reads a nonzero scientific
lexeme as its decimal coefficient and exact exponent minus fraction length. -/
theorem canonicalNumber_scientific (negative : Bool) (first : Char) (digits text : List Char)
    (adjusted : Int) (firstBounds : '0' ≤ first ∧ first ≤ '9') (firstNonzero : first ≠ '0')
    (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') (lastNonzero : digits.getLast? ≠ some '0')
    (exponentText : CanonicalExponentText text adjusted) (lower : -324 ≤ adjusted) (upper : adjusted ≤ 308)
    (interoperable : (Decimal.nonzero negative
      ((first :: digits).foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
      (adjusted - digits.length)).interoperable = true) :
    canonicalNumber ((if negative then ['-'] else []) ++
      first :: ((if digits.isEmpty then [] else '.' :: digits) ++ text)) =
      some (Decimal.nonzero negative ((first :: digits).foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
        (adjusted - digits.length)) := by
  have signFirst : first ≠ '-' := by
    intro same
    cases same
    exact (by decide : ¬ '0' ≤ '-') firstBounds.1
  have fractionRead := fraction_parses digits text adjusted exponentText decimal
  have exponentRead := exponentText.parses
  have firstDigit := (decimalDigit_iff first).mpr firstBounds
  have notLow : ¬ adjusted < -324 := by omega
  have notHigh : ¬ adjusted > 308 := by omega
  let tail := (if digits.isEmpty then [] else '.' :: digits) ++ text
  have sourceSign : sign ((if negative then ['-'] else []) ++ first :: tail) =
      (negative, first :: tail) := by
    cases negative
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      unfold sign
      split <;> simp_all
    · rfl
  have nonzero : (if negative then ['-'] else []) ++ first :: tail ≠ ['0'] := by
    cases negative <;> simp [firstNonzero]
  change canonicalNumber ((if negative then ['-'] else []) ++ first :: tail) = _
  unfold canonicalNumber
  rw [ite_eq_right nonzero, sourceSign]
  simp only [firstDigit, firstNonzero, Bool.not_true, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, tail, fractionRead, digitsValue, digitValue,
    show '0'.toNat = 48 from rfl]
  let meaning := fun scientificExponent => Decimal.nonzero negative
    ((first :: digits).foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
    (scientificExponent - digits.length)
  change (if digits.getLast? = some '0' then none else
    (exponent text).bind (fun exactValue =>
      if (decide (exactValue < -324) || decide (exactValue > 308)) then none
      else if (meaning exactValue).interoperable then some (meaning exactValue) else none)) =
    some (meaning adjusted)
  rw [ite_eq_right lastNonzero, exponentRead, Option.bind_some]
  simp only [notLow, notHigh, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    meaning, interoperable]

end JsonProtoSpec
