module

public import JsonProofs.Lemmas.InterfaceLexical
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import Mathlib.Data.List.TakeWhile

public section

namespace JsonProtoSpec

/-- Each optional sign on a general exponent contributes its wire prefix and
its mathematical sign. -/
inductive ExponentSignText : List Char → Bool → Prop where
  | omitted : ExponentSignText [] false
  | plus : ExponentSignText ['+'] false
  | minus : ExponentSignText ['-'] true

/-- The optional exponent in the general JSON number grammar. -/
inductive GeneralExponentText : List Char → Int → Prop where
  | omitted : GeneralExponentText [] 0
  | present {marker : Char} {signChars : List Char} {negative : Bool} {digits : List Char}
      (allowed : marker = 'e' ∨ marker = 'E') (sign : ExponentSignText signChars negative)
      (nonempty : digits ≠ []) (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') :
      GeneralExponentText (marker :: (signChars ++ digits))
        (let magnitude : Int := (digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat)
         if negative then -magnitude else magnitude)

private theorem decimalDigit_test (c : Char) : decimalDigit c = true ↔ '0' ≤ c ∧ c ≤ '9' := by
  simp only [decimalDigit, Bool.and_eq_true, decide_eq_true_eq]

private structure NotNumberMarker (c : Char) : Prop where
  ne_minus : c ≠ '-'
  ne_plus : c ≠ '+'
  ne_lower_e : c ≠ 'e'
  ne_upper_e : c ≠ 'E'
  ne_dot : c ≠ '.'

private theorem no_marker_digit {c : Char} (decimal : '0' ≤ c ∧ c ≤ '9') :
    NotNumberMarker c := by
  exact {
    ne_minus := fun h => (by decide : ¬ '0' ≤ '-') (h ▸ decimal.1)
    ne_plus := fun h => (by decide : ¬ '0' ≤ '+') (h ▸ decimal.1)
    ne_lower_e := fun h => (by decide : ¬ 'e' ≤ '9') (h ▸ decimal.2)
    ne_upper_e := fun h => (by decide : ¬ 'E' ≤ '9') (h ▸ decimal.2)
    ne_dot := fun h => (by decide : ¬ '0' ≤ '.') (h ▸ decimal.1)
  }

private theorem GeneralExponentText.parses {text : List Char} {exactValue : Int}
    (wellFormed : GeneralExponentText text exactValue) : generalExponent text = some exactValue := by
  cases wellFormed with
  | omitted => rfl
  | @present marker signChars negative digits allowed signText nonempty decimal =>
    have allDigits : digits.all decimalDigit = true :=
      List.all_eq_true.mpr (fun c member => (decimalDigit_test c).mpr (decimal c member))
    have notEmpty : digits.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
    have markerCheck : (decide (marker ≠ 'e') && decide (marker ≠ 'E')) = false := by
      rcases allowed with rfl | rfl <;> decide
    cases signText with
    | plus =>
      rcases allowed with rfl | rfl <;> simp [generalExponent, notEmpty, allDigits, digitsValue, digitValue]
    | minus =>
      rcases allowed with rfl | rfl <;> simp [generalExponent, sign, notEmpty, allDigits, digitsValue, digitValue]
    | omitted =>
      cases digits with
      | nil => contradiction
      | cons first rest =>
        have other := no_marker_digit (decimal first (by simp))
        simp only [List.nil_append, generalExponent, markerCheck, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i same
          exact (other.ne_plus (List.cons.inj same).1).elim
        · unfold sign
          split
          · rename_i same
            exact (other.ne_minus (List.cons.inj same).1).elim
          · simp [notEmpty, allDigits, digitsValue, digitValue]

private theorem GeneralExponentText.excludes_digit {text : List Char} {exactValue : Int}
    (wellFormed : GeneralExponentText text exactValue) :
    text.takeWhile decimalDigit = [] ∧ ∀ rest, text ≠ '.' :: rest := by
  cases wellFormed with
  | omitted => simp
  | @present marker signChars negative digits allowed signText nonempty decimal =>
    rcases allowed with rfl | rfl <;> simp [decimalDigit]

private theorem general_fraction_parses (digits exponentText : List Char) (exactValue : Int)
    (wellFormed : GeneralExponentText exponentText exactValue)
    (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') :
    fraction ((if digits.isEmpty then [] else '.' :: digits) ++ exponentText) = some (digits, exponentText) := by
  cases digits with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
    unfold fraction
    split
    · exact (wellFormed.excludes_digit.2 _ rfl).elim
    · rfl
  | cons head tail =>
    have takes : ((head :: tail) ++ exponentText).takeWhile decimalDigit = head :: tail := by
      rw [List.takeWhile_append_of_pos (fun c member => (decimalDigit_test c).mpr (decimal c member)),
        wellFormed.excludes_digit.1, List.append_nil]
    change (if ((head :: tail) ++ exponentText).takeWhile decimalDigit |>.isEmpty then none
      else some (((head :: tail) ++ exponentText).takeWhile decimalDigit,
        ((head :: tail) ++ exponentText).drop (((head :: tail) ++ exponentText).takeWhile decimalDigit).length)) =
      some (head :: tail, exponentText)
    rw [takes, List.drop_left]
    rfl

/-- The general number parser consumes the recognized integer, fraction and
signed exponent, then applies exact normalization and its interoperable range. -/
theorem generalNumber_components (negative : Bool) (whole fractionDigits exponentText : List Char)
    (exactExponent : Int) (wholeNonempty : whole ≠ [])
    (wholeDecimal : ∀ c ∈ whole, '0' ≤ c ∧ c ≤ '9')
    (wholeNoLeadingZeros : ¬ (whole.head? = some '0' ∧ 1 < whole.length))
    (fractionDecimal : ∀ c ∈ fractionDigits, '0' ≤ c ∧ c ≤ '9')
    (exponentSyntax : GeneralExponentText exponentText exactExponent) :
    let text := (if negative then ['-'] else []) ++ whole ++
      (if fractionDigits.isEmpty then [] else '.' :: fractionDigits) ++ exponentText
    let significant := (whole ++ fractionDigits).dropWhile (· == '0')
    let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
    let scale := exactExponent - fractionDigits.length + (significant.length - coefficient.length : Nat)
    let value := if significant.isEmpty then Decimal.zero else .nonzero negative
      (coefficient.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) scale
    let adjusted := if significant.isEmpty then 0 else scale + (coefficient.length - 1 : Nat)
    generalNumber text = if adjusted < -324 ∨ 308 < adjusted then none
      else if value.interoperable then some value else none := by
  dsimp only
  let tail := (if fractionDigits.isEmpty then [] else '.' :: fractionDigits) ++ exponentText
  have signed : sign ((if negative then ['-'] else []) ++ (whole ++ tail)) = (negative, whole ++ tail) := by
    cases negative with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      cases whole with
      | nil => contradiction
      | cons first rest =>
        have other := (no_marker_digit (wholeDecimal first (by simp))).ne_minus
        change sign (first :: (rest ++ tail)) = _
        unfold sign
        split <;> simp_all
  have suffix : tail.takeWhile decimalDigit = [] := by
    cases fractionDigits with
    | nil => exact exponentSyntax.excludes_digit.1
    | cons => simp [tail, decimalDigit]
  have integer : (whole ++ tail).takeWhile decimalDigit = whole := by
    rw [List.takeWhile_append_of_pos (fun c member => (decimalDigit_test c).mpr (wholeDecimal c member)),
      suffix, List.append_nil]
  have validInteger : (whole.isEmpty || (decide (whole.head? = some '0') && decide (whole.length > 1))) = false := by
    simp only [List.isEmpty_eq_false_iff.mpr wholeNonempty, Bool.false_or, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    exact not_and_or.mp wholeNoLeadingZeros
  have exponentRead := exponentSyntax.parses
  have fractionRead := general_fraction_parses fractionDigits exponentText exactExponent exponentSyntax fractionDecimal
  have parts : numberParts ((if negative then ['-'] else []) ++ (whole ++ tail)) =
      some (if ((whole ++ fractionDigits).dropWhile (· == '0')).isEmpty then (.zero, 0) else
        let significant := (whole ++ fractionDigits).dropWhile (· == '0')
        let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
        let scale := exactExponent - fractionDigits.length + (significant.length - coefficient.length : Nat)
        (.nonzero negative (coefficient.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) scale,
          scale + (coefficient.length - 1 : Nat))) := by
    unfold numberParts
    rw [signed]
    simp only [integer, validInteger, Bool.false_eq_true, ↓reduceIte, List.drop_left, tail, fractionRead]
    change (do
      let exponent ← generalExponent exponentText
      let significant := (whole ++ fractionDigits).dropWhile (· == '0')
      if significant.isEmpty then some (Decimal.zero, (0 : Int))
      else
        let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
        let scale := exponent - fractionDigits.length + (significant.length - coefficient.length : Nat)
        some (Decimal.nonzero negative (digitsValue coefficient) scale, scale + (coefficient.length - 1 : Nat))) = _
    rw [exponentRead]
    cases empty : ((whole ++ fractionDigits).dropWhile (· == '0')).isEmpty <;>
      simp [empty, digitsValue, digitValue]
  unfold generalNumber
  dsimp only [tail] at parts
  simp only [← List.append_assoc] at parts
  rw [parts]
  cases ((whole ++ fractionDigits).dropWhile (· == '0')).isEmpty <;>
    simp [Bool.or_eq_true]; rfl

end JsonProtoSpec
