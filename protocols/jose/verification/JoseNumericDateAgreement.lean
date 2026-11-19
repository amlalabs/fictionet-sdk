module

public import JoseNumericDate
public import JsonProtoSpec.GeneralNumberReadiness
import all JoseNumericDate
import all JsonProtoSpec.GeneralNumberSpan
import all JsonProtoSpec.CanonicalNumberSpan
import all JsonProtoSpec.GeneralNumberReadiness
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json fictionet_proto_jose
open JsonProtoSpec JsonProtoSpec.Runtime

namespace JoseCodec

/-- The exact rational denoted by the shared normalized JSON decimal. -/
def decimalDate : Decimal → Rat
  | .zero => 0
  | .nonzero negative coefficient scale =>
    scaledDecimal (if negative then -(coefficient : Int) else coefficient) scale

private theorem scaledDecimal_eq (coefficient scale : Int) :
    scaledDecimal coefficient scale = (coefficient : Rat) * (10 : Rat) ^ scale := by
  unfold scaledDecimal
  split
  · have scaleEq : scale = -(((-scale).toNat : Nat) : Int) := by omega
    conv_rhs => rw [scaleEq]
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  · have scaleEq : scale = (scale.toNat : Int) := by omega
    conv_rhs => rw [scaleEq]
    rw [zpow_natCast]

private def digitsValue (digits : List Char) (initial : Nat := 0) : Nat :=
  digits.foldl (fun n c => 10 * n + (c.toNat - 48)) initial

private theorem zero_digits_value {digits : List Char}
    (zeroes : ∀ c ∈ digits, c = '0') (initial : Nat) :
    digitsValue digits initial = initial * 10 ^ digits.length := by
  induction digits generalizing initial with
  | nil => simp [digitsValue]
  | cons digit rest ih =>
    rw [zeroes digit (by simp)]
    change digitsValue rest (10 * initial + ('0'.toNat - 48)) = _
    rw [ih (fun c mem => zeroes c (by simp [mem]))]
    simp only [List.length_cons, pow_succ, show '0'.toNat - 48 = 0 from rfl, Nat.add_zero]
    ac_rfl

private theorem split_digits_value (digits : List Char) :
    let significant := digits.dropWhile (· == '0')
    let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
    digitsValue digits = digitsValue coefficient * 10 ^ (significant.length - coefficient.length) := by
  let leading := digits.takeWhile (· == '0')
  let significant := digits.dropWhile (· == '0')
  let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
  let trailing := (significant.reverse.takeWhile (· == '0')).reverse
  have splitLeading : leading ++ significant = digits := List.takeWhile_append_dropWhile
  have splitTrailing : coefficient ++ trailing = significant := by
    have partition := congrArg List.reverse
      (List.takeWhile_append_dropWhile (p := (· == '0')) (l := significant.reverse))
    simpa only [List.reverse_append, List.reverse_reverse] using partition
  have leadingZero : ∀ c ∈ leading, c = '0' := by
    intro c member
    exact beq_iff_eq.mp (List.mem_takeWhile_imp (p := (· == '0')) member)
  have trailingZero : ∀ c ∈ trailing, c = '0' := by
    intro c member
    exact beq_iff_eq.mp (List.mem_takeWhile_imp (p := (· == '0')) (List.mem_reverse.mp member))
  have trailSize : significant.length - coefficient.length = trailing.length := by
    rw [← splitTrailing, List.length_append]
    omega
  change digitsValue digits = digitsValue coefficient * 10 ^ (significant.length - coefficient.length)
  conv_lhs => rw [← splitLeading]; unfold digitsValue; rw [List.foldl_append]
  change digitsValue significant (digitsValue leading) = _
  rw [zero_digits_value leadingZero, Nat.zero_mul, trailSize, ← splitTrailing]
  exact (List.foldl_append ..).trans (zero_digits_value trailingZero _)

private theorem normalized_value (negative : Bool) (digits : List Char) (scale : Int) :
    let significant := digits.dropWhile (· == '0')
    let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
    decimalDate (if significant.isEmpty then .zero else
      .nonzero negative (digitsValue coefficient) (scale + (significant.length - coefficient.length : Nat))) =
    scaledDecimal (if negative then -(digitsValue digits : Int) else digitsValue digits) scale := by
  dsimp only
  rw [split_digits_value digits]
  split
  · rename_i empty
    rw [List.isEmpty_iff] at empty
    simp [empty, digitsValue, decimalDate, scaledDecimal_eq]
  · simp only [decimalDate, scaledDecimal_eq, zpow_add₀ (by norm_num : (10 : Rat) ≠ 0),
      zpow_natCast]
    cases negative <;> simp <;> ring

private theorem wireExponent_eq {source : Slice U8} {start : Usize} {exponent : lex.Exp}
    (result : ExponentResult source start (.Ok exponent)) :
    wireExponent source start.val = some (exponent.end.val, exactExponentValue source start) := by
  obtain ⟨value, ending⟩ := exponent_ends result
  by_cases marker : source.val[start.val]? = some 101#u8 ∨ source.val[start.val]? = some 69#u8
  · let digits := exponentDigits source (exponentDigitStart source (start.val + 1))
    have arithmetic : exactExponentValue source start =
        if negativeAt source (start.val + 1) then -(digits.foldl exactExponent 0)
        else digits.foldl exactExponent 0 := by
      rcases marker with read | read <;> simp [exactExponentValue, read, negativeAt, beq_iff_eq, digits]
    simp only [wireExponent, ite_eq_left marker] at ending ⊢
    by_cases empty : digits.isEmpty = true
    · simp [empty, digits] at ending
    · rw [arithmetic]
      simp only [ite_eq_right (show ¬ (exponentDigits source
        (exponentDigitStart source (start.val + 1))).isEmpty = true from empty)] at ending ⊢
      exact congrArg (fun e => some (e, _)) (Prod.mk.inj (Option.some.inj ending)).1
  · simp only [wireExponent, ite_eq_right marker] at ending ⊢
    have arithmetic : exactExponentValue source start = 0 := by
      cases read : source.val[start.val]? with
      | none => simp [exactExponentValue, read]
      | some byte =>
        have unmarked : ¬ (byte = 101#u8 ∨ byte = 69#u8) := by simpa [read] using marker
        simp [exactExponentValue, read, unmarked]
    rw [arithmetic]
    exact congrArg (fun e => some (e, 0)) (Prod.mk.inj (Option.some.inj ending)).1

private theorem dateAt_eq_generalNumber {source : Slice U8} {start : Usize} {number : lex.Number}
    {decimal : Decimal} (accepted : lex.scan_number source start = ok (.Ok number))
    (parsed : generalNumber (numberSpanChars source start.val number.end.val) = some decimal) :
    dateAt source start.val = some (number.end.val, decimalDate decimal) := by
  obtain ⟨integer, mantissa, exponent, integerAt, readMantissa, readExponent, ending⟩ :=
    scan_number_parts accepted
  have mantissaScan := scan_mantissa_spec source integer
  rw [readMantissa, WP.spec_ok] at mantissaScan
  have progress := mantissaScan.progress
  obtain ⟨fraction, nonempty, fractionRead, point, mantissaEnd, within, _⟩ := mantissaScan
  rw [← point] at fractionRead mantissaEnd
  have exponentScan := scan_exponent_spec source mantissa.end within
  rw [readExponent, WP.spec_ok] at exponentScan
  let whole := integerDigits source integer.val
  let wholeChars := whole.map (fun byte => Char.ofNat byte.val)
  let fractionChars := fraction.map (fun byte => Char.ofNat byte.val)
  let negative := negativeAt source start.val
  have signedStart : integer.val = if negative then start.val + 1 else start.val := integerAt
  let wireScale := exactExponentValue source mantissa.end - (fraction.length : Int)
  have integerBound : integer.val ≤ mantissa.end.val := by omega
  have endBound := (exponentScan.end_bound within).1
  have wholeText : numberSpanChars source start.val number.end.val =
      (if negative then ['-'] else []) ++ wholeChars ++
        (if fractionChars.isEmpty then [] else '.' :: fractionChars) ++
        numberSpanChars source mantissa.end.val exponent.end.val := by
    rw [ending]
    have signText : numberSpanChars source start.val exponent.end.val =
        (if negative then ['-'] else []) ++ numberSpanChars source integer.val exponent.end.val := by
      cases flag : negative with
      | false =>
        have same : integer.val = start.val := by simpa [flag] using signedStart
        simp [same]
      | true =>
        have same : integer.val = start.val + 1 := by simpa [flag] using signedStart
        have dash : source.val[start.val]? = some 45#u8 := beq_iff_eq.mp flag
        simpa [same, show Char.ofNat (45#u8).val = '-' from rfl] using
          chars_span_signed dash (by omega : start.val < exponent.end.val)
    rw [signText, span_concat source _ mantissa.end.val _ integerBound endBound,
      general_mantissa_span point fractionRead mantissaEnd]
    simp only [wholeChars, whole, fractionChars, List.isEmpty_map, List.append_assoc]
  have pieces := generalNumber_components negative wholeChars fractionChars _ _
    (fun empty => nonempty (List.map_eq_nil_iff.mp empty))
    (map_decimal (integer_decimal source integer.val)) mapped_integer_leading
    (map_decimal (fraction_decimal fractionRead)) exponentScan.general_text
  rw [wholeText, pieces] at parsed
  let significant := (wholeChars ++ fractionChars).dropWhile (· == '0')
  let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
  let scale := wireScale + (significant.length - coefficient.length : Nat)
  let value := if significant.isEmpty then Decimal.zero else .nonzero negative (digitsValue coefficient) scale
  let adjusted := if significant.isEmpty then 0 else scale + (coefficient.length - 1 : Nat)
  have fractionSize : fractionChars.length = fraction.length := List.length_map _
  simp only [fractionSize] at parsed
  change (if adjusted < -324 ∨ 308 < adjusted then none
    else if value.interoperable then some value else none) = some decimal at parsed
  by_cases outside : adjusted < -324 ∨ 308 < adjusted
  · simp [outside] at parsed
  rw [ite_eq_right outside] at parsed
  by_cases interoperable : value.interoperable = true
  · rw [ite_eq_left interoperable] at parsed
    have result := Option.some.inj parsed
    rw [← result]
    have normalized := normalized_value negative (wholeChars ++ fractionChars) wireScale
    change decimalDate value = _ at normalized
    have exactDigits := exact_exponent_fold (whole ++ fraction) 0 (fun byte member =>
      (List.mem_append.mp member).elim (fun inside => (integer_decimal source integer.val byte inside).1)
        (fun inside => (fraction_decimal fractionRead byte inside).1))
    have magnitude : ((digitsValue (wholeChars ++ fractionChars) : Nat) : Int) =
        (whole ++ fraction).foldl exactExponent (0 : Int) := by
      change _ = (whole ++ fraction).foldl exactExponent ((0 : Nat) : Int)
      rw [exactDigits]
      congr 1
      simp only [digitsValue, wholeChars, fractionChars, ← List.map_append, octet_decimal_fold]
    rw [normalized, magnitude]
    simp only [dateAt, ← integerAt, List.isEmpty_eq_false_iff.mpr nonempty, Bool.false_eq_true,
      ↓reduceIte, ← point, fractionRead, Option.bind_eq_bind, Option.bind_some, ← mantissaEnd,
      wireExponent_eq exponentScan, ending, negative, wireScale, whole]
  · simp [interoperable] at parsed

/-- The translated number scan and general JSON parser yield the same exact
NumericDate rational on the full consumed span. -/
theorem translated_numeric_date_agreement {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) :
    ∃ decimal, generalNumber (numberSpanChars source start.val number.end.val) = some decimal ∧
      dateAt source start.val = some (number.end.val, decimalDate decimal) := by
  have shared := scan_general_number_span accepted
  cases magnitude : number.magnitude with
  | Zero =>
    rw [magnitude] at shared
    exact ⟨.zero, shared, dateAt_eq_generalNumber accepted shared⟩
  | Nonzero =>
    rw [magnitude] at shared
    obtain ⟨_, _, parsed⟩ := shared
    exact ⟨_, parsed, dateAt_eq_generalNumber accepted parsed⟩

/-- An independent general JSON number at a delimiter or slice end reaches
the translated scanner with the same endpoint and exact NumericDate. -/
theorem translated_numeric_date_ready {source : Slice U8} {start : Usize} {lexeme : List Char}
    {tail : List U8} {value : Decimal} (parsed : generalNumber lexeme = some value)
    (wire : source.val.drop start.val = charOctets lexeme ++ tail)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (noPoint : tail.head? ≠ some 46#u8) (noLower : tail.head? ≠ some 101#u8)
    (noUpper : tail.head? ≠ some 69#u8) :
    ∃ number, lex.scan_number source start = ok (.Ok number) ∧
      number.end.val = start.val + lexeme.length ∧
      dateAt source start.val = some (number.end.val, decimalDate value) := by
  obtain ⟨_, returned, number, rfl, ending, _⟩ := ok_of_spec
    (scan_general_number_ready source start lexeme tail parsed wire stopped noPoint noLower noUpper)
  have span := number_span_read parsed wire ending
  exact ⟨number, returned, ending, dateAt_eq_generalNumber returned (span.symm ▸ parsed)⟩

/-- For a number node retained by the JOSE object reader, the original
source span has the shared normalized decimal and its exact rational value. -/
theorem snapshot_numeric_date_agreement {capacity : Usize} {source : Slice U8}
    {limits : fictionet_proto_json.Limits} {doc : indexed.IndexedObject capacity} {i : Usize} {node : Node}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (found : JoseIndexedAgreement.nodeAt doc i = some node) (kind : node.kind = .Number) :
    ∃ decimal, generalNumber (numberSpanChars source node.span.start.val node.span.end.val) = some decimal ∧
      dateAt source node.span.start.val = some (node.span.end.val, decimalDate decimal) := by
  obtain ⟨number, read, ending⟩ := ((snapshot_lexemes parsed).2.1 i node found).2 kind
  simpa only [ending] using translated_numeric_date_agreement read

end JoseCodec
