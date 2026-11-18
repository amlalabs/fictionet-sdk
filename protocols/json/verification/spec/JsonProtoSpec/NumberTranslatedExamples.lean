module

import all JsonProtoSpec.NumberExponent
import all JsonProtoSpec.NumberSignificand
import all JsonProtoSpec.MantissaScan
import all JsonProtoSpec.ExponentScan
import all JsonProtoSpec.CanonicalNumberGrammar
import all JsonProtoSpec.InterfaceLexical
import JsonProtoSpec.ParserBounds

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private def decimal : Slice U8 :=
  Slice.from [49#u8, 48#u8, 46#u8, 48#u8, 50#u8, 48#u8, 101#u8, 45#u8, 48#u8, 51#u8]
    (by simp; scalar_tac)

/-- The mantissa of 10.020e-03 ends before the exponent. Its significant
digits start at offset zero and end at the 2, ignoring the trailing zero. -/
example : ∃ state, lex.scan_mantissa decimal 0#usize = ok (.Ok state) ∧
    state.point.val = 2 ∧ state.end.val = 6 ∧ state.first.val = 0 ∧ state.last.val = 4 := by
  have integer : integerDigits decimal (0#usize).val = [49#u8, 48#u8] := by decide +kernel
  have fraction : fractionDigits decimal 2 = some [48#u8, 50#u8, 48#u8] := by decide +kernel
  obtain ⟨outcome, scanned, checked⟩ := Runtime.ok_value (scan_mantissa_spec decimal 0#usize)
  unfold MantissaScanResult at checked
  rw [integer] at checked
  have point : (0#usize).val + ([49#u8, 48#u8] : List U8).length = 2 := rfl
  rw [point, fraction] at checked
  cases outcome with
  | Err _ => simp at checked
  | Ok state =>
    obtain ⟨digits, _, same, pointEq, ending, _, offsets⟩ := checked
    have digitsEq := Option.some.inj same
    subst digits
    obtain ⟨first, last⟩ := offsets
    refine ⟨state, scanned, pointEq, ending, ?_, ?_⟩
    · refine first.trans ?_
      decide +kernel
    · refine last.trans ?_
      decide +kernel

private def missingFraction : Slice U8 :=
  Slice.from [49#u8, 46#u8] (by simp; scalar_tac)

private def scientificToken : Slice U8 :=
  Slice.from [45#u8, 49#u8, 46#u8, 50#u8, 53#u8, 101#u8, 45#u8, 51#u8, 93#u8]
    (by simp; scalar_tac)

set_option exponentiation.threshold 1200 in
set_option maxRecDepth 2500 in
/-- The actual translated scanner gives -1.25e-3 its exact decimal and
stops before the closing array bracket. -/
example : ∃ number,
    lex.scan_number scientificToken 0#usize = ok (.Ok number) ∧
    number.spelling = .Canonical ∧ number.end.val = 8 ∧
    (match number.magnitude with
      | .Zero => False
      | .Nonzero => ∃ digits,
          SignificandDigits scientificToken number.point number.last number.first digits ∧
          Decimal.nonzero (numberNegative number.sign) (decimalDigits digits)
            (number.exponent.val - (digits.length - 1 : Nat)) = .nonzero true 125 (-5)) := by
  have checked := scan_canonical_number_ready scientificToken 0#usize "-1.25e-3".toList [93#u8]
    (value := .nonzero true 125 (-5)) rfl (by decide +kernel)
    (by
      intro byte atHead
      have same : 93#u8 = byte := Option.some.inj atHead
      subst byte
      decide) (by decide) (by decide) (by decide)
  obtain ⟨result, scanned, number, found, spelling, ending, meaning⟩ := Runtime.ok_value checked
  subst result
  refine ⟨number, scanned, spelling, ending, ?_⟩
  cases observed : number.magnitude <;> rw [observed] at meaning
  · contradiction
  · obtain ⟨digits, run, equal⟩ := meaning
    exact ⟨digits, run, equal.symm⟩

/-- The translated mantissa rejects a bare decimal point. -/
example : lex.scan_mantissa missingFraction 0#usize = ok (.Err fictionet_proto_json.Error.Syntax) := by
  have integer : integerDigits missingFraction (0#usize).val = [49#u8] := by decide +kernel
  have fraction : fractionDigits missingFraction 1 = none := by decide +kernel
  obtain ⟨outcome, scanned, checked⟩ := Runtime.ok_value (scan_mantissa_spec missingFraction 0#usize)
  unfold MantissaScanResult at checked
  rw [integer] at checked
  have point : (0#usize).val + ([49#u8] : List U8).length = 1 := rfl
  rw [point, fraction] at checked
  cases outcome with
  | Err error => exact checked.1 ▸ scanned
  | Ok _ => simp at checked

/-- The exponent in 10.020e-03 consumes the whole suffix. Its value is
minus three and its leading zero makes the spelling alternate. -/
example : ∃ exponent, lex.scan_exponent decimal 6#usize = ok (.Ok exponent) ∧
    exponent.end.val = 10 ∧ exponent.value.val = -3 ∧ exponent.spelling = .Alternate := by
  have read : decimal.val[(6#usize).val]? = some 101#u8 := by decide +kernel
  have start : exponentDigitStart decimal ((6#usize).val + 1) = 8 := by decide +kernel
  have digits : exponentDigits decimal 8 = [48#u8, 51#u8] := by decide +kernel
  have sign : decimal.val[(6#usize).val + 1]? = some 45#u8 := by decide +kernel
  obtain ⟨outcome, scanned, checked⟩ :=
    Runtime.ok_value (scan_exponent_spec decimal 6#usize (by decide +kernel))
  unfold ExponentResult at checked
  rw [read] at checked
  change (if (101#u8 : U8) = 101#u8 ∨ (101#u8 : U8) = 69#u8
    then ExponentDigitsResult decimal ((6#usize).val + 1) 101#u8 outcome
    else _) at checked
  rw [ite_eq_left (show (101#u8 : U8) = 101#u8 ∨ (101#u8 : U8) = 69#u8 from Or.inl rfl)] at checked
  unfold ExponentDigitsResult at checked
  rw [start, digits] at checked
  cases outcome with
  | Err _ => simp at checked
  | Ok exponent =>
    obtain ⟨_, ending, _, value, spelling⟩ := checked
    refine ⟨exponent, scanned, ending, value.trans ?_, spelling.trans ?_⟩
    · rw [sign]
      decide +kernel
    · simp

private def singleDigit (digit : U8) : Slice U8 :=
  Slice.from [digit] (by simp; scalar_tac)

private def singleMantissa : lex.Mantissa :=
  ⟨0#usize, 0#usize, 1#usize, 1#usize⟩

private theorem singleDigitRun (digit : U8) :
    SignificandDigits (singleDigit digit) singleMantissa.point singleMantissa.last
      singleMantissa.first [digit] := by
  refine .digit (slot := 0#usize) (following := 1#usize) (by decide +kernel)
    (by decide +kernel) ?_ rfl (.exhausted (by decide +kernel))
  simp [singleDigit]

/-- At the upper adjusted exponent, the first endpoint digit accepts
1e308 and rejects 2e308. -/
example : lex.check_range (singleDigit 49#u8) singleMantissa 308#i128 = ok (.Ok ()) := by
  have range : binary64RangeOctets [49#u8] (308#i128).val = true := by decide +kernel
  simpa only [range, ↓reduceIte] using check_range_refines (singleDigitRun 49#u8) 308#i128

example : lex.check_range (singleDigit 50#u8) singleMantissa 308#i128 =
    ok (.Err fictionet_proto_json.Error.NumberRange) := by
  have range : binary64RangeOctets [50#u8] (308#i128).val = false := by decide +kernel
  simpa only [range, Bool.false_eq_true, ↓reduceIte] using
    check_range_refines (singleDigitRun 50#u8) 308#i128

end JsonProtoSpec
