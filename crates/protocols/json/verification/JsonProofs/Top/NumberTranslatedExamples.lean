module

import all JsonProofs.Lemmas.NumberExponent
import all JsonProofs.Lemmas.NumberSignificand
import all JsonProofs.Lemmas.MantissaScan
import all JsonProofs.Lemmas.ExponentScan
import all JsonProofs.Lemmas.CanonicalNumberGrammar
import all JsonProofs.Lemmas.InterfaceLexical
import JsonProofs.Lemmas.ParserBounds
import JsonProofs.Effect.Lex.Byte
public import FictionetProtoJson.Groups.Error
public import FictionetProtoJson.Groups.lex_Exp
public import FictionetProtoJson.Groups.lex_Mantissa
public import FictionetProtoJson.Groups.lex_Sign
public import FictionetProtoJson.Groups.lex_check_range
public import FictionetProtoJson.Groups.lex_scan_exponent
public import FictionetProtoJson.Groups.lex_scan_mantissa
public import FictionetProtoJson.Groups.lex_scan_number

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private def decimal : Slice U8 :=
  Slice.from [49#u8, 48#u8, 46#u8, 48#u8, 50#u8, 48#u8, 101#u8, 45#u8, 48#u8, 51#u8]
    (by simp; scalar_tac)

private structure MantissaExampleOk where
  state : lex.Mantissa
  scanned : lex.scan_mantissa decimal 0#usize = ok (.Ok state)
  pointEq : state.point.val = 2
  endEq : state.end.val = 6
  firstEq : state.first.val = 0
  lastEq : state.last.val = 4

/-- The mantissa of 10.020e-03 ends before the exponent. Its significant
digits start at offset zero and end at the 2, ignoring the trailing zero. -/
example : Nonempty MantissaExampleOk := by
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
    have digitsEq : scannedFraction decimal 0#usize = [48#u8, 50#u8, 48#u8] := by
      unfold scannedFraction
      rw [integer, point, fraction]
      rfl
    have offsets := checked.offsets
    rw [integer, digitsEq] at offsets
    have endEq := checked.endEq
    rw [integer, digitsEq] at endEq
    have pointEq := checked.pointEq
    rw [integer] at pointEq
    exact ⟨{
      state := state
      scanned := scanned
      pointEq := pointEq
      endEq := by simpa using endEq
      firstEq := offsets.1.trans (by decide +kernel)
      lastEq := offsets.2.trans (by decide +kernel)
    }⟩

private def missingFraction : Slice U8 :=
  Slice.from [49#u8, 46#u8] (by simp; scalar_tac)

private def scientificToken : Slice U8 :=
  Slice.from [45#u8, 49#u8, 46#u8, 50#u8, 53#u8, 101#u8, 45#u8, 51#u8, 93#u8]
    (by simp; scalar_tac)

private structure ScientificExampleOk where
  number : lex.Number
  scanned : lex.scan_number scientificToken 0#usize = ok (.Ok number)
  canonical : number.spelling = .Canonical
  endEq : number.end.val = 8
  meaning : match number.magnitude with
    | .Zero => False
    | .Nonzero => ∃ digits,
        SignificandDigits scientificToken number.point number.last number.first digits ∧
        Decimal.nonzero (numberNegative number.sign) (decimalDigits digits)
          (number.exponent.val - (digits.length - 1 : Nat)) = .nonzero true 125 (-5)

set_option exponentiation.threshold 1200 in
/-- The actual translated scanner gives -1.25e-3 its exact decimal and
stops before the closing array bracket. -/
example : Nonempty ScientificExampleOk := by
  have checked := scan_canonical_number_ready scientificToken 0#usize "-1.25e-3".toList [93#u8]
    (value := .nonzero true 125 (-5)) rfl (by decide +kernel)
    (by
      intro byte atHead
      have same : 93#u8 = byte := Option.some.inj atHead
      subst byte
      decide) (by decide) (by decide) (by decide)
  cases scanned : lex.scan_number scientificToken 0#usize with
  | div => simp [scanned] at checked
  | vis _ _ => simp [scanned] at checked
  | ret result =>
    rw [scanned, WP.spec_ok] at checked
    obtain ⟨number, found, cr⟩ := checked
    subst result
    exact ⟨{
      number := number
      scanned := scanned
      canonical := cr.canonical
      endEq := cr.end_eq
      meaning := by
        have meaning := cr.meaning
        cases observed : number.magnitude <;> rw [observed] at meaning
        · contradiction
        · obtain ⟨digits, run, equal⟩ := meaning
          exact ⟨digits, run, equal.symm⟩
    }⟩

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
  | Ok _ =>
    have fr := checked.fractionRead
    rw [integer, point, fraction] at fr
    cases fr

private structure ExponentExampleOk where
  exponent : lex.Exp
  scanned : lex.scan_exponent decimal 6#usize = ok (.Ok exponent)
  endEq : exponent.end.val = 10
  valueEq : exponent.value.val = -3
  spellingEq : exponent.spelling = .Alternate

/-- The exponent in 10.020e-03 consumes the whole suffix. Its value is
minus three and its leading zero makes the spelling alternate. -/
example : Nonempty ExponentExampleOk := by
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
    exact ⟨{
      exponent := exponent
      scanned := scanned
      endEq := checked.endEq
      valueEq := checked.valueEq.trans (by rw [sign]; decide +kernel)
      spellingEq := checked.spellingEq.trans (by rw [start, digits, sign]; simp)
    }⟩

private def singleDigit (digit : U8) : Slice U8 :=
  Slice.from [digit] (by simp; scalar_tac)

private def singleMantissa : lex.Mantissa :=
  lex.Mantissa.mk 0#usize 0#usize 1#usize 1#usize

private theorem singleDigitRun (digit : U8) :
    SignificandDigits (singleDigit digit) singleMantissa.point singleMantissa.last
      singleMantissa.first [digit] := by
  refine .digit (slot := 0#usize) (following := 1#usize) (by decide +kernel)
    (by decide +kernel) ?_ rfl (.exhausted (by decide +kernel))
  simp [singleDigit]

/-- At the upper adjusted exponent, the first endpoint digit accepts
1e308 and rejects 2e308. -/
example : lex.check_range (singleDigit 49#u8) singleMantissa 308#i128 = ok (.Ok ()) := by
  have range : binary64RangeOctets [49#u8] (308#i128).val = true := by
    obtain ⟨second, tail, hmax⟩ := lexerBinary64MaxDigits_first_eq
    simp [binary64RangeOctets, hmax, compareSignificantOctets]
  simpa only [range, ↓reduceIte] using check_range_refines (singleDigitRun 49#u8) 308#i128

example : lex.check_range (singleDigit 50#u8) singleMantissa 308#i128 =
    ok (.Err fictionet_proto_json.Error.NumberRange) := by
  have range : binary64RangeOctets [50#u8] (308#i128).val = false := by
    obtain ⟨second, tail, hmax⟩ := lexerBinary64MaxDigits_first_eq
    simp [binary64RangeOctets, hmax, compareSignificantOctets]
  simpa only [range, Bool.false_eq_true, ↓reduceIte] using
    check_range_refines (singleDigitRun 50#u8) 308#i128

end JsonProtoSpec
