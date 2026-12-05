module

public import JsonProofs.Lemmas.NumberReadiness
import all JsonProofs.Lemmas.NumberReadiness
import all JsonProofs.Lemmas.GeneralNumberNormalization

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem nonzero_last_offset (base : Nat) (digits : List U8)
    (present : digits ≠ []) (nonzero : digits.getLast? ≠ some 48#u8) :
    (nonzeroPositions base digits).getLast? = some (base + digits.length - 1) := by
  have last : digits.getLast present ≠ 48#u8 := by
    intro same
    exact nonzero (by rw [List.getLast?_eq_some_getLast present, same])
  conv_lhs => rw [← List.dropLast_concat_getLast present, nonzero_positions_append]
  simp [nonzeroPositions, last, Nat.add_sub_assoc (List.length_pos_iff.mpr present)]

structure CanonicalMantissaReady (source : Slice U8) (start : Usize) (fraction : List U8)
    (mantissa : lex.Mantissa) : Prop where
  scanned : MantissaScanResult source start (.Ok mantissa)
  first_eq : mantissa.first = start
  point_eq : mantissa.point.val = start.val + 1
  last_eq : mantissa.last.val + 1 = mantissa.end.val
  end_eq : mantissa.end.val = start.val + 1 + (if fraction.isEmpty then 0 else fraction.length + 1)

/-- A nonzero canonical mantissa consumes one integer digit and the
optional fraction. The translated scanner records exactly their positions. -/
theorem scan_canonical_mantissa_ready (source : Slice U8) (start : Usize)
    (digit : U8) (fraction tail : List U8)
    (suffix : source.val.drop start.val = digit :: ((if fraction.isEmpty then [] else 46#u8 :: fraction) ++ tail))
    (leading : decimalOctet digit = true) (nonzero : digit ≠ 48#u8)
    (decimal : ∀ byte ∈ fraction, decimalOctet byte = true)
    (lastNonzero : fraction.getLast? ≠ some 48#u8)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (notPoint : tail.head? ≠ some 46#u8) :
    WP.spec (lex.scan_mantissa source start) (fun result =>
      ∃ mantissa, result = .Ok mantissa ∧ CanonicalMantissaReady source start fraction mantissa) := by
  have head := source_drop_head suffix
  have afterHead : source.val.drop (start.val + 1) = (if fraction.isEmpty then [] else 46#u8 :: fraction) ++ tail := by
    simpa only [List.drop_drop, List.drop_one, List.tail_cons] using congrArg (List.drop 1) suffix
  have notZero : source.val[start.val]? ≠ some 48#u8 := by
    intro same
    rw [head] at same
    exact nonzero (Option.some.inj same)
  have decimalPoint : decimalOctet 46#u8 = false := by decide
  have whole : integerDigits source start.val = [digit] := by
    rw [integerDigits, ite_eq_right notZero, exponentDigits, suffix, List.takeWhile_cons,
      ite_eq_left leading]
    cases fraction with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
      rw [show tail.takeWhile decimalOctet = [] by simpa only [List.nil_append] using take_decimal_run [] tail (by simp) stopped]
    | cons byte rest => simp [decimalPoint]
  have fractionScan : fractionDigits source (start.val + 1) = some fraction := by
    cases fraction with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append] at afterHead
      have read : (source.val[start.val + 1]?) ≠ some 46#u8 := by
        rw [← List.head?_drop, afterHead]
        exact notPoint
      rw [fractionDigits, ite_eq_right read]
    | cons byte rest =>
      have read : source.val.drop (start.val + 1) = 46#u8 :: ((byte :: rest) ++ tail) := by simpa using afterHead
      have point := source_drop_head read
      have afterPoint : source.val.drop (start.val + 1 + 1) = (byte :: rest) ++ tail := by
        simpa only [List.drop_drop, List.drop_one, List.tail_cons] using congrArg (List.drop 1) read
      have digits : exponentDigits source (start.val + 1 + 1) = byte :: rest := by
        rw [exponentDigits, afterPoint, take_decimal_run _ _ decimal stopped]
      rw [fractionDigits, ite_eq_left point, digits]
  apply WP.spec_mono (scan_mantissa_spec source start)
  intro result checked
  cases result with
  | Err error =>
    have rejection : integerDigits source start.val = [] ∨
        fractionDigits source (start.val + (integerDigits source start.val).length) = none := checked.2
    rw [whole, show [digit].length = 1 from rfl, fractionScan] at rejection
    simp at rejection
  | Ok mantissa =>
    have scanned := checked
    have parsedRead := checked.fractionRead
    have point := checked.pointEq
    have ending := checked.endEq
    have positions := checked.offsets
    have parsedEq : scannedFraction source start = fraction := by
      rw [whole, show [digit].length = 1 from rfl, fractionScan] at parsedRead
      exact (Option.some.inj parsedRead).symm
    rw [parsedEq] at ending positions
    rw [whole] at point ending positions
    change mantissa.point.val = start.val + 1 at point
    change mantissa.end.val = start.val + 1 + (if fraction.isEmpty then 0 else fraction.length + 1) at ending
    change MantissaOffsets mantissa
      ((nonzeroPositions start.val [digit] ++ nonzeroPositions (start.val + 1 + 1) fraction).head?.getD Usize.max)
      ((nonzeroPositions start.val [digit] ++ nonzeroPositions (start.val + 1 + 1) fraction).getLast?.getD start.val)
      at positions
    simp only [nonzeroPositions, nonzero, ↓reduceIte, List.singleton_append, List.head?_cons,
      Option.getD_some, List.getLast?_cons] at positions
    refine ⟨mantissa, rfl, {
      scanned := scanned
      first_eq := UScalar.eq_of_val_eq positions.1
      point_eq := point
      last_eq := ?_
      end_eq := ending
    }⟩
    have last := positions.2
    cases fraction with
    | nil =>
      simp [nonzeroPositions] at last ending
      omega
    | cons byte rest =>
      have offset := nonzero_last_offset (start.val + 1 + 1) (byte :: rest) (by simp) lastNonzero
      rw [offset] at last
      simp only [Option.getD_some] at last
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ending
      omega

end JsonProtoSpec
