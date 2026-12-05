module

public import JsonProofs.Lemmas.EncoderNumber
public import JsonProofs.Lemmas.NumberBridge
public import JsonProofs.Lemmas.Render
import all JsonProofs.Lemmas.EncoderExponent
import all JsonProofs.Lemmas.Render

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

private theorem fold_decimal_positive (digits : List U8) (initial : Nat) (positive : 0 < initial) :
    0 < digits.foldl (fun value (digit : U8) => 10 * value + (digit.val - 48)) initial := by
  induction digits generalizing initial with
  | nil => exact positive
  | cons digit rest ih =>
    apply ih
    change 0 < 10 * initial + (digit.val - 48)
    omega

private theorem coefficient_digits (first : U8) (rest : List U8)
    (firstBound : 48 < first.val ∧ first.val ≤ 57)
    (tailBounds : ∀ byte ∈ rest, 48 ≤ byte.val ∧ byte.val ≤ 57) :
    Nat.toDigits 10 (decimalDigits (first :: rest)) =
      (first :: rest).map (fun byte => (byte.val - 48).digitChar) := by
  induction rest using List.reverseRecOn with
  | nil =>
    rw [decimalDigits]
    simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add, List.map_cons, List.map_nil]
    exact Nat.toDigits_of_lt_base (by omega)
  | append_singleton rest byte ih =>
    have bounds := tailBounds byte (by simp)
    have restBounds : ∀ byte ∈ rest, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
      intro item belongs
      exact tailBounds item (List.mem_append_left _ belongs)
    have positive : 0 < decimalDigits (first :: rest) := by
      have initial : 0 < first.val - 48 := by omega
      simpa [decimalDigits] using fold_decimal_positive rest _ initial
    have lastDigit : byte.val - 48 < 10 := by omega
    have coefficient : decimalDigits (first :: (rest ++ [byte])) =
        10 * decimalDigits (first :: rest) + (byte.val - 48) := by
      simp [decimalDigits, List.foldl_append]
    rw [coefficient, ← Nat.toDigits_append_toDigits (by decide) positive lastDigit,
      ih restBounds, Nat.toDigits_of_lt_base lastDigit]
    simp [List.map_append]

private theorem decimal_char (byte : U8) (bounds : 48 ≤ byte.val ∧ byte.val ≤ 57) :
    String.utf8EncodeChar (byte.val - 48).digitChar = [UInt8.ofNat byte.val] := by
  rw [ascii_digit _ (by omega), show 48 + (byte.val - 48) = byte.val by omega]

private theorem decimal_chars (digits : List U8)
    (bounds : ∀ byte ∈ digits, 48 ≤ byte.val ∧ byte.val ≤ 57) :
    (digits.map (fun byte => (byte.val - 48).digitChar)).flatMap String.utf8EncodeChar =
      digits.map (fun byte => UInt8.ofNat byte.val) := by
  induction digits with
  | nil => rfl
  | cons byte rest ih =>
    have bounded := bounds byte (by simp)
    simp [decimal_char byte bounded, ih (fun item member => bounds item (by simp [member]))]

private theorem nonzero_render (sign : lex.Sign) (first : U8) (rest : List U8) (exponent : Int)
    (firstBound : 48 < first.val ∧ first.val ≤ 57)
    (tailBounds : ∀ byte ∈ rest, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (lower : -1000 < exponent) (upper : exponent < 1000) :
    (nonzeroNumberBytes sign first rest exponent).map (fun byte => UInt8.ofNat byte.val) =
      (renderDecimal (.nonzero (numberNegative sign) (decimalDigits (first :: rest))
        (exponent - (rest.length : Int)))).flatMap String.utf8EncodeChar := by
  have coefficient := coefficient_digits first rest firstBound tailBounds
  have digits := decimal_chars rest tailBounds
  have firstChar := decimal_char first ⟨by omega, firstBound.2⟩
  have ending := exponentBytes_chars exponent lower upper
  have fraction : (if (rest.map (fun byte => (byte.val - 48).digitChar)).isEmpty then []
      else '.' :: rest.map (fun byte => (byte.val - 48).digitChar)).flatMap String.utf8EncodeChar =
      (if rest.isEmpty then [] else 46#u8 :: rest).map (fun byte => UInt8.ofNat byte.val) := by
    cases rest with
    | nil => rfl
    | cons head tail =>
      change String.utf8EncodeChar '.' ++
        ((head :: tail).map (fun byte => (byte.val - 48).digitChar)).flatMap String.utf8EncodeChar = _
      rw [digits]
      rfl
  have signs : (if numberNegative sign then ['-'] else []).flatMap String.utf8EncodeChar =
      (match sign with | .Positive => [] | .Negative => [45#u8]).map
        (fun (byte : U8) => UInt8.ofNat byte.val) := by cases sign <;> rfl
  simp only [renderDecimal]
  rw [coefficient]
  simp only [nonzeroNumberBytes, List.map_cons, List.map_nil, List.length_map, sub_add_cancel,
    List.flatMap_append, List.flatMap_cons, firstChar, fraction, signs, ← ending, List.map_append,
    List.append_assoc]
  rfl

structure ScannedDecimalEmission (source : Slice U8) (number : lex.Number)
    (decimal : Decimal) (payload : List U8) : Prop where
  interoperable : decimal.interoperable = true
  emits : Emits (lex.emit_number number source) payload
  rendered : payload.map (fun byte => UInt8.ofNat byte.val) =
    (renderDecimal decimal).flatMap String.utf8EncodeChar

/-- A successful translated number scan can be emitted in the independent
serializer's exact decimal spelling while preserving the caller's output
outside the returned payload. -/
theorem emit_scanned_decimal {source : Slice U8} {start : Usize} {number : lex.Number}
    (scanned : lex.scan_number source start = ok (.Ok number)) :
    ∃ decimal payload, ScannedDecimalEmission source number decimal payload := by
  have meaning := scan_number_decimal scanned
  cases magnitude : number.magnitude
  · rw [magnitude] at meaning
    exact ⟨.zero, [48#u8], {
      interoperable := meaning.2
      emits := emit_zero number source magnitude
      rendered := rfl
    }⟩
  · rw [magnitude] at meaning
    obtain ⟨meaning⟩ := meaning
    have run := meaning.run
    have firstNotPoint := meaning.firstNotPoint
    have lastNotPoint := meaning.lastNotPoint
    have lower := meaning.lower
    have upper := meaning.upper
    have normalized := meaning.normalized
    have interoperable := meaning.interoperable
    cases hDigits : meaning.digits with
    | nil =>
      rw [hDigits] at normalized
      obtain ⟨digit, missing, _⟩ := normalized.first
      simp at missing
    | cons first rest =>
      rw [hDigits] at run normalized interoperable
      have firstBound : 48 < first.val ∧ first.val ≤ 57 := by
        obtain ⟨digit, same, positive⟩ := normalized.first
        simp at same
        subst digit
        exact ⟨positive, (normalized.decimal first (by simp)).2⟩
      have tailBounds : ∀ byte ∈ rest, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
        intro byte member
        exact normalized.decimal byte (List.mem_cons_of_mem _ member)
      exact ⟨.nonzero (numberNegative number.sign) (decimalDigits (first :: rest))
          (number.exponent.val - (rest.length : Int)),
        nonzeroNumberBytes number.sign first rest number.exponent.val, {
          interoperable := by simpa using interoperable
          emits := emit_nonzero_number number source magnitude firstNotPoint (Ne.symm lastNotPoint)
            run (by omega) (by omega)
          rendered := nonzero_render number.sign first rest number.exponent.val firstBound tailBounds
            (by omega) (by omega)
        }⟩

end JsonProtoSpec.Runtime
