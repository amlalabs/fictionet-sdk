module

public import JsonProofs.Lemmas.EncoderString
public import JsonProofs.Lemmas.EncoderUtf8
public import JsonProofs.Lemmas.EscapeProgress
public import JsonProofs.Lemmas.Render
import all JsonProofs.Lemmas.Render

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

private theorem decode_scalar_bound {input : Slice U8} {position next : Usize} {scalar : U32}
    (decoded : lex.decode_scalar input position = ok (.Ok (next, scalar))) :
    scalar.val < 0x110000 := by
  obtain ⟨spelling, read⟩ := decode_scalar_to_scalar_at decoded
  have checked := scalar_at_progress input position
  rw [read, WP.spec_ok] at checked
  obtain ⟨checked⟩ := checked
  have valid := checked.interoperable.1
  rcases valid with h | ⟨_, h⟩ <;> omega

/-- The translated string writer retains each raw source octet and emits the
canonical spelling of each successfully decoded escape. -/
theorem canonical_string_emission (input : Slice U8) (span : Span)
    {position endQuote payload} (start : span.start + 1#usize = ok position)
    (ending : span.end - 1#usize = ok endQuote)
    (body : StringEmissionBody input (fun scalar => escapedBytes scalar.val) endQuote position payload) :
    Emits (encode.string input span) (34#u8 :: payload) :=
  string_emission input _ span (fun _ _ scalar decoded =>
    escaped_emission scalar (decode_scalar_bound decoded)) start ending body

private theorem ascii_encoding (code : Nat) (ascii : code < 128) :
    String.utf8EncodeChar (Char.ofNat code) = [UInt8.ofNat code] := by
  have valid : code.isValidChar := Or.inl (by omega)
  have character : (Char.ofNat code).val.toNat = code := by
    rw [Char.ofNat, dite_eq_left valid]
    rfl
  simp [String.utf8EncodeChar, character, Nat.le_of_lt_succ ascii]

private theorem hex_encoding (digit : Nat) (bound : digit < 16) :
    String.utf8EncodeChar (hexDigit digit) =
      [UInt8.ofNat (if digit < 10 then 48 + digit else 87 + digit)] := by
  unfold hexDigit
  by_cases small : digit < 10
  · simp only [small, ite_true]
    exact ascii_encoding (48 + digit) (by omega)
  · simp only [small, ite_false]
    have value : 97 + digit - 10 = 87 + digit := by omega
    change String.utf8EncodeChar (Char.ofNat (97 + digit - 10)) = _
    rw [value, ascii_encoding _ (by omega)]

private theorem escapedBytes_chars (scalar : Char) :
    (escapedBytes scalar.toNat).map (fun byte => UInt8.ofNat byte.val) =
      (escapeScalar scalar).flatMap String.utf8EncodeChar := by
  unfold escapeScalar
  split
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 =>
    rename_i code exactCode
    rw [exactCode]
    rfl
  case h_8 =>
    have ordinary : shortEscapeByte scalar.toNat = none := by
      unfold shortEscapeByte
      split <;> simp_all
    unfold escapedBytes
    rw [ordinary]
    by_cases control : scalar.toNat < 32
    · rw [ite_eq_left control, ite_eq_left control]
      have values := congrArg (List.map UInt8.ofNat) (controlEscapeBytes_values scalar.toNat control)
      have high : scalar.toNat / 16 < 10 := by omega
      simpa [List.map_map, Function.comp_def, hex_encoding (scalar.toNat / 16) (by omega),
        hex_encoding (scalar.toNat % 16) (by omega), high,
        show String.utf8EncodeChar '\\' = [92] from rfl,
        show String.utf8EncodeChar 'u' = [117] from rfl,
        show String.utf8EncodeChar '0' = [48] from rfl] using values
    · simp only [control, ite_false, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact utf8Bytes_agrees scalar

/-- Canonical scalar emission agrees with the independent serializer's
character escapes followed by standard UTF-8 encoding. -/
theorem escapedBytes_agrees (scalars : List Char) :
    ([34#u8] ++ scalars.flatMap (fun scalar => escapedBytes scalar.toNat) ++ [34#u8]).map
        (fun byte => UInt8.ofNat byte.val) =
      (renderString scalars).flatMap String.utf8EncodeChar := by
  have payload : (scalars.flatMap (fun scalar => escapedBytes scalar.toNat)).map
        (fun byte => UInt8.ofNat byte.val) =
      (scalars.flatMap escapeScalar).flatMap String.utf8EncodeChar := by
    induction scalars with
    | nil => rfl
    | cons scalar rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.flatMap_append, escapedBytes_chars, ih]
  simp [renderString, List.flatMap_append, payload, String.utf8EncodeChar]

end JsonProtoSpec.Runtime
