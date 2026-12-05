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

private def shortEscapeByte : Nat → Option U8
  | 8 => some 98#u8
  | 9 => some 116#u8
  | 10 => some 110#u8
  | 12 => some 102#u8
  | 13 => some 114#u8
  | 34 => some 34#u8
  | 92 => some 92#u8
  | _ => none

/-- Canonical encoding of one string scalar, without enclosing quotation marks. -/
def escapedBytes (scalar : Nat) : List U8 :=
  match shortEscapeByte scalar with
  | some byte => [92#u8, byte]
  | none => if scalar < 32 then controlEscapeBytes scalar else utf8Bytes scalar

/-- A scalar permitted literally in a string renders as its UTF-8 bytes. -/
theorem escapedBytes_of_literal (scalar : Nat) (lower : 32 ≤ scalar)
    (notQuote : scalar ≠ 34) (notSlash : scalar ≠ 92) : escapedBytes scalar = utf8Bytes scalar := by
  have ordinary : shortEscapeByte scalar = none := by
    unfold shortEscapeByte
    split <;> first | rfl | omega
  simp [escapedBytes, ordinary, Nat.not_lt_of_ge lower]

theorem escaped_emission (scalar : U32) (bound : scalar.val < 0x110000) :
    Emits (encode.escaped scalar) (escapedBytes scalar.val) := by
  by_cases short : ∃ byte, (scalar, byte) ∈ [(8#u32, 98#u8), (9#u32, 116#u8),
      (10#u32, 110#u8), (12#u32, 102#u8), (13#u32, 114#u8), (34#u32, 34#u8), (92#u32, 92#u8)]
  · obtain ⟨byte, member⟩ := short
    have emitted := escaped_short_emission scalar byte member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact emitted
  have not8 : scalar ≠ 8#u32 := fun h => short ⟨98#u8, by simp [h]⟩
  have not9 : scalar ≠ 9#u32 := fun h => short ⟨116#u8, by simp [h]⟩
  have not10 : scalar ≠ 10#u32 := fun h => short ⟨110#u8, by simp [h]⟩
  have not12 : scalar ≠ 12#u32 := fun h => short ⟨102#u8, by simp [h]⟩
  have not13 : scalar ≠ 13#u32 := fun h => short ⟨114#u8, by simp [h]⟩
  have not34 : scalar ≠ 34#u32 := fun h => short ⟨34#u8, by simp [h]⟩
  have not92 : scalar ≠ 92#u32 := fun h => short ⟨92#u8, by simp [h]⟩
  have ordinary : shortEscapeByte scalar.val = none := by
    unfold shortEscapeByte
    split <;> try rfl
    all_goals exfalso
    all_goals first
      | exact not8 (UScalar.eq_of_val_eq (by assumption))
      | exact not9 (UScalar.eq_of_val_eq (by assumption))
      | exact not10 (UScalar.eq_of_val_eq (by assumption))
      | exact not12 (UScalar.eq_of_val_eq (by assumption))
      | exact not13 (UScalar.eq_of_val_eq (by assumption))
      | exact not34 (UScalar.eq_of_val_eq (by assumption))
      | exact not92 (UScalar.eq_of_val_eq (by assumption))
  intro writer limit room
  have nonnegative : 0#u32 ≤ scalar := by scalar_tac
  rw [encode.escaped, ite_eq_left nonnegative] <;> try assumption
  by_cases small : scalar.val < 32
  · have atMost : scalar ≤ 31#u32 := by scalar_tac
    rw [ite_eq_left atMost]
    simp only [escapedBytes, ordinary, small, ite_true] at limit room ⊢
    obtain ⟨next, call, bytes⟩ := control_escape_emission scalar small writer limit room
    exact ⟨next, by simp [call, writerRestore]; rfl, bytes⟩
  · have notControl : ¬ scalar ≤ 31#u32 := by scalar_tac
    rw [ite_eq_right notControl]
    simp only [escapedBytes, ordinary, small, ite_false] at limit room ⊢
    obtain ⟨next, call, bytes⟩ := utf8_emission scalar bound writer limit room
    exact ⟨next, by simp [call, writerRestore]; rfl, bytes⟩

private theorem decode_scalar_bound {input : Slice U8} {position next : Usize} {scalar : U32}
    (decoded : lex.decode_scalar input position = ok (.Ok (next, scalar))) :
    scalar.val < 0x110000 := by
  have checked := scalar_at_progress input position
  cases read : lex.scalar_at input position with
  | ret status =>
    cases status with
    | Ok parsed =>
      rcases parsed with ⟨ending, code, spelling⟩
      have step : lex.decode_scalar input position = ok (.Ok (ending, code)) := by
        simp [lex.decode_scalar, read, core.result.Result.Insts.CoreOpsTry.branch]
      have same := core.result.Result.Ok.inj (Result.ok_injective (decoded.symm.trans step))
      have equal : scalar = code := congrArg Prod.snd same
      subst scalar
      rw [read, WP.spec_ok] at checked
      have valid := checked.2.1.1
      rcases valid with h | ⟨_, h⟩ <;> omega
    | Err error =>
      simp [lex.decode_scalar, read, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
  | vis event continuation => simp [read] at checked
  | div => simp [read] at checked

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
