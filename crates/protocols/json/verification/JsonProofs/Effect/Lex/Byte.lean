module

public import FictionetProtoJson.Groups.lex_byte
public import FictionetProtoJson.Groups.lex_is_digit
public import FictionetProtoJson.Groups.lex_is_surrogate
public import FictionetProtoJson.Groups.lex_utf8_width
public import FictionetProtoJson.Groups.lex_plain_string_byte
public import FictionetProtoJson.Groups.lex_BINARY64_MIN_DIGITS
public import FictionetProtoJson.Groups.lex_BINARY64_MAX_DIGITS
public import FictionetProtoJson.Groups.lex_validate_scalar
import all FictionetProtoJson.Groups.lex_BINARY64_MAX_DIGITS
import all FictionetProtoJson.Groups.lex_BINARY64_MIN_DIGITS
import all FictionetProtoJson.Groups.lex_byte
import all FictionetProtoJson.Groups.lex_is_digit
import all FictionetProtoJson.Groups.lex_is_surrogate
import all FictionetProtoJson.Groups.lex_plain_string_byte
import all FictionetProtoJson.Groups.lex_utf8_width
import all FictionetProtoJson.Groups.lex_validate_scalar

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_json

namespace JsonProtoSpec

/-- A successful byte read returns the octet at the requested in-bounds index. -/
theorem lexerByteInBounds (bytes : Slice U8) (position : Usize)
    (h : position.val < bytes.val.length) :
    lex.byte bytes position = .ok (.Ok bytes.val[position.val]) := by
  have hlt : position < Slice.len bytes :=
    (UScalar.lt_equiv _ _).mpr (by simpa [Slice.len_val] using h)
  have hge : ¬ position ≥ Slice.len bytes := (not_le_of_gt hlt)
  simp [lex.byte, hge, Slice.index_usize, List.getElem?_eq_getElem h]

/-- An index outside the source yields the lexer syntax error. -/
theorem lexerByteOutOfBounds (bytes : Slice U8) (position : Usize)
    (h : bytes.val.length ≤ position.val) :
    lex.byte bytes position = .ok (.Err Error.Syntax) := by
  have hge : position ≥ Slice.len bytes :=
    (UScalar.le_equiv _ _).mpr (by simpa [Slice.len_val] using h)
  simp [lex.byte, hge]

/-- Interpret a translated boundary array as decimal octets. -/
def decimalDigits (bytes : List U8) : Nat :=
  bytes.foldl (fun value digit => 10 * value + (digit.val - 48)) 0

/-- The translated lower boundary uses the decimal coefficient of
the smallest positive binary64 subnormal, with scale −1074. -/
theorem lexerBinary64MinDigits :
    decimalDigits lex.BINARY64_MIN_DIGITS.val = 5 ^ 1074 := by
  unfold lex.BINARY64_MIN_DIGITS
  decide +kernel

/-- The translated upper boundary is the integer value of the largest
finite binary64 number. -/
theorem lexerBinary64MaxDigits :
    decimalDigits lex.BINARY64_MAX_DIGITS.val = (2 ^ 53 - 1) * 2 ^ 971 := by
  unfold lex.BINARY64_MAX_DIGITS
  decide +kernel

theorem lexerDecimalDigit (byte : U8) :
    lex.is_digit byte = .ok (decide (48 ≤ byte.val ∧ byte.val ≤ 57)) := by
  simp [lex.is_digit, UScalar.le_equiv]

/-- The surrogate check recognizes the UTF-16 surrogate code point range. -/
theorem lexer_is_surrogate_spec (scalar : U32) :
    lex.is_surrogate scalar = .ok (decide (0xd800 ≤ scalar.val ∧ scalar.val ≤ 0xdfff)) := by
  simp [lex.is_surrogate, UScalar.le_equiv]

/-- The scalar check enforces the Unicode range, surrogate exclusion, and both
forms of Unicode noncharacter. -/
theorem lexerScalarAccepted (scalar : U32) :
    lex.validate_scalar scalar = .ok (.Ok ()) ↔
      scalar.val ≤ 0x10ffff ∧
      ¬ (0xd800 ≤ scalar.val ∧ scalar.val ≤ 0xdfff) ∧
      ¬ (0xfdd0 ≤ scalar.val ∧ scalar.val ≤ 0xfdef) ∧
      scalar.val % 0x10000 < 0xfffe := by
  simp [lex.validate_scalar, lex.is_surrogate, UScalar.le_equiv, UScalar.lt_equiv, lift]
  split <;> simp_all
  rw [show (65535 : Nat) = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  split <;> simp_all
  split <;> simp_all

theorem lexer_validate_scalar_returns (scalar : U32) :
    WP.spec (lex.validate_scalar scalar) (fun _ => True) := by
  simp [lex.validate_scalar, lex.is_surrogate, lift]
  repeat' split
  all_goals simp

/-- Interoperable Unicode code points exclude surrogate code units and
Unicode noncharacters. -/
def InteroperableCode (scalar : U32) : Prop :=
  Char.isValidCharNat scalar.val ∧
    ¬ (0xfdd0 ≤ scalar.val ∧ scalar.val ≤ 0xfdef) ∧ scalar.val % 0x10000 < 0xfffe

/-- A Lean `Char` excluding Unicode noncharacters. -/
def NoncharacterFree (scalar : Char) : Prop :=
  let code := scalar.toNat
  ¬ (0xfdd0 ≤ code ∧ code ≤ 0xfdef) ∧ code % 0x10000 < 0xfffe

theorem lexer_validate_scalar_spec (scalar : U32) :
    WP.spec (lex.validate_scalar scalar) (fun result =>
      match result with
      | .Ok _ => InteroperableCode scalar
      | .Err _ => True) := by
  have total := lexer_validate_scalar_returns scalar
  cases outcome : lex.validate_scalar scalar with
  | div => simp [outcome] at total
  | vis _ _ => simp [outcome] at total
  | ret result =>
    rw [WP.spec_ok]
    cases result with
    | Err _ => trivial
    | Ok checked =>
      cases checked
      obtain ⟨range, surrogate, noncharacter, planeEnd⟩ := (lexerScalarAccepted scalar).mp outcome
      exact ⟨by simp only [Char.isValidCharNat]; omega, noncharacter, planeEnd⟩

/-- Build a Lean character from a validated interoperable code point. -/
def codeCharacter (scalar : U32) (valid : InteroperableCode scalar) : Char :=
  ⟨UInt32.ofNatLT scalar.val (Char.isValidUInt32 scalar.val valid.1),
    Char.isValidChar_of_isValidCharNat scalar.val valid.1⟩

theorem codeCharacter_toNat (scalar : U32) (valid : InteroperableCode scalar) :
    (codeCharacter scalar valid).toNat = scalar.val := by
  simp [codeCharacter, Char.toNat]

/-- Exact UTF-8 width returned by the translated lexer for any scalar. -/
theorem lexer_utf8_width_eval (scalar : U32) :
    lex.utf8_width scalar = .ok (
      if scalar.val ≤ 127 then 1#usize
      else if scalar.val ≤ 2047 then 2#usize
      else if scalar.val ≤ 65535 then 3#usize
      else 4#usize) := by
  unfold lex.utf8_width
  have c0 : 0#u32 ≤ scalar := by scalar_tac
  by_cases h1 : scalar.val ≤ 127
  · have c1 : scalar ≤ 127#u32 := by scalar_tac
    simp [c0, c1, h1]
  · have c1 : ¬ scalar ≤ 127#u32 := by scalar_tac
    have g1 : 128#u32 ≤ scalar := by scalar_tac
    by_cases h2 : scalar.val ≤ 2047
    · have c2 : scalar ≤ 2047#u32 := by scalar_tac
      simp [c0, c1, g1, c2, h1, h2]
    · have c2 : ¬ scalar ≤ 2047#u32 := by scalar_tac
      have g2 : 2048#u32 ≤ scalar := by scalar_tac
      by_cases h3 : scalar.val ≤ 65535
      · have c3 : scalar ≤ 65535#u32 := by scalar_tac
        simp [c0, c1, g1, c2, g2, c3, h1, h2, h3]
      · have c3 : ¬ scalar ≤ 65535#u32 := by scalar_tac
        simp [c0, c1, g1, c2, g2, c3, h1, h2, h3]

theorem lexer_utf8_width_ascii (scalar : U32) (ascii : scalar.val ≤ 127) :
    lex.utf8_width scalar = .ok 1#usize := by
  rw [lexer_utf8_width_eval, ite_eq_left ascii]

/-- For a Unicode scalar the translated UTF-8 width is the width of its encoding. -/
theorem lexerUtf8Width (scalar : U32) (value : Char)
    (h : scalar.val = value.toNat) :
    ∃ width, lex.utf8_width scalar = .ok width ∧ width.val = value.utf8Size := by
  have hv : scalar.val = value.val.toNat := h
  rw [lexer_utf8_width_eval]
  simp only [hv, Char.utf8Size, UInt32.le_iff_toNat_le]
  repeat' (split <;> try simp_all)

theorem lexer_width_positive (scalar : U32) :
    WP.spec (lex.utf8_width scalar) (fun width => 0 < width.val ∧ width.val ≤ 4) := by
  rw [lexer_utf8_width_eval, WP.spec_ok]
  repeat' split
  all_goals decide

/-- An unescaped ASCII byte of a JSON string body. -/
def PlainStringByte (byte : U8) : Prop :=
  32 ≤ byte.val ∧ byte.val ≤ 127 ∧ byte ≠ 34#u8 ∧ byte ≠ 92#u8

instance (byte : U8) : Decidable (PlainStringByte byte) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The translated byte predicate recognizes exactly the plain ASCII cases. -/
theorem plain_string_byte_spec (byte : U8) :
    lex.plain_string_byte byte = ok (decide (PlainStringByte byte)) := by
  unfold lex.plain_string_byte PlainStringByte
  by_cases lo : 32 ≤ byte.val
  · by_cases hi : byte.val ≤ 127
    · by_cases quote : byte = 34#u8 <;> by_cases slash : byte = 92#u8 <;>
        simp [UScalar.le_equiv, lo, hi, quote, slash]
    · simp [UScalar.le_equiv, lo, hi]
  · simp [UScalar.le_equiv, lo]

theorem lexerBinary64MinDigits_decimal :
    ∀ digit ∈ lex.BINARY64_MIN_DIGITS.val, 48 ≤ digit.val ∧ digit.val ≤ 57 := by
  have h : lex.BINARY64_MIN_DIGITS.val.all (fun b => decide (48 ≤ b.val ∧ b.val ≤ 57)) = true := by
    decide +kernel
  intro digit member
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h digit member

theorem lexerBinary64MinDigits_head :
    ∃ digit, lex.BINARY64_MIN_DIGITS.val.head? = some digit ∧ 48 < digit.val := by
  have h : 48 < (lex.BINARY64_MIN_DIGITS.val.head?.getD 0#u8).val := by decide +kernel
  cases head : lex.BINARY64_MIN_DIGITS.val.head? with
  | none => simp [head, show (0#u8).val = 0 from rfl] at h
  | some digit => exact ⟨digit, rfl, by simpa [head] using h⟩

theorem lexerBinary64MinDigits_last :
    ∀ digit, lex.BINARY64_MIN_DIGITS.val.getLast? = some digit → 48 < digit.val := by
  have h : 48 < (lex.BINARY64_MIN_DIGITS.val.getLast?.getD 0#u8).val := by decide +kernel
  intro digit ending
  simpa [ending] using h

theorem lexerBinary64MaxDigits_decimal :
    ∀ digit ∈ lex.BINARY64_MAX_DIGITS.val, 48 ≤ digit.val ∧ digit.val ≤ 57 := by
  have h : lex.BINARY64_MAX_DIGITS.val.all (fun b => decide (48 ≤ b.val ∧ b.val ≤ 57)) = true := by
    decide +kernel
  intro digit member
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h digit member

theorem lexerBinary64MaxDigits_head :
    ∃ digit, lex.BINARY64_MAX_DIGITS.val.head? = some digit ∧ 48 < digit.val := by
  have h : 48 < (lex.BINARY64_MAX_DIGITS.val.head?.getD 0#u8).val := by decide +kernel
  cases head : lex.BINARY64_MAX_DIGITS.val.head? with
  | none => simp [head, show (0#u8).val = 0 from rfl] at h
  | some digit => exact ⟨digit, rfl, by simpa [head] using h⟩

theorem lexerBinary64MaxDigits_last :
    ∀ digit, lex.BINARY64_MAX_DIGITS.val.getLast? = some digit → 48 < digit.val := by
  have h : 48 < (lex.BINARY64_MAX_DIGITS.val.getLast?.getD 0#u8).val := by decide +kernel
  intro digit ending
  simpa [ending] using h

theorem lexerBinary64MaxDigits_first_eq :
    ∃ second tail, lex.BINARY64_MAX_DIGITS.val = 49#u8 :: second :: tail := by
  have h0 : lex.BINARY64_MAX_DIGITS.val[0]? = some 49#u8 := by decide +kernel
  have hlen : 2 ≤ lex.BINARY64_MAX_DIGITS.val.length := by decide +kernel
  cases hl : lex.BINARY64_MAX_DIGITS.val with
  | nil => simp [hl] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hl] at hlen
    | cons b tail =>
      simp [hl] at h0
      exact ⟨b, tail, by rw [h0]⟩

end JsonProtoSpec
