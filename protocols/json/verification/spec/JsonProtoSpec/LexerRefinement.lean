module

public import JsonProtoSpec.Interface
import all JsonProtoSpec.Interface
public import FictionetProtoJson.Groups.lex_byte
public import FictionetProtoJson.Groups.lex_is_digit
public import FictionetProtoJson.Groups.lex_is_surrogate
public import FictionetProtoJson.Groups.lex_utf8_width
public import FictionetProtoJson.Groups.lex_BINARY64_MIN_DIGITS
public import FictionetProtoJson.Groups.lex_accumulate_exponent
public import FictionetProtoJson.Groups.lex_scan_string_loop

@[expose] public section

open Aeneas Aeneas.Std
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

theorem lexerDecimalDigit (byte : U8) :
    lex.is_digit byte = .ok (decide (48 ≤ byte.val ∧ byte.val ≤ 57)) := by
  simp [lex.is_digit, UScalar.le_equiv]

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

/-- On a scalar already represented as a Lean character, the Rust check
accepts exactly the interoperable characters in the I-JSON profile. -/
theorem lexerScalarInteroperable (scalar : U32) (value : Char) (h : scalar.val = value.toNat) :
    lex.validate_scalar scalar = .ok (.Ok ()) ↔ interoperableScalar value := by
  have valid : value.toNat.isValidChar := value.valid
  rw [lexerScalarAccepted, h, interoperableScalar, Rfc.InteroperableScalar]
  have range : value.toNat ≤ 0x10ffff := by
    rcases valid with hsmall | ⟨_, hlarge⟩ <;> omega
  have noSurrogate : ¬ (0xd800 ≤ value.toNat ∧ value.toNat ≤ 0xdfff) := by
    rcases valid with hsmall | ⟨hlarge, _⟩ <;> omega
  simp [range, noSurrogate]

/-- For a Unicode scalar the translated UTF-8 width is the width of its encoding. -/
theorem lexerUtf8Width (scalar : U32) (value : Char)
    (h : scalar.val = value.toNat) :
    ∃ width, lex.utf8_width scalar = .ok width ∧ width.val = value.utf8Size := by
  have hv : scalar.val = value.val.toNat := h
  simp only [lex.utf8_width, UScalar.le_equiv, hv, Char.utf8Size, UInt32.le_iff_toNat_le]
  simp
  repeat' (split <;> try simp_all)
  all_goals omega

/-- A normalized exponent beyond the binary64 magnitude envelope is refused
without inspecting the significand. -/
theorem lexerExponentOutOfRange (bytes : Slice U8) (mantissa : lex.Mantissa) (exponent : I128)
    (h : exponent.val < -324 ∨ 308 < exponent.val) :
    lex.check_range bytes mantissa exponent = .ok (.Err Error.NumberRange) := by
  simp [lex.check_range, IScalar.lt_equiv, h]

/-- A normalized exponent strictly between the boundary exponents suffices
for magnitude acceptance regardless of the significand. -/
theorem lexerExponentInRange (bytes : Slice U8) (mantissa : lex.Mantissa) (exponent : I128)
    (lower : -324 < exponent.val) (upper : exponent.val < 308) :
    lex.check_range bytes mantissa exponent = .ok (.Ok ()) := by
  have hmin : exponent ≠ (-324)#i128 := by
    intro he
    have hv := congrArg IScalar.val he
    simp at hv
    omega
  have hmax : exponent ≠ 308#i128 := by
    intro he
    have hv := congrArg IScalar.val he
    simp at hv
    omega
  simp [lex.check_range, IScalar.lt_equiv, hmin, hmax, not_lt_of_ge (le_of_lt lower),
    not_lt_of_ge (le_of_lt upper)]

/-- The accumulator step agrees with mathematical decimal arithmetic under
the lexer cap: at most the size of a Rust slice plus 400. -/
theorem lexerExponentDigit (value : I128) (digit : U8)
    (nonnegative : 0 ≤ value.val) (cap : value.val < (2 : Int) ^ 64 + 400)
    (low : 48 ≤ digit.val) (_high : digit.val ≤ 57) :
    WP.spec (lex.accumulate_exponent value digit)
      (fun next => next.val = 10 * value.val + ((digit.val : Int) - 48)) := by
  unfold lex.accumulate_exponent
  apply WP.spec_bind (I128.mul_spec (x := value) (y := 10#i128) (by scalar_tac) (by scalar_tac))
  intro scaled hScaled
  apply WP.spec_bind (U8.sub_spec (x := digit) (y := 48#u8) (by scalar_tac))
  intro reduced hReduced
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 reduced (by scalar_tac))
  intro widened hWidened
  apply WP.spec_mono (I128.add_spec (x := scaled) (y := widened)
    (by scalar_tac) (by scalar_tac))
  intro next hNext
  rw [hNext, hScaled, hWidened, hReduced.1]
  simp only [show (10#i128).val = 10 from rfl, show (48#u8).val = 48 from rfl]
  rw [Int.ofNat_sub low]
  omega

/-- At a closing quote the scanner ends exactly one byte later, within the
source, and reports the spelling accumulated over the string contents. -/
theorem lexerStringClosingQuote (bytes : Slice U8) (position limit decoded : Usize)
    (canonical : Bool) (inBounds : position.val < bytes.length)
    (quote : bytes.val[position.val] = 34#u8) :
    WP.spec (lex.scan_string_loop bytes limit position decoded canonical)
      (fun outcome =>
        ∃ ending, outcome = .Ok (ending, if canonical then .Canonical else .Alternate) ∧
          ending.val = position.val + 1 ∧ ending.val ≤ bytes.length) := by
  rw [lex.scan_string_loop, lexerByteInBounds bytes position inBounds, quote]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte]
  have bound := bytes.length_ineq
  apply WP.spec_bind (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
  intro ending hEnding
  cases canonical <;> simp only [lex.as_spelling, Bool.false_eq_true, ↓reduceIte,
    bind_ok, WP.spec_ok] <;>
    exact ⟨ending, rfl, by scalar_tac, by scalar_tac⟩

/-- Reaching the end of the source inside a string is a syntax error. -/
theorem lexerStringMissingClosingQuote (bytes : Slice U8) (position limit decoded : Usize)
    (canonical : Bool) (atEnd : bytes.length ≤ position.val) :
    lex.scan_string_loop bytes limit position decoded canonical = .ok (.Err Error.Syntax) := by
  rw [lex.scan_string_loop, lexerByteOutOfBounds bytes position atEnd]
  simp [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end JsonProtoSpec
