module

public import JsonProofs.Lemmas.StringScan
public import JsonProofs.Effect.Lex.Escape
public import JsonProtoSpec.Lexical
public import JsonProtoSpec.Rfc
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Rfc

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem generalHex_value (char : Char) :
    generalHex char =
      if 65 ≤ char.toNat ∧ char.toNat ≤ 70 then some (char.toNat - 65 + 10)
      else if 48 ≤ char.toNat ∧ char.toNat ≤ 57 then some (char.toNat - 48)
      else if 97 ≤ char.toNat ∧ char.toNat ≤ 102 then some (char.toNat - 97 + 10)
      else none := by
  simp only [generalHex, lowerHex, decimalDigit, digitValue, Char.le_def, UInt32.le_iff_toNat_le,
    Bool.and_eq_true, decide_eq_true_eq]
  rfl

private theorem generalHex_eq_hexDigitVal (char : Char) : generalHex char = hexDigitVal char :=
  generalHex_value char

private structure FourChars (chars : List Char) where
  a : Char
  b : Char
  c : Char
  d : Char
  eq : chars = [a, b, c, d]

private theorem list_len_four {chars : List Char} (length : chars.length = 4) :
    Nonempty (FourChars chars) := by
  cases chars with
  | nil => cases length
  | cons a chars =>
    cases chars with
    | nil => cases length
    | cons b chars =>
      cases chars with
      | nil => cases length
      | cons c chars =>
        cases chars with
        | nil => cases length
        | cons d chars =>
          have empty : chars = [] := List.length_eq_zero_iff.mp (by
            simp only [List.length_cons] at length
            omega)
          exact ⟨{ a := a, b := b, c := c, d := d, eq := by rw [empty] }⟩

private theorem hexFold_codeUnit {chars : List Char} (length : chars.length = 4) :
    hexFold 0 chars = (codeUnit chars).map Prod.fst := by
  obtain ⟨four⟩ := list_len_four length
  rw [four.eq]
  have ha := generalHex_eq_hexDigitVal four.a
  have hb := generalHex_eq_hexDigitVal four.b
  have hc := generalHex_eq_hexDigitVal four.c
  have hd := generalHex_eq_hexDigitVal four.d
  cases hfa : hexDigitVal four.a <;> cases hfb : hexDigitVal four.b <;>
    cases hfc : hexDigitVal four.c <;> cases hfd : hexDigitVal four.d <;>
      simp [hexFold, codeUnit, ha, hb, hc, hd, hfa, hfb, hfc, hfd]
  omega

/-- The code-unit value from the independent string lexer. -/
def interfaceCodeUnit (chars : List Char) : Option Nat :=
  (codeUnit chars).map Prod.fst

/-- Four source characters produce exactly the UTF-16 code unit decoded by
the independent hexadecimal reader. A non-hexadecimal character gives the
same lexical refusal. -/
theorem hex_quad_refines (input : Slice U8) (start : Usize) (chars : List Char) (rest : List Nat)
    (wire : (input.val.drop start.val).map (·.val) = chars.map Char.toNat ++ rest)
    (length : chars.length = 4) :
    WP.spec (lex.hex_quad input start) (HexOutcome (interfaceCodeUnit chars)) := by
  rw [interfaceCodeUnit, ← hexFold_codeUnit length]
  exact hex_quad_refines_fold input start chars rest wire length

/-- Forward evaluation of `lex.surrogate_pair` on a valid trailing `\uXXXX` escape. -/
theorem surrogate_pair_eval (input : Slice U8) (start second quad : Usize) (high : U32)
    (a b c d : Char) (rest : List Nat) (low : Nat) (scalar : Char)
    (room : start.val + 6 ≤ input.length)
    (slashRead : lex.byte input start = ok (.Ok 92#u8))
    (afterSlash : start + 1#usize = ok second)
    (uRead : lex.byte input second = ok (.Ok 117#u8))
    (quadVal : quad.val = start.val + 2)
    (digits : (input.val.drop quad.val).map (·.val) = [a, b, c, d].map Char.toNat ++ rest)
    (highRange : 55296 ≤ high.val ∧ high.val < 56320)
    (lowRead : interfaceCodeUnit [a, b, c, d] = some low)
    (lowRange : 56320 ≤ low ∧ low ≤ 57343)
    (scalarValue : scalar.toNat = surrogateScalar high.val low)
    (interoperable : Rfc.InteroperableScalar scalar) :
    WP.spec (lex.surrogate_pair input start high) (ScalarEvalSpec start 6 scalar .Alternate) :=
  surrogate_pair_eval_fold input start second quad high a b c d rest low scalar
    room slashRead afterSlash uRead quadVal digits highRange
    ((hexFold_codeUnit (chars := [a, b, c, d]) rfl).trans lowRead)
    lowRange scalarValue interoperable

/-- Forward evaluation of `lex.unicode_escape` on an interoperable BMP escape. -/
theorem unicode_escape_unit_refines (input : Slice U8) (start : Usize) (a b c d : Char)
    (rest : List Nat) (scalar : Char)
    (wire : (input.val.drop start.val).map (·.val) = [a, b, c, d].map Char.toNat ++ rest)
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (interoperable : Rfc.InteroperableScalar scalar) :
    WP.spec (lex.unicode_escape input start)
      (ScalarEvalSpec start 4 scalar (unicodeEscapeSpelling scalar.toNat d)) :=
  unicode_escape_unit_refines_fold input start a b c d rest scalar wire
    ((hexFold_codeUnit (chars := [a, b, c, d]) rfl).trans value) interoperable

/-- Forward evaluation of `lex.unicode_escape` when the first quad is a surrogate,
reducing directly to `lex.surrogate_pair`. -/
theorem unicode_escape_surrogate_step (input : Slice U8) (start : Usize)
    (a b c d : Char) (following : List Nat) (high : Nat)
    (wire : (input.val.drop start.val).map (·.val) = [a, b, c, d].map Char.toNat ++ following)
    (highRead : interfaceCodeUnit [a, b, c, d] = some high)
    (highRange : 55296 ≤ high ∧ high ≤ 57343) :
    Nonempty (LowSurrogateStep input start high) :=
  unicode_escape_surrogate_step_fold input start a b c d following high wire
    ((hexFold_codeUnit (chars := [a, b, c, d]) rfl).trans highRead) highRange

end JsonProtoSpec
