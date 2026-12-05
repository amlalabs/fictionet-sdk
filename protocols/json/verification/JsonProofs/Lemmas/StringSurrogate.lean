module

public import JsonProofs.Lemmas.StringUnicodeEscape
import all JsonProofs.Lemmas.StringUnicodeEscape
import all JsonProofs.Lemmas.StringHexQuad
import all JsonProofs.Lemmas.StringShortEscape
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- On two independently decoded UTF-16 surrogate units, the translated
Unicode escape decoder returns the same scalar, spelling, and exact width. -/
theorem unicode_escape_surrogate_refines (input : Slice U8) (start : Usize)
    (a b c d e f g h : Char) (rest : List Nat) (high low : Nat) (scalar : Char)
    (wire : (input.val.drop start.val).map (·.val) =
      [a, b, c, d, '\\', 'u', e, f, g, h].map Char.toNat ++ rest)
    (highRead : interfaceCodeUnit [a, b, c, d] = some high)
    (lowRead : interfaceCodeUnit [e, f, g, h] = some low)
    (highRange : 55296 ≤ high ∧ high < 56320) (lowRange : 56320 ≤ low ∧ low ≤ 57343)
    (scalarValue : scalar.toNat = surrogateScalar high low)
    (interoperable : Rfc.InteroperableScalar scalar) :
    WP.spec (lex.unicode_escape input start) (ScalarEvalSpec start 10 scalar .Alternate) := by
  let leading := [a, b, c, d].map Char.toNat
  let following := ['\\', 'u', e, f, g, h].map Char.toNat ++ rest
  have source : (input.val.drop start.val).map (·.val) = leading ++ following := wire
  have size := congrArg List.length wire
  simp only [List.length_map, List.length_drop, List.length_append, List.length_cons, List.length_nil] at size
  change input.length - start.val = _ at size
  have room : start.val + 10 ≤ input.length := by omega
  obtain ⟨surr⟩ :=
    unicode_escape_surrogate_step input start a b c d following high source highRead
      ⟨highRange.1, by omega⟩
  rw [surr.step]
  have remaining := congrArg (List.drop 4) source
  rw [List.drop_left' (show leading.length = 4 from rfl)] at remaining
  have endsLow : (input.val.drop surr.second.val).map (·.val) = following := by
    simpa only [← List.map_drop, List.drop_drop, ← surr.second_val] using remaining
  obtain ⟨slashStep⟩ := ascii_next (c := '\\') endsLow
  have slashEq : slashStep.byte = 92#u8 := UScalar.eq_of_val_eq slashStep.value
  obtain ⟨uStep⟩ := ascii_next (c := 'u') slashStep.rest
  have uEq : uStep.byte = 117#u8 := UScalar.eq_of_val_eq uStep.value
  have := slashStep.next_val; have := uStep.next_val; have := surr.second_val
  apply WP.spec_mono (surrogate_pair_eval input surr.second slashStep.next uStep.next surr.unit e f g h rest low
    scalar (by omega) (slashEq ▸ slashStep.read) slashStep.advance (uEq ▸ uStep.read)
    (by omega) uStep.rest (surr.unit_val.symm ▸ highRange) lowRead lowRange
    (by rw [surr.unit_val]; exact scalarValue) interoperable)
  rintro result ⟨ok⟩
  exact
    ⟨{ ending := ok.ending
       code := ok.code
       result_eq := ok.result_eq
       end_val := by have := ok.end_val; omega
       code_val := ok.code_val }⟩

/-- The translated scalar entry point selects the Unicode pair reader and
returns the independently computed supplementary character. -/
theorem scalar_at_surrogate_refines
    (slash : lex.byte input start = ok (.Ok 92#u8))
    (afterSlash : start + 1#usize = ok marker)
    (escaped : lex.byte input marker = ok (.Ok 117#u8))
    (afterMarker : marker + 1#usize = ok quad)
    (wire : (input.val.drop quad.val).map (·.val) =
      [a, b, c, d, '\\', 'u', e, f, g, h].map Char.toNat ++ rest)
    (highRead : interfaceCodeUnit [a, b, c, d] = some high)
    (lowRead : interfaceCodeUnit [e, f, g, h] = some low)
    (highRange : 55296 ≤ high ∧ high < 56320) (lowRange : 56320 ≤ low ∧ low ≤ 57343)
    (scalarValue : scalar.toNat = surrogateScalar high low)
    (interoperable : Rfc.InteroperableScalar scalar) :
    WP.spec (lex.scalar_at input start) (ScalarEvalSpec quad 10 scalar .Alternate) := by
  rw [scalar_at_escape input start marker slash afterSlash,
    escape_at_unicode input marker quad escaped afterMarker]
  exact unicode_escape_surrogate_refines input quad a b c d e f g h rest high low scalar
    wire highRead lowRead highRange lowRange scalarValue interoperable

private theorem surrogate_escape_decoded
    (highRead : interfaceCodeUnit [a, b, c, d] = some high)
    (lowRead : interfaceCodeUnit [e, f, g, h] = some low)
    (highRange : 55296 ≤ high ∧ high < 56320) (lowRange : 56320 ≤ low ∧ low ≤ 57343)
    (scalarValue : scalar.toNat = surrogateScalar high low) :
    unicodeEscape (a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: suffix) =
      some (scalar, suffix) := by
  have highIsSurrogate : ¬ (high < 55296 ∨ 57344 ≤ high) := by omega
  have highLead : ¬ 56320 ≤ high := by omega
  have lowTrailing : ¬ (low < 56320 ∨ 57344 ≤ low) := by omega
  simp [unicodeEscape, codeUnit_suffix highRead, highIsSurrogate, highLead,
    codeUnit_suffix lowRead, lowTrailing]
  change Char.ofNat (surrogateScalar high low) = scalar
  rw [← scalarValue, Char.ofNat_toNat]

/-- The independent general tokenizer accepts a paired Unicode escape as
the same scalar obtained by translated surrogate decoding. -/
theorem general_surrogate_tokens (scalar : Char)
    (highRead : interfaceCodeUnit [a, b, c, d] = some high)
    (lowRead : interfaceCodeUnit [e, f, g, h] = some low)
    (highRange : 55296 ≤ high ∧ high < 56320) (lowRange : 56320 ≤ low ∧ low ≤ 57343)
    (scalarValue : scalar.toNat = surrogateScalar high low) :
    generalTokens ['"', '\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h, '"'] =
      some [.string [scalar]] := by
  have decoded := surrogate_escape_decoded (suffix := ['"']) highRead lowRead highRange lowRange scalarValue
  change lexWithFuel (·.dropWhile whitespace)
    (readToken (fun suffix => quoted false suffix.length suffix) generalNumber) _ _ = _
  simp [lexWithFuel, whitespace, readToken, quoted, decoded]

/-- A surrogate spelling cannot be minimal under the independent tokenizer. -/
theorem canonical_surrogate_refuses
    (highRead : interfaceCodeUnit [a, b, c, d] = some high)
    (highRange : 55296 ≤ high ∧ high < 56320) :
    canonicalTokens ['"', '\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h, '"'] = none := by
  let suffix := ['\\', 'u', e, f, g, h, '"']
  have refuses : canonicalUnicodeEscape (a :: b :: c :: d :: suffix) = none := by
    cases result : canonicalUnicodeEscape (a :: b :: c :: d :: suffix) with
    | none => rfl
    | some decoded =>
      obtain ⟨_, _⟩ := decoded
      obtain ⟨rec⟩ := canonicalUnicodeEscape_recognized result
      have code := congrArg Prod.fst (Option.some.inj ((codeUnit_suffix highRead).symm.trans rec.code_unit))
      change high = rec.value at code
      have minimal := rec.canonical
      rw [← code] at minimal
      have alternate : unicodeEscapeSpelling high rec.lo = .Alternate :=
        ite_eq_right (by omega)
      rw [alternate] at minimal
      contradiction
  change lexWithFuel id
    (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
  have rejected : canonicalUnicodeEscape [a, b, c, d, '\\', 'u', e, f, g, h, '"'] = none :=
    refuses
  simp [lexWithFuel, readToken, quoted, rejected]

end JsonProtoSpec
