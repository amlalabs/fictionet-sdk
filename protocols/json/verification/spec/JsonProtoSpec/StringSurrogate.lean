module

public import JsonProtoSpec.StringUnicodeEscape
import all JsonProtoSpec.StringUnicodeEscape
import all JsonProtoSpec.StringHexQuad
import all JsonProtoSpec.StringShortEscape
import all JsonProtoSpec.InterfaceLexical
import all JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The scalar obtained by joining the payloads of a UTF-16 surrogate pair. -/
def surrogateScalar (high low : Nat) : Nat :=
  65536 + (high - 55296) * 1024 + (low - 56320)

set_option maxRecDepth 4096 in
private theorem surrogate_pair_agrees (input : Slice U8) (start : Usize) (high : U32)
    (a b c d : Char) (rest : List Nat) (low : Nat) (scalar : Char)
    (wire : (input.val.drop start.val).map (·.val) = ['\\', 'u', a, b, c, d].map Char.toNat ++ rest)
    (highRange : 55296 ≤ high.val ∧ high.val < 56320)
    (lowRead : interfaceCodeUnit [a, b, c, d] = some low)
    (lowRange : 56320 ≤ low ∧ low ≤ 57343)
    (scalarValue : scalar.toNat = surrogateScalar high.val low)
    (interoperable : Rfc.InteroperableScalar scalar) :
    WP.spec (lex.surrogate_pair input start high) (fun result =>
      ∃ ending code, result = .Ok (ending, code, .Alternate) ∧
        ending.val = start.val + 6 ∧ code.val = scalar.toNat) := by
  have size := congrArg List.length wire
  simp only [List.length_map, List.length_drop, List.length_append, List.length_cons, List.length_nil] at size
  change input.length - start.val = _ at size
  have room : start.val + 6 ≤ input.length := by omega
  have inside : start.val < input.length := by omega
  have bound : input.length ≤ Usize.max := input.length_ineq
  obtain ⟨slash, second, slashRead, slashVal, afterSlash, secondVal, tail⟩ :=
    ascii_next (c := '\\') wire
  have slashEq : slash = 92#u8 := UScalar.eq_of_val_eq slashVal
  subst slash
  obtain ⟨byte, quad, uRead, uVal, _, quadVal, digits⟩ := ascii_next (c := 'u') tail
  have uEq : byte = 117#u8 := UScalar.eq_of_val_eq uVal
  subst byte
  have highTest : ¬ 56320#u32 ≤ high := by scalar_tac
  have inputTest : ¬ Slice.len input ≤ start := by scalar_tac
  simp only [lex.surrogate_pair, highTest, inputTest, ↓reduceIte]
  apply WP.spec_bind (Slice.index_usize_spec input start inside)
  intro first firstVal
  have firstEq : first = 92#u8 := firstVal.trans
    (core.result.Result.Ok.inj (ok_injective ((lexerByteInBounds input start inside).symm.trans slashRead)))
  simp only [firstEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, afterSlash, bind_ok, uRead,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
  intro hex hexVal
  have sameHex : hex = quad := UScalar.eq_of_val_eq (by scalar_tac)
  subst hex
  apply WP.spec_bind (hex_quad_refines input quad [a, b, c, d] rest digits rfl)
  intro result checked
  rw [lowRead] at checked
  cases result with
  | Err _ => exact False.elim checked
  | Ok value =>
    have lowVal : value.val = low := checked
    have lowTest : ¬ (value < 56320#u32 ∨ 57343#u32 < value) := by scalar_tac
    simp only [bind_ok, Bool.or_eq_true, decide_eq_true_eq, lowTest, ↓reduceIte]
    apply WP.spec_bind (U32.sub_spec (x := high) (y := 55296#u32) (by scalar_tac))
    intro highOffset highVal
    apply WP.spec_bind (U32.mul_spec (x := highOffset) (y := 1024#u32) (by scalar_tac))
    intro shifted shiftVal
    apply WP.spec_bind (U32.add_spec (x := 65536#u32) (y := shifted) (by scalar_tac))
    intro plane planeVal
    apply WP.spec_bind (U32.sub_spec (x := value) (y := 56320#u32) (by scalar_tac))
    intro lowOffset offsetVal
    apply WP.spec_bind (U32.add_spec (x := plane) (y := lowOffset) (by scalar_tac))
    intro code codeVal
    have exactScalar : code.val = scalar.toNat := by
      have offsetHigh : highOffset.val = high.val - 55296 := highVal.1
      have shift : shifted.val = highOffset.val * 1024 := shiftVal
      have base : plane.val = 65536 + shifted.val := planeVal
      have offsetLow : lowOffset.val = value.val - 56320 := offsetVal.1
      have span := shift.trans (congrArg (· * 1024) offsetHigh)
      have adjustedHigh := base.trans (congrArg (65536 + ·) span)
      have adjustedLow := offsetLow.trans (congrArg (· - 56320) lowVal)
      have combined : code.val = surrogateScalar high.val low :=
        codeVal.trans (congrArg₂ Nat.add adjustedHigh adjustedLow)
      exact combined.trans scalarValue.symm
    have valid := (lexerScalarInteroperable code scalar exactScalar).mpr interoperable
    simp only [valid, bind_ok]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 6#usize) (by scalar_tac))
    intro ending endingVal
    exact (WP.spec_ok _).mpr ⟨ending, code, rfl, endingVal, exactScalar⟩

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
    WP.spec (lex.unicode_escape input start) (fun result =>
      ∃ ending code, result = .Ok (ending, code, .Alternate) ∧
        ending.val = start.val + 10 ∧ code.val = scalar.toNat) := by
  let leading := [a, b, c, d].map Char.toNat
  let following := ['\\', 'u', e, f, g, h].map Char.toNat ++ rest
  have source : (input.val.drop start.val).map (·.val) = leading ++ following := wire
  have size := congrArg List.length wire
  simp only [List.length_map, List.length_drop, List.length_append, List.length_cons, List.length_nil] at size
  change input.length - start.val = _ at size
  have room : start.val + 10 ≤ input.length := by omega
  have bound : input.length ≤ Usize.max := input.length_ineq
  unfold lex.unicode_escape
  apply WP.spec_bind (hex_quad_refines input start [a, b, c, d] following source rfl)
  intro result checked
  rw [highRead] at checked
  cases result with
  | Err _ => exact False.elim checked
  | Ok unit =>
    have unitVal : unit.val = high := checked
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro second secondVal
    have marked : lex.is_surrogate unit = ok true := by
      simp [lex.is_surrogate, UScalar.le_equiv, unitVal]
      omega
    simp only [marked, bind_ok, ↓reduceIte]
    have endsHigh : second.val = start.val + 4 := secondVal
    have remaining := congrArg (List.drop 4) source
    rw [List.drop_left' (show leading.length = 4 from rfl)] at remaining
    have endsLow : (input.val.drop second.val).map (·.val) = following := by
      simpa only [← List.map_drop, List.drop_drop, ← endsHigh] using remaining
    apply WP.spec_mono (surrogate_pair_agrees input second unit e f g h rest low scalar endsLow
      (unitVal.symm ▸ highRange) lowRead lowRange (by rw [unitVal]; exact scalarValue) interoperable)
    rintro result ⟨ending, code, evaluated, endVal, exactCode⟩
    exact ⟨ending, code, evaluated, by omega, exactCode⟩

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
    WP.spec (lex.scalar_at input start) (fun result =>
      ∃ ending code, result = .Ok (ending, code, .Alternate) ∧
        ending.val = quad.val + 10 ∧ code.val = scalar.toNat) := by
  have pair := unicode_escape_surrogate_refines input quad a b c d e f g h rest high low scalar
    wire highRead lowRead highRange lowRange scalarValue interoperable
  simp only [lex.scalar_at, slash, afterSlash, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  · simp only [lex.escape_at, escaped, afterMarker, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    split <;> first | contradiction | exact pair
  · contradiction
  · contradiction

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
      obtain ⟨_, lead, value, _, same, minimal⟩ := canonicalUnicodeEscape_recognized result
      have code := congrArg Prod.fst (Option.some.inj ((codeUnit_suffix highRead).symm.trans same))
      change high = value at code
      rw [← code] at minimal
      have alternate : unicodeEscapeSpelling high lead = .Alternate :=
        ite_eq_right (by omega)
      rw [alternate] at minimal
      contradiction
  change lexWithFuel id
    (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
  have rejected : canonicalUnicodeEscape [a, b, c, d, '\\', 'u', e, f, g, h, '"'] = none :=
    refuses
  simp [lexWithFuel, readToken, quoted, rejected]

end JsonProtoSpec
