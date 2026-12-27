module

public import JsonProofs.Lemmas.StringHexQuad
public import JsonProofs.Lemmas.StringShortEscape
import all JsonProofs.Lemmas.StringHexQuad
import all JsonProofs.Lemmas.StringShortEscape
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem codeUnit_suffix
    (value : interfaceCodeUnit [a, b, c, d] = some expected) :
    codeUnit (a :: b :: c :: d :: rest) = some (expected, rest) := by
  unfold interfaceCodeUnit at value
  cases ha : generalHex a <;> cases hb : generalHex b <;>
    cases hc : generalHex c <;> cases hd : generalHex d <;>
      simp_all [codeUnit]

private theorem unicodeEscape_unit
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat) :
    unicodeEscape (a :: b :: c :: d :: rest) = some (scalar, rest) := by
  have valid := scalar.valid
  change Char.isValidCharNat scalar.toNat at valid
  have notSurrogate : scalar.toNat < 55296 ∨ 57344 ≤ scalar.toNat := by
    rcases valid with small | ⟨large, _⟩ <;> omega
  simp [unicodeEscape, codeUnit_suffix value, notSurrogate]

/-- The general tokenizer interprets the Unicode escape as the specified
BMP scalar. -/
theorem general_unicode_unit_tokens (scalar : Char)
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat) :
    generalTokens ['"', '\\', 'u', a, b, c, d, '"'] = some [.string [scalar]] := by
  have decoded := unicodeEscape_unit (rest := ['"']) value
  change lexWithFuel (·.dropWhile whitespace)
    (readToken (fun suffix => quoted false suffix.length suffix) generalNumber) _ _ = _
  simp [lexWithFuel, whitespace, readToken, quoted, decoded]

private theorem generalHex_numeric (decoded : generalHex c = some digit) (small : digit < 10) :
    c.toNat = 48 + digit := by
  rw [generalHex_value] at decoded
  repeat' split at decoded
  all_goals simp_all
  all_goals omega

private theorem lowerHex_agrees
    (notUpper : ¬ (65 ≤ c.toNat ∧ c.toNat ≤ 70)) :
    lowerHex c = generalHex c := by
  simp only [generalHex, Char.le_def, UInt32.le_iff_toNat_le,
    Bool.and_eq_true, decide_eq_true_eq]
  change lowerHex c = if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then _ else _
  rw [ite_eq_right notUpper]

/-- Decoded four-nibble decomposition of an `interfaceCodeUnit` quad. -/
private structure CodeUnitDigits (a b c d : Char) (value : Nat) where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  ha : generalHex a = some first
  hb : generalHex b = some second
  hc : generalHex c = some third
  hd : generalHex d = some fourth
  value_eq : value = first * 4096 + second * 256 + third * 16 + fourth

private theorem codeUnit_digits (decoded : interfaceCodeUnit [a, b, c, d] = some value) :
    Nonempty (CodeUnitDigits a b c d value) := by
  unfold interfaceCodeUnit at decoded
  cases ha : generalHex a <;> cases hb : generalHex b <;>
    cases hc : generalHex c <;> cases hd : generalHex d <;>
      simp_all [codeUnit]
  exact
    ⟨{ first := _
       second := _
       third := _
       fourth := _
       ha := ha
       hb := hb
       hc := hc
       hd := hd
       value_eq := by omega }⟩

private theorem canonicalUnicodeEscape_unit
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (spelling : unicodeEscapeSpelling scalar.toNat d = .Canonical) :
    canonicalUnicodeEscape (a :: b :: c :: d :: rest) = some (scalar, rest) := by
  have allowed : scalar.toNat < 32 ∧ scalar.toNat ∉ [8, 9, 10, 12, 13] ∧
      ¬ (65 ≤ d.toNat ∧ d.toNat ≤ 70) := by
    unfold unicodeEscapeSpelling at spelling
    split at spelling <;> first | assumption | contradiction
  obtain ⟨digits⟩ := codeUnit_digits value
  have firstZero : digits.first = 0 := by have := allowed.1; have := digits.value_eq; omega
  have secondZero : digits.second = 0 := by have := allowed.1; have := digits.value_eq; omega
  have thirdSmall : digits.third ≤ 1 := by have := allowed.1; have := digits.value_eq; omega
  have firstIs : a = '0' := Char.toNat_inj.mp (by
    rw [generalHex_numeric digits.ha (by omega), firstZero]
    rfl)
  have secondIs : b = '0' := Char.toNat_inj.mp (by
    rw [generalHex_numeric digits.hb (by omega), secondZero]
    rfl)
  have thirdLower : lowerHex c = some digits.third :=
    (lowerHex_agrees (by rw [generalHex_numeric digits.hc (by omega)]; omega)).trans digits.hc
  have fourthLower : lowerHex d = some digits.fourth := (lowerHex_agrees allowed.2.2).trans digits.hd
  have exactValue : 16 * digits.third + digits.fourth = scalar.toNat := by
    have := digits.value_eq; omega
  simp [canonicalUnicodeEscape, firstIs, secondIs, thirdLower, fourthLower, exactValue,
    Nat.not_le_of_lt allowed.1]
  simpa using allowed.2.1

/-- The canonical tokenizer accepts the independent spelling selected for
the matching BMP scalar by the translated Unicode escape decoder. -/
theorem canonical_unicode_unit_tokens (scalar : Char)
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (spelling : unicodeEscapeSpelling scalar.toNat d = .Canonical) :
    canonicalTokens ['"', '\\', 'u', a, b, c, d, '"'] = some [.string [scalar]] := by
  have decoded := canonicalUnicodeEscape_unit (rest := ['"']) value spelling
  change lexWithFuel id
    (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
  simp [lexWithFuel, readToken, quoted, decoded]

/-- The scalar reader follows the two escape markers and agrees with the
independent Unicode escape value and spelling. -/
theorem scalar_at_unicode_unit_refines
    (slash : lex.byte input start = ok (.Ok 92#u8))
    (afterSlash : start + 1#usize = ok marker)
    (escaped : lex.byte input marker = ok (.Ok 117#u8))
    (afterMarker : marker + 1#usize = ok quad)
    (wire : (input.val.drop quad.val).map (·.val) = [a, b, c, d].map Char.toNat ++ rest)
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (interoperable : Rfc.InteroperableScalar scalar) :
    WP.spec (lex.scalar_at input start)
      (ScalarEvalSpec quad 4 scalar (unicodeEscapeSpelling scalar.toNat d)) := by
  rw [scalar_at_escape input start marker slash afterSlash,
    escape_at_unicode input marker quad escaped afterMarker]
  exact unicode_escape_unit_refines input quad a b c d rest scalar wire value interoperable

private theorem lowerHex_not_upper (decoded : lowerHex c = some value) :
    ¬ (65 ≤ c.toNat ∧ c.toNat ≤ 70) := by
  simp only [lowerHex, decimalDigit, Char.le_def, UInt32.le_iff_toNat_le,
    Bool.and_eq_true, decide_eq_true_eq] at decoded
  change (if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then _
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then _ else _) = _ at decoded
  repeat' split at decoded <;> try contradiction
  all_goals omega

/-- Witness for a recognized canonical `\u00XX` escape. -/
private structure CanonicalUnicodeOk (input rest : List Char) where
  hi : Char
  lo : Char
  value : Nat
  input_eq : input = '0' :: '0' :: hi :: lo :: rest
  code_unit : codeUnit input = some (value, rest)
  canonical : unicodeEscapeSpelling value lo = .Canonical

private theorem canonicalUnicodeEscape_recognized
    (decoded : canonicalUnicodeEscape input = some (scalar, rest)) :
    Nonempty (CanonicalUnicodeOk input rest) := by
  unfold canonicalUnicodeEscape at decoded
  split at decoded
  · rename_i hi lo tail
    cases high : lowerHex hi with
    | none => simp [high] at decoded
    | some first =>
      cases low : lowerHex lo with
      | none => simp [high, low] at decoded
      | some second =>
        simp only [high, low] at decoded
        change (if decide (32 ≤ 16 * first + second) ||
            [8, 9, 10, 12, 13].contains (16 * first + second) then none
          else some (Char.ofNat (16 * first + second), tail)) = some (scalar, rest) at decoded
        split at decoded
        · contradiction
        · rename_i condition
          have restEq := congrArg Prod.snd (Option.some.inj decoded)
          change tail = rest at restEq
          subst tail
          have highValid := lowerHex_not_upper high
          have lowValid := lowerHex_not_upper low
          have firstHex := (lowerHex_agrees highValid).symm.trans high
          have secondHex := (lowerHex_agrees lowValid).symm.trans low
          have admissible : 16 * first + second < 32 ∧
              16 * first + second ∉ [8, 9, 10, 12, 13] := by
            simpa [Nat.not_le] using condition
          have zero : generalHex '0' = some 0 := rfl
          exact
            ⟨{ hi := hi
               lo := lo
               value := 16 * first + second
               input_eq := rfl
               code_unit := by simp [codeUnit, zero, firstHex, secondHex, Nat.mul_comm]
               canonical := ite_eq_left ⟨admissible.1, admissible.2, lowValid⟩ }⟩
  · contradiction

/-- An alternate spelling of an otherwise valid BMP escape is refused by
the independent canonical tokenizer. -/
theorem canonical_unicode_unit_refuses (scalar : Char)
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (spelling : unicodeEscapeSpelling scalar.toNat d = .Alternate) :
    canonicalTokens ['"', '\\', 'u', a, b, c, d, '"'] = none := by
  have escapes : canonicalUnicodeEscape [a, b, c, d, '"'] = none := by
    cases parsed : canonicalUnicodeEscape [a, b, c, d, '"'] with
    | none => rfl
    | some pair =>
      obtain ⟨found, suffix⟩ := pair
      obtain ⟨rec⟩ := canonicalUnicodeEscape_recognized parsed
      have dEq : d = rec.lo := by
        have indexed := congrArg (fun text : List Char => text[3]?) rec.input_eq
        exact Option.some.inj indexed
      have decodedSame := Option.some.inj ((codeUnit_suffix (rest := ['"']) value).symm.trans rec.code_unit)
      have scalarEq := congrArg Prod.fst decodedSame
      change scalar.toNat = rec.value at scalarEq
      have minimal := rec.canonical
      rw [← dEq, ← scalarEq, spelling] at minimal
      contradiction
  change lexWithFuel id
    (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
  simp [lexWithFuel, readToken, quoted, escapes]

structure UnicodeUnitStringOk (canonical : Bool) (input : Slice U8) (start : Usize)
    (limits : fictionet_proto_json.Limits) (a b c d scalar : Char) where
  ending : Usize
  parsed : parse.string input start limits (if canonical then .Canonical else .Alternate) =
    ok (.Ok ending)
  endVal : ending.val = start.val + 8
  first : Usize
  advance : start + 1#usize = ok first
  names : NameScalars input first [scalar]
  tokenized : (if canonical then canonicalTokens else generalTokens) ['"', '\\', 'u', a, b, c, d, '"'] =
    some [.string [scalar]]

/-- Both parser modes and the independent tokenizer give the same value to
a quoted interoperable BMP escape when its spelling and byte budget permit
it. The parser consumes exactly the eight bytes of the quoted escape. -/
theorem parse_unicode_unit_string (canonical : Bool) (scalar : Char)
    (wire : (input.val.drop start.val).map (·.val) =
      ['"', '\\', 'u', a, b, c, d, '"'].map Char.toNat ++ rest)
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (interoperable : Rfc.InteroperableScalar scalar)
    (allowed : canonical = true → unicodeEscapeSpelling scalar.toNat d = .Canonical)
    (room : scalar.utf8Size ≤ limits.string_bytes_max.val) :
    Nonempty (UnicodeUnitStringOk canonical input start limits a b c d scalar) := by
  obtain ⟨openStep⟩ := ascii_next (c := '"') wire
  have firstQuote : openStep.byte = 34#u8 := UScalar.eq_of_val_eq openStep.value
  obtain ⟨slashStep⟩ := ascii_next (c := '\\') openStep.rest
  have slashEq : slashStep.byte = 92#u8 := UScalar.eq_of_val_eq slashStep.value
  obtain ⟨uStep⟩ := ascii_next (c := 'u') slashStep.rest
  have uEq : uStep.byte = 117#u8 := UScalar.eq_of_val_eq uStep.value
  have checked := scalar_at_unicode_unit_refines (slashEq ▸ slashStep.read) slashStep.advance
    (uEq ▸ uStep.read) uStep.advance uStep.rest value interoperable
  cases evaluated : lex.scalar_at input openStep.next with
  | div => simp [evaluated] at checked
  | vis _ _ => simp [evaluated] at checked
  | ret outcome =>
    rw [evaluated, WP.spec_ok] at checked
    obtain ⟨checked⟩ := checked
    have closeVal := checked.end_val
    have codeVal := checked.code_val
    rw [checked.result_eq] at evaluated
    have lastWire : (input.val.drop checked.ending.val).map (·.val) = '"'.toNat :: rest := by
      let digitValues := [a.toNat, b.toNat, c.toNat, d.toNat]
      have digits : (input.val.drop uStep.next.val).map (·.val) = digitValues ++ ('"'.toNat :: rest) :=
        uStep.rest
      have remaining := congrArg (List.drop 4) digits
      rw [List.drop_left' (show digitValues.length = 4 from rfl)] at remaining
      simpa only [← List.map_drop, List.drop_drop, ← closeVal] using remaining
    obtain ⟨closeStep⟩ := ascii_next (c := '"') lastWire
    have lastQuote : closeStep.byte = 34#u8 := UScalar.eq_of_val_eq closeStep.value
    obtain ⟨width, measured, size⟩ := lexerUtf8Width checked.code scalar codeVal
    have body := StringBody.scalar (slashEq ▸ slashStep.read) (by decide) evaluated measured
      (StringBody.close (lastQuote ▸ closeStep.read) closeStep.advance)
    have quoted : QuotedBody input start closeStep.next limits.string_bytes_max
        (unicodeEscapeSpelling scalar.toNat d) :=
      { first := openStep.next
        scalars := [checked.code]
        size := width.val + 0
        opening := firstQuote ▸ openStep.read
        advance := openStep.advance
        body := body
        fits := by omega }
    obtain ⟨chars, names, agrees, _⟩ := body.name_scalars
    have same : chars = [scalar] := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
      (by simpa [codeVal] using agrees)
    have := openStep.next_val; have := slashStep.next_val
    have := uStep.next_val; have := closeStep.next_val
    exact ⟨{
      ending := closeStep.next
      parsed := by
        cases canonical
        · exact (parse_general_string_iff ..).mpr ⟨_, ⟨quoted⟩⟩
        · exact (parse_canonical_string_iff ..).mpr ⟨allowed rfl ▸ quoted⟩
      endVal := by omega
      first := openStep.next
      advance := openStep.advance
      names := same ▸ names
      tokenized := by
        cases canonical
        · exact general_unicode_unit_tokens scalar value
        · exact canonical_unicode_unit_tokens scalar value (allowed rfl)
    }⟩

end JsonProtoSpec
