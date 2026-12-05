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

/-- The Unicode spelling is minimal only for controls that have no short
escape and whose last hexadecimal digit is lowercase or decimal. -/
def unicodeEscapeSpelling (scalar : Nat) (last : Char) : Spelling :=
  if scalar < 32 ∧ scalar ∉ [8, 9, 10, 12, 13] ∧ ¬ (65 ≤ last.toNat ∧ last.toNat ≤ 70)
  then .Canonical else .Alternate

theorem unicode_escape_spelling_refines (code : U32) (byte : U8) (last : Char)
    (same : byte.val = last.toNat) :
    lex.unicode_escape_spelling code byte = ok (unicodeEscapeSpelling code.val last) := by
  simp only [lex.unicode_escape_spelling, unicodeEscapeSpelling, UScalar.le_equiv,
    UScalar.lt_equiv, same, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_cons, List.mem_nil_iff, or_false]
  repeat' split
  all_goals try simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
  all_goals scalar_tac

/-- An interoperable BMP scalar that the independent lexer obtains from four
hex digits is returned by the translated decoder with the same value,
offset, and canonical-spelling classification. -/
theorem unicode_escape_unit_refines (input : Slice U8) (start : Usize) (a b c d : Char)
    (rest : List Nat) (scalar : Char)
    (wire : (input.val.drop start.val).map (·.val) = [a, b, c, d].map Char.toNat ++ rest)
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (interoperable : Rfc.InteroperableScalar scalar) :
    WP.spec (lex.unicode_escape input start) (fun result =>
      ∃ ending code, result = .Ok (ending, code, unicodeEscapeSpelling scalar.toNat d) ∧
        ending.val = start.val + 4 ∧ code.val = scalar.toNat) := by
  have size := congrArg List.length wire
  simp only [List.length_map, List.length_drop, List.length_append,
    List.length_cons, List.length_nil] at size
  change input.length - start.val = _ at size
  have room : start.val + 4 ≤ input.length := by omega
  have bound := input.length_ineq
  have lastOctet : (input.val[start.val + 3]?).map (·.val) = some d.toNat := by
    have indexed := congrArg (fun bytes : List Nat => bytes[3]?) wire
    simpa only [List.getElem?_map, List.getElem?_drop, List.map_cons, List.map_nil,
      List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero] using indexed
  unfold lex.unicode_escape
  apply WP.spec_bind (hex_quad_refines input start [a, b, c, d] rest wire rfl)
  intro result checked
  rw [value] at checked
  cases result with
  | Err error => exact False.elim checked
  | Ok code =>
    have same : code.val = scalar.toNat := checked
    have noSurrogate : ¬ (55296 ≤ scalar.toNat ∧ scalar.toNat ≤ 57343) := by
      have valid := scalar.valid
      change Char.isValidCharNat scalar.toNat at valid
      rcases valid with small | ⟨large, _⟩ <;> omega
    have notPair : lex.is_surrogate code = ok false := by
      simp [lex.is_surrogate, UScalar.le_equiv, same]
      omega
    have accepted := (lexerScalarInteroperable code scalar same).mpr interoperable
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending addition
    have endVal : ending.val = start.val + 4 := addition
    simp only [notPair, bind_ok, Bool.false_eq_true, ↓reduceIte, accepted]
    apply WP.spec_bind (Usize.sub_spec (x := ending) (y := 1#usize) (by scalar_tac))
    intro last subtraction
    have lastVal : last.val = start.val + 3 := by scalar_tac
    have inside : last.val < input.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec input last inside)
    intro byte read
    have lastMatches : byte.val = d.toNat := by
      rw [← lastVal, List.getElem?_eq_getElem inside, ← read] at lastOctet
      exact Option.some.inj lastOctet
    rw [unicode_escape_spelling_refines code byte d lastMatches, bind_ok, WP.spec_ok]
    exact ⟨ending, code, by rw [same], endVal, same⟩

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

private theorem codeUnit_digits (decoded : interfaceCodeUnit [a, b, c, d] = some value) :
    ∃ first second third fourth,
      generalHex a = some first ∧ generalHex b = some second ∧
      generalHex c = some third ∧ generalHex d = some fourth ∧
      value = first * 4096 + second * 256 + third * 16 + fourth := by
  unfold interfaceCodeUnit at decoded
  cases ha : generalHex a <;> cases hb : generalHex b <;>
    cases hc : generalHex c <;> cases hd : generalHex d <;>
      simp_all [codeUnit]

private theorem canonicalUnicodeEscape_unit
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (spelling : unicodeEscapeSpelling scalar.toNat d = .Canonical) :
    canonicalUnicodeEscape (a :: b :: c :: d :: rest) = some (scalar, rest) := by
  have allowed : scalar.toNat < 32 ∧ scalar.toNat ∉ [8, 9, 10, 12, 13] ∧
      ¬ (65 ≤ d.toNat ∧ d.toNat ≤ 70) := by
    unfold unicodeEscapeSpelling at spelling
    split at spelling <;> first | assumption | contradiction
  obtain ⟨first, second, third, fourth, ha, hb, hc, hd, same⟩ := codeUnit_digits value
  have firstZero : first = 0 := by have := allowed.1; omega
  have secondZero : second = 0 := by have := allowed.1; omega
  have thirdSmall : third ≤ 1 := by have := allowed.1; omega
  have firstIs : a = '0' := Char.toNat_inj.mp (by
    rw [generalHex_numeric ha (by omega), firstZero]
    rfl)
  have secondIs : b = '0' := Char.toNat_inj.mp (by
    rw [generalHex_numeric hb (by omega), secondZero]
    rfl)
  have thirdLower : lowerHex c = some third :=
    (lowerHex_agrees (by rw [generalHex_numeric hc (by omega)]; omega)).trans hc
  have fourthLower : lowerHex d = some fourth := (lowerHex_agrees allowed.2.2).trans hd
  have exactValue : 16 * third + fourth = scalar.toNat := by omega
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
    WP.spec (lex.scalar_at input start) (fun result =>
      ∃ ending code, result = .Ok (ending, code, unicodeEscapeSpelling scalar.toNat d) ∧
        ending.val = quad.val + 4 ∧ code.val = scalar.toNat) := by
  have unit := unicode_escape_unit_refines input quad a b c d rest scalar wire value interoperable
  simp only [lex.scalar_at, slash, afterSlash, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  · simp only [lex.escape_at, escaped, afterMarker, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    split <;> first | contradiction | exact unit
  · contradiction
  · contradiction

private theorem lowerHex_not_upper (decoded : lowerHex c = some value) :
    ¬ (65 ≤ c.toNat ∧ c.toNat ≤ 70) := by
  simp only [lowerHex, decimalDigit, Char.le_def, UInt32.le_iff_toNat_le,
    Bool.and_eq_true, decide_eq_true_eq] at decoded
  change (if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then _
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then _ else _) = _ at decoded
  repeat' split at decoded <;> try contradiction
  all_goals omega

private theorem canonicalUnicodeEscape_recognized
    (decoded : canonicalUnicodeEscape input = some (scalar, rest)) :
    ∃ hi lo value, input = '0' :: '0' :: hi :: lo :: rest ∧
      codeUnit input = some (value, rest) ∧ unicodeEscapeSpelling value lo = .Canonical := by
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
          refine ⟨hi, lo, 16 * first + second, rfl, ?_, ?_⟩
          · simp [codeUnit, zero, firstHex, secondHex, Nat.mul_comm]
          · exact ite_eq_left ⟨admissible.1, admissible.2, lowValid⟩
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
      obtain ⟨hi, lo, result, wireEq, decoded, minimal⟩ := canonicalUnicodeEscape_recognized parsed
      have dEq : d = lo := by
        have indexed := congrArg (fun text : List Char => text[3]?) wireEq
        exact Option.some.inj indexed
      have decodedSame := Option.some.inj ((codeUnit_suffix (rest := ['"']) value).symm.trans decoded)
      have scalarEq := congrArg Prod.fst decodedSame
      change scalar.toNat = result at scalarEq
      rw [← dEq, ← scalarEq, spelling] at minimal
      contradiction
  change lexWithFuel id
    (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
  simp [lexWithFuel, readToken, quoted, escapes]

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
    ∃ ending, parse.string input start limits (if canonical then .Canonical else .Alternate) =
        ok (.Ok ending) ∧ ending.val = start.val + 8 ∧
      (∃ first, start + 1#usize = ok first ∧ NameScalars input first [scalar]) ∧
      (if canonical then canonicalTokens else generalTokens) ['"', '\\', 'u', a, b, c, d, '"'] =
        some [.string [scalar]] := by
  obtain ⟨openByte, first, readOpen, openValue, firstAdvance, firstVal, inner⟩ :=
    ascii_next (c := '"') wire
  have firstQuote : openByte = 34#u8 := UScalar.eq_of_val_eq openValue
  obtain ⟨slash, marker, readSlash, slashValue, slashAdvance, markerVal, tail⟩ :=
    ascii_next (c := '\\') inner
  have slashEq : slash = 92#u8 := UScalar.eq_of_val_eq slashValue
  obtain ⟨u, quad, readU, uValue, uAdvance, quadVal, hexWire⟩ := ascii_next (c := 'u') tail
  have uEq : u = 117#u8 := UScalar.eq_of_val_eq uValue
  have checked := scalar_at_unicode_unit_refines (slashEq ▸ readSlash) slashAdvance
    (uEq ▸ readU) uAdvance hexWire value interoperable
  cases evaluated : lex.scalar_at input first with
  | div => simp [evaluated] at checked
  | vis _ _ => simp [evaluated] at checked
  | ret outcome =>
    rw [evaluated, WP.spec_ok] at checked
    obtain ⟨close, code, found, closeVal, codeVal⟩ := checked
    rw [found] at evaluated
    have lastWire : (input.val.drop close.val).map (·.val) = '"'.toNat :: rest := by
      let digitValues := [a.toNat, b.toNat, c.toNat, d.toNat]
      have digits : (input.val.drop quad.val).map (·.val) = digitValues ++ ('"'.toNat :: rest) :=
        hexWire
      have remaining := congrArg (List.drop 4) digits
      rw [List.drop_left' (show digitValues.length = 4 from rfl)] at remaining
      simpa only [← List.map_drop, List.drop_drop, ← closeVal] using remaining
    obtain ⟨closeByte, ending, readClose, closeValue, endAdvance, endVal, _⟩ :=
      ascii_next (c := '"') lastWire
    have lastQuote : closeByte = 34#u8 := UScalar.eq_of_val_eq closeValue
    obtain ⟨width, measured, size⟩ := lexerUtf8Width code scalar codeVal
    have body := StringBody.scalar (slashEq ▸ readSlash) (by decide) evaluated measured
      (StringBody.close (lastQuote ▸ readClose) endAdvance)
    have quoted : QuotedBody input start ending limits.string_bytes_max
        (unicodeEscapeSpelling scalar.toNat d) :=
      ⟨first, [code], width.val + 0, firstQuote ▸ readOpen, firstAdvance, body, by omega⟩
    obtain ⟨chars, names, agrees, _⟩ := body.name_scalars
    have same : chars = [scalar] := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
      (by simpa [codeVal] using agrees)
    refine ⟨ending, ?_, by omega, ⟨first, firstAdvance, same ▸ names⟩, ?_⟩
    · cases canonical
      · exact (parse_general_string_iff ..).mpr ⟨_, quoted⟩
      · exact (parse_canonical_string_iff ..).mpr (allowed rfl ▸ quoted)
    · cases canonical
      · exact general_unicode_unit_tokens scalar value
      · exact canonical_unicode_unit_tokens scalar value (allowed rfl)

end JsonProtoSpec
