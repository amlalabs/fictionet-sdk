module

public import JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.StringSurrogate
import all JsonProofs.Lemmas.StringUnicodeEscape
import all JsonProofs.Lemmas.StringHexQuad
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem codeUnit_read
    (read : codeUnit wire = some (value, rest)) :
    ∃ a b c d, wire = a :: b :: c :: d :: rest ∧ interfaceCodeUnit [a, b, c, d] = some value := by
  unfold codeUnit at read
  split at read
  · rename_i a b c d tail
    cases ha : generalHex a <;> cases hb : generalHex b <;>
      cases hc : generalHex c <;> cases hd : generalHex d <;>
        simp [ha, hb, hc, hd] at read
    exact ⟨a, b, c, d, by rw [read.2], by simp [interfaceCodeUnit, codeUnit, ha, hb, hc, hd, read.1]⟩
  · contradiction

private theorem codeUnit_in_range (read : interfaceCodeUnit [a, b, c, d] = some value) :
    value < 65536 := by
  have digitBound {c : Char} {digit : Nat} (parsed : generalHex c = some digit) : digit < 16 := by
    rw [generalHex_value] at parsed
    split at parsed
    · cases parsed; omega
    · split at parsed
      · cases parsed; omega
      · split at parsed
        · cases parsed; omega
        · contradiction
  obtain ⟨a, b, c, d, aRead, bRead, cRead, dRead, rfl⟩ := codeUnit_digits read
  have := digitBound aRead
  have := digitBound bRead
  have := digitBound cRead
  have := digitBound dRead
  omega

private theorem char_of_validNat (valid : Char.isValidCharNat value) : (Char.ofNat value).toNat = value := by
  have check : Nat.isValidChar value := valid
  rw [Char.ofNat, dite_eq_left check]
  rfl

private theorem canonical_unicode_chunk
    (read : canonicalUnicodeEscape wire = some (scalar, rest))
    (valid : Rfc.InteroperableScalar scalar) :
    ∃ digits, wire = digits ++ rest ∧ StringScalarChunk ('\\' :: 'u' :: digits) scalar .Canonical := by
  obtain ⟨hi, lo, value, wireEq, code, spelling⟩ := canonicalUnicodeEscape_recognized read
  subst wire
  obtain ⟨_, _, _, _, eqWire, unit⟩ := codeUnit_read code
  simp only [List.cons.injEq] at eqWire
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := eqWire
  have small : value < 32 := by
    unfold unicodeEscapeSpelling at spelling
    split at spelling <;> first | exact (‹_ ∧ _ ∧ _›).1 | contradiction
  have charVal : (Char.ofNat value).toNat = value := char_of_validNat (Or.inl (by omega))
  have unitVal : interfaceCodeUnit ['0', '0', hi, lo] = some (Char.ofNat value).toNat := by
    rw [charVal]
    exact unit
  have given := canonicalUnicodeEscape_unit (rest := rest) unitVal (by rw [charVal]; exact spelling)
  have scalarEq : Char.ofNat value = scalar :=
    congrArg Prod.fst (Option.some.inj (given.symm.trans read))
  refine ⟨['0', '0', hi, lo], rfl, ?_⟩
  have scalarVal : scalar.toNat = value := scalarEq ▸ charVal
  rw [← spelling, ← scalarVal]
  exact .unicode_unit (by rw [scalarVal]; exact unit) valid

private theorem general_unicode_chunk
    (read : unicodeEscape wire = some (scalar, rest))
    (valid : Rfc.InteroperableScalar scalar) :
    ∃ digits spelling, wire = digits ++ rest ∧ StringScalarChunk ('\\' :: 'u' :: digits) scalar spelling := by
  unfold unicodeEscape at read
  cases firstRead : codeUnit wire with
  | none => simp [firstRead] at read
  | some unit =>
    obtain ⟨high, tail⟩ := unit
    obtain ⟨a, b, c, d, wireEq, first⟩ := codeUnit_read firstRead
    simp only [firstRead, Option.bind_eq_bind, Option.bind_some] at read
    by_cases bmp : high < 55296 ∨ high ≥ 57344
    · rw [ite_eq_left (show (decide (high < 55296) || decide (high ≥ 57344)) = true by simpa using bmp)] at read
      have pair := Option.some.inj read
      have scalarEq : Char.ofNat high = scalar := congrArg Prod.fst pair
      have tailEq : tail = rest := congrArg Prod.snd pair
      have bound := codeUnit_in_range first
      have highValid : Char.isValidCharNat high := by
        rcases bmp with smaller | larger
        · exact Or.inl smaller
        · exact Or.inr ⟨larger, by omega⟩
      have scalarVal : scalar.toNat = high := scalarEq ▸ char_of_validNat highValid
      exact ⟨[a, b, c, d], unicodeEscapeSpelling scalar.toNat d, tailEq ▸ wireEq,
        .unicode_unit (scalarVal.symm ▸ first) valid⟩
    · rw [ite_eq_right (show ¬ (decide (high < 55296) || decide (high ≥ 57344)) = true by simpa using bmp)] at read
      split at read
      · contradiction
      · rename_i highRange
        split at read
        · rename_i lowWire
          cases secondRead : codeUnit lowWire with
          | none => simp [secondRead] at read
          | some unit =>
            obtain ⟨low, suffix⟩ := unit
            obtain ⟨e, f, g, h, tailEq, second⟩ := codeUnit_read secondRead
            simp only [secondRead, Option.bind_some] at read
            by_cases lower : low < 56320 ∨ low ≥ 57344
            · rw [ite_eq_left (show (decide (low < 56320) || decide (low ≥ 57344)) = true by simpa using lower)] at read
              contradiction
            · rw [ite_eq_right (show ¬ (decide (low < 56320) || decide (low ≥ 57344)) = true by simpa using lower)] at read
              have rangeHigh : 55296 ≤ high ∧ high < 56320 := by omega
              have rangeLow : 56320 ≤ low ∧ low ≤ 57343 := by omega
              have pair : some (Char.ofNat (surrogateScalar high low), suffix) = some (scalar, rest) := read
              obtain ⟨scalarEq, suffixEq⟩ := Prod.mk.inj (Option.some.inj pair)
              have scalarVal : scalar.toNat = surrogateScalar high low :=
                scalarEq ▸ char_of_validNat (Or.inr ⟨by unfold surrogateScalar; omega,
                  by unfold surrogateScalar; omega⟩)
              exact ⟨[a, b, c, d, '\\', 'u', e, f, g, h], .Alternate,
                by rw [wireEq, tailEq, suffixEq]; rfl,
                .surrogate_pair first second rangeHigh rangeLow scalarVal valid⟩
        · contradiction

private theorem unicode_chunk
    (read : (if canonical then canonicalUnicodeEscape source else unicodeEscape source) = some (scalar, rest))
    (valid : Rfc.InteroperableScalar scalar) :
    ∃ digits spelling, source = digits ++ rest ∧ StringScalarChunk ('\\' :: 'u' :: digits) scalar spelling ∧
      (canonical = true → spelling = .Canonical) := by
  cases canonical
  · obtain ⟨digits, spelling, wire, chunk⟩ := general_unicode_chunk read valid
    exact ⟨digits, spelling, wire, chunk, by simp⟩
  · obtain ⟨digits, wire, chunk⟩ := canonical_unicode_chunk read valid
    exact ⟨digits, .Canonical, wire, chunk, fun _ => rfl⟩

private theorem short_chunk
    (read : (if !canonical && escape = '/' then some '/' else shortEscape escape) = some scalar) :
    ∃ spelling, StringScalarChunk ['\\', escape] scalar spelling ∧ (canonical = true → spelling = .Canonical) := by
  split at read
  · rename_i solidus
    have allowed : canonical = false ∧ escape = '/' := by simpa using solidus
    have scalarEq : '/' = scalar := Option.some.inj read
    exact ⟨.Alternate, .short (Or.inr ⟨rfl, allowed.2, scalarEq.symm⟩), by simp [allowed.1]⟩
  · exact ⟨.Canonical, .short (Or.inl ⟨rfl, read⟩), fun _ => rfl⟩

/-- An independent string read whose decoded scalars satisfy I-JSON
provides certified fragments and an exact closing quote. -/
theorem string_read_chunks
    (read : readStringBody canonical fuel source = some (chars, rest))
    (valid : ∀ c ∈ chars, Rfc.InteroperableScalar c) :
    ∃ wire spelling, source = wire ++ '"' :: rest ∧ ChunkedStringBody wire chars spelling ∧
      (canonical = true → spelling = .Canonical) := by
  induction fuel generalizing source chars rest with
  | zero => cases read
  | succ fuel ih =>
    rw [readStringBody, quoted.eq_def] at read
    split at read
    all_goals try contradiction
    · have pair := Option.some.inj read
      cases pair
      exact ⟨[], .Canonical, rfl, .empty, fun _ => rfl⟩
    · rename_i remainingFuel source fuelEq
      have sameFuel : fuel = remainingFuel := by omega
      subst remainingFuel
      have combined : ((if canonical then canonicalUnicodeEscape source else unicodeEscape source).bind
          fun head => (quoted canonical fuel head.2).bind fun tail => some (head.1 :: tail.1, tail.2)) =
          some (chars, rest) := by cases canonical <;> exact read
      cases decoded : (if canonical then canonicalUnicodeEscape source else unicodeEscape source) with
      | none => rw [decoded] at combined; contradiction
      | some result =>
        obtain ⟨head, tail⟩ := result
        cases continued : quoted canonical fuel tail with
        | none => rw [decoded, Option.bind_some, continued] at combined; contradiction
        | some remaining =>
          obtain ⟨values, suffix⟩ := remaining
          simp only [decoded, Option.bind_some, continued, Option.some.injEq] at combined
          obtain ⟨rfl, rfl⟩ := combined
          obtain ⟨digits, spelling, wire, chunk, allowed⟩ := unicode_chunk decoded (valid head (by simp))
          obtain ⟨later, laterSpelling, remains, pieces, laterAllowed⟩ := ih continued
            (fun c member => valid c (List.mem_cons_of_mem _ member))
          refine ⟨('\\' :: 'u' :: digits) ++ later, combineSpelling spelling laterSpelling,
            ?_, .prepend chunk pieces, ?_⟩
          · simp [wire, remains, List.append_assoc]
          · intro canonical
            simp [allowed canonical, laterAllowed canonical, combineSpelling]
    · rename_i remainingFuel escape source _ fuelEq
      have sameFuel : fuel = remainingFuel := by omega
      subst remainingFuel
      have combined : ((if !canonical && escape = '/' then some '/' else shortEscape escape).bind
          fun head => (quoted canonical fuel source).bind fun tail => some (head :: tail.1, tail.2)) =
          some (chars, rest) := by
        by_cases solidus : (!canonical && decide (escape = '/')) = true <;> simpa [solidus] using read
      cases decoded : (if !canonical && escape = '/' then some '/' else shortEscape escape) with
      | none => rw [decoded] at combined; contradiction
      | some head =>
        cases continued : quoted canonical fuel source with
        | none => rw [decoded, Option.bind_some, continued] at combined; contradiction
        | some remaining =>
          obtain ⟨values, suffix⟩ := remaining
          simp only [decoded, Option.bind_some, continued, Option.some.injEq] at combined
          obtain ⟨rfl, rfl⟩ := combined
          obtain ⟨spelling, chunk, allowed⟩ := short_chunk decoded
          obtain ⟨later, laterSpelling, remains, pieces, laterAllowed⟩ := ih continued
            (fun c member => valid c (List.mem_cons_of_mem _ member))
          refine ⟨['\\', escape] ++ later, combineSpelling spelling laterSpelling,
            by rw [remains]; rfl, .prepend chunk pieces, ?_⟩
          intro canonical
          simp [allowed canonical, laterAllowed canonical, combineSpelling]
    · rename_i remainingFuel head tail notQuote _ notEscape notDangling fuelEq
      have sameFuel : fuel = remainingFuel := by omega
      subst remainingFuel
      split at read
      · contradiction
      · rename_i control
        cases continued : quoted canonical fuel tail with
        | none => simp [continued] at read
        | some remaining =>
          obtain ⟨values, suffix⟩ := remaining
          rw [continued] at read
          have pair : some (head :: values, suffix) = some (chars, rest) := read
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pair)
          have notSlash : head ≠ '\\' := by
            intro same
            subst head
            cases tail with
            | nil => exact notDangling rfl rfl
            | cons next rest => exact notEscape next rest rfl rfl
          have literal : LiteralCharacter head := ⟨by omega, notQuote, notSlash, valid head (by simp)⟩
          obtain ⟨later, spelling, remains, pieces, allowed⟩ := ih continued
            (fun c member => valid c (List.mem_cons_of_mem _ member))
          refine ⟨head :: later, spelling, by rw [remains]; rfl, ?_, allowed⟩
          have composed := ChunkedStringBody.prepend (.literal head literal) pieces
          cases spelling <;> exact composed

/-- An independently read quoted UTF-8 prefix satisfying the configured
decoded-byte budget and I-JSON scalar rules is accepted by the translated
parser in the same mode. -/
theorem parse_string_ready {extra : List U8}
    (read : readStringBody canonical fuel source = some (chars, rest))
    (valid : ∀ c ∈ chars, Rfc.InteroperableScalar c)
    (wire : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      ('"' :: source).flatMap String.utf8EncodeChar ++ extra.map (fun byte : U8 => UInt8.ofNat byte.val))
    (room : stringBytes chars ≤ limits.string_bytes_max.val) :
    ∃ ending first,
      parse.string input start limits (if canonical then .Canonical else .Alternate) = ok (.Ok ending) ∧
      start + 1#usize = ok first ∧ NameScalars input first chars ∧
      (input.val.drop ending.val).map (fun byte => UInt8.ofNat byte.val) =
        rest.flatMap String.utf8EncodeChar ++ extra.map (fun byte : U8 => UInt8.ofNat byte.val) := by
  obtain ⟨body, spelling, sourceEq, chunks, allowed⟩ := string_read_chunks read valid
  let suffix := stringSourceOctets rest ++ extra
  have full : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      ('"' :: body ++ ['"']).flatMap String.utf8EncodeChar ++ suffix.map (fun byte => UInt8.ofNat byte.val) := by
    rw [wire, sourceEq]
    simp [suffix, stringSourceOctets, List.flatMap_append, List.map_append, encoded_body_chars, List.append_assoc]
  obtain ⟨ending, parsed, endVal, ⟨first, advance, names⟩, _⟩ :=
    parse_chunked_string canonical body chars suffix chunks full allowed room
  have quoted : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      (34#u8 :: stringSourceOctets body ++ [34#u8]).map (fun byte => UInt8.ofNat byte.val) ++
        suffix.map (fun byte => UInt8.ofNat byte.val) := by
    rw [full]
    have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
    simp [stringSourceOctets, List.flatMap_append, encoded_body_chars, quote, List.append_assoc]
  have remaining := congrArg (List.drop ((stringSourceOctets body).length + 2)) quoted
  have size : ((34#u8 :: stringSourceOctets body ++ [34#u8]).map
      (fun byte => UInt8.ofNat byte.val)).length = (stringSourceOctets body).length + 2 := by simp
  rw [List.drop_left' size] at remaining
  refine ⟨ending, first, parsed, advance, names, ?_⟩
  simp only [← List.map_drop, List.drop_drop, ← Nat.add_assoc, ← endVal] at remaining
  simpa [suffix, stringSourceOctets, encoded_body_chars] using remaining

end JsonProtoSpec
