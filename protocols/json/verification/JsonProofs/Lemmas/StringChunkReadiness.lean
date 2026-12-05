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

private structure CodeUnitRead (wire : List Char) (value : Nat) (rest : List Char) where
  a : Char
  b : Char
  c : Char
  d : Char
  wire_eq : wire = a :: b :: c :: d :: rest
  unit_eq : interfaceCodeUnit [a, b, c, d] = some value

private theorem codeUnit_read
    (read : codeUnit wire = some (value, rest)) :
    Nonempty (CodeUnitRead wire value rest) := by
  unfold codeUnit at read
  split at read
  · rename_i a b c d tail
    cases ha : generalHex a <;> cases hb : generalHex b <;>
      cases hc : generalHex c <;> cases hd : generalHex d <;>
        simp [ha, hb, hc, hd] at read
    exact
      ⟨{ a := a
         b := b
         c := c
         d := d
         wire_eq := by rw [read.2]
         unit_eq := by simp [interfaceCodeUnit, codeUnit, ha, hb, hc, hd, read.1] }⟩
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
  obtain ⟨d⟩ := codeUnit_digits read
  have := digitBound d.ha
  have := digitBound d.hb
  have := digitBound d.hc
  have := digitBound d.hd
  have := d.value_eq
  omega

private theorem char_of_validNat (valid : Char.isValidCharNat value) : (Char.ofNat value).toNat = value := by
  have check : Nat.isValidChar value := valid
  rw [Char.ofNat, dite_eq_left check]
  rfl

private theorem canonical_unicode_chunk
    (read : canonicalUnicodeEscape wire = some (scalar, rest))
    (valid : Rfc.InteroperableScalar scalar) :
    ∃ digits, wire = digits ++ rest ∧ StringScalarChunk ('\\' :: 'u' :: digits) scalar .Canonical := by
  obtain ⟨rec⟩ := canonicalUnicodeEscape_recognized read
  have wireEq := rec.input_eq
  have code := rec.code_unit
  have spelling := rec.canonical
  obtain ⟨u⟩ := codeUnit_read ((congrArg codeUnit wireEq).symm.trans code)
  have eqWire := u.wire_eq
  have ⟨ha, hb, hc, hd⟩ : '0' = u.a ∧ '0' = u.b ∧ rec.hi = u.c ∧ rec.lo = u.d := by
    simpa using eqWire
  have listEq : ['0', '0', rec.hi, rec.lo] = [u.a, u.b, u.c, u.d] := by
    simp only [List.cons.injEq, and_true]
    exact ⟨ha, hb, hc, hd⟩
  have unit : interfaceCodeUnit ['0', '0', rec.hi, rec.lo] = some rec.value :=
    (congrArg interfaceCodeUnit listEq).trans u.unit_eq
  have small : rec.value < 32 := by
    unfold unicodeEscapeSpelling at spelling
    split at spelling <;> first | exact (‹_ ∧ _ ∧ _›).1 | contradiction
  have charVal : (Char.ofNat rec.value).toNat = rec.value := char_of_validNat (Or.inl (by omega))
  have unitVal : interfaceCodeUnit ['0', '0', rec.hi, rec.lo] = some (Char.ofNat rec.value).toNat := by
    rw [charVal]
    exact unit
  have given := canonicalUnicodeEscape_unit (rest := rest) unitVal (by rw [charVal]; exact spelling)
  have scalarEq : Char.ofNat rec.value = scalar :=
    congrArg Prod.fst (Option.some.inj (given.symm.trans ((congrArg canonicalUnicodeEscape wireEq).symm.trans read)))
  refine ⟨['0', '0', rec.hi, rec.lo], wireEq, ?_⟩
  have scalarVal : scalar.toNat = rec.value := scalarEq ▸ charVal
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
    obtain ⟨u1⟩ := codeUnit_read firstRead
    simp only [firstRead, Option.bind_eq_bind, Option.bind_some] at read
    by_cases bmp : high < 55296 ∨ high ≥ 57344
    · rw [ite_eq_left (show (decide (high < 55296) || decide (high ≥ 57344)) = true by simpa using bmp)] at read
      have pair := Option.some.inj read
      have scalarEq : Char.ofNat high = scalar := congrArg Prod.fst pair
      have tailEq : tail = rest := congrArg Prod.snd pair
      have bound := codeUnit_in_range u1.unit_eq
      have highValid : Char.isValidCharNat high := by
        rcases bmp with smaller | larger
        · exact Or.inl smaller
        · exact Or.inr ⟨larger, by omega⟩
      have scalarVal : scalar.toNat = high := scalarEq ▸ char_of_validNat highValid
      exact ⟨[u1.a, u1.b, u1.c, u1.d], unicodeEscapeSpelling scalar.toNat u1.d, tailEq ▸ u1.wire_eq,
        .unicode_unit (scalarVal.symm ▸ u1.unit_eq) valid⟩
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
            obtain ⟨u2⟩ := codeUnit_read secondRead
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
              exact ⟨[u1.a, u1.b, u1.c, u1.d, '\\', 'u', u2.a, u2.b, u2.c, u2.d], .Alternate,
                u1.wire_eq.trans (congrArg (fun t => u1.a :: u1.b :: u1.c :: u1.d :: '\\' :: 'u' :: t)
                  (u2.wire_eq.trans (congrArg (fun s => u2.a :: u2.b :: u2.c :: u2.d :: s) suffixEq))),
                .surrogate_pair u1.unit_eq u2.unit_eq rangeHigh rangeLow scalarVal valid⟩
        · contradiction

private structure UnicodeChunkOk (canonical : Bool) (source rest : List Char) (scalar : Char) where
  digits : List Char
  spelling : Spelling
  source_eq : source = digits ++ rest
  chunk : StringScalarChunk ('\\' :: 'u' :: digits) scalar spelling
  allowed : canonical = true → spelling = .Canonical

private theorem unicode_chunk
    (read : (if canonical then canonicalUnicodeEscape source else unicodeEscape source) = some (scalar, rest))
    (valid : Rfc.InteroperableScalar scalar) :
    Nonempty (UnicodeChunkOk canonical source rest scalar) := by
  cases canonical
  · obtain ⟨digits, spelling, wire, chunk⟩ := general_unicode_chunk read valid
    exact ⟨{ digits := digits, spelling := spelling, source_eq := wire, chunk := chunk, allowed := by simp }⟩
  · obtain ⟨digits, wire, chunk⟩ := canonical_unicode_chunk read valid
    exact ⟨{ digits := digits, spelling := .Canonical, source_eq := wire, chunk := chunk, allowed := fun _ => rfl }⟩

private theorem short_chunk
    (read : (if !canonical && escape = '/' then some '/' else shortEscape escape) = some scalar) :
    ∃ spelling, StringScalarChunk ['\\', escape] scalar spelling ∧ (canonical = true → spelling = .Canonical) := by
  split at read
  · rename_i solidus
    have allowed : canonical = false ∧ escape = '/' := by simpa using solidus
    have scalarEq : '/' = scalar := Option.some.inj read
    exact ⟨.Alternate, .short (Or.inr ⟨rfl, allowed.2, scalarEq.symm⟩), by simp [allowed.1]⟩
  · exact ⟨.Canonical, .short (Or.inl ⟨rfl, read⟩), fun _ => rfl⟩

/-- Witness decomposing an independent string read into certified scalar chunks. -/
structure StringReadChunks (canonical : Bool) (source chars rest : List Char) where
  wire : List Char
  spelling : Spelling
  source_eq : source = wire ++ '"' :: rest
  chunks : ChunkedStringBody wire chars spelling
  allowed : canonical = true → spelling = .Canonical

/-- An independent string read whose decoded scalars satisfy I-JSON
provides certified fragments and an exact closing quote. -/
theorem string_read_chunks
    (read : readStringBody canonical fuel source = some (chars, rest))
    (valid : ∀ c ∈ chars, Rfc.InteroperableScalar c) :
    Nonempty (StringReadChunks canonical source chars rest) := by
  induction fuel generalizing source chars rest with
  | zero => cases read
  | succ fuel ih =>
    rw [readStringBody, quoted.eq_def] at read
    split at read
    all_goals try contradiction
    · have pair := Option.some.inj read
      cases pair
      exact ⟨{ wire := [], spelling := .Canonical, source_eq := rfl, chunks := .empty, allowed := fun _ => rfl }⟩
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
          obtain ⟨u⟩ := unicode_chunk decoded (valid head (by simp))
          obtain ⟨tailRes⟩ := ih continued (fun c member => valid c (List.mem_cons_of_mem _ member))
          exact
            ⟨{ wire := ('\\' :: 'u' :: u.digits) ++ tailRes.wire
               spelling := combineSpelling u.spelling tailRes.spelling
               source_eq := by simp [u.source_eq, tailRes.source_eq, List.append_assoc]
               chunks := .prepend u.chunk tailRes.chunks
               allowed := fun isCanonical => by
                 simp [u.allowed isCanonical, tailRes.allowed isCanonical, combineSpelling] }⟩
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
          obtain ⟨tailRes⟩ := ih continued (fun c member => valid c (List.mem_cons_of_mem _ member))
          exact
            ⟨{ wire := ['\\', escape] ++ tailRes.wire
               spelling := combineSpelling spelling tailRes.spelling
               source_eq := congrArg (['\\', escape] ++ ·) tailRes.source_eq
               chunks := .prepend chunk tailRes.chunks
               allowed := fun isCanonical => by
                 simp [allowed isCanonical, tailRes.allowed isCanonical, combineSpelling] }⟩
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
          obtain ⟨tailRes⟩ := ih continued (fun c member => valid c (List.mem_cons_of_mem _ member))
          exact
            ⟨{ wire := head :: tailRes.wire
               spelling := tailRes.spelling
               source_eq := congrArg (List.cons head) tailRes.source_eq
               chunks := by
                 have composed := ChunkedStringBody.prepend (.literal head literal) tailRes.chunks
                 cases h : tailRes.spelling <;> simpa [h, combineSpelling] using composed
               allowed := tailRes.allowed }⟩

structure ParseStringReady (canonical : Bool) (input : Slice U8) (start : Usize)
    (limits : fictionet_proto_json.Limits) (chars rest : List Char) (extra : List U8)
    (ending first : Usize) : Prop where
  parsed : parse.string input start limits (if canonical then .Canonical else .Alternate) = ok (.Ok ending)
  advance : start + 1#usize = ok first
  names : NameScalars input first chars
  remaining : (input.val.drop ending.val).map (fun byte => UInt8.ofNat byte.val) =
    rest.flatMap String.utf8EncodeChar ++ extra.map (fun byte : U8 => UInt8.ofNat byte.val)

/-- An independently read quoted UTF-8 prefix satisfying the configured
decoded-byte budget and I-JSON scalar rules is accepted by the translated
parser in the same mode. -/
theorem parse_string_ready {extra : List U8}
    (read : readStringBody canonical fuel source = some (chars, rest))
    (valid : ∀ c ∈ chars, Rfc.InteroperableScalar c)
    (wire : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      ('"' :: source).flatMap String.utf8EncodeChar ++ extra.map (fun byte : U8 => UInt8.ofNat byte.val))
    (room : stringBytes chars ≤ limits.string_bytes_max.val) :
    ∃ ending first, ParseStringReady canonical input start limits chars rest extra ending first := by
  obtain ⟨src⟩ := string_read_chunks read valid
  let suffix := stringSourceOctets rest ++ extra
  have full : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      ('"' :: src.wire ++ ['"']).flatMap String.utf8EncodeChar ++ suffix.map (fun byte => UInt8.ofNat byte.val) := by
    rw [wire]
    conv_lhs => rw [src.source_eq]
    simp [suffix, stringSourceOctets, List.flatMap_append, List.map_append, encoded_body_chars, List.append_assoc]
  obtain ⟨parsed⟩ :=
    parse_chunked_string canonical src.wire chars suffix src.chunks full src.allowed room
  have endVal := parsed.endVal
  have quoted : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      (34#u8 :: stringSourceOctets src.wire ++ [34#u8]).map (fun byte => UInt8.ofNat byte.val) ++
        suffix.map (fun byte => UInt8.ofNat byte.val) := by
    rw [full]
    have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
    simp [stringSourceOctets, List.flatMap_append, encoded_body_chars, quote, List.append_assoc]
  have remaining := congrArg (List.drop ((stringSourceOctets src.wire).length + 2)) quoted
  have size : ((34#u8 :: stringSourceOctets src.wire ++ [34#u8]).map
      (fun byte => UInt8.ofNat byte.val)).length = (stringSourceOctets src.wire).length + 2 := by simp
  rw [List.drop_left' size] at remaining
  exact ⟨parsed.ending, parsed.first, {
    parsed := parsed.parsed
    advance := parsed.advance
    names := parsed.names
    remaining := by
      simp only [← List.map_drop, List.drop_drop, ← Nat.add_assoc, ← endVal] at remaining
      simpa [suffix, stringSourceOctets, encoded_body_chars] using remaining
  }⟩

end JsonProtoSpec
