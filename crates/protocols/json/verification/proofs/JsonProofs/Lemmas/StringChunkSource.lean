module

public import JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.StringUtf8Body
import all JsonProofs.Lemmas.StringShortEscape
import all JsonProofs.Lemmas.StringSurrogate
import all JsonProofs.Lemmas.StringUnicodeEscape
import all JsonProofs.Lemmas.EscapeProgress

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem source_byte (read : lex.byte input position = ok (.Ok byte)) :
    input.val.drop position.val = byte :: input.val.drop (position.val + 1) := by
  obtain ⟨inside, found⟩ := byte_position read
  rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp found).2]

private theorem char_of_byte (byte : U8) : (Char.ofNat byte.val).toNat = byte.val := by
  have bound : byte.val < 256 := by scalar_tac
  have valid : byte.val.isValidChar := Or.inl (by omega)
  rw [Char.ofNat, dite_eq_left valid]
  rfl

private theorem octet_of_byte (byte : U8) : Runtime.octet byte.val = byte :=
  UScalar.eq_of_val_eq (Runtime.octet_value (by scalar_tac))

private structure QuadSource (input : Slice U8) (start : Usize) (unit : U32) where
  a : Char
  b : Char
  c : Char
  d : Char
  decoded : interfaceCodeUnit [a, b, c, d] = some unit.val
  wire : input.val.drop start.val = stringSourceOctets [a, b, c, d] ++
    input.val.drop (start.val + 4)

private theorem quad_source (input : Slice U8) (start : Usize) (unit : U32)
    (read : lex.hex_quad input start = ok (.Ok unit)) : Nonempty (QuadSource input start unit) := by
  have checked := hex_quad_spec input start
  rw [read, WP.spec_ok] at checked
  have room : start.val + 4 ≤ input.length := checked.1
  let octets := (input.val.drop start.val).take 4
  have size : octets.length = 4 := by
    simp only [octets, List.length_take, List.length_drop]
    change start.val + 4 ≤ input.val.length at room
    omega
  match parts : octets with
  | [a, b, c, d] =>
    let chars := [a, b, c, d].map (fun byte : U8 => Char.ofNat byte.val)
    have source : input.val.drop start.val = [a, b, c, d] ++ input.val.drop (start.val + 4) := by
      rw [← parts, ← List.drop_drop]
      exact (List.take_append_drop 4 _).symm
    have mapped : (input.val.drop start.val).map (·.val) =
        chars.map Char.toNat ++ (input.val.drop (start.val + 4)).map (·.val) := by
      simp only [source, List.map_append, chars, List.map_map, Function.comp_def, char_of_byte]
    have refined := hex_quad_refines input start chars _ mapped rfl
    rw [read, WP.spec_ok] at refined
    have decoded : interfaceCodeUnit chars = some unit.val := by
      cases result : interfaceCodeUnit chars with
      | none => simp [result, HexOutcome] at refined
      | some value =>
        have equal : unit.val = value := by simpa [result, HexOutcome] using refined
        rw [equal]
    have ascii : ∀ c ∈ chars, c.toNat ≤ 127 := codeUnit_ascii decoded
    have encoded : stringSourceOctets chars = [a, b, c, d] := by
      rw [ascii_source_octets ascii]
      simp only [chars, List.map_map, Function.comp_def, char_of_byte, octet_of_byte]
      rfl
    exact ⟨{ a := _, b := _, c := _, d := _, decoded := decoded, wire := encoded.symm ▸ source }⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at size

private structure UnicodeSource (input : Slice U8) (quad ending : Usize)
    (code : U32) (spelling : Spelling) where
  digits : List Char
  scalar : Char
  chunk : StringScalarChunk ('\\' :: 'u' :: digits) scalar spelling
  value : scalar.toNat = code.val
  source : input.val.drop quad.val = stringSourceOctets digits ++ input.val.drop ending.val

private theorem scalar_character (valid : InteroperableCode code) :
    Rfc.InteroperableScalar (codeCharacter code valid) := by
  simpa [Rfc.InteroperableScalar, codeCharacter_toNat code valid] using valid.2

private theorem unicode_unit_last (digits : QuadSource input quad code) :
    (input.val[quad.val + 3]?).map (·.val) = some digits.d.toNat := by
  have ascii := codeUnit_ascii digits.decoded
  have octets := ascii_source_octets ascii
  have indexed := congrArg (fun bytes : List U8 => bytes[3]?) (digits.wire.trans
    (congrArg (· ++ input.val.drop (quad.val + 4)) octets))
  rw [List.getElem?_drop] at indexed
  have value : (Runtime.octet digits.d.toNat).val = digits.d.toNat :=
    Runtime.octet_value ((ascii _ (by simp)).trans_lt (by decide))
  simpa [value] using congrArg (Option.map (fun byte : U8 => byte.val)) indexed

private theorem unicode_source_of_unit (u : UnicodeUnitOk input quad ending code spelling) :
    Nonempty (UnicodeSource input quad ending code spelling) := by
  obtain ⟨digits⟩ := quad_source input quad code u.quad_ok
  obtain ⟨byte, atLast, spEval⟩ := u.last_byte
  have wire := unicode_unit_last digits
  rw [atLast] at wire
  have byteEq : byte.val = digits.d.toNat := Option.some.inj wire
  have spEq := ok_injective (spEval.symm.trans (unicode_escape_spelling_refines code byte digits.d byteEq))
  rw [spEq]
  let scalar := codeCharacter code u.valid
  have value : scalar.toNat = code.val := codeCharacter_toNat code u.valid
  exact ⟨{ digits := [digits.a, digits.b, digits.c, digits.d]
           scalar := scalar
           chunk := by
             rw [← value]
             exact .unicode_unit (value.symm ▸ digits.decoded) (scalar_character u.valid)
           value := value
           source := by rw [u.ending_val]; exact digits.wire }⟩

private theorem unicode_source_of_surrogate (s : UnicodeSurrogateOk input quad ending code spelling) :
    Nonempty (UnicodeSource input quad ending code spelling) := by
  obtain ⟨lead⟩ := quad_source input quad s.high s.quad_ok
  have p := s.pair_ok
  obtain ⟨trail⟩ := quad_source input p.low_start p.low p.low_quad
  rw [p.spelling_eq]
  let highWire := [lead.a, lead.b, lead.c, lead.d]
  let lowWire := [trail.a, trail.b, trail.c, trail.d]
  let scalar := codeCharacter code p.valid
  have value : scalar.toNat = code.val := codeCharacter_toNat code p.valid
  have tailWire : input.val.drop s.after.val = 92#u8 :: 117#u8 :: input.val.drop p.low_start.val := by
    rw [source_byte p.slash, ← p.second_val, source_byte p.second_u]
    have h1 := p.second_val; have h2 := p.low_start_val
    rw [show p.second.val + 1 = p.low_start.val by omega]
  have endVal : ending.val = p.low_start.val + 4 := by
    have := p.ending_val; have := p.low_start_val; omega
  exact ⟨{ digits := highWire ++ ['\\', 'u'] ++ lowWire
           scalar := scalar
           chunk := .surrogate_pair lead.decoded trail.decoded ⟨s.high_lower, p.high_lt⟩ p.low_range
             (value.trans p.scalar_val) (scalar_character p.valid)
           value := value
           source := by
             have leadWire := lead.wire
             have lowWireSource := trail.wire
             rw [← s.after_val, tailWire, lowWireSource] at leadWire
             rw [endVal, leadWire]
             have markers : stringSourceOctets ['\\', 'u'] = [92#u8, 117#u8] := by decide
             simp only [stringSourceOctets, List.flatMap_append] at markers ⊢
             rw [markers]
             simp [highWire, lowWire, List.append_assoc] }⟩

private structure ScalarSource (input : Slice U8) (start ending : Usize)
    (code : U32) (spelling : Spelling) where
  wire : List Char
  scalar : Char
  chunk : StringScalarChunk wire scalar spelling
  value : scalar.toNat = code.val
  source : input.val.drop start.val = stringSourceOctets wire ++ input.val.drop ending.val

private theorem short_source_from_entry
    (slash : lex.byte input start = ok (.Ok 92#u8)) (afterSlash : marker.val = start.val + 1)
    (s : EscapeShortOk input marker ending code spelling) :
    Nonempty (ScalarSource input start ending code spelling) := by
  have build {wire scalar : Char} (meaning : ShortEscapeMeaning wire scalar spelling)
      (wireValue : wire.toNat = s.byte.val) (scalarValue : scalar.toNat = code.val) :
      Nonempty (ScalarSource input start ending code spelling) := by
    refine ⟨{ wire := ['\\', wire]
              scalar := scalar
              chunk := .short meaning
              value := scalarValue
              source := ?_ }⟩
    rw [source_byte slash, ← afterSlash, source_byte s.read, ← s.ending_val]
    have ascii : s.byte.val ≤ 127 := wireValue ▸ short_escape_ascii meaning
    have encodedSlash : Runtime.octet 92 = 92#u8 := by decide
    simp [stringSourceOctets, Runtime.utf8Bytes, wireValue, ascii, octet_of_byte, encodedSlash]
  rcases s.entry with ⟨hb, hc, hs⟩ | ⟨hb, hc, hs⟩ | ⟨hb, hc, hs⟩ | ⟨hb, hc, hs⟩ |
    ⟨hb, hc, hs⟩ | ⟨hb, hc, hs⟩ | ⟨hb, hc, hs⟩ | ⟨hb, hc, hs⟩
  · subst hs; exact build (wire := '"') (scalar := '"') (Or.inl ⟨rfl, rfl⟩) (by rw [hb]; decide) (by rw [hc]; decide)
  · subst hs; exact build (wire := '\\') (scalar := '\\') (Or.inl ⟨rfl, rfl⟩) (by rw [hb]; decide) (by rw [hc]; decide)
  · subst hs; exact build (wire := '/') (scalar := '/') (Or.inr ⟨rfl, rfl, rfl⟩) (by rw [hb]; decide) (by rw [hc]; decide)
  · subst hs; exact build (wire := 'b') (scalar := Char.ofNat 8) (Or.inl ⟨rfl, rfl⟩) (by rw [hb]; decide) (by rw [hc]; decide)
  · subst hs; exact build (wire := 't') (scalar := Char.ofNat 9) (Or.inl ⟨rfl, rfl⟩) (by rw [hb]; decide) (by rw [hc]; decide)
  · subst hs; exact build (wire := 'n') (scalar := Char.ofNat 10) (Or.inl ⟨rfl, rfl⟩) (by rw [hb]; decide) (by rw [hc]; decide)
  · subst hs; exact build (wire := 'f') (scalar := Char.ofNat 12) (Or.inl ⟨rfl, rfl⟩) (by rw [hb]; decide) (by rw [hc]; decide)
  · subst hs; exact build (wire := 'r') (scalar := Char.ofNat 13) (Or.inl ⟨rfl, rfl⟩) (by rw [hb]; decide) (by rw [hc]; decide)

private theorem scalar_source (read : lex.byte input start = ok (.Ok byte))
    (evaluated : lex.scalar_at input start = ok (.Ok (ending, code, spelling))) :
    Nonempty (ScalarSource input start ending code spelling) := by
  by_cases escaped : byte = 92#u8
  · subst byte
    obtain ⟨marker, advance, offset⟩ := ascii_one read
    have checked := escape_at_of_ok input marker
    rw [← scalar_at_escape input start marker read advance, evaluated, WP.spec_ok] at checked
    cases checked with
    | inl h =>
      obtain ⟨shortOk⟩ := h
      exact short_source_from_entry read offset shortOk
    | inr h =>
      obtain ⟨unicodeOk⟩ := h
      have ⟨opened⟩ : Nonempty (UnicodeSource input unicodeOk.quad ending code spelling) := by
        cases unicodeOk.decoded with
        | inl unitOk => exact unicode_source_of_unit unitOk
        | inr hSur =>
          obtain ⟨surOk⟩ := hSur
          exact unicode_source_of_surrogate surOk
      exact ⟨{ wire := '\\' :: 'u' :: opened.digits
               scalar := opened.scalar
               chunk := opened.chunk
               value := opened.value
               source := by
                 rw [source_byte read, ← offset, source_byte unicodeOk.read_u,
                   ← unicodeOk.quad_val, opened.source]
                 rfl }⟩
  · have rawSrc := scalar_at_raw_source evaluated read escaped
    obtain ⟨suffix, exactSource⟩ := rawSrc.wire
    have checked := scalar_at_progress input start
    rw [evaluated, WP.spec_ok] at checked
    obtain ⟨checked⟩ := checked
    have valid : InteroperableCode code := checked.interoperable
    let scalar := codeCharacter code valid
    have same : scalar.toNat = code.val := codeCharacter_toNat code valid
    have literal : LiteralCharacter scalar :=
      ⟨by have := rawSrc.lower; omega,
        fun eq => rawSrc.not_quote (same.symm.trans (congrArg Char.toNat eq)),
        fun eq => rawSrc.not_slash (same.symm.trans (congrArg Char.toNat eq)),
        scalar_character valid⟩
    have rest : input.val.drop ending.val = suffix := by
      rw [rawSrc.advance, ← List.drop_drop, exactSource, List.drop_left]
    rw [rawSrc.canonical]
    exact ⟨{ wire := [scalar]
             scalar := scalar
             chunk := .literal _ literal
             value := same
             source := by simpa [stringSourceOctets, same, rest] using exactSource }⟩

/-- Chunked source decomposition of a translated string body. -/
structure SourceChunksOk (input : Slice U8) (start ending : Usize) (codes : List U32)
    (spelling : Spelling) where
  wire : List Char
  chars : List Char
  chunks : ChunkedStringBody wire chars spelling
  meaning : chars.map Char.toNat = codes.map (·.val)
  tail : input.val.drop start.val = stringSourceOctets wire ++ 34#u8 :: input.val.drop ending.val

/-- Every successful translated string body provides a composition of
independent scalar fragments, with the exact consumed bytes and spelling. -/
theorem StringBody.source_chunks (body : StringBody input start ending codes bytes spelling) :
    Nonempty (SourceChunksOk input start ending codes spelling) := by
  induction body with
  | close read advance =>
    obtain ⟨_, next, offset⟩ := ascii_one read
    have same := ok_injective (advance.symm.trans next)
    rw [← same] at offset
    exact
      ⟨{ wire := []
         chars := []
         chunks := .empty
         meaning := rfl
         tail := by simpa [stringSourceOctets, offset] using source_byte read }⟩
  | @scalar position byte next code spelling width ending codes bytes later
      read _ evaluated _ _ ih =>
    obtain ⟨source⟩ := scalar_source read evaluated
    obtain ⟨ih⟩ := ih
    exact
      ⟨{ wire := source.wire ++ ih.wire
         chars := source.scalar :: ih.chars
         chunks := .prepend source.chunk ih.chunks
         meaning := by simp [source.value, ih.meaning]
         tail := by
           rw [source.source, ih.tail]
           simp [stringSourceOctets, List.flatMap_append, List.append_assoc] }⟩

private theorem StringBody.ending_in_bounds (body : StringBody input start ending codes bytes spelling) :
    ending.val ≤ input.length := by
  induction body with
  | close read advance =>
    obtain ⟨inside, _⟩ := byte_position read
    obtain ⟨_, next, offset⟩ := ascii_one read
    have same := ok_injective (advance.symm.trans next)
    rw [← same] at offset
    omega
  | scalar _ _ _ _ _ ih => exact ih

/-- Witness for a translated `parse.string` success paired with its independent
wire characters, decoded scalars, and tokenizer agreement. -/
structure ParsedStringSource (canonical : Bool) (input : Slice U8) (start ending : Usize)
    (limits : fictionet_proto_json.Limits) where
  wire : List Char
  chars : List Char
  first : Usize
  advance : start + 1#usize = ok first
  names : NameScalars input first chars
  budget : stringBytes chars ≤ limits.string_bytes_max.val
  utf8_prefix : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
    ('"' :: wire ++ ['"']).flatMap String.utf8EncodeChar ++
      (input.val.drop ending.val).map (fun byte => UInt8.ofNat byte.val)
  ending_val : ending.val = start.val + (stringSourceOctets wire).length + 2
  tokenized : ∀ rest fuel, wire.length < fuel →
    readStringBody canonical fuel (wire ++ '"' :: rest) = some (chars, rest)

/-- A successful translated quoted-string read consumes an exact UTF-8
prefix. The independent reader gives it the same meaning with any remaining
source characters. Canonical mode also establishes canonical spelling. -/
theorem parse_string_source_tokens
    (parsed : parse.string input start limits (if canonical then .Canonical else .Alternate) =
      ok (.Ok ending)) :
    Nonempty (ParsedStringSource canonical input start ending limits) := by
  have checked : ∃ actual, (canonical = true → actual = .Canonical) ∧
      Nonempty (QuotedBody input start ending limits.string_bytes_max actual) := by
    cases canonical
    · obtain ⟨actual, body⟩ := (parse_general_string_iff ..).mp parsed
      exact ⟨actual, by simp, body⟩
    · exact ⟨.Canonical, fun _ => rfl, (parse_canonical_string_iff ..).mp parsed⟩
  obtain ⟨actual, allowed, ⟨q⟩⟩ := checked
  obtain ⟨sc⟩ := q.body.source_chunks
  obtain ⟨decoded, names, agreement, _⟩ := q.body.name_scalars
  have same : decoded = sc.chars := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
    (agreement.trans sc.meaning.symm)
  obtain ⟨_, firstStep, offset⟩ := ascii_one q.opening
  have next := ok_injective (q.advance.symm.trans firstStep)
  rw [← next] at offset
  have source := source_byte q.opening
  rw [← offset, sc.tail] at source
  have spanLength := congrArg List.length source
  simp only [List.length_drop, List.length_cons, List.length_append] at spanLength
  have lastFits := q.body.ending_in_bounds
  have startFits := q.body.work.1
  change ending.val ≤ input.val.length at lastFits
  exact
    ⟨{ wire := sc.wire
       chars := sc.chars
       first := q.first
       advance := q.advance
       names := same ▸ names
       budget := (q.body.decoded_bytes sc.meaning).le.trans q.fits
       utf8_prefix := by
         rw [source]
         have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
         simp [stringSourceOctets, List.flatMap_append, encoded_body_chars, quote, List.append_assoc]
       ending_val := by omega
       tokenized := fun _ _ enough => sc.chunks.tokenized allowed enough }⟩

end JsonProtoSpec
