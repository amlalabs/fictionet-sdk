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
  obtain ⟨a, b, c, d, parts⟩ : ∃ a b c d, octets = [a, b, c, d] := by
    obtain ⟨a, tail, first, three⟩ := List.length_eq_succ_iff.mp size
    obtain ⟨b, tail, second, two⟩ := List.length_eq_succ_iff.mp three
    obtain ⟨c, tail, third, one⟩ := List.length_eq_succ_iff.mp two
    obtain ⟨d, tail, fourth, empty⟩ := List.length_eq_succ_iff.mp one
    exact ⟨a, b, c, d, by rw [← first, ← second, ← third, ← fourth, List.length_eq_zero_iff.mp empty]⟩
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
  exact ⟨⟨_, _, _, _, decoded, encoded.symm ▸ source⟩⟩

private theorem quad_source_spec (input : Slice U8) (start : Usize) :
    WP.spec (lex.hex_quad input start) (fun result =>
      match result with
      | .Ok unit => start.val + 4 ≤ input.length ∧ Nonempty (QuadSource input start unit)
      | .Err _ => True) := by
  have checked := hex_quad_spec input start
  cases read : lex.hex_quad input start with
  | div => simp [read] at checked
  | vis _ _ => simp [read] at checked
  | ret result =>
    rw [read, WP.spec_ok] at checked
    rw [WP.spec_ok]
    cases result with
    | Err _ => trivial
    | Ok unit => exact ⟨checked.1, quad_source input start unit read⟩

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

private theorem unicode_unit_source (input : Slice U8) (quad ending : Usize) (code : U32)
    (digits : QuadSource input quad code) (endVal : ending.val = quad.val + 4)
    (valid : InteroperableCode code) :
    Nonempty (UnicodeSource input quad ending code (unicodeEscapeSpelling code.val digits.d)) := by
  let scalar := codeCharacter code valid
  have value : scalar.toNat = code.val := codeCharacter_toNat code valid
  refine ⟨⟨[digits.a, digits.b, digits.c, digits.d], scalar, ?_, value, ?_⟩⟩
  · rw [← value]
    exact .unicode_unit (value.symm ▸ digits.decoded) (scalar_character valid)
  · rw [endVal]
    exact digits.wire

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

private def UnicodeResult (input : Slice U8) (quad : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Ok (ending, code, spelling) => Nonempty (UnicodeSource input quad ending code spelling)
  | .Err _ => True

private theorem surrogate_unicode_source {input : Slice U8} {quad start ending : Usize} {high low code : U32}
    (lead : QuadSource input quad high) (trail : QuadSource input lowStart low)
    (startVal : start.val = quad.val + 4)
    (endVal : ending.val = lowStart.val + 4)
    (tailWire : input.val.drop start.val = 92#u8 :: 117#u8 :: input.val.drop lowStart.val)
    (highRange : 55296 ≤ high.val ∧ high.val < 56320) (lowRange : 56320 ≤ low.val ∧ low.val ≤ 57343)
    (codeVal : code.val = surrogateScalar high.val low.val) (valid : InteroperableCode code) :
    Nonempty (UnicodeSource input quad ending code .Alternate) := by
  let highWire := [lead.a, lead.b, lead.c, lead.d]
  let lowWire := [trail.a, trail.b, trail.c, trail.d]
  let scalar := codeCharacter code valid
  have value : scalar.toNat = code.val := codeCharacter_toNat code valid
  refine ⟨⟨highWire ++ ['\\', 'u'] ++ lowWire, scalar, ?_, value, ?_⟩⟩
  · exact .surrogate_pair lead.decoded trail.decoded highRange lowRange
      (value.trans codeVal) (scalar_character valid)
  · have leadWire := lead.wire
    have lowWireSource := trail.wire
    rw [← startVal, tailWire, lowWireSource] at leadWire
    rw [endVal, leadWire]
    have markers : stringSourceOctets ['\\', 'u'] = [92#u8, 117#u8] := by decide
    simp only [stringSourceOctets, List.flatMap_append] at markers ⊢
    rw [markers]
    simp [highWire, lowWire, List.append_assoc]

private theorem surrogate_source_spec (input : Slice U8) (quad start : Usize) (high : U32)
    (lead : QuadSource input quad high) (startVal : start.val = quad.val + 4)
    (highLower : 55296 ≤ high.val) :
    WP.spec (lex.surrogate_pair input start high) (UnicodeResult input quad) := by
  unfold lex.surrogate_pair
  split
  · simp [UnicodeResult]
  · rename_i highUpper
    dsimp only
    split
    · simp [UnicodeResult]
    · rename_i inBounds
      have inside : start.val < input.length := by scalar_tac
      have bound := input.length_ineq
      apply WP.spec_bind (Slice.index_usize_spec input start inside)
      intro slash indexedSlash
      split
      · simp [UnicodeResult]
      · rename_i isSlash
        have slashEq : slash = 92#u8 := UScalar.eq_of_val_eq (by simpa using isSlash)
        apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
        intro second advanced
        have secondVal : second.val = start.val + 1 := advanced
        by_cases secondInside : second.val < input.length
        · rw [lexerByteInBounds input second secondInside]
          simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          split
          · simp [UnicodeResult]
          · rename_i marked
            have markerEq : input.val[second.val] = 117#u8 :=
              UScalar.eq_of_val_eq (by simpa using marked)
            apply WP.spec_bind (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
            intro lowStart next
            have lowVal : lowStart.val = start.val + 2 := next
            have tailWire : input.val.drop start.val =
                92#u8 :: 117#u8 :: input.val.drop lowStart.val := by
              rw [source_byte (slashEq ▸ indexedSlash ▸ lexerByteInBounds input start inside),
                ← secondVal, source_byte (markerEq ▸ lexerByteInBounds input second secondInside)]
              rw [show second.val + 1 = lowStart.val by omega]
            apply WP.spec_bind (quad_source_spec input lowStart)
            intro lowResult checked
            cases lowResult with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, UnicodeResult]
            | Ok low =>
              obtain ⟨room, ⟨trail⟩⟩ := checked
              simp only [bind_ok, Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv]
              split
              · simp [UnicodeResult]
              · rename_i lowRange
                apply WP.spec_bind (U32.sub_spec (x := high) (y := 55296#u32) (by scalar_tac))
                intro highOffset highSpec
                apply WP.spec_bind (U32.mul_spec (x := highOffset) (y := 1024#u32) (by scalar_tac))
                intro shifted shiftedSpec
                apply WP.spec_bind (U32.add_spec (x := 65536#u32) (y := shifted) (by scalar_tac))
                intro plane planeSpec
                apply WP.spec_bind (U32.sub_spec (x := low) (y := 56320#u32) (by scalar_tac))
                intro lowOffset lowSpec
                apply WP.spec_bind (U32.add_spec (x := plane) (y := lowOffset) (by scalar_tac))
                intro scalar codeSpec
                apply WP.spec_bind (lexer_validate_scalar_spec scalar)
                intro validated valid
                cases validated with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, UnicodeResult]
                | Ok _ =>
                  simp only [bind_ok]
                  apply WP.spec_bind (Usize.add_spec (x := start) (y := 6#usize) (by scalar_tac))
                  intro ending endingSpec
                  rw [WP.spec_ok]
                  have endVal : ending.val = start.val + 6 := endingSpec
                  exact surrogate_unicode_source lead trail startVal (by omega) tailWire
                    ⟨highLower, by scalar_tac⟩ ⟨by scalar_tac, by scalar_tac⟩
                    (by unfold surrogateScalar; scalar_tac) valid
        · rw [lexerByteOutOfBounds input second (Nat.le_of_not_gt secondInside)]
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, UnicodeResult]

private theorem unicode_source_spec (input : Slice U8) (quad : Usize) :
    WP.spec (lex.unicode_escape input quad) (UnicodeResult input quad) := by
  unfold lex.unicode_escape
  apply WP.spec_bind (quad_source_spec input quad)
  intro result checked
  cases result with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, UnicodeResult]
  | Ok code =>
    obtain ⟨room, ⟨digits⟩⟩ := checked
    have bound := input.length_ineq
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (Usize.add_spec (x := quad) (y := 4#usize) (by scalar_tac))
    intro ending advanced
    have endVal : ending.val = quad.val + 4 := advanced
    simp only [lex.is_surrogate, bind_ok, Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv]
    split
    · rename_i surrogate
      exact surrogate_source_spec input quad ending code digits endVal surrogate.1
    · apply WP.spec_bind (lexer_validate_scalar_spec code)
      intro validated valid
      cases validated with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, UnicodeResult]
      | Ok _ =>
        simp only [bind_ok]
        apply WP.spec_bind (Usize.sub_spec (x := ending) (y := 1#usize) (by scalar_tac))
        intro last previous
        have lastVal : last.val = quad.val + 3 := by scalar_tac
        have inside : last.val < input.length := by omega
        apply WP.spec_bind (Slice.index_usize_spec input last inside)
        intro byte indexed
        have wire := unicode_unit_last digits
        rw [← lastVal, List.getElem?_eq_getElem inside, ← indexed] at wire
        rw [unicode_escape_spelling_refines code byte digits.d (Option.some.inj wire), bind_ok, WP.spec_ok]
        exact unicode_unit_source input quad ending code digits endVal valid

private structure ScalarSource (input : Slice U8) (start ending : Usize)
    (code : U32) (spelling : Spelling) where
  wire : List Char
  scalar : Char
  chunk : StringScalarChunk wire scalar spelling
  value : scalar.toNat = code.val
  source : input.val.drop start.val = stringSourceOctets wire ++ input.val.drop ending.val

private def ScalarSourceResult (input : Slice U8) (start : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Ok (ending, code, spelling) => Nonempty (ScalarSource input start ending code spelling)
  | .Err _ => True

private theorem short_source_spec (input : Slice U8) (start marker : Usize) (byte : U8)
    {code : U32}
    (read : lex.byte input marker = ok (.Ok byte)) (afterSlash : marker.val = start.val + 1)
    (slash : lex.byte input start = ok (.Ok 92#u8)) (inside : marker.val < input.length)
    (meaning : ShortEscapeMeaning wire scalar spelling) (wireValue : wire.toNat = byte.val)
    (scalarValue : scalar.toNat = code.val) :
    WP.spec (do
      let ending ← marker + 1#usize
      ok (core.result.Result.Ok (ending, code, spelling))) (ScalarSourceResult input start) := by
  have bound := input.length_ineq
  apply WP.spec_bind (Usize.add_spec (x := marker) (y := 1#usize) (by scalar_tac))
  intro ending advanced
  have endVal : ending.val = marker.val + 1 := advanced
  rw [WP.spec_ok]
  refine ⟨⟨['\\', wire], scalar, .short meaning, scalarValue, ?_⟩⟩
  rw [source_byte slash, ← afterSlash, source_byte read, ← endVal]
  have ascii : byte.val ≤ 127 := wireValue ▸ short_escape_ascii meaning
  have encodedSlash : Runtime.octet 92 = 92#u8 := by decide
  simp [stringSourceOctets, Runtime.utf8Bytes, wireValue, ascii, octet_of_byte, encodedSlash]

private theorem escape_source_spec (input : Slice U8) (start marker : Usize)
    (slash : lex.byte input start = ok (.Ok 92#u8)) (afterSlash : marker.val = start.val + 1) :
    WP.spec (lex.escape_at input marker) (ScalarSourceResult input start) := by
  unfold lex.escape_at
  by_cases inside : marker.val < input.length
  · have read := lexerByteInBounds input marker inside
    generalize input.val[marker.val] = byte at read
    rw [read]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    split
    all_goals try solve
      | simp [ScalarSourceResult]
      | exact short_source_spec input start marker _ read afterSlash slash inside
          (wire := '"') (scalar := '"') (Or.inl ⟨rfl, rfl⟩) rfl rfl
      | exact short_source_spec input start marker _ read afterSlash slash inside
          (wire := '\\') (scalar := '\\') (Or.inl ⟨rfl, rfl⟩) rfl rfl
      | exact short_source_spec input start marker _ read afterSlash slash inside
          (wire := '/') (scalar := '/') (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl
      | exact short_source_spec input start marker _ read afterSlash slash inside
          (wire := 'b') (scalar := Char.ofNat 8) (Or.inl ⟨rfl, rfl⟩) rfl rfl
      | exact short_source_spec input start marker _ read afterSlash slash inside
          (wire := 't') (scalar := Char.ofNat 9) (Or.inl ⟨rfl, rfl⟩) rfl rfl
      | exact short_source_spec input start marker _ read afterSlash slash inside
          (wire := 'n') (scalar := Char.ofNat 10) (Or.inl ⟨rfl, rfl⟩) rfl rfl
      | exact short_source_spec input start marker _ read afterSlash slash inside
          (wire := 'f') (scalar := Char.ofNat 12) (Or.inl ⟨rfl, rfl⟩) rfl rfl
      | exact short_source_spec input start marker _ read afterSlash slash inside
          (wire := 'r') (scalar := Char.ofNat 13) (Or.inl ⟨rfl, rfl⟩) rfl rfl
    have bound := input.length_ineq
    apply WP.spec_bind (Usize.add_spec (x := marker) (y := 1#usize) (by scalar_tac))
    intro quad advanced
    have quadVal : quad.val = marker.val + 1 := advanced
    apply WP.spec_mono (unicode_source_spec input quad)
    intro result checked
    cases result with
    | Err _ => trivial
    | Ok result =>
      obtain ⟨ending, code, spelling⟩ := result
      obtain ⟨opened⟩ := checked
      refine ⟨⟨'\\' :: 'u' :: opened.digits, opened.scalar, opened.chunk, opened.value, ?_⟩⟩
      rw [source_byte slash, ← afterSlash, source_byte (byte := 117#u8) read, ← quadVal, opened.source]
      rfl
  · rw [lexerByteOutOfBounds input marker (Nat.le_of_not_gt inside)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarSourceResult]

private theorem scalar_source (read : lex.byte input start = ok (.Ok byte))
    (evaluated : lex.scalar_at input start = ok (.Ok (ending, code, spelling))) :
    Nonempty (ScalarSource input start ending code spelling) := by
  by_cases escaped : byte = 92#u8
  · subst byte
    obtain ⟨marker, advance, offset⟩ := ascii_one read
    have checked := escape_source_spec input start marker read offset
    have escape : lex.scalar_at input start = lex.escape_at input marker := by
      simp only [lex.scalar_at, read, advance, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      split <;> first | contradiction | rfl
    rw [← escape, evaluated, WP.spec_ok] at checked
    exact checked
  · obtain ⟨lower, notQuote, notSlash, rfl, advance, ⟨suffix, exactSource⟩, _⟩ :=
      scalar_at_raw_source evaluated read escaped
    have checked := scalar_at_progress input start
    rw [evaluated, WP.spec_ok] at checked
    have valid : InteroperableCode code := checked.2.1
    let scalar := codeCharacter code valid
    have same : scalar.toNat = code.val := codeCharacter_toNat code valid
    have literal : LiteralCharacter scalar :=
      ⟨by omega, fun eq => notQuote (same.symm.trans (congrArg Char.toNat eq)),
        fun eq => notSlash (same.symm.trans (congrArg Char.toNat eq)), scalar_character valid⟩
    have rest : input.val.drop ending.val = suffix := by
      rw [advance, ← List.drop_drop, exactSource, List.drop_left]
    exact ⟨⟨[scalar], scalar, .literal _ literal, same,
      by simpa [stringSourceOctets, same, rest] using exactSource⟩⟩

/-- Every successful translated string body provides a composition of
independent scalar fragments, with the exact consumed bytes and spelling. -/
theorem StringBody.source_chunks (body : StringBody input start ending codes bytes spelling) :
    ∃ wire chars, ChunkedStringBody wire chars spelling ∧ chars.map Char.toNat = codes.map (·.val) ∧
      input.val.drop start.val = stringSourceOctets wire ++ 34#u8 :: input.val.drop ending.val := by
  induction body with
  | close read advance =>
    obtain ⟨_, next, offset⟩ := ascii_one read
    have same := ok_injective (advance.symm.trans next)
    rw [← same] at offset
    exact ⟨[], [], .empty, rfl, by simpa [stringSourceOctets, offset] using source_byte read⟩
  | @scalar position byte next code spelling width ending codes bytes later
      read _ evaluated _ _ ih =>
    obtain ⟨source⟩ := scalar_source read evaluated
    obtain ⟨wire, chars, body, meaning, suffix⟩ := ih
    exact ⟨source.wire ++ wire, source.scalar :: chars, .prepend source.chunk body,
      by simp [source.value, meaning],
      by rw [source.source, suffix]; simp [stringSourceOctets, List.flatMap_append, List.append_assoc]⟩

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

/-- A successful translated quoted-string read consumes an exact UTF-8
prefix. The independent reader gives it the same meaning with any remaining
source characters. Canonical mode also establishes canonical spelling. -/
theorem parse_string_source_tokens
    (parsed : parse.string input start limits (if canonical then .Canonical else .Alternate) =
      ok (.Ok ending)) :
    ∃ wire chars first,
      start + 1#usize = ok first ∧ NameScalars input first chars ∧
      stringBytes chars ≤ limits.string_bytes_max.val ∧
      (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
        ('"' :: wire ++ ['"']).flatMap String.utf8EncodeChar ++
          (input.val.drop ending.val).map (fun byte => UInt8.ofNat byte.val) ∧
      ending.val = start.val + (stringSourceOctets wire).length + 2 ∧
      ∀ rest fuel, wire.length < fuel →
        readStringBody canonical fuel (wire ++ '"' :: rest) = some (chars, rest) := by
  have checked : ∃ actual, (canonical = true → actual = .Canonical) ∧
      QuotedBody input start ending limits.string_bytes_max actual := by
    cases canonical
    · obtain ⟨actual, body⟩ := (parse_general_string_iff ..).mp parsed
      exact ⟨actual, by simp, body⟩
    · exact ⟨.Canonical, fun _ => rfl, (parse_canonical_string_iff ..).mp parsed⟩
  obtain ⟨actual, allowed, first, codes, bytes, opening, advance, body, room⟩ := checked
  obtain ⟨wire, chars, chunks, meaning, tail⟩ := body.source_chunks
  obtain ⟨decoded, names, agreement, _⟩ := body.name_scalars
  have same : decoded = chars := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
    (agreement.trans meaning.symm)
  obtain ⟨_, firstStep, offset⟩ := ascii_one opening
  have next := ok_injective (advance.symm.trans firstStep)
  rw [← next] at offset
  have source := source_byte opening
  rw [← offset, tail] at source
  have spanLength := congrArg List.length source
  simp only [List.length_drop, List.length_cons, List.length_append] at spanLength
  have lastFits := body.ending_in_bounds
  have startFits := body.work.1
  change ending.val ≤ input.val.length at lastFits
  refine ⟨wire, chars, first, advance, same ▸ names, (body.decoded_bytes meaning).le.trans room,
    ?_, by omega, fun _ _ enough => chunks.tokenized allowed enough⟩
  rw [source]
  have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
  simp [stringSourceOctets, List.flatMap_append, encoded_body_chars, quote, List.append_assoc]

end JsonProtoSpec
