module

public import JsonProtoSpec.StringUtf8Body
public import JsonProtoSpec.StringShortEscape
import all JsonProtoSpec.StringUtf8Body
import all JsonProtoSpec.StringUtf8Literal
import all JsonProtoSpec.StringShortEscape
import all JsonProtoSpec.EncoderUtf8
import all JsonProtoSpec.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Interface

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The independently encoded octets of a source fragment. -/
def stringSourceOctets (wire : List Char) : List U8 :=
  wire.flatMap (fun scalar => Runtime.utf8Bytes scalar.toNat)

/-- The independent string lexer, starting after the opening quote. -/
def readStringBody := quoted

/-- A source fragment for which the translated scalar reader and the
independent lexer report the same character and spelling. -/
structure StringScalarChunk (wire : List Char) (scalar : Char) (spelling : Spelling) : Prop where
  nonempty : wire ≠ []
  translated : ∀ (input : Slice U8) (start : Usize) (suffix : List U8),
    input.val.drop start.val = stringSourceOctets wire ++ suffix →
    ∃ byte next code, lex.byte input start = ok (.Ok byte) ∧ byte ≠ 34#u8 ∧
      lex.scalar_at input start = ok (.Ok (next, code, spelling)) ∧
      next.val = start.val + (stringSourceOctets wire).length ∧ code.val = scalar.toNat
  tokenized : ∀ (canonical : Bool) (fuel : Nat) (source chars rest : List Char),
    (canonical = true → spelling = .Canonical) →
    readStringBody canonical fuel source = some (chars, rest) →
    readStringBody canonical (fuel + 1) (wire ++ source) = some (scalar :: chars, rest)

/-- Literal UTF-8 characters provide scalar fragments of any encoding width. -/
theorem StringScalarChunk.literal (scalar : Char) (literal : LiteralCharacter scalar) :
    StringScalarChunk [scalar] scalar .Canonical := by
  constructor
  · simp
  · intro input start suffix wire
    have encoded : input.val.drop start.val = Runtime.utf8Bytes scalar.toNat ++ suffix := by
      simpa [stringSourceOctets] using wire
    obtain ⟨byte, next, code, _, read, unquoted, evaluated, _, _, codeVal, advance⟩ :=
      translated_head input start scalar suffix literal encoded
    refine ⟨byte, next, code, read, unquoted, evaluated, ?_, codeVal⟩
    simpa [stringSourceOctets, utf8Bytes_length] using advance
  · intro canonical fuel source chars rest _ suffix
    obtain ⟨control, notQuote, notSlash, _⟩ := literal
    change quoted canonical fuel source = some (chars, rest) at suffix
    change quoted canonical (fuel + 1) (scalar :: source) = _
    rw [quoted]
    split
    all_goals first
      | exact notQuote
      | exact fun _ same _ => notSlash same
      | exact fun _ _ same _ => notSlash same
      | exact fun same _ => notSlash same
      | omega
      | simp [suffix]

private theorem short_escape_ascii (meaning : ShortEscapeMeaning wire scalar spelling) :
    wire.toNat ≤ 127 := by
  rcases meaning with ⟨_, decoded⟩ | ⟨_, rfl, _⟩
  · unfold shortEscape at decoded
    split at decoded <;> first | contradiction | decide
  · decide

/-- Every short escape supplies a two-byte fragment, including the
general mode's alternate solidus escape. -/
theorem StringScalarChunk.short (meaning : ShortEscapeMeaning wire scalar spelling) :
    StringScalarChunk ['\\', wire] scalar spelling := by
  constructor
  · simp
  · intro input start suffix source
    have ascii := short_escape_ascii meaning
    have encoded : input.val.drop start.val =
        92#u8 :: Runtime.octet wire.toNat :: suffix := by
      simp [stringSourceOctets, Runtime.utf8Bytes, ascii] at source
      exact source
    have values := congrArg (List.map (fun byte : U8 => byte.val)) encoded
    have suffixWire : (input.val.drop start.val).map (·.val) =
        '\\'.toNat :: wire.toNat :: suffix.map (·.val) := by
      simpa [Runtime.octet_value (show wire.toNat < 256 by omega)] using values
    obtain ⟨first, marker, slash, slashVal, advance, markerVal, afterSlash⟩ :=
      ascii_next (c := '\\') suffixWire
    have lead : first = 92#u8 := UScalar.eq_of_val_eq slashVal
    subst first
    obtain ⟨byte, next, read, same, ending, endingVal, _⟩ :=
      ascii_next (c := wire) afterSlash
    obtain ⟨code, readScalar, codeVal⟩ :=
      scalar_at_short_escape meaning slash advance read same ending
    refine ⟨92#u8, next, code, slash, by decide, readScalar, ?_, codeVal⟩
    have width : (stringSourceOctets ['\\', wire]).length = 2 := by
      simp [stringSourceOctets, Runtime.utf8Bytes, ascii]
    omega
  · intro canonical fuel source chars rest allowed suffix
    exact quoted_short_escape meaning allowed suffix

/-- A complete body formed by composing certified scalar fragments. -/
inductive ChunkedStringBody : List Char → List Char → Spelling → Prop where
  | empty : ChunkedStringBody [] [] .Canonical
  | prepend (head : StringScalarChunk wire scalar spelling)
      (tail : ChunkedStringBody suffix chars later) :
      ChunkedStringBody (wire ++ suffix) (scalar :: chars) (combineSpelling spelling later)

private theorem ChunkedStringBody.translated
    (body : ChunkedStringBody wire chars spelling)
    (source : input.val.drop start.val = stringSourceOctets wire ++ 34#u8 :: rest) :
    ∃ ending codes, StringBody input start ending codes (stringBytes chars) spelling ∧
      codes.map (·.val) = chars.map Char.toNat ∧
      ending.val = start.val + (stringSourceOctets wire).length + 1 := by
  induction body generalizing start with
  | empty =>
    have raw : input.val.drop start.val = 34#u8 :: rest := source
    have mapped := congrArg (List.map (fun byte : U8 => byte.val)) raw
    obtain ⟨byte, ending, read, value, advance, endVal, _⟩ := ascii_next (c := '"') mapped
    have quote : byte = 34#u8 := UScalar.eq_of_val_eq value
    exact ⟨ending, [], .close (quote ▸ read) advance, rfl, endVal⟩
  | @prepend wire scalar spelling suffix chars later head _ ih =>
    have splitSource : input.val.drop start.val = stringSourceOctets wire ++
        (stringSourceOctets suffix ++ 34#u8 :: rest) := by
      simpa [stringSourceOctets, List.flatMap_append, List.append_assoc] using source
    obtain ⟨byte, next, code, read, unquoted, evaluated, advanced, codeVal⟩ :=
      head.translated input start _ splitSource
    have restWire : input.val.drop next.val = stringSourceOctets suffix ++ 34#u8 :: rest := by
      rw [advanced, ← List.drop_drop, splitSource, List.drop_left]
    obtain ⟨ending, codes, translated, agrees, endVal⟩ := ih restWire
    obtain ⟨width, measured, widthVal⟩ := lexerUtf8Width code scalar codeVal
    rw [stringBytes_cons, ← widthVal]
    refine ⟨ending, code :: codes, .scalar read unquoted evaluated measured translated,
      by simp [codeVal, agrees], ?_⟩
    simp only [stringSourceOctets, List.flatMap_append, List.length_append] at advanced endVal ⊢
    omega

private theorem ChunkedStringBody.tokenized (body : ChunkedStringBody wire chars spelling)
    (allowed : canonical = true → spelling = .Canonical) (fuel : wire.length < n) :
    readStringBody canonical n (wire ++ ['"']) = some (chars, []) := by
  induction body generalizing n with
  | empty => cases n <;> simp_all [readStringBody, quoted]
  | @prepend wire scalar spelling suffix chars later head _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have positive : 0 < wire.length := List.length_pos_iff.mpr head.nonempty
    have both (mode : canonical = true) : spelling = .Canonical ∧ later = .Canonical := by
      have combined := allowed mode
      cases spelling <;> cases later <;> simp_all [combineSpelling]
    rw [List.append_assoc]
    exact head.tokenized canonical m (suffix ++ ['"']) chars [] (fun mode => (both mode).1)
      (ih (fun mode => (both mode).2) (by simp at fuel; omega))

/-- A quoted composition of certified scalar fragments agrees with both
parser modes and the independent tokenizer whenever its spelling and
decoded byte count satisfy the mode and budget. -/
theorem parse_chunked_string (canonical : Bool) (wire chars : List Char) (rest : List U8)
    (body : ChunkedStringBody wire chars spelling)
    (source : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      ('"' :: wire ++ ['"']).flatMap String.utf8EncodeChar ++
        rest.map (fun byte => UInt8.ofNat byte.val))
    (allowed : canonical = true → spelling = .Canonical)
    (room : stringBytes chars ≤ limits.string_bytes_max.val) :
    ∃ ending, parse.string input start limits (if canonical then .Canonical else .Alternate) =
        ok (.Ok ending) ∧ ending.val = start.val + (stringSourceOctets wire).length + 2 ∧
      (∃ first, start + 1#usize = ok first ∧ NameScalars input first chars) ∧
      (if canonical then canonicalTokens else generalTokens) ('"' :: wire ++ ['"']) =
        some [.string chars] := by
  have encoded : input.val.drop start.val = 34#u8 :: stringSourceOctets wire ++ 34#u8 :: rest := by
    apply (List.map_inj_right toLeanOctet_injective).mp
    rw [source]
    have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
    simp [stringSourceOctets, List.flatMap_append, encoded_body_chars, quote, List.append_assoc]
  have mapped := congrArg (List.map (fun byte : U8 => byte.val)) encoded
  obtain ⟨opening, first, read, openVal, advance, firstVal, _⟩ := ascii_next (c := '"') mapped
  have quote : opening = 34#u8 := UScalar.eq_of_val_eq openVal
  have remaining : input.val.drop first.val = stringSourceOctets wire ++ 34#u8 :: rest := by
    have tail := congrArg List.tail encoded
    rwa [List.tail_drop, ← firstVal] at tail
  obtain ⟨ending, codes, translated, codesAgree, endVal⟩ := body.translated remaining
  have fits : QuotedBody input start ending limits.string_bytes_max spelling :=
    ⟨first, codes, stringBytes chars, quote ▸ read, advance, translated, room⟩
  obtain ⟨decoded, names, agrees, _⟩ := translated.name_scalars
  have same : decoded = chars := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
    (agrees.trans codesAgree)
  have tokenized := body.tokenized allowed (n := wire.length + 1) (by omega)
  change quoted canonical (wire.length + 1) (wire ++ ['"']) = _ at tokenized
  refine ⟨ending, ?_, by omega, ⟨first, advance, same ▸ names⟩, ?_⟩
  · cases canonical
    · exact (parse_general_string_iff ..).mpr ⟨spelling, fits⟩
    · exact (parse_canonical_string_iff ..).mpr (allowed rfl ▸ fits)
  · cases canonical
    · change lexWithFuel (·.dropWhile whitespace)
        (readToken (fun suffix => quoted false suffix.length suffix) generalNumber) _ _ = _
      simp [lexWithFuel, whitespace, readToken, tokenized]
    · change lexWithFuel id
        (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
      simp [lexWithFuel, readToken, tokenized]

end JsonProtoSpec
