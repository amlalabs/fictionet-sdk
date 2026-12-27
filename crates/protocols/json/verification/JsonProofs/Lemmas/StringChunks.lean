module

public import JsonProofs.Lemmas.StringUtf8Body
public import JsonProofs.Lemmas.StringShortEscape
public import JsonProofs.Lemmas.StringSurrogate
import all JsonProofs.Lemmas.StringUtf8Body
import all JsonProofs.Lemmas.StringUtf8Literal
import all JsonProofs.Lemmas.StringShortEscape
import all JsonProofs.Lemmas.StringSurrogate
import all JsonProofs.Lemmas.StringUnicodeEscape
import all JsonProofs.Lemmas.StringHexQuad
import all JsonProofs.Lemmas.EncoderUtf8
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.Interface

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The independently encoded octets of a source fragment. -/
def stringSourceOctets (wire : List Char) : List U8 :=
  wire.flatMap (fun scalar => Runtime.utf8Bytes scalar.toNat)

/-- The independent string lexer, starting after the opening quote. -/
def readStringBody := quoted

/-- Result of translating one certified scalar chunk on a matching wire prefix. -/
structure TranslatedChunk (input : Slice U8) (start : Usize) (wire : List Char)
    (scalar : Char) (spelling : Spelling) where
  byte : U8
  next : Usize
  code : U32
  read : lex.byte input start = ok (.Ok byte)
  not_quote : byte ≠ 34#u8
  eval : lex.scalar_at input start = ok (.Ok (next, code, spelling))
  next_val : next.val = start.val + (stringSourceOctets wire).length
  code_val : code.val = scalar.toNat

/-- A source fragment for which the translated scalar reader and the
independent lexer report the same character and spelling. -/
structure StringScalarChunk (wire : List Char) (scalar : Char) (spelling : Spelling) : Prop where
  nonempty : wire ≠ []
  translated : ∀ (input : Slice U8) (start : Usize) (suffix : List U8),
    input.val.drop start.val = stringSourceOctets wire ++ suffix →
    Nonempty (TranslatedChunk input start wire scalar spelling)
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
    obtain ⟨hd⟩ := translated_head input start scalar suffix literal encoded
    exact
      ⟨{ byte := hd.byte
         next := hd.next
         code := hd.code
         read := hd.read
         not_quote := hd.not_quote
         eval := hd.eval
         next_val := by simpa [stringSourceOctets, utf8Bytes_length] using hd.next_val
         code_val := hd.code_val }⟩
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

theorem short_escape_ascii (meaning : ShortEscapeMeaning wire scalar spelling) :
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
    obtain ⟨step1⟩ := ascii_next (c := '\\') suffixWire
    have lead : step1.byte = 92#u8 := UScalar.eq_of_val_eq step1.value
    have slash : lex.byte input start = ok (.Ok 92#u8) := lead ▸ step1.read
    obtain ⟨step2⟩ := ascii_next (c := wire) step1.rest
    obtain ⟨code, readScalar, codeVal⟩ :=
      scalar_at_short_escape meaning slash step1.advance step2.read step2.value step2.advance
    have width : (stringSourceOctets ['\\', wire]).length = 2 := by
      simp [stringSourceOctets, Runtime.utf8Bytes, ascii]
    have := step1.next_val; have := step2.next_val
    exact
      ⟨{ byte := 92#u8
         next := step2.next
         code := code
         read := slash
         not_quote := by decide
         eval := readScalar
         next_val := by omega
         code_val := codeVal }⟩
  · intro canonical fuel source chars rest allowed suffix
    exact quoted_short_escape meaning allowed suffix

theorem codeUnit_ascii (decoded : interfaceCodeUnit [a, b, c, d] = some value) :
    ∀ digit ∈ [a, b, c, d], digit.toNat ≤ 127 := by
  have ascii {char : Char} {digit : Nat} (hex : generalHex char = some digit) :
      char.toNat ≤ 127 := by
    rw [generalHex_value] at hex
    split at hex
    · omega
    · split at hex
      · omega
      · split at hex
        · omega
        · contradiction
  obtain ⟨digits⟩ := codeUnit_digits decoded
  intro char member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ascii digits.ha
  · exact ascii digits.hb
  · exact ascii digits.hc
  · exact ascii digits.hd

theorem ascii_source_octets {wire : List Char}
    (ascii : ∀ c ∈ wire, c.toNat ≤ 127) :
    stringSourceOctets wire = wire.map (fun c => Runtime.octet c.toNat) := by
  induction wire with
  | nil => rfl
  | cons c rest ih =>
    have head := ascii c (by simp)
    have tail := ih (fun c member => ascii c (List.mem_cons_of_mem _ member))
    simp [stringSourceOctets, Runtime.utf8Bytes, head] at tail ⊢
    exact tail

private theorem translated_unicode_chunk {wire : List Char} {scalar : Char} {spelling : Spelling}
    (ascii : ∀ c ∈ wire, c.toNat ≤ 127)
    (evaluate : ∀ (input : Slice U8) (start marker quad : Usize) (rest : List Nat),
      lex.byte input start = ok (.Ok 92#u8) → start + 1#usize = ok marker →
      lex.byte input marker = ok (.Ok 117#u8) → marker + 1#usize = ok quad →
      (input.val.drop quad.val).map (·.val) = wire.map Char.toNat ++ rest →
      WP.spec (lex.scalar_at input start) (ScalarEvalSpec quad wire.length scalar spelling)) :
    ∀ (input : Slice U8) (start : Usize) (suffix : List U8),
      input.val.drop start.val = stringSourceOctets ('\\' :: 'u' :: wire) ++ suffix →
      Nonempty (TranslatedChunk input start ('\\' :: 'u' :: wire) scalar spelling) := by
  intro input start suffix source
  have allAscii : ∀ c ∈ '\\' :: 'u' :: wire, c.toNat ≤ 127 := by
    intro c member
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | member
    · decide
    · decide
    · exact ascii c member
  have encoded := ascii_source_octets allAscii
  have mapped := congrArg (List.map (fun byte : U8 => byte.val)) source
  rw [encoded, List.map_append, List.map_map] at mapped
  have octets : List.map ((fun byte : U8 => byte.val) ∘ (fun c : Char => Runtime.octet c.toNat))
      ('\\' :: 'u' :: wire) = ('\\' :: 'u' :: wire).map Char.toNat := by
    apply List.map_congr_left
    intro c member
    exact Runtime.octet_value (show c.toNat < 256 from (allAscii c member).trans_lt (by decide))
  rw [octets] at mapped
  obtain ⟨slashStep⟩ := ascii_next (c := '\\') mapped
  obtain ⟨uStep⟩ := ascii_next (c := 'u') slashStep.rest
  have slashEq : slashStep.byte = 92#u8 := UScalar.eq_of_val_eq slashStep.value
  have uEq : uStep.byte = 117#u8 := UScalar.eq_of_val_eq uStep.value
  have checked := evaluate input start slashStep.next uStep.next _ (slashEq ▸ slashStep.read)
    slashStep.advance (uEq ▸ uStep.read) uStep.advance uStep.rest
  cases evaluated : lex.scalar_at input start with
  | div => simp [evaluated] at checked
  | vis _ _ => simp [evaluated] at checked
  | ret result =>
    rw [evaluated, WP.spec_ok] at checked
    obtain ⟨checked⟩ := checked
    have := slashStep.next_val; have := uStep.next_val; have := checked.end_val
    exact
      ⟨{ byte := 92#u8
         next := checked.ending
         code := checked.code
         read := slashEq ▸ slashStep.read
         not_quote := by decide
         eval := evaluated.trans (congrArg ok checked.result_eq)
         next_val := by rw [encoded, List.length_map, List.length_cons, List.length_cons]; omega
         code_val := checked.code_val }⟩

/-- An interoperable Unicode escape for a single BMP unit composes with
arbitrary neighboring string fragments in either permitted parser mode. -/
theorem StringScalarChunk.unicode_unit {scalar : Char}
    (value : interfaceCodeUnit [a, b, c, d] = some scalar.toNat)
    (interoperable : Rfc.InteroperableScalar scalar) :
    StringScalarChunk ['\\', 'u', a, b, c, d] scalar
      (unicodeEscapeSpelling scalar.toNat d) := by
  constructor
  · simp
  · apply translated_unicode_chunk (codeUnit_ascii value)
    intro input start marker quad rest slash slashAdvance u uAdvance wire
    exact scalar_at_unicode_unit_refines slash slashAdvance u uAdvance wire value interoperable
  · intro canonical fuel source chars rest allowed suffix
    change quoted canonical fuel source = some (chars, rest) at suffix
    cases canonical
    · change quoted false (fuel + 1) ('\\' :: 'u' :: a :: b :: c :: d :: source) = _
      simp [quoted, unicodeEscape_unit (rest := source) value, suffix]
    · change quoted true (fuel + 1) ('\\' :: 'u' :: a :: b :: c :: d :: source) = _
      simp [quoted, canonicalUnicodeEscape_unit (rest := source) value (allowed rfl), suffix]

/-- An interoperable UTF-16 surrogate pair is one general-mode fragment. -/
theorem StringScalarChunk.surrogate_pair {scalar : Char}
    (highRead : interfaceCodeUnit [a, b, c, d] = some high)
    (lowRead : interfaceCodeUnit [e, f, g, h] = some low)
    (highRange : 55296 ≤ high ∧ high < 56320) (lowRange : 56320 ≤ low ∧ low ≤ 57343)
    (scalarValue : scalar.toNat = surrogateScalar high low)
    (interoperable : Rfc.InteroperableScalar scalar) :
    StringScalarChunk ['\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h] scalar .Alternate := by
  have ascii : ∀ digit ∈ [a, b, c, d, '\\', 'u', e, f, g, h], digit.toNat ≤ 127 := by
    intro digit member
    have joined : digit ∈ [a, b, c, d] ++ ['\\', 'u'] ++ [e, f, g, h] := member
    rcases List.mem_append.mp joined with head | tail
    · rcases List.mem_append.mp head with highDigit | marker
      · exact codeUnit_ascii highRead digit highDigit
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at marker
        rcases marker with rfl | rfl <;> decide
    · exact codeUnit_ascii lowRead digit tail
  constructor
  · simp
  · apply translated_unicode_chunk ascii
    intro input start marker quad rest slash slashAdvance u uAdvance wire
    exact scalar_at_surrogate_refines slash slashAdvance u uAdvance wire
      highRead lowRead highRange lowRange scalarValue interoperable
  · intro canonical fuel source chars rest allowed suffix
    cases canonical
    · change quoted false fuel source = some (chars, rest) at suffix
      change quoted false (fuel + 1)
        ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: source) = _
      simp [quoted, surrogate_escape_decoded (suffix := source) highRead lowRead
        highRange lowRange scalarValue, suffix]
    · cases allowed rfl

/-- A complete body formed by composing certified scalar fragments. -/
inductive ChunkedStringBody : List Char → List Char → Spelling → Prop where
  | empty : ChunkedStringBody [] [] .Canonical
  | prepend (head : StringScalarChunk wire scalar spelling)
      (tail : ChunkedStringBody suffix chars later) :
      ChunkedStringBody (wire ++ suffix) (scalar :: chars) (combineSpelling spelling later)

private structure ChunkedBodyTranslated (input : Slice U8) (start : Usize)
    (wire chars : List Char) (spelling : Spelling) where
  ending : Usize
  codes : List U32
  body : StringBody input start ending codes (stringBytes chars) spelling
  codes_eq : codes.map (·.val) = chars.map Char.toNat
  end_val : ending.val = start.val + (stringSourceOctets wire).length + 1

private theorem ChunkedStringBody.translated
    (body : ChunkedStringBody wire chars spelling)
    (source : input.val.drop start.val = stringSourceOctets wire ++ 34#u8 :: rest) :
    Nonempty (ChunkedBodyTranslated input start wire chars spelling) := by
  induction body generalizing start with
  | empty =>
    have raw : input.val.drop start.val = 34#u8 :: rest := source
    have mapped := congrArg (List.map (fun byte : U8 => byte.val)) raw
    obtain ⟨step⟩ := ascii_next (c := '"') mapped
    have quote : step.byte = 34#u8 := UScalar.eq_of_val_eq step.value
    exact
      ⟨{ ending := step.next
         codes := []
         body := .close (quote ▸ step.read) step.advance
         codes_eq := rfl
         end_val := step.next_val }⟩
  | @prepend wire scalar spelling suffix chars later head _ ih =>
    have splitSource : input.val.drop start.val = stringSourceOctets wire ++
        (stringSourceOctets suffix ++ 34#u8 :: rest) := by
      simpa [stringSourceOctets, List.flatMap_append, List.append_assoc] using source
    obtain ⟨hd⟩ := head.translated input start _ splitSource
    have restWire : input.val.drop hd.next.val = stringSourceOctets suffix ++ 34#u8 :: rest := by
      rw [hd.next_val, ← List.drop_drop, splitSource, List.drop_left]
    obtain ⟨tl⟩ := ih restWire
    obtain ⟨width, measured, widthVal⟩ := lexerUtf8Width hd.code scalar hd.code_val
    have piece := StringBody.scalar hd.read hd.not_quote hd.eval measured tl.body
    rw [widthVal, ← stringBytes_cons] at piece
    exact
      ⟨{ ending := tl.ending
         codes := hd.code :: tl.codes
         body := piece
         codes_eq := by simp [hd.code_val, tl.codes_eq]
         end_val := by
           have advanced := hd.next_val
           have endVal := tl.end_val
           simp only [stringSourceOctets, List.flatMap_append, List.length_append] at advanced endVal ⊢
           omega }⟩

theorem ChunkedStringBody.tokenized (body : ChunkedStringBody wire chars spelling)
    (allowed : canonical = true → spelling = .Canonical) (fuel : wire.length < n) :
    readStringBody canonical n (wire ++ '"' :: rest) = some (chars, rest) := by
  induction body generalizing n with
  | empty => cases n <;> simp_all [readStringBody, quoted]
  | @prepend wire scalar spelling suffix chars later head _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have positive : 0 < wire.length := List.length_pos_iff.mpr head.nonempty
    have both (mode : canonical = true) : spelling = .Canonical ∧ later = .Canonical := by
      have combined := allowed mode
      cases spelling <;> cases later <;> simp_all [combineSpelling]
    rw [List.append_assoc]
    exact head.tokenized canonical m (suffix ++ '"' :: rest) chars rest (fun mode => (both mode).1)
      (ih (fun mode => (both mode).2) (by simp at fuel; omega))

structure ChunkedStringOk (canonical : Bool) (input : Slice U8) (start : Usize)
    (limits : fictionet_proto_json.Limits) (wire chars : List Char) where
  ending : Usize
  parsed : parse.string input start limits (if canonical then .Canonical else .Alternate) =
    ok (.Ok ending)
  endVal : ending.val = start.val + (stringSourceOctets wire).length + 2
  first : Usize
  advance : start + 1#usize = ok first
  names : NameScalars input first chars
  tokenized : (if canonical then canonicalTokens else generalTokens) ('"' :: wire ++ ['"']) =
    some [.string chars]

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
    Nonempty (ChunkedStringOk canonical input start limits wire chars) := by
  have encoded : input.val.drop start.val = 34#u8 :: stringSourceOctets wire ++ 34#u8 :: rest := by
    apply (List.map_inj_right toLeanOctet_injective).mp
    rw [source]
    have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
    simp [stringSourceOctets, List.flatMap_append, encoded_body_chars, quote, List.append_assoc]
  have mapped := congrArg (List.map (fun byte : U8 => byte.val)) encoded
  obtain ⟨openStep⟩ := ascii_next (c := '"') mapped
  have quote : openStep.byte = 34#u8 := UScalar.eq_of_val_eq openStep.value
  have remaining : input.val.drop openStep.next.val = stringSourceOctets wire ++ 34#u8 :: rest := by
    have tail := congrArg List.tail encoded
    rwa [List.tail_drop, ← openStep.next_val] at tail
  obtain ⟨tr⟩ := body.translated remaining
  have fits : QuotedBody input start tr.ending limits.string_bytes_max spelling :=
    { first := openStep.next
      scalars := tr.codes
      size := stringBytes chars
      opening := quote ▸ openStep.read
      advance := openStep.advance
      body := tr.body
      fits := room }
  obtain ⟨decoded, names, agrees, _⟩ := tr.body.name_scalars
  have same : decoded = chars := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
    (agrees.trans tr.codes_eq)
  have tokenized := body.tokenized allowed (rest := []) (n := wire.length + 1) (by omega)
  change quoted canonical (wire.length + 1) (wire ++ ['"']) = _ at tokenized
  have := openStep.next_val
  have := tr.end_val
  exact ⟨{
    ending := tr.ending
    parsed := by
      cases canonical
      · exact (parse_general_string_iff ..).mpr ⟨spelling, ⟨fits⟩⟩
      · exact (parse_canonical_string_iff ..).mpr ⟨allowed rfl ▸ fits⟩
    endVal := by omega
    first := openStep.next
    advance := openStep.advance
    names := same ▸ names
    tokenized := by
      cases canonical
      · change lexWithFuel (·.dropWhile whitespace)
          (readToken (fun suffix => quoted false suffix.length suffix) generalNumber) _ _ = _
        simp [lexWithFuel, whitespace, readToken, tokenized]
      · change lexWithFuel id
          (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
        simp [lexWithFuel, readToken, tokenized]
  }⟩

end JsonProtoSpec
