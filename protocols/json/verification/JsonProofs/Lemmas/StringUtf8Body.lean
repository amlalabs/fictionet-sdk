module

public import JsonProofs.Lemmas.StringUtf8Source
import all JsonProofs.Lemmas.StringUtf8Literal
import all JsonProofs.Lemmas.EncoderUtf8
import all JsonProofs.Lemmas.StringAscii
import all JsonProofs.Lemmas.ScannedNames
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.Interface

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- An interoperable character allowed literally inside a quoted string. -/
def LiteralCharacter (c : Char) : Prop :=
  32 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\' ∧ Rfc.InteroperableScalar c

theorem stringBytes_cons (scalar : Char) (chars : List Char) :
    stringBytes (scalar :: chars) = scalar.utf8Size + stringBytes chars := by
  simp only [stringBytes, String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]

theorem utf8Bytes_length (scalar : Char) :
    (Runtime.utf8Bytes scalar.toNat).length = scalar.utf8Size := by
  simpa only [List.length_map, String.length_utf8EncodeChar] using
    congrArg List.length (Runtime.utf8Bytes_agrees scalar)

theorem encoded_body_chars (chars : List Char) :
    (chars.flatMap (fun c => Runtime.utf8Bytes c.toNat)).map (fun byte => UInt8.ofNat byte.val) =
      chars.flatMap String.utf8EncodeChar := by
  induction chars with
  | nil => rfl
  | cons c rest ih => simp only [List.flatMap_cons, List.map_append, Runtime.utf8Bytes_agrees, ih]

private theorem head_is_not_quote (scalar : Char) (literal : LiteralCharacter scalar) :
    ∃ byte tail, Runtime.utf8Bytes scalar.toNat = byte :: tail ∧ byte ≠ 34#u8 := by
  have valid := scalar.valid
  change Char.isValidCharNat scalar.toNat at valid
  have maximum : scalar.toNat < 0x110000 := by rcases valid with h | ⟨_, h⟩ <;> omega
  have notQuote {value : Nat} (lower : 128 ≤ value) (upper : value < 256) :
      Runtime.octet value ≠ 34#u8 := by
    intro same
    have exactVal := Runtime.octet_value upper
    rw [same] at exactVal
    change 34 = value at exactVal
    omega
  unfold Runtime.utf8Bytes
  split
  · rename_i ascii
    refine ⟨_, [], rfl, ?_⟩
    intro same
    apply literal.2.1
    apply Char.toNat_inj.mp
    rw [← Runtime.octet_value (show scalar.toNat < 256 by omega), same]
    rfl
  · repeat' split
    all_goals refine ⟨_, _, rfl, notQuote (by omega) (by omega)⟩

/-- Witness for reading one literal UTF-8 character from the source slice. -/
structure TranslatedHead (input : Slice U8) (start : Usize) (scalar : Char) where
  byte : U8
  next : Usize
  code : U32
  width : Usize
  read : lex.byte input start = ok (.Ok byte)
  not_quote : byte ≠ 34#u8
  eval : lex.scalar_at input start = ok (.Ok (next, code, .Canonical))
  measured : lex.utf8_width code = ok width
  width_val : width.val = scalar.utf8Size
  code_val : code.val = scalar.toNat
  next_val : next.val = start.val + scalar.utf8Size

theorem translated_head (input : Slice U8) (start : Usize) (scalar : Char)
    (tail : List U8) (literal : LiteralCharacter scalar)
    (wire : input.val.drop start.val = Runtime.utf8Bytes scalar.toNat ++ tail) :
    Nonempty (TranslatedHead input start scalar) := by
  obtain ⟨byte, bytes, encoded, notQuote⟩ := head_is_not_quote scalar literal
  have inside : start.val < input.length := by
    by_contra! outside
    rw [List.drop_eq_nil_of_le outside, encoded] at wire
    contradiction
  have read : lex.byte input start = ok (.Ok byte) := by
    have parts := List.drop_eq_getElem_cons inside
    rw [parts, encoded] at wire
    have same : input.val[start.val] = byte := List.cons.inj wire |>.1
    rw [lexerByteInBounds input start inside, same]
  have scanned : Nonempty (ScalarUtf8Eval input start scalar) := by
    by_cases ascii : scalar.toNat ≤ 127
    · have shape : LiteralAscii scalar := ⟨literal.1, ascii, literal.2.1, literal.2.2.1⟩
      have same : byte.val = scalar.toNat := by
        rw [Runtime.utf8Bytes, ite_eq_left ascii] at encoded
        rw [← (List.cons.inj encoded).1, Runtime.octet_value (by omega)]
      obtain ⟨next, advanced, nextVal⟩ := ascii_one read
      have sizeOne : scalar.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr ascii
      exact
        ⟨{ ending := next
           code := core.convert.num.FromU32U8.from byte
           eval := ascii_scalar shape same read advanced
           end_val := sizeOne.symm ▸ nextVal
           code_val := (core.convert.num.FromU32U8.from_val_eq byte).trans same }⟩
    · exact scalar_at_utf8_bytes input start scalar tail wire (by omega) literal.2.2.2
  obtain ⟨scanned⟩ := scanned
  obtain ⟨width, measured, widthVal⟩ := lexerUtf8Width scanned.code scalar scanned.code_val
  exact
    ⟨{ byte := byte
       next := scanned.ending
       code := scanned.code
       width := width
       read := read
       not_quote := notQuote
       eval := scanned.eval
       measured := measured
       width_val := widthVal
       code_val := scanned.code_val
       next_val := scanned.end_val }⟩

private structure LiteralBodyOk (input : Slice U8) (start : Usize) (chars : List Char) where
  ending : Usize
  codes : List U32
  body : StringBody input start ending codes (stringBytes chars) .Canonical
  agrees : codes.map (·.val) = chars.map Char.toNat
  endVal : ending.val = start.val + stringBytes chars + 1

private theorem literal_body
    (input : Slice U8) (start : Usize) (chars : List Char) (tail : List U8)
    (literals : ∀ c ∈ chars, LiteralCharacter c)
    (wire : input.val.drop start.val =
      chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail) :
    Nonempty (LiteralBodyOk input start chars) := by
  induction chars generalizing start with
  | nil =>
    have inside : start.val < input.length := by
      by_contra! outside
      rw [List.drop_eq_nil_of_le outside] at wire
      contradiction
    have source := (List.drop_eq_getElem_cons inside).symm.trans wire
    have quote : input.val[start.val] = 34#u8 := List.cons.inj source |>.1
    have read := quote ▸ lexerByteInBounds input start inside
    obtain ⟨ending, close, endVal⟩ := ascii_one read
    have empty : stringBytes [] = 0 := rfl
    exact ⟨{
      ending := ending
      codes := []
      body := .close read close
      agrees := rfl
      endVal := by simpa only [empty, Nat.add_zero] using endVal
    }⟩
  | cons scalar chars ih =>
    have splitWire : input.val.drop start.val = Runtime.utf8Bytes scalar.toNat ++
        (chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail) := by
      simpa only [List.flatMap_cons, List.append_assoc] using wire
    obtain ⟨hd⟩ := translated_head input start scalar _ (literals scalar (by simp)) splitWire
    have consumed : hd.next.val = start.val + (Runtime.utf8Bytes scalar.toNat).length := by
      rw [utf8Bytes_length]
      exact hd.next_val
    have suffix : input.val.drop hd.next.val =
        chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail := by
      rw [consumed, ← List.drop_drop, splitWire, List.drop_left]
    obtain ⟨tl⟩ := ih hd.next (fun c member => literals c (List.mem_cons_of_mem _ member)) suffix
    have composed := StringBody.scalar hd.read hd.not_quote hd.eval hd.measured tl.body
    have := hd.next_val; have := hd.width_val; have := tl.endVal
    exact ⟨{
      ending := tl.ending
      codes := hd.code :: tl.codes
      body := by rw [stringBytes_cons, ← hd.width_val]; exact composed
      agrees := by simp [hd.code_val, tl.agrees]
      endVal := by rw [stringBytes_cons]; omega
    }⟩

private theorem literal_tokens (canonical : Bool) (chars : List Char)
    (literals : ∀ c ∈ chars, LiteralCharacter c) :
    (if canonical then canonicalTokens else generalTokens) ('"' :: chars ++ ['"']) =
      some [.string chars] := by
  have lexical (n : Nat) (fuel : chars.length < n) :
      quoted canonical n (chars ++ ['"']) = some (chars, []) := by
    induction chars generalizing n with
    | nil => cases n <;> simp_all [quoted]
    | cons c chars ih =>
      obtain ⟨control, quote, slash, _⟩ := literals c (by simp)
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have rest := ih (fun ch member => literals ch (List.mem_cons_of_mem _ member))
        (n := n) (by simp at fuel; omega)
      rw [List.cons_append, quoted]
      split
      all_goals first
        | exact quote
        | exact fun _ same _ => slash same
        | exact fun _ _ same _ => slash same
        | omega
        | simp [rest]
  have parsed := lexical (chars.length + 1) (by omega)
  cases canonical
  · change lexWithFuel (·.dropWhile whitespace)
      (readToken (fun suffix => quoted false suffix.length suffix) generalNumber) _ _ = _
    simp [lexWithFuel, whitespace, readToken, parsed]
  · change lexWithFuel id
      (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
    simp [lexWithFuel, readToken, parsed]

structure LiteralUtf8StringOk (canonical : Bool) (input : Slice U8) (start : Usize)
    (limits : fictionet_proto_json.Limits) (chars : List Char) where
  ending : Usize
  parsed : parse.string input start limits (if canonical then .Canonical else .Alternate) =
    ok (.Ok ending)
  endVal : ending.val = start.val + stringBytes chars + 2
  first : Usize
  advance : start + 1#usize = ok first
  names : NameScalars input first chars
  tokenized : (if canonical then canonicalTokens else generalTokens) ('"' :: chars ++ ['"']) =
    some [.string chars]

/-- The translated parser reads a quoted literal UTF-8 prefix as exactly
the scalar string produced by the independent tokenizer, in either mode. -/
theorem parse_literal_utf8_string (canonical : Bool) (chars : List Char) (tail : List U8)
    (literals : ∀ c ∈ chars, LiteralCharacter c)
    (wire : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      ('"' :: chars ++ ['"']).flatMap String.utf8EncodeChar ++
        tail.map (fun byte => UInt8.ofNat byte.val))
    (room : stringBytes chars ≤ limits.string_bytes_max.val) :
    Nonempty (LiteralUtf8StringOk canonical input start limits chars) := by
  have encoded : input.val.drop start.val =
      34#u8 :: chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail := by
    apply (List.map_inj_right toLeanOctet_injective).mp
    rw [wire]
    simp only [List.flatMap_cons, List.cons_append, List.flatMap_append, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_append, encoded_body_chars]
    have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
    simp [quote, List.append_assoc]
  have inside : start.val < input.length := by
    by_contra! outside
    rw [List.drop_eq_nil_of_le outside] at encoded
    contradiction
  obtain ⟨opening, after⟩ := List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans encoded)
  have read := opening ▸ lexerByteInBounds input start inside
  obtain ⟨first, advance, firstVal⟩ := ascii_one read
  obtain ⟨bd⟩ := literal_body input first chars tail literals (firstVal.symm ▸ after)
  have quoted : QuotedBody input start bd.ending limits.string_bytes_max .Canonical :=
    { first := first
      scalars := bd.codes
      size := stringBytes chars
      opening := read
      advance := advance
      body := bd.body
      fits := room }
  obtain ⟨decoded, names, decodedAgrees, _⟩ := bd.body.name_scalars
  have same : decoded = chars := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
    (decodedAgrees.trans bd.agrees)
  have endVal := bd.endVal
  exact ⟨{
    ending := bd.ending
    parsed := by
      cases canonical
      · exact (parse_general_string_iff ..).mpr ⟨.Canonical, ⟨quoted⟩⟩
      · exact (parse_canonical_string_iff ..).mpr ⟨quoted⟩
    endVal := by omega
    first := first
    advance := advance
    names := same ▸ names
    tokenized := literal_tokens canonical chars literals
  }⟩

theorem byte_position (read : lex.byte input position = ok (.Ok byte)) :
    position.val < input.length ∧ input.val[position.val]? = some byte := by
  have inside : position.val < input.length := by
    by_contra! outside
    rw [lexerByteOutOfBounds input position outside] at read
    cases ok_injective read
  have same : input.val[position.val] = byte :=
    core.result.Result.Ok.inj (ok_injective ((lexerByteInBounds input position inside).symm.trans read))
  exact ⟨inside, by rw [List.getElem?_eq_getElem inside, same]⟩

private structure LiteralSource (input : Slice U8) (start : Usize) (codes : List U32)
    (spelling : Spelling) where
  chars : List Char
  tail : List U8
  literals : ∀ c ∈ chars, LiteralCharacter c
  agrees : chars.map Char.toNat = codes.map (·.val)
  canonical : spelling = .Canonical
  wire : input.val.drop start.val =
    chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail

private theorem literal_source
    (body : StringBody input start ending codes bytes spelling)
    (raw : ∀ pos, start.val ≤ pos → pos < ending.val → input.val[pos]? ≠ some 92#u8) :
    Nonempty (LiteralSource input start codes spelling) := by
  induction body with
  | @close position _ quote _ =>
    obtain ⟨inside, octet⟩ := byte_position quote
    have atQuote := (List.getElem?_eq_some_iff.mp octet).2
    exact
      ⟨{ chars := []
         tail := input.val.drop (position.val + 1)
         literals := by simp
         agrees := rfl
         canonical := rfl
         wire := by rw [List.drop_eq_getElem_cons inside, atQuote]; rfl }⟩
  | @scalar position byte next code spelling width ending codes bytes later
      head _ eval _ remaining ih =>
    obtain ⟨_, octet⟩ := byte_position head
    have within := scalar_at_progress input position
    rw [eval, WP.spec_ok] at within
    obtain ⟨within⟩ := within
    have nextAfter : position.val < next.val := by
      have positive := within.width_pos
      have consumed := within.consumed
      omega
    have consumed := remaining.work
    have notEscape : byte ≠ 92#u8 := by
      intro same
      exact raw position.val (by omega) (by omega) (same ▸ octet)
    have rawSrc := scalar_at_raw_source eval head notEscape
    obtain ⟨suffix, source⟩ := rawSrc.wire
    obtain ⟨tailSrc⟩ := ih (fun pos afterNext beforeEnd => raw pos (by omega) beforeEnd)
    have valid : InteroperableCode code := within.interoperable
    let scalar := codeCharacter code valid
    have scalarVal : scalar.toNat = code.val := codeCharacter_toNat code valid
    have expected : LiteralCharacter scalar := by
      refine ⟨by have := rawSrc.lower; omega, ?_, ?_, ?_⟩
      · intro same
        apply rawSrc.not_quote
        exact scalarVal.symm.trans (congrArg Char.toNat same)
      · intro same
        apply rawSrc.not_slash
        exact scalarVal.symm.trans (congrArg Char.toNat same)
      · simpa [Rfc.InteroperableScalar, scalarVal] using valid.2
    have suffixEq : input.val.drop next.val = suffix := by
      rw [rawSrc.advance, ← List.drop_drop, source, List.drop_left]
    exact
      ⟨{ chars := scalar :: tailSrc.chars
         tail := tailSrc.tail
         literals := fun c member => by
           rcases List.mem_cons.mp member with rfl | later
           · exact expected
           · exact tailSrc.literals c later
         agrees := by simp [scalarVal, tailSrc.agrees]
         canonical := by simp [rawSrc.canonical, tailSrc.canonical, combineSpelling]
         wire := by
           rw [source, ← suffixEq, tailSrc.wire, List.flatMap_cons, List.append_assoc, scalarVal] }⟩

/-- Witness tying an unescaped `StringBody` derivation to its UTF-8 tokens. -/
structure LiteralTokensSource (canonical : Bool) (input : Slice U8) (start : Usize)
    (codes : List U32) (bytes : Nat) (spelling : Spelling) where
  chars : List Char
  tail : List U8
  agrees : chars.map Char.toNat = codes.map (·.val)
  canonical_spelling : spelling = .Canonical
  decoded_bytes : stringBytes chars = bytes
  wire : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
    (chars ++ ['"']).flatMap String.utf8EncodeChar ++ tail.map (fun byte => UInt8.ofNat byte.val)
  tokens : (if canonical then canonicalTokens else generalTokens) ('"' :: chars ++ ['"']) =
    some [.string chars]

/-- A bounded scanner-body derivation that consumed literal bytes only has
the same characters, spelling, and wire prefix as the independent
UTF-8 tokenization. -/
theorem StringBody.literal_tokens_source (canonical : Bool)
    (body : StringBody input start ending codes bytes spelling)
    (raw : ∀ pos, start.val ≤ pos → pos < ending.val → input.val[pos]? ≠ some 92#u8) :
    Nonempty (LiteralTokensSource canonical input start codes bytes spelling) := by
  obtain ⟨src⟩ := literal_source body raw
  exact
    ⟨{ chars := src.chars
       tail := src.tail
       agrees := src.agrees
       canonical_spelling := src.canonical
       decoded_bytes := body.decoded_bytes src.agrees
       wire := by
         rw [src.wire, List.map_append, encoded_body_chars, List.flatMap_append]
         have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
         simp [quote, List.append_assoc]
       tokens := literal_tokens canonical src.chars src.literals }⟩

end JsonProtoSpec
