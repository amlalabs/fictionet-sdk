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

private theorem stringBytes_cons (scalar : Char) (chars : List Char) :
    stringBytes (scalar :: chars) = scalar.utf8Size + stringBytes chars := by
  simp only [stringBytes, String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]

private theorem utf8Bytes_length (scalar : Char) :
    (Runtime.utf8Bytes scalar.toNat).length = scalar.utf8Size := by
  simpa only [List.length_map, String.length_utf8EncodeChar] using
    congrArg List.length (Runtime.utf8Bytes_agrees scalar)

private theorem encoded_body_chars (chars : List Char) :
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

private theorem translated_head (input : Slice U8) (start : Usize) (scalar : Char)
    (tail : List U8) (literal : LiteralCharacter scalar)
    (wire : input.val.drop start.val = Runtime.utf8Bytes scalar.toNat ++ tail) :
    ∃ byte next code width, lex.byte input start = ok (.Ok byte) ∧ byte ≠ 34#u8 ∧
      lex.scalar_at input start = ok (.Ok (next, code, .Canonical)) ∧
      lex.utf8_width code = ok width ∧ width.val = scalar.utf8Size ∧
      code.val = scalar.toNat ∧ next.val = start.val + scalar.utf8Size := by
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
  have scanned : ∃ next code, lex.scalar_at input start = ok (.Ok (next, code, .Canonical)) ∧
      next.val = start.val + scalar.utf8Size ∧ code.val = scalar.toNat := by
    by_cases ascii : scalar.toNat ≤ 127
    · have shape : LiteralAscii scalar := ⟨literal.1, ascii, literal.2.1, literal.2.2.1⟩
      have same : byte.val = scalar.toNat := by
        rw [Runtime.utf8Bytes, ite_eq_left ascii] at encoded
        rw [← (List.cons.inj encoded).1, Runtime.octet_value (by omega)]
      obtain ⟨next, advanced, nextVal⟩ := ascii_one read
      have sizeOne : scalar.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr ascii
      exact ⟨next, _, ascii_scalar shape same read advanced, sizeOne.symm ▸ nextVal,
        (core.convert.num.FromU32U8.from_val_eq byte).trans same⟩
    · exact scalar_at_utf8_bytes input start scalar tail wire (by omega) literal.2.2.2
  obtain ⟨next, code, evaluated, nextVal, codeVal⟩ := scanned
  obtain ⟨width, measured, widthVal⟩ := lexerUtf8Width code scalar codeVal
  exact ⟨byte, next, code, width, read, notQuote, evaluated, measured, widthVal, codeVal, nextVal⟩

private theorem literal_body
    (input : Slice U8) (start : Usize) (chars : List Char) (tail : List U8)
    (literals : ∀ c ∈ chars, LiteralCharacter c)
    (wire : input.val.drop start.val =
      chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail) :
    ∃ ending codes, StringBody input start ending codes (stringBytes chars) .Canonical ∧
      codes.map (·.val) = chars.map Char.toNat ∧ ending.val = start.val + stringBytes chars + 1 := by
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
    exact ⟨ending, [], .close read close, rfl, by simpa only [empty, Nat.add_zero] using endVal⟩
  | cons scalar chars ih =>
    have splitWire : input.val.drop start.val = Runtime.utf8Bytes scalar.toNat ++
        (chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail) := by
      simpa only [List.flatMap_cons, List.append_assoc] using wire
    obtain ⟨byte, next, code, width, read, notQuote, checked, measured, widthVal, codeVal, nextVal⟩ :=
      translated_head input start scalar _ (literals scalar (by simp)) splitWire
    have consumed : next.val = start.val + (Runtime.utf8Bytes scalar.toNat).length := by
      rw [utf8Bytes_length]
      exact nextVal
    have suffix : input.val.drop next.val =
        chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail := by
      rw [consumed, ← List.drop_drop, splitWire, List.drop_left]
    obtain ⟨ending, codes, body, agreement, endVal⟩ :=
      ih next (fun c member => literals c (List.mem_cons_of_mem _ member)) suffix
    rw [stringBytes_cons, ← widthVal]
    have composed := StringBody.scalar read notQuote checked measured body
    exact ⟨ending, code :: codes, composed, by simp [codeVal, agreement], by omega⟩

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

/-- The translated parser reads a quoted literal UTF-8 prefix as exactly
the scalar string produced by the independent tokenizer, in either mode. -/
theorem parse_literal_utf8_string (canonical : Bool) (chars : List Char) (tail : List U8)
    (literals : ∀ c ∈ chars, LiteralCharacter c)
    (wire : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      ('"' :: chars ++ ['"']).flatMap String.utf8EncodeChar ++
        tail.map (fun byte => UInt8.ofNat byte.val))
    (room : stringBytes chars ≤ limits.string_bytes_max.val) :
    ∃ ending, parse.string input start limits (if canonical then .Canonical else .Alternate) =
        ok (.Ok ending) ∧ ending.val = start.val + stringBytes chars + 2 ∧
      (∃ first, start + 1#usize = ok first ∧ NameScalars input first chars) ∧
      (if canonical then canonicalTokens else generalTokens) ('"' :: chars ++ ['"']) =
        some [.string chars] := by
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
  obtain ⟨ending, codes, body, agrees, endVal⟩ :=
    literal_body input first chars tail literals (firstVal.symm ▸ after)
  have quoted : QuotedBody input start ending limits.string_bytes_max .Canonical :=
    ⟨first, codes, stringBytes chars, read, advance, body, room⟩
  obtain ⟨decoded, names, decodedAgrees, _⟩ := body.name_scalars
  have same : decoded = chars := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
    (decodedAgrees.trans agrees)
  refine ⟨ending, ?_, by omega, ⟨first, advance, same ▸ names⟩, literal_tokens canonical chars literals⟩
  cases canonical
  · exact (parse_general_string_iff ..).mpr ⟨.Canonical, quoted⟩
  · exact (parse_canonical_string_iff ..).mpr quoted

private theorem byte_position (read : lex.byte input position = ok (.Ok byte)) :
    position.val < input.length ∧ input.val[position.val]? = some byte := by
  have inside : position.val < input.length := by
    by_contra! outside
    rw [lexerByteOutOfBounds input position outside] at read
    cases ok_injective read
  have same : input.val[position.val] = byte :=
    core.result.Result.Ok.inj (ok_injective ((lexerByteInBounds input position inside).symm.trans read))
  exact ⟨inside, by rw [List.getElem?_eq_getElem inside, same]⟩

private theorem literal_source
    (body : StringBody input start ending codes bytes spelling)
    (raw : ∀ pos, start.val ≤ pos → pos < ending.val → input.val[pos]? ≠ some 92#u8) :
    ∃ (chars : List Char) (tail : List U8), (∀ c ∈ chars, LiteralCharacter c) ∧
      chars.map Char.toNat = codes.map (·.val) ∧ spelling = .Canonical ∧
      input.val.drop start.val =
        chars.flatMap (fun c => Runtime.utf8Bytes c.toNat) ++ 34#u8 :: tail := by
  induction body with
  | @close position _ quote _ =>
    obtain ⟨inside, octet⟩ := byte_position quote
    have atQuote := (List.getElem?_eq_some_iff.mp octet).2
    exact ⟨[], input.val.drop (position.val + 1), by simp, rfl, rfl,
      by rw [List.drop_eq_getElem_cons inside, atQuote]; rfl⟩
  | @scalar position byte next code spelling width ending codes bytes later
      head _ eval _ remaining ih =>
    obtain ⟨_, octet⟩ := byte_position head
    have within := scalar_at_progress input position
    rw [eval, WP.spec_ok] at within
    have nextAfter : position.val < next.val := by
      obtain ⟨_, _, _, _, positive, consumed⟩ := within
      omega
    have consumed := remaining.work
    have notEscape : byte ≠ 92#u8 := by
      intro same
      exact raw position.val (by omega) (by omega) (same ▸ octet)
    obtain ⟨lower, notQuote, notSlash, minimal, nextVal, ⟨suffix, source⟩, _⟩ :=
      scalar_at_raw_source eval head notEscape
    obtain ⟨chars, tail, literals, agrees, rfl, trailing⟩ :=
      ih (fun pos afterNext beforeEnd => raw pos (by omega) beforeEnd)
    have valid : InteroperableCode code := within.2.1
    let scalar := codeCharacter code valid
    have scalarVal : scalar.toNat = code.val := codeCharacter_toNat code valid
    have expected : LiteralCharacter scalar := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro same
        apply notQuote
        exact scalarVal.symm.trans (congrArg Char.toNat same)
      · intro same
        apply notSlash
        exact scalarVal.symm.trans (congrArg Char.toNat same)
      · simpa [Rfc.InteroperableScalar, scalarVal] using valid.2
    have suffixEq : input.val.drop next.val = suffix := by
      rw [nextVal, ← List.drop_drop, source, List.drop_left]
    refine ⟨scalar :: chars, tail, ?_, by simp [scalarVal, agrees], ?_, ?_⟩
    · intro c member
      rcases List.mem_cons.mp member with rfl | later
      · exact expected
      · exact literals c later
    · simp [minimal, combineSpelling]
    · rw [source, ← suffixEq, trailing, List.flatMap_cons, List.append_assoc, scalarVal]

/-- A bounded scanner-body derivation that consumed literal bytes only has
the same characters, spelling, and wire prefix as the independent
UTF-8 tokenization. -/
theorem StringBody.literal_tokens_source (canonical : Bool)
    (body : StringBody input start ending codes bytes spelling)
    (raw : ∀ pos, start.val ≤ pos → pos < ending.val → input.val[pos]? ≠ some 92#u8) :
    ∃ (chars : List Char) (tail : List U8), chars.map Char.toNat = codes.map (·.val) ∧
      spelling = .Canonical ∧ stringBytes chars = bytes ∧
      (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
        (chars ++ ['"']).flatMap String.utf8EncodeChar ++ tail.map (fun byte => UInt8.ofNat byte.val) ∧
      (if canonical then canonicalTokens else generalTokens) ('"' :: chars ++ ['"']) =
        some [.string chars] := by
  obtain ⟨chars, tail, literals, agrees, minimal, wire⟩ := literal_source body raw
  refine ⟨chars, tail, agrees, minimal, body.decoded_bytes agrees, ?_, literal_tokens canonical chars literals⟩
  rw [wire, List.map_append, encoded_body_chars, List.flatMap_append]
  have quote : String.utf8EncodeChar '"' = [UInt8.ofNat (34#u8).val] := by decide
  simp [quote, List.append_assoc]

end JsonProtoSpec
