module

public import JoseThumbprintCodec
public import JoseJwkSound
public import JoseSharedBase64Encode
public import JsonProtoSpec.StringScan
public import JsonProtoSpec.ParserBounds
import all JsonProtoSpec.ParserBounds
import all JsonProtoSpec.Base64

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec
open Wire (byte byte_val Bytes)

private def LiteralAscii (octet : U8) : Prop :=
  32 ≤ octet.val ∧ octet.val ≤ 127 ∧ octet ≠ 34#u8 ∧ octet ≠ 92#u8

private instance (octet : U8) : Decidable (LiteralAscii octet) := by
  unfold LiteralAscii
  infer_instance

private theorem literal_all (text : Bytes) (checked : text.all (fun b => decide (LiteralAscii b)) = true) :
    ∀ octet ∈ text, LiteralAscii octet :=
  fun octet member => of_decide_eq_true (List.all_eq_true.mp checked octet member)

private theorem alphabet_literal (digit : Nat) : LiteralAscii (byte (Base64.symbol digit)) := by
  have range : 45 ≤ Base64.symbol digit ∧ Base64.symbol digit ≤ 122 ∧ Base64.symbol digit ≠ 92 := by
    unfold Base64.symbol
    repeat' (split <;> try omega)
  have octet : (byte (Base64.symbol digit)).val = Base64.symbol digit := by
    rw [byte_val, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro equal
    have literal := congrArg UScalar.val equal
    rw [octet] at literal
    change Base64.symbol digit = 34 at literal
    omega
  · intro equal
    have literal := congrArg UScalar.val equal
    rw [octet] at literal
    exact range.2.2 literal

private theorem encoded_literals (raw : List Nat) :
    ∀ octet ∈ (Base64.encode raw).map byte, LiteralAscii octet := by
  match raw with
  | [] => simp [Base64.encode]
  | [_] => simp [Base64.encode, alphabet_literal]
  | [_, _] => simp [Base64.encode, alphabet_literal]
  | _ :: _ :: _ :: rest =>
    simp [Base64.encode, alphabet_literal]
    intro octet member
    exact encoded_literals rest _ (List.mem_map_of_mem member)

private theorem literal_byte {source : Slice U8} {position : Usize} {octet : U8}
    (seen : source.val[position.val]? = some octet) :
    lex.byte source position = ok (.Ok octet) := by
  have inside := (List.getElem?_eq_some_iff.mp seen).1
  have indexed := lexerByteInBounds source position inside
  rw [List.getElem?_eq_getElem inside] at seen
  simpa only [Option.some.inj seen] using indexed

private theorem advance_byte {source : Slice U8} {position : Usize} {octet : U8}
    (seen : source.val[position.val]? = some octet) :
    ∃ next, position + 1#usize = ok next ∧ next.val = position.val + 1 := by
  have inside := (List.getElem?_eq_some_iff.mp seen).1
  have bounded := Slice.length_ineq source
  exact JsonProtoSpec.Runtime.ok_value (Usize.add_spec (by scalar_tac))

private theorem quoted_ascii_body (source : Slice U8) (text tail : List U8)
    (literal : ∀ octet ∈ text, LiteralAscii octet) (start : Usize)
    (written : source.val.drop start.val = text ++ 34#u8 :: tail) :
    ∃ ending, ending.val = start.val + text.length + 1 ∧
      StringBody source start ending (text.map core.convert.num.FromU32U8.from) text.length .Canonical := by
  induction text generalizing start with
  | nil =>
    have seen : source.val[start.val]? = some 34#u8 := by
      simpa only [List.head?_drop, List.nil_append, List.head?_cons] using congrArg List.head? written
    obtain ⟨ending, advances, location⟩ := advance_byte seen
    exact ⟨ending, location, .close (literal_byte seen) advances⟩
  | cons octet text ih =>
    obtain ⟨low, high, notQuote, notEscape⟩ := literal octet (by simp)
    have seen : source.val[start.val]? = some octet := by
      simpa only [List.head?_drop, List.cons_append, List.head?_cons] using congrArg List.head? written
    obtain ⟨next, advances, location⟩ := advance_byte seen
    have remaining : source.val.drop next.val = text ++ 34#u8 :: tail := by
      rw [location, List.drop_add_one_eq_tail_drop, written]
      rfl
    obtain ⟨ending, position, body⟩ :=
      ih (fun b inText => literal b (List.mem_cons_of_mem _ inText)) next remaining
    have read : lex.scalar_at source start =
        ok (.Ok (next, core.convert.num.FromU32U8.from octet, .Canonical)) := by
      simp only [lex.scalar_at, literal_byte seen, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      split
      · exact (notEscape rfl).elim
      · exact (notQuote rfl).elim
      · have nonControl : ¬ octet.val ≤ 31 := by omega
        simp [nonControl, low, high, advances, lift]
    have width : lex.utf8_width (core.convert.num.FromU32U8.from octet) = ok 1#usize := by
      simp [lex.utf8_width, UScalar.le_equiv, core.convert.num.FromU32U8.from_val_eq, high]
    refine ⟨ending, by simp only [List.length_cons]; omega, ?_⟩
    have appended := StringBody.scalar (literal_byte seen) notQuote read width body
    simpa [combineSpelling, Nat.add_comm] using appended

private theorem literal_utf8 {chars : List Char} {text : Bytes}
    (codes : chars.map Char.toNat = text.map UScalar.val)
    (ascii : ∀ octet ∈ text, LiteralAscii octet) : JoseJsonNames.nameBytes chars = text := by
  induction chars generalizing text with
  | nil => cases text <;> simp_all [JoseJsonNames.nameBytes, JoseProtoSpec.utf8]
  | cons c chars ih =>
    cases text with
    | nil => simp at codes
    | cons octet text =>
      obtain ⟨head, tail⟩ := List.cons.inj codes
      have upper := (ascii octet (by simp)).2.1
      change c.val.toNat = octet.val at head
      have asciiChar : c.val.toNat ≤ 127 := head.symm ▸ upper
      have rest := ih tail (fun b seen => ascii b (List.mem_cons_of_mem _ seen))
      simp only [JoseJsonNames.nameBytes, JoseProtoSpec.utf8, String.toUTF8_eq_toByteArray,
        String.toByteArray_ofList] at rest ⊢
      rw [List.utf8Encode_cons, List.utf8Encode_singleton, ByteArray.toList_data_append,
        List.toList_data_toByteArray, List.map_append, rest, String.utf8EncodeChar, ite_eq_left asciiChar]
      simp only [List.map_cons, List.map_nil, List.singleton_append, UInt8.toNat_ofNat']
      congr 1
      apply UScalar.eq_of_val_eq
      rw [byte_val, Nat.mod_eq_of_lt (by omega : c.val.toNat < 256),
        Nat.mod_eq_of_lt (by omega : c.val.toNat < 256)]
      exact head

private theorem scan_literal_ascii (source : Slice U8) (start : Usize) (text tail : List U8)
    (literal : ∀ octet ∈ text, LiteralAscii octet)
    (written : source.val.drop start.val = 34#u8 :: text ++ 34#u8 :: tail)
    (limit : Usize) (room : text.length ≤ limit.val) :
    ∃ ending, ending.val = start.val + text.length + 2 ∧
      lex.scan_string source start limit = ok (.Ok (ending, .Canonical)) ∧
      ScalarText source ⟨start, ending⟩ text := by
  have seen : source.val[start.val]? = some 34#u8 := by
    simpa only [List.head?_drop, List.cons_append, List.head?_cons] using congrArg List.head? written
  obtain ⟨next, advances, location⟩ := advance_byte seen
  have remaining : source.val.drop next.val = text ++ 34#u8 :: tail := by
    rw [location, List.drop_add_one_eq_tail_drop, written]
    rfl
  obtain ⟨ending, endpoint, body⟩ := quoted_ascii_body source text tail literal next remaining
  obtain ⟨chars, names, codes, _⟩ := body.name_scalars
  have meanings : chars.map Char.toNat = text.map UScalar.val := by
    rw [codes, List.map_map]
    exact List.map_congr_left (fun b _ => core.convert.num.FromU32U8.from_val_eq b)
  exact ⟨ending, by omega, (scan_string_iff _ _ _ _ _).mpr
    ⟨next, _, _, literal_byte seen, advances, body, room⟩,
    next, chars, advances, names, (literal_utf8 meanings literal).symm⟩

private def jwkHead : Bytes := JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\""
private def jwkTail : Bytes := JoseProtoSpec.utf8 "\",\"alg\":\"Ed25519\"}"

private def JwkWire (source : Slice U8) (key : fictionet_proto_jose.jwk.PublicJwk) : Prop :=
  source.val = jwkHead ++ JoseProtoSpec.base64url key.x.val ++ jwkTail

private theorem jwk_key_layout {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) : source.val.drop 33 =
      34#u8 :: JoseProtoSpec.base64url key.x.val ++ 34#u8 :: JoseProtoSpec.utf8 ",\"alg\":\"Ed25519\"}" := by
  let initial := JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":"
  have opening : jwkHead = initial ++ [34#u8] := by decide
  have initialLength : initial.length = 33 := by decide
  have suffix : jwkTail = 34#u8 :: JoseProtoSpec.utf8 ",\"alg\":\"Ed25519\"}" := by decide
  rw [wire, opening, suffix, List.append_assoc, List.append_assoc, ← initialLength, List.drop_left]
  rfl

/-- The symbolic public-key field in the emitted JWK consumes exactly the
43 base64url bytes between quotes and is always a canonical JSON string. -/
theorem emitted_jwk_key_scan {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (output : source.val = JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" ++
      JoseProtoSpec.base64url key.x.val ++ JoseProtoSpec.utf8 "\",\"alg\":\"Ed25519\"}")
    {limit : Usize} (room : 43 ≤ limit.val) :
    lex.scan_string source 33#usize limit = ok (.Ok (78#usize, .Canonical)) := by
  let text := JoseProtoSpec.base64url key.x.val
  have length : text.length = 43 := JoseProtoSpec.base64url_key_length _ (by simp)
  obtain ⟨ending, endpoint, run, _⟩ := scan_literal_ascii source 33#usize text _
    (encoded_literals _) (jwk_key_layout (key := key) output) limit (by omega)
  have same : ending = 78#usize := UScalar.eq_of_val_eq (by simpa [length] using endpoint)
  simpa only [same] using run

private def LiteralToken (source : Slice U8) (limits : fictionet_proto_json.Limits)
    (start ending : Usize) (text : Bytes) : Prop :=
  parse.string source start limits .Alternate = ok (.Ok ending) ∧ ScalarText source ⟨start, ending⟩ text

private theorem literal_token {source : Slice U8} {limits : fictionet_proto_json.Limits} {start ending : Usize} {text tail : Bytes}
    (written : source.val.drop start.val = 34#u8 :: text ++ 34#u8 :: tail)
    (literal : ∀ octet ∈ text, LiteralAscii octet) (length : ending.val = start.val + text.length + 2)
    (room : text.length ≤ limits.string_bytes_max.val) : LiteralToken source limits start ending text := by
  obtain ⟨actual, endpoint, scan, meaning⟩ := scan_literal_ascii source start text tail literal written _ room
  have same : actual = ending := UScalar.eq_of_val_eq (endpoint.trans length.symm)
  subst actual
  exact ⟨by simp [parse.string, scan, parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch], meaning⟩

private theorem jwk_front_token {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) (limits : fictionet_proto_json.Limits) (start ending : Usize) (text : Bytes)
    (front : start.val ≤ jwkHead.length)
    (layout : jwkHead.drop start.val = 34#u8 :: text ++ 34#u8 :: jwkHead.drop ending.val)
    (literal : ∀ octet ∈ text, LiteralAscii octet) (length : ending.val = start.val + text.length + 2)
    (room : text.length ≤ limits.string_bytes_max.val) : LiteralToken source limits start ending text := by
  apply literal_token (tail := jwkHead.drop ending.val ++ (JoseProtoSpec.base64url key.x.val ++ jwkTail))
    _ literal length room
  rw [wire, List.append_assoc, List.drop_append_of_le_length front, layout]
  simp only [List.cons_append, List.append_assoc]

private theorem jwk_back_token {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) (limits : fictionet_proto_json.Limits) (start ending : Usize) (text : Bytes)
    (back : 77 ≤ start.val)
    (layout : jwkTail.drop (start.val - 77) = 34#u8 :: text ++ 34#u8 :: jwkTail.drop (ending.val - 77))
    (literal : ∀ octet ∈ text, LiteralAscii octet) (length : ending.val = start.val + text.length + 2)
    (room : text.length ≤ limits.string_bytes_max.val) : LiteralToken source limits start ending text := by
  have encodingSize := JoseProtoSpec.base64url_key_length key.x.val (by simp)
  have fixedSize : jwkHead.length = 34 := by decide
  have offset : (jwkHead ++ JoseProtoSpec.base64url key.x.val).length = 77 := by simp [fixedSize, encodingSize]
  apply literal_token (tail := jwkTail.drop (ending.val - 77)) _ literal length room
  rw [wire, List.drop_append, List.drop_of_length_le (by simpa [offset] using back),
    List.nil_append, offset, layout]

private theorem jwk_key_token {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) (limits : fictionet_proto_json.Limits) (room : 43 ≤ limits.string_bytes_max.val) :
    LiteralToken source limits 33#usize 78#usize (JoseProtoSpec.base64url key.x.val) := by
  let text := JoseProtoSpec.base64url key.x.val
  have length : text.length = 43 := JoseProtoSpec.base64url_key_length _ (by simp)
  refine literal_token (jwk_key_layout wire) (encoded_literals _) ?_ (show text.length ≤ _ by omega)
  change 78 = 33 + text.length + 2
  omega

private structure JwkTokens (source : Slice U8) (limits : fictionet_proto_json.Limits)
    (key : fictionet_proto_jose.jwk.PublicJwk) : Prop where
  curveName : LiteralToken source limits 1#usize 6#usize (JoseProtoSpec.utf8 "crv")
  curve : LiteralToken source limits 7#usize 16#usize (JoseProtoSpec.utf8 "Ed25519")
  typeName : LiteralToken source limits 17#usize 22#usize (JoseProtoSpec.utf8 "kty")
  keyType : LiteralToken source limits 23#usize 28#usize (JoseProtoSpec.utf8 "OKP")
  keyName : LiteralToken source limits 29#usize 32#usize (JoseProtoSpec.utf8 "x")
  keyText : LiteralToken source limits 33#usize 78#usize (JoseProtoSpec.base64url key.x.val)
  algorithmName : LiteralToken source limits 79#usize 84#usize (JoseProtoSpec.utf8 "alg")
  algorithm : LiteralToken source limits 85#usize 94#usize (JoseProtoSpec.utf8 "Ed25519")

private theorem jwk_tokens {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) (limits : fictionet_proto_json.Limits) (room : 43 ≤ limits.string_bytes_max.val) :
    JwkTokens source limits key := by
  constructor
  case keyText => exact jwk_key_token wire limits room
  case algorithmName =>
    apply jwk_back_token wire
    · decide
    · decide
    · exact literal_all _ (by decide)
    · decide
    · exact Nat.le_trans (by decide : (JoseProtoSpec.utf8 "alg").length ≤ 43) room
  case algorithm =>
    apply jwk_back_token wire
    · decide
    · decide
    · exact literal_all _ (by decide)
    · decide
    · exact Nat.le_trans (by decide : (JoseProtoSpec.utf8 "Ed25519").length ≤ 43) room
  all_goals
    apply jwk_front_token wire
    · decide
    · decide
    · exact literal_all _ (by decide)
    · decide
    · exact Nat.le_trans (m := 43) (by decide) room

private theorem parsed_byte {source : Slice U8} {position : Usize} {octet : U8}
    (seen : source.val[position.val]? = some octet) : parse.byte source position = ok octet := by
  have fits := (List.getElem?_eq_some_iff.mp seen).1
  have inside : position < Slice.len source := by scalar_tac
  simp [parse.byte, inside, Slice.index_usize, seen]

private theorem jwk_front_byte {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) (position : Usize) (octet : U8)
    (fits : position.val < jwkHead.length) (fixed : jwkHead[position.val]? = some octet) :
    parse.byte source position = ok octet := by
  apply parsed_byte
  rw [wire, List.append_assoc, List.getElem?_append_left fits]
  exact fixed

private theorem jwk_back_byte {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) (position : Usize) (octet : U8)
    (back : 77 ≤ position.val) (fixed : jwkTail[position.val - 77]? = some octet) :
    parse.byte source position = ok octet := by
  have encodingSize := JoseProtoSpec.base64url_key_length key.x.val (by simp)
  have fixedSize : jwkHead.length = 34 := by decide
  have offset : (jwkHead ++ JoseProtoSpec.base64url key.x.val).length = 77 := by simp [fixedSize, encodingSize]
  apply parsed_byte
  rw [wire, List.getElem?_append_right (by simpa [offset] using back), offset]
  exact fixed

private theorem skip_nonwhite {source : Slice U8} {position : Usize} {octet : U8}
    (read : parse.byte source position = ok octet)
    (nonwhite : octet ≠ 32#u8 ∧ octet ≠ 9#u8 ∧ octet ≠ 13#u8 ∧ octet ≠ 10#u8) :
    parse.skip source position .Alternate = ok (.Ok position) := by
  change parse.skip_loop source .Alternate position = _
  rw [parse.skip_loop, read]
  simp only [bind_ok]
  split
  · exact (nonwhite.1 rfl).elim
  · exact (nonwhite.2.1 rfl).elim
  · exact (nonwhite.2.2.1 rfl).elim
  · exact (nonwhite.2.2.2 rfl).elim
  · simp

private theorem compare_tokens {source : Slice U8} {left right : Span} {a b : List Char}
    (leftText : ScalarText source left (JoseJsonNames.nameBytes a))
    (rightText : ScalarText source right (JoseJsonNames.nameBytes b)) :
    lex.compare_strings source left.start right.start = ok (.Ok (scalarNameOrder a b)) := by
  obtain ⟨first, chars, advances, named, equal⟩ := leftText
  obtain ⟨other, rest, more, otherName, same⟩ := rightText
  have leftEq := JoseJsonNames.nameBytes_injective equal
  have rightEq := JoseJsonNames.nameBytes_injective same
  subst chars rest
  simp [lex.compare_strings, advances, more, compareNames named otherName]

private def objectRoot : Node := { Node.EMPTY with kind := .Object, span := ⟨0#usize, 1#usize⟩ }

private def stringNode (span : Span) : Node := { Node.EMPTY with kind := .String, span }

private theorem parse_value_string {source : Slice U8} {limits : fictionet_proto_json.Limits}
    {start ending depth : Usize} (quote : parse.byte source start = ok 34#u8)
    (scanned : parse.string source start limits .Alternate = ok (.Ok ending)) :
    parse.value source start depth limits .Alternate = ok (.Ok (stringNode ⟨start, ending⟩)) := by
  rw [parse.value, parse.value_parts, quote, bind_ok]
  split <;> try contradiction
  simp [parse.value_end, scanned, stringNode, core.result.Result.Insts.CoreOpsTry.branch]

private theorem read_set {capacity : Usize} (nodes : Array Node capacity) (write read : Usize)
    (value : Node) (inside : read.val < capacity.val) :
    Array.index_usize (Aeneas.Std.Array.set nodes write value) read =
      if write = read then ok value else Array.index_usize nodes read := by
  by_cases same : write = read
  · subst write
    have fits : read.val < nodes.val.length := by simpa using inside
    simp [Array.index_usize, Array.getElem?_Usize_eq, Array.set_val_eq, List.getElem?_set_self fits]
  · have different : write.val ≠ read.val := fun equal => same (UScalar.eq_of_val_eq equal)
    simp [Array.index_usize, Array.getElem?_Usize_eq, Array.set_val_eq, List.getElem?_set_ne different, same]

private def pushedIndex {capacity : Usize} (index : parse.Index capacity) (node : Node) (next : Usize) :
    parse.Index capacity := ⟨Aeneas.Std.Array.set index.nodes index.len node, next⟩

private theorem push_model {capacity : Usize} (index : parse.Index capacity) (node : Node) (next : Usize)
    (room : index.len.val < capacity.val) (increment : next.val = index.len.val + 1) :
    parse.Index.push index node = ok (.Ok index.len, pushedIndex index node next) := by
  obtain ⟨state, result, stored, count, _⟩ := JsonProtoSpec.Runtime.push_room index node room
  have same : state.len = next := UScalar.eq_of_val_eq (count.trans increment.symm)
  simpa [pushedIndex, ← stored, ← same] using result

private theorem step_child {capacity : Usize} {index pushed final : parse.Index capacity}
    {source : Slice U8} {limits : fictionet_proto_json.Limits} {cursor : parse.Cursor}
    {nameStart nameEnd valueStart previous : Usize} {parent value : Node}
    (parentRead : Array.index_usize index.nodes cursor.parent = ok parent)
    (object : parent.kind = .Object) (available : parent.members ≠ limits.object_members_max)
    (atName : cursor.position = nameStart) (nameRead : parse.byte source nameStart = ok 34#u8)
    (phase : cursor.phase = .First ∨ cursor.phase = .Next)
    (nameToken : parse.string source nameStart limits .Alternate = ok (.Ok nameEnd))
    (colon : parse.byte source nameEnd = ok 58#u8) (advance : nameEnd + 1#usize = ok valueStart)
    (quote : parse.byte source valueStart = ok 34#u8)
    (valueRead : parse.value source valueStart cursor.depth limits .Alternate = ok (.Ok value))
    (string : value.kind = .String)
    (reserve : parse.Index.push index {value with «name» := ⟨nameStart, nameEnd⟩, parent := cursor.parent} =
      ok (.Ok index.len, pushed))
    (select : parse.child_predecessor source pushed parent ⟨nameStart, nameEnd⟩ .Alternate = ok (.Ok previous))
    (link : parse.Index.link pushed cursor.parent index.len previous = ok final) :
    parse.Index.step index source cursor limits .Alternate =
      ok (.Ok ⟨cursor.parent, value.span.end, cursor.depth, .After⟩, final) := by
  have skipName := skip_nonwhite nameRead (by decide)
  have skipColon := skip_nonwhite colon (by decide)
  have skipValue := skip_nonwhite quote (by decide)
  -- The translated child reads the value's parts, writes them into the slot
  -- and searches with a copy of the parent's kind, first and last fields.
  have parts : ∃ kind span, parse.value_parts source valueStart cursor.depth limits .Alternate =
      ok (.Ok (kind, span)) ∧ value = { Node.EMPTY with kind, span } := by
    unfold parse.value at valueRead
    obtain ⟨parts, partsRead, rest⟩ := (Runtime.bind_returns _ _ _).mp valueRead
    cases parts with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    | Ok parts =>
      obtain ⟨kind, span⟩ := parts
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
      exact ⟨kind, span, partsRead, (core.result.Result.Ok.inj (ok_injective rest)).symm⟩
  obtain ⟨kind, span, partsRead, rfl⟩ := parts
  have reserveParts : parse.Index.push_parts index kind span ⟨nameStart, nameEnd⟩ cursor.parent =
      ok (.Ok index.len, pushed) := by
    rw [Runtime.push_parts_matches]
    exact reserve
  have kindString : kind = .String := string
  have child : parse.Index.child index source cursor nameStart limits .Alternate =
      ok (.Ok ⟨cursor.parent, span.end, cursor.depth, .After⟩, final) := by
    simp only [parse.Index.child, parentRead, bind_ok, parse.child_prefix, object,
      ↓reduceIte, available, nameToken, core.result.Result.Insts.CoreOpsTry.branch, skipColon,
      colon, bne_self_eq_false, Bool.false_eq_true, advance, skipValue, partsRead, reserveParts,
      uncurry_apply_pair, Runtime.predecessor_snapshot, select, link]
    simp [parse.enter_parts, kindString]
  rcases phase with first | next
  · simp [parse.Index.step, atName, skipName, nameRead, parentRead, object, first, child,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [parse.Index.step, atName, skipName, nameRead, parentRead, object, next, child,
      core.result.Result.Insts.CoreOpsTry.branch]

private theorem step_comma {capacity : Usize} {index : parse.Index capacity}
    {source : Slice U8} {limits : fictionet_proto_json.Limits} {slot position following depth : Usize}
    {root : Node}
    (parentRead : Array.index_usize index.nodes slot = ok root) (object : root.kind = .Object)
    (comma : parse.byte source position = ok 44#u8) (advance : position + 1#usize = ok following) :
    parse.Index.step index source ⟨slot, position, depth, .After⟩ limits .Alternate =
      ok (.Ok ⟨slot, following, depth, .Next⟩, index) := by
  have skip := skip_nonwhite comma (by decide)
  simp [parse.Index.step, skip, parentRead, object, comma, advance, core.result.Result.Insts.CoreOpsTry.branch]

private def spliceIndex {capacity : Usize} (pending : parse.Index capacity)
    (child previous members : Usize) (parent member predecessor : Node) : parse.Index capacity :=
  let head := if previous = NO_NODE then
    (Aeneas.Std.Array.set pending.nodes 0#usize { parent with first := child },
      parent.first, { parent with first := child })
  else
    (Aeneas.Std.Array.set pending.nodes previous { predecessor with next := child },
      predecessor.next, parent)
  { pending with nodes :=
      JsonProtoSpec.Runtime.linkedNodes head.1 0#usize child head.2.1 head.2.2 member members }

private theorem splice_model {capacity : Usize} {pending : parse.Index capacity}
    {child previous members : Usize} {parent member predecessor : Node}
    (readParent : Array.index_usize pending.nodes 0#usize = ok parent)
    (readChild : Array.index_usize pending.nodes child = ok member)
    (readPred : previous ≠ NO_NODE → Array.index_usize pending.nodes previous = ok predecessor)
    (childNotRoot : child ≠ 0#usize)
    (predDistinct : previous ≠ NO_NODE → previous ≠ 0#usize ∧ previous ≠ child)
    (advance : parent.members + 1#usize = ok members) :
    parse.Index.link pending 0#usize child previous = ok (spliceIndex pending child previous members parent member predecessor) :=
  JsonProtoSpec.Runtime.link_refines pending 0#usize child previous members parent member predecessor
    readParent readChild readPred childNotRoot predDistinct advance

private theorem select_append {capacity : Usize} {pending : parse.Index capacity}
    {source : Slice U8} {parent previousNode : Node} {memberName : Span}
    (object : parent.kind = .Object) (present : parent.last ≠ NO_NODE)
    (read : Array.index_usize pending.nodes parent.last = ok previousNode)
    (before : lex.compare_strings source previousNode.name.start memberName.start = ok (.Ok .Before)) :
    parse.child_predecessor source pending parent memberName .Alternate = ok (.Ok parent.last) := by
  simp [parse.child_predecessor, object, present, read, before, core.result.Result.Insts.CoreOpsTry.branch]

private theorem select_insert_first {capacity : Usize} {pending : parse.Index capacity}
    {source : Slice U8} {parent lastNode firstNode : Node} {memberName : Span}
    (object : parent.kind = .Object) (present : parent.last ≠ NO_NODE) (first : parent.first ≠ NO_NODE)
    (readLast : Array.index_usize pending.nodes parent.last = ok lastNode)
    (readFirst : Array.index_usize pending.nodes parent.first = ok firstNode)
    (afterLast : lex.compare_strings source lastNode.name.start memberName.start = ok (.Ok .After))
    (afterFirst : lex.compare_strings source firstNode.name.start memberName.start = ok (.Ok .After)) :
    parse.child_predecessor source pending parent memberName .Alternate = ok (.Ok NO_NODE) := by
  have search : parse.insert_before source pending parent.first memberName.start = ok (.Ok NO_NODE) := by
    change parse.insert_before_loop source pending memberName.start NO_NODE parent.first = _
    rw [parse.insert_before_loop]
    simp [first, readFirst, afterFirst, core.result.Result.Insts.CoreOpsTry.branch]
  simp [parse.child_predecessor, object, present, readLast, afterLast, search,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem decode_continues {capacity : Usize} {index next : parse.Index capacity}
    {source : Slice U8} {limits : fictionet_proto_json.Limits} {cursor following : parse.Cursor}
    (continues : cursor.parent ≠ NO_NODE)
    (step : parse.Index.step index source cursor limits .Alternate = ok (.Ok following, next)) :
    parse.decode_loop source limits.input_bytes_max limits.depth_max limits.object_members_max limits.string_bytes_max
        .Alternate index cursor =
      parse.decode_loop source limits.input_bytes_max limits.depth_max limits.object_members_max limits.string_bytes_max
        .Alternate next following := by
  rw [parse.decode_loop]
  cases limits
  simp [continues, step, core.result.Result.Insts.CoreOpsTry.branch]

private theorem sentinel_large {i capacity : Usize} (small : i.val < capacity.val) : i ≠ NO_NODE := by
  intro eq
  rw [eq, NO_NODE] at small
  scalar_tac

private theorem add_one_eq {i j : Usize} (next : j.val = i.val + 1) : i + 1#usize = ok j := by
  obtain ⟨actual, added, exactPosition⟩ := JsonProtoSpec.Runtime.ok_value
    (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have same : actual = j := UScalar.eq_of_val_eq (exactPosition.trans next.symm)
  simpa only [same] using added

private theorem step_close_object {capacity : Usize} {index : parse.Index capacity}
    {source : Slice U8} {limits : fictionet_proto_json.Limits} {position ending : Usize} {root : Node}
    (inside : (0#usize : Usize).val < capacity.val)
    (read : Array.index_usize index.nodes 0#usize = ok root) (object : root.kind = .Object)
    (close : parse.byte source position = ok 125#u8) (advance : position + 1#usize = ok ending) :
    let updated := { root with span := { root.span with «end» := ending } }
    parse.Index.step index source ⟨0#usize, position, 1#usize, .After⟩ limits .Alternate =
      ok (.Ok ⟨root.parent, ending, 0#usize, .After⟩,
        { index with nodes := Aeneas.Std.Array.set index.nodes 0#usize updated }) := by
  let updated := { root with span := { root.span with «end» := ending } }
  have skip := skip_nonwhite close (by decide)
  have mutableRead : Array.index_mut_usize index.nodes 0#usize =
      ok (root, Aeneas.Std.Array.set index.nodes 0#usize) := by
    simp [Array.index_mut_usize, read, Bind.bind]
  have updatedRead : Array.index_usize (Aeneas.Std.Array.set index.nodes 0#usize updated) 0#usize =
      ok updated := by rw [read_set _ _ _ _ inside, ite_eq_left rfl]
  have down : (1#usize : Usize) - 1#usize = ok 0#usize := by
    obtain ⟨actual, subtract, exactPosition⟩ := JsonProtoSpec.Runtime.ok_value
      (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by decide))
    have same : actual = 0#usize := UScalar.eq_of_val_eq exactPosition.1
    simpa only [same] using subtract
  have closed : parse.Index.close index ⟨0#usize, position, 1#usize, .After⟩ position =
      ok (.Ok ⟨root.parent, ending, 0#usize, .After⟩,
        { index with nodes := Aeneas.Std.Array.set index.nodes 0#usize updated }) := by
    simp only [parse.Index.close, bind_ok, Bool.false_eq_true, ↓reduceIte, advance, mutableRead,
      uncurry_apply_pair, down]
    change (do let current ← Array.index_usize (Aeneas.Std.Array.set index.nodes 0#usize updated) 0#usize
               ok (core.result.Result.Ok (⟨current.parent, ending, 0#usize, .After⟩ : parse.Cursor),
                 {index with nodes := Aeneas.Std.Array.set index.nodes 0#usize updated})) = _
    rw [updatedRead]
    simp [Bind.bind, updated]
  simp [parse.Index.step, skip, read, object, close, closed, updated, core.result.Result.Insts.CoreOpsTry.branch]

private def jwkLeaf (nameSpan valueSpan : Span) : Node :=
  { stringNode valueSpan with «name» := nameSpan, parent := 0#usize }

private def jwkCurveNode : Node := jwkLeaf ⟨1#usize, 6#usize⟩ ⟨7#usize, 16#usize⟩
private def jwkTypeNode : Node := jwkLeaf ⟨17#usize, 22#usize⟩ ⟨23#usize, 28#usize⟩
private def jwkKeyNode : Node := jwkLeaf ⟨29#usize, 32#usize⟩ ⟨33#usize, 78#usize⟩
private def jwkAlgorithmNode : Node := jwkLeaf ⟨79#usize, 84#usize⟩ ⟨85#usize, 94#usize⟩

private def rootWithMembers (count first last : Usize) : Node :=
  { objectRoot with first, last, members := count }

private def closedJwkRoot : Node :=
  { rootWithMembers 4#usize 4#usize 3#usize with span := ⟨0#usize, 95#usize⟩ }

private theorem jwk_wire_length {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) : source.val.length = 95 := by
  have encodingSize := JoseProtoSpec.base64url_key_length key.x.val (by simp)
  have fixedBefore : jwkHead.length = 34 := by decide
  have fixedAfter : jwkTail.length = 18 := by decide
  rw [wire, List.length_append, List.length_append, fixedBefore, encodingSize, fixedAfter]

set_option maxHeartbeats 1500000 in
private theorem emitted_jwk_index {source : Slice U8} {key : fictionet_proto_jose.jwk.PublicJwk}
    (wire : JwkWire source key) (capacity : Usize) (limits : fictionet_proto_json.Limits)
    (nodeRoom : 5 ≤ capacity.val) (inputRoom : 95 ≤ limits.input_bytes_max.val)
    (depthRoom : 1 ≤ limits.depth_max.val) (memberRoom : 4 ≤ limits.object_members_max.val)
    (stringRoom : 43 ≤ limits.string_bytes_max.val) :
    ∃ index, parse.decode capacity source limits .Alternate = ok (.Ok index) ∧ index.len = 5#usize ∧
      Array.index_usize index.nodes 0#usize = ok closedJwkRoot ∧
      Array.index_usize index.nodes 1#usize = ok { jwkCurveNode with next := 2#usize } ∧
      Array.index_usize index.nodes 2#usize = ok { jwkTypeNode with next := 3#usize } ∧
      Array.index_usize index.nodes 3#usize = ok jwkKeyNode ∧
      Array.index_usize index.nodes 4#usize = ok { jwkAlgorithmNode with next := 1#usize } := by
  have s0 : (0#usize : Usize).val < capacity.val := by change 0 < _; omega
  have s1 : (1#usize : Usize).val < capacity.val := by change 1 < _; omega
  have s2 : (2#usize : Usize).val < capacity.val := by change 2 < _; omega
  have s3 : (3#usize : Usize).val < capacity.val := by change 3 < _; omega
  have s4 : (4#usize : Usize).val < capacity.val := by change 4 < _; omega
  have read0 (nodes : Array Node capacity) write value := read_set nodes write 0#usize value s0
  have read1 (nodes : Array Node capacity) write value := read_set nodes write 1#usize value s1
  have read2 (nodes : Array Node capacity) write value := read_set nodes write 2#usize value s2
  have read3 (nodes : Array Node capacity) write value := read_set nodes write 3#usize value s3
  have read4 (nodes : Array Node capacity) write value := read_set nodes write 4#usize value s4
  have notSentinel0 := sentinel_large s0
  have notSentinel1 := sentinel_large s1
  have notSentinel2 := sentinel_large s2
  have notSentinel3 := sentinel_large s3
  have fitsMembers (i : Usize) (less : i.val < 4) : i ≠ limits.object_members_max := by
    intro same
    rw [same] at less
    omega
  have tokens := jwk_tokens wire limits stringRoom
  have readHead (i : Usize) (b : U8) (inside : i.val < jwkHead.length)
      (seen : jwkHead[i.val]? = some b) := jwk_front_byte wire i b inside seen
  have readTail (i : Usize) (b : U8) (inside : 77 ≤ i.val)
      (seen : jwkTail[i.val - 77]? = some b) := jwk_back_byte wire i b inside seen
  have openBrace := readHead 0#usize 123#u8 (by decide) (by decide)
  have openSkip := skip_nonwhite openBrace (by decide)
  have depthAvailable : (0#usize : Usize) ≠ limits.depth_max := by
    intro same
    have zero : limits.depth_max.val = 0 := by rw [← same]; rfl
    omega
  have rootValue : parse.value source 0#usize 0#usize limits .Alternate = ok (.Ok objectRoot) := by
    rw [parse.value, parse.value_parts, openBrace, bind_ok]
    split <;> try contradiction
    simp [parse.value_end, depthAvailable, add_one_eq (i := 0#usize) (j := 1#usize) rfl,
      objectRoot, core.result.Result.Insts.CoreOpsTry.branch]
  let empty : parse.Index capacity := ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩
  let initial := pushedIndex empty objectRoot 1#usize
  have rootPush : parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ objectRoot =
      ok (.Ok 0#usize, initial) := push_model empty objectRoot 1#usize s0 rfl
  have rootInitial : Array.index_usize initial.nodes 0#usize = ok objectRoot := by
    simp [initial, pushedIndex, empty, read0]

  let pendingCurve := pushedIndex initial jwkCurveNode 2#usize
  let afterCurve := spliceIndex pendingCurve 1#usize NO_NODE 1#usize objectRoot jwkCurveNode Node.EMPTY
  let curveParent := rootWithMembers 1#usize 1#usize 1#usize
  have curvePush := push_model initial jwkCurveNode 2#usize s1 rfl
  have curveLink : parse.Index.link pendingCurve 0#usize 1#usize NO_NODE = ok afterCurve := by
    apply splice_model
    · exact JsonProtoSpec.Runtime.lookup_set_other (updated := 1#usize) rootInitial (by decide) _
    · simp [pendingCurve, pushedIndex, initial, read1]
    · simp
    · decide
    · simp
    · simpa [objectRoot, Node.EMPTY] using add_one_eq (i := 0#usize) (j := 1#usize) (by decide)
  have curveSelect : parse.child_predecessor source pendingCurve objectRoot ⟨1#usize, 6#usize⟩ .Alternate =
      ok (.Ok NO_NODE) := by simp [parse.child_predecessor, objectRoot, Node.EMPTY]
  have curveStep : parse.Index.step initial source ⟨0#usize, 1#usize, 1#usize, .First⟩ limits .Alternate =
      ok (.Ok ⟨0#usize, 16#usize, 1#usize, .After⟩, afterCurve) :=
    step_child rootInitial rfl (by simpa [objectRoot, Node.EMPTY] using fitsMembers 0#usize (by decide)) rfl
      (readHead 1#usize 34#u8 (by decide) (by decide)) (.inl rfl) tokens.curveName.1
      (readHead 6#usize 58#u8 (by decide) (by decide)) (add_one_eq rfl)
      (readHead 7#usize 34#u8 (by decide) (by decide))
      (parse_value_string (readHead 7#usize 34#u8 (by decide) (by decide)) tokens.curve.1)
      rfl curvePush curveSelect curveLink
  have afterCurveRoot : Array.index_usize afterCurve.nodes 0#usize = ok curveParent := by
    simp [afterCurve, spliceIndex, JsonProtoSpec.Runtime.linkedNodes, objectRoot, Node.EMPTY,
      curveParent, rootWithMembers, read0]
  have afterCurveLeaf : Array.index_usize afterCurve.nodes 1#usize = ok jwkCurveNode := by
    simp [afterCurve, spliceIndex, JsonProtoSpec.Runtime.linkedNodes, objectRoot, Node.EMPTY,
      jwkCurveNode, jwkLeaf, stringNode, read1]
  have commaCurve : parse.Index.step afterCurve source ⟨0#usize, 16#usize, 1#usize, .After⟩ limits .Alternate =
      ok (.Ok ⟨0#usize, 17#usize, 1#usize, .Next⟩, afterCurve) :=
    step_comma afterCurveRoot rfl (readHead 16#usize 44#u8 (by decide) (by decide)) (add_one_eq rfl)

  let pendingType := pushedIndex afterCurve jwkTypeNode 3#usize
  let afterType := spliceIndex pendingType 2#usize 1#usize 2#usize curveParent jwkTypeNode jwkCurveNode
  let typeParent := rootWithMembers 2#usize 1#usize 2#usize
  have typePush := push_model afterCurve jwkTypeNode 3#usize s2 rfl
  have pendingTypeRoot : Array.index_usize pendingType.nodes 0#usize = ok curveParent := by
    exact JsonProtoSpec.Runtime.lookup_set_other (updated := 2#usize) afterCurveRoot (by decide) _
  have pendingTypeLeaf : Array.index_usize pendingType.nodes 1#usize = ok jwkCurveNode := by
    exact JsonProtoSpec.Runtime.lookup_set_other (updated := 2#usize) afterCurveLeaf (by decide) _
  have typeLink : parse.Index.link pendingType 0#usize 2#usize 1#usize = ok afterType := by
    apply splice_model pendingTypeRoot
    · change Array.index_usize (Aeneas.Std.Array.set afterCurve.nodes 2#usize jwkTypeNode) 2#usize = _
      rw [read2, ite_eq_left rfl]
    · exact fun _ => pendingTypeLeaf
    · decide
    · exact fun _ => by decide
    · exact add_one_eq (i := 1#usize) (j := 2#usize) (by decide)
  have curveBeforeType : lex.compare_strings source 1#usize 17#usize = ok (.Ok .Before) := by
    exact compare_tokens (a := ['c', 'r', 'v']) (b := ['k', 't', 'y']) tokens.curveName.2 tokens.typeName.2
  have typeSelect : parse.child_predecessor source pendingType curveParent ⟨17#usize, 22#usize⟩ .Alternate =
      ok (.Ok 1#usize) := select_append rfl notSentinel1 pendingTypeLeaf curveBeforeType
  have typeStep : parse.Index.step afterCurve source ⟨0#usize, 17#usize, 1#usize, .Next⟩ limits .Alternate =
      ok (.Ok ⟨0#usize, 28#usize, 1#usize, .After⟩, afterType) :=
    step_child afterCurveRoot rfl (fitsMembers 1#usize (by decide)) rfl
      (readHead 17#usize 34#u8 (by decide) (by decide)) (.inr rfl) tokens.typeName.1
      (readHead 22#usize 58#u8 (by decide) (by decide)) (add_one_eq rfl)
      (readHead 23#usize 34#u8 (by decide) (by decide))
      (parse_value_string (readHead 23#usize 34#u8 (by decide) (by decide)) tokens.keyType.1)
      rfl typePush typeSelect typeLink
  have afterTypeRoot : Array.index_usize afterType.nodes 0#usize = ok typeParent := by
    simp [afterType, spliceIndex, JsonProtoSpec.Runtime.linkedNodes, curveParent, rootWithMembers,
      typeParent, objectRoot, jwkCurveNode, jwkLeaf, stringNode, Node.EMPTY, read0, notSentinel1]
  have afterTypeLeaf : Array.index_usize afterType.nodes 2#usize = ok jwkTypeNode := by
    simp [afterType, spliceIndex, JsonProtoSpec.Runtime.linkedNodes,
      jwkCurveNode, jwkTypeNode, jwkLeaf, stringNode, Node.EMPTY, read2, notSentinel1]
  have commaType : parse.Index.step afterType source ⟨0#usize, 28#usize, 1#usize, .After⟩ limits .Alternate =
      ok (.Ok ⟨0#usize, 29#usize, 1#usize, .Next⟩, afterType) :=
    step_comma afterTypeRoot rfl (readHead 28#usize 44#u8 (by decide) (by decide)) (add_one_eq rfl)

  let pendingKey := pushedIndex afterType jwkKeyNode 4#usize
  let afterKey := spliceIndex pendingKey 3#usize 2#usize 3#usize typeParent jwkKeyNode jwkTypeNode
  let keyParent := rootWithMembers 3#usize 1#usize 3#usize
  have keyPush := push_model afterType jwkKeyNode 4#usize s3 rfl
  have pendingKeyRoot : Array.index_usize pendingKey.nodes 0#usize = ok typeParent := by
    exact JsonProtoSpec.Runtime.lookup_set_other (updated := 3#usize) afterTypeRoot (by decide) _
  have pendingKeyLeaf : Array.index_usize pendingKey.nodes 2#usize = ok jwkTypeNode := by
    exact JsonProtoSpec.Runtime.lookup_set_other (updated := 3#usize) afterTypeLeaf (by decide) _
  have keyLink : parse.Index.link pendingKey 0#usize 3#usize 2#usize = ok afterKey := by
    apply splice_model pendingKeyRoot
    · change Array.index_usize (Aeneas.Std.Array.set afterType.nodes 3#usize jwkKeyNode) 3#usize = _
      rw [read3, ite_eq_left rfl]
    · exact fun _ => pendingKeyLeaf
    · decide
    · exact fun _ => by decide
    · exact add_one_eq (i := 2#usize) (j := 3#usize) (by decide)
  have typeBeforeKey : lex.compare_strings source 17#usize 29#usize = ok (.Ok .Before) := by
    exact compare_tokens (a := ['k', 't', 'y']) (b := ['x']) tokens.typeName.2 tokens.keyName.2
  have keySelect : parse.child_predecessor source pendingKey typeParent ⟨29#usize, 32#usize⟩ .Alternate =
      ok (.Ok 2#usize) := select_append rfl notSentinel2 pendingKeyLeaf typeBeforeKey
  have keyStep : parse.Index.step afterType source ⟨0#usize, 29#usize, 1#usize, .Next⟩ limits .Alternate =
      ok (.Ok ⟨0#usize, 78#usize, 1#usize, .After⟩, afterKey) :=
    step_child afterTypeRoot rfl (fitsMembers 2#usize (by decide)) rfl
      (readHead 29#usize 34#u8 (by decide) (by decide)) (.inr rfl) tokens.keyName.1
      (readHead 32#usize 58#u8 (by decide) (by decide)) (add_one_eq rfl)
      (readHead 33#usize 34#u8 (by decide) (by decide))
      (parse_value_string (readHead 33#usize 34#u8 (by decide) (by decide)) tokens.keyText.1)
      rfl keyPush keySelect keyLink
  have afterKeyRoot : Array.index_usize afterKey.nodes 0#usize = ok keyParent := by
    simp [afterKey, spliceIndex, JsonProtoSpec.Runtime.linkedNodes, typeParent, rootWithMembers,
      keyParent, objectRoot, jwkTypeNode, jwkLeaf, stringNode, Node.EMPTY, read0, notSentinel2]
  have afterKeyLeaf : Array.index_usize afterKey.nodes 3#usize = ok jwkKeyNode := by
    simp [afterKey, spliceIndex, JsonProtoSpec.Runtime.linkedNodes,
      jwkTypeNode, jwkKeyNode, jwkLeaf, stringNode, Node.EMPTY, read3, notSentinel2]
  have commaKey : parse.Index.step afterKey source ⟨0#usize, 78#usize, 1#usize, .After⟩ limits .Alternate =
      ok (.Ok ⟨0#usize, 79#usize, 1#usize, .Next⟩, afterKey) :=
    step_comma afterKeyRoot rfl (readTail 78#usize 44#u8 (by decide) (by decide)) (add_one_eq rfl)

  let pendingAlgorithm := pushedIndex afterKey jwkAlgorithmNode 5#usize
  let curveWithNext := { jwkCurveNode with next := 2#usize }
  let afterAlgorithm := spliceIndex pendingAlgorithm 4#usize NO_NODE 4#usize keyParent jwkAlgorithmNode Node.EMPTY
  let algorithmParent := rootWithMembers 4#usize 4#usize 3#usize
  have algPush := push_model afterKey jwkAlgorithmNode 5#usize s4 rfl
  have pendingAlgorithmRoot : Array.index_usize pendingAlgorithm.nodes 0#usize = ok keyParent := by
    exact JsonProtoSpec.Runtime.lookup_set_other (updated := 4#usize) afterKeyRoot (by decide) _
  have pendingAlgorithmLast : Array.index_usize pendingAlgorithm.nodes 3#usize = ok jwkKeyNode := by
    exact JsonProtoSpec.Runtime.lookup_set_other (updated := 4#usize) afterKeyLeaf (by decide) _
  have pendingAlgorithmFirst : Array.index_usize pendingAlgorithm.nodes 1#usize = ok curveWithNext := by
    have afterTypeFirst : Array.index_usize afterType.nodes 1#usize = ok curveWithNext := by
      simp [afterType, spliceIndex, JsonProtoSpec.Runtime.linkedNodes, read1, notSentinel1,
        jwkCurveNode, jwkLeaf, stringNode, Node.EMPTY, curveWithNext]
    have pendingKeyFirst : Array.index_usize pendingKey.nodes 1#usize = ok curveWithNext :=
      JsonProtoSpec.Runtime.lookup_set_other (updated := 3#usize) afterTypeFirst (by decide) _
    have afterKeyFirst : Array.index_usize afterKey.nodes 1#usize = ok curveWithNext := by
      simpa [afterKey, spliceIndex, JsonProtoSpec.Runtime.linkedNodes, read1, notSentinel2,
        jwkTypeNode, jwkLeaf, stringNode, Node.EMPTY] using pendingKeyFirst
    exact JsonProtoSpec.Runtime.lookup_set_other (updated := 4#usize) afterKeyFirst (by decide) _
  have algLink : parse.Index.link pendingAlgorithm 0#usize 4#usize NO_NODE = ok afterAlgorithm := by
    apply splice_model pendingAlgorithmRoot
    · change Array.index_usize (Aeneas.Std.Array.set afterKey.nodes 4#usize jwkAlgorithmNode) 4#usize = _
      rw [read4, ite_eq_left rfl]
    · simp
    · decide
    · simp
    · exact add_one_eq (i := 3#usize) (j := 4#usize) (by decide)
  have keyAfterAlgorithm : lex.compare_strings source 29#usize 79#usize = ok (.Ok .After) := by
    exact compare_tokens (a := ['x']) (b := ['a', 'l', 'g']) tokens.keyName.2 tokens.algorithmName.2
  have curveAfterAlgorithm : lex.compare_strings source 1#usize 79#usize = ok (.Ok .After) := by
    exact compare_tokens (a := ['c', 'r', 'v']) (b := ['a', 'l', 'g']) tokens.curveName.2 tokens.algorithmName.2
  have algSelect : parse.child_predecessor source pendingAlgorithm keyParent ⟨79#usize, 84#usize⟩ .Alternate =
      ok (.Ok NO_NODE) := select_insert_first rfl notSentinel3 notSentinel1 pendingAlgorithmLast
        pendingAlgorithmFirst keyAfterAlgorithm curveAfterAlgorithm
  have algStep : parse.Index.step afterKey source ⟨0#usize, 79#usize, 1#usize, .Next⟩ limits .Alternate =
      ok (.Ok ⟨0#usize, 94#usize, 1#usize, .After⟩, afterAlgorithm) :=
    step_child afterKeyRoot rfl (fitsMembers 3#usize (by decide)) rfl
      (readTail 79#usize 34#u8 (by decide) (by decide)) (.inr rfl) tokens.algorithmName.1
      (readTail 84#usize 58#u8 (by decide) (by decide)) (add_one_eq rfl)
      (readTail 85#usize 34#u8 (by decide) (by decide))
      (parse_value_string (readTail 85#usize 34#u8 (by decide) (by decide)) tokens.algorithm.1)
      rfl algPush algSelect algLink
  have afterAlgorithmRoot : Array.index_usize afterAlgorithm.nodes 0#usize = ok algorithmParent := by
    simp [afterAlgorithm, spliceIndex, JsonProtoSpec.Runtime.linkedNodes, keyParent, algorithmParent, rootWithMembers,
      objectRoot, read0, notSentinel1]
  let closed := { afterAlgorithm with nodes := Aeneas.Std.Array.set afterAlgorithm.nodes 0#usize closedJwkRoot }
  have closeStep : parse.Index.step afterAlgorithm source ⟨0#usize, 94#usize, 1#usize, .After⟩ limits .Alternate =
      ok (.Ok ⟨NO_NODE, 95#usize, 0#usize, .After⟩, closed) := by
    have run := step_close_object (limits := limits) s0 afterAlgorithmRoot rfl
      (readTail 94#usize 125#u8 (by decide) (by decide)) (add_one_eq (j := 95#usize) rfl)
    simpa [closed, closedJwkRoot, algorithmParent, rootWithMembers, objectRoot, Node.EMPTY] using run
  have length := jwk_wire_length wire
  have endAt : Slice.len source = 95#usize := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using length)
  have inLimit : ¬ Slice.len source > limits.input_bytes_max := by
    rw [endAt]
    intro larger
    have smaller : limits.input_bytes_max.val < 95 := (UScalar.lt_equiv _ _).mp larger
    omega
  have atEnd : parse.byte source 95#usize = ok 0#u8 := by simp [parse.byte, endAt]
  have endSkip := skip_nonwhite atEnd (by decide)
  refine ⟨closed, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold parse.decode
    simp only [inLimit, ↓reduceIte, openSkip, rootValue, rootPush,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
    have entered : parse.enter 0#usize objectRoot 0#usize = ok ⟨0#usize, 1#usize, 1#usize, .First⟩ := by
      simp [parse.enter, parse.enter_parts, objectRoot, add_one_eq (i := 0#usize) (j := 1#usize) rfl]
    rw [entered, bind_ok,
      decode_continues notSentinel0 curveStep, decode_continues notSentinel0 commaCurve,
      decode_continues notSentinel0 typeStep, decode_continues notSentinel0 commaType,
      decode_continues notSentinel0 keyStep, decode_continues notSentinel0 commaKey,
      decode_continues notSentinel0 algStep, decode_continues notSentinel0 closeStep,
      parse.decode_loop]
    simp [parse.finish, endSkip, endAt, core.result.Result.Insts.CoreOpsTry.branch]
  · simp [closed, read0]
  · simpa [closed, afterAlgorithm, spliceIndex, JsonProtoSpec.Runtime.linkedNodes,
      keyParent, rootWithMembers, read1, notSentinel1] using pendingAlgorithmFirst
  · have afterKeyType : Array.index_usize afterKey.nodes 2#usize = ok {jwkTypeNode with next := 3#usize} := by
      simp [afterKey, spliceIndex, JsonProtoSpec.Runtime.linkedNodes, jwkTypeNode, jwkLeaf,
        stringNode, Node.EMPTY, read2, notSentinel2]
    have pendingAlgorithmType : Array.index_usize pendingAlgorithm.nodes 2#usize =
        ok {jwkTypeNode with next := 3#usize} :=
      JsonProtoSpec.Runtime.lookup_set_other (updated := 4#usize) afterKeyType (by decide) _
    simpa [closed, afterAlgorithm, spliceIndex, JsonProtoSpec.Runtime.linkedNodes,
      keyParent, rootWithMembers, read2, notSentinel1] using pendingAlgorithmType
  · simpa [closed, afterAlgorithm, spliceIndex, JsonProtoSpec.Runtime.linkedNodes,
      keyParent, rootWithMembers, read3, notSentinel1] using pendingAlgorithmLast
  · simp [closed, afterAlgorithm, spliceIndex, JsonProtoSpec.Runtime.linkedNodes,
      keyParent, rootWithMembers, read4, notSentinel1]

open fictionet_proto_jose JoseProtoSpec
open JoseIndexedAgreement (nodeAt SiblingChain)
open JoseAsciiAgreement (IsAscii)

private theorem decode_emitted_jwk {source : Slice U8} {key : jwk.PublicJwk}
    (wire : JwkWire source key) (capacity : Usize) (limits : fictionet_proto_json.Limits)
    (nodeRoom : 5 ≤ capacity.val) (inputRoom : 95 ≤ limits.input_bytes_max.val)
    (depthRoom : 1 ≤ limits.depth_max.val) (memberRoom : 4 ≤ limits.object_members_max.val)
    (stringRoom : 43 ≤ limits.string_bytes_max.val) :
    ∃ recovered, jwk.decode_public_jwk capacity source limits = ok (.Ok recovered) ∧ recovered.x.val = key.x.val := by
  obtain ⟨index, parseRun, count, rootRead, curveRead, typeRead, keyRead, algRead⟩ :=
    emitted_jwk_index wire capacity limits nodeRoom inputRoom depthRoom memberRoom stringRoom
  let document : Document capacity := ⟨source, index, limits⟩
  have decoded : fictionet_proto_json.decode capacity source limits = ok (.Ok document) := by
    simp [fictionet_proto_json.decode, decode_with, parseRun, core.result.Result.Insts.CoreOpsTry.branch, document]
  have rootStored := JsonProtoSpec.Runtime.index_lookup_value rootRead
  obtain ⟨doc, parsed, _, _, _, _, copied⟩ := translated_object_snapshot decoded rootStored rfl
  have onSnapshot {i : Usize} {node : Node} (inside : i.val < 5)
      (read : Array.index_usize index.nodes i = ok node) : nodeAt doc i = some node := by
    have occupied : i.val < document.index.len.val := by change i.val < index.len.val; rwa [count]
    rw [copied, ite_eq_left occupied]
    exact JsonProtoSpec.Runtime.index_lookup_value read
  have rootFound := onSnapshot (by decide) rootRead
  have algFound := onSnapshot (by decide) algRead
  have curveFound := onSnapshot (by decide) curveRead
  have typeFound := onSnapshot (by decide) typeRead
  have keyFound := onSnapshot (by decide) keyRead
  have nonSentinel1 : 1#usize ≠ NO_NODE := sentinel_large (capacity := 5#usize) (by decide)
  have nonSentinel2 : 2#usize ≠ NO_NODE := sentinel_large (capacity := 5#usize) (by decide)
  have nonSentinel3 : 3#usize ≠ NO_NODE := sentinel_large (capacity := 5#usize) (by decide)
  have nonSentinel4 : 4#usize ≠ NO_NODE := sentinel_large (capacity := 5#usize) (by decide)
  let children : List (Usize × Node) := [
    (4#usize, { jwkAlgorithmNode with next := 1#usize }), (1#usize, { jwkCurveNode with next := 2#usize }),
    (2#usize, { jwkTypeNode with next := 3#usize }), (3#usize, jwkKeyNode)]
  have first : Node.first_child closedJwkRoot = ok (some 4#usize) := by
    simp [Node.first_child, closedJwkRoot, rootWithMembers, nonSentinel4]
  have chain : SiblingChain doc (some 4#usize) children := by
    apply SiblingChain.cons (next := some 1#usize) algFound
    · simp [Node.next_sibling, nonSentinel1]
    apply SiblingChain.cons (next := some 2#usize) curveFound
    · simp [Node.next_sibling, nonSentinel2]
    apply SiblingChain.cons (next := some 3#usize) typeFound
    · simp [Node.next_sibling, nonSentinel3]
    exact .cons keyFound (by simp [Node.next_sibling, jwkKeyNode, jwkLeaf, stringNode, Node.EMPTY]) .nil
  have ancestry : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = 0#usize := by
    intro entry present
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl
    · exact ⟨by decide, algFound, rfl⟩
    · exact ⟨by decide, curveFound, rfl⟩
    · exact ⟨by decide, typeFound, rfl⟩
    · exact ⟨by decide, keyFound, rfl⟩
  have tokens := jwk_tokens wire limits stringRoom
  have names : children.map (fun entry => spanText source entry.2.name) =
      [utf8 "alg", utf8 "crv", utf8 "kty", utf8 "x"] := by
    change [spanText source ⟨79#usize, 84#usize⟩, spanText source ⟨1#usize, 6#usize⟩,
      spanText source ⟨17#usize, 22#usize⟩, spanText source ⟨29#usize, 32#usize⟩] = _
    rw [span_text_of_scalars tokens.algorithmName.2, span_text_of_scalars tokens.curveName.2,
      span_text_of_scalars tokens.typeName.2, span_text_of_scalars tokens.keyName.2]
  have distinct : (children.map (fun entry => spanText source entry.2.name)).Nodup := by
    rw [names]
    decide
  let members := children.map (fun entry => (spanText source entry.2.name, headerValue doc source entry.1))
  have interpreted : members = [
        (utf8 "alg", .text (utf8 "Ed25519")), (utf8 "crv", .text (utf8 "Ed25519")),
        (utf8 "kty", .text (utf8 "OKP")), (utf8 "x", .text (base64url key.x.val))] := by
    simp [members, children, headerValue, algFound, curveFound, typeFound, keyFound,
      jwkAlgorithmNode, jwkCurveNode, jwkTypeNode, jwkKeyNode, jwkLeaf, stringNode,
      span_text_of_scalars tokens.algorithmName.2, span_text_of_scalars tokens.curveName.2,
      span_text_of_scalars tokens.typeName.2, span_text_of_scalars tokens.keyName.2,
      span_text_of_scalars tokens.algorithm.2, span_text_of_scalars tokens.curve.2,
      span_text_of_scalars tokens.keyType.2, span_text_of_scalars tokens.keyText.2]
  have grammar : JwkGrammar base64url members key.x.val none := by
    rw [interpreted]
    have certain : key.x.val.length = 32 := by simp
    refine ⟨?_, rfl, rfl, rfl, certain, rfl, Or.inl rfl, rfl⟩
    change [utf8 "alg", utf8 "crv", utf8 "kty", utf8 "x"].Nodup
    decide
  have agreement := snapshot_ascii_agreement parsed rootFound rfl first chain ancestry distinct
  have copies := translated_indexed_jwk_copies doc (snapshot_lexemes parsed).1 source _ (snapshot_string_values parsed)
  obtain ⟨recovered, publicRead, exactKey⟩ := translated_jwk_public_members_of_ascii_agreement _ _ doc source
    members _ agreement copies shared_decodes64 key.x.val none grammar
  let seedField := Array.to_slice (Aeneas.Std.Array.make 1#usize [100#u8])
  obtain ⟨seed, checkSeed, meaning⟩ := agreement.member seedField (IsAscii.of_all (by decide))
  have noSeed : lookup (utf8 "d") members = none := grammar.2.2.2.2.2.2.2
  have spelling : seedField.val = utf8 "d" := by decide
  rw [spelling, show children.map (fun entry => (spanText source entry.2.name, headerValue doc source entry.1)) = members from rfl,
    noSeed] at meaning
  have absent : seed = none := by cases seed <;> simp_all
  subst seed
  refine ⟨recovered, ?_, exactKey⟩
  dsimp only [seedField] at checkSeed
  simp [jwk.decode_public_jwk, parsed, lift, checkSeed, publicRead, core.result.Result.Insts.CoreOpsTry.branch]

/-- With room for the emitted object and its four string members, the
translated public-JWK decoder recovers the key written by the encoder. -/
theorem translated_public_jwk_roundtrip {B : Type} (encoder : compact.Base64Url B)
    (encodes : Encodes64 encoder base64url) (key : jwk.PublicJwk) (output : Array U8 95#usize)
    (capacity : Usize) (limits : fictionet_proto_json.Limits)
    (nodeRoom : 5 ≤ capacity.val) (inputRoom : 95 ≤ limits.input_bytes_max.val)
    (depthRoom : 1 ≤ limits.depth_max.val) (memberRoom : 4 ≤ limits.object_members_max.val)
    (stringRoom : 43 ≤ limits.string_bytes_max.val) :
    ∃ emitted, jwk.encode_public_jwk encoder key output = ok (.Ok (), emitted) ∧
      jwk.decode_public_jwk capacity (Array.to_slice emitted) limits = ok (.Ok key) := by
  obtain ⟨emitted, writes, bytes⟩ := translated_encode_public_jwk encoder encodes key output
  have wire : JwkWire (Array.to_slice emitted) key := by
    simpa only [JwkWire, Array.val_to_slice, jwkHead, jwkTail] using bytes
  obtain ⟨recovered, reads, same⟩ :=
    decode_emitted_jwk wire capacity limits nodeRoom inputRoom depthRoom memberRoom stringRoom
  have sameKey : recovered = key := by
    have sameBytes := Aeneas.Std.Array.ext _ _ same
    cases recovered
    cases key
    cases sameBytes
    rfl
  exact ⟨emitted, writes, sameKey ▸ reads⟩

/-- The shipped public-JWK writer and reader round-trip every 32-byte key. -/
theorem shared_public_jwk_roundtrip (key : jwk.PublicJwk) (output : Array U8 95#usize)
    (capacity : Usize) (limits : fictionet_proto_json.Limits)
    (nodeRoom : 5 ≤ capacity.val) (inputRoom : 95 ≤ limits.input_bytes_max.val)
    (depthRoom : 1 ≤ limits.depth_max.val) (memberRoom : 4 ≤ limits.object_members_max.val)
    (stringRoom : 43 ≤ limits.string_bytes_max.val) :
    ∃ emitted, jwk.encode_public_jwk
        indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url key output = ok (.Ok (), emitted) ∧
      jwk.decode_public_jwk capacity (Array.to_slice emitted) limits = ok (.Ok key) :=
  translated_public_jwk_roundtrip _ json_base64_encodes key output capacity limits
    nodeRoom inputRoom depthRoom memberRoom stringRoom

end JoseCodec
