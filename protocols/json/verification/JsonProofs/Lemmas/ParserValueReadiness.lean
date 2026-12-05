module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.ParserSourceReadiness
public import JsonProofs.Lemmas.StringChunkReadiness
public import JsonProofs.Lemmas.GeneralNumberRoot
import all JsonProofs.Lemmas.CanonicalScalarRoot
import all JsonProofs.Lemmas.CanonicalNumberGrammar
import all JsonProofs.Lemmas.CanonicalNumberRender
import all JsonProofs.Lemmas.EncoderUtf8
import all JsonProofs.Lemmas.GeneralNumberRoot
import all JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.GeneralNumberReadiness
import all JsonProofs.Lemmas.LexedSource
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.NumberReadiness
import all JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.StringUtf8Body
import all JsonProofs.Lemmas.CanonicalWireTrace

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

def tokenValueKind : Token → Option Kind
  | .leftBracket => some .Array
  | .leftBrace => some .Object
  | .null => some .Null
  | .boolean true => some .True
  | .boolean false => some .False
  | .number _ => some .Number
  | .string _ => some .String
  | _ => none

def tokenValueFits (limits : fictionet_proto_json.Limits) (depth : Usize) : Token → Prop
  | .leftBracket | .leftBrace => depth.val < limits.depth_max.val
  | .string chars => stringBytes chars ≤ limits.string_bytes_max.val ∧ ∀ c ∈ chars, Rfc.InteroperableScalar c
  | _ => True

private theorem source_split {input : Slice U8} {start : Usize} {word tail : List Char}
    (wire : sourceSuffix input start = wireBytes (word ++ tail)) :
    input.val.drop start.val = stringSourceOctets word ++ stringSourceOctets tail := by
  simpa only [stringSourceOctets, List.flatMap_append] using source_octets wire

private theorem suffix_from_octets {input : Slice U8} {position : Usize} {tail : List Char}
    (remaining : input.val.drop position.val = stringSourceOctets tail) :
    sourceSuffix input position = wireBytes tail := by
  rw [sourceSuffix, remaining]
  exact encoded_body_chars tail

private def literalText : Kind → Slice U8
  | .Null => Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [110#u8, 117#u8, 108#u8, 108#u8])
  | .False => Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 5#usize [102#u8, 97#u8, 108#u8, 115#u8, 101#u8])
  | .True => Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8])
  | _ => Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 0#usize [])

/-- A null or Boolean value reads at most five input/reference octet
pairs, including a terminal mismatch. The translated literal stage bypasses
the comparison loop when the remaining input is too short. -/
theorem value_end_literal_work {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {kind : Kind}
    (literalKind : kind = .Null ∨ kind = .False ∨ kind = .True) (inside : start.val ≤ input.length) :
    ∃ result text comparisons, parse.value_end input start kind depth limits mode = ok result ∧
      parse.literal input start text = ok result ∧ LiteralWork input text start result comparisons ∧
      comparisons ≤ 5 := by
  obtain ⟨result, read, ⟨comparisons, trace⟩, _⟩ := ok_value (literal_work_spec input (literalText kind) start inside)
  have width : (literalText kind).length ≤ 5 := by
    rcases literalKind with rfl | rfl | rfl <;> decide
  refine ⟨result, literalText kind, comparisons, ?_, read, trace, trace.bound.trans width⟩
  rcases literalKind with rfl | rfl | rfl <;> simpa [parse.value_end, literalText, lift] using read

private theorem fixed_value_ready {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {token : Token}
    {word tail : List Char} {kind : Kind}
    (literal : FixedToken token word) (isValue : tokenValueKind token = some kind)
    (fits : tokenValueFits limits depth token)
    (wire : sourceSuffix input start = wireBytes (word ++ tail)) :
    ∃ node, parse.value input start depth limits mode = ok (.Ok node) ∧
      node.kind = kind ∧ sourceSuffix input node.span.end = wireBytes tail := by
  have bytes := source_split wire
  have within : start.val ≤ input.length := by
    have length := congrArg List.length bytes
    change start.val ≤ input.val.length
    simp only [List.length_drop, List.length_append] at length
    have live : (stringSourceOctets word).length > 0 := by cases literal <;> decide
    omega
  cases literal with
  | arrayOpen | objectOpen =>
    cases isValue
    obtain ⟨lead, ending, advanced, remaining⟩ := punctuation_ready bytes
    first | change parse.byte input start = ok 91#u8 at lead | change parse.byte input start = ok 123#u8 at lead
    have room : depth ≠ limits.depth_max := by
      intro same
      rw [same] at fits
      exact (Nat.lt_irrefl _ fits)
    refine ⟨{Node.EMPTY with kind := _, span := ⟨start, ending⟩}, ?_, rfl, suffix_from_octets remaining⟩
    rw [parse.value, parse.value_parts, lead, bind_ok]
    split <;> first | contradiction | simp [parse.value_end, room, advanced, core.result.Result.Insts.CoreOpsTry.branch]
  | null | false | true =>
    have matchText : input.val.drop start.val = (literalText kind).val ++ stringSourceOctets tail := by
      cases isValue
      exact bytes
    obtain ⟨ending, consumed, _, remaining⟩ := literal_prefix_ready within matchText
    obtain ⟨lead, _, _, _⟩ := punctuation_ready (by exact bytes)
    first
    | change parse.byte input start = ok 110#u8 at lead
    | change parse.byte input start = ok 102#u8 at lead
    | change parse.byte input start = ok 116#u8 at lead
    refine ⟨{Node.EMPTY with kind, span := ⟨start, ending⟩}, ?_, rfl, suffix_from_octets remaining⟩
    have valueEnd : parse.value_end input start kind depth limits mode = ok (.Ok ending) := by
      cases isValue
      simpa [parse.value_end, literalText, lift] using consumed
    cases isValue
    rw [parse.value, parse.value_parts, lead, bind_ok]
    split <;> first | contradiction | simp [valueEnd, core.result.Result.Insts.CoreOpsTry.branch]
  | arrayClose | objectClose | comma | colon => cases isValue

theorem parse_string_prefix_ready {input : Slice U8} {start : Usize} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {source tail chars : List Char}
    (read : readStringBody canonical source.length source = some (chars, tail))
    (fits : stringBytes chars ≤ limits.string_bytes_max.val ∧ ∀ c ∈ chars, Rfc.InteroperableScalar c)
    (wire : sourceSuffix input start = wireBytes ('"' :: source)) :
    ∃ ending first, parse.string input start limits (if canonical then .Canonical else .Alternate) = ok (.Ok ending) ∧
      start + 1#usize = ok first ∧ NameScalars input first chars ∧ sourceSuffix input ending = wireBytes tail := by
  obtain ⟨ending, first, parsed, advanced, names, remaining⟩ := parse_string_ready (extra := [])
    read fits.2 (by simpa [sourceSuffix, wireBytes] using wire) fits.1
  exact ⟨ending, first, parsed, advanced, names, by simpa [sourceSuffix, wireBytes] using remaining⟩

private theorem ascii_source {word : List Char} (ascii : ∀ c ∈ word, c.toNat < 128) :
    stringSourceOctets word = charOctets word := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    have small : head.toNat ≤ 127 := by have bound := ascii head (by simp); omega
    change utf8Bytes head.toNat ++ stringSourceOctets tail = octet head.toNat :: charOctets tail
    rw [utf8Bytes, ite_eq_left small, ih (fun c listed => ascii c (by simp [listed]))]
    rfl

private theorem source_head_ascii {source : List Char} {byte : U8}
    (head : (stringSourceOctets source).head? = some byte) (ascii : byte.val < 128) :
    ∃ c, source.head? = some c ∧ c.toNat = byte.val := by
  cases source with
  | nil => cases head
  | cons c rest =>
    change (utf8Bytes c.toNat ++ stringSourceOctets rest).head? = _ at head
    have valid := c.valid
    change Char.isValidCharNat c.toNat at valid
    have bound : c.toNat < 0x110000 := by rcases valid with h | ⟨_, h⟩ <;> omega
    unfold utf8Bytes at head
    split at head
    · rename_i small
      have eq := Option.some.inj head
      exact ⟨c, rfl, (octet_value (by omega)).symm.trans (congrArg UScalar.val eq)⟩
    · split at head
      · rename_i two
        have eq := Option.some.inj head
        rw [← eq, octet_value (by omega)] at ascii
        omega
      · split at head
        · rename_i three
          have eq := Option.some.inj head
          rw [← eq, octet_value (by omega)] at ascii
          omega
        · have eq := Option.some.inj head
          rw [← eq, octet_value (by omega)] at ascii
          omega

private theorem number_terminator {tail : List Char} (stops : StartsOutsideNumber tail) :
    (∀ byte, (stringSourceOctets tail).head? = some byte → decimalOctet byte = false) ∧
    (stringSourceOctets tail).head? ≠ some 46#u8 ∧
    (stringSourceOctets tail).head? ≠ some 101#u8 ∧
    (stringSourceOctets tail).head? ≠ some 69#u8 := by
  have absent (c : Char) (small : c.toNat < 128) (numeric : numberChar c = true) :
      (stringSourceOctets tail).head? ≠ some (octet c.toNat) := by
    intro found
    have value := octet_value (value := c.toNat) (by omega)
    obtain ⟨other, first, same⟩ := source_head_ascii found (by rwa [value])
    have cEq : other = c := Char.toNat_inj.mp (same.trans value)
    exact Bool.noConfusion (numeric.symm.trans (cEq ▸ stops other first))
  refine ⟨?_, absent '.' (by decide) (by decide), absent 'e' (by decide) (by decide), absent 'E' (by decide) (by decide)⟩
  intro byte found
  by_cases digit : 48 ≤ byte.val ∧ byte.val ≤ 57
  · obtain ⟨c, first, code⟩ := source_head_ascii found (by omega)
    have isDigit : decimalDigit c = true := by
      simp only [decimalDigit, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by change 48 ≤ c.toNat; omega, by change c.toNat ≤ 57; omega⟩
    have numeric := stops c first
    simp [numberChar, isDigit] at numeric
  · simp [decimalOctet, digit]

private theorem profile_number_ascii {canonical : Bool} {word : List Char}
    (accepted : profileNumber canonical word = some value) : ∀ c ∈ word, c.toNat < 128 := by
  cases canonical
  · exact general_lexeme_ascii accepted
  · exact fun c member => (canonical_number_char_properties accepted c member).1

private theorem profile_number_lead {canonical : Bool} {word : List Char}
    (parsed : profileNumber canonical word = some value) :
    ∃ byte rest, charOctets word = byte :: rest ∧ (byte = 45#u8 ∨ 48 ≤ byte.val ∧ byte.val ≤ 57) := by
  cases canonical with
  | false =>
    have general : generalNumber word = some value := parsed
    obtain ⟨negative, whole, fraction, expText, _, shape, live, decimal, _⟩ := general_number_syntax general
    cases whole with
    | nil => contradiction
    | cons first rest =>
      rw [shape]
      cases negative
      · exact ⟨octet first.toNat, _, rfl, .inr (decimal_octet_bounds (decimal first (by simp)))⟩
      · exact ⟨45#u8, _, rfl, .inl rfl⟩
  | true =>
    have canonical : canonicalNumber word = some value := parsed
    by_cases zero : word = ['0']
    · rw [zero]
      exact ⟨48#u8, [], rfl, .inr (by decide)⟩
    · obtain ⟨negative, first, digits, text, adjusted, form, lower, upper, _⟩ :=
        canonical_nonzero_source canonical zero
      rw [form]
      cases negative
      · exact ⟨octet first.toNat, _, rfl, .inr (decimal_octet_bounds ⟨lower, upper⟩)⟩
      · exact ⟨45#u8, _, rfl, .inl rfl⟩

private theorem number_value_ready {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {canonical : Bool}
    {word tail : List Char} {value : Decimal}
    (accepted : profileNumber canonical word = some value) (boundary : StartsOutsideNumber tail)
    (wire : sourceSuffix input start = wireBytes (word ++ tail)) :
    ∃ node, parse.value input start depth limits (if canonical then .Canonical else .Alternate) = ok (.Ok node) ∧
      node.kind = .Number ∧ sourceSuffix input node.span.end = wireBytes tail := by
  have room := source_split wire
  rw [ascii_source (profile_number_ascii accepted)] at room
  obtain ⟨digits, point, lower, upper⟩ := number_terminator boundary
  obtain ⟨byte, remaining, first, numeric⟩ := profile_number_lead accepted
  have read : input.val[start.val]? = some byte :=
    source_drop_head (by rw [room, first]; rfl)
  have ends {ending : Usize} (position : ending.val = start.val + word.length) :
      sourceSuffix input ending = wireBytes tail := by
    apply suffix_from_octets
    rw [position, ← List.drop_drop, room, ← show (charOctets word).length = word.length from List.length_map _]
    exact List.drop_left
  cases canonical
  · obtain ⟨result, found, scanned, rfl, ending, _⟩ :=
      ok_value (scan_general_number_ready input start word _ accepted room digits point lower upper)
    exact ⟨_, parse_general_number_node read numeric found, rfl, ends ending⟩
  · obtain ⟨result, found, scanned, rfl, canonical, ending, _⟩ :=
      ok_value (scan_canonical_number_ready input start word _ accepted room digits point lower upper)
    exact ⟨_, parse_canonical_number_node read numeric found canonical, rfl, ends ending⟩

/-- Given one independent value token and its local limits, the translated
parser reads it and leaves exactly the independent unread suffix. For
containers this reads only the opening delimiter. -/
theorem parse_value_prefix_ready {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {canonical : Bool}
    {token : Token} {kind : Kind} {source tail : List Char}
    (seen : TokenPrefix canonical source token tail)
    (hasKind : tokenValueKind token = some kind) (fits : tokenValueFits limits depth token)
    (wire : sourceSuffix input start = wireBytes source) :
    ∃ node, parse.value input start depth limits (if canonical then .Canonical else .Alternate) = ok (.Ok node) ∧
      node.kind = kind ∧ sourceSuffix input node.span.end = wireBytes tail := by
  cases seen with
  | fixed literal => exact fixed_value_ready literal hasKind fits wire
  | number read boundary =>
    cases hasKind
    exact number_value_ready read boundary wire
  | string read =>
    cases hasKind
    obtain ⟨ending, _, parsed, _, _, later⟩ := parse_string_prefix_ready read fits wire
    have bytes := source_octets wire
    change input.val.drop start.val = 34#u8 :: _ at bytes
    obtain ⟨lead, _, _, _⟩ := punctuation_ready bytes
    refine ⟨{Node.EMPTY with kind := .String, span := ⟨start, ending⟩}, ?_, rfl, later⟩
    rw [parse.value, parse.value_parts, lead, bind_ok]
    split <;> first | contradiction | simp [parse.value_end, parsed, core.result.Result.Insts.CoreOpsTry.branch]

private theorem token_prefix_lead {canonical : Bool} {source tail : List Char} {token : Token}
    (seen : TokenPrefix canonical source token tail) :
    ∃ byte rest, stringSourceOctets source = byte :: rest ∧ jsonWhitespace byte = false ∧
      ∀ kind, byte = ContainerKind.closeByte kind → token = kind.closer := by
  cases seen with
  | fixed literal =>
    cases literal <;> refine ⟨_, _, rfl, by decide, ?_⟩ <;> intro kind <;> cases kind <;> decide
  | string _ =>
    refine ⟨34#u8, _, rfl, by decide, ?_⟩
    intro kind closes
    cases kind <;> exact ((by decide : ¬ _) closes).elim
  | @number word value _ parsed _ =>
    obtain ⟨byte, later, lead, numeric⟩ := profile_number_lead parsed
    refine ⟨byte, later ++ stringSourceOctets tail, ?_, numeric_byte_nonspace byte numeric, ?_⟩
    · have combined : stringSourceOctets (word ++ tail) = stringSourceOctets word ++ stringSourceOctets tail :=
        List.flatMap_append
      rw [combined, ascii_source (profile_number_ascii parsed), lead]
      rfl
    · intro kind closes
      cases kind <;> simp only [ContainerKind.closeByte] at closes <;> subst byte <;> exact (by decide : ¬ _) numeric |>.elim

/-- Before any token in a complete independent lexical derivation, the
translated skip finds the same next token and dispatch byte. -/
theorem lexed_next_ready {input : Slice U8} {start : Usize} {canonical : Bool}
    {source : List Char} {token : Token} {tokens : List Token}
    (lexed : LexedSource canonical source (token :: tokens))
    (wire : sourceSuffix input start = wireBytes source) :
    ∃ position body tail byte,
      parse.skip input start (if canonical then .Canonical else .Alternate) = ok (.Ok position) ∧
      sourceSuffix input position = wireBytes body ∧ parse.byte input position = ok byte ∧
      TokenPrefix canonical body token tail ∧ LexedSource canonical tail tokens ∧
      ∀ kind, byte = ContainerKind.closeByte kind → token = kind.closer := by
  cases lexed with
  | more spaces empty head rest =>
    obtain ⟨byte, later, lead, nonspace, delimit⟩ := token_prefix_lead head
    obtain ⟨position, skipped, remaining⟩ :=
      skip_lexical_ready (mode := if canonical then .Canonical else .Alternate) wire spaces
      (fun actual shown => by rw [lead] at shown; exact (Option.some.inj shown) ▸ nonspace)
      (fun exactMode => empty (by cases canonical <;> simp_all))
    obtain ⟨found, _, _, _⟩ := punctuation_ready (by rw [source_octets remaining, lead])
    exact ⟨position, _, _, byte, skipped, remaining, found, head, rest, delimit⟩

/-- The translated skip consumes all trailing whitespace certified by the
independent lexer, reaching the exact input length. -/
theorem lexed_end_ready {input : Slice U8} {start : Usize} {canonical : Bool} {source : List Char}
    (lexed : LexedSource canonical source []) (inside : start.val ≤ input.length)
    (wire : sourceSuffix input start = wireBytes source) :
    parse.skip input start (if canonical then .Canonical else .Alternate) = ok (.Ok (Slice.len input)) := by
  cases lexed with
  | done spaces empty =>
    have boundary : sourceSuffix input start = wireBytes (source ++ []) := by simpa using wire
    obtain ⟨ending, accepted, remaining⟩ :=
      skip_lexical_ready (mode := if canonical then .Canonical else .Alternate) boundary spaces (by simp [stringSourceOctets])
        (fun exactMode => empty (by cases canonical <;> simp_all))
    have noMore := source_octets remaining
    have length := congrArg List.length noMore
    simp only [stringSourceOctets, List.flatMap_nil, List.length_nil, List.length_drop] at length
    have fits := (skip_progress inside accepted).2
    have final : ending = Slice.len input := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val]
      change ending.val ≤ input.val.length at fits
      change input.val.length - ending.val = 0 at length
      change ending.val = input.val.length
      omega
    simpa only [final] using accepted

private theorem fixed_word_unique {token : Token} {left right : List Char}
    (first : FixedToken token left) (second : FixedToken token right) : left = right := by
  cases first <;> cases second <;> rfl

/-- An independently recognized one-byte delimiter advances the translated
cursor by one, leaving the remaining lexical source unchanged. -/
theorem delimiter_ready {input : Slice U8} {start : Usize} {canonical : Bool}
    {source tail : List Char} {token : Token} {char : Char} {byte : U8}
    (parsed : TokenPrefix canonical source token tail) (literal : FixedToken token [char])
    (encoded : stringSourceOctets [char] = [byte]) (wire : sourceSuffix input start = wireBytes source) :
    parse.byte input start = ok byte ∧
      ∃ next, start + 1#usize = ok next ∧ sourceSuffix input next = wireBytes tail := by
  cases parsed with
  | fixed actual =>
    have sameWord := fixed_word_unique actual literal
    have bytes := source_split wire
    rw [sameWord, encoded] at bytes
    obtain ⟨read, next, advances, rest⟩ := punctuation_ready bytes
    exact ⟨read, next, advances, suffix_from_octets rest⟩
  | number _ _ => cases literal
  | string _ => cases literal

end JsonProtoSpec.Runtime
