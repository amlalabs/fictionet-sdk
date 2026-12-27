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
  | .Null => nullSlice
  | .False => falseSlice
  | .True => trueSlice
  | _ => Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 0#usize [])

/-- Literal comparison work bound for `parse.value_end` on null/boolean literals. -/
structure ValueEndLiteralWork (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (kind : Kind) where
  result : core.result.Result Usize fictionet_proto_json.Error
  text : Slice U8
  comparisons : Nat
  value_end : parse.value_end input start kind depth limits mode = ok result
  literal_eval : parse.literal input start text = ok result
  work : LiteralWork input text start result comparisons
  bound : comparisons ≤ 5

/-- A null or Boolean value reads at most five input/reference octet
pairs, including a terminal mismatch. The translated literal stage bypasses
the comparison loop when the remaining input is too short. -/
theorem value_end_literal_work {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {kind : Kind}
    (literalKind : kind = .Null ∨ kind = .False ∨ kind = .True) (inside : start.val ≤ input.length) :
    Nonempty (ValueEndLiteralWork input start depth limits mode kind) := by
  obtain ⟨result, read, spec⟩ := ok_value (literal_work_spec input (literalText kind) start inside)
  obtain ⟨comparisons, trace⟩ := spec.work
  have width : (literalText kind).length ≤ 5 := by
    rcases literalKind with rfl | rfl | rfl <;> decide
  exact ⟨{
    result := result
    text := literalText kind
    comparisons := comparisons
    value_end := by
      rcases literalKind with rfl | rfl | rfl
      · rw [value_end_null_eq]; exact read
      · rw [value_end_false_eq]; exact read
      · rw [value_end_true_eq]; exact read
    literal_eval := read
    work := trace
    bound := trace.bound.trans width
  }⟩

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
  | arrayOpen =>
    cases isValue
    obtain ⟨lead, ending, advanced, remaining⟩ := punctuation_ready bytes
    change parse.byte input start = ok 91#u8 at lead
    have room : depth ≠ limits.depth_max := fun same => by rw [same] at fits; exact (Nat.lt_irrefl _ fits)
    have valEnd : parse.value_end input start .Array depth limits mode = ok (.Ok ending) := by
      rw [value_end_array_eq]; simp [room, advanced]
    refine ⟨{Node.EMPTY with kind := .Array, span := Span.mk start ending}, ?_, rfl, suffix_from_octets remaining⟩
    exact value_eq_of_parts_ok (value_parts_of_end_ok lead rfl valEnd)
  | objectOpen =>
    cases isValue
    obtain ⟨lead, ending, advanced, remaining⟩ := punctuation_ready bytes
    change parse.byte input start = ok 123#u8 at lead
    have room : depth ≠ limits.depth_max := fun same => by rw [same] at fits; exact (Nat.lt_irrefl _ fits)
    have valEnd : parse.value_end input start .Object depth limits mode = ok (.Ok ending) := by
      rw [value_end_object_eq]; simp [room, advanced]
    refine ⟨{Node.EMPTY with kind := .Object, span := Span.mk start ending}, ?_, rfl, suffix_from_octets remaining⟩
    exact value_eq_of_parts_ok (value_parts_of_end_ok lead rfl valEnd)
  | null =>
    cases isValue
    have matchText : input.val.drop start.val = nullSlice.val ++ stringSourceOctets tail := bytes
    obtain ⟨ending, consumed, _, remaining⟩ := literal_prefix_ready within matchText
    obtain ⟨lead, _, _, _⟩ := punctuation_ready (by exact bytes)
    change parse.byte input start = ok 110#u8 at lead
    have valEnd : parse.value_end input start .Null depth limits mode = ok (.Ok ending) := by
      rw [value_end_null_eq]; exact consumed
    refine ⟨{Node.EMPTY with kind := .Null, span := Span.mk start ending}, ?_, rfl, suffix_from_octets remaining⟩
    exact value_eq_of_parts_ok (value_parts_of_end_ok lead rfl valEnd)
  | false =>
    cases isValue
    have matchText : input.val.drop start.val = falseSlice.val ++ stringSourceOctets tail := bytes
    obtain ⟨ending, consumed, _, remaining⟩ := literal_prefix_ready within matchText
    obtain ⟨lead, _, _, _⟩ := punctuation_ready (by exact bytes)
    change parse.byte input start = ok 102#u8 at lead
    have valEnd : parse.value_end input start .False depth limits mode = ok (.Ok ending) := by
      rw [value_end_false_eq]; exact consumed
    refine ⟨{Node.EMPTY with kind := .False, span := Span.mk start ending}, ?_, rfl, suffix_from_octets remaining⟩
    exact value_eq_of_parts_ok (value_parts_of_end_ok lead rfl valEnd)
  | true =>
    cases isValue
    have matchText : input.val.drop start.val = trueSlice.val ++ stringSourceOctets tail := bytes
    obtain ⟨ending, consumed, _, remaining⟩ := literal_prefix_ready within matchText
    obtain ⟨lead, _, _, _⟩ := punctuation_ready (by exact bytes)
    change parse.byte input start = ok 116#u8 at lead
    have valEnd : parse.value_end input start .True depth limits mode = ok (.Ok ending) := by
      rw [value_end_true_eq]; exact consumed
    refine ⟨{Node.EMPTY with kind := .True, span := Span.mk start ending}, ?_, rfl, suffix_from_octets remaining⟩
    exact value_eq_of_parts_ok (value_parts_of_end_ok lead rfl valEnd)
  | arrayClose | objectClose | comma | colon => cases isValue

/-- Result of parsing a string token prefix from a lexed wire suffix. -/
structure StringPrefixReady (input : Slice U8) (start : Usize) (limits : fictionet_proto_json.Limits)
    (canonical : Bool) (tail chars : List Char) where
  ending : Usize
  first : Usize
  parsed : parse.string input start limits (if canonical then .Canonical else .Alternate) = ok (.Ok ending)
  advance : start + 1#usize = ok first
  names : NameScalars input first chars
  remaining : sourceSuffix input ending = wireBytes tail

theorem parse_string_prefix_ready {input : Slice U8} {start : Usize} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {source tail chars : List Char}
    (read : readStringBody canonical source.length source = some (chars, tail))
    (fits : stringBytes chars ≤ limits.string_bytes_max.val ∧ ∀ c ∈ chars, Rfc.InteroperableScalar c)
    (wire : sourceSuffix input start = wireBytes ('"' :: source)) :
    Nonempty (StringPrefixReady input start limits canonical tail chars) := by
  obtain ⟨ending, first, sr⟩ := parse_string_ready (extra := [])
    read fits.2 (by simpa [sourceSuffix, wireBytes] using wire) fits.1
  exact ⟨{
    ending := ending
    first := first
    parsed := sr.parsed
    advance := sr.advance
    names := sr.names
    remaining := by simpa [sourceSuffix, wireBytes] using sr.remaining
  }⟩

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

private structure NumberLeadByte (word : List Char) where
  byte : U8
  rest : List U8
  shape : charOctets word = byte :: rest
  numeric : byte = 45#u8 ∨ 48 ≤ byte.val ∧ byte.val ≤ 57

private theorem profile_number_lead {canonical : Bool} {word : List Char}
    (parsed : profileNumber canonical word = some value) :
    Nonempty (NumberLeadByte word) := by
  cases canonical with
  | false =>
    have general : generalNumber word = some value := parsed
    obtain ⟨syn⟩ := general_number_syntax general
    cases hWhole : syn.whole with
    | nil => exact (syn.whole_ne hWhole).elim
    | cons first rest =>
      rw [syn.shape, hWhole]
      cases syn.negative
      · exact ⟨{
          byte := octet first.toNat
          rest := _
          shape := rfl
          numeric := .inr (decimal_octet_bounds (syn.whole_decimal first (by rw [hWhole]; simp)))
        }⟩
      · exact ⟨{ byte := 45#u8, rest := _, shape := rfl, numeric := .inl rfl }⟩
  | true =>
    have canonical : canonicalNumber word = some value := parsed
    by_cases zero : word = ['0']
    · rw [zero]
      exact ⟨{ byte := 48#u8, rest := [], shape := rfl, numeric := .inr (by decide) }⟩
    · obtain ⟨src⟩ := canonical_nonzero_source canonical zero
      rw [src.shape]
      cases src.negative
      · exact ⟨{
          byte := octet src.first.toNat
          rest := _
          shape := rfl
          numeric := .inr (decimal_octet_bounds ⟨src.first_lo, src.first_hi⟩)
        }⟩
      · exact ⟨{ byte := 45#u8, rest := _, shape := rfl, numeric := .inl rfl }⟩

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
  obtain ⟨lead⟩ := profile_number_lead accepted
  have read : input.val[start.val]? = some lead.byte :=
    source_drop_head (by rw [room, lead.shape]; rfl)
  have numeric := lead.numeric
  have ends {ending : Usize} (position : ending.val = start.val + word.length) :
      sourceSuffix input ending = wireBytes tail := by
    apply suffix_from_octets
    rw [position, ← List.drop_drop, room, ← show (charOctets word).length = word.length from List.length_map _]
    exact List.drop_left
  cases canonical
  · have ready := scan_general_number_ready input start word _ accepted room digits point lower upper
    cases found : lex.scan_number input start with
    | div => simp [found] at ready
    | vis _ _ => simp [found] at ready
    | ret result =>
      rw [found, WP.spec_ok] at ready
      obtain ⟨scanned, rfl, gr⟩ := ready
      exact ⟨_, parse_general_number_node read numeric found, rfl, ends gr.end_eq⟩
  · have ready := scan_canonical_number_ready input start word _ accepted room digits point lower upper
    cases found : lex.scan_number input start with
    | div => simp [found] at ready
    | vis _ _ => simp [found] at ready
    | ret result =>
      rw [found, WP.spec_ok] at ready
      obtain ⟨scanned, rfl, cr⟩ := ready
      exact ⟨_, parse_canonical_number_node read numeric found cr.canonical, rfl, ends cr.end_eq⟩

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
    obtain ⟨sp⟩ := parse_string_prefix_ready read fits wire
    have bytes := source_octets wire
    change input.val.drop start.val = 34#u8 :: _ at bytes
    obtain ⟨lead, _, _, _⟩ := punctuation_ready bytes
    change parse.byte input start = ok 34#u8 at lead
    have valEnd : parse.value_end input start .String depth limits
        (if canonical then .Canonical else .Alternate) = ok (.Ok sp.ending) := by
      rw [value_end_string_eq]; exact sp.parsed
    refine ⟨{Node.EMPTY with kind := .String, span := Span.mk start sp.ending}, ?_, rfl, sp.remaining⟩
    exact value_eq_of_parts_ok (value_parts_of_end_ok lead rfl valEnd)

private structure TokenPrefixLead (source : List Char) (token : Token) (byte : U8) (rest : List U8) : Prop where
  octets_eq : stringSourceOctets source = byte :: rest
  nonspace : jsonWhitespace byte = false
  close_dispatch : ∀ kind, byte = ContainerKind.closeByte kind → token = kind.closer

private theorem token_prefix_lead {canonical : Bool} {source tail : List Char} {token : Token}
    (seen : TokenPrefix canonical source token tail) :
    ∃ byte rest, TokenPrefixLead source token byte rest := by
  cases seen with
  | fixed literal =>
    cases literal <;> refine ⟨_, _, { octets_eq := rfl, nonspace := by decide, close_dispatch := ?_ }⟩ <;>
      intro kind <;> cases kind <;> decide
  | string _ =>
    exact ⟨34#u8, _, {
      octets_eq := rfl
      nonspace := by decide
      close_dispatch := fun kind closes => by cases kind <;> exact ((by decide : ¬ _) closes).elim
    }⟩
  | @number word value _ parsed _ =>
    obtain ⟨byte, later, lead, numeric⟩ := profile_number_lead parsed
    exact ⟨byte, later ++ stringSourceOctets tail, {
      octets_eq := by
        have combined : stringSourceOctets (word ++ tail) = stringSourceOctets word ++ stringSourceOctets tail :=
          List.flatMap_append
        rw [combined, ascii_source (profile_number_ascii parsed), lead]
        rfl
      nonspace := numeric_byte_nonspace byte numeric
      close_dispatch := fun kind closes => by
        cases kind <;> simp only [ContainerKind.closeByte] at closes <;> subst byte <;>
          exact (by decide : ¬ _) numeric |>.elim
    }⟩

/-- Result of skipping whitespace to the next token in a lexed source suffix. -/
structure LexedNextReady (input : Slice U8) (start : Usize) (canonical : Bool)
    (token : Token) (tokens : List Token) where
  position : Usize
  body : List Char
  tail : List Char
  byte : U8
  skipped : parse.skip input start (if canonical then .Canonical else .Alternate) = ok (.Ok position)
  wire : sourceSuffix input position = wireBytes body
  read_byte : parse.byte input position = ok byte
  head : TokenPrefix canonical body token tail
  rest : LexedSource canonical tail tokens
  close_dispatch : ∀ kind, byte = ContainerKind.closeByte kind → token = kind.closer

/-- Before any token in a complete independent lexical derivation, the
translated skip finds the same next token and dispatch byte. -/
theorem lexed_next_ready {input : Slice U8} {start : Usize} {canonical : Bool}
    {source : List Char} {token : Token} {tokens : List Token}
    (lexed : LexedSource canonical source (token :: tokens))
    (wire : sourceSuffix input start = wireBytes source) :
    Nonempty (LexedNextReady input start canonical token tokens) := by
  cases lexed with
  | more spaces empty head rest =>
    obtain ⟨byte, later, tl⟩ := token_prefix_lead head
    obtain ⟨position, skipped, remaining⟩ :=
      skip_lexical_ready (mode := if canonical then .Canonical else .Alternate) wire spaces
      (fun actual shown => by rw [tl.octets_eq] at shown; exact (Option.some.inj shown) ▸ tl.nonspace)
      (fun exactMode => empty (by cases canonical <;> simp_all))
    obtain ⟨found, _, _, _⟩ := punctuation_ready (by rw [source_octets remaining, tl.octets_eq])
    exact ⟨{
      position := position
      body := _
      tail := _
      byte := byte
      skipped := skipped
      wire := remaining
      read_byte := found
      head := head
      rest := rest
      close_dispatch := tl.close_dispatch
    }⟩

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
