module

public import JsonProofs.Lemmas.ParserGrammarTrace
public import JsonProofs.Lemmas.StringChunkSource
public import JsonProofs.Lemmas.CanonicalNumberWire
public import JsonProofs.Lemmas.CanonicalWord
public import JsonProofs.Lemmas.CanonicalTokenGrammar
public import JsonProofs.Lemmas.RfcRefinement
import all JsonProofs.Lemmas.StringChunkSource
import all JsonProofs.Lemmas.ValueProgress
import all JsonProofs.Lemmas.EncoderRoots
import all JsonProofs.Lemmas.RfcRefinement
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

def wireBytes (word : List Char) : List UInt8 := word.flatMap String.utf8EncodeChar

def sourceSuffix (input : Slice U8) (position : Usize) : List UInt8 :=
  (input.val.drop position.val).map (fun byte => UInt8.ofNat byte.val)

private theorem skip_canonical_position {input : Slice U8} {position afterSpace : Usize}
    (skipped : parse.skip input position .Canonical = ok (.Ok afterSpace)) : afterSpace = position := by
  have spec := skip_spec input position .Canonical
  rw [skipped, WP.spec_ok] at spec
  exact spec.canonical_eq rfl

private theorem source_byte_split {input : Slice U8} {position following : Usize} {byte : U8}
    (read : parse.byte input position = ok byte) (nonzero : byte ≠ 0#u8)
    (advanced : following.val = position.val + 1) :
    sourceSuffix input position = UInt8.ofNat byte.val :: sourceSuffix input following := by
  have inside := byte_in_bounds read nonzero
  have spec := parser_byte_spec input position
  rw [read, WP.spec_ok, List.getElem?_eq_getElem inside] at spec
  simp only [Option.getD_some] at spec
  rw [sourceSuffix, sourceSuffix, List.drop_eq_getElem_cons inside, List.map_cons, advanced, spec]

private structure CanonicalQuotedWord (input : Slice U8) (start ending : Usize) where
  word : List Char
  value : List Char
  first : Usize
  canonical : CanonicalWord (.string value) word
  advance : start + 1#usize = ok first
  names : NameScalars input first value
  source : sourceSuffix input start = wireBytes word ++ sourceSuffix input ending

private theorem quoted_word {input : Slice U8} {limits : fictionet_proto_json.Limits} {start ending : Usize}
    (parsed : parse.string input start limits .Canonical = ok (.Ok ending)) :
    Nonempty (CanonicalQuotedWord input start ending) := by
  obtain ⟨src⟩ := parse_string_source_tokens (canonical := true) parsed
  exact ⟨{
    word := '"' :: src.wire ++ ['"']
    value := src.chars
    first := src.first
    canonical := .string src.tokenized
    advance := src.advance
    names := src.names
    source := src.utf8_prefix
  }⟩

private theorem value_literal_source {input literal : Slice U8} {start ending : Usize}
    (within : start.val ≤ input.length) (read : parse.literal input start literal = ok (.Ok ending)) :
    sourceSuffix input start = literal.val.map (fun byte => UInt8.ofNat byte.val) ++ sourceSuffix input ending := by
  have checked := literal_spec input literal start within
  rw [read, WP.spec_ok] at checked
  have parts := (List.take_append_drop (literal.val.length) (input.val.drop start.val)).symm
  have exact := read_literal_span input literal (Span.mk start ending) within read
  simp only [spanBytes] at exact
  have endValue : ending.val = start.val + literal.val.length := checked.1
  have length : ending.val - start.val = literal.val.length := by omega
  rw [length] at exact
  rw [List.drop_drop, ← endValue, exact] at parts
  exact (congrArg (List.map (fun byte : U8 => UInt8.ofNat byte.val)) parts).trans List.map_append

private def ContainerKind.openByte : ContainerKind → U8
  | .array => 91#u8
  | .object => 123#u8

private theorem byteValueKind_container_eq {byte : U8} {container : ContainerKind}
    (dispatch : byteValueKind byte = some container.parserKind) :
    byte = container.openByte := by
  unfold byteValueKind at dispatch
  split at dispatch
  · cases container <;> first | rfl | cases dispatch
  · cases container <;> first | rfl | cases dispatch
  · cases container <;> cases dispatch
  · cases container <;> cases dispatch
  · cases container <;> cases dispatch
  · cases container <;> cases dispatch
  · cases container <;> cases dispatch
  · split at dispatch <;> (cases container <;> cases dispatch)

private theorem value_container_source {input : Slice U8} {start depth : Usize} {node : Node}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {container : ContainerKind}
    (accepted : parse.value input start depth limits mode = ok (.Ok node))
    (kind : node.kind = container.parserKind) :
    parse.byte input start = ok container.openByte ∧ node.span.end.val = start.val + 1 := by
  have ending := value_end_read accepted
  have advance : start + 1#usize = ok node.span.end := by
    cases container with
    | array =>
      simp only [ContainerKind.parserKind] at kind
      rw [kind, value_end_array_eq] at ending
      split at ending
      · simp at ending
      · obtain ⟨last, adv, returned⟩ := (bind_returns _ _ _).mp ending
        exact (core.result.Result.Ok.inj (ok_injective returned)) ▸ adv
    | object =>
      simp only [ContainerKind.parserKind] at kind
      rw [kind, value_end_object_eq] at ending
      split at ending
      · simp at ending
      · obtain ⟨last, adv, returned⟩ := (bind_returns _ _ _).mp ending
        exact (core.result.Result.Ok.inj (ok_injective returned)) ▸ adv
  refine ⟨?_, advance_value advance⟩
  obtain ⟨parsedKind, span, partsRead, rfl⟩ := (value_ok_iff ..).mp accepted
  dsimp only at kind
  obtain ⟨vp⟩ := value_parts_ok_of_eval partsRead
  have byteEq := byteValueKind_container_eq (vp.dispatch.trans (congrArg some kind))
  exact byteEq ▸ vp.read

private theorem prefix_source {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {parent : Node} {position start : Usize} {nameSpan : Span} {header : List Token}
    (named : PrefixTokens input limits .Canonical parent position start nameSpan header) :
    ∃ words, List.Forall₂ CanonicalWord header words ∧
      sourceSuffix input position = wireBytes words.flatten ++ sourceSuffix input start := by
  cases named with
  | array kind parsed =>
    rw [child_prefix_non_object input parent position limits .Canonical (by simp [kind])] at parsed
    have same : position = start :=
      congrArg Prod.fst (core.result.Result.Ok.inj (ok_injective parsed))
    exact ⟨[], .nil, by simp [same, wireBytes]⟩
  | object kind parsed keyStart key =>
    obtain ⟨st⟩ := child_prefix_stages kind parsed
    obtain ⟨qw⟩ := quoted_word st.quoted
    have sameFirst := ok_injective (qw.advance.symm.trans (st.span_start ▸ keyStart))
    have sameValue := qw.names.unique (sameFirst ▸ key)
    have separatorEq := skip_canonical_position st.beforeColon
    have afterEq := skip_canonical_position st.afterName
    refine ⟨[qw.word, [':']], .cons (sameValue ▸ qw.canonical) (.cons .colon .nil), ?_⟩
    have colonStep : sourceSuffix input nameSpan.end = wireBytes [':'] ++ sourceSuffix input start := by
      rw [← separatorEq, source_byte_split st.colon (by decide) st.afterColon_val, ← afterEq]
      rfl
    rw [qw.source, colonStep]
    simp [wireBytes, List.flatMap_append]

private theorem opening_source {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {start depth : Usize} {node : Node} {token : Token}
    (parsed : parse.value input start depth limits .Canonical = ok (.Ok node))
    (observation : OpeningToken input node token) :
    ∃ word, CanonicalWord token word ∧ sourceSuffix input start = wireBytes word ++ sourceSuffix input node.span.end := by
  have valueEnd := value_end_read parsed
  have startEq := congrArg (fun n : Node => n.span.start) (value_progress parsed).1
  have within : start.val ≤ input.length := (value_progress parsed).2.1.le.trans (value_progress parsed).2.2
  cases observation with
  | @container kind isContainer =>
    obtain ⟨byte, advanced⟩ := value_container_source parsed isContainer
    cases kind
    · exact ⟨_, .arrayOpen, source_byte_split byte (by decide) advanced⟩
    · exact ⟨_, .objectOpen, source_byte_split byte (by decide) advanced⟩
  | string semantics =>
    cases semantics with
    | string kind advance names =>
      rw [kind, value_end_string_eq] at valueEnd
      obtain ⟨qw⟩ := quoted_word valueEnd
      have same := ok_injective (qw.advance.symm.trans (startEq ▸ advance))
      have sameVal := qw.names.unique (same ▸ names)
      exact ⟨qw.word, sameVal ▸ qw.canonical, qw.source⟩
  | number semantics =>
    cases semantics with
    | number kind meaning =>
      obtain ⟨word, valid, octets⟩ := canonical_number_value_wire parsed kind meaning
      rw [startEq] at octets
      have increasing : start.val ≤ node.span.end.val := (value_progress parsed).2.1.le
      have parts := (List.take_append_drop (node.span.end.val - start.val) (input.val.drop start.val)).symm
      rw [List.drop_drop, Nat.add_sub_of_le increasing] at parts
      change input.val.drop start.val = numberSpanOctets input start.val node.span.end.val ++ _ at parts
      refine ⟨word, .number valid, ?_⟩
      rw [sourceSuffix, parts, octets, List.map_append, stringSourceOctets, encoded_body_chars]
      rfl
  | null semantics =>
    cases semantics with
    | null kind =>
      rw [kind, value_end_null_eq] at valueEnd
      exact ⟨_, .null, value_literal_source within valueEnd⟩
  | boolean semantics =>
    cases semantics with
    | false kind =>
      rw [kind, value_end_false_eq] at valueEnd
      exact ⟨_, .false, value_literal_source within valueEnd⟩
    | true kind =>
      rw [kind, value_end_true_eq] at valueEnd
      exact ⟨_, .true, value_literal_source within valueEnd⟩

private theorem words_append {rel : Token → List Char → Prop} {tokens tail : List Token}
    {words rest : List (List Char)} (head : List.Forall₂ rel tokens words)
    (next : List.Forall₂ rel tail rest) : List.Forall₂ rel (tokens ++ tail) (words ++ rest) := by
  induction head with
  | nil => exact next
  | cons first _ ih => exact .cons first ih

private theorem StepTokens.canonical_words {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {index next : parse.Index capacity} {cursor following : parse.Cursor}
    {tokens : List Token} (step : StepTokens input limits .Canonical index next cursor following tokens) :
    ∃ words, List.Forall₂ CanonicalWord tokens words ∧
      sourceSuffix input cursor.position = wireBytes words.flatten ++ sourceSuffix input following.position := by
  cases step with
  | @close position parent kind skipped _ _ byte advanced _ _ _ _ _ =>
    have same := skip_canonical_position skipped
    subst position
    cases kind
    · exact ⟨_, .cons .arrayClose .nil, source_byte_split byte (by decide) advanced⟩
    · exact ⟨_, .cons .objectClose .nil, source_byte_split byte (by decide) advanced⟩
  | comma skipped byte advanced _ _ _ _ =>
    have same := skip_canonical_position skipped
    subst_vars
    exact ⟨_, .cons .comma .nil, source_byte_split byte (by decide) advanced⟩
  | child skipped _ named parsed opened advanced _ _ _ _ _ _ _ _ _ _ _ =>
    have same := skip_canonical_position skipped
    subst_vars
    obtain ⟨headers, before, headerSource⟩ := prefix_source named
    obtain ⟨word, last, valueSource⟩ := opening_source parsed opened
    refine ⟨headers ++ [word], words_append before (.cons last .nil), ?_⟩
    rw [headerSource, valueSource]
    simp only [advanced, wireBytes, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.flatMap_append, List.append_assoc]

private theorem TokensFrom.canonical_words {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {index final : parse.Index capacity} {cursor ending : parse.Cursor}
    {tokens : List Token} (trace : TokensFrom input limits .Canonical index cursor final ending tokens) :
    ∃ words, List.Forall₂ CanonicalWord tokens words ∧
      sourceSuffix input cursor.position = wireBytes words.flatten ++ sourceSuffix input ending.position := by
  induction trace with
  | stopped => exact ⟨[], .nil, rfl⟩
  | continued _ _ step _ ih =>
    obtain ⟨head, headWords, source⟩ := step.canonical_words
    obtain ⟨tail, tailWords, rest⟩ := ih
    refine ⟨head ++ tail, words_append headWords tailWords, ?_⟩
    rw [source, rest]
    simp only [wireBytes, List.flatten_append, List.flatMap_append, List.append_assoc]

/-- Every token observed in a complete canonical execution has its exact
canonical source lexeme. Concatenating the lexemes reconstructs the input
octets, including quoted UTF-8, escapes, separators and delimiters. -/
theorem DocumentTokens.canonical_words {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {final : parse.Index capacity} {tokens : List Token}
    (document : DocumentTokens input limits .Canonical final tokens) :
    ∃ words, List.Forall₂ CanonicalWord tokens words ∧ sourceSuffix input 0#usize = wireBytes words.flatten := by
  have atStart := skip_canonical_position document.initial
  obtain ⟨word, exactWord, first⟩ := opening_source (atStart ▸ document.parsed) document.opened
  obtain ⟨rest, exactRest, later⟩ := document.observed.canonical_words
  have endPosition := skip_canonical_position document.trailing
  have noMore : sourceSuffix input document.finalCursor.position = [] := by
    rw [← endPosition]
    simp [sourceSuffix]
  have enteredAt := enter_position document.entered
  rw [← enteredAt, later, noMore] at first
  rw [document.tokens_eq]
  exact ⟨word :: rest, .cons exactWord exactRest, by simpa [wireBytes, List.flatMap_append] using first⟩

/-- The parser's source bytes converted to the independent grammar's byte array. -/
def inputByteArray (input : Slice U8) : ByteArray := (sourceSuffix input 0#usize).toByteArray

theorem source_utf8 {input : Slice U8} {chars : List Char}
    (source : sourceSuffix input 0#usize = wireBytes chars) :
    String.fromUTF8? (inputByteArray input) = some (String.ofList chars) := by
  rw [inputByteArray, source, String.fromUTF8?]
  change (if h : chars.utf8Encode.IsValidUTF8 then some (String.fromUTF8 chars.utf8Encode h) else none) = _
  rw [dite_eq_left ByteArray.isValidUTF8_utf8Encode]
  congr 1

/-- Independent UTF-8, canonical lexer, grammar and trace witness for a canonical decode. -/
structure CanonicalWireGrammar {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (document : fictionet_proto_json.Document capacity) where
  text : String
  tokens : List Token
  value : Value
  utf8 : String.fromUTF8? (inputByteArray input) = some text
  lexed : canonicalTokens text.toList = some tokens
  grammar : JsonProtoSpec.Document tokens value
  observed : DocumentTokens input limits .Canonical document.index tokens

/-- Canonical success implies the original input is UTF-8 and the independent
canonical lexer and structural grammar accept its complete source-order tokens. -/
theorem canonical_decode_wire_grammar {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    Nonempty (CanonicalWireGrammar input limits document) := by
  have successful : decode_with capacity input limits .Canonical = ok (.Ok document) :=
    (decode_canonical_eq_decode_with capacity input limits).symm.trans decoded
  obtain ⟨tokens, value, ⟨observed⟩, grammar⟩ := document_token_grammar successful
  obtain ⟨words, valid, source⟩ := observed.canonical_words
  exact ⟨{
    text := String.ofList words.flatten
    tokens := tokens
    value := value
    utf8 := source_utf8 source
    lexed := by simpa only [String.toList_ofList] using canonical_tokens_of_words valid grammar
    grammar := grammar
    observed := observed
  }⟩

/-- Canonical wire derivation and uniqueness witness for a decoded document. -/
structure CanonicalWireUnambiguous (input : Slice U8) where
  value : Value
  text : String
  tokens : List Token
  utf8 : String.fromUTF8? (inputByteArray input) = some text
  lexed : canonicalTokens text.toList = some tokens
  grammar : JsonProtoSpec.Document tokens value
  unique : ∀ otherText otherTokens other, String.fromUTF8? (inputByteArray input) = some otherText →
    canonicalTokens otherText.toList = some otherTokens → JsonProtoSpec.Document otherTokens other → other = value

/-- On any bounded input accepted by the canonical decoder, all independent
canonical wire derivations yield the same source-order JSON value. -/
theorem canonical_decode_wire_unambiguous {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    Nonempty (CanonicalWireUnambiguous input) := by
  obtain ⟨wg⟩ := canonical_decode_wire_grammar decoded
  refine ⟨{
    value := wg.value
    text := wg.text
    tokens := wg.tokens
    utf8 := wg.utf8
    lexed := wg.lexed
    grammar := wg.grammar
    unique := ?_
  }⟩
  intro otherText otherTokens other otherUtf8 otherLexed otherGrammar
  have sameText := Option.some.inj (wg.utf8.symm.trans otherUtf8)
  subst otherText
  have sameTokens := Option.some.inj (wg.lexed.symm.trans otherLexed)
  subst otherTokens
  exact document_unique otherGrammar wg.grammar

/-- Canonical success refines RFC 8259 JSON text on the original bytes. -/
theorem canonical_decode_rfc_text {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ rfc, Rfc.JsonText (inputByteArray input) rfc := by
  obtain ⟨wg⟩ := canonical_decode_wire_grammar decoded
  obtain ⟨work, grammar⟩ := wg.grammar
  obtain ⟨wireTokens, rfcLexed, aligned⟩ := canonicalTokens_refines_rfc wg.lexed
  obtain ⟨rfc, remaining, h⟩ := reads_refines_rfc grammar aligned
  cases h.aligned
  exact ⟨rfc, jsonText_of wg.text wireTokens wg.utf8 rfcLexed ⟨work, h.read⟩⟩

end JsonProtoSpec.Runtime
