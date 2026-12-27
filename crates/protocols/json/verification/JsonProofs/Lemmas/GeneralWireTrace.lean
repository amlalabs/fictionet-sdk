module

public import JsonProofs.Lemmas.CanonicalWireTrace
public import JsonProofs.Lemmas.GeneralTokenGrammar
public import JsonProofs.Lemmas.GeneralNumberReadiness
import all JsonProofs.Lemmas.CanonicalWireTrace
import all JsonProofs.Lemmas.EncoderRoots
import all JsonProofs.Lemmas.StringChunkSource
import all JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.RfcRefinement
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem whitespace_byte {byte : U8} (allowed : jsonWhitespace byte = true) :
    ∃ char, GeneralWhitespace char ∧ wireBytes [char] = [UInt8.ofNat byte.val] := by
  unfold jsonWhitespace at allowed
  split at allowed
  all_goals first
    | contradiction
    | exact ⟨' ', by simp [GeneralWhitespace], rfl⟩
    | exact ⟨'\t', by simp [GeneralWhitespace], rfl⟩
    | exact ⟨'\r', by simp [GeneralWhitespace], rfl⟩
    | exact ⟨'\n', by simp [GeneralWhitespace], rfl⟩

private theorem whitespace_source (input : Slice U8) (start count : Nat)
    (all : ∀ offset, start ≤ offset → offset < start + count → WhitespaceAt input offset) :
    ∃ spaces, (∀ c ∈ spaces, GeneralWhitespace c) ∧
      (input.val.drop start).map (fun byte => UInt8.ofNat byte.val) = wireBytes spaces ++
        (input.val.drop (start + count)).map (fun byte => UInt8.ofNat byte.val) := by
  induction count generalizing start with
  | zero => exact ⟨[], by simp, by simp [wireBytes]⟩
  | succ left ih =>
    obtain ⟨byte, located, whitespace⟩ := all start (by omega) (by omega)
    obtain ⟨inside, exactByte⟩ := List.getElem?_eq_some_iff.mp located
    obtain ⟨char, allowed, encoded⟩ := whitespace_byte whitespace
    obtain ⟨tail, tailSpaces, exactTail⟩ := ih (start + 1) (fun offset after before => all offset (by omega) (by omega))
    refine ⟨char :: tail, ?_, ?_⟩
    · intro c member
      rcases List.mem_cons.mp member with rfl | later
      · exact allowed
      · exact tailSpaces c later
    · rw [List.drop_eq_getElem_cons inside, exactByte, List.map_cons, exactTail,
        show start + 1 + left = start + (left + 1) by omega]
      have consBytes : wireBytes (char :: tail) = wireBytes [char] ++ wireBytes tail := by
        simp only [wireBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [consBytes, encoded, List.singleton_append, List.cons_append]

private theorem skip_source {input : Slice U8} {start ending : Usize}
    (skipped : parse.skip input start .Alternate = ok (.Ok ending)) :
    ∃ spaces, (∀ c ∈ spaces, GeneralWhitespace c) ∧
      sourceSuffix input start = wireBytes spaces ++ sourceSuffix input ending := by
  have spec := skip_spec input start .Alternate
  rw [skipped, WP.spec_ok] at spec
  have ordered : start.val ≤ ending.val := spec.le_end
  have exactEnd : start.val + (ending.val - start.val) = ending.val := by omega
  obtain ⟨spaces, whitespace, source⟩ := whitespace_source input start.val (ending.val - start.val)
    (fun offset atStart beforeEnd => spec.skipped offset atStart (by omega))
  rw [exactEnd] at source
  exact ⟨spaces, whitespace, source⟩

private structure GeneralQuotedWord (input : Slice U8) (start ending : Usize) where
  word : List Char
  value : List Char
  first : Usize
  general : GeneralWord (.string value) word
  advance : start + 1#usize = ok first
  names : NameScalars input first value
  source : sourceSuffix input start = wireBytes word ++ sourceSuffix input ending

private theorem quoted_word {input : Slice U8} {limits : fictionet_proto_json.Limits} {start ending : Usize}
    (parsed : parse.string input start limits .Alternate = ok (.Ok ending)) :
    Nonempty (GeneralQuotedWord input start ending) := by
  obtain ⟨src⟩ := parse_string_source_tokens (canonical := false) parsed
  exact ⟨{
    word := '"' :: src.wire ++ ['"']
    value := src.chars
    first := src.first
    general := .string src.tokenized
    advance := src.advance
    names := src.names
    source := src.utf8_prefix
  }⟩

private theorem opening_source {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {start depth : Usize} {node : Node} {token : Token}
    (parsed : parse.value input start depth limits .Alternate = ok (.Ok node))
    (observation : OpeningToken input node token) :
    ∃ word, GeneralWord token word ∧ sourceSuffix input start = wireBytes word ++ sourceSuffix input node.span.end := by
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
      exact ⟨qw.word, sameVal ▸ qw.general, qw.source⟩
  | number semantics =>
    cases semantics with
    | number _ meaning =>
      change node.span.start = start at startEq
      rw [startEq] at meaning
      have octets := number_source_octets (general_lexeme_ascii meaning)
      have increasing : start.val ≤ node.span.end.val := (value_progress parsed).2.1.le
      have parts := (List.take_append_drop (node.span.end.val - start.val) (input.val.drop start.val)).symm
      rw [List.drop_drop, Nat.add_sub_of_le increasing] at parts
      change input.val.drop start.val = numberSpanOctets input start.val node.span.end.val ++ _ at parts
      refine ⟨_, .number meaning, ?_⟩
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

private theorem child_source {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {parent node : Node} {previous position start depth : Usize} {nameSpan : Span}
    {header : List Token} {token : Token}
    (skipped : parse.skip input previous .Alternate = ok (.Ok position))
    (named : PrefixTokens input limits .Alternate parent position start nameSpan header)
    (parsed : parse.value input start depth limits .Alternate = ok (.Ok node))
    (observed : OpeningToken input node token) :
    ∃ words, List.Forall₂ GeneralLexeme (header ++ [token]) words ∧
      sourceSuffix input previous = wireBytes words.flatten ++ sourceSuffix input node.span.end := by
  obtain ⟨leading, leadingSpace, leadingBytes⟩ := skip_source skipped
  obtain ⟨word, validWord, valueBytes⟩ := opening_source parsed observed
  cases named with
  | array kind parsed =>
    rw [child_prefix_non_object input parent position limits .Alternate (by simp [kind])] at parsed
    have same : position = start :=
      congrArg Prod.fst (core.result.Result.Ok.inj (ok_injective parsed))
    refine ⟨[leading ++ word], .cons (.spaced leadingSpace validWord) .nil, ?_⟩
    rw [leadingBytes, same, valueBytes]
    simp [wireBytes, List.flatMap_append, List.append_assoc]
  | object kind parsed keyStart key =>
    obtain ⟨st⟩ := child_prefix_stages kind parsed
    obtain ⟨qw⟩ := quoted_word st.quoted
    have sameFirst := ok_injective (qw.advance.symm.trans (st.span_start ▸ keyStart))
    have sameValue := qw.names.unique (sameFirst ▸ key)
    obtain ⟨before, beforeSpace, beforeBytes⟩ := skip_source st.beforeColon
    obtain ⟨after, afterSpace, afterBytes⟩ := skip_source st.afterName
    have colonBytes := source_byte_split st.colon (by decide) st.afterColon_val
    refine ⟨[leading ++ qw.word, before ++ [':'], after ++ word],
      .cons (.spaced leadingSpace (sameValue ▸ qw.general)) (.cons (.spaced beforeSpace .colon)
        (.cons (.spaced afterSpace validWord) .nil)), ?_⟩
    rw [leadingBytes, qw.source, beforeBytes, colonBytes, afterBytes, valueBytes]
    simp [wireBytes, List.flatMap_append, List.append_assoc]
    rfl

private theorem StepTokens.general_words {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {index next : parse.Index capacity} {cursor following : parse.Cursor}
    {tokens : List Token} (step : StepTokens input limits .Alternate index next cursor following tokens) :
    ∃ words, List.Forall₂ GeneralLexeme tokens words ∧
      sourceSuffix input cursor.position = wireBytes words.flatten ++ sourceSuffix input following.position := by
  cases step with
  | @close position parent kind skipped _ _ byte advanced _ _ _ _ _ =>
    obtain ⟨spaces, whitespace, prefixBytes⟩ := skip_source skipped
    rw [prefixBytes, source_byte_split byte (by cases kind <;> decide) advanced]
    cases kind
    · exact ⟨_, .cons (.spaced whitespace .arrayClose) .nil, by
        simp [wireBytes, List.flatMap_append, ContainerKind.closeByte]
        rfl⟩
    · exact ⟨_, .cons (.spaced whitespace .objectClose) .nil, by
        simp [wireBytes, List.flatMap_append, ContainerKind.closeByte]
        rfl⟩
  | comma skipped byte advanced _ _ _ _ =>
    obtain ⟨spaces, whitespace, prefixBytes⟩ := skip_source skipped
    rw [prefixBytes, source_byte_split byte (by decide) advanced]
    exact ⟨_, .cons (.spaced whitespace .comma) .nil, by
      simp [wireBytes, List.flatMap_append]
      rfl⟩
  | child skipped _ named parsed opened advanced _ _ _ _ _ _ _ _ _ _ _ =>
    rw [advanced]
    exact child_source skipped named parsed opened

private theorem TokensFrom.general_words {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {index final : parse.Index capacity} {cursor ending : parse.Cursor}
    {tokens : List Token} (trace : TokensFrom input limits .Alternate index cursor final ending tokens) :
    ∃ words, List.Forall₂ GeneralLexeme tokens words ∧
      sourceSuffix input cursor.position = wireBytes words.flatten ++ sourceSuffix input ending.position := by
  induction trace with
  | stopped => exact ⟨[], .nil, rfl⟩
  | continued _ _ step _ ih =>
    obtain ⟨head, headWords, source⟩ := step.general_words
    obtain ⟨tail, tailWords, rest⟩ := ih
    refine ⟨head ++ tail, words_append headWords tailWords, ?_⟩
    rw [source, rest]
    simp only [wireBytes, List.flatten_append, List.flatMap_append, List.append_assoc]

/-- Words and trailing whitespace realizing a general-mode document token sequence. -/
structure GeneralDocumentWords (input : Slice U8) (tokens : List Token) where
  words : List (List Char)
  trailing : List Char
  valid : List.Forall₂ GeneralLexeme tokens words
  spaces : ∀ c ∈ trailing, GeneralWhitespace c
  source : sourceSuffix input 0#usize = wireBytes (words.flatten ++ trailing)

theorem DocumentTokens.general_words {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {final : parse.Index capacity} {tokens : List Token}
    (document : DocumentTokens input limits .Alternate final tokens) :
    Nonempty (GeneralDocumentWords input tokens) := by
  obtain ⟨leading, leadingSpace, leadingBytes⟩ := skip_source document.initial
  obtain ⟨word, exactWord, first⟩ := opening_source document.parsed document.opened
  obtain ⟨rest, exactRest, later⟩ := document.observed.general_words
  obtain ⟨trailing, trailingSpace, closingBytes⟩ := skip_source document.trailing
  have noMore : sourceSuffix input (Slice.len input) = [] := by simp [sourceSuffix]
  have enteredAt := enter_position document.entered
  rw [document.tokens_eq]
  refine ⟨{
    words := (leading ++ word) :: rest
    trailing := trailing
    valid := .cons (.spaced leadingSpace exactWord) exactRest
    spaces := trailingSpace
    source := ?_
  }⟩
  rw [leadingBytes, first, ← enteredAt, later, closingBytes, noMore]
  simp [wireBytes, List.flatMap_append, List.append_assoc]

/-- Independent UTF-8, general lexer, grammar and trace witness for a general decode. -/
structure GeneralWireGrammar {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (document : fictionet_proto_json.Document capacity) where
  text : String
  tokens : List Token
  value : Value
  utf8 : String.fromUTF8? (inputByteArray input) = some text
  lexed : generalTokens text.toList = some tokens
  grammar : JsonProtoSpec.Document tokens value
  observed : DocumentTokens input limits .Alternate document.index tokens

/-- General-mode success implies the original bytes are UTF-8 and the
independent lexer and structural grammar accept the complete source-order tokens. -/
theorem general_decode_wire_grammar {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    Nonempty (GeneralWireGrammar input limits document) := by
  have successful : decode_with capacity input limits .Alternate = ok (.Ok document) :=
    (decode_eq_decode_with capacity input limits).symm.trans decoded
  obtain ⟨tokens, value, ⟨observed⟩, grammar⟩ := document_token_grammar successful
  obtain ⟨gw⟩ := observed.general_words
  exact ⟨{
    text := String.ofList (gw.words.flatten ++ gw.trailing)
    tokens := tokens
    value := value
    utf8 := source_utf8 gw.source
    lexed := by simpa only [String.toList_ofList] using general_tokens_of_words gw.valid grammar gw.trailing gw.spaces
    grammar := grammar
    observed := observed
  }⟩

/-- General-mode success refines RFC 8259 JSON text on the original bytes. -/
theorem general_decode_rfc_text {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ∃ rfc, Rfc.JsonText (inputByteArray input) rfc := by
  obtain ⟨wg⟩ := general_decode_wire_grammar decoded
  obtain ⟨work, grammar⟩ := wg.grammar
  obtain ⟨wireTokens, rfcLexed, aligned⟩ := generalTokens_refines_rfc wg.lexed
  obtain ⟨rfc, remaining, h⟩ := reads_refines_rfc grammar aligned
  cases h.aligned
  exact ⟨rfc, jsonText_of wg.text wireTokens wg.utf8 rfcLexed ⟨work, h.read⟩⟩

end JsonProtoSpec.Runtime
