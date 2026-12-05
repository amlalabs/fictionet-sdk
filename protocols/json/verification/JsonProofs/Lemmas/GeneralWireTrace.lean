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
    | exact ⟨' ', Or.inl rfl, rfl⟩
    | exact ⟨'\t', Or.inr (Or.inl rfl), rfl⟩
    | exact ⟨'\r', Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    | exact ⟨'\n', Or.inr (Or.inr (Or.inr rfl)), rfl⟩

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
  have ordered : start.val ≤ ending.val := spec.1
  have exactEnd : start.val + (ending.val - start.val) = ending.val := by omega
  obtain ⟨spaces, whitespace, source⟩ := whitespace_source input start.val (ending.val - start.val)
    (fun offset atStart beforeEnd => spec.2.2.1 offset atStart (by omega))
  rw [exactEnd] at source
  exact ⟨spaces, whitespace, source⟩

private theorem quoted_word {input : Slice U8} {limits : fictionet_proto_json.Limits} {start ending : Usize}
    (parsed : parse.string input start limits .Alternate = ok (.Ok ending)) :
    ∃ word value first, GeneralWord (.string value) word ∧
      start + 1#usize = ok first ∧ NameScalars input first value ∧
      sourceSuffix input start = wireBytes word ++ sourceSuffix input ending := by
  obtain ⟨body, value, first, advance, decoded, _, source, _, read⟩ :=
    parse_string_source_tokens (canonical := false) parsed
  exact ⟨_, value, first, .string read, advance, decoded, source⟩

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
      rw [kind, parse.value_end] at valueEnd
      obtain ⟨word, result, first, valid, moved, found, source⟩ := quoted_word valueEnd
      have same := ok_injective (moved.symm.trans (startEq ▸ advance))
      subst first
      have same := found.unique names
      subst result
      exact ⟨word, valid, source⟩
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
      simp only [kind, parse.value_end, lift, bind_ok] at valueEnd
      exact ⟨_, .null, value_literal_source within valueEnd⟩
  | boolean semantics =>
    cases semantics with
    | false kind =>
      simp only [kind, parse.value_end, lift, bind_ok] at valueEnd
      exact ⟨_, .false, value_literal_source within valueEnd⟩
    | true kind =>
      simp only [kind, parse.value_end, lift, bind_ok] at valueEnd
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
    have same : position = start := (by simpa [parse.child_prefix, kind] using parsed :
      position = start ∧ parse.NO_NAME = nameSpan).1
    refine ⟨[leading ++ word], .cons (.spaced leadingSpace validWord) .nil, ?_⟩
    rw [leadingBytes, same, valueBytes]
    simp [wireBytes, List.flatMap_append, List.append_assoc]
  | object kind parsed keyStart key =>
    obtain ⟨spanStart, stringRead, _, separator, after, beforeColon, colon, advance, afterColon⟩ :=
      child_prefix_stages kind parsed
    obtain ⟨nameWord, value, first, wordProof, advanced, valueRead, nameBytes⟩ := quoted_word stringRead
    have sameFirst := ok_injective (advanced.symm.trans (spanStart ▸ keyStart))
    subst first
    have sameValue := valueRead.unique key
    subst value
    obtain ⟨before, beforeSpace, beforeBytes⟩ := skip_source beforeColon
    obtain ⟨after, afterSpace, afterBytes⟩ := skip_source afterColon
    have colonBytes := source_byte_split colon (by decide) advance
    refine ⟨[leading ++ nameWord, before ++ [':'], after ++ word],
      .cons (.spaced leadingSpace wordProof) (.cons (.spaced beforeSpace .colon)
        (.cons (.spaced afterSpace validWord) .nil)), ?_⟩
    rw [leadingBytes, nameBytes, beforeBytes, colonBytes, afterBytes, valueBytes]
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

/-- The complete general-mode observation preserves every source lexeme and
whitespace interval. -/
theorem DocumentTokens.general_words {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {final : parse.Index capacity} {tokens : List Token}
    (document : DocumentTokens input limits .Alternate final tokens) :
    ∃ words trailing, List.Forall₂ GeneralLexeme tokens words ∧
      (∀ c ∈ trailing, GeneralWhitespace c) ∧
      sourceSuffix input 0#usize = wireBytes (words.flatten ++ trailing) := by
  obtain ⟨start, root, _, index, cursor, ending, token, tail, skipped, parsed, _, entered,
    opened, trace, _, finished, same⟩ := document
  subst tokens
  obtain ⟨leading, leadingSpace, leadingBytes⟩ := skip_source skipped
  obtain ⟨word, exactWord, first⟩ := opening_source parsed opened
  obtain ⟨rest, exactRest, later⟩ := trace.general_words
  obtain ⟨trailing, trailingSpace, closingBytes⟩ := skip_source finished
  have noMore : sourceSuffix input (Slice.len input) = [] := by simp [sourceSuffix]
  have enteredAt := enter_position entered
  refine ⟨(leading ++ word) :: rest, trailing, .cons (.spaced leadingSpace exactWord) exactRest, trailingSpace, ?_⟩
  rw [leadingBytes, first, ← enteredAt, later, closingBytes, noMore]
  simp [wireBytes, List.flatMap_append, List.append_assoc]

/-- General-mode success implies the original bytes are UTF-8 and the
independent lexer and structural grammar accept the complete source-order tokens. -/
theorem general_decode_wire_grammar {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ∃ text tokens value, String.fromUTF8? (inputByteArray input) = some text ∧
      generalTokens text.toList = some tokens ∧ JsonProtoSpec.Document tokens value ∧
      DocumentTokens input limits .Alternate document.index tokens := by
  have successful : decode_with capacity input limits .Alternate = ok (.Ok document) := decoded
  obtain ⟨tokens, value, observed, grammar⟩ := document_token_grammar successful
  obtain ⟨words, trailing, valid, spaces, source⟩ := observed.general_words
  refine ⟨String.ofList (words.flatten ++ trailing), tokens, value, source_utf8 source, ?_, grammar, observed⟩
  simpa only [String.toList_ofList] using general_tokens_of_words valid grammar trailing spaces

/-- General-mode success refines RFC 8259 JSON text on the original bytes. -/
theorem general_decode_rfc_text {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ∃ rfc, Rfc.JsonText (inputByteArray input) rfc := by
  obtain ⟨text, tokens, _, utf8, lexed, ⟨work, grammar⟩, _⟩ := general_decode_wire_grammar decoded
  obtain ⟨wireTokens, rfcLexed, aligned⟩ := generalTokens_refines_rfc lexed
  obtain ⟨rfc, remaining, read, _, empty⟩ := reads_refines_rfc grammar aligned
  cases empty
  exact ⟨rfc, text, wireTokens, utf8, rfcLexed, work, read⟩

end JsonProtoSpec.Runtime
