module

public import JsonProtoSpec.ParserGrammarTrace
public import JsonProtoSpec.StringChunkSource
public import JsonProtoSpec.CanonicalNumberWire
public import JsonProtoSpec.CanonicalWord
public import JsonProtoSpec.CanonicalTokenGrammar
public import JsonProtoSpec.RfcRefinement
import all JsonProtoSpec.StringChunkSource
import all JsonProtoSpec.ValueProgress
import all JsonProtoSpec.EncoderRoots
import all JsonProtoSpec.RfcRefinement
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
  exact spec.2.2.2.2 rfl

private theorem source_byte_split {input : Slice U8} {position following : Usize} {byte : U8}
    (read : parse.byte input position = ok byte) (nonzero : byte ≠ 0#u8)
    (advanced : following.val = position.val + 1) :
    sourceSuffix input position = UInt8.ofNat byte.val :: sourceSuffix input following := by
  have inside := byte_in_bounds read nonzero
  have spec := parser_byte_spec input position
  rw [read, WP.spec_ok, List.getElem?_eq_getElem inside] at spec
  simp only [Option.getD_some] at spec
  rw [sourceSuffix, sourceSuffix, List.drop_eq_getElem_cons inside, List.map_cons, advanced, spec]

private theorem quoted_word {input : Slice U8} {limits : fictionet_proto_json.Limits} {start ending : Usize}
    (parsed : parse.string input start limits .Canonical = ok (.Ok ending)) :
    ∃ word value first, CanonicalWord (.string value) word ∧
      start + 1#usize = ok first ∧ NameScalars input first value ∧
      sourceSuffix input start = wireBytes word ++ sourceSuffix input ending := by
  obtain ⟨body, value, first, advance, decoded, _, source, _, read⟩ :=
    parse_string_source_tokens (canonical := true) parsed
  exact ⟨_, value, first, .string read, advance, decoded, source⟩

private theorem value_literal_source {input literal : Slice U8} {start ending : Usize}
    (within : start.val ≤ input.length) (read : parse.literal input start literal = ok (.Ok ending)) :
    sourceSuffix input start = literal.val.map (fun byte => UInt8.ofNat byte.val) ++ sourceSuffix input ending := by
  have checked := literal_spec input literal start within
  rw [read, WP.spec_ok] at checked
  have parts := (List.take_append_drop (literal.val.length) (input.val.drop start.val)).symm
  have exact := read_literal_span input literal ⟨start, ending⟩ within read
  simp only [spanBytes] at exact
  have endValue : ending.val = start.val + literal.val.length := checked.1
  have length : ending.val - start.val = literal.val.length := by omega
  rw [length] at exact
  rw [List.drop_drop, ← endValue, exact] at parts
  exact (congrArg (List.map (fun byte : U8 => UInt8.ofNat byte.val)) parts).trans List.map_append

private def ContainerKind.openByte : ContainerKind → U8
  | .array => 91#u8
  | .object => 123#u8

private theorem value_container_source {input : Slice U8} {start depth : Usize} {node : Node}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {container : ContainerKind}
    (accepted : parse.value input start depth limits mode = ok (.Ok node))
    (kind : node.kind = container.parserKind) :
    parse.byte input start = ok container.openByte ∧ node.span.end.val = start.val + 1 := by
  have ending := value_end_read accepted
  have advance : start + 1#usize = ok node.span.end := by
    cases container
    all_goals
      simp only [ContainerKind.parserKind] at kind
      simp only [parse.value_end, kind] at ending
      split at ending
      · simp at ending
      · obtain ⟨last, advance, returned⟩ := (bind_returns _ _ _).mp ending
        exact (core.result.Result.Ok.inj (ok_injective returned)) ▸ advance
  refine ⟨?_, advance_value advance⟩
  unfold parse.value at accepted
  obtain ⟨byte, opened, accepted⟩ := (bind_returns _ _ _).mp accepted
  split at accepted
  case' h_8 =>
    split at accepted
    case' isTrue => split at accepted
  all_goals try (solve | simp at accepted)
  all_goals
    obtain ⟨row, _⟩ := value_row accepted
    have same := congrArg Node.kind row
    simp only [kind, ContainerKind.parserKind] at same
    cases container <;> simp only [reduceCtorEq] at same
    all_goals exact opened

private theorem prefix_source {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {parent : Node} {position start : Usize} {nameSpan : Span} {header : List Token}
    (named : PrefixTokens input limits .Canonical parent position start nameSpan header) :
    ∃ words, List.Forall₂ CanonicalWord header words ∧
      sourceSuffix input position = wireBytes words.flatten ++ sourceSuffix input start := by
  cases named with
  | array kind parsed =>
    have same : position = start := (by simpa [parse.child_prefix, kind] using parsed :
      position = start ∧ parse.NO_NAME = nameSpan).1
    exact ⟨[], .nil, by simp [same, wireBytes]⟩
  | object kind parsed keyStart key =>
    obtain ⟨spanStart, stringRead, room⟩ := child_prefix_name kind parsed
    obtain ⟨word, value, first, wordProof, advanced, valueRead, source⟩ := quoted_word stringRead
    have sameFirst := ok_injective (advanced.symm.trans (spanStart ▸ keyStart))
    subst first
    have sameValue := valueRead.unique key
    subst value
    have colon : parse.byte input nameSpan.end = ok 58#u8 ∧ start.val = nameSpan.end.val + 1 := by
      simp only [parse.child_prefix, kind, bind_ok, ↓reduceIte, room] at parsed
      rw [stringRead, bind_ok] at parsed
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at parsed
      obtain ⟨beforeColon, skipped, parsed⟩ := (bind_returns _ _ _).mp parsed
      cases beforeColon with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at parsed
      | Ok atColon =>
        simp only [bind_ok] at parsed
        have same := skip_canonical_position skipped
        subst atColon
        obtain ⟨byte, read, parsed⟩ := (bind_returns _ _ _).mp parsed
        by_cases correct : byte = 58#u8
        · subst byte
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at parsed
          obtain ⟨next, advanced, parsed⟩ := (bind_returns _ _ _).mp parsed
          obtain ⟨afterColon, skipped, parsed⟩ := (bind_returns _ _ _).mp parsed
          cases afterColon with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at parsed
          | Ok readNext =>
            simp only [bind_ok] at parsed
            have same := skip_canonical_position skipped
            subst readNext
            have offset : next = start :=
              congrArg Prod.fst (core.result.Result.Ok.inj (ok_injective parsed))
            exact ⟨read, offset ▸ advance_value advanced⟩
        · rw [ite_eq_left (bne_iff_ne.mpr correct)] at parsed
          cases ok_injective parsed
    refine ⟨[word, [':']], .cons wordProof (.cons .colon .nil), ?_⟩
    rw [source, source_byte_split colon.1 (by decide) colon.2]
    simp [wireBytes, List.flatMap_append]
    rfl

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
      rw [kind, parse.value_end] at valueEnd
      obtain ⟨word, result, first, valid, moved, found, source⟩ := quoted_word valueEnd
      have same := ok_injective (moved.symm.trans (startEq ▸ advance))
      subst first
      have same := found.unique names
      subst result
      exact ⟨word, valid, source⟩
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

private theorem words_append {tokens tail : List Token} {words rest : List (List Char)}
    (head : List.Forall₂ CanonicalWord tokens words) (next : List.Forall₂ CanonicalWord tail rest) :
    List.Forall₂ CanonicalWord (tokens ++ tail) (words ++ rest) := by
  induction head with
  | nil => exact next
  | cons first _ ih => exact .cons first ih

private theorem StepTokens.canonical_words {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {index : parse.Index capacity} {cursor following : parse.Cursor}
    {tokens : List Token} (step : StepTokens input limits .Canonical index cursor following tokens) :
    ∃ words, List.Forall₂ CanonicalWord tokens words ∧
      sourceSuffix input cursor.position = wireBytes words.flatten ++ sourceSuffix input following.position := by
  cases step with
  | @close position parent kind skipped _ _ byte advanced =>
    have same := skip_canonical_position skipped
    subst position
    cases kind
    · exact ⟨_, .cons .arrayClose .nil, source_byte_split byte (by decide) advanced⟩
    · exact ⟨_, .cons .objectClose .nil, source_byte_split byte (by decide) advanced⟩
  | comma skipped byte advanced =>
    have same := skip_canonical_position skipped
    subst_vars
    exact ⟨_, .cons .comma .nil, source_byte_split byte (by decide) advanced⟩
  | child skipped _ named parsed opened advanced =>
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
  obtain ⟨start, root, _, index, cursor, ending, token, tail, skipped, parsed, _, entered,
    opened, trace, _, finished, same⟩ := document
  have atStart := skip_canonical_position skipped
  subst start
  subst tokens
  obtain ⟨word, exactWord, first⟩ := opening_source parsed opened
  obtain ⟨rest, exactRest, later⟩ := trace.canonical_words
  have endPosition := skip_canonical_position finished
  have noMore : sourceSuffix input ending.position = [] := by
    rw [← endPosition]
    simp [sourceSuffix]
  have enteredAt := enter_position entered
  rw [← enteredAt, later, noMore] at first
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

/-- Canonical success implies the original input is UTF-8 and the independent
canonical lexer and structural grammar accept its complete source-order tokens. -/
theorem canonical_decode_wire_grammar {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ text tokens value, String.fromUTF8? (inputByteArray input) = some text ∧
      canonicalTokens text.toList = some tokens ∧ JsonProtoSpec.Document tokens value ∧
      DocumentTokens input limits .Canonical document.index tokens := by
  have successful : decode_with capacity input limits .Canonical = ok (.Ok document) := decoded
  obtain ⟨tokens, value, observed, grammar⟩ := document_token_grammar successful
  obtain ⟨words, valid, source⟩ := observed.canonical_words
  refine ⟨String.ofList words.flatten, tokens, value, source_utf8 source, ?_, grammar, observed⟩
  simpa only [String.toList_ofList] using canonical_tokens_of_words valid grammar

/-- On any bounded input accepted by the canonical decoder, all independent
canonical wire derivations yield the same source-order JSON value. -/
theorem canonical_decode_wire_unambiguous {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ value, (∃ text tokens, String.fromUTF8? (inputByteArray input) = some text ∧
      canonicalTokens text.toList = some tokens ∧ JsonProtoSpec.Document tokens value) ∧
      ∀ text tokens other, String.fromUTF8? (inputByteArray input) = some text →
        canonicalTokens text.toList = some tokens → JsonProtoSpec.Document tokens other → other = value := by
  obtain ⟨text, tokens, value, utf8, lexed, grammar, _⟩ := canonical_decode_wire_grammar decoded
  refine ⟨value, ⟨text, tokens, utf8, lexed, grammar⟩, ?_⟩
  intro otherText otherTokens other otherUtf8 otherLexed otherGrammar
  have sameText := Option.some.inj (utf8.symm.trans otherUtf8)
  subst otherText
  have sameTokens := Option.some.inj (lexed.symm.trans otherLexed)
  subst otherTokens
  exact document_unique otherGrammar grammar

/-- Canonical success refines RFC 8259 JSON text on the original bytes. -/
theorem canonical_decode_rfc_text {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ rfc, Rfc.JsonText (inputByteArray input) rfc := by
  obtain ⟨text, tokens, _, utf8, lexed, ⟨work, grammar⟩, _⟩ := canonical_decode_wire_grammar decoded
  obtain ⟨wireTokens, rfcLexed, aligned⟩ := canonicalTokens_refines_rfc lexed
  obtain ⟨rfc, remaining, read, _, empty⟩ := reads_refines_rfc grammar aligned
  cases empty
  exact ⟨rfc, text, wireTokens, utf8, rfcLexed, work, read⟩

end JsonProtoSpec.Runtime
