module

public import JsonProofs.Lemmas.IndexedMeaning
public import JsonProofs.Lemmas.ParserGrammar
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

def ContainerKind.closeByte : ContainerKind → U8
  | .array => 93#u8
  | .object => 125#u8

private theorem closeDelimiter_eq_closeByte {parent : Node} {container : ContainerKind}
    (kind : parent.kind = container.parserKind) :
    closeDelimiter parent.kind = container.closeByte := by
  cases container <;> simp [ContainerKind.parserKind, ContainerKind.closeByte, closeDelimiter, kind]

inductive OpeningToken (input : Slice U8) (node : Node) : Token → Prop where
  | container {container : ContainerKind} (kind : node.kind = container.parserKind) :
      OpeningToken input node container.opener
  | null (meaning : ScalarMeaning input node .null) : OpeningToken input node .null
  | boolean (meaning : ScalarMeaning input node (.boolean value)) : OpeningToken input node (.boolean value)
  | number (meaning : ScalarMeaning input node (.number value)) : OpeningToken input node (.number value)
  | string (meaning : ScalarMeaning input node (.string value)) : OpeningToken input node (.string value)

private theorem OpeningToken.scalar_read {input : Slice U8} {node : Node} {token : Token}
    (opened : OpeningToken input node token) (noObject : node.kind ≠ .Object) (noArray : node.kind ≠ .Array) :
    ∃ value, Reads .value (token :: tail) value tail 1 := by
  cases opened with
  | @container container kind => cases container <;> exact False.elim (by simp_all [ContainerKind.parserKind])
  | null => exact ⟨.null, .null⟩
  | boolean => exact ⟨.boolean _, .boolean⟩
  | number => exact ⟨.number _, .number⟩
  | string => exact ⟨.string _, .string⟩

private theorem OpeningToken.container_kind {input : Slice U8} {node : Node} {token : Token}
    {container : ContainerKind} (opened : OpeningToken input node token)
    (kind : node.kind = container.parserKind) : token = container.opener := by
  cases opened with
  | @container other same =>
    cases container <;> cases other <;> simp_all [ContainerKind.parserKind, ContainerKind.opener]
  | null meaning | boolean meaning | number meaning | string meaning =>
    obtain ⟨noObject, noArray⟩ := meaning.noncontainer
    cases container <;> simp_all [ContainerKind.parserKind]

private theorem opening_token {input : Slice U8} {node : Node} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (read : parse.value input start depth limits mode = ok (.Ok node)) :
    ∃ token, OpeningToken input node token := by
  by_cases object : node.kind = .Object
  · exact ⟨_, .container (container := .object) object⟩
  by_cases array : node.kind = .Array
  · exact ⟨_, .container (container := .array) array⟩
  obtain ⟨value, meaning⟩ := (OpeningOrigin.root read).scalar_meaning object array
  cases meaning with
  | null kind => exact ⟨.null, .null (.null kind)⟩
  | false kind => exact ⟨.boolean false, .boolean (.false kind)⟩
  | true kind => exact ⟨.boolean true, .boolean (.true kind)⟩
  | number kind read => exact ⟨.number _, .number (.number kind read)⟩
  | string kind advance read => exact ⟨.string _, .string (.string kind advance read)⟩

inductive PrefixTokens (input : Slice U8) (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (parent : Node) (position start : Usize) (nameSpan : Span) : List Token → Prop where
  | array (kind : parent.kind = .Array)
      (parsed : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan))) :
      PrefixTokens input limits mode parent position start nameSpan []
  | object (kind : parent.kind = .Object)
      (parsed : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
      (advance : nameSpan.start + 1#usize = ok first) (read : NameScalars input first label) :
      PrefixTokens input limits mode parent position start nameSpan [.string label, .colon]

private theorem prefix_tokens {input : Slice U8} {parent : Node} {position start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {nameSpan : Span} {kind : ContainerKind}
    (isContainer : parent.kind = kind.parserKind)
    (read : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan))) :
    ∃ header, PrefixTokens input limits mode parent position start nameSpan header ∧ MemberPrefix kind header := by
  cases kind with
  | array => exact ⟨[], .array isContainer read, .array⟩
  | object =>
    obtain ⟨whereAt, quoted, _⟩ := child_prefix_name isContainer read
    obtain ⟨_, ⟨body⟩, _⟩ := (string_progress quoted).2.2
    obtain ⟨nb⟩ := body.name_budget
    have advance : nameSpan.start + 1#usize = ok nb.first := whereAt.symm ▸ nb.advance
    exact ⟨_, .object isContainer read advance nb.names, .object nb.chars⟩

/-- The tokens associated with one structural step, with source reads for
the delimiters, names and value openings. Positions are those of the actual
translated step, including its initial whitespace skip. -/
inductive StepTokens {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index next : parse.Index capacity) (cursor following : parse.Cursor) : List Token → Prop where
  | close {container : ContainerKind} (spaces : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent) (kind : parent.kind = container.parserKind)
      (delimiter : parse.byte input position = ok container.closeByte)
      (advance : following.position.val = position.val + 1)
      (frame : MemberFrame index next NO_NODE) (before : cursor.phase ≠ .Next)
      (outside : following.parent = parent.parent) (resume : following.phase = .After)
      (maintained : IndexMembers input next limits.object_members_max.val) :
      StepTokens input limits mode index next cursor following [container.closer]
  | comma (spaces : parse.skip input cursor.position mode = ok (.Ok position))
      (delimiter : parse.byte input position = ok 44#u8) (advance : following.position.val = position.val + 1)
      (unchanged : next = index) (sameParent : following.parent = cursor.parent)
      (before : cursor.phase = .After) (resume : following.phase = .Next) :
      StepTokens input limits mode index next cursor following [.comma]
  | child (spaces : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (named : PrefixTokens input limits mode parent position start nameSpan header)
      (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (opened : OpeningToken input node token) (advance : following.position = node.span.end)
      (before : cursor.phase ≠ .After) (maintained : IndexMembers input next limits.object_members_max.val)
      (frame : MemberFrame index next cursor.parent)
      (entered : parse.enter slot {node with «name» := nameSpan, parent := cursor.parent} cursor.depth = ok following)
      (used : slot.val < next.len.val) (stored : readNode next slot = ok row) (owner : row.parent = cursor.parent)
      (opening : SameOpening node row) (insertion : ChildInsertion input index next mode cursor.parent slot nameSpan)
      (fresh : slot = index.len) (empty : row.first = NO_NODE) :
      StepTokens input limits mode index next cursor following (header ++ [token])

/-- A finite observation of the actual parser steps in source order. -/
inductive TokensFrom {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.Index capacity → parse.Cursor → parse.Index capacity → parse.Cursor → List Token → Prop where
  | stopped : TokensFrom input limits mode index cursor index cursor []
  | continued (running : cursor.parent ≠ NO_NODE)
      (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (emitted : StepTokens input limits mode index next cursor following head)
      (tail : TokensFrom input limits mode next following final finalCursor tokens) :
      TokensFrom input limits mode index cursor final finalCursor (head ++ tokens)

private inductive ParentKinds {capacity : Usize} (index : parse.Index capacity) : Usize → List ContainerKind → Prop where
  | completed : ParentKinds index NO_NODE []
  | opened {container : ContainerKind} (occupied : slot.val < index.len.val) (read : readNode index slot = ok node)
      (kind : node.kind = container.parserKind) (outer : ParentKinds index node.parent ancestors) :
      ParentKinds index slot (container :: ancestors)

private theorem ParentKinds.transport {capacity : Usize} {index next : parse.Index capacity} {edited : Usize}
    (path : ParentKinds index slot kinds) (frame : MemberFrame index next edited) : ParentKinds next slot kinds := by
  induction path with
  | completed => exact .completed
  | opened occupied read kind _ ih =>
    obtain ⟨fr⟩ := frame.read _ _ occupied read
    exact .opened (occupied.trans_le frame.length) fr.read (fr.same_opening.kind.trans kind) (fr.same_parent ▸ ih)

private inductive EnterGrammarOutcome {capacity : Usize} (index : parse.Index capacity)
    (cursor : parse.Cursor) (ancestors : List ContainerKind) (token : Token) : Prop where
  | scalar (path : ParentKinds index cursor.parent ancestors) (phase : cursor.phase = .After)
      (read : ∀ tail, ∃ value, Reads .value (token :: tail) value tail 1)
  | container (kind : ContainerKind) (path : ParentKinds index cursor.parent (kind :: ancestors))
      (phase : cursor.phase = .First) (opener : token = kind.opener)

private theorem enter_parser_grammar {capacity : Usize} {index : parse.Index capacity} {slot depth : Usize}
    {parsed row : Node} {cursor : parse.Cursor}
    (entered : parse.enter slot parsed depth = ok cursor) (occupied : slot.val < index.len.val)
    (read : readNode index slot = ok row) (kind : row.kind = parsed.kind) (owner : row.parent = parsed.parent)
    (outer : ParentKinds index parsed.parent ancestors) (opened : OpeningToken input parsed token) :
    EnterGrammarOutcome index cursor ancestors token := by
  rw [enter_eq_enter_parts] at entered
  cases enter_parts_ok_of_eval entered with
  | container isContainer _ _ _ cursorEq =>
    rw [cursorEq]
    rcases isContainer with parsedKind | parsedKind
    · exact .container .object (.opened occupied read (kind.trans parsedKind) (owner ▸ outer)) rfl
        (opened.container_kind (container := .object) parsedKind)
    · exact .container .array (.opened occupied read (kind.trans parsedKind) (owner ▸ outer)) rfl
        (opened.container_kind (container := .array) parsedKind)
  | scalar notObj notArr cursorEq =>
    rw [cursorEq]
    exact .scalar outer rfl (fun _ => opened.scalar_read notObj notArr)

private theorem ParserSteps.tokens_complete {capacity : Usize} {input : Slice U8}
    {index ending : parse.Index capacity} {cursor finalCursor : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (trace : ParserSteps input limits mode index cursor count ending finalCursor)
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (path : ParentKinds index cursor.parent kinds)
    (finished : finalCursor.parent = NO_NODE) :
    ∃ tokens, TokensFrom input limits mode index cursor ending finalCursor tokens ∧
      GrammarTail cursor.phase kinds tokens := by
  induction trace generalizing kinds with
  | @stopped index cursor =>
    generalize currentEq : cursor.parent = current at path
    cases path with
    | completed => exact ⟨[], .stopped, rfl⟩
    | opened occupied _ _ _ => exact ((slot_not_sentinel_of_lt occupied) (currentEq.symm.trans finished)).elim
  | @continued index cursor next following count ending finalCursor running stepped trace ih =>
    generalize currentEq : cursor.parent = current at path
    cases path with
    | completed => exact (running currentEq).elim
    | @opened slot node ancestors container used found kind outer =>
      have occupied : cursor.parent.val < index.len.val := currentEq ▸ used
      have loaded : readNode index cursor.parent = ok node := currentEq ▸ found
      have path := ParentKinds.opened occupied loaded kind outer
      cases step_ok_of_eval stepped with
      | close position parent token spaces parentRead byteRead isClose closed =>
        have sameParent := ok_injective (loaded.symm.trans parentRead)
        subst sameParent
        have read := (isClose.trans (closeDelimiter_eq_closeByte kind)) ▸ byteRead
        have cr := close_refines before valid running loaded closed
        obtain ⟨tokens, observed, grammar⟩ :=
          ih cr.members cr.cursor_valid (cr.parent_eq ▸ outer.transport cr.frame) finished
        rw [cr.phase_eq] at grammar
        exact ⟨container.closer :: tokens, .continued running stepped
          (.close spaces loaded kind read (close_progress closed).2 cr.frame cr.not_next
            cr.parent_eq cr.phase_eq cr.members)
          observed, grammar.close cr.not_next⟩
      | child position _ _ spaces _ _ _ phaseOk added =>
        have phase : cursor.phase ≠ .After := by
          rcases phaseOk with hp | hp <;> simp [hp]
        obtain ⟨cr⟩ := child_refines before occupied valid added
        have parentEq := ok_injective (loaded.symm.trans cr.parent_read)
        have kind' : cr.parent.kind = container.parserKind := parentEq ▸ kind
        obtain ⟨header, names, named⟩ := prefix_tokens kind' cr.prefix_read
        obtain ⟨token, opened⟩ := opening_token cr.value_read
        have advanced := enter_position
          (node := {cr.parsed with «name» := cr.memberName, parent := cursor.parent}) cr.entered
        have observed := StepTokens.child spaces loaded (parentEq ▸ names) cr.value_read opened
          advanced phase cr.members cr.frame cr.entered cr.slot_occupied cr.row_read cr.row_parent
          cr.same_opening cr.insertion cr.slot_eq cr.row_first
        have sameOpening : OpeningToken input {cr.parsed with «name» := cr.memberName, parent := cursor.parent} token := by
          cases opened with
          | container kind => exact .container kind
          | null meaning => cases meaning; exact .null (.null ‹_›)
          | boolean meaning => cases meaning <;> first | exact .boolean (.true ‹_›) | exact .boolean (.false ‹_›)
          | number meaning => cases meaning; exact .number (.number ‹_› ‹_›)
          | string meaning => cases meaning; exact .string (.string ‹_› ‹_› ‹_›)
        cases enter_parser_grammar cr.entered cr.slot_occupied cr.row_read cr.same_opening.kind
          cr.row_parent (path.transport cr.frame) sameOpening with
        | scalar newPath resume scalar =>
          obtain ⟨tokens, emitted, grammar⟩ := ih cr.members cr.cursor_valid newPath finished
          rw [resume] at grammar
          obtain ⟨_, read⟩ := scalar tokens
          exact ⟨header ++ (token :: tokens), by
            simpa [List.append_assoc] using TokensFrom.continued running stepped observed emitted,
            grammar.child phase named read⟩
        | container child newPath resume opener =>
          obtain ⟨tokens, emitted, grammar⟩ := ih cr.members cr.cursor_valid newPath finished
          rw [resume] at grammar
          obtain ⟨rest, complete, remaining⟩ := grammar
          obtain ⟨_, _, read⟩ := complete.open_value
          rw [← opener] at read
          exact ⟨header ++ (token :: tokens), by
            simpa [List.append_assoc] using TokensFrom.continued running stepped observed emitted,
            remaining.child phase named read⟩
      | comma position nextPos _ spaces _ byteRead _ isAfter _ advVal followingEq unchanged =>
        subst unchanged
        subst followingEq
        obtain ⟨tokens, emitted, grammar⟩ := ih before valid path finished
        exact ⟨.comma :: tokens, .continued running stepped
          (.comma spaces byteRead advVal rfl rfl isAfter rfl) emitted,
          by simpa [isAfter] using grammar.comma⟩

private theorem finish_skip {capacity : Usize} {index final : parse.Index capacity}
    {input : Slice U8} {position : Usize} {mode : Spelling}
    (finished : parse.finish input index position mode = ok (.Ok final)) :
    parse.skip input position mode = ok (.Ok (Slice.len input)) :=
  ((finish_ok_iff input index final position mode).mp finished).2

/-- A source-order token observation for a complete translated document.
The root starts after the initial skip and the final skip reaches the exact
end of the input. Intermediate token groups record their source positions. -/
structure DocumentTokens {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (final : parse.Index capacity) (tokens : List Token) where
  start : Usize
  node : Node
  slot : Usize
  index : parse.Index capacity
  cursor : parse.Cursor
  finalCursor : parse.Cursor
  token : Token
  rest : List Token
  initial : parse.skip input 0#usize mode = ok (.Ok start)
  parsed : parse.value input start 0#usize limits mode = ok (.Ok node)
  pushed : parse.Index.push (emptyIndex capacity) node = ok (.Ok slot, index)
  entered : parse.enter 0#usize node 0#usize = ok cursor
  opened : OpeningToken input node token
  observed : TokensFrom input limits mode index cursor final finalCursor rest
  completed : finalCursor.parent = NO_NODE
  trailing : parse.skip input finalCursor.position mode = ok (.Ok (Slice.len input))
  tokens_eq : tokens = token :: rest

/-- Every successful translated decode yields a complete derivation in the
independent JSON token grammar for the tokens observed in that execution. -/
theorem document_token_grammar {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    ∃ tokens value, Nonempty (DocumentTokens input limits mode document.index tokens) ∧ JsonProtoSpec.Document tokens value := by
  obtain ⟨rootSt⟩ := decode_initial_stages (document_parse_result decoded).2.2
  obtain ⟨before, valid, _⟩ := initialized_parser rootSt.parsed rootSt.pushed rootSt.entered
  obtain ⟨tr⟩ := decode_loop_trace input limits mode rootSt.index rootSt.cursor
    (.Ok document.index) rootSt.trace
  cases tr.stop with
  | finished completed final =>
    have pr := push_reads rootSt.pushed
    have slotEq : rootSt.slot = 0#usize := pr.slot_eq
    have pushed0 : parse.Index.push (emptyIndex capacity) rootSt.root = ok (.Ok 0#usize, rootSt.index) :=
      slotEq ▸ rootSt.pushed
    have rootParent : rootSt.root.parent = NO_NODE := (value_empty_member_links rootSt.parsed).parent
    obtain ⟨token, opened⟩ := opening_token rootSt.parsed
    have room : rootSt.index.len.val = 1 := by simpa [emptyIndex] using pr.len_val
    have used : (0#usize).val < rootSt.index.len.val := by change 0 < rootSt.index.len.val; omega
    have stored : readNode rootSt.index 0#usize = ok rootSt.root := slotEq ▸ pr.read_new
    have record (rest : List Token) (observed : TokensFrom input limits mode rootSt.index rootSt.cursor tr.ending tr.finalCursor rest) :
        DocumentTokens input limits mode document.index (token :: rest) :=
      { start := rootSt.start
        node := rootSt.root
        slot := 0#usize
        index := rootSt.index
        cursor := rootSt.cursor
        finalCursor := tr.finalCursor
        token := token
        rest := rest
        initial := rootSt.skipped
        parsed := rootSt.parsed
        pushed := pushed0
        entered := rootSt.entered
        opened := opened
        observed := Eq.mp (congrArg
          (fun idx => TokensFrom input limits mode rootSt.index rootSt.cursor idx tr.finalCursor rest)
          (finish_preserves_index final).symm) observed
        completed := completed
        trailing := finish_skip final
        tokens_eq := rfl }
    cases enter_parser_grammar rootSt.entered used stored rfl rfl
      (rootParent.symm ▸ ParentKinds.completed) opened with
    | scalar path _ scalar =>
      obtain ⟨tokens, observed, grammar⟩ := tr.steps.tokens_complete before valid path completed
      change tokens = [] at grammar
      subst tokens
      obtain ⟨value, read⟩ := scalar []
      have doc : JsonProtoSpec.Document [token] value := ⟨1, read⟩
      exact ⟨[token], value, ⟨record [] observed⟩, doc⟩
    | container kind path phase opener =>
      obtain ⟨tokens, observed, grammar⟩ := tr.steps.tokens_complete before valid path completed
      rw [phase] at grammar
      obtain ⟨rest, body, trailing⟩ := grammar
      change rest = [] at trailing
      subst rest
      obtain ⟨value, work, read⟩ := body.open_value
      have doc : JsonProtoSpec.Document (token :: tokens) value := ⟨work, opener.symm ▸ read⟩
      exact ⟨token :: tokens, value, ⟨record tokens observed⟩, doc⟩
  | refused _ _ _ _ eqErr => cases eqErr

end JsonProtoSpec.Runtime
