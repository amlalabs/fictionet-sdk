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
    obtain ⟨_, _, _, body, _⟩ := string_progress quoted
    obtain ⟨first, label, advance, decoded, _⟩ := body.name_budget
    have advance : nameSpan.start + 1#usize = ok first := whereAt.symm ▸ advance
    exact ⟨_, .object isContainer read advance decoded, .object label⟩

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
    obtain ⟨_, changed, _, parent, _, _, same⟩ := frame.read _ _ occupied read
    exact .opened (occupied.trans_le frame.length) changed (same.kind.trans kind) (parent ▸ ih)

private theorem enter_parser_grammar {capacity : Usize} {index : parse.Index capacity} {slot depth : Usize}
    {parsed row : Node} {cursor : parse.Cursor}
    (entered : parse.enter slot parsed depth = ok cursor) (occupied : slot.val < index.len.val)
    (read : readNode index slot = ok row) (kind : row.kind = parsed.kind) (owner : row.parent = parsed.parent)
    (outer : ParentKinds index parsed.parent ancestors) (opened : OpeningToken input parsed token) :
    (ParentKinds index cursor.parent ancestors ∧ cursor.phase = .After ∧
      ∀ tail, ∃ value, Reads .value (token :: tail) value tail 1) ∨
    (∃ container, ParentKinds index cursor.parent (container :: ancestors) ∧ cursor.phase = .First ∧
      token = container.opener) := by
  unfold parse.enter parse.enter_parts at entered
  cases parsedKind : parsed.kind <;> simp only [parsedKind] at entered
  case Object | Array =>
    obtain ⟨_, _, cursorEq⟩ := (bind_returns _ _ _).mp entered
    rw [← ok_injective cursorEq]
    first
    | exact .inr ⟨.object, .opened occupied read (kind.trans parsedKind) (owner ▸ outer), rfl,
        opened.container_kind (container := .object) parsedKind⟩
    | exact .inr ⟨.array, .opened occupied read (kind.trans parsedKind) (owner ▸ outer), rfl,
        opened.container_kind (container := .array) parsedKind⟩
  all_goals
    rw [← ok_injective entered]
    exact .inl ⟨outer, rfl, fun _ => opened.scalar_read (by simp [parsedKind]) (by simp [parsedKind])⟩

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
      have action := stepped
      unfold parse.Index.step at action
      obtain ⟨skipped, spaces, action⟩ := (bind_returns _ _ _).mp action
      cases skipped with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at action
      | Ok position =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at action
        have loadedArray : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok node := loaded
        rw [loadedArray, bind_ok] at action
        obtain ⟨delimiter, dispatched, action⟩ := (bind_returns _ _ _).mp action
        have delimiterEq : delimiter = container.closeByte := by
          cases container <;>
            simp only [ContainerKind.parserKind] at kind <;>
            rw [kind] at dispatched <;>
            exact (ok_injective dispatched).symm
        obtain ⟨byte, read, action⟩ := (bind_returns _ _ _).mp action
        split at action
        · rename_i closes
          have read := (closes.trans delimiterEq) ▸ read
          obtain ⟨maintained, validNext, _, frame, phase, owner, resume⟩ :=
            close_refines before valid running loaded action
          obtain ⟨tokens, observed, grammar⟩ := ih maintained validNext (owner ▸ outer.transport frame) finished
          rw [resume] at grammar
          exact ⟨container.closer :: tokens, .continued running stepped
            (.close spaces loaded kind read (close_progress action).2 frame phase owner resume maintained)
            observed, grammar.close phase⟩
        · have childCase (phase : cursor.phase ≠ .After)
              (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
              ∃ tokens, TokensFrom input limits mode index cursor ending finalCursor tokens ∧
                GrammarTail cursor.phase (container :: ancestors) tokens := by
            obtain ⟨maintained, validNext, _, frame, parent, start, nameSpan, parsed, slot, row, parentRead,
              readPrefix, readValue, entered, used, stored, owner, opening, insertion, fresh, empty⟩ :=
                child_refines before occupied valid added
            have parentEq := ok_injective (loaded.symm.trans parentRead)
            subst parent
            obtain ⟨header, names, named⟩ := prefix_tokens kind readPrefix
            obtain ⟨token, opened⟩ := opening_token readValue
            have advanced := enter_position (node := {parsed with «name» := nameSpan, parent := cursor.parent}) entered
            have observed := StepTokens.child spaces loaded names readValue opened advanced phase maintained frame
              entered used stored owner opening insertion fresh empty
            have sameOpening : OpeningToken input {parsed with «name» := nameSpan, parent := cursor.parent} token := by
              cases opened with
              | container kind => exact .container kind
              | null meaning => cases meaning; exact .null (.null ‹_›)
              | boolean meaning => cases meaning <;> first | exact .boolean (.true ‹_›) | exact .boolean (.false ‹_›)
              | number meaning => cases meaning; exact .number (.number ‹_› ‹_›)
              | string meaning => cases meaning; exact .string (.string ‹_› ‹_› ‹_›)
            rcases enter_parser_grammar entered used stored opening.kind owner (path.transport frame) sameOpening with
              ⟨newPath, resume, scalar⟩ | ⟨child, newPath, resume, opener⟩
            · obtain ⟨tokens, emitted, grammar⟩ := ih maintained validNext newPath finished
              rw [resume] at grammar
              obtain ⟨_, read⟩ := scalar tokens
              exact ⟨header ++ (token :: tokens), by
                simpa [List.append_assoc] using TokensFrom.continued running stepped observed emitted,
                grammar.child phase named read⟩
            · obtain ⟨tokens, emitted, grammar⟩ := ih maintained validNext newPath finished
              rw [resume] at grammar
              obtain ⟨rest, complete, remaining⟩ := grammar
              obtain ⟨_, _, read⟩ := complete.open_value
              rw [← opener] at read
              exact ⟨header ++ (token :: tokens), by
                simpa [List.append_assoc] using TokensFrom.continued running stepped observed emitted,
                remaining.child phase named read⟩
          cases phase : cursor.phase <;> rw [phase] at action
          · simpa only [phase] using childCase (by simp [phase]) action
          · simpa only [phase] using childCase (by simp [phase]) action
          · dsimp only at action
            by_cases comma : byte = 44#u8
            · subst byte
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at action
              obtain ⟨offset, advance, returned⟩ := (bind_returns _ _ _).mp action
              have sameIndex : index = next := congrArg Prod.snd (ok_injective returned)
              have sameCursor := core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective returned))
              subst next
              subst following
              obtain ⟨tokens, emitted, grammar⟩ := ih before valid path finished
              exact ⟨.comma :: tokens, .continued running stepped
                (.comma spaces read (advance_value advance) rfl rfl phase rfl) emitted,
                grammar.comma⟩
            · rw [ite_eq_left (bne_iff_ne.mpr comma)] at action
              cases congrArg Prod.fst (ok_injective action)

private theorem finish_skip {capacity : Usize} {index final : parse.Index capacity}
    {input : Slice U8} {position : Usize} {mode : Spelling}
    (finished : parse.finish input index position mode = ok (.Ok final)) :
    parse.skip input position mode = ok (.Ok (Slice.len input)) := by
  unfold parse.finish at finished
  obtain ⟨skipped, read, returned⟩ := (bind_returns _ _ _).mp finished
  cases skipped with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at returned
  | Ok ending =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at returned
    split at returned
    · rename_i same
      exact same ▸ read
    · cases ok_injective returned

/-- A source-order token observation for a complete translated document.
The root starts after the initial skip and the final skip reaches the exact
end of the input. Intermediate token groups record their source positions. -/
def DocumentTokens {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (final : parse.Index capacity) (tokens : List Token) : Prop :=
  ∃ (start : Usize) (node : Node) (slot : Usize) (index : parse.Index capacity)
      (cursor finalCursor : parse.Cursor) (token : Token) (rest : List Token),
    parse.skip input 0#usize mode = ok (.Ok start) ∧
    parse.value input start 0#usize limits mode = ok (.Ok node) ∧
    parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ node = ok (.Ok slot, index) ∧
    parse.enter 0#usize node 0#usize = ok cursor ∧ OpeningToken input node token ∧
    TokensFrom input limits mode index cursor final finalCursor rest ∧ finalCursor.parent = NO_NODE ∧
    parse.skip input finalCursor.position mode = ok (.Ok (Slice.len input)) ∧ tokens = token :: rest

/-- Every successful translated decode yields a complete derivation in the
independent JSON token grammar for the tokens observed in that execution. -/
theorem document_token_grammar {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    ∃ tokens value, DocumentTokens input limits mode document.index tokens ∧ JsonProtoSpec.Document tokens value := by
  obtain ⟨start, root, slot, index, cursor, initial, parsed, pushed, entered, loop⟩ :=
    decode_initial_stages (document_parse_result decoded).2.2
  obtain ⟨before, valid, within⟩ := initialized_parser parsed pushed entered
  obtain ⟨_, ending, finalCursor, trace, finished⟩ :=
    decode_loop_trace input limits mode index cursor (.Ok document.index) within loop
  rcases finished with ⟨completed, final⟩ | ⟨_, _, _, _, refused⟩
  · obtain ⟨slotEq, room, _, stored, _⟩ := push_reads pushed
    change slot = 0#usize at slotEq
    subst slot
    have rootParent : root.parent = NO_NODE := (value_empty_member_links parsed).2.2.2.2
    obtain ⟨token, opened⟩ := opening_token parsed
    have used : (0#usize).val < index.len.val := by scalar_tac
    have record (rest : List Token) (observed : TokensFrom input limits mode index cursor ending finalCursor rest) :
        DocumentTokens input limits mode document.index (token :: rest) :=
      ⟨start, root, 0#usize, index, cursor, finalCursor, token, rest, initial, parsed, pushed, entered,
        opened, finish_preserves_index final ▸ observed, completed, finish_skip final, rfl⟩
    rcases enter_parser_grammar entered used stored rfl rfl
      (rootParent.symm ▸ ParentKinds.completed) opened with
      ⟨path, _, scalar⟩ | ⟨kind, path, phase, opener⟩
    · obtain ⟨tokens, observed, grammar⟩ := trace.tokens_complete before valid path completed
      change tokens = [] at grammar
      subst tokens
      obtain ⟨value, read⟩ := scalar []
      exact ⟨[token], value, record [] observed, 1, read⟩
    · obtain ⟨tokens, observed, grammar⟩ := trace.tokens_complete before valid path completed
      rw [phase] at grammar
      obtain ⟨rest, body, trailing⟩ := grammar
      change rest = [] at trailing
      subst rest
      obtain ⟨value, work, read⟩ := body.open_value
      exact ⟨token :: tokens, value, record tokens observed, work, opener.symm ▸ read⟩
  · cases refused

end JsonProtoSpec.Runtime
