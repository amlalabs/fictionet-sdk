module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.IndexedGrammarTail
public import JsonProofs.Lemmas.ParserStepReadiness
public import JsonProofs.Lemmas.ParserValueReadiness
import all JsonProofs.Lemmas.LexedSource
import all JsonProofs.Lemmas.IndexMembers

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

theorem child_prefix_replay_ready {input : Slice U8} {cursor : parse.Cursor} {parent : Node}
    {limits : fictionet_proto_json.Limits} {canonical : Bool} {kind : ContainerKind}
    {label source : List Char} {token : Token} {tokens : List Token} {valueKind : Kind}
    (lexed : LexedSource canonical source (childHeader kind label ++ token :: tokens))
    (wire : sourceSuffix input cursor.position = wireBytes source)
    (container : parent.kind = kind.parserKind)
    (hasKind : tokenValueKind token = some valueKind) (fits : tokenValueFits limits cursor.depth token)
    (keyFits : kind = .object → tokenValueFits limits cursor.depth (.string label))
    (room : kind = .object → parent.members.val < limits.object_members_max.val) :
    ∃ position byte start nameSpan node tail,
      parse.skip input cursor.position (if canonical then .Canonical else .Alternate) = ok (.Ok position) ∧
      parse.byte input position = ok byte ∧ byte ≠ kind.closeByte ∧
      parse.child_prefix input parent position limits (if canonical then .Canonical else .Alternate) =
        ok (.Ok (start, nameSpan)) ∧
      parse.value input start cursor.depth limits (if canonical then .Canonical else .Alternate) =
        ok (.Ok node) ∧
      node.kind = valueKind ∧ sourceSuffix input node.span.end = wireBytes tail ∧
      LexedSource canonical tail tokens ∧
      (kind = .object → ∃ first, nameSpan.start + 1#usize = ok first ∧ NameScalars input first label) := by
  cases kind with
  | array =>
    change LexedSource canonical source (token :: tokens) at lexed
    obtain ⟨position, _, tail, byte, skipped, valueWire, dispatch, valuePrefix, rest, closes⟩ :=
      lexed_next_ready lexed wire
    have starts : byte ≠ ContainerKind.closeByte .array := by
      intro equal
      have tokenCloses := closes .array equal
      rw [tokenCloses] at hasKind
      cases hasKind
    obtain ⟨node, parsed, typed, remaining⟩ := parse_value_prefix_ready valuePrefix hasKind fits valueWire
    exact ⟨position, byte, position, parse.NO_NAME, node, tail, skipped, dispatch, starts,
      array_prefix_ready container, parsed, typed, remaining, rest, fun equal => by cases equal⟩
  | object =>
    change LexedSource canonical source (.string label :: .colon :: token :: tokens) at lexed
    obtain ⟨position, _, _, byte, skipped, nameWire, dispatch, namePrefix, afterName, closes⟩ :=
      lexed_next_ready lexed wire
    have starts : byte ≠ ContainerKind.closeByte .object := by
      intro equal
      have tokenCloses := closes .object equal
      cases tokenCloses
    cases namePrefix with
    | fixed literal => cases literal
    | string read =>
      obtain ⟨quoted, first, quotedName, advancedName, names, separatorWire⟩ :=
        parse_string_prefix_ready (limits := limits) read (keyFits rfl) nameWire
      obtain ⟨separator, _, _, _, beforeColon, colonWire, _, colonPrefix, afterSeparator, _⟩ :=
        lexed_next_ready afterName separatorWire
      obtain ⟨colon, afterColon, advanced, afterColonWire⟩ :=
        delimiter_ready colonPrefix .colon (byte := 58#u8) rfl colonWire
      obtain ⟨start, _, tail, _, beforeValue, valueWire, _, valuePrefix, rest, _⟩ :=
        lexed_next_ready afterSeparator afterColonWire
      obtain ⟨node, parsed, typed, remaining⟩ := parse_value_prefix_ready valuePrefix hasKind fits valueWire
      exact ⟨position, byte, start, ⟨position, quoted⟩, node, tail, skipped, dispatch, starts,
        object_prefix_ready container (room rfl) quotedName beforeColon colon advanced beforeValue,
        parsed, typed, remaining, rest, fun _ => ⟨first, advancedName, names⟩⟩

private theorem replay_child_list_kind {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {owner : Usize} {parent : Node} {kind : ContainerKind}
    {children : List ChildEntry} (linked : ChildList input index owner kind children)
    (read : readNode index owner = ok parent) : parent.kind = kind.parserKind := by
  cases linked with
  | array found typed _ _ | object found typed _ _ =>
    exact ok_injective (found.symm.trans read) ▸ typed

theorem replay_insert_child {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {cursor : parse.Cursor} {parent : Node} {limits : fictionet_proto_json.Limits} {canonical : Bool}
    {kind : ContainerKind} {previous : List ChildEntry} {label source : List Char}
    {token : Token} {tokens : List Token} {valueKind : Kind}
    (known : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (occupied : cursor.parent.val < index.len.val)
    (parentRead : readNode index cursor.parent = ok parent) (container : parent.kind = kind.parserKind)
    (prior : ChildList input index cursor.parent kind previous) (room : index.len.val < capacity.val)
    (phase : cursor.phase ≠ .After)
    (lexed : LexedSource canonical source (childHeader kind label ++ token :: tokens))
    (wire : sourceSuffix input cursor.position = wireBytes source)
    (hasKind : tokenValueKind token = some valueKind) (fits : tokenValueFits limits cursor.depth token)
    (nameAllowed : kind = .object → tokenValueFits limits cursor.depth (.string label) ∧
      previous.length < limits.object_members_max.val ∧ label ∉ previous.map Prod.snd ∧
      (canonical = true → ∀ old ∈ previous.map Prod.snd, NameBefore old label)) :
    ∃ (next : parse.Index capacity) (following : parse.Cursor) (node : Node) (nameSpan : Span)
      (row : Node) (storedChildren : List ChildEntry) (storedLabel tail : List Char),
      parse.Index.step index input cursor limits (if canonical then .Canonical else .Alternate) =
        ok (.Ok following, next) ∧ next.len.val = index.len.val + 1 ∧
      IndexMembers input next limits.object_members_max.val ∧ CursorValid next limits.depth_max following ∧
      MemberFrame index next cursor.parent ∧ readNode next index.len = ok row ∧
      index.len.val < next.len.val ∧ row.parent = cursor.parent ∧ row.kind = valueKind ∧
      row.first = NO_NODE ∧ node.kind = valueKind ∧
      parse.enter index.len {node with «name» := nameSpan, parent := cursor.parent} cursor.depth =
        ok following ∧ sourceSuffix input following.position = wireBytes tail ∧ LexedSource canonical tail tokens ∧
      ChildList input next cursor.parent kind storedChildren ∧
      ChildOrder (if canonical then .Canonical else .Alternate) kind
        (previous ++ [(index.len, storedLabel)]) storedChildren ∧
      (kind = .object → storedLabel = label) := by
  have objectKind : parent.kind = .Object ↔ kind = .object := by
    cases kind <;> simp_all [ContainerKind.parserKind]
  have objectList : ∀ members, ObjectMembers input index cursor.parent parent members →
      kind = .object → previous = members := by
    intro members object isObject
    subst kind
    exact prior.unique (.object parentRead container object.chain object.owned)
  have memberRoom : kind = .object → parent.members.val < limits.object_members_max.val := by
    intro isObject
    have parentObject := objectKind.mpr isObject
    have facts := (known.2 cursor.parent parent occupied parentRead).2.2
    simp only [ContainerMembers, parentObject] at facts
    obtain ⟨members, object, _⟩ := facts
    rw [object.count, ← objectList members object isObject]
    exact (nameAllowed isObject).2.1
  obtain ⟨position, byte, start, nameSpan, node, tail, skipped, dispatch, starts, identified,
    parsed, typed, remaining, rest, nameRead⟩ :=
    child_prefix_replay_ready lexed wire container hasKind fits (fun h => (nameAllowed h).1) memberRoom
  obtain ⟨following, next, child, size, entered⟩ :=
    child_ready known valid occupied room parentRead identified parsed (by
      intro parentObject members object
      have isObject := objectKind.mp parentObject
      obtain ⟨first, advanced, decoded⟩ := nameRead isObject
      obtain ⟨_, _, absent, ordered⟩ := nameAllowed isObject
      rw [objectList members object isObject] at absent ordered
      refine ⟨first, label, advanced, decoded, ?_, ?_⟩
      · intro entry listed equal
        exact absent (equal ▸ List.mem_map_of_mem listed)
      · intro mode entry listed
        have canonicalMode : canonical = true := by cases canonical <;> simp_all
        exact ordered canonicalMode entry.2 (List.mem_map_of_mem listed))
  have stepped := step_child_ready skipped parentRead container dispatch starts phase child
  obtain ⟨updated, validNext, _, frame, actualParent, actualStart, actualName, actualNode, slot, row,
    foundParent, foundPrefix, foundNode, _, used, foundRow, owner, opening, inserted, slotEq, empty⟩ :=
    child_refines known occupied valid child
  have parentEq := ok_injective (foundParent.symm.trans parentRead)
  subst actualParent
  have pairEq := core.result.Result.Ok.inj (ok_injective (foundPrefix.symm.trans identified))
  have nameEq : actualName = nameSpan := congrArg Prod.snd pairEq
  have startEq : actualStart = start := congrArg Prod.fst pairEq
  subst actualName
  subst actualStart
  have nodeEq := core.result.Result.Ok.inj (ok_injective (foundNode.symm.trans parsed))
  subst actualNode
  subst slot
  obtain ⟨actualKind, storedLabel, oldChildren, storedChildren, oldList, newList, order, _, storedName⟩ :=
    inserted.lists known updated occupied (occupied.trans_le frame.length)
  have kindEq : actualKind = kind := by
    have same := (replay_child_list_kind oldList parentRead).symm.trans container
    cases actualKind <;> cases kind <;> simp_all [ContainerKind.parserKind]
  subst actualKind
  have previousEq := oldList.unique prior
  subst oldChildren
  refine ⟨next, following, node, nameSpan, row, storedChildren, storedLabel, tail, stepped, size, updated,
    validNext, frame, foundRow, used, owner, opening.kind.trans typed, empty, typed, entered,
    ?_, rest, newList, order, ?_⟩
  · rw [enter_position entered]
    exact remaining
  · intro isObject
    obtain ⟨oldFirst, oldAdvance, oldName⟩ := storedName isObject
    obtain ⟨first, advance, decoded⟩ := nameRead isObject
    have sameFirst := ok_injective (oldAdvance.symm.trans advance)
    exact oldName.unique (sameFirst.symm ▸ decoded)

end JsonProtoSpec.Runtime
