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

/-- Replay witness for reading a child's prefix and value opener from a lexed suffix. -/
structure ChildPrefixReplayReady (input : Slice U8) (cursor : parse.Cursor) (parent : Node)
    (limits : fictionet_proto_json.Limits) (canonical : Bool) (kind : ContainerKind)
    (label : List Char) (tokens : List Token) (valueKind : Kind) where
  position : Usize
  byte : U8
  start : Usize
  nameSpan : Span
  node : Node
  tail : List Char
  skipped : parse.skip input cursor.position (if canonical then .Canonical else .Alternate) = ok (.Ok position)
  read_byte : parse.byte input position = ok byte
  not_close : byte ≠ kind.closeByte
  prefix_read : parse.child_prefix input parent position limits (if canonical then .Canonical else .Alternate) =
    ok (.Ok (start, nameSpan))
  parsed : parse.value input start cursor.depth limits (if canonical then .Canonical else .Alternate) =
    ok (.Ok node)
  node_kind : node.kind = valueKind
  remaining : sourceSuffix input node.span.end = wireBytes tail
  rest : LexedSource canonical tail tokens
  object_name : kind = .object → ∃ first, nameSpan.start + 1#usize = ok first ∧ NameScalars input first label

theorem child_prefix_replay_ready {input : Slice U8} {cursor : parse.Cursor} {parent : Node}
    {limits : fictionet_proto_json.Limits} {canonical : Bool} {kind : ContainerKind}
    {label source : List Char} {token : Token} {tokens : List Token} {valueKind : Kind}
    (lexed : LexedSource canonical source (childHeader kind label ++ token :: tokens))
    (wire : sourceSuffix input cursor.position = wireBytes source)
    (container : parent.kind = kind.parserKind)
    (hasKind : tokenValueKind token = some valueKind) (fits : tokenValueFits limits cursor.depth token)
    (keyFits : kind = .object → tokenValueFits limits cursor.depth (.string label))
    (room : kind = .object → parent.members.val < limits.object_members_max.val) :
    Nonempty (ChildPrefixReplayReady input cursor parent limits canonical kind label tokens valueKind) := by
  cases kind with
  | array =>
    change LexedSource canonical source (token :: tokens) at lexed
    obtain ⟨nxt⟩ := lexed_next_ready lexed wire
    have starts : nxt.byte ≠ ContainerKind.closeByte .array := by
      intro equal
      have tokenCloses := nxt.close_dispatch .array equal
      rw [tokenCloses] at hasKind
      cases hasKind
    obtain ⟨node, parsed, typed, remaining⟩ := parse_value_prefix_ready nxt.head hasKind fits nxt.wire
    exact ⟨{
      position := nxt.position
      byte := nxt.byte
      start := nxt.position
      nameSpan := parse.NO_NAME
      node := node
      tail := nxt.tail
      skipped := nxt.skipped
      read_byte := nxt.read_byte
      not_close := starts
      prefix_read := array_prefix_ready container
      parsed := parsed
      node_kind := typed
      remaining := remaining
      rest := nxt.rest
      object_name := fun equal => by cases equal
    }⟩
  | object =>
    change LexedSource canonical source (.string label :: .colon :: token :: tokens) at lexed
    obtain ⟨nameNxt⟩ := lexed_next_ready lexed wire
    have starts : nameNxt.byte ≠ ContainerKind.closeByte .object := by
      intro equal
      have tokenCloses := nameNxt.close_dispatch .object equal
      cases tokenCloses
    have hHead := nameNxt.head
    have hWire := nameNxt.wire
    generalize nameNxt.body = nameBody at hHead hWire
    cases hHead with
    | fixed literal => cases literal
    | string read =>
      obtain ⟨sp⟩ := parse_string_prefix_ready (limits := limits) read (keyFits rfl) hWire
      obtain ⟨colNxt⟩ := lexed_next_ready nameNxt.rest sp.remaining
      obtain ⟨colon, afterColon, advanced, afterColonWire⟩ :=
        delimiter_ready colNxt.head .colon (byte := 58#u8) rfl colNxt.wire
      obtain ⟨valNxt⟩ := lexed_next_ready colNxt.rest afterColonWire
      obtain ⟨node, parsed, typed, remaining⟩ := parse_value_prefix_ready valNxt.head hasKind fits valNxt.wire
      exact ⟨{
        position := nameNxt.position
        byte := nameNxt.byte
        start := valNxt.position
        nameSpan := Span.mk nameNxt.position sp.ending
        node := node
        tail := valNxt.tail
        skipped := nameNxt.skipped
        read_byte := nameNxt.read_byte
        not_close := starts
        prefix_read := object_prefix_ready container (room rfl) sp.parsed colNxt.skipped
          colon advanced valNxt.skipped
        parsed := parsed
        node_kind := typed
        remaining := remaining
        rest := valNxt.rest
        object_name := fun _ => ⟨sp.first, sp.advance, sp.names⟩
      }⟩

private theorem replay_child_list_kind {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {owner : Usize} {parent : Node} {kind : ContainerKind}
    {children : List ChildEntry} (linked : ChildList input index owner kind children)
    (read : readNode index owner = ok parent) : parent.kind = kind.parserKind := by
  cases linked with
  | array found typed _ _ | object found typed _ _ =>
    exact ok_injective (found.symm.trans read) ▸ typed

/-- Result of inserting one child during parser replay. -/
structure ReplayInsertChild {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (cursor : parse.Cursor) (limits : fictionet_proto_json.Limits) (canonical : Bool)
    (kind : ContainerKind) (previous : List ChildEntry) (label : List Char)
    (tokens : List Token) (valueKind : Kind) where
  next : parse.Index capacity
  following : parse.Cursor
  node : Node
  nameSpan : Span
  row : Node
  storedChildren : List ChildEntry
  storedLabel : List Char
  tail : List Char
  stepped : parse.Index.step index input cursor limits (if canonical then .Canonical else .Alternate) =
    ok (.Ok following, next)
  len_val : next.len.val = index.len.val + 1
  members : IndexMembers input next limits.object_members_max.val
  cursor_valid : CursorValid next limits.depth_max following
  frame : MemberFrame index next cursor.parent
  row_read : readNode next index.len = ok row
  slot_occupied : index.len.val < next.len.val
  row_parent : row.parent = cursor.parent
  row_kind : row.kind = valueKind
  row_first : row.first = NO_NODE
  node_kind : node.kind = valueKind
  entered : parse.enter index.len {node with «name» := nameSpan, parent := cursor.parent} cursor.depth =
    ok following
  wire : sourceSuffix input following.position = wireBytes tail
  rest : LexedSource canonical tail tokens
  child_list : ChildList input next cursor.parent kind storedChildren
  child_order : ChildOrder (if canonical then .Canonical else .Alternate) kind
    (previous ++ [(index.len, storedLabel)]) storedChildren
  object_label : kind = .object → storedLabel = label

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
    Nonempty (ReplayInsertChild input index cursor limits canonical kind previous label tokens valueKind) := by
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
  obtain ⟨pref⟩ := child_prefix_replay_ready lexed wire container hasKind fits (fun h => (nameAllowed h).1) memberRoom
  obtain ⟨ch⟩ :=
    child_ready known valid occupied room parentRead pref.prefix_read pref.parsed (by
      intro parentObject members object
      have isObject := objectKind.mp parentObject
      obtain ⟨first, advanced, decoded⟩ := pref.object_name isObject
      obtain ⟨_, _, absent, ordered⟩ := nameAllowed isObject
      rw [objectList members object isObject] at absent ordered
      exact ⟨{
        first := first
        key := label
        advance := advanced
        decoded := decoded
        absent := fun entry listed equal => absent (equal ▸ List.mem_map_of_mem listed)
        canonical_order := fun mode entry listed => by
          have canonicalMode : canonical = true := by cases canonical <;> simp_all
          exact ordered canonicalMode entry.2 (List.mem_map_of_mem listed)
      }⟩)
  have stepped := step_child_ready pref.skipped parentRead container pref.read_byte pref.not_close phase ch.child
  obtain ⟨cr⟩ := child_refines known occupied valid ch.child
  have parentEq := ok_injective (cr.parent_read.symm.trans parentRead)
  have pairEq := core.result.Result.Ok.inj (ok_injective ((parentEq ▸ cr.prefix_read).symm.trans pref.prefix_read))
  have nameEq : cr.memberName = pref.nameSpan := congrArg Prod.snd pairEq
  have startEq : cr.start = pref.start := congrArg Prod.fst pairEq
  have nodeEq := core.result.Result.Ok.inj (ok_injective ((startEq ▸ cr.value_read).symm.trans pref.parsed))
  have slotEq : cr.slot = index.len := cr.slot_eq
  obtain ⟨cl⟩ := cr.insertion.lists known cr.members occupied (occupied.trans_le cr.frame.length)
  have kindEq : kind = cl.kind := by
    have same := container.symm.trans (replay_child_list_kind cl.old_list parentRead)
    cases hCk : cl.kind <;> cases kind
    · rfl
    · rw [hCk] at same; cases same
    · rw [hCk] at same; cases same
    · rfl
  have clOld := cl.old_list
  have clNew := cl.new_list
  have clOrd := cl.order
  have clObj := cl.object_name
  generalize cl.kind = clKind at kindEq clOld clNew clOrd clObj
  generalize cl.previous = clPrev at clOld clOrd
  subst clKind
  have previousEq : previous = clPrev := prior.unique clOld
  subst clPrev
  have rowRead : readNode ch.next index.len = ok cr.row :=
    Eq.mp (congrArg (fun s => readNode ch.next s = ok cr.row) slotEq) cr.row_read
  have slotOcc : index.len.val < ch.next.len.val :=
    Eq.mp (congrArg (fun s => s.val < ch.next.len.val) slotEq) cr.slot_occupied
  have clOrd' : ChildOrder (if canonical then .Canonical else .Alternate) kind
      (previous ++ [(index.len, cl.label)]) cl.children :=
    Eq.mp (congrArg (fun s => ChildOrder (if canonical then .Canonical else .Alternate) kind
      (previous ++ [(s, cl.label)]) cl.children) slotEq) clOrd
  exact ⟨{
    next := ch.next
    following := ch.following
    node := pref.node
    nameSpan := pref.nameSpan
    row := cr.row
    storedChildren := cl.children
    storedLabel := cl.label
    tail := pref.tail
    stepped := stepped
    len_val := ch.size
    members := cr.members
    cursor_valid := cr.cursor_valid
    frame := cr.frame
    row_read := rowRead
    slot_occupied := slotOcc
    row_parent := cr.row_parent
    row_kind := cr.same_opening.kind.trans ((congrArg Node.kind nodeEq).trans pref.node_kind)
    row_first := cr.row_first
    node_kind := pref.node_kind
    entered := ch.entered
    wire := by rw [enter_position ch.entered]; exact pref.remaining
    rest := pref.rest
    child_list := clNew
    child_order := clOrd'
    object_label := fun isObject => by
      obtain ⟨oldFirst, oldAdvance, oldName⟩ := clObj isObject
      obtain ⟨first, advance, decoded⟩ := pref.object_name isObject
      have sameFirst := ok_injective ((nameEq ▸ oldAdvance).symm.trans advance)
      exact oldName.unique (sameFirst.symm ▸ decoded)
  }⟩

end JsonProtoSpec.Runtime
