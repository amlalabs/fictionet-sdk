module

public import JoseJsonNames
public import FictionetProtoJson.Groups.parse_literal_loop
public import FictionetProtoJson.Groups.parse_NO_NAME
public import FictionetProtoJson.Groups.lex_Mantissa_observe
public import JsonProtoSpec.ParserProgress

@[expose] public section

namespace JoseJsonLexemes

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec.Runtime

/-- The scalar lexer read exactly the span stored in the node. Containers
have no scalar token, and their end offset changes as they are closed. -/
def ValueRead (input : Slice U8) (limits : Limits) (node : Node) : Prop :=
  (node.kind = .String → parse.string input node.span.start limits .Alternate =
    ok (.Ok node.span.end)) ∧
  (node.kind = .Number → ∃ number, lex.scan_number input node.span.start = ok (.Ok number) ∧
    number.end = node.span.end)

private theorem bound_ok {α β : Type} (call : Result α) (rest : α → Result β) (value : β) :
    Std.bind call rest = ok value ↔ ∃ arg, call = ok arg ∧ rest arg = ok value :=
  bind_returns call rest value

private theorem successful_value_end {input : Slice U8} {limits : Limits} {start depth ending : Usize}
    {kind : Kind} (read : parse.value_end input start kind depth limits .Alternate = ok (.Ok ending)) :
    ValueRead input limits { Node.EMPTY with kind, span := ⟨start, ending⟩ } := by
  constructor
  · intro same
    change kind = .String at same
    subst kind
    exact read
  · intro same
    change kind = .Number at same
    subst kind
    unfold parse.value_end at read
    obtain ⟨outcome, scan, read⟩ := (bound_ok _ _ _).mp read
    cases outcome with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
    | Ok number =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at read
      obtain ⟨spelling, _, read⟩ := (bound_ok _ _ _).mp read
      have exactEnd : number.end = ending := by
        cases spelling <;> simpa [parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch]
          using read
      exact ⟨number, scan, exactEnd⟩

private theorem value_case {input : Slice U8} {limits : Limits} {start depth : Usize} {kind : Kind}
    {node : Node}
    (read : (show Result (core.result.Result Node fictionet_proto_json.Error) from do
      let result ← parse.value_end input start kind depth limits .Alternate
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue ending => ok (.Ok { Node.EMPTY with kind, span := ⟨start, ending⟩ })
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Node (core.convert.FromSame fictionet_proto_json.Error) residual) = ok (.Ok node)) :
    ValueRead input limits node ∧ node.name = parse.NO_NAME ∧ node.parent = NO_NODE ∧
      node.first = NO_NODE ∧ node.last = NO_NODE ∧ node.next = NO_NODE ∧ node.members = 0#usize := by
  obtain ⟨result, ended, read⟩ := (bound_ok _ _ _).mp read
  cases result with
  | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
  | Ok ending =>
    have same : { Node.EMPTY with kind, span := ⟨start, ending⟩ } = node := by
      simpa [core.result.Result.Insts.CoreOpsTry.branch] using read
    subst node
    refine ⟨successful_value_end ended, by rw [Node.EMPTY, parse.NO_NAME], ?_⟩
    simp [Node.EMPTY]

theorem value_initial {input : Slice U8} {limits : Limits} {start depth : Usize} {node : Node}
    (read : parse.value input start depth limits .Alternate = ok (.Ok node)) :
    ValueRead input limits node ∧ node.name = parse.NO_NAME ∧ node.parent = NO_NODE ∧
      node.first = NO_NODE ∧ node.last = NO_NODE ∧ node.next = NO_NODE ∧ node.members = 0#usize := by
  unfold parse.value at read
  obtain ⟨head, _, read⟩ := (bound_ok _ _ _).mp read
  split at read <;> try exact value_case read
  split at read
  · split at read
    · exact value_case read
    · simp at read
  · simp at read

/-- A node first produced by the translated value reader has exact
string and number spans and has no assigned member name. -/
theorem value_read {input : Slice U8} {limits : Limits} {start depth : Usize} {node : Node}
    (read : parse.value input start depth limits .Alternate = ok (.Ok node)) :
    ValueRead input limits node ∧ node.name = parse.NO_NAME ∧ node.parent = NO_NODE := by
  obtain ⟨lexical, unnamed, parent, _⟩ := value_initial read
  exact ⟨lexical, unnamed, parent⟩

private theorem child_name_prefix {input : Slice U8} {limits : Limits} {parent : Node}
    {position start : Usize} {memberName : Span}
    (read : parse.child_prefix input parent position limits .Alternate = ok (.Ok (start, memberName))) :
    (parent.kind = .Object →
      parse.string input memberName.start limits .Alternate = ok (.Ok memberName.end) ∧
        memberName.start = position ∧ memberName.end.val ≤ start.val) ∧
    (parent.kind ≠ .Object → memberName = parse.NO_NAME) := by
  constructor
  · intro isObject
    simp only [parse.child_prefix, isObject, bind_ok, ↓reduceIte] at read
    split at read
    · simp at read
    · obtain ⟨scanned, lexical, rest⟩ := (bound_ok _ _ _).mp read
      cases scanned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      | Ok ending =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
        obtain ⟨skipped, beforeColon, rest⟩ := (bound_ok _ _ _).mp rest
        cases skipped with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
        | Ok separator =>
          simp only [bind_ok] at rest
          obtain ⟨token, byte, rest⟩ := (bound_ok _ _ _).mp rest
          split at rest
          · simp at rest
          · rename_i colon
            have colonByte : token = 58#u8 := UScalar.eq_of_val_eq (by simpa using colon)
            obtain ⟨_, advances, rest⟩ := (bound_ok _ _ _).mp rest
            obtain ⟨skipped, afterColon, rest⟩ := (bound_ok _ _ _).mp rest
            cases skipped with
            | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                at rest
            | Ok valueStart =>
              have pair : (valueStart, (⟨position, ending⟩ : Span)) = (start, memberName) := by
                simpa [core.result.Result.Insts.CoreOpsTry.branch] using rest
              have same : (⟨position, ending⟩ : Span) = memberName := congrArg Prod.snd pair
              have sameStart : valueStart = start := congrArg Prod.fst pair
              subst memberName
              subst valueStart
              have inSource := byte_in_bounds byte (by rw [colonByte]; decide)
              have before := (skip_progress (string_progress lexical).2.1 beforeColon).1
              have after := (skip_progress (by have := advance_value advances; omega) afterColon).1
              refine ⟨lexical, rfl, ?_⟩
              change ending.val ≤ start.val
              have := advance_value advances
              omega
  · intro isOther
    cases kind : parent.kind <;> simp_all [parse.child_prefix]

/-- Reading an object member prefix consumes a quoted name. Other
containers assign the sentinel for an unnamed array element. -/
theorem child_name_read {input : Slice U8} {limits : Limits} {parent : Node}
    {position start : Usize} {memberName : Span}
    (read : parse.child_prefix input parent position limits .Alternate = ok (.Ok (start, memberName))) :
    (parent.kind = .Object →
      parse.string input memberName.start limits .Alternate = ok (.Ok memberName.end)) ∧
    (parent.kind ≠ .Object → memberName = parse.NO_NAME) :=
  ⟨fun kind => ((child_name_prefix read).1 kind).1, (child_name_prefix read).2⟩

/-- The fields that retain the interpretation of a parsed node as the
index inserts siblings and closes open containers. -/
structure NodeOrigin where
  kind : Kind
  parent : Usize
  «name» : Span
  start : Usize
  scalarEnd : Option Usize

def Container (kind : Kind) : Prop := kind = .Object ∨ kind = .Array

def origin (node : Node) : NodeOrigin :=
  ⟨node.kind, node.parent, node.name, node.span.start,
    match node.kind with
    | .Object | .Array => none
    | _ => some node.span.end⟩

private theorem slot_read {α : Type} {capacity : Usize} {nodes : Array α capacity} {i : Usize} {node : α}
    (read : nodes.index_usize i = ok node) : nodes.val[i.val]? = some node := by
  unfold Array.index_usize at read
  rw [Array.getElem?_Usize_eq] at read
  split at read <;> simp_all

private theorem slot_mut {α : Type} {capacity : Usize} {nodes : Array α capacity} {i : Usize}
    {node : α} {write : α → Array α capacity} (read : nodes.index_mut_usize i = ok (node, write)) :
    nodes.val[i.val]? = some node ∧ write = nodes.set i := by
  unfold Array.index_mut_usize at read
  obtain ⟨found, loaded, same⟩ := (bound_ok _ _ _).mp read
  have equal := ok_injective same
  have nodeEq : found = node := congrArg Prod.fst equal
  exact ⟨nodeEq ▸ slot_read loaded, (congrArg Prod.snd equal).symm⟩

private theorem update_origin {capacity : Usize} {nodes : Array Node capacity} {i : Usize}
    {node after : Node} (found : nodes.val[i.val]? = some node) (same : origin after = origin node) :
    ((nodes.set i after).val.map origin) = nodes.val.map origin := by
  rw [Array.set_val_eq, List.map_set, same]
  have original : (nodes.val.map origin)[i.val]? = some (origin node) := by simp [found]
  obtain ⟨room, element⟩ := List.getElem?_eq_some_iff.mp original
  rw [← element, List.set_getElem_self]

private theorem link_head_origin {capacity : Usize} {index : parse.Index capacity}
    {parent child previous : Usize} {head : Array Node capacity} {next : Usize}
    (run : (if previous = NO_NODE then do
      let node ← index.nodes.index_usize parent
      let (before, write) ← index.nodes.index_mut_usize parent
      ok (write { before with first := child }, node.first)
    else do
      let node ← index.nodes.index_usize previous
      let (before, write) ← index.nodes.index_mut_usize previous
      ok (write { before with next := child }, node.next)) = ok (head, next)) :
    head.val.map origin = index.nodes.val.map origin := by
  split at run
  all_goals
    obtain ⟨_, _, run⟩ := (bound_ok _ _ _).mp run
    obtain ⟨⟨before, write⟩, loaded, final⟩ := (bound_ok _ _ _).mp run
    have headEq := congrArg Prod.fst (ok_injective final)
    dsimp only at headEq
    obtain ⟨found, writeEq⟩ := slot_mut loaded
    rw [← headEq, writeEq]
    exact update_origin found rfl

/-- Linking a child can change the sibling links and member count, while
retaining each node's kind, parent, name and scalar span. -/
theorem link_origins {capacity : Usize} {index after : parse.Index capacity}
    {parent child previous : Usize}
    (linked : parse.Index.link index parent child previous = ok after) :
    after.nodes.val.map origin = index.nodes.val.map origin := by
  unfold parse.Index.link at linked
  obtain ⟨⟨head, next⟩, updatedHead, linked⟩ := (bound_ok _ _ _).mp linked
  have headOrigin := link_head_origin updatedHead
  obtain ⟨⟨node, write⟩, loadChild, linked⟩ := (bound_ok _ _ _).mp linked
  obtain ⟨found, rfl⟩ := slot_mut loadChild
  have childOrigin := update_origin found (after := { node with next }) rfl
  obtain ⟨body, updateParent, linked⟩ := (bound_ok _ _ _).mp linked
  have bodyOrigin : body.val.map origin = head.val.map origin := by
    split at updateParent
    · obtain ⟨⟨before, write⟩, loaded, final⟩ := (bound_ok _ _ _).mp updateParent
      obtain ⟨found, rfl⟩ := slot_mut loaded
      rw [← ok_injective final]
      exact (update_origin found (after := { before with last := child }) rfl).trans childOrigin
    · rw [← ok_injective updateParent]
      exact childOrigin
  obtain ⟨_, _, linked⟩ := (bound_ok _ _ _).mp linked
  obtain ⟨members, _, linked⟩ := (bound_ok _ _ _).mp linked
  obtain ⟨⟨before, write⟩, updatedCount, linked⟩ := (bound_ok _ _ _).mp linked
  obtain ⟨found, rfl⟩ := slot_mut updatedCount
  rw [← ok_injective linked]
  exact (update_origin found (after := { before with members }) rfl).trans (bodyOrigin.trans headOrigin)

theorem unchanged_lookup {capacity : Usize} {index after : parse.Index capacity}
    (same : after.nodes.val.map origin = index.nodes.val.map origin)
    {i : Nat} {node : Node} (found : index.nodes.val[i]? = some node) :
    ∃ next, after.nodes.val[i]? = some next ∧ origin next = origin node := by
  have reading := congrArg (fun nodes : List NodeOrigin => nodes[i]?) same
  simp [found] at reading
  cases slot : after.nodes.val[i]? <;> simp_all

/-- Closing a container changes only its end offset. -/
theorem close_updates {capacity : Usize} {index after : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {node : Node}
    (current : index.nodes.val[cursor.parent.val]? = some node)
    (closed : parse.Index.close index cursor position = ok (.Ok following, after)) :
    ∃ ending, let updated := { node with span := { node.span with «end» := ending } }
      after = { index with nodes := index.nodes.set cursor.parent updated } ∧ following.parent = node.parent := by
  unfold parse.Index.close at closed
  cases phase : cursor.phase <;> simp only [phase, bind_ok, Bool.false_eq_true, ↓reduceIte] at closed
  case Next => simp at closed
  all_goals
    obtain ⟨ending, _, closed⟩ := (bound_ok _ _ _).mp closed
    obtain ⟨⟨before, write⟩, loaded, closed⟩ := (bound_ok _ _ _).mp closed
    obtain ⟨found, rfl⟩ := slot_mut loaded
    have same : before = node := Option.some.inj (found.symm.trans current)
    subst before
    let updated : Node := { node with span := { node.span with «end» := ending } }
    have stored : (index.nodes.set cursor.parent updated).val[cursor.parent.val]? = some updated := by
      have room := (List.getElem?_eq_some_iff.mp current).1
      rw [Array.set_val_eq, List.getElem?_set_self room]
    obtain ⟨seen, read, closed⟩ := (bound_ok _ _ _).mp closed
    have readBack : seen = updated := Option.some.inj ((slot_read read).symm.trans stored)
    subst seen
    obtain ⟨_, _, closed⟩ := (bound_ok _ _ _).mp closed
    have result := ok_injective closed
    have indexEq := congrArg Prod.snd result
    have cursorEq := core.result.Result.Ok.inj (congrArg Prod.fst result)
    dsimp only at indexEq cursorEq
    exact ⟨ending, indexEq.symm, congrArg parse.Cursor.parent cursorEq.symm⟩

/-- Closing a container retains the node origins and the occupied count. -/
theorem close_origins {capacity : Usize} {index after : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {node : Node}
    (current : index.nodes.val[cursor.parent.val]? = some node) (container : Container node.kind)
    (closed : parse.Index.close index cursor position = ok (.Ok following, after)) :
    after.nodes.val.map origin = index.nodes.val.map origin ∧ after.len = index.len ∧
      following.parent = node.parent := by
  obtain ⟨ending, rfl, resumes⟩ := close_updates current closed
  have original : origin { node with span := { node.span with «end» := ending } } = origin node := by
    rcases container with kind | kind <;> simp [origin, kind]
  exact ⟨update_origin current original, rfl, resumes⟩

private theorem ValueRead.of_origin {input : Slice U8} {limits : Limits} {node next : Node}
    (read : ValueRead input limits node) (same : origin next = origin node) : ValueRead input limits next := by
  have kind : next.kind = node.kind := congrArg NodeOrigin.kind same
  have start : next.span.start = node.span.start := congrArg NodeOrigin.start same
  have ending := congrArg NodeOrigin.scalarEnd same
  constructor
  · intro isString
    have other : node.kind = .String := kind.symm.trans isString
    have endEq : next.span.end = node.span.end := by simpa [origin, isString, other] using ending
    rw [start, endEq]
    exact read.1 other
  · intro isNumber
    have other : node.kind = .Number := kind.symm.trans isNumber
    have endEq : next.span.end = node.span.end := by simpa [origin, isNumber, other] using ending
    rw [start, endEq]
    exact read.2 other

def NameRead (input : Slice U8) (limits : Limits) (kind : Kind) (memberName : Span) : Prop :=
  (kind = .Object → parse.string input memberName.start limits .Alternate = ok (.Ok memberName.end)) ∧
    (kind ≠ .Object → memberName = parse.NO_NAME)

/-- Each occupied slot is backed by the scalar lexer. Every nonroot node
has an earlier container parent, which determines whether it has a name. -/
structure ValidOrigins {capacity : Usize} (input : Slice U8) (limits : Limits)
    (index : parse.Index capacity) : Prop where
  fits : index.len.val ≤ capacity.val
  value : ∀ i node, i < index.len.val → index.nodes.val[i]? = some node → ValueRead input limits node
  root : ∀ node, 0 < index.len.val → index.nodes.val[0]? = some node →
    node.parent = NO_NODE ∧ node.name = parse.NO_NAME
  parent : ∀ i node, i < index.len.val → i ≠ 0 → index.nodes.val[i]? = some node →
    node.parent.val < i ∧ ∃ parent, index.nodes.val[node.parent.val]? = some parent ∧
      Container parent.kind ∧ NameRead input limits parent.kind node.name
  ordered : ∀ i j earlier later, i < j → j < index.len.val →
    index.nodes.val[i]? = some earlier → index.nodes.val[j]? = some later →
    later.name.start.val < later.name.end.val → earlier.name.end.val ≤ later.name.start.val

private def NamesConsumed {capacity : Usize} (index : parse.Index capacity) (position : Usize) : Prop :=
  ∀ i node, i < index.len.val → index.nodes.val[i]? = some node → node.name.end.val ≤ position.val

private theorem NamesConsumed.advance {capacity : Usize} {index : parse.Index capacity}
    {start ending : Usize} (consumed : NamesConsumed index start) (advances : start.val ≤ ending.val) :
    NamesConsumed index ending :=
  fun i node occupied stored => (consumed i node occupied stored).trans advances

private theorem NamesConsumed.transfer {capacity : Usize} {index after : parse.Index capacity}
    {position : Usize} (consumed : NamesConsumed index position)
    (shape : after.nodes.val.map origin = index.nodes.val.map origin) (count : after.len = index.len) :
    NamesConsumed after position := by
  intro i node occupied stored
  obtain ⟨before, found, same⟩ := unchanged_lookup shape.symm stored
  have nameEq : before.name = node.name := congrArg NodeOrigin.name same
  simpa [nameEq] using consumed i before (by simpa [count] using occupied) found

private theorem ValidOrigins.transfer {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index after : parse.Index capacity} (valid : ValidOrigins input limits index)
    (shape : after.nodes.val.map origin = index.nodes.val.map origin) (count : after.len = index.len) :
    ValidOrigins input limits after := by
  constructor
  · simpa [count] using valid.fits
  · intro i node occupied found
    obtain ⟨before, stored, same⟩ := unchanged_lookup shape.symm found
    exact (valid.value i before (by simpa [count] using occupied) stored).of_origin same.symm
  · intro node occupied found
    obtain ⟨before, stored, same⟩ := unchanged_lookup shape.symm found
    obtain ⟨parent, unnamed⟩ := valid.root before (by simpa [count] using occupied) stored
    exact ⟨(congrArg NodeOrigin.parent same).symm.trans parent,
      (congrArg NodeOrigin.name same).symm.trans unnamed⟩
  · intro i node occupied nonroot found
    obtain ⟨before, stored, same⟩ := unchanged_lookup shape.symm found
    obtain ⟨earlier, parent, storedParent, kind, lexical⟩ :=
      valid.parent i before (by simpa [count] using occupied) nonroot stored
    obtain ⟨next, readParent, sameParent⟩ := unchanged_lookup shape storedParent
    have parentEq : before.parent = node.parent := congrArg NodeOrigin.parent same
    have nameEq : before.name = node.name := congrArg NodeOrigin.name same
    have kindEq : next.kind = parent.kind := congrArg NodeOrigin.kind sameParent
    rw [parentEq] at earlier readParent
    rw [nameEq] at lexical
    exact ⟨earlier, next, readParent, by simpa [kindEq] using kind, by simpa [kindEq] using lexical⟩
  · intro i j a b before within foundA foundB named
    obtain ⟨oldA, storedA, sameA⟩ := unchanged_lookup shape.symm foundA
    obtain ⟨oldB, storedB, sameB⟩ := unchanged_lookup shape.symm foundB
    have nameA : oldA.name = a.name := congrArg NodeOrigin.name sameA
    have nameB : oldB.name = b.name := congrArg NodeOrigin.name sameB
    simpa [nameA, nameB] using valid.ordered i j oldA oldB before (by simpa [count] using within)
      storedA storedB (by simpa [nameB] using named)

theorem append_result {capacity : Usize} {index after : parse.Index capacity} {node : Node}
    {slot : Usize} (pushed : parse.Index.push index node = ok (.Ok slot, after)) :
    slot = index.len ∧ after.nodes = index.nodes.set index.len node ∧
      after.len.val = index.len.val + 1 ∧ after.len.val ≤ capacity.val := by
  by_cases room : index.len.val < capacity.val
  · obtain ⟨expected, result, stored, count, fits⟩ := JsonProtoSpec.Runtime.push_room index node room
    rw [result] at pushed
    have pair := ok_injective pushed
    have slotEq : index.len = slot := core.result.Result.Ok.inj (congrArg Prod.fst pair)
    have indexEq : expected = after := congrArg Prod.snd pair
    subst slot after
    exact ⟨rfl, stored, count, fits⟩
  · rw [JsonProtoSpec.Runtime.push_full index node (by omega)] at pushed
    simp at pushed

private theorem lookup_append {capacity : Usize} {index after : parse.Index capacity} {inserted : Node}
    (updated : after.nodes = index.nodes.set index.len inserted) (i : Nat)
    (old : i < index.len.val) : after.nodes.val[i]? = index.nodes.val[i]? := by
  rw [updated, Array.set_val_eq, List.getElem?_set_ne (show index.len.val ≠ i by omega)]

private theorem ValidOrigins.append {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index after : parse.Index capacity} {slot : Usize} {inserted : Node}
    (valid : ValidOrigins input limits index) (lexical : ValueRead input limits inserted)
    (root : index.len.val = 0 → inserted.parent = NO_NODE ∧ inserted.name = parse.NO_NAME)
    (child : 0 < index.len.val → inserted.parent.val < index.len.val ∧
      ∃ parent, index.nodes.val[inserted.parent.val]? = some parent ∧
        Container parent.kind ∧ NameRead input limits parent.kind inserted.name)
    (newNameAfterOld : inserted.name.start.val < inserted.name.end.val →
      ∀ i node, i < index.len.val → index.nodes.val[i]? = some node → node.name.end.val ≤ inserted.name.start.val)
    (pushed : parse.Index.push index inserted = ok (.Ok slot, after)) :
    ValidOrigins input limits after := by
  obtain ⟨_, updated, count, fits⟩ := append_result pushed
  have fresh : after.nodes.val[index.len.val]? = some inserted := by
    rw [updated, Array.set_val_eq, List.getElem?_set_self]
    have size : index.nodes.val.length = capacity.val := by simp
    omega
  constructor
  · exact fits
  · intro i node occupied found
    by_cases old : i < index.len.val
    · exact valid.value i node old ((lookup_append updated i old).symm.trans found)
    · have same : i = index.len.val := by omega
      rw [same] at found
      have equal := Option.some.inj (fresh.symm.trans found)
      exact equal ▸ lexical
  · intro node _ found
    by_cases first : index.len.val = 0
    · have equal := Option.some.inj ((by simpa [first] using fresh :
          after.nodes.val[0]? = some inserted).symm.trans found)
      exact equal ▸ root first
    · exact valid.root node (by omega) ((lookup_append updated 0 (by omega)).symm.trans found)
  · intro i node occupied nonroot found
    by_cases old : i < index.len.val
    · obtain ⟨earlier, parent, stored, container, nameRead⟩ :=
        valid.parent i node old nonroot ((lookup_append updated i old).symm.trans found)
      exact ⟨earlier, parent, (lookup_append updated _ (by omega)).trans stored, container, nameRead⟩
    · have eq : i = index.len.val := by omega
      subst i
      have equal := Option.some.inj (fresh.symm.trans found)
      subst node
      obtain ⟨earlier, parent, stored, container, nameRead⟩ := child (Nat.pos_of_ne_zero nonroot)
      exact ⟨earlier, parent, (lookup_append updated _ earlier).trans stored, container, nameRead⟩
  · intro i j earlier later before within foundA foundB named
    have oldA : i < index.len.val := by omega
    have original := (lookup_append updated i oldA).symm.trans foundA
    by_cases oldB : j < index.len.val
    · exact valid.ordered i j earlier later before oldB original
        ((lookup_append updated j oldB).symm.trans foundB) named
    · have eq : j = index.len.val := by omega
      subst j
      have equal := Option.some.inj (fresh.symm.trans foundB)
      subst later
      exact newNameAfterOld named i earlier oldA original

private theorem append_consumed {capacity : Usize} {index after : parse.Index capacity}
    {inserted : Node} {slot start ending : Usize} (pushed : parse.Index.push index inserted = ok (.Ok slot, after))
    (consumed : NamesConsumed index start) (advances : start.val ≤ ending.val)
    (newName : inserted.name.end.val ≤ ending.val) : NamesConsumed after ending := by
  obtain ⟨_, updated, count, fits⟩ := append_result pushed
  intro i node occupied stored
  by_cases old : i < index.len.val
  · exact (consumed i node old ((lookup_append updated i old).symm.trans stored)).trans advances
  · have eq : i = index.len.val := by omega
    subst i
    have fresh : after.nodes.val[index.len.val]? = some inserted := by
      rw [updated, Array.set_val_eq, List.getElem?_set_self]
      have size : index.nodes.val.length = capacity.val := by simp
      omega
    have equal := Option.some.inj (fresh.symm.trans stored)
    exact equal ▸ newName

private def Active {capacity : Usize} (index : parse.Index capacity) (pointer : Usize) : Prop :=
  pointer = NO_NODE ∨ pointer.val < index.len.val ∧
    ∃ node, index.nodes.val[pointer.val]? = some node ∧ Container node.kind

private theorem Active.transfer {capacity : Usize} {index after : parse.Index capacity} {pointer : Usize}
    (active : Active index pointer) (shape : after.nodes.val.map origin = index.nodes.val.map origin)
    (count : after.len = index.len) : Active after pointer := by
  rcases active with done | ⟨occupied, before, stored, container⟩
  · exact .inl done
  · obtain ⟨node, found, same⟩ := unchanged_lookup shape stored
    have kind : node.kind = before.kind := congrArg NodeOrigin.kind same
    exact .inr ⟨by simpa [count] using occupied, node, found, by simpa [kind] using container⟩

private theorem entered_active {capacity : Usize} {index after : parse.Index capacity} {node : Node}
    {slot depth : Usize} {cursor : parse.Cursor}
    (pushed : parse.Index.push index node = ok (.Ok slot, after)) (parent : Active index node.parent)
    (entered : parse.enter slot node depth = ok cursor) : Active after cursor.parent := by
  obtain ⟨rfl, updated, count, fits⟩ := append_result pushed
  have fresh (kind : Container node.kind) : Active after index.len := by
    refine .inr ⟨by omega, node, ?_, kind⟩
    rw [updated, Array.set_val_eq, List.getElem?_set_self]
    have size : index.nodes.val.length = capacity.val := by simp
    omega
  have kept : Active after node.parent := by
    rcases parent with root | ⟨occupied, parent, stored, kind⟩
    · exact .inl root
    · exact .inr ⟨by omega, parent, (lookup_append updated _ occupied).trans stored, kind⟩
  cases kind : node.kind
  case Object | Array =>
    simp only [parse.enter, kind] at entered
    obtain ⟨_, _, result⟩ := (bound_ok _ _ _).mp entered
    rw [← ok_injective result]
    exact fresh (by simp [Container, kind])
  all_goals
    simp only [parse.enter, kind] at entered
    rw [← ok_injective entered]
    exact kept

/-- The successful index writes in a general-mode parse. A comma advances
the parser without changing the index. -/
inductive IndexWrites {capacity : Usize} (input : Slice U8) (limits : Limits) :
    parse.Index capacity → Prop where
  | root {start root slot initial}
      (read : parse.value input start 0#usize limits .Alternate = ok (.Ok root))
      (push : parse.Index.push ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩ root =
        ok (.Ok slot, initial)) :
      IndexWrites input limits initial
  | close {index after cursor position following node}
      (history : IndexWrites input limits index)
      (occupied : cursor.parent.val < index.len.val)
      (stored : index.nodes.val[cursor.parent.val]? = some node)
      (closed : parse.Index.close index cursor position = ok (.Ok following, after)) :
      IndexWrites input limits after
  | child {index after cursor position following}
      (history : IndexWrites input limits index)
      (valid : ValidOrigins input limits index)
      (occupied : cursor.parent.val < index.len.val)
      (added : parse.Index.child index input cursor position limits .Alternate = ok (.Ok following, after)) :
      IndexWrites input limits after

private theorem close_preserves {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index after : parse.Index capacity} {cursor following : parse.Cursor} {position : Usize}
    (valid : ValidOrigins input limits index) (occupied : cursor.parent.val < index.len.val)
    {node : Node} (stored : index.nodes.val[cursor.parent.val]? = some node) (container : Container node.kind)
    (consumed : NamesConsumed index cursor.position) (advances : cursor.position.val ≤ following.position.val)
    (closed : parse.Index.close index cursor position = ok (.Ok following, after)) :
    ValidOrigins input limits after ∧ Active after following.parent ∧ NamesConsumed after following.position := by
  obtain ⟨shape, count, parent⟩ := close_origins stored container closed
  refine ⟨valid.transfer shape count, ?_, (consumed.transfer shape count).advance advances⟩
  rw [parent]
  apply Active.transfer (index := index) _ shape count
  by_cases root : cursor.parent.val = 0
  · exact .inl (valid.root node (by omega) (by simpa [root] using stored)).1
  · obtain ⟨earlier, parentNode, found, kind, _⟩ := valid.parent _ node occupied root stored
    exact .inr ⟨by omega, parentNode, found, kind⟩

private theorem child_preserves {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index after : parse.Index capacity} {cursor following : parse.Cursor} {position : Usize}
    (valid : ValidOrigins input limits index) (occupied : cursor.parent.val < index.len.val)
    {parent : Node} (stored : index.nodes.val[cursor.parent.val]? = some parent) (container : Container parent.kind)
    (consumed : NamesConsumed index cursor.position) (skipped : cursor.position.val ≤ position.val)
    (advances : cursor.position.val ≤ following.position.val)
    (read : parse.Index.child index input cursor position limits .Alternate = ok (.Ok following, after)) :
    ValidOrigins input limits after ∧ Active after following.parent ∧ NamesConsumed after following.position := by
  obtain ⟨loaded, start, memberName, node, slot, intermediate, previous, readParent,
    readName, parseValue, append, _, link, enter⟩ := child_stages read
  have same : loaded = parent := Option.some.inj ((slot_read readParent).symm.trans stored)
  subst loaded
  have lexical : NameRead input limits parent.kind memberName := child_name_read readName
  have prefixFacts := child_name_prefix readName
  have afterNames : memberName.start.val < memberName.end.val →
      ∀ i node, i < index.len.val → index.nodes.val[i]? = some node → node.name.end.val ≤ memberName.start.val := by
    intro hasName i existing inUse found
    by_cases object : parent.kind = .Object
    · rw [(prefixFacts.1 object).2.1]
      exact (consumed i existing inUse found).trans skipped
    · rw [prefixFacts.2 object, parse.NO_NAME] at hasName
      exact (Nat.lt_irrefl 0 hasName).elim
  have nameConsumed : memberName.end.val ≤ following.position.val := by
    by_cases object : parent.kind = .Object
    · have beforeValue := (prefixFacts.1 object).2.2
      have finish := enter_position enter
      have valueEnds := (value_progress parseValue).2.1
      change following.position = node.span.end at finish
      rw [finish]
      omega
    · rw [prefixFacts.2 object, parse.NO_NAME]
      exact Nat.zero_le _
  let child : Node := { node with «name» := memberName, parent := cursor.parent }
  have appended := valid.append (inserted := child) (value_read parseValue).1 (by intro impossible; omega)
    (fun _ => ⟨occupied, parent, stored, container, lexical⟩) afterNames append
  have nowActive := entered_active (node := child) append (.inr ⟨occupied, parent, stored, container⟩) enter
  have namesEnded := append_consumed (inserted := child) append consumed advances nameConsumed
  have changes := link_origins link
  have count := link_preserves_length link
  exact ⟨appended.transfer changes count, nowActive.transfer changes count, namesEnded.transfer changes count⟩

private theorem step_preserves {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index after : parse.Index capacity} {cursor following : parse.Cursor}
    (valid : ValidOrigins input limits index) (active : Active index cursor.parent)
    (within : cursor.position.val ≤ input.length) (consumed : NamesConsumed index cursor.position)
    (history : IndexWrites input limits index)
    (unfinished : cursor.parent ≠ NO_NODE)
    (stepped : parse.Index.step index input cursor limits .Alternate = ok (.Ok following, after)) :
    ValidOrigins input limits after ∧ Active after following.parent ∧
      following.position.val ≤ input.length ∧ NamesConsumed after following.position ∧
      IndexWrites input limits after := by
  obtain ⟨occupied, node, stored, kind⟩ := active.resolve_left unfinished
  obtain ⟨progress, bounded⟩ := step_position_progress within stepped
  have proves (next : ValidOrigins input limits after ∧ Active after following.parent ∧
      NamesConsumed after following.position) (writes : IndexWrites input limits after) :
      ValidOrigins input limits after ∧ Active after following.parent ∧
      following.position.val ≤ input.length ∧ NamesConsumed after following.position ∧
      IndexWrites input limits after :=
    ⟨next.1, next.2.1, bounded, next.2.2, writes⟩
  unfold parse.Index.step at stepped
  obtain ⟨skipped, skip, stepped⟩ := (bound_ok _ _ _).mp stepped
  cases skipped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at stepped
  | Ok position =>
    have fromCursor := (skip_progress within skip).1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (bound_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bound_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bound_ok _ _ _).mp stepped
    split at stepped
    · exact proves (close_preserves valid occupied stored kind consumed progress.le stepped)
        (.close history occupied stored stepped)
    · cases phase : cursor.phase <;> rw [phase] at stepped
      · exact proves (child_preserves valid occupied stored kind consumed fromCursor progress.le stepped)
          (.child history valid occupied stepped)
      · exact proves (child_preserves valid occupied stored kind consumed fromCursor progress.le stepped)
          (.child history valid occupied stepped)
      · dsimp only at stepped
        split at stepped
        · simp at stepped
        · obtain ⟨_, _, result⟩ := (bound_ok _ _ _).mp stepped
          have pair := ok_injective result
          have indexEq : index = after := congrArg Prod.snd pair
          have cursorEq := core.result.Result.Ok.inj (congrArg Prod.fst pair)
          have parent := congrArg parse.Cursor.parent cursorEq
          change cursor.parent = following.parent at parent
          rw [← indexEq, ← parent]
          exact ⟨valid, active, bounded, consumed.advance progress.le, history⟩

private theorem trace_origins {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index final : parse.Index capacity} {cursor last : parse.Cursor} {steps : Nat}
    (path : ParserSteps input limits .Alternate index cursor steps final last)
    (valid : ValidOrigins input limits index) (active : Active index cursor.parent)
    (within : cursor.position.val ≤ input.length) (consumed : NamesConsumed index cursor.position)
    (history : IndexWrites input limits index) :
    ValidOrigins input limits final ∧ IndexWrites input limits final ∧
      last.position.val ≤ input.length := by
  induction path with
  | stopped => exact ⟨valid, history, within⟩
  | continued openContainer step _ ih =>
    obtain ⟨next, active, within, consumed, writes⟩ :=
      step_preserves valid active within consumed history openContainer step
    exact ih next active within consumed writes

/-- Every successful prefix of a parse retains the lexer witnesses and
index writes even if the input is later refused. -/
theorem reachable_index_state {capacity : Usize} {input : Slice U8} {limits : Limits}
    {start slot : Usize} {root : Node} {initial index : parse.Index capacity}
    {cursor last : parse.Cursor} {steps : Nat}
    (readRoot : parse.value input start 0#usize limits .Alternate = ok (.Ok root))
    (push : parse.Index.push ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩ root =
      ok (.Ok slot, initial))
    (enter : parse.enter 0#usize root 0#usize = ok cursor)
    (path : ParserSteps input limits .Alternate initial cursor steps index last) :
    ValidOrigins input limits index ∧ IndexWrites input limits index ∧
      last.position.val ≤ input.length := by
  let empty : parse.Index capacity := ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩
  have validEmpty : ValidOrigins input limits empty := by
    constructor
    · exact Nat.zero_le _
    all_goals simp [empty]
  obtain ⟨rootRead, unnamed, noParent⟩ := value_read readRoot
  have initialized := validEmpty.append rootRead (fun _ => ⟨noParent, unnamed⟩)
    (by intro impossible; change 0 < 0 at impossible; omega)
    (by intro _ i node impossible; change i < 0 at impossible; omega) push
  have slotZero : slot = 0#usize := (append_result push).1
  have entered : parse.enter slot root 0#usize = ok cursor := by simpa [slotZero] using enter
  have active := entered_active push (.inl noParent) entered
  have noNames : NamesConsumed empty 0#usize := by simp [NamesConsumed, empty]
  have nameEnd : root.name.end.val ≤ cursor.position.val := by
    rw [unnamed, parse.NO_NAME]
    exact Nat.zero_le _
  have consumed := append_consumed push noNames (Nat.zero_le _) nameEnd
  have ends := enter_position enter
  have inside : cursor.position.val ≤ input.length := ends ▸ (value_progress readRoot).2.2
  exact trace_origins path initialized active inside consumed (.root readRoot push)

private theorem index_origins {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index : parse.Index capacity}
    (decoded : parse.decode capacity input limits .Alternate = ok (.Ok index)) :
    ValidOrigins input limits index ∧ IndexWrites input limits index := by
  obtain ⟨_, _, _, initial, cursor, _, readRoot, push, enter, loop⟩ := decode_initial_stages decoded
  have inside : cursor.position.val ≤ input.length := (enter_position enter) ▸ (value_progress readRoot).2.2
  obtain ⟨steps, final, last, path, stopped⟩ := decode_loop_trace input limits .Alternate
    initial cursor (.Ok index) inside loop
  rcases stopped with ⟨_, finished⟩ | ⟨_, _, _, _, refused⟩
  · obtain ⟨origins, writes, _⟩ := reachable_index_state readRoot push enter path
    exact (finish_preserves_index finished).symm ▸ ⟨origins, writes⟩
  · cases refused

/-- Every successful translated general JSON decoder run records the
actual lexer reads for its scalar values and member names. Every nonroot
node has a valid, strictly earlier container parent, and the names of
occupied nodes occur in disjoint source spans in insertion order. -/
theorem decoded_origins {capacity : Usize} {input : Slice U8} {limits : Limits}
    {document : Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ValidOrigins input limits document.index :=
  (index_origins (document_parse_result
    (show decode_with capacity input limits .Alternate = ok (.Ok document) from decoded)).2.2).1

theorem decoded_index_writes {capacity : Usize} {input : Slice U8} {limits : Limits}
    {document : Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    IndexWrites input limits document.index :=
  (index_origins (document_parse_result
    (show decode_with capacity input limits .Alternate = ok (.Ok document) from decoded)).2.2).2

end JoseJsonLexemes
