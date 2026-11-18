module

public import JoseJsonNames
public import FictionetProtoJson.Groups.parse_literal_loop
public import FictionetProtoJson.Groups.parse_NO_NAME
public import FictionetProtoJson.Groups.lex_Mantissa_observe
public import JsonProtoSpec.ParserBounds
import all Init.Internal.Order.Basic

@[expose] public section

namespace JoseJsonLexemes

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The scalar lexer read exactly the span stored in the node. Containers
have no scalar token, and their end offset changes as they are closed. -/
def ValueRead (input : Slice U8) (limits : Limits) (node : Node) : Prop :=
  (node.kind = .String → parse.string input node.span.start limits .Alternate =
    ok (.Ok node.span.end)) ∧
  (node.kind = .Number → ∃ number, lex.scan_number input node.span.start = ok (.Ok number) ∧
    number.end = node.span.end)

private theorem bound_ok {α β : Type} (call : Result α) (rest : α → Result β) (value : β) :
    Std.bind call rest = ok value ↔ ∃ arg, call = ok arg ∧ rest arg = ok value := by
  cases call <;> simp [bind_ok]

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
    ValueRead input limits node ∧ node.name = parse.NO_NAME ∧ node.parent = NO_NODE := by
  obtain ⟨result, ended, read⟩ := (bound_ok _ _ _).mp read
  cases result with
  | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
  | Ok ending =>
    have same : { Node.EMPTY with kind, span := ⟨start, ending⟩ } = node := by
      simpa [core.result.Result.Insts.CoreOpsTry.branch] using read
    subst node
    exact ⟨successful_value_end ended, by rw [Node.EMPTY, parse.NO_NAME], by rw [Node.EMPTY]⟩

/-- A node first produced by the translated value reader has exact
string and number spans and has no assigned member name. -/
theorem value_read {input : Slice U8} {limits : Limits} {start depth : Usize} {node : Node}
    (read : parse.value input start depth limits .Alternate = ok (.Ok node)) :
    ValueRead input limits node ∧ node.name = parse.NO_NAME ∧ node.parent = NO_NODE := by
  unfold parse.value at read
  obtain ⟨head, _, read⟩ := (bound_ok _ _ _).mp read
  split at read <;> try exact value_case read
  split at read
  · split at read
    · exact value_case read
    · simp at read
  · simp at read

/-- Reading an object member prefix consumes a quoted name. Other
containers assign the sentinel for an unnamed array element. -/
theorem child_name_read {input : Slice U8} {limits : Limits} {parent : Node}
    {position start : Usize} {memberName : Span}
    (read : parse.child_prefix input parent position limits .Alternate = ok (.Ok (start, memberName))) :
    (parent.kind = .Object →
      parse.string input memberName.start limits .Alternate = ok (.Ok memberName.end)) ∧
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
        obtain ⟨skipped, _, rest⟩ := (bound_ok _ _ _).mp rest
        cases skipped with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
        | Ok separator =>
          simp only [bind_ok] at rest
          obtain ⟨_, _, rest⟩ := (bound_ok _ _ _).mp rest
          split at rest
          · simp at rest
          · obtain ⟨_, _, rest⟩ := (bound_ok _ _ _).mp rest
            obtain ⟨skipped, _, rest⟩ := (bound_ok _ _ _).mp rest
            cases skipped with
            | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                at rest
            | Ok valueStart =>
              have pair : (valueStart, (⟨position, ending⟩ : Span)) = (start, memberName) := by
                simpa [core.result.Result.Insts.CoreOpsTry.branch] using rest
              have same : (⟨position, ending⟩ : Span) = memberName := congrArg Prod.snd pair
              subst memberName
              exact lexical
  · intro isOther
    cases kind : parent.kind <;> simp_all [parse.child_prefix]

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

private theorem unchanged_lookup {capacity : Usize} {index after : parse.Index capacity}
    (same : after.nodes.val.map origin = index.nodes.val.map origin)
    {i : Nat} {node : Node} (found : index.nodes.val[i]? = some node) :
    ∃ next, after.nodes.val[i]? = some next ∧ origin next = origin node := by
  have reading := congrArg (fun nodes : List NodeOrigin => nodes[i]?) same
  simp [found] at reading
  cases slot : after.nodes.val[i]? <;> simp_all

/-- Closing the active container updates its closing offset and resumes
parsing at its parent. All node origins and the occupied count are retained. -/
theorem close_origins {capacity : Usize} {index after : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {node : Node}
    (current : index.nodes.val[cursor.parent.val]? = some node) (container : Container node.kind)
    (closed : parse.Index.close index cursor position = ok (.Ok following, after)) :
    after.nodes.val.map origin = index.nodes.val.map origin ∧ after.len = index.len ∧
      following.parent = node.parent := by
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
    rw [← indexEq, ← cursorEq]
    have original : origin updated = origin node := by
      rcases container with kind | kind <;> simp [updated, origin, kind]
    exact ⟨update_origin current original, rfl, rfl⟩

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

private theorem append_result {capacity : Usize} {index after : parse.Index capacity} {node : Node}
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

private theorem close_preserves {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index after : parse.Index capacity} {cursor following : parse.Cursor} {position : Usize}
    (valid : ValidOrigins input limits index) (occupied : cursor.parent.val < index.len.val)
    {node : Node} (stored : index.nodes.val[cursor.parent.val]? = some node) (container : Container node.kind)
    (closed : parse.Index.close index cursor position = ok (.Ok following, after)) :
    ValidOrigins input limits after ∧ Active after following.parent := by
  obtain ⟨shape, count, parent⟩ := close_origins stored container closed
  refine ⟨valid.transfer shape count, ?_⟩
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
    (read : parse.Index.child index input cursor position limits .Alternate = ok (.Ok following, after)) :
    ValidOrigins input limits after ∧ Active after following.parent := by
  unfold parse.Index.child at read
  obtain ⟨loaded, readParent, read⟩ := (bound_ok _ _ _).mp read
  have same : loaded = parent := Option.some.inj ((slot_read readParent).symm.trans stored)
  subst loaded
  obtain ⟨prefixed, readName, read⟩ := (bound_ok _ _ _).mp read
  cases prefixed with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
  | Ok pair =>
    obtain ⟨start, memberName⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at read
    obtain ⟨parsed, parseValue, read⟩ := (bound_ok _ _ _).mp read
    cases parsed with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
    | Ok node =>
      simp only [bind_ok] at read
      obtain ⟨⟨pushed, inserted⟩, append, read⟩ := (bound_ok _ _ _).mp read
      dsimp only [uncurry] at read
      cases pushed with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
      | Ok slot =>
        simp only [bind_ok] at read
        obtain ⟨predecessor, _, read⟩ := (bound_ok _ _ _).mp read
        cases predecessor with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
        | Ok previous =>
          simp only [bind_ok] at read
          obtain ⟨linked, link, read⟩ := (bound_ok _ _ _).mp read
          obtain ⟨entered, enter, read⟩ := (bound_ok _ _ _).mp read
          have pair := ok_injective read
          have indexEq : linked = after := congrArg Prod.snd pair
          have cursorEq : entered = following := core.result.Result.Ok.inj (congrArg Prod.fst pair)
          subst linked entered
          have lexical : NameRead input limits parent.kind memberName := child_name_read readName
          let child : Node := { node with «name» := memberName, parent := cursor.parent }
          have appended := valid.append (inserted := child) (value_read parseValue).1 (by intro impossible; omega)
            (fun _ => ⟨occupied, parent, stored, container, lexical⟩) append
          have nowActive := entered_active (node := child) append (.inr ⟨occupied, parent, stored, container⟩) enter
          have changes := link_origins link
          have count := JsonProtoSpec.Runtime.link_preserves_length link
          exact ⟨appended.transfer changes count, nowActive.transfer changes count⟩

private theorem step_preserves {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index after : parse.Index capacity} {cursor following : parse.Cursor}
    (valid : ValidOrigins input limits index) (active : Active index cursor.parent)
    (unfinished : cursor.parent ≠ NO_NODE)
    (stepped : parse.Index.step index input cursor limits .Alternate = ok (.Ok following, after)) :
    ValidOrigins input limits after ∧ Active after following.parent := by
  obtain ⟨occupied, node, stored, kind⟩ := active.resolve_left unfinished
  unfold parse.Index.step at stepped
  obtain ⟨skipped, _, stepped⟩ := (bound_ok _ _ _).mp stepped
  cases skipped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at stepped
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (bound_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bound_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bound_ok _ _ _).mp stepped
    split at stepped
    · exact close_preserves valid occupied stored kind stepped
    · cases phase : cursor.phase <;> rw [phase] at stepped
      · exact child_preserves valid occupied stored kind stepped
      · exact child_preserves valid occupied stored kind stepped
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
          exact ⟨valid, active⟩

section

unseal Result

private theorem success_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain ordered holds returns
  exact holds _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem
    (c := chain) (value := value) ordered returns) rfl

end

private theorem loop_origins {capacity : Usize} (input : Slice U8) (limits : Limits)
    (index : parse.Index capacity) (cursor : parse.Cursor) (final : parse.Index capacity)
    (valid : ValidOrigins input limits index) (active : Active index cursor.parent)
    (decoded : parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
      limits.string_bytes_max .Alternate index cursor = ok (.Ok final)) : ValidOrigins input limits final := by
  revert index cursor final valid active decoded
  apply parse.decode_loop.fixpoint_induct
    (motive := fun run => ∀ index cursor final, ValidOrigins input limits index → Active index cursor.parent →
      run index cursor = ok (.Ok final) → ValidOrigins input limits final)
  · repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i index cursor final valid active
    apply Lean.Order.admissible_apply (x := index)
      (P := fun _ (loop : parse.Cursor → Result (core.result.Result (parse.Index capacity)
        fictionet_proto_json.Error)) => loop cursor = ok (.Ok final) → ValidOrigins input limits final)
    apply Lean.Order.admissible_apply (x := cursor)
      (P := fun _ (call : Result (core.result.Result (parse.Index capacity)
        fictionet_proto_json.Error)) => call = ok (.Ok final) → ValidOrigins input limits final)
    apply success_admissible
  · intro recur ih index cursor final valid active returned
    dsimp only at returned
    split at returned
    · unfold parse.finish at returned
      obtain ⟨skipped, _, returned⟩ := (bound_ok _ _ _).mp returned
      cases skipped with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at returned
      | Ok finish =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at returned
        split at returned
        · have same : index = final := core.result.Result.Ok.inj (ok_injective returned)
          exact same ▸ valid
        · simp at returned
    · rename_i unfinished
      obtain ⟨⟨stepped, after⟩, step, returned⟩ := (bound_ok _ _ _).mp returned
      dsimp only [uncurry] at returned
      cases stepped with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at returned
      | Ok following =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at returned
        obtain ⟨retained, nextActive⟩ := step_preserves valid active unfinished step
        exact ih after following final retained nextActive returned

private theorem index_origins {capacity : Usize} {input : Slice U8} {limits : Limits}
    {index : parse.Index capacity}
    (decoded : parse.decode capacity input limits .Alternate = ok (.Ok index)) : ValidOrigins input limits index := by
  unfold parse.decode at decoded
  dsimp only at decoded
  split at decoded
  · simp at decoded
  · obtain ⟨skipped, _, decoded⟩ := (bound_ok _ _ _).mp decoded
    cases skipped with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decoded
      obtain ⟨parsed, readRoot, decoded⟩ := (bound_ok _ _ _).mp decoded
      cases parsed with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
      | Ok root =>
        simp only [bind_ok] at decoded
        obtain ⟨⟨pushed, after⟩, push, decoded⟩ := (bound_ok _ _ _).mp decoded
        dsimp only [uncurry] at decoded
        cases pushed with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
        | Ok slot =>
          simp only [bind_ok] at decoded
          obtain ⟨cursor, enter, loop⟩ := (bound_ok _ _ _).mp decoded
          let empty : parse.Index capacity := ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩
          have validEmpty : ValidOrigins input limits empty := by
            constructor
            · exact Nat.zero_le _
            all_goals simp [empty]
          obtain ⟨rootRead, unnamed, noParent⟩ := value_read readRoot
          have initialized := validEmpty.append rootRead (fun _ => ⟨noParent, unnamed⟩)
            (by intro impossible; change 0 < 0 at impossible; omega) push
          have slotZero : slot = 0#usize := (append_result push).1
          have entered : parse.enter slot root 0#usize = ok cursor := by simpa [slotZero] using enter
          have active := entered_active push (.inl noParent) entered
          exact loop_origins input limits after cursor index initialized active loop

/-- Every successful translated general JSON decoder run records the
actual lexer reads for its scalar values and member names. Every nonroot
node has a valid, strictly earlier container parent. -/
theorem decoded_origins {capacity : Usize} {input : Slice U8} {limits : Limits}
    {document : Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ValidOrigins input limits document.index := by
  unfold fictionet_proto_json.decode decode_with at decoded
  obtain ⟨parsed, read, decoded⟩ := (bound_ok _ _ _).mp decoded
  cases parsed with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
  | Ok index =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decoded
    have result := core.result.Result.Ok.inj (ok_injective decoded)
    rw [← result]
    exact index_origins read

end JoseJsonLexemes
