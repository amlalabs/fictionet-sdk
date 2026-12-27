module

public import JsonProofs.Lemmas.IndexMembers

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A row's value opener backed by an actual read from the parser input. -/
structure ValueOrigin (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (node : Node) (depth : Usize) (parsed : Node) : Prop where
  read : parse.value input node.span.start depth limits mode = ok (.Ok parsed)
  kind : parsed.kind = node.kind
  ending : node.kind ≠ .Object → node.kind ≠ .Array → parsed.span.end = node.span.end

/-- A row's value opener and optional member name are backed by actual reads
from the parser input. Scalar spans stay exact after the structural updates. -/
structure OpeningOrigin (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (node : Node) : Prop where
  value : ∃ depth parsed, ValueOrigin input limits mode node depth parsed
  nameSpan : node.name.start = node.name.end ∨
    (node.name.end.val < node.span.start.val ∧ parse.string input node.name.start limits mode = ok (.Ok node.name.end))
  childless : node.kind ≠ .Object → node.kind ≠ .Array → node.first = NO_NODE

/-- Exactly the children of objects have name spans. Root rows and array
elements have an empty name span. -/
structure NamePlacement {capacity : Usize} (index : parse.Index capacity) (node : Node) : Prop where
  root : node.parent = NO_NODE → node.name.start = node.name.end
  child : ∀ parent, readNode index node.parent = ok parent →
    (node.name.start ≠ node.name.end ↔ parent.kind = .Object)

def IndexOrigins {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) : Prop :=
  ∀ slot node, slot.val < index.len.val → readNode index slot = ok node →
    OpeningOrigin input limits mode node ∧ NamePlacement index node

private theorem read_sentinel_impossible {capacity : Usize} {index : parse.Index capacity} {node : Node}
    (read : readNode index NO_NODE = ok node) : False := by
  have inside := (List.getElem?_eq_some_iff.mp (index_lookup_value read)).1
  have room : NO_NODE.val < capacity.val := by simpa using inside
  exact slot_not_sentinel_of_lt room rfl

theorem OpeningOrigin.transport {input : Slice U8} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {prior next : Node} (origin : OpeningOrigin input limits mode prior) (opening : SameOpening prior next)
    (sameName : next.name = prior.name) : OpeningOrigin input limits mode next := by
  constructor
  · obtain ⟨depth, parsed, vo⟩ := origin.value
    exact ⟨depth, parsed, {
      read := opening.start.symm ▸ vo.read
      kind := vo.kind.trans opening.kind.symm
      ending := fun notObject notArray => by
        have scalar := vo.ending (opening.kind ▸ notObject) (opening.kind ▸ notArray)
        exact scalar.trans (opening.ending (opening.kind ▸ notObject) (opening.kind ▸ notArray)).symm
    }⟩
  · simpa only [sameName, opening.start] using origin.nameSpan
  · intro notObject notArray
    have oldNotObject := opening.kind ▸ notObject
    have oldNotArray := opening.kind ▸ notArray
    exact (opening.first oldNotObject oldNotArray).trans (origin.childless oldNotObject oldNotArray)

theorem IndexOrigins.after_frame {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {edited : Usize}
    (prior : IndexOrigins input index limits mode) (members : IndexMembers input index membersMax)
    (frame : MemberFrame index next edited)
    (fresh : ∀ slot node, index.len.val ≤ slot.val → slot.val < next.len.val →
      readNode next slot = ok node → OpeningOrigin input limits mode node ∧ NamePlacement next node) :
    IndexOrigins input next limits mode := by
  intro slot node occupied loaded
  by_cases older : slot.val < index.len.val
  · obtain ⟨before, found⟩ := node_room (index := index) (older.trans_le members.1)
    obtain ⟨fr⟩ := frame.read slot before older found
    have same := ok_injective (loaded.symm.trans fr.read)
    subst same
    obtain ⟨origin, placement⟩ := prior slot before older found
    refine ⟨origin.transport fr.same_opening fr.same_name, ⟨?_, ?_⟩⟩
    · intro root
      exact fr.same_name ▸ placement.root (fr.same_parent.symm.trans root)
    · intro parent foundParent
      have occupiedParent : before.parent.val < index.len.val := by
        rcases (members.2 slot before older found).1 with sentinel | earlier
        · rw [fr.same_parent, sentinel] at foundParent
          exact (read_sentinel_impossible foundParent).elim
        · exact earlier.trans older
      obtain ⟨oldParent, oldRead⟩ := node_room (index := index) (occupiedParent.trans_le members.1)
      obtain ⟨pfr⟩ := frame.read before.parent oldParent occupiedParent oldRead
      rw [fr.same_parent] at foundParent
      have same := ok_injective (pfr.read.symm.trans foundParent)
      subst same
      simpa only [fr.same_name, pfr.same_opening.kind] using placement.child oldParent oldRead
  · exact fresh slot node (by omega) occupied loaded

private theorem read_value_origin {input : Slice U8} {start depth : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {node : Node} (read : parse.value input start depth limits mode = ok (.Ok node)) :
    parse.value input node.span.start depth limits mode = ok (.Ok node) := by
  have same := congrArg (fun row : Node => row.span.start) (value_progress read).1
  change node.span.start = start at same
  rwa [same]

theorem OpeningOrigin.root {input : Slice U8} {start depth : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {node : Node} (read : parse.value input start depth limits mode = ok (.Ok node)) :
    OpeningOrigin input limits mode node :=
  { value := ⟨depth, node, { read := read_value_origin read, kind := rfl, ending := fun _ _ => rfl }⟩
    nameSpan := .inl (by
      rw [(value_progress read).1]
      exact Node_EMPTY_name_start.trans Node_EMPTY_name_end.symm)
    childless := fun _ _ => by
      rw [(value_progress read).1]
      exact Node_EMPTY_first }

theorem OpeningOrigin.child {input : Slice U8} {start position depth : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {node parent : Node} {nameSpan : Span} {owner : Usize}
    (read : parse.value input start depth limits mode = ok (.Ok node))
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan))) :
    OpeningOrigin input limits mode {node with «name» := nameSpan, parent := owner} :=
  { value := ⟨depth, node, { read := read_value_origin read, kind := rfl, ending := fun _ _ => rfl }⟩
    nameSpan := by
      by_cases object : parent.kind = .Object
      · obtain ⟨starts, quoted, _, separated⟩ := child_prefix_read object prefixRead
        have valueStart := congrArg (fun row : Node => row.span.start) (value_progress read).1
        change node.span.start = start at valueStart
        exact .inr ⟨valueStart.symm ▸ separated, starts ▸ quoted⟩
      · rw [child_prefix_non_object input parent position limits mode object] at prefixRead
        have noName : nameSpan = parse.NO_NAME :=
          (congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective prefixRead))).symm
        exact .inl (by rw [noName, parse_NO_NAME_start, parse_NO_NAME_end])
    childless := fun _ _ => by
      rw [(value_progress read).1]
      exact Node_EMPTY_first }

theorem child_prefix_has_name {input : Slice U8} {position start : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {span : Span}
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    span.start ≠ span.end ↔ parent.kind = .Object := by
  by_cases object : parent.kind = .Object
  · have ⟨whereAt, quoted, _⟩ := child_prefix_name object prefixRead
    have different : span.start.val < span.end.val := by rw [whereAt]; exact (string_progress quoted).1
    exact iff_of_true (fun equal => by rw [equal] at different; omega) object
  · rw [child_prefix_non_object input parent position limits mode object] at prefixRead
    have noName : span = parse.NO_NAME :=
      (congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective prefixRead))).symm
    exact iff_of_false (by rw [noName, parse_NO_NAME_start, parse_NO_NAME_end]; exact not_not.mpr rfl) object

theorem IndexOrigins.root_push {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {start slot : Usize} {root : Node} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (read : parse.value input start 0#usize limits mode = ok (.Ok root))
    (pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index)) :
    IndexOrigins input index limits mode := by
  have pr := push_reads pushed
  have length : index.len.val = 1 := by simpa [emptyIndex] using pr.len_val
  have slotEq : slot = 0#usize := pr.slot_eq
  intro row node occupied loaded
  have atRoot : row = slot := by
    apply UScalar.eq_of_val_eq
    rw [slotEq]
    change row.val = 0
    omega
  subst row
  have same := ok_injective (pr.read_new.symm.trans loaded)
  subst node
  have origin := OpeningOrigin.root read
  have fields := (value_progress read).1
  have nameless : root.name.start = root.name.end := by
    rw [fields]
    exact Node_EMPTY_name_start.trans Node_EMPTY_name_end.symm
  have parent : root.parent = NO_NODE := by
    rw [fields]
    exact Node_EMPTY_parent
  refine ⟨origin, ⟨fun _ => nameless, ?_⟩⟩
  intro parentRow foundParent
  rw [parent] at foundParent
  exact (read_sentinel_impossible foundParent).elim

end JsonProtoSpec.Runtime
