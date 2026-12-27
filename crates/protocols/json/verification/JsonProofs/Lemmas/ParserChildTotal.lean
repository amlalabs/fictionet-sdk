module

public import JsonProofs.Lemmas.ParserReads
public import JsonProofs.Lemmas.PredecessorCost
import all JsonProofs.Lemmas.ParserBounds

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Entering an accepted value within the configured depth bound returns
either its parent cursor or the newly opened container cursor. -/
theorem enter_total {input : Slice U8} {start depth slot : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {node : Node} (read : parse.value input start depth limits mode = ok (.Ok node))
    (bounded : depth.val ≤ limits.depth_max.val) (nameSpan : Span) (parent : Usize) :
    WP.spec (parse.enter slot {node with «name» := nameSpan, parent} depth) (fun _ => True) := by
  have enough := value_depth_room read bounded
  rw [enter_eq_enter_parts]
  apply enter_parts_total
  intro container
  have room := enough container
  have maxBound : limits.depth_max.val ≤ Usize.max := by scalar_tac
  omega

theorem push_total {capacity : Usize} (index : parse.Index capacity) (node : Node) :
    WP.spec (parse.Index.push index node) (fun _ => True) := by
  by_cases room : index.len.val < capacity.val
  · obtain ⟨pr⟩ := push_room index node room
    simp [pr.pushed]
  · simp [push_full index node (by omega)]

private theorem link_total {capacity : Usize} {index : parse.Index capacity}
    {owner slot previous : Usize} {parent member : Node}
    (parentRead : readNode index owner = ok parent) (slotRead : readNode index slot = ok member)
    (ownerBefore : owner.val < slot.val) (room : parent.members.val < slot.val)
    (predecessor : previous ≠ NO_NODE → owner.val < previous.val ∧ previous.val < slot.val ∧
      ∃ node, readNode index previous = ok node) :
    WP.spec (parse.Index.link index owner slot previous) (fun _ => True) := by
  obtain ⟨count, increments, _⟩ := ok_value
    (Usize.add_spec (x := parent.members) (y := 1#usize) (by scalar_tac))
  have different : slot ≠ owner := fun same => by rw [same] at ownerBefore; omega
  have known : ∃ node, (previous ≠ NO_NODE → readNode index previous = ok node) ∧
      (previous ≠ NO_NODE → previous ≠ owner ∧ previous ≠ slot) := by
    by_cases empty : previous = NO_NODE
    · exact ⟨Node.EMPTY, fun impossible => (impossible empty).elim, fun impossible => (impossible empty).elim⟩
    · obtain ⟨after, before, node, read⟩ := predecessor empty
      exact ⟨node, fun _ => read, fun _ => ⟨fun same => by rw [same] at after; omega,
        fun same => by rw [same] at before; omega⟩⟩
  obtain ⟨node, read, distinct⟩ := known
  simp [link_refines index owner slot previous count parent member node parentRead slotRead read
    different distinct increments]

private theorem ObjectMembers.after_reservation {capacity : Usize} {input : Slice U8}
    {index intermediate : parse.Index capacity} {parent member : Node} {owner slot : Usize}
    (object : ObjectMembers input index owner parent members)
    (pushed : parse.Index.push index member = ok (.Ok slot, intermediate)) :
    ObjectMembers input intermediate owner parent members := by
  have pr := push_reads pushed
  refine {
    chain := object.chain.after_push (fun entry included => (object.owned entry included).occupied) pushed
    last := object.last
    count := object.count
    ordered := object.ordered
    owned := fun entry contained => by
      obtain ⟨oi⟩ := (object.owned entry contained).info
      have := pr.len_val
      have := oi.occupied
      exact OwnedChild.of_info {
        after_owner := oi.after_owner
        occupied := by omega
        node := oi.node
        read := pr.read_old entry.1 oi.node oi.occupied oi.read
        parent := oi.parent
      }
  }

private theorem predecessor_after_push {capacity : Usize} {input : Slice U8}
    {index intermediate : parse.Index capacity} {owner slot position start : Usize}
    {parent member : Node} {nameSpan : Span} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (occupied : owner.val < index.len.val) (parentRead : readNode index owner = ok parent)
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
    (pushed : parse.Index.push index member = ok (.Ok slot, intermediate)) :
    parent.members.val < slot.val ∧ ∃ result,
      parse.child_predecessor input intermediate parent nameSpan mode = ok result ∧
      (∀ previous, result = .Ok previous → previous ≠ NO_NODE →
        owner.val < previous.val ∧ previous.val < slot.val ∧ ∃ node, readNode intermediate previous = ok node) := by
  have pr := push_reads pushed
  have prior := (before.2 owner parent occupied parentRead).2.2
  by_cases isObject : parent.kind = .Object
  · simp only [ContainerMembers, isObject] at prior
    obtain ⟨members, object, _⟩ := prior
    have count : parent.members.val < slot.val := by rw [pr.slot_eq, object.count]; exact object.count_lt occupied
    obtain ⟨nameStart, nameRead, _⟩ := child_prefix_name isObject prefixRead
    obtain ⟨actual, ⟨quoted⟩, _⟩ := (string_progress nameRead).2.2
    obtain ⟨nb⟩ := quoted.name_budget
    have advance : nameSpan.start + 1#usize = ok nb.first := nameStart.symm ▸ nb.advance
    have staged := object.after_reservation pushed
    have result := child_predecessor_eval isObject staged advance nb.names mode
    refine ⟨count, _, result, ?_⟩
    intro previous found present
    rw [found] at result
    obtain ⟨sp⟩ := child_predecessor_split isObject staged.chain object.last object.ordered
      advance nb.names result
    have nonempty : sp.front ≠ [] := by
      intro empty
      have sel := sp.chosen
      rw [empty] at sel
      exact present sel
    let entry := sp.front.getLast nonempty
    have chosen : previous = entry.1 := by
      simpa [lastMemberSlot, List.getLast?_eq_some_getLast nonempty, entry] using sp.chosen
    have listed : entry ∈ members := by
      rw [sp.split]
      exact List.mem_append_left _ (List.getLast_mem nonempty)
    obtain ⟨oi⟩ := (object.owned entry listed).info
    exact chosen.symm ▸ ⟨oi.after_owner, pr.slot_eq.symm ▸ oi.occupied, oi.node,
      pr.read_old entry.1 oi.node oi.occupied oi.read⟩
  · obtain ⟨array⟩ := (nonobject_members isObject).mp prior
    refine ⟨pr.slot_eq.symm ▸ array.count_lt, .Ok parent.last,
      nonobject_predecessor_eval input intermediate parent nameSpan mode isObject, ?_⟩
    intro previous chosen present
    have equality : parent.last = previous := core.result.Result.Ok.inj chosen
    subst previous
    have tail := array.terminal
    rw [ite_eq_right present] at tail
    obtain ⟨oi⟩ := tail.1.info
    exact ⟨oi.after_owner, pr.slot_eq.symm ▸ oi.occupied, oi.node,
      pr.read_old parent.last oi.node oi.occupied oi.read⟩

/-- Child processing reaches a typed Rust result, including malformed
prefixes, full storage, and a failed ordering or duplicate-name check. -/
theorem child_total {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {cursor : parse.Cursor} (position : Usize) (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (before : IndexMembers input index limits.object_members_max.val)
    (cursorValid : CursorValid index limits.depth_max cursor) (openContainer : cursor.parent ≠ NO_NODE) :
    WP.spec (parse.Index.child index input cursor position limits mode) (fun _ => True) := by
  have occupied := cursorValid.1.occupied openContainer
  obtain ⟨parent, parentRead⟩ := node_room (index := index) (occupied.trans_le before.1)
  obtain ⟨prefixResult, prefixRead, _⟩ := ok_value (child_prefix_total input parent position limits mode)
  cases prefixResult with
  | Err error =>
    rw [child_prefix_err_eq parentRead prefixRead]
    simp
  | Ok pair =>
    obtain ⟨start, nameSpan⟩ := pair
    obtain ⟨parsed, partsRead, _⟩ := ok_value (value_parts_total input start cursor.depth limits mode)
    cases parsed with
    | Err error =>
      rw [child_value_err_eq parentRead prefixRead partsRead]
      simp
    | Ok parts =>
      obtain ⟨kind, span⟩ := parts
      let node : Node := { Node.EMPTY with kind, span }
      have valueRead : parse.value input start cursor.depth limits mode = ok (.Ok node) :=
        value_eq_of_parts_ok partsRead
      let member := {node with «name» := nameSpan, parent := cursor.parent}
      obtain ⟨⟨reserved, index'⟩, pushed, _⟩ := ok_value (push_total index member)
      cases reserved with
      | Err error =>
        rw [child_push_err_eq parentRead prefixRead partsRead pushed]
        simp
      | Ok slot =>
        have ⟨count, chosen, predecessorRead, earlier⟩ :=
          predecessor_after_push before occupied parentRead prefixRead pushed
        cases chosen with
        | Err error =>
          rw [child_predecessor_err_eq parentRead prefixRead partsRead pushed predecessorRead]
          simp
        | Ok previous =>
          have pr := push_reads pushed
          have parentBefore : cursor.parent.val < slot.val := pr.slot_eq.symm ▸ occupied
          have stillThere := pr.read_old cursor.parent parent occupied parentRead
          obtain ⟨finished, linked, _⟩ :=
            ok_value (link_total stillThere pr.read_new parentBefore count (earlier previous rfl))
          obtain ⟨following, entered, _⟩ :=
            ok_value (enter_total (slot := slot) valueRead cursorValid.2 nameSpan cursor.parent)
          rw [child_eq_of_value_stages parentRead prefixRead valueRead pushed predecessorRead linked entered]
          simp

/-- Witness that a candidate member name is decoded, fresh in `members`, and
in canonical order when canonical mode is active. -/
structure MemberNameAllowed (input : Slice U8) (nameSpan : Span) (mode : Spelling)
    (members : List (Usize × List Char)) where
  first : Usize
  key : List Char
  advance : nameSpan.start + 1#usize = ok first
  decoded : NameScalars input first key
  absent : ∀ entry ∈ members, entry.2 ≠ key
  canonical_order : mode = .Canonical → ∀ entry ∈ members, NameBefore entry.2 key

/-- Result of linking a newly parsed child and entering its cursor state. -/
structure ChildReady {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (cursor : parse.Cursor) (position : Usize) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (node : Node) (nameSpan : Span) where
  following : parse.Cursor
  next : parse.Index capacity
  child : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)
  size : next.len.val = index.len.val + 1
  entered : parse.enter index.len {node with «name» := nameSpan, parent := cursor.parent} cursor.depth = ok following

/-- A grammatically valid child with available storage and a permissible
name is linked at the next free slot, and the cursor enters that value. -/
theorem child_ready {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {cursor : parse.Cursor} {position start : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent node : Node} {nameSpan : Span}
    (known : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (occupied : cursor.parent.val < index.len.val)
    (room : index.len.val < capacity.val) (parentRead : readNode index cursor.parent = ok parent)
    (identified : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
    (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
    (nameAllowed : parent.kind = .Object → ∀ members,
      ObjectMembers input index cursor.parent parent members →
      Nonempty (MemberNameAllowed input nameSpan mode members)) :
    Nonempty (ChildReady input index cursor position limits mode node nameSpan) := by
  let child := {node with «name» := nameSpan, parent := cursor.parent}
  obtain ⟨pRoom⟩ := push_room index child room
  have reserve : parse.Index.push index child = ok (.Ok index.len, pRoom.next) := pRoom.pushed
  have pr := push_reads reserve
  have selected : ∃ previous, parse.child_predecessor input pRoom.next parent nameSpan mode = ok (.Ok previous) := by
    by_cases isObject : parent.kind = .Object
    · have isKnown := (known.2 cursor.parent parent occupied parentRead).2.2
      simp only [ContainerMembers, isObject] at isKnown
      obtain ⟨members, object, _⟩ := isKnown
      obtain ⟨allowed⟩ := nameAllowed isObject members object
      exact child_predecessor_ready isObject (object.after_reservation reserve)
        allowed.advance allowed.decoded allowed.absent allowed.canonical_order
    · exact ⟨parent.last, nonobject_predecessor_eval input pRoom.next parent nameSpan mode isObject⟩
  obtain ⟨previous, chosen⟩ := selected
  obtain ⟨count, checked, lookup, prior⟩ := predecessor_after_push known occupied parentRead identified reserve
  have checkedOk := ok_injective (lookup.symm.trans chosen)
  have readParent := pr.read_old cursor.parent parent occupied parentRead
  obtain ⟨next, linked, _⟩ := ok_value (link_total readParent pr.read_new occupied count (prior previous checkedOk))
  obtain ⟨following, entered, _⟩ := ok_value (enter_total parsed valid.2 nameSpan cursor.parent)
  have size := link_preserves_length linked
  exact ⟨{
    following := following
    next := next
    child := child_eq_of_value_stages parentRead identified parsed reserve chosen linked entered
    size := by rw [size]; exact pr.len_val
    entered := entered
  }⟩

end JsonProtoSpec.Runtime
