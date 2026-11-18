module

public import JsonProtoSpec.ParserReads
public import JsonProtoSpec.PredecessorCost
import all JsonProtoSpec.ParserBounds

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
  unfold parse.enter parse.enter_parts
  cases kind : node.kind
  case Object | Array =>
    have room := enough (by simp [kind])
    exact WP.spec_bind (Usize.add_spec (x := depth) (y := 1#usize) (by scalar_tac)) (by simp)
  all_goals simp

theorem push_total {capacity : Usize} (index : parse.Index capacity) (node : Node) :
    WP.spec (parse.Index.push index node) (fun _ => True) := by
  by_cases room : index.len.val < capacity.val
  · obtain ⟨_, pushed, _, _, _⟩ := push_room index node room
    simp [pushed]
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
  obtain ⟨slotEq, _, _, _, previousReads⟩ := push_reads pushed
  have prior := (before.2 owner parent occupied parentRead).2.2
  by_cases isObject : parent.kind = .Object
  · simp only [ContainerMembers, isObject] at prior
    obtain ⟨members, object, _⟩ := prior
    have count : parent.members.val < slot.val := by rw [slotEq, object.count]; exact object.count_lt occupied
    obtain ⟨nameStart, nameRead, _⟩ := child_prefix_name isObject prefixRead
    obtain ⟨actual, quoted, _⟩ := (string_progress nameRead).2.2
    obtain ⟨bodyStart, key, advance, decoded, _⟩ := quoted.name_budget
    rw [← nameStart] at advance
    have chain := object.chain.after_push (fun entry member => (object.owned entry member).2.1) pushed
    have staged : ObjectMembers input intermediate owner parent members := by
      have proof := push_reads pushed
      refine ⟨chain, object.last, object.count, object.ordered, ?_⟩
      intro entry contains
      obtain ⟨after, used, node, read, owner⟩ := object.owned entry contains
      have now : entry.1.val < intermediate.len.val := by have advanced := proof.2.1; omega
      exact ⟨after, now, node, previousReads entry.1 node used read, owner⟩
    have result := child_predecessor_eval isObject staged advance decoded mode
    refine ⟨count, _, result, ?_⟩
    intro previous found present
    rw [found] at result
    obtain ⟨front, back, split, selected, _, _, _⟩ :=
      child_predecessor_split isObject chain object.last object.ordered advance decoded result
    have nonempty : front ≠ [] := by
      intro empty
      rw [empty] at selected
      exact present selected
    let entry := front.getLast nonempty
    have chosen : previous = entry.1 := by
      simpa [lastMemberSlot, List.getLast?_eq_some_getLast nonempty, entry] using selected
    have listed : entry ∈ members := by
      rw [split]
      exact List.mem_append_left _ (List.getLast_mem nonempty)
    obtain ⟨after, used, node, read, _⟩ := object.owned entry listed
    exact chosen.symm ▸ ⟨after, slotEq.symm ▸ used, node, previousReads entry.1 node used read⟩
  · have array := (nonobject_members isObject).mp prior
    refine ⟨slotEq.symm ▸ array.1, .Ok parent.last,
      nonobject_predecessor_eval input intermediate parent nameSpan mode isObject, ?_⟩
    intro previous chosen present
    have equality : parent.last = previous := core.result.Result.Ok.inj chosen
    subst previous
    have tail := array.terminal
    rw [ite_eq_right present] at tail
    obtain ⟨after, used, node, read, _⟩ := tail.1
    exact ⟨after, slotEq.symm ▸ used, node, previousReads parent.last node used read⟩

/-- Child processing reaches a typed Rust result, including malformed
prefixes, full storage, and a failed ordering or duplicate-name check. -/
theorem child_total {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {cursor : parse.Cursor} (position : Usize) (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (before : IndexMembers input index limits.object_members_max.val)
    (cursorValid : CursorValid index limits.depth_max cursor) (openContainer : cursor.parent ≠ NO_NODE) :
    WP.spec (parse.Index.child index input cursor position limits mode) (fun _ => True) := by
  have occupied := cursorValid.1.occupied openContainer
  obtain ⟨parent, parentRead⟩ := node_room (index := index) (occupied.trans_le before.1)
  change Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent at parentRead
  unfold parse.Index.child
  rw [parentRead, bind_ok]
  obtain ⟨prefixResult, prefixRead, _⟩ := ok_value (child_prefix_total input parent position limits mode)
  rw [prefixRead, bind_ok]
  cases prefixResult with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok pair =>
    obtain ⟨start, nameSpan⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    dsimp only [uncurry]
    obtain ⟨parsed, partsRead, _⟩ := ok_value (value_parts_total input start cursor.depth limits mode)
    rw [partsRead, bind_ok]
    cases parsed with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok parts =>
      obtain ⟨kind, span⟩ := parts
      let node : Node := { Node.EMPTY with kind, span }
      have valueRead : parse.value input start cursor.depth limits mode = ok (.Ok node) := by
        simp [parse.value, partsRead, core.result.Result.Insts.CoreOpsTry.branch, node]
      simp only [bind_ok]
      let member := {node with «name» := nameSpan, parent := cursor.parent}
      obtain ⟨⟨reserved, index'⟩, pushed, _⟩ := ok_value (push_total index member)
      rw [push_parts_matches, pushed, bind_ok]
      dsimp only [uncurry]
      cases reserved with
      | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok slot =>
        simp only [bind_ok]
        have ⟨count, chosen, predecessorRead, earlier⟩ :=
          predecessor_after_push before occupied parentRead prefixRead pushed
        rw [predecessor_snapshot, predecessorRead, bind_ok]
        cases chosen with
        | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok previous =>
          simp only [bind_ok]
          obtain ⟨slotEq, _, _, stored, beforeReads⟩ := push_reads pushed
          have parentBefore : cursor.parent.val < slot.val := slotEq.symm ▸ occupied
          have stillThere := beforeReads cursor.parent parent occupied parentRead
          apply WP.spec_bind (link_total stillThere stored parentBefore count (earlier previous rfl))
          intro finished _
          have entered := enter_total (slot := slot) valueRead cursorValid.2 nameSpan cursor.parent
          unfold parse.enter at entered
          apply WP.spec_bind entered
          simp

end JsonProtoSpec.Runtime
