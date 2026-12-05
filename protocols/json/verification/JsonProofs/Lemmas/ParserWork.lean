module

public import JsonProofs.Lemmas.ParserTotal

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A completed outer parser trace has at most one continuation per unread
byte, plus its final finish or refusal attempt. This includes bad inputs. -/
theorem decode_loop_attempt_bound {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor)
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (within : cursor.position.val ≤ input.length) :
    ∃ result count ending last,
      parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
        limits.string_bytes_max mode index cursor = ok result ∧
      ParserSteps input limits mode index cursor count ending last ∧
      count + 1 ≤ input.length - cursor.position.val + 1 ∧
      ((last.parent = NO_NODE ∧ parse.finish input ending last.position mode = ok result) ∨
        (last.parent ≠ NO_NODE ∧ ∃ error refused,
          parse.Index.step ending input last limits mode = ok (.Err error, refused) ∧ result = .Err error)) := by
  obtain ⟨result, returned, _⟩ := ok_value (decode_loop_total input limits mode index cursor before valid within)
  obtain ⟨count, ending, last, trace, stops⟩ := decode_loop_trace input limits mode index cursor result within returned
  obtain ⟨charges, lastIn⟩ := trace.bounded within
  exact ⟨result, count, ending, last, returned, trace, by omega, stops⟩

private theorem step_has_child_or_preserves_count {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} {cursor following : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    next.len = index.len ∨ ∃ position, parse.skip input cursor.position mode = ok (.Ok position) ∧
      parse.Index.child index input cursor position limits mode = ok (.Ok following, next) := by
  unfold parse.Index.step at step
  obtain ⟨skipped, skippedRead, step⟩ := (bind_returns _ _ _).mp step
  cases skipped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
    obtain ⟨_, _, step⟩ := (bind_returns _ _ _).mp step
    obtain ⟨_, _, step⟩ := (bind_returns _ _ _).mp step
    obtain ⟨token, _, step⟩ := (bind_returns _ _ _).mp step
    split at step
    · exact .inl (close_progress step).1
    · cases phase : cursor.phase <;> rw [phase] at step
      · exact .inr ⟨position, skippedRead, step⟩
      · exact .inr ⟨position, skippedRead, step⟩
      · dsimp only at step
        split at step
        · cases congrArg Prod.fst (ok_injective step)
        · obtain ⟨_, _, returned⟩ := (bind_returns _ _ _).mp step
          exact .inl (congrArg (fun value => Prod.snd value |>.len) (ok_injective returned)).symm

/-- Logical work charged for the member-name comparisons of a successful
step. Array items, delimiters and commas require no name comparisons. -/
inductive StepNameWork {capacity : Usize} (input : Slice U8) (index next : parse.Index capacity)
    (cursor following : parse.Cursor) (limits : fictionet_proto_json.Limits) (mode : Spelling) : Nat → Prop where
  | noChild (unchanged : next.len = index.len) : StepNameWork input index next cursor following limits mode 0
  | array (read : readNode index cursor.parent = ok parent) (nonobject : parent.kind ≠ .Object)
      (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
      StepNameWork input index next cursor following limits mode 0
  | object {node : Node} (read : readNode index cursor.parent = ok parent) (kind : parent.kind = .Object)
      (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next))
      (model : ObjectMembers input intermediate cursor.parent parent members)
      (pushed : parse.Index.push index {node with «name» := nameSpan, parent := cursor.parent} =
        ok (.Ok slot, intermediate))
      (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
      (advance : nameSpan.start + 1#usize = ok bodyStart) (decoded : NameScalars input bodyStart key)
      (chosen : parse.child_predecessor input intermediate parent nameSpan mode = ok (.Ok previous)) :
      StepNameWork input index next cursor following limits mode (predecessorRounds key mode members)

private theorem step_name_work {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (openContainer : cursor.parent ≠ NO_NODE)
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    ∃ work, StepNameWork input index next cursor following limits mode work ∧
      work ≤ (min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1) := by
  rcases step_has_child_or_preserves_count step with fixed | ⟨position, skipped, adds⟩
  · exact ⟨0, .noChild fixed, Nat.zero_le _⟩
  obtain ⟨parent, start, nameSpan, node, slot, intermediate, previous,
    parentRead, prefixRead, nodeRead, pushed, chosen, _, _⟩ := child_stages adds
  by_cases isObject : parent.kind = .Object
  · have parentUsed := valid.1.occupied openContainer
    obtain ⟨first, last, count, sibling, _⟩ := value_empty_member_links nodeRead
    have staged := before.after_push pushed first last count sibling (.inr parentUsed)
    obtain ⟨_, advanced, _, _, oldRead⟩ := push_reads pushed
    have used : cursor.parent.val < intermediate.len.val := by omega
    have found := oldRead cursor.parent parent parentUsed parentRead
    have object := (staged.2 cursor.parent parent used found).2.2
    simp only [ContainerMembers, isObject] at object
    obtain ⟨members, model, countBound⟩ := object
    obtain ⟨atName, nameRead, _⟩ := child_prefix_name isObject prefixRead
    obtain ⟨actual, quoted, _⟩ := (string_progress nameRead).2.2
    obtain ⟨bodyStart, key, advance, decoded, size⟩ := quoted.name_budget
    rw [← atName] at advance
    refine ⟨_, .object parentRead isObject skipped adds model pushed prefixRead advance decoded chosen,
      (predecessorRounds_bound key mode members).trans ?_⟩
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_min.mpr ⟨model.chain.capacity_bound, countBound⟩) 1)
      (Nat.add_le_add_right size 1)
  · exact ⟨0, .array parentRead isObject skipped adds, Nat.zero_le _⟩

/-- Assign a comparison count to each continuation in a bounded parser trace. -/
inductive ParserNameWork {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : parse.Index capacity → parse.Cursor → Nat → parse.Index capacity → parse.Cursor → Prop where
  | stopped : ParserNameWork input limits mode index cursor 0 index cursor
  | continued (openContainer : cursor.parent ≠ NO_NODE)
      (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (work : StepNameWork input index next cursor following limits mode current)
      (rest : ParserNameWork input limits mode next following later ending finalCursor) :
      ParserNameWork input limits mode index cursor (current + later) ending finalCursor

theorem ParserSteps.name_work {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {index ending : parse.Index capacity} {cursor last : parse.Cursor}
    (trace : ParserSteps input limits mode index cursor count ending last)
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) :
    ∃ work, ParserNameWork input limits mode index cursor work ending last ∧
      work ≤ count * ((min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1)) := by
  induction trace with
  | stopped => exact ⟨0, .stopped, Nat.zero_le _⟩
  | continued openContainer step _ ih =>
    obtain ⟨current, charged, bounded⟩ := step_name_work before valid openContainer step
    obtain ⟨after, nextValid⟩ := step_members before valid openContainer step
    obtain ⟨later, rest, laterBound⟩ := ih after nextValid
    refine ⟨current + later, .continued openContainer step charged rest, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- On a successful document run, the total logical number of scalar
comparison rounds is bounded by the source size times a per-name limit. -/
theorem document_name_work_bound {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    ∃ index first last work,
      ParserNameWork input limits mode index first work document.index last ∧
      work ≤ input.length * ((min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1)) := by
  obtain ⟨_, _, _, index, cursor, _, read, pushed, entered, loop⟩ :=
    decode_initial_stages (document_parse_result decoded).2.2
  obtain ⟨initialized, valid, within⟩ := initialized_parser read pushed entered
  obtain ⟨count, ending, last, trace, stops⟩ :=
    decode_loop_trace input limits mode index cursor (.Ok document.index) within loop
  rcases stops with ⟨_, finished⟩ | ⟨_, _, _, _, refused⟩
  · obtain ⟨work, charged, bounded⟩ := trace.name_work initialized valid
    obtain ⟨consumed, lastIn⟩ := trace.bounded within
    have countBound : count ≤ input.length := by omega
    exact ⟨index, cursor, last, work, finish_preserves_index finished ▸ charged,
      bounded.trans (Nat.mul_le_mul_right _ countBound)⟩
  · cases refused

end JsonProtoSpec.Runtime
