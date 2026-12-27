module

public import JsonProofs.Lemmas.ParserTotal

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Bounded outer-loop attempt count for any reachable parser state,
including inputs that end in refusal. -/
structure DecodeLoopAttemptBound {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (index : parse.Index capacity) (cursor : parse.Cursor) where
  result : core.result.Result (parse.Index capacity) fictionet_proto_json.Error
  count : Nat
  ending : parse.Index capacity
  last : parse.Cursor
  loop_trace : DecodeLoopTrace input limits mode index cursor result
  steps : ParserSteps input limits mode index cursor count ending last
  bound : count + 1 ≤ input.length - cursor.position.val + 1
  stop : ParserStop input limits mode ending last result

/-- A completed outer parser trace has at most one continuation per unread
byte, plus its final finish or refusal attempt. This includes bad inputs. -/
theorem decode_loop_attempt_bound {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor)
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (within : cursor.position.val ≤ input.length) :
    Nonempty (DecodeLoopAttemptBound input limits mode index cursor) := by
  obtain ⟨result, loopTrace⟩ := decode_loop_trace_exists input limits mode index cursor before valid within
  obtain ⟨tr⟩ := decode_loop_trace input limits mode index cursor result loopTrace
  obtain ⟨charges, lastIn⟩ := tr.steps.bounded within
  exact ⟨{
    result := result
    count := tr.count
    ending := tr.ending
    last := tr.finalCursor
    loop_trace := loopTrace
    steps := tr.steps
    bound := by omega
    stop := tr.stop
  }⟩

private theorem step_has_child_or_preserves_count {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} {cursor following : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    next.len = index.len ∨ ∃ position, parse.skip input cursor.position mode = ok (.Ok position) ∧
      parse.Index.child index input cursor position limits mode = ok (.Ok following, next) := by
  cases step_ok_of_eval step with
  | close _ _ _ _ _ _ _ closed =>
    exact .inl (close_progress closed).1
  | child position _ _ skipped _ _ _ _ added =>
    exact .inr ⟨position, skipped, added⟩
  | comma _ _ _ _ _ _ _ _ _ _ _ unchanged =>
    exact .inl (congrArg parse.Index.len unchanged)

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
  obtain ⟨st⟩ := child_stages adds
  by_cases isObject : st.parent.kind = .Object
  · have parentUsed := valid.1.occupied openContainer
    have emptyLinks := value_empty_member_links st.parsed
    have staged := before.after_push st.pushed emptyLinks.first emptyLinks.last emptyLinks.count
      emptyLinks.next (.inr parentUsed)
    have pr := push_reads st.pushed
    have used : cursor.parent.val < st.staged.len.val := by have := pr.len_val; omega
    have found := pr.read_old cursor.parent st.parent parentUsed st.parent_read
    have object := (staged.2 cursor.parent st.parent used found).2.2
    simp only [ContainerMembers, isObject] at object
    obtain ⟨members, model, countBound⟩ := object
    obtain ⟨atName, nameRead, _⟩ := child_prefix_name isObject st.prefix_read
    obtain ⟨actual, ⟨quoted⟩, _⟩ := (string_progress nameRead).2.2
    obtain ⟨nb⟩ := quoted.name_budget
    have advance : st.nameSpan.start + 1#usize = ok nb.first := atName.symm ▸ nb.advance
    refine ⟨_, .object st.parent_read isObject skipped adds model st.pushed st.prefix_read
      advance nb.names st.predecessor, (predecessorRounds_bound nb.chars mode members).trans ?_⟩
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_min.mpr ⟨model.chain.capacity_bound, countBound⟩) 1)
      (Nat.add_le_add_right nb.bounded 1)
  · exact ⟨0, .array st.parent_read isObject skipped adds, Nat.zero_le _⟩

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

/-- Total scalar-comparison work bound for a successful document decode. -/
structure DocumentNameWorkBound {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (document : fictionet_proto_json.Document capacity) where
  index : parse.Index capacity
  first : parse.Cursor
  last : parse.Cursor
  work : Nat
  charged : ParserNameWork input limits mode index first work document.index last
  bound : work ≤ input.length *
    ((min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1))

/-- On a successful document run, the total logical number of scalar
comparison rounds is bounded by the source size times a per-name limit. -/
theorem document_name_work_bound {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    Nonempty (DocumentNameWorkBound input limits mode document) := by
  obtain ⟨rootSt⟩ := decode_initial_stages (document_parse_result decoded).2.2
  obtain ⟨initialized, valid, within⟩ := initialized_parser rootSt.parsed rootSt.pushed rootSt.entered
  obtain ⟨tr⟩ := decode_loop_trace input limits mode rootSt.index rootSt.cursor (.Ok document.index) rootSt.trace
  cases tr.stop with
  | finished _ finished =>
    obtain ⟨work, charged, bounded⟩ := tr.steps.name_work initialized valid
    obtain ⟨consumed, lastIn⟩ := tr.steps.bounded within
    have countBound : tr.count ≤ input.length := by omega
    exact ⟨{
      index := rootSt.index
      first := rootSt.cursor
      last := tr.finalCursor
      work := work
      charged := Eq.mp (congrArg
        (fun idx => ParserNameWork input limits mode rootSt.index rootSt.cursor work idx tr.finalCursor)
        (finish_preserves_index finished).symm) charged
      bound := bounded.trans (Nat.mul_le_mul_right _ countBound)
    }⟩
  | refused _ _ _ _ eqErr => cases eqErr

end JsonProtoSpec.Runtime
