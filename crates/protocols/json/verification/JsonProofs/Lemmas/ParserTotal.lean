module

public import JsonProofs.Lemmas.ParserChildTotal

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem close_total {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {cursor : parse.Cursor} {position : Usize} {node : Node}
    (read : readNode index cursor.parent = ok node) (within : position.val < input.length)
    (positive : 0 < cursor.depth.val) :
    WP.spec (parse.Index.close index cursor position) (fun _ => True) := by
  by_cases isNext : cursor.phase = .Next
  · rw [close_next_err index cursor position isNext]
    simp
  · obtain ⟨ending, endAdv, _⟩ := ok_value (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    obtain ⟨nextDepth, depthSub, _⟩ := ok_value (Usize.sub_spec (x := cursor.depth) (y := 1#usize) (by scalar_tac))
    rw [close_eq_of_ready isNext endAdv read depthSub]
    simp

/-- A step on a reachable open container returns another cursor or a
protocol refusal. Its indexing and arithmetic cannot trap or diverge. -/
theorem step_total {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {cursor : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (openContainer : cursor.parent ≠ NO_NODE) :
    WP.spec (parse.Index.step index input cursor limits mode) (fun _ => True) := by
  have occupied := valid.1.occupied openContainer
  obtain ⟨node, read⟩ := node_room (index := index) (occupied.trans_le before.1)
  obtain ⟨spaces, skipped, _⟩ := ok_value (skip_spec input cursor.position mode)
  cases spaces with
  | Err error =>
    rw [step_eq_at_skip_err skipped]
    simp
  | Ok position =>
    obtain ⟨token, readByte, _⟩ := ok_value (parser_byte_spec input position)
    by_cases isClose : token = closeDelimiter node.kind
    · have nonzero : closeDelimiter node.kind ≠ 0#u8 := by cases node.kind <;> decide
      rw [step_close_eq skipped read readByte isClose]
      exact close_total read (byte_in_bounds readByte (isClose ▸ nonzero)) (valid.1.exit openContainer read).1
    · cases phase : cursor.phase with
      | First =>
        rw [step_child_eq skipped read readByte isClose (Or.inl phase)]
        exact child_total position limits mode before valid openContainer
      | Next =>
        rw [step_child_eq skipped read readByte isClose (Or.inr phase)]
        exact child_total position limits mode before valid openContainer
      | After =>
        by_cases comma : token = 44#u8
        · subst comma
          have inside := byte_in_bounds readByte (by decide)
          obtain ⟨nextPos, adv, _⟩ := ok_value (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
          rw [step_comma_eq skipped read readByte phase adv]
          simp
        · rw [step_syntax_err_eq skipped read readByte isClose phase comma]
          simp

/-- The translated outer loop has a finite trace on every reachable cursor. -/
theorem decode_loop_trace_exists {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor)
    (before : IndexMembers input index limits.object_members_max.val) (valid : CursorValid index limits.depth_max cursor)
    (within : cursor.position.val ≤ input.length) :
    ∃ result, DecodeLoopTrace input limits mode index cursor result := by
  induction rank : input.length - cursor.position.val using Nat.strong_induction_on
      generalizing index cursor with
  | h remaining ih =>
    by_cases atRoot : cursor.parent = NO_NODE
    · obtain ⟨res, fin, _⟩ := ok_value (finish_total input index cursor.position mode)
      exact ⟨res, .done atRoot fin⟩
    · obtain ⟨⟨result, next⟩, stepped, _⟩ := ok_value (step_total before valid atRoot)
      cases result with
      | Err error =>
        exact ⟨.Err error, .step_err atRoot stepped⟩
      | Ok following =>
        obtain ⟨after, nextValid⟩ := step_members before valid atRoot stepped
        obtain ⟨advances, bounded⟩ := step_position_progress within stepped
        have decreases : input.length - following.position.val < remaining := by omega
        obtain ⟨res, tail⟩ := ih _ decreases next following after nextValid bounded rfl
        exact ⟨res, .step_ok atRoot stepped tail⟩

private theorem parse_total (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : WP.spec (parse.decode capacity input limits mode) (fun _ => True) := by
  apply decode_spec_of_rank
    (Inv := fun index cursor =>
      IndexMembers input index limits.object_members_max.val ∧
      CursorValid index limits.depth_max cursor ∧
      cursor.position.val ≤ input.length)
    (rank := fun _ cursor => input.length - cursor.position.val)
  · intro _; trivial
  · intro _ root _ _ _ _ _ read pushed entered
    exact initialized_parser read pushed entered
  · intro _ root _ _ read container
    have room := value_depth_room read (Nat.zero_le _) container
    have maxBound : limits.depth_max.val ≤ Usize.max := by scalar_tac
    omega
  · intro index cursor _ _
    exact finish_total input index cursor.position mode
  · intro index cursor ⟨before, valid, within⟩ openContainer
    have stepSpec := step_total (mode := mode) before valid openContainer
    obtain ⟨⟨res, next⟩, stepped, _⟩ := ok_value stepSpec
    rw [stepped, WP.spec_ok]
    cases res with
    | Err _ => trivial
    | Ok following =>
      obtain ⟨after, nextValid⟩ := step_members before valid openContainer stepped
      obtain ⟨advances, bounded⟩ := step_position_progress within stepped
      exact ⟨⟨after, nextValid, bounded⟩, by omega⟩

/-- Each public spelling mode returns a document or an explicit Rust error
on every input and configuration, including zero capacities. -/
theorem decode_total (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) :
    ∃ result, decode_with capacity input limits mode = ok result := by
  obtain ⟨result, returned, _⟩ := ok_value (decode_with_total (parse_total capacity input limits mode))
  exact ⟨result, returned⟩

end JsonProtoSpec.Runtime
