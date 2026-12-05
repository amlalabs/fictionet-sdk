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
  unfold parse.Index.close
  cases cursor.phase <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  case Next => simp
  all_goals
    apply WP.spec_bind (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    intro ending _
    rw [mutable_lookup index.nodes cursor.parent node read, bind_ok]
    dsimp only [uncurry]
    rw [lookup_set_same read {node with span := {node.span with «end» := ending}}, bind_ok]
    exact WP.spec_bind (Usize.sub_spec (x := cursor.depth) (y := 1#usize) (by scalar_tac)) (by simp)

/-- A step on a reachable open container returns another cursor or a
protocol refusal. Its indexing and arithmetic cannot trap or diverge. -/
theorem step_total {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {cursor : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (openContainer : cursor.parent ≠ NO_NODE) :
    WP.spec (parse.Index.step index input cursor limits mode) (fun _ => True) := by
  have occupied := valid.1.occupied openContainer
  obtain ⟨node, read⟩ := node_room (index := index) (occupied.trans_le before.1)
  change Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok node at read
  unfold parse.Index.step
  obtain ⟨spaces, skipped, _⟩ := ok_value (skip_spec input cursor.position mode)
  rw [skipped, bind_ok]
  cases spaces with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [read, bind_ok]
    cases node.kind <;> simp only [bind_ok]
    all_goals
      obtain ⟨token, readByte, _⟩ := ok_value (parser_byte_spec input position)
      rw [readByte, bind_ok]
      split
      · rename_i closes
        have nonzero : token ≠ 0#u8 := by rw [closes]; decide
        exact close_total read (byte_in_bounds readByte nonzero) (valid.1.exit openContainer read).1
      · cases cursor.phase <;> simp only
        case First | Next => exact child_total position limits mode before valid openContainer
        case After =>
          by_cases comma : token = 44#u8
          · rw [comma]
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have inside := byte_in_bounds (comma ▸ readByte) (by decide)
            exact WP.spec_bind (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac)) (by simp)
          · simp [bne_iff_ne.mpr comma]

private theorem finish_total {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (position : Usize) (mode : Spelling) : WP.spec (parse.finish input index position mode) (fun _ => True) := by
  unfold parse.finish
  apply WP.spec_bind (skip_spec input position mode)
  intro result _
  cases result with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok ending =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split <;> simp

/-- The translated outer loop returns on every reachable cursor. Its rank
strictly decreases on every continuation, including comma and close steps. -/
theorem decode_loop_total {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor)
    (before : IndexMembers input index limits.object_members_max.val) (valid : CursorValid index limits.depth_max cursor)
    (within : cursor.position.val ≤ input.length) :
    WP.spec (parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
      limits.string_bytes_max mode index cursor) (fun _ => True) := by
  induction rank : input.length - cursor.position.val using Nat.strong_induction_on
      generalizing index cursor with
  | h remaining ih =>
    rw [parse.decode_loop]
    split
    · exact finish_total input index cursor.position mode
    · rename_i openContainer
      obtain ⟨⟨result, next⟩, stepped, _⟩ := ok_value (step_total before valid openContainer)
      rw [stepped, bind_ok]
      dsimp only [uncurry]
      cases result with
      | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok following =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨after, nextValid⟩ := step_members before valid openContainer stepped
        obtain ⟨advances, bounded⟩ := step_position_progress within stepped
        have decreases : input.length - following.position.val < remaining := by omega
        exact ih _ decreases next following after nextValid bounded rfl

private theorem parse_total (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : WP.spec (parse.decode capacity input limits mode) (fun _ => True) := by
  unfold parse.decode
  dsimp only
  split
  · simp
  · apply WP.spec_bind (skip_spec input 0#usize mode)
    intro result _
    cases result with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨parsed, rootRead, _⟩ := ok_value (value_total input start 0#usize limits mode)
      rw [rootRead, bind_ok]
      cases parsed with
      | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok root =>
        simp only [bind_ok]
        let empty : parse.Index capacity := ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩
        obtain ⟨⟨reserved, index⟩, pushed, _⟩ := ok_value (push_total empty root)
        rw [pushed, bind_ok]
        dsimp only [uncurry]
        cases reserved with
        | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok slot =>
          simp only [bind_ok]
          have bounded : (0#usize).val ≤ limits.depth_max.val := Nat.zero_le _
          have enters := enter_total (slot := 0#usize) rootRead bounded root.name root.parent
          have same : {root with «name» := root.name, parent := root.parent} = root := by cases root; rfl
          rw [same] at enters
          obtain ⟨cursor, entered, _⟩ := ok_value enters
          rw [entered, bind_ok]
          obtain ⟨validIndex, validCursor, within⟩ := initialized_parser rootRead pushed entered
          exact decode_loop_total input limits mode index cursor validIndex validCursor within

/-- Each public spelling mode returns a document or an explicit Rust error
on every input and configuration, including zero capacities. -/
theorem decode_total (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) :
    ∃ result, decode_with capacity input limits mode = ok result := by
  have total : WP.spec (decode_with capacity input limits mode) (fun _ => True) := by
    unfold decode_with
    apply WP.spec_bind (parse_total capacity input limits mode)
    intro result _
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨result, returned, _⟩ := ok_value total
  exact ⟨result, returned⟩

end JsonProtoSpec.Runtime
