module

public import JoseJsonWorkStep
public import JoseJsonWorkValue
public import JoseJsonTotal
public import JoseSnapshotWork

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec.Runtime JoseJsonProgress

namespace JoseCodec.JsonChains

/-- Maximum fixed charge for one outer entry, including a child search. -/
def structuralEntryBudget (capacity : Usize) (limits : Limits) : Nat :=
  758 + predecessorBudget capacity limits

/-- Work of the actual structural parse, including the terminal iteration.
The discard index on a refusal never becomes a continuation. -/
inductive StructuralRounds {capacity : Usize} (input : Slice U8) (limits : Limits) (mode : Spelling) :
    parse.Index capacity → parse.Cursor → JsonResult (parse.Index capacity) → Nat → Prop where
  | finish (closed : cursor.parent = NO_NODE)
      (returned : parse.finish input index cursor.position mode = ok outcome)
      (spaces : WhitespaceChecks input mode cursor.position skipped checks) :
      StructuralRounds input limits mode index cursor outcome (checks + 1)
  | refusal (openContainer : cursor.parent ≠ NO_NODE)
      (returned : parse.Index.step index input cursor limits mode = ok (.Err error, discarded))
      (step : StepRounds input index cursor limits mode (.Err error) discarded checks) :
      StructuralRounds input limits mode index cursor (.Err error) (checks + 1)
  | continued (openContainer : cursor.parent ≠ NO_NODE)
      (returned : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (step : StepRounds input index cursor limits mode (.Ok following) next checks)
      (rest : StructuralRounds input limits mode next following outcome later) :
      StructuralRounds input limits mode index cursor outcome (checks + 1 + later)

theorem structural_rounds {capacity : Usize} {input : Slice U8} {limits : Limits} {mode : Spelling}
    {index : parse.Index capacity} {cursor : parse.Cursor} {outcome : JsonResult (parse.Index capacity)}
    (within : cursor.position.val ≤ input.length) (members : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor)
    (returned : parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
      limits.string_bytes_max mode index cursor = ok outcome) :
    ∃ checks, StructuralRounds input limits mode index cursor outcome checks ∧
      checks ≤ (input.length - cursor.position.val) +
        (input.length - cursor.position.val + 1) * structuralEntryBudget capacity limits := by
  obtain ⟨_, _, _, path, terminal⟩ := decode_loop_trace input limits mode index cursor outcome within returned
  clear returned
  induction path with
  | @stopped index cursor =>
    have overhead : structuralEntryBudget capacity limits ≤
        (input.length - cursor.position.val + 1) * structuralEntryBudget capacity limits := by
      conv_lhs => rw [← Nat.one_mul (structuralEntryBudget capacity limits)]
      exact Nat.mul_le_mul_right _ (by omega)
    rcases terminal with ⟨closed, finished⟩ | ⟨openContainer, error, discarded, refused, rfl⟩
    · obtain ⟨_, checks, _, spaces, budget, _⟩ := skip_loop_work input mode cursor.position
      refine ⟨checks + 1, .finish closed finished spaces, ?_⟩
      have floor : 2 ≤ structuralEntryBudget capacity limits := by
        unfold structuralEntryBudget
        omega
      omega
    · obtain ⟨result, next, checks, actual, step, budget, _⟩ :=
        step_rounds within members valid openContainer
      cases ok_injective (actual.symm.trans refused)
      refine ⟨checks + 1, .refusal openContainer refused step, ?_⟩
      unfold structuralEntryBudget at overhead ⊢
      omega
  | @continued index cursor next following _ _ _ openContainer run _ ih =>
    obtain ⟨advances, bounded⟩ := step_position_progress within run
    obtain ⟨nextMembers, nextValid⟩ := step_members members valid openContainer run
    obtain ⟨result, actualNext, checks, actual, step, _, proportional⟩ :=
      step_rounds within members valid openContainer
    cases ok_injective (actual.symm.trans run)
    obtain ⟨later, rest, boundedRest⟩ := ih bounded nextMembers nextValid terminal
    have localCost := proportional following rfl
    have overhead := Nat.mul_le_mul_right (structuralEntryBudget capacity limits)
      (show 1 + (input.length - following.position.val + 1) ≤ input.length - cursor.position.val + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at overhead
    have costShape : structuralEntryBudget capacity limits = 757 + predecessorBudget capacity limits + 1 := by
      unfold structuralEntryBudget
      omega
    refine ⟨checks + 1 + later, .continued openContainer run step rest, ?_⟩
    omega

/-- Parser initialization and all subsequent variable-length operations.
One unit per initialized slot accounts for the fixed node array. -/
inductive JsonParseRounds (capacity : Usize) (input : Slice U8) (limits : Limits) (mode : Spelling) :
    JsonResult (parse.Index capacity) → Nat → Prop where
  | inputLimit (over : Slice.len input > limits.input_bytes_max) :
      JsonParseRounds capacity input limits mode (.Err .InputLimit) 0
  | skipError (spaces : WhitespaceChecks input mode 0#usize (.Err error) skipChecks) :
      JsonParseRounds capacity input limits mode (.Err error) (capacity.val + skipChecks)
  | rootError (spaces : WhitespaceChecks input mode 0#usize (.Ok start) skipChecks)
      (root : ValueRounds input start 0#usize limits mode (.Err error) valueChecks) :
      JsonParseRounds capacity input limits mode (.Err error) (capacity.val + skipChecks + valueChecks)
  | pushError (spaces : WhitespaceChecks input mode 0#usize (.Ok start) skipChecks)
      (root : ValueRounds input start 0#usize limits mode (.Ok node) valueChecks)
      (pushed : parse.Index.push ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩ node = ok (.Err error, discarded)) :
      JsonParseRounds capacity input limits mode (.Err error) (capacity.val + skipChecks + valueChecks)
  | started (spaces : WhitespaceChecks input mode 0#usize (.Ok start) skipChecks)
      (root : ValueRounds input start 0#usize limits mode (.Ok node) valueChecks)
      (pushed : parse.Index.push ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩ node = ok (.Ok slot, index))
      (entered : parse.enter 0#usize node 0#usize = ok cursor)
      (trace : StructuralRounds input limits mode index cursor outcome later) :
      JsonParseRounds capacity input limits mode outcome (capacity.val + skipChecks + valueChecks + later)

def jsonParseBudget (capacity : Usize) (limits : Limits) (inputBytes : Nat) : Nat :=
  capacity.val + inputBytes + 755 + (inputBytes + 1) * structuralEntryBudget capacity limits

/-- On every input, including intermediate refusal, the translated JSON
parser has a trace bounded by the byte length and configured storage. -/
theorem json_parse_work (capacity : Usize) (input : Slice U8) (limits : Limits) (mode : Spelling) :
    ∃ outcome checks, parse.decode capacity input limits mode = ok outcome ∧
      JsonParseRounds capacity input limits mode outcome checks ∧
      checks ≤ jsonParseBudget capacity limits input.length := by
  unfold parse.decode
  dsimp only
  split
  · rename_i over
    exact ⟨.Err .InputLimit, 0, rfl, .inputLimit over, Nat.zero_le _⟩
  · obtain ⟨spaces, skipChecks, skipRun, skipTrace, skipBound, skipCount⟩ := skip_loop_work input mode 0#usize
    have skipped : parse.skip input 0#usize mode = ok spaces := by simpa [parse.skip] using skipRun
    rw [skipped, bind_ok]
    cases spaces with
    | Err error =>
      refine ⟨.Err error, _, ?_, .skipError skipTrace, ?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · unfold jsonParseBudget
        change skipChecks = 1 at skipCount
        omega
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have startIn := (skip_progress (show (0#usize).val ≤ input.length from Nat.zero_le _) skipped).2
      change skipChecks = start.val + 1 at skipCount
      obtain ⟨parsed, valueChecks, rootRead, rootTrace, rootBound, rootConsumed⟩ :=
        value_rounds input start 0#usize limits mode
      rw [rootRead, bind_ok]
      have budget : capacity.val + skipChecks + valueChecks ≤ jsonParseBudget capacity limits input.length := by
        unfold jsonParseBudget
        omega
      cases parsed with
      | Err error =>
        refine ⟨.Err error, _, ?_, .rootError skipTrace rootTrace, budget⟩
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok root =>
        simp only [bind_ok]
        let empty : parse.Index capacity := ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩
        obtain ⟨⟨reserved, index⟩, pushed, _⟩ := ok_value (push_total empty root)
        rw [pushed, bind_ok]
        dsimp only [uncurry]
        cases reserved with
        | Err error =>
          refine ⟨.Err error, _, ?_, .pushError skipTrace rootTrace pushed, budget⟩
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok slot =>
          simp only [bind_ok]
          have depth : (0#usize).val ≤ limits.depth_max.val := Nat.zero_le _
          have enters := enter_total (slot := 0#usize) rootRead depth root.name root.parent
          have same : {root with «name» := root.name, parent := root.parent} = root := by cases root; rfl
          rw [same] at enters
          obtain ⟨cursor, entered, _⟩ := ok_value enters
          rw [entered, bind_ok]
          obtain ⟨members, valid, within⟩ := initialized_parser rootRead pushed entered
          obtain ⟨outcome, returned, _⟩ := ok_value (decode_loop_total input limits mode index cursor
            members valid within)
          obtain ⟨later, trace, laterBound⟩ := structural_rounds within members valid returned
          refine ⟨outcome, _, returned, .started skipTrace rootTrace pushed entered trace, ?_⟩
          have rootCost := rootConsumed root rfl
          have ⟨_, consumed, _⟩ := value_progress rootRead
          have ending : cursor.position = root.span.end := enter_position entered
          have overhead := Nat.mul_le_mul_right (structuralEntryBudget capacity limits)
            (show input.length - cursor.position.val + 1 ≤ input.length + 1 by omega)
          unfold jsonParseBudget
          rw [ending] at laterBound within overhead
          omega

/-- The public translated decoder shares this trace in both spelling modes. -/
theorem decode_with_work (capacity : Usize) (input : Slice U8) (limits : Limits) (mode : Spelling) :
    ∃ outcome parsed checks, decode_with capacity input limits mode = ok outcome ∧
      parse.decode capacity input limits mode = ok parsed ∧ JsonParseRounds capacity input limits mode parsed checks ∧
      checks ≤ jsonParseBudget capacity limits input.length := by
  obtain ⟨parsed, checks, returned, trace, bounded⟩ := json_parse_work capacity input limits mode
  cases parsed with
  | Ok index =>
    exact ⟨.Ok ⟨input, index, limits⟩, _, checks, by simp [decode_with, returned,
      core.result.Result.Insts.CoreOpsTry.branch], returned, trace, bounded⟩
  | Err error =>
    exact ⟨.Err error, _, checks, by simp [decode_with, returned, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], returned, trace, bounded⟩

/-- The JOSE adapter adds one fixed array initialization and one check
per occupied slot on successful object snapshots. -/
def ObjectCopyRounds (capacity : Usize) (source : Slice U8) (limits : Limits) :
    core.result.Result (fictionet_proto_jose.indexed.IndexedObject capacity) fictionet_proto_jose.Error → Nat → Prop
  | .Err _, checks => checks = 0
  | .Ok snapshot, checks => ∃ doc root,
      fictionet_proto_json.decode capacity source limits = ok (.Ok doc) ∧
      Document.node doc 0#usize = ok (some root) ∧ root.kind = .Object ∧
      SnapshotChecks doc (Array.repeat capacity root) 1#usize snapshot doc.index.len.val ∧
      checks = capacity.val + doc.index.len.val

/-- A failed or successful JOSE object decode has a finite shared parser
trace and at most twice the node capacity in extra snapshot work. -/
theorem snapshot_object_work (capacity : Usize) (source : Slice U8) (limits : Limits) :
    ∃ outcome parsed parseChecks snapshotChecks,
      fictionet_proto_jose.indexed.object capacity source limits = ok outcome ∧
      parse.decode capacity source limits .Alternate = ok parsed ∧
      JsonParseRounds capacity source limits .Alternate parsed parseChecks ∧
      ObjectCopyRounds capacity source limits outcome snapshotChecks ∧
      parseChecks + snapshotChecks ≤ jsonParseBudget capacity limits source.length + 2 * capacity.val := by
  obtain ⟨status, parsed, checks, read, parseRead, trace, bounded⟩ := decode_with_work capacity source limits .Alternate
  change fictionet_proto_json.decode capacity source limits = ok status at read
  cases status with
  | Err error =>
    have refusal : ∃ reason, fictionet_proto_jose.indexed.object capacity source limits = ok (.Err reason) := by
      cases error <;> simp [fictionet_proto_jose.indexed.object, read]
    obtain ⟨reason, returned⟩ := refusal
    exact ⟨.Err reason, parsed, checks, 0, returned, parseRead, trace, rfl, by omega⟩
  | Ok document =>
    obtain ⟨_, _, root, found, _⟩ := translated_json_root read
    cases shape : root.kind
    case Object =>
      obtain ⟨snapshot, copied, work, copyBound⟩ := translated_object_work read found shape
      exact ⟨.Ok snapshot, parsed, checks, _, copied, parseRead, trace,
        ⟨document, root, read, found, shape, work, rfl⟩, by omega⟩
    all_goals
      exact ⟨.Err .Json, parsed, checks, 0, by simp [fictionet_proto_jose.indexed.object, read, found, Node.impl.kind, shape],
        parseRead, trace, rfl, by omega⟩

end JoseCodec.JsonChains
