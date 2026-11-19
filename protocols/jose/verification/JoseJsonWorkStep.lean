module

public import JoseJsonWorkValue
public import JoseJsonWorkPredecessor
import all JsonProtoSpec.ParserBounds

@[expose] public section

namespace JoseCodec.JsonChains

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec.Runtime
open JoseJsonProgress

abbrev StepResult := core.result.Result parse.Cursor fictionet_proto_json.Error

/-- A child attempts its prefix, value, allocation, and predecessor in
order. Every refusal stops the trace at the operation that produced it. -/
inductive ChildRounds {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (cursor : parse.Cursor) (position : Usize) (limits : Limits) (mode : Spelling) : StepResult → Nat → Prop where
  | prefixError (read : readNode index cursor.parent = ok parent)
      (prefixTrace : PrefixRounds input parent position limits mode (.Err error) count) :
      ChildRounds input index cursor position limits mode (.Err error) count
  | valueError (read : readNode index cursor.parent = ok parent)
      (prefixTrace : PrefixRounds input parent position limits mode (.Ok (start, nameSpan)) before)
      (value : ValueRounds input start cursor.depth limits mode (.Err error) scan) :
      ChildRounds input index cursor position limits mode (.Err error) (before + scan)
  | pushError (read : readNode index cursor.parent = ok parent)
      (prefixTrace : PrefixRounds input parent position limits mode (.Ok (start, nameSpan)) before)
      (value : ValueRounds input start cursor.depth limits mode (.Ok node) scan)
      (pushed : parse.Index.push index {node with «name» := nameSpan, parent := cursor.parent} =
        ok (.Err error, discarded)) :
      ChildRounds input index cursor position limits mode (.Err error) (before + scan)
  | predecessor (read : readNode index cursor.parent = ok parent)
      (prefixTrace : PrefixRounds input parent position limits mode (.Ok (start, nameSpan)) before)
      (value : ValueRounds input start cursor.depth limits mode (.Ok node) scan)
      (pushed : parse.Index.push index {node with «name» := nameSpan, parent := cursor.parent} =
        ok (.Ok slot, intermediate))
      (search : PredecessorWork input intermediate cursor.parent parent nameSpan mode result compared)
      (returned : parse.Index.child index input cursor position limits mode = ok (outcome, ending)) :
      ChildRounds input index cursor position limits mode outcome (before + scan + compared)

private theorem child_rounds {capacity : Usize} {input : Slice U8} {index ending : parse.Index capacity}
    {cursor : parse.Cursor} {position : Usize} {limits : Limits} {mode : Spelling} {outcome : StepResult}
    (within : position.val ≤ input.length) (before : IndexMembers input index limits.object_members_max.val)
    (occupied : cursor.parent.val < index.len.val)
    (returned : parse.Index.child index input cursor position limits mode = ok (outcome, ending)) :
    ∃ count, ChildRounds input index cursor position limits mode outcome count ∧
      count ≤ input.length - position.val + 756 + predecessorBudget capacity limits ∧
      (∀ following, outcome = .Ok following → count ≤ following.position.val - position.val + 756 +
        predecessorBudget capacity limits) := by
  have eval := returned
  unfold parse.Index.child at eval
  obtain ⟨parent, parentRead, eval⟩ := (bind_returns _ _ _).mp eval
  obtain ⟨prefixResult, prefixCount, prefixRead, prefixTrace, prefixBudget, prefixConsumed⟩ :=
    prefix_rounds input parent position limits mode
  rw [prefixRead, bind_ok] at eval
  cases prefixResult with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eval
    obtain rfl := eval.1.symm
    exact ⟨prefixCount, .prefixError parentRead prefixTrace, by omega, by simp⟩
  | Ok pair =>
    obtain ⟨start, nameSpan⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at eval
    dsimp only [uncurry] at eval
    -- The translated child reads the value's parts and writes them into the
    -- reserved slot. The node built from those parts is the one `parse.value`
    -- returns, and `push_parts_matches` makes the slot write the `push` of it.
    obtain ⟨parts, partsRead, valueCount, valueTrace, valueBudget, valueConsumed⟩ :=
      ok_value (value_parts_rounds input start cursor.depth limits mode)
    rw [partsRead, bind_ok] at eval
    have prefixMoves := child_prefix_progress within prefixRead
    have prefixLocal := prefixConsumed start nameSpan rfl
    cases parts with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eval
      obtain rfl := eval.1.symm
      exact ⟨_, .valueError parentRead prefixTrace valueTrace, by omega, by simp⟩
    | Ok parts =>
      obtain ⟨kind, span⟩ := parts
      let node : Node := { Node.EMPTY with kind, span }
      have valueRead : parse.value input start cursor.depth limits mode = ok (.Ok node) := by
        simp only [parse.value, partsRead, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, node]
        rfl
      change ValueRounds input start cursor.depth limits mode (.Ok node) valueCount at valueTrace
      simp only [bind_ok] at eval
      obtain ⟨⟨pushed, intermediate⟩, pushRead, eval⟩ := (bind_returns _ _ _).mp eval
      rw [push_parts_matches] at pushRead
      change parse.Index.push index {node with «name» := nameSpan, parent := cursor.parent} =
        ok (pushed, intermediate) at pushRead
      dsimp only [uncurry] at eval
      have valueLocal := valueConsumed node rfl
      obtain ⟨_, valueMoves, valueWithin⟩ := value_progress valueRead
      cases pushed with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eval
        obtain rfl := eval.1.symm
        exact ⟨_, .pushError parentRead prefixTrace valueTrace pushRead, by omega, by simp⟩
      | Ok slot =>
        simp only [bind_ok] at eval
        obtain ⟨predecessor, searchCount, searchRead, searchTrace, searchBudget⟩ :=
          predecessor_work_after_push before occupied parentRead prefixRead pushRead
        rw [predecessor_snapshot, searchRead, bind_ok] at eval
        refine ⟨_, .predecessor parentRead prefixTrace valueTrace pushRead searchTrace returned, by omega, ?_⟩
        intro following okResult
        rw [okResult] at eval
        cases predecessor with
        | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eval
        | Ok previous =>
          simp only [bind_ok] at eval
          obtain ⟨_, _, eval⟩ := (bind_returns _ _ _).mp eval
          obtain ⟨entered, enterRead, eval⟩ := (bind_returns _ _ _).mp eval
          have same := core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective eval))
          have enterValue :
              parse.enter slot {node with «name» := nameSpan, parent := cursor.parent} cursor.depth =
                ok entered := by
            rw [parse.enter]
            exact enterRead
          have cursorAt := enter_position enterValue
          change entered.position = node.span.end at cursorAt
          rw [← same, cursorAt]
          omega

def closeDelimiter : Kind → U8
  | .Object => 125#u8
  | _ => 93#u8

/-- The counted nested work of a structural attempt. Whitespace is always
checked and child work occurs only on the parser's child-dispatch branch. -/
inductive StepRounds {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (cursor : parse.Cursor) (limits : Limits) (mode : Spelling) : StepResult → parse.Index capacity → Nat → Prop where
  | skipError (skip : WhitespaceChecks input mode cursor.position (.Err error) count) :
      StepRounds input index cursor limits mode (.Err error) index count
  | close (skip : WhitespaceChecks input mode cursor.position (.Ok position) count)
      (read : readNode index cursor.parent = ok parent)
      (token : parse.byte input position = ok (closeDelimiter parent.kind))
      (returned : parse.Index.close index cursor position = ok (result, ending)) :
      StepRounds input index cursor limits mode result ending count
  | after (skip : WhitespaceChecks input mode cursor.position (.Ok position) count)
      (read : readNode index cursor.parent = ok parent) (phase : cursor.phase = .After)
      (token : parse.byte input position = ok byte) (unclosed : byte ≠ closeDelimiter parent.kind)
      (returned : parse.Index.step index input cursor limits mode = ok (result, ending)) :
      StepRounds input index cursor limits mode result ending count
  | child (skip : WhitespaceChecks input mode cursor.position (.Ok position) count)
      (read : readNode index cursor.parent = ok parent) (phase : cursor.phase ≠ .After)
      (token : parse.byte input position = ok byte) (unclosed : byte ≠ closeDelimiter parent.kind)
      (parsed : ChildRounds input index cursor position limits mode result nested) :
      StepRounds input index cursor limits mode result ending (count + nested)

theorem step_rounds {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {cursor : parse.Cursor} {limits : Limits} {mode : Spelling}
    (within : cursor.position.val ≤ input.length) (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (openContainer : cursor.parent ≠ NO_NODE) :
    ∃ result next count, parse.Index.step index input cursor limits mode = ok (result, next) ∧
      StepRounds input index cursor limits mode result next count ∧
      count ≤ input.length - cursor.position.val + 757 + predecessorBudget capacity limits ∧
      (∀ following, result = .Ok following → count ≤ following.position.val - cursor.position.val + 757 +
        predecessorBudget capacity limits) := by
  obtain ⟨⟨result, ending⟩, returned, _⟩ := ok_value (step_total before valid openContainer)
  obtain ⟨skipped, spaces, skipRead, skipTrace, skipBound, skipConsumed⟩ :=
    skip_loop_work input mode cursor.position
  have eval := returned
  unfold parse.Index.step at eval
  change parse.skip input cursor.position mode = ok skipped at skipRead
  rw [skipRead, bind_ok] at eval
  cases skipped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eval
    obtain rfl := eval.1.symm
    obtain rfl := eval.2
    exact ⟨_, _, spaces, returned, .skipError skipTrace, by omega, by simp⟩
  | Ok position =>
    change spaces = position.val - cursor.position.val + 1 at skipConsumed
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at eval
    obtain ⟨parent, parentRead, eval⟩ := (bind_returns _ _ _).mp eval
    obtain ⟨close, dispatch, eval⟩ := (bind_returns _ _ _).mp eval
    obtain ⟨token, tokenRead, eval⟩ := (bind_returns _ _ _).mp eval
    have closeByte : close = closeDelimiter parent.kind := by
      cases kind : parent.kind <;> simp [kind] at dispatch <;> simpa [kind, closeDelimiter] using dispatch.symm
    obtain ⟨afterSpace, positionIn⟩ := skip_progress within skipRead
    split at eval
    · rename_i closes
      refine ⟨_, _, spaces, returned, .close skipTrace parentRead ((closes.trans closeByte) ▸ tokenRead) eval,
        by omega, ?_⟩
      intro following matching
      rw [matching] at eval
      have advanced := (close_progress eval).2
      omega
    · rename_i different
      have unclosed : token ≠ closeDelimiter parent.kind := closeByte ▸ different
      cases phase : cursor.phase
      case First | Next =>
        rw [phase] at eval
        obtain ⟨nested, trace, bound, consumed⟩ := child_rounds positionIn before (valid.1.occupied openContainer) eval
        refine ⟨_, _, spaces + nested, returned, .child skipTrace parentRead (by simp [phase]) tokenRead unclosed trace,
          by omega, ?_⟩
        intro following matching
        have childBound := consumed following matching
        rw [matching] at eval
        have advances := (child_position_progress positionIn eval).1
        omega
      case After =>
        refine ⟨_, _, spaces, returned, .after skipTrace parentRead phase tokenRead unclosed returned, by omega, ?_⟩
        intro following matching
        rw [phase, matching] at eval
        dsimp only at eval
        by_cases comma : token = 44#u8
        · subst token
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at eval
          obtain ⟨next, advance, eval⟩ := (bind_returns _ _ _).mp eval
          have same := core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective eval))
          have follow : following.position = next := (congrArg parse.Cursor.position same).symm
          have moved := advance_value advance
          rw [follow]
          omega
        · rw [ite_eq_left (bne_iff_ne.mpr comma)] at eval
          simp at eval

end JoseCodec.JsonChains
