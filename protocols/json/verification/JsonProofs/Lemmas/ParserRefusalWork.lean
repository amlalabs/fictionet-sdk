module

public import JsonProofs.Lemmas.ParserWork
import all JsonProofs.Lemmas.ParserBounds

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A failed child attempt charges the predecessor traversal only when
prefix scanning, value scanning and slot reservation all succeed. -/
inductive ChildRefusalNameWork {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (cursor : parse.Cursor) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (error : fictionet_proto_json.Error) :
    Nat → Prop where
  | prefix (parentRead : readNode index cursor.parent = ok parent)
      (refused : parse.child_prefix input parent position limits mode = ok (.Err error)) :
      ChildRefusalNameWork input index cursor position limits mode error 0
  | value (parentRead : readNode index cursor.parent = ok parent)
      (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
      (refused : parse.value input start cursor.depth limits mode = ok (.Err error)) :
      ChildRefusalNameWork input index cursor position limits mode error 0
  | push (parentRead : readNode index cursor.parent = ok parent)
      (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
      (valueRead : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (refused : parse.Index.push index {node with «name» := nameSpan, parent := cursor.parent} =
        ok (.Err error, reserved)) :
      ChildRefusalNameWork input index cursor position limits mode error 0
  | predecessor (parentRead : readNode index cursor.parent = ok parent) (kind : parent.kind = .Object)
      (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
      (valueRead : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (pushed : parse.Index.push index {node with «name» := nameSpan, parent := cursor.parent} =
        ok (.Ok slot, intermediate))
      (model : ObjectMembers input intermediate cursor.parent parent members)
      (advance : nameSpan.start + 1#usize = ok bodyStart) (decoded : NameScalars input bodyStart key)
      (refused : parse.child_predecessor input intermediate parent nameSpan mode = ok (.Err error)) :
      ChildRefusalNameWork input index cursor position limits mode error (predecessorRounds key mode members)

theorem child_refusal_name_work {capacity : Usize} {input : Slice U8}
    {index refused : parse.Index capacity} {cursor : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (openContainer : cursor.parent ≠ NO_NODE)
    (attempt : parse.Index.child index input cursor position limits mode = ok (.Err error, refused)) :
    ∃ work, ChildRefusalNameWork input index cursor position limits mode error work ∧
      work ≤ (min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1) := by
  unfold parse.Index.child at attempt
  obtain ⟨parent, parentRead, attempt⟩ := (bind_returns _ _ _).mp attempt
  obtain ⟨prefixResult, prefixRead, attempt⟩ := (bind_returns _ _ _).mp attempt
  cases prefixResult with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at attempt
    have a : (ok (.Err reason, index) : Result (core.result.Result parse.Cursor _ × _)) = ok (.Err error, refused) := by simpa using attempt
    have same : reason = error := core.result.Result.Err.inj (congrArg Prod.fst (ok_injective a))
    exact ⟨0, .prefix parentRead (same ▸ prefixRead), Nat.zero_le _⟩
  | Ok pair =>
    obtain ⟨start, nameSpan⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at attempt
    obtain ⟨parts, partsRead, attempt⟩ := (bind_returns _ _ _).mp attempt
    cases parts with
    | Err reason =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at attempt
      have a : (ok (.Err reason, index) : Result (core.result.Result parse.Cursor _ × _)) = ok (.Err error, refused) := by simpa using attempt
      have same : reason = error := core.result.Result.Err.inj (congrArg Prod.fst (ok_injective a))
      have valueRead : parse.value input start cursor.depth limits mode = ok (.Err reason) := by
        simp [parse.value, partsRead, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨0, .value parentRead prefixRead (same ▸ valueRead), Nat.zero_le _⟩
    | Ok parts =>
      obtain ⟨kind, span⟩ := parts
      let node : Node := { Node.EMPTY with kind, span }
      have valueRead : parse.value input start cursor.depth limits mode = ok (.Ok node) := by
        simp [parse.value, partsRead, core.result.Result.Insts.CoreOpsTry.branch, node]
      simp only [bind_ok] at attempt
      obtain ⟨⟨reservation, intermediate⟩, pushed, attempt⟩ := (bind_returns _ _ _).mp attempt
      rw [push_parts_matches] at pushed
      dsimp only [uncurry] at attempt
      cases reservation with
      | Err reason =>
        simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at attempt
        have a : (ok (.Err reason, intermediate) : Result (core.result.Result parse.Cursor _ × _)) = ok (.Err error, refused) := by simpa using attempt
        have same : reason = error := core.result.Result.Err.inj (congrArg Prod.fst (ok_injective a))
        exact ⟨0, .push parentRead prefixRead valueRead (same ▸ pushed), Nat.zero_le _⟩
      | Ok slot =>
        simp only [bind_ok] at attempt
        obtain ⟨chosen, predecessorRead, attempt⟩ := (bind_returns _ _ _).mp attempt
        rw [predecessor_snapshot] at predecessorRead
        cases chosen with
        | Ok previous =>
          simp only [bind_ok] at attempt
          obtain ⟨_, _, attempt⟩ := (bind_returns _ _ _).mp attempt
          obtain ⟨_, _, attempt⟩ := (bind_returns _ _ _).mp attempt
          cases congrArg Prod.fst (ok_injective attempt)
        | Err reason =>
          simp only [bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at attempt
          have a : (ok (.Err reason, intermediate) : Result (core.result.Result parse.Cursor _ × _)) = ok (.Err error, refused) := by simpa using attempt
          have same : reason = error := core.result.Result.Err.inj (congrArg Prod.fst (ok_injective a))
          subst reason
          have kind : parent.kind = .Object := by
            by_contra nonobject
            rw [nonobject_predecessor_eval input intermediate parent nameSpan mode nonobject] at predecessorRead
            cases ok_injective predecessorRead
          have parentUsed := valid.1.occupied openContainer
          obtain ⟨first, last, count, sibling, _⟩ := value_empty_member_links valueRead
          have staged := before.after_push pushed first last count sibling (.inr parentUsed)
          obtain ⟨_, advanced, _, _, oldRead⟩ := push_reads pushed
          have used : cursor.parent.val < intermediate.len.val := by omega
          have found := oldRead cursor.parent parent parentUsed parentRead
          have object := (staged.2 cursor.parent parent used found).2.2
          simp only [ContainerMembers, kind] at object
          obtain ⟨members, model, countBound⟩ := object
          obtain ⟨atName, nameRead, _⟩ := child_prefix_name kind prefixRead
          obtain ⟨actual, quoted, _⟩ := (string_progress nameRead).2.2
          obtain ⟨bodyStart, key, advance, decoded, size⟩ := quoted.name_budget
          rw [← atName] at advance
          refine ⟨_, .predecessor parentRead kind prefixRead valueRead pushed model advance decoded predecessorRead,
            (predecessorRounds_bound key mode members).trans ?_⟩
          exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_min.mpr ⟨model.chain.capacity_bound, countBound⟩) 1)
            (Nat.add_le_add_right size 1)

def closingByte : Kind → U8
  | .Object => 125#u8
  | _ => 93#u8

/-- The final step can compare names only on a child branch. The
branch's token and parent kind identify comparison-free refusals. -/
inductive StepRefusalNameWork {capacity : Usize} (input : Slice U8)
    (index refused : parse.Index capacity) (cursor : parse.Cursor)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (error : fictionet_proto_json.Error) :
    Nat → Prop where
  | skip (checked : parse.skip input cursor.position mode = ok (.Err error)) :
      StepRefusalNameWork input index refused cursor limits mode error 0
  | close (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok (closingByte parent.kind))
      (closed : parse.Index.close index cursor position = ok (.Err error, refused)) :
      StepRefusalNameWork input index refused cursor limits mode error 0
  | delimiter (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok token)
      (notClose : token ≠ closingByte parent.kind)
      (phase : cursor.phase = .After) (notComma : token ≠ 44#u8) :
      StepRefusalNameWork input index refused cursor limits mode error 0
  | child (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok token)
      (notClose : token ≠ closingByte parent.kind)
      (phase : cursor.phase ≠ .After)
      (attempt : parse.Index.child index input cursor position limits mode = ok (.Err error, refused))
      (work : ChildRefusalNameWork input index cursor position limits mode error count) :
      StepRefusalNameWork input index refused cursor limits mode error count

theorem step_refusal_name_work {capacity : Usize} {input : Slice U8}
    {index refused : parse.Index capacity} {cursor : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (openContainer : cursor.parent ≠ NO_NODE)
    (attempt : parse.Index.step index input cursor limits mode = ok (.Err error, refused)) :
    ∃ work, StepRefusalNameWork input index refused cursor limits mode error work ∧
      work ≤ (min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1) := by
  unfold parse.Index.step at attempt
  obtain ⟨skipped, skipRead, attempt⟩ := (bind_returns _ _ _).mp attempt
  cases skipped with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at attempt
    have a : (ok (.Err reason, index) : Result (core.result.Result parse.Cursor _ × _)) = ok (.Err error, refused) := by simpa using attempt
    have same : reason = error := core.result.Result.Err.inj (congrArg Prod.fst (ok_injective a))
    exact ⟨0, .skip (same ▸ skipRead), Nat.zero_le _⟩
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at attempt
    obtain ⟨parent, parentRead, attempt⟩ := (bind_returns _ _ _).mp attempt
    obtain ⟨closer, closerRead, attempt⟩ := (bind_returns _ _ _).mp attempt
    have closeKind : closer = closingByte parent.kind := by
      cases kind : parent.kind <;> rw [kind] at closerRead <;>
        exact (ok_injective closerRead).symm
    obtain ⟨token, byteRead, attempt⟩ := (bind_returns _ _ _).mp attempt
    rw [closeKind] at attempt
    split at attempt
    · rename_i closes
      exact ⟨0, .close skipRead parentRead (closes ▸ byteRead) attempt, Nat.zero_le _⟩
    · rename_i notClose
      by_cases after : cursor.phase = .After
      · rw [after] at attempt
        dsimp only at attempt
        split at attempt
        · rename_i notComma
          exact ⟨0, .delimiter skipRead parentRead byteRead notClose after
            (bne_iff_ne.mp notComma), Nat.zero_le _⟩
        · obtain ⟨_, _, attempt⟩ := (bind_returns _ _ _).mp attempt
          cases congrArg Prod.fst (ok_injective attempt)
      · have childAttempt : parse.Index.child index input cursor position limits mode =
            ok (.Err error, refused) := by
          cases phase : cursor.phase
          case After => exact (after phase).elim
          all_goals simpa only [phase] using attempt
        obtain ⟨work, charged, bounded⟩ := child_refusal_name_work before valid openContainer childAttempt
        exact ⟨work, .child skipRead parentRead byteRead notClose after childAttempt charged, bounded⟩

/-- The terminal refusal either finishes without comparing names or makes
one final step attempt whose member-name comparisons are charged. -/
inductive TerminalRefusalNameWork {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (cursor : parse.Cursor)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (error : fictionet_proto_json.Error) :
    Nat → Prop where
  | finish (finished : cursor.parent = NO_NODE)
      (attempt : parse.finish input index cursor.position mode = ok (.Err error)) :
      TerminalRefusalNameWork input index cursor limits mode error 0
  | step (openContainer : cursor.parent ≠ NO_NODE)
      (attempt : parse.Index.step index input cursor limits mode = ok (.Err error, refused))
      (work : StepRefusalNameWork input index refused cursor limits mode error count) :
      TerminalRefusalNameWork input index cursor limits mode error count

private theorem reached_cursor_valid {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index ending : parse.Index capacity}
    {cursor last : parse.Cursor} (trace : ParserSteps input limits mode index cursor count ending last)
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) : CursorValid ending limits.depth_max last := by
  induction trace with
  | stopped => exact valid
  | continued openContainer step _ ih =>
    obtain ⟨next, following⟩ := step_members before valid openContainer step
    exact ih next following

/-- A refused translated outer run has a bounded comparison trace.
The charge includes the actual terminal comparison, when present. -/
theorem decode_loop_refusal_name_work_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index : parse.Index capacity}
    {cursor : parse.Cursor} {error : fictionet_proto_json.Error}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor)
    (within : cursor.position.val ≤ input.length)
    (returned : parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
      limits.string_bytes_max mode index cursor = ok (.Err error)) :
    ∃ ending last continued terminal,
      ParserNameWork input limits mode index cursor continued ending last ∧
      TerminalRefusalNameWork input ending last limits mode error terminal ∧
      continued + terminal ≤ (input.length - cursor.position.val + 1) *
        ((min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1)) := by
  obtain ⟨count, ending, last, trace, stops⟩ :=
    decode_loop_trace input limits mode index cursor (.Err error) within returned
  obtain ⟨work, charged, bounded⟩ := trace.name_work before valid
  obtain ⟨consumed, lastIn⟩ := trace.bounded within
  have countBound : count + 1 ≤ input.length - cursor.position.val + 1 := by omega
  have terminalCharge : ∃ terminal, TerminalRefusalNameWork input ending last limits mode error terminal ∧
      terminal ≤ (min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1) := by
    rcases stops with ⟨closed, finished⟩ | ⟨openContainer, reason, refused, attempt, same⟩
    · exact ⟨0, .finish closed finished, Nat.zero_le _⟩
    · cases same
      obtain ⟨terminal, work, bounded⟩ :=
        step_refusal_name_work (trace.members before valid) (reached_cursor_valid trace before valid) openContainer attempt
      exact ⟨terminal, .step openContainer attempt work, bounded⟩
  obtain ⟨terminal, terminalWork, terminalBound⟩ := terminalCharge
  refine ⟨ending, last, work, terminal, charged, terminalWork, ?_⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ countBound)
  simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_le_add bounded terminalBound

/-- The initialization branches that refuse before any member comparison. -/
inductive InitialRefusal {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) : fictionet_proto_json.Error → Prop where
  | inputLimit (large : Slice.len input > limits.input_bytes_max) :
      InitialRefusal (capacity := capacity) input limits mode .InputLimit
  | skip (fits : ¬ Slice.len input > limits.input_bytes_max)
      (attempt : parse.skip input 0#usize mode = ok (.Err error)) :
      InitialRefusal (capacity := capacity) input limits mode error
  | value (fits : ¬ Slice.len input > limits.input_bytes_max)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (attempt : parse.value input start 0#usize limits mode = ok (.Err error)) :
      InitialRefusal (capacity := capacity) input limits mode error
  | push (fits : ¬ Slice.len input > limits.input_bytes_max)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (valueRead : parse.value input start 0#usize limits mode = ok (.Ok root))
      (attempt : parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root =
        ok (.Err error, refused)) :
      InitialRefusal (capacity := capacity) input limits mode error

/-- A public refusal either occurs during comparison-free initialization
or has a comparison trace with a charge for its final attempt. -/
theorem document_refusal_name_work_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (decoded : decode_with capacity input limits mode = ok (.Err error)) :
    InitialRefusal (capacity := capacity) input limits mode error ∨
      ∃ (start : Usize) (root : Node) (slot : Usize) (index : parse.Index capacity),
        ∃ first ending last continued terminal,
        (¬ Slice.len input > limits.input_bytes_max) ∧
        parse.skip input 0#usize mode = ok (.Ok start) ∧
        parse.value input start 0#usize limits mode = ok (.Ok root) ∧
        parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root = ok (.Ok slot, index) ∧
        parse.enter 0#usize root 0#usize = ok first ∧
        ParserNameWork input limits mode index first continued ending last ∧
        TerminalRefusalNameWork input ending last limits mode error terminal ∧
        continued + terminal ≤ (input.length + 1) *
          ((min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1)) := by
  unfold decode_with at decoded
  obtain ⟨result, returned, decoded⟩ := (bind_returns _ _ _).mp decoded
  have refused : parse.decode capacity input limits mode = ok (.Err error) := by
    cases result with
    | Ok final =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decoded
      cases ok_injective decoded
    | Err reason =>
      have resultEq : core.result.Result.Err (T := fictionet_proto_json.Document capacity) reason = .Err error := by
        apply ok_injective
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using decoded
      exact core.result.Result.Err.inj resultEq ▸ returned
  unfold parse.decode at refused
  dsimp only at refused
  split at refused
  · rename_i large
    have same : fictionet_proto_json.Error.InputLimit = error := core.result.Result.Err.inj (ok_injective refused)
    exact .inl (same ▸ .inputLimit large)
  · rename_i fits
    obtain ⟨skipped, skipRead, refused⟩ := (bind_returns _ _ _).mp refused
    cases skipped with
    | Err reason =>
      have resultEq : core.result.Result.Err (T := parse.Index capacity) reason = .Err error := by
        apply ok_injective
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using refused
      exact .inl (.skip fits (core.result.Result.Err.inj resultEq ▸ skipRead))
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at refused
      obtain ⟨parsed, valueRead, refused⟩ := (bind_returns _ _ _).mp refused
      cases parsed with
      | Err reason =>
        have resultEq : core.result.Result.Err (T := parse.Index capacity) reason = .Err error := by
          apply ok_injective
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using refused
        exact .inl (.value fits skipRead (core.result.Result.Err.inj resultEq ▸ valueRead))
      | Ok root =>
        simp only [bind_ok] at refused
        obtain ⟨⟨reservation, index⟩, pushed, refused⟩ := (bind_returns _ _ _).mp refused
        dsimp only [uncurry] at refused
        cases reservation with
        | Err reason =>
          have resultEq : core.result.Result.Err (T := parse.Index capacity) reason = .Err error := by
            apply ok_injective
            simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using refused
          exact .inl (.push fits skipRead valueRead (core.result.Result.Err.inj resultEq ▸ pushed))
        | Ok slot =>
          simp only [bind_ok] at refused
          obtain ⟨cursor, entered, loop⟩ := (bind_returns _ _ _).mp refused
          obtain ⟨before, valid, within⟩ := initialized_parser valueRead pushed entered
          obtain ⟨ending, last, continued, terminal, work, terminalWork, bounded⟩ :=
            decode_loop_refusal_name_work_bound before valid within loop
          exact .inr ⟨start, root, slot, index, cursor, ending, last, continued, terminal,
            fits, skipRead, valueRead, pushed, entered, work, terminalWork,
            bounded.trans (Nat.mul_le_mul_right _ (by omega))⟩

end JsonProtoSpec.Runtime
