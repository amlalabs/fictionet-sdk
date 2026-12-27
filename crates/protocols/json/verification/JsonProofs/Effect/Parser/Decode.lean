module

public import FictionetProtoJson.Groups.parse_finish
public import JsonProofs.Effect.Lib.Constants
public import JsonProofs.Effect.Parser.Whitespace
public import JsonProofs.Effect.Parser.Value
public import JsonProofs.Effect.Parser.Index
public import JsonProofs.Record.Common
import all Init.Internal.Order.Basic
public import FictionetProtoJson.Groups.decode
public import FictionetProtoJson.Groups.decode_canonical
public import FictionetProtoJson.Groups.decode_with
public import FictionetProtoJson.Groups.parse_decode_loop
import all FictionetProtoJson.Groups.decode
import all FictionetProtoJson.Groups.decode_canonical
import all FictionetProtoJson.Groups.decode_with
import all FictionetProtoJson.Groups.parse_decode_loop
import all FictionetProtoJson.Groups.parse_finish

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result fictionet_proto_json

/-! ### `parse.finish` -/

theorem finish_ok_iff {capacity : Usize} (input : Slice U8) (index final : parse.Index capacity)
    (position : Usize) (mode : Spelling) :
    parse.finish input index position mode = ok (.Ok final) ↔
      final = index ∧ parse.skip input position mode = ok (.Ok (Slice.len input)) := by
  have total := skip_spec input position mode
  cases eval : parse.skip input position mode with
  | div => simp [eval] at total
  | vis _ _ => simp [eval] at total
  | ret outcome =>
    cases outcome with
    | Err _ =>
      simp [parse.finish, eval, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok stop =>
      by_cases atEnd : stop = Slice.len input
      · subst atEnd
        simp [parse.finish, eval, core.result.Result.Insts.CoreOpsTry.branch, eq_comm]
      · simp [parse.finish, eval, atEnd, core.result.Result.Insts.CoreOpsTry.branch]

theorem finish_skip_err {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {position : Usize} {mode : Spelling} {err : fictionet_proto_json.Error}
    (refused : parse.skip input position mode = ok (.Err err)) :
    parse.finish input index position mode = ok (.Err err) := by
  simp [parse.finish, refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem finish_trailing_err {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {position stop : Usize} {mode : Spelling}
    (skipped : parse.skip input position mode = ok (.Ok stop)) (trailing : stop ≠ Slice.len input) :
    parse.finish input index position mode = ok (.Err .Syntax) := by
  simp [parse.finish, skipped, trailing, core.result.Result.Insts.CoreOpsTry.branch]

inductive FinishErrReason (input : Slice U8) (position : Usize) (mode : Spelling)
    (err : fictionet_proto_json.Error) : Prop where
  | skipErr (h : parse.skip input position mode = ok (.Err err))
  | trailing (stop : Usize) (errEq : err = .Syntax)
      (skipped : parse.skip input position mode = ok (.Ok stop))
      (trailing : stop ≠ Slice.len input)

theorem finish_err_cases {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {position : Usize} {mode : Spelling} {err : fictionet_proto_json.Error}
    (refused : parse.finish input index position mode = ok (.Err err)) :
    FinishErrReason input position mode err := by
  have total := skip_spec input position mode
  cases eval : parse.skip input position mode with
  | div => simp [eval] at total
  | vis _ _ => simp [eval] at total
  | ret outcome =>
    cases outcome with
    | Err e =>
      simp [parse.finish, eval, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at refused
      exact .skipErr (refused ▸ eval)
    | Ok stop =>
      simp only [parse.finish, eval, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at refused
      by_cases atEnd : stop = Slice.len input
      · simp [atEnd] at refused
      · simp only [atEnd, ↓reduceIte, ok.injEq, core.result.Result.Err.injEq] at refused
        exact .trailing stop refused.symm eval atEnd

theorem finish_total {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (position : Usize) (mode : Spelling) :
    WP.spec (parse.finish input index position mode) (fun _ => True) := by
  unfold parse.finish
  apply WP.spec_bind (skip_spec input position mode)
  intro res _
  cases res with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok stop =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split <;> simp

/-! ### `parse.decode_loop` -/

/-- Step-by-step execution trace of the parser's outer loop, expressed purely in
terms of `parse.Index.step` and `parse.finish`. -/
inductive DecodeLoopTrace {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.Index capacity → parse.Cursor →
      core.result.Result (parse.Index capacity) fictionet_proto_json.Error → Prop where
  | done {index : parse.Index capacity} {cursor : parse.Cursor}
      {result : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
      (atRoot : cursor.parent = NO_NODE)
      (finished : parse.finish input index cursor.position mode = ok result) :
      DecodeLoopTrace input limits mode index cursor result
  | step_err {index next : parse.Index capacity} {cursor : parse.Cursor}
      {err : fictionet_proto_json.Error}
      (running : cursor.parent ≠ NO_NODE)
      (refused : parse.Index.step index input cursor limits mode = ok (.Err err, next)) :
      DecodeLoopTrace input limits mode index cursor (.Err err)
  | step_ok {index next : parse.Index capacity} {cursor following : parse.Cursor}
      {result : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
      (running : cursor.parent ≠ NO_NODE)
      (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (tail : DecodeLoopTrace input limits mode next following result) :
      DecodeLoopTrace input limits mode index cursor result

theorem DecodeLoopTrace.ind_ok {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {final : parse.Index capacity}
    {motive : parse.Index capacity → parse.Cursor → Prop}
    (onDone : ∀ {index cursor}, cursor.parent = NO_NODE →
      parse.finish input index cursor.position mode = ok (.Ok final) → motive index cursor)
    (onStep : ∀ {index next cursor following}, cursor.parent ≠ NO_NODE →
      parse.Index.step index input cursor limits mode = ok (.Ok following, next) →
      DecodeLoopTrace input limits mode next following (.Ok final) →
      motive next following → motive index cursor)
    {index : parse.Index capacity} {cursor : parse.Cursor}
    (trace : DecodeLoopTrace input limits mode index cursor (.Ok final)) :
    motive index cursor := by
  suffices ∀ {index cursor result}, DecodeLoopTrace input limits mode index cursor result →
      result = .Ok final → motive index cursor from this trace rfl
  intro index cursor result tr
  induction tr with
  | done atRoot finished =>
    intro hEq
    subst hEq
    exact onDone atRoot finished
  | step_err _ _ =>
    intro hEq
    cases hEq
  | step_ok running stepped tail ih =>
    intro hEq
    subst hEq
    exact onStep running stepped tail (ih rfl)

theorem decode_loop_of_trace {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {index : parse.Index capacity} {cursor : parse.Cursor}
    {result : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
    (trace : DecodeLoopTrace input limits mode index cursor result) :
    parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
      limits.string_bytes_max mode index cursor = ok result := by
  induction trace with
  | done atRoot finished =>
    rw [parse.decode_loop]
    simp [atRoot, finished]
  | step_err running refused =>
    rw [parse.decode_loop]
    simp [running, refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | step_ok running stepped _ ih =>
    rw [parse.decode_loop]
    simp only [running, ↓reduceIte, stepped, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      uncurry_apply_pair]
    exact ih

section

unseal Result

private theorem returns_admissible_decode {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (ITree.csup_ret_mem (c := chain) (value := value) isChain returns) rfl

end

theorem decode_loop_trace_of_eval {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {index : parse.Index capacity} {cursor : parse.Cursor}
    {result : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
    (eval : parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
      limits.string_bytes_max mode index cursor = ok result) :
    DecodeLoopTrace input limits mode index cursor result := by
  revert index cursor result eval
  apply parse.decode_loop.fixpoint_induct
    (motive := fun run => ∀ index cursor result,
      run index cursor = ok result → DecodeLoopTrace input limits mode index cursor result)
  · repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i index cursor result
    apply Lean.Order.admissible_apply (x := index)
      (P := fun _ (loop : parse.Cursor → Result (core.result.Result (parse.Index capacity)
        fictionet_proto_json.Error)) => loop cursor = ok result →
        DecodeLoopTrace input limits mode index cursor result)
    apply Lean.Order.admissible_apply (x := cursor)
      (P := fun _ (call : Result (core.result.Result (parse.Index capacity)
        fictionet_proto_json.Error)) => call = ok result →
        DecodeLoopTrace input limits mode index cursor result)
    apply returns_admissible_decode
  · intro recur ih index cursor result eval
    dsimp only at eval
    by_cases atRoot : cursor.parent = NO_NODE
    · simp only [atRoot, ↓reduceIte] at eval
      exact .done atRoot eval
    · simp only [atRoot, ↓reduceIte] at eval
      obtain ⟨⟨stepRes, next⟩, stepped, rest⟩ := (bind_returns _ _ _).mp eval
      dsimp only [uncurry] at rest
      cases stepRes with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        subst rest
        exact .step_err atRoot stepped
      | Ok following =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
        exact .step_ok atRoot stepped (ih next following result rest)

private theorem decode_loop_spec_of_rank {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {Inv : parse.Index capacity → parse.Cursor → Prop}
    {Post : core.result.Result (parse.Index capacity) fictionet_proto_json.Error → Prop}
    (rank : parse.Index capacity → parse.Cursor → Nat)
    (onDone : ∀ index cursor, Inv index cursor → cursor.parent = NO_NODE →
      WP.spec (parse.finish input index cursor.position mode) Post)
    (onStep : ∀ index cursor, Inv index cursor → cursor.parent ≠ NO_NODE →
      WP.spec (parse.Index.step index input cursor limits mode) (fun pair =>
        match pair.1 with
        | .Err err => Post (.Err err)
        | .Ok following => Inv pair.2 following ∧ rank pair.2 following < rank index cursor))
    {index : parse.Index capacity} {cursor : parse.Cursor} (hInv : Inv index cursor) :
    WP.spec (parse.decode_loop input limits.input_bytes_max limits.depth_max
      limits.object_members_max limits.string_bytes_max mode index cursor) Post := by
  induction bound : rank index cursor using Nat.strong_induction_on generalizing index cursor with
  | h k ih =>
    rw [parse.decode_loop]
    by_cases atRoot : cursor.parent = NO_NODE
    · simp only [atRoot, ↓reduceIte]
      exact onDone index cursor hInv atRoot
    · simp only [atRoot, ↓reduceIte]
      apply WP.spec_bind (onStep index cursor hInv atRoot)
      rintro ⟨stepRes, next⟩ hStep
      cases stepRes with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, uncurry_apply_pair]
        exact hStep
      | Ok following =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
        exact ih (rank next following) (bound ▸ hStep.2) hStep.1 rfl

/-! ### `parse.decode` and public entry points -/

/-- The empty index array of capacity `capacity` with zero occupied nodes. -/
def emptyIndex (capacity : Usize) : parse.Index capacity :=
  parse.Index.mk (Aeneas.Std.Array.repeat capacity Node.EMPTY) 0#usize

theorem decode_input_limit_eq (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (tooLarge : limits.input_bytes_max.val < input.length) :
    parse.decode capacity input limits mode = ok (.Err .InputLimit) := by
  have gt : Slice.len input > limits.input_bytes_max := by
    change limits.input_bytes_max < Slice.len input
    rw [UScalar.lt_equiv, Slice.len_val]
    exact tooLarge
  simp [parse.decode, gt]

/-- Decomposed stages of a successful `parse.decode` call. -/
structure DecodeRootOk {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (final : parse.Index capacity) where
  within_input : input.length ≤ limits.input_bytes_max.val
  start : Usize
  root : Node
  slot : Usize
  index : parse.Index capacity
  cursor : parse.Cursor
  skipped : parse.skip input 0#usize mode = ok (.Ok start)
  parsed : parse.value input start 0#usize limits mode = ok (.Ok root)
  pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index)
  entered : parse.enter 0#usize root 0#usize = ok cursor
  trace : DecodeLoopTrace input limits mode index cursor (.Ok final)

theorem decode_ok_of_eval {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {final : parse.Index capacity}
    (decoded : parse.decode capacity input limits mode = ok (.Ok final)) :
    Nonempty (DecodeRootOk input limits mode final) := by
  unfold parse.decode at decoded
  dsimp only at decoded
  by_cases tooLarge : Slice.len input > limits.input_bytes_max
  · simp [tooLarge] at decoded
  · simp only [tooLarge, ↓reduceIte] at decoded
    have withinInput : input.length ≤ limits.input_bytes_max.val := by
      change ¬ limits.input_bytes_max < Slice.len input at tooLarge
      rw [UScalar.lt_equiv, Slice.len_val] at tooLarge
      omega
    obtain ⟨skipRes, skipped, decoded⟩ := (bind_returns _ _ _).mp decoded
    cases skipRes with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decoded
      obtain ⟨valRes, parsed, decoded⟩ := (bind_returns _ _ _).mp decoded
      cases valRes with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
      | Ok root =>
        simp only [bind_ok] at decoded
        obtain ⟨⟨pushRes, index⟩, pushed, decoded⟩ := (bind_returns _ _ _).mp decoded
        dsimp only [uncurry] at decoded
        cases pushRes with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
        | Ok slot =>
          simp only [bind_ok] at decoded
          obtain ⟨cursor, entered, loop⟩ := (bind_returns _ _ _).mp decoded
          exact
            ⟨{ within_input := withinInput
               start := start
               root := root
               slot := slot
               index := index
               cursor := cursor
               skipped := skipped
               parsed := parsed
               pushed := pushed
               entered := entered
               trace := decode_loop_trace_of_eval loop }⟩

/-- Refusal branches of `parse.decode`. -/
inductive DecodeErr {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (err : fictionet_proto_json.Error) : Prop where
  | input_limit (tooLarge : limits.input_bytes_max.val < input.length) (err_eq : err = .InputLimit)
  | skip_err (within_input : input.length ≤ limits.input_bytes_max.val)
      (refused : parse.skip input 0#usize mode = ok (.Err err))
  | value_err (within_input : input.length ≤ limits.input_bytes_max.val)
      (start : Usize) (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (refused : parse.value input start 0#usize limits mode = ok (.Err err))
  | push_err (within_input : input.length ≤ limits.input_bytes_max.val)
      (start : Usize) (root : Node) (index : parse.Index capacity)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
      (refused : parse.Index.push (emptyIndex capacity) root = ok (.Err err, index))
  | loop_err (within_input : input.length ≤ limits.input_bytes_max.val)
      (start slot : Usize) (root : Node) (index : parse.Index capacity) (cursor : parse.Cursor)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
      (pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index))
      (entered : parse.enter 0#usize root 0#usize = ok cursor)
      (trace : DecodeLoopTrace input limits mode index cursor (.Err err))

theorem decode_err_of_eval {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {err : fictionet_proto_json.Error}
    (refused : parse.decode capacity input limits mode = ok (.Err err)) :
    DecodeErr (capacity := capacity) input limits mode err := by
  unfold parse.decode at refused
  dsimp only at refused
  by_cases tooLarge : Slice.len input > limits.input_bytes_max
  · simp only [tooLarge, ↓reduceIte, ok.injEq, core.result.Result.Err.injEq] at refused
    change limits.input_bytes_max < Slice.len input at tooLarge
    rw [UScalar.lt_equiv, Slice.len_val] at tooLarge
    exact .input_limit tooLarge refused.symm
  · simp only [tooLarge, ↓reduceIte] at refused
    have withinInput : input.length ≤ limits.input_bytes_max.val := by
      change ¬ limits.input_bytes_max < Slice.len input at tooLarge
      rw [UScalar.lt_equiv, Slice.len_val] at tooLarge
      omega
    obtain ⟨skipRes, skipped, refused⟩ := (bind_returns _ _ _).mp refused
    cases skipRes with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at refused
      exact .skip_err withinInput (refused ▸ skipped)
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at refused
      obtain ⟨valRes, parsed, refused⟩ := (bind_returns _ _ _).mp refused
      cases valRes with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at refused
        exact .value_err withinInput start skipped (refused ▸ parsed)
      | Ok root =>
        simp only [bind_ok] at refused
        obtain ⟨⟨pushRes, index⟩, pushed, refused⟩ := (bind_returns _ _ _).mp refused
        dsimp only [uncurry] at refused
        cases pushRes with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at refused
          exact .push_err withinInput start root index skipped parsed (refused ▸ pushed)
        | Ok slot =>
          simp only [bind_ok] at refused
          obtain ⟨cursor, entered, loop⟩ := (bind_returns _ _ _).mp refused
          exact .loop_err withinInput start slot root index cursor skipped parsed pushed entered
            (decode_loop_trace_of_eval loop)

theorem decode_eq_of_root_trace {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {start slot : Usize} {root : Node} {index : parse.Index capacity} {cursor : parse.Cursor}
    {result : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
    (withinInput : input.length ≤ limits.input_bytes_max.val)
    (skipped : parse.skip input 0#usize mode = ok (.Ok start))
    (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
    (pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index))
    (entered : parse.enter 0#usize root 0#usize = ok cursor)
    (trace : DecodeLoopTrace input limits mode index cursor result) :
    parse.decode capacity input limits mode = ok result := by
  have notTooLarge : ¬ Slice.len input > limits.input_bytes_max := by
    change ¬ limits.input_bytes_max < Slice.len input
    rw [UScalar.lt_equiv, Slice.len_val]
    omega
  unfold parse.decode
  simp only [notTooLarge, ↓reduceIte, skipped, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    parsed]
  change (do
    let x ← parse.Index.push (emptyIndex capacity) root
    let cf ← core.result.Result.Insts.CoreOpsTry.branch x.1
    match cf with
    | .Continue _ =>
      let c ← parse.enter 0#usize root 0#usize
      parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
        limits.string_bytes_max mode x.2 c
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (parse.Index capacity) (core.convert.FromSame fictionet_proto_json.Error) residual) = ok result
  rw [pushed, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, entered]
  exact decode_loop_of_trace trace

theorem decode_spec_of_rank {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling)
    {Inv : parse.Index capacity → parse.Cursor → Prop}
    {Post : core.result.Result (parse.Index capacity) fictionet_proto_json.Error → Prop}
    (rank : parse.Index capacity → parse.Cursor → Nat)
    (onErr : ∀ err, Post (.Err err))
    (onRoot : ∀ start root slot index cursor,
      input.length ≤ limits.input_bytes_max.val →
      parse.skip input 0#usize mode = ok (.Ok start) →
      parse.value input start 0#usize limits mode = ok (.Ok root) →
      parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index) →
      parse.enter 0#usize root 0#usize = ok cursor →
      Inv index cursor)
    (onEnterFits : ∀ start root,
      input.length ≤ limits.input_bytes_max.val →
      parse.skip input 0#usize mode = ok (.Ok start) →
      parse.value input start 0#usize limits mode = ok (.Ok root) →
      root.kind = .Object ∨ root.kind = .Array → (0#usize : Usize).val < Usize.max)
    (onDone : ∀ index cursor, Inv index cursor → cursor.parent = NO_NODE →
      WP.spec (parse.finish input index cursor.position mode) Post)
    (onStep : ∀ index cursor, Inv index cursor → cursor.parent ≠ NO_NODE →
      WP.spec (parse.Index.step index input cursor limits mode) (fun pair =>
        match pair.1 with
        | .Err err => Post (.Err err)
        | .Ok following => Inv pair.2 following ∧ rank pair.2 following < rank index cursor)) :
    WP.spec (parse.decode capacity input limits mode) Post := by
  unfold parse.decode
  by_cases tooLarge : Slice.len input > limits.input_bytes_max
  · simp only [tooLarge, ↓reduceIte, WP.spec_ok]
    exact onErr .InputLimit
  · simp only [tooLarge, ↓reduceIte]
    have withinInput : input.length ≤ limits.input_bytes_max.val := by
      change ¬ limits.input_bytes_max < Slice.len input at tooLarge
      rw [UScalar.lt_equiv, Slice.len_val] at tooLarge
      omega
    obtain ⟨skipRes, skipped, _⟩ := ok_value (skip_spec input 0#usize mode)
    rw [skipped, bind_ok]
    cases skipRes with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, onErr err]
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨valRes, parsed, _⟩ := ok_value (value_total input start 0#usize limits mode)
      rw [parsed, bind_ok]
      cases valRes with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, onErr err]
      | Ok root =>
        simp only [bind_ok]
        change WP.spec (do
          let x ← parse.Index.push (emptyIndex capacity) root
          let cf ← core.result.Result.Insts.CoreOpsTry.branch x.1
          match cf with
          | .Continue _ =>
            let c ← parse.enter 0#usize root 0#usize
            parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
              limits.string_bytes_max mode x.2 c
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (parse.Index capacity) (core.convert.FromSame fictionet_proto_json.Error) residual) Post
        by_cases hasRoom : (0#usize : Usize).val < capacity.val
        · obtain ⟨⟨pushRes, index⟩, pushed, pushSpec⟩ :=
            ok_value (push_room_spec (emptyIndex capacity) root hasRoom)
          have pushOk : pushRes = .Ok 0#usize := pushSpec.statusEq
          rw [pushed, bind_ok, pushOk]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          obtain ⟨cursor, entered, _⟩ :=
            ok_value (enter_parts_total 0#usize root.kind root.span.end root.parent 0#usize
              (onEnterFits start root withinInput skipped parsed))
          have entered' : parse.enter 0#usize root 0#usize = ok cursor :=
            (enter_eq_enter_parts 0#usize root 0#usize).trans entered
          rw [entered', bind_ok]
          exact decode_loop_spec_of_rank rank onDone onStep
            (onRoot start root 0#usize index cursor withinInput skipped parsed (pushOk ▸ pushed) entered')
        · have full : capacity.val ≤ (emptyIndex capacity).len.val := by
            change capacity.val ≤ (0#usize : Usize).val
            omega
          rw [push_full (emptyIndex capacity) root full, bind_ok]
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, onErr .ValueLimit]

theorem decode_eq_decode_with (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) :
    decode capacity input limits = decode_with capacity input limits .Alternate := by rfl

theorem decode_canonical_eq_decode_with (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) :
    decode_canonical capacity input limits = decode_with capacity input limits .Canonical := by rfl

theorem decode_with_ok_iff (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (document : Document capacity) :
    decode_with capacity input limits mode = ok (.Ok document) ↔
      ∃ index, parse.decode capacity input limits mode = ok (.Ok index) ∧
        document = Document.mk input index limits := by
  constructor
  · intro decoded
    unfold decode_with at decoded
    obtain ⟨res, parsed, decoded⟩ := (bind_returns _ _ _).mp decoded
    cases res with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
    | Ok index =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq,
        core.result.Result.Ok.injEq] at decoded
      exact ⟨index, parsed, decoded.symm⟩
  · rintro ⟨index, parsed, rfl⟩
    simp [decode_with, parsed, core.result.Result.Insts.CoreOpsTry.branch]

theorem decode_with_err_iff (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (err : fictionet_proto_json.Error) :
    decode_with capacity input limits mode = ok (.Err err) ↔
      parse.decode capacity input limits mode = ok (.Err err) := by
  constructor
  · intro refused
    unfold decode_with at refused
    obtain ⟨res, parsed, refused⟩ := (bind_returns _ _ _).mp refused
    cases res with
    | Ok _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at refused
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at refused
      exact refused ▸ parsed
  · intro refused
    simp [decode_with, refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem decode_with_total {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (total : WP.spec (parse.decode capacity input limits mode) (fun _ => True)) :
    WP.spec (decode_with capacity input limits mode) (fun _ => True) := by
  unfold decode_with
  apply WP.spec_bind total
  intro res _
  cases res with
  | Ok _ => simp [core.result.Result.Insts.CoreOpsTry.branch]
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end JsonProtoSpec.Runtime
