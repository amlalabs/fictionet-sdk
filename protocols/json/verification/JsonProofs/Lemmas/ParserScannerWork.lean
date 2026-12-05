module

public import JsonProofs.Lemmas.ParserRefusalWork
import all JsonProofs.Lemmas.ParserWhitespace

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Count calls to the translated byte reader, including the final lookahead
or the first whitespace byte that causes canonical refusal. -/
inductive SkipByteReads (input : Slice U8) (mode : Spelling) :
    Usize → core.result.Result Usize fictionet_proto_json.Error → Nat → Prop where
  | stop (read : parse.byte input position = ok byte) (nonspace : jsonWhitespace byte = false) :
      SkipByteReads input mode position (.Ok position) 1
  | refuse (read : parse.byte input position = ok byte) (space : jsonWhitespace byte = true)
      (canonical : mode = .Canonical) :
      SkipByteReads input mode position (.Err .NonCanonical) 1
  | advance (read : parse.byte input position = ok byte) (space : jsonWhitespace byte = true)
      (alternate : mode = .Alternate) (added : position + 1#usize = ok next)
      (tail : SkipByteReads input mode next result count) :
      SkipByteReads input mode position result (count + 1)

theorem skip_byte_reads {input : Slice U8} {position : Usize} {mode : Spelling}
    {result : core.result.Result Usize fictionet_proto_json.Error}
    (returned : parse.skip input position mode = ok result) :
    ∃ count, SkipByteReads input mode position result count ∧ count ≤ input.length - position.val + 1 := by
  induction rank : input.length - position.val using Nat.strong_induction_on generalizing position with
  | h remaining ih =>
    change parse.skip_loop input mode position = ok result at returned
    rw [parse.skip_loop.eq_def] at returned
    obtain ⟨byte, read, checked⟩ := (bind_returns _ _ _).mp returned
    obtain ⟨classified, classifier, checked⟩ := (bind_returns _ _ _).mp checked
    have matched : classified = jsonWhitespace byte := by
      split at classifier <;> simp_all [jsonWhitespace]
    subst classified
    cases space : jsonWhitespace byte with
    | false =>
      simp only [space, Bool.false_eq_true, ↓reduceIte] at checked
      cases ok_injective checked
      exact ⟨1, .stop read space, by omega⟩
    | true =>
      simp only [space, ↓reduceIte] at checked
      cases mode with
      | Canonical =>
        simp only [bind_ok, ↓reduceIte] at checked
        cases ok_injective checked
        exact ⟨1, .refuse read space rfl, by omega⟩
      | Alternate =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at checked
        obtain ⟨next, added, tail⟩ := (bind_returns _ _ _).mp checked
        have byteSpec := parser_byte_spec input position
        rw [read, WP.spec_ok] at byteSpec
        have inside : position.val < input.length := by
          by_contra! outside
          rw [List.getElem?_eq_none outside] at byteSpec
          have zero : byte = 0#u8 := byteSpec
          rw [zero] at space
          cases space
        have advance := advance_value added
        have decreases : input.length - next.val < remaining := by omega
        obtain ⟨count, traced, bound⟩ := ih _ decreases (position := next) tail rfl
        exact ⟨count + 1, .advance read space rfl added traced, by omega⟩

/-- At the start of each outer step the scanner skips whitespace and, unless
that already refused, reads one dispatch byte. A sentinel call is also charged. -/
inductive StepDispatchReads (input : Slice U8) (mode : Spelling)
    (cursor : parse.Cursor) :
    core.result.Result parse.Cursor fictionet_proto_json.Error → Nat → Prop where
  | refused (skipped : parse.skip input cursor.position mode = ok (.Err error))
      (reads : SkipByteReads input mode cursor.position (.Err error) count) :
      StepDispatchReads input mode cursor (.Err error) count
  | dispatch (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (reads : SkipByteReads input mode cursor.position (.Ok position) count)
      (byteRead : parse.byte input position = ok byte) :
      StepDispatchReads input mode cursor result (count + 1)

theorem step_dispatch_reads {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} {cursor : parse.Cursor} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {result : core.result.Result parse.Cursor fictionet_proto_json.Error}
    (attempt : parse.Index.step index input cursor limits mode = ok (result, next)) :
    ∃ count, StepDispatchReads input mode cursor result count ∧
      count ≤ input.length - cursor.position.val + 2 := by
  unfold parse.Index.step at attempt
  obtain ⟨skipped, skipRead, attempt⟩ := (bind_returns _ _ _).mp attempt
  obtain ⟨count, reads, bounded⟩ := skip_byte_reads skipRead
  cases skipped with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at attempt
    obtain ⟨reason, traced, returned⟩ := (bind_returns _ _ _).mp attempt
    obtain ⟨value, valueRead, converted⟩ := (bind_returns _ _ _).mp traced
    have valueEq : error = value := ok_injective valueRead
    subst value
    have same : .Err error = result :=
      (ok_injective converted).trans (congrArg Prod.fst (ok_injective returned))
    exact ⟨count, same ▸ .refused skipRead reads, by omega⟩
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at attempt
    obtain ⟨_, _, attempt⟩ := (bind_returns _ _ _).mp attempt
    obtain ⟨_, _, attempt⟩ := (bind_returns _ _ _).mp attempt
    obtain ⟨_, byteRead, _⟩ := (bind_returns _ _ _).mp attempt
    exact ⟨count + 1, .dispatch skipRead reads byteRead, by omega⟩

private theorem SkipByteReads.count_eq {input : Slice U8} {mode : Spelling}
    {start : Usize} {result : core.result.Result Usize fictionet_proto_json.Error} {count : Nat}
    (reads : SkipByteReads input mode start result count) :
    match result with
    | .Ok ending => start.val + count = ending.val + 1
    | .Err _ => True := by
  induction reads with
  | stop => rfl
  | refuse => trivial
  | @advance position byte next result count _ _ _ added _ ih =>
    cases result with
    | Ok ending =>
      have moves := advance_value added
      simp only at ih ⊢
      omega
    | Err _ => trivial

theorem SkipByteReads.success_count {input : Slice U8} {mode : Spelling}
    {start ending : Usize} {count : Nat}
    (reads : SkipByteReads input mode start (.Ok ending) count) :
    start.val + count = ending.val + 1 := reads.count_eq

private theorem successful_dispatch_reaches {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (within : cursor.position.val ≤ input.length)
    (stepped : parse.Index.step index input cursor limits spelling = ok (.Ok following, next)) :
    ∃ position, parse.skip input cursor.position spelling = ok (.Ok position) ∧
      position.val < following.position.val := by
  unfold parse.Index.step at stepped
  obtain ⟨skipped, spaces, rest⟩ := (bind_returns _ _ _).mp stepped
  cases skipped with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
    have ⟨_, positionBound⟩ := skip_progress within spaces
    obtain ⟨parent, _, rest⟩ := (bind_returns _ _ _).mp rest
    obtain ⟨delimiter, dispatched, rest⟩ := (bind_returns _ _ _).mp rest
    obtain ⟨token, read, rest⟩ := (bind_returns _ _ _).mp rest
    split at rest
    · rename_i closes
      have nonzero : delimiter ≠ 0#u8 := by
        cases kind : parent.kind <;> simp only [kind] at dispatched <;>
          rw [← ok_injective dispatched] <;> decide
      have tokenNonzero : token ≠ 0#u8 := by rw [closes]; exact nonzero
      have positionInside := byte_in_bounds read tokenNonzero
      have advance := (close_progress rest).2
      exact ⟨position, spaces, by omega⟩
    · cases phase : cursor.phase <;> rw [phase] at rest
      · have ⟨advance, _⟩ := child_position_progress positionBound rest
        exact ⟨position, spaces, advance⟩
      · have ⟨advance, _⟩ := child_position_progress positionBound rest
        exact ⟨position, spaces, advance⟩
      · dsimp only at rest
        by_cases comma : token = 44#u8
        · subst token
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at rest
          obtain ⟨ending, added, returned⟩ := (bind_returns _ _ _).mp rest
          have same := core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective returned))
          have ends : following.position = ending := (congrArg parse.Cursor.position same).symm
          have advance := advance_value added
          have commaInside := byte_in_bounds read (by decide)
          exact ⟨position, spaces, by rw [ends, advance]; omega⟩
        · rw [ite_eq_left (bne_iff_ne.mpr comma)] at rest
          simp at rest

/-- Sum the whitespace and dispatch calls of successful outer steps. -/
inductive ParserDispatchReads {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : parse.Index capacity → parse.Cursor → Nat → parse.Index capacity →
      parse.Cursor → Prop where
  | stopped : ParserDispatchReads input limits mode index cursor 0 index cursor
  | continued (opened : cursor.parent ≠ NO_NODE)
      (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (read : StepDispatchReads input mode cursor (.Ok following) count)
      (tail : ParserDispatchReads input limits mode next following total ending last) :
      ParserDispatchReads input limits mode index cursor (count + total) ending last

theorem ParserSteps.dispatch_reads {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index ending : parse.Index capacity}
    {cursor last : parse.Cursor} (run : ParserSteps input limits mode index cursor steps ending last)
    (within : cursor.position.val ≤ input.length) :
    ∃ count, ParserDispatchReads input limits mode index cursor count ending last ∧
      count ≤ 2 * (last.position.val - cursor.position.val) := by
  induction run with
  | stopped => exact ⟨0, .stopped, by simp⟩
  | continued opened step rest ih =>
    obtain ⟨advance, bounded⟩ := step_position_progress within step
    obtain ⟨position, skipped, reaches⟩ := successful_dispatch_reaches within step
    obtain ⟨count, reads, _⟩ := step_dispatch_reads step
    obtain ⟨consumed, _⟩ := rest.bounded bounded
    obtain ⟨total, tail, totalBound⟩ := ih bounded
    refine ⟨count + total, .continued opened step reads tail, ?_⟩
    cases reads with
    | dispatch checked measured _ =>
      have same := core.result.Result.Ok.inj (ok_injective (checked.symm.trans skipped))
      subst position
      have exactCount := measured.success_count
      omega

/-- The terminal loop operation runs one final skip or attempts a step that
returns a parser error. Both branches expose their actual byte calls. -/
inductive TerminalDispatchReads {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (index : parse.Index capacity)
    (cursor : parse.Cursor) : core.result.Result (parse.Index capacity) fictionet_proto_json.Error →
      Nat → Prop where
  | finish (closed : cursor.parent = NO_NODE)
      (attempt : parse.finish input index cursor.position mode = ok outcome)
      (skip : parse.skip input cursor.position mode = ok skipped)
      (reads : SkipByteReads input mode cursor.position skipped count) :
      TerminalDispatchReads input limits mode index cursor outcome count
  | refuse (opened : cursor.parent ≠ NO_NODE)
      (attempt : parse.Index.step index input cursor limits mode = ok (.Err error, refused))
      (reads : StepDispatchReads input mode cursor (.Err error) count) :
      TerminalDispatchReads input limits mode index cursor (.Err error) count

/-- The translated loop's outer whitespace and dispatch reads have a
finite budget for either success or refusal. This includes the final
finish or failed step and excludes calls inside child processing. -/
theorem decode_loop_dispatch_reads_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index : parse.Index capacity}
    {cursor : parse.Cursor} {outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
    (within : cursor.position.val ≤ input.length)
    (returned : parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
      limits.string_bytes_max mode index cursor = ok outcome) :
    ∃ ending last continued terminal,
      ParserDispatchReads input limits mode index cursor continued ending last ∧
      TerminalDispatchReads input limits mode ending last outcome terminal ∧
      continued + terminal ≤ 2 * (input.length - cursor.position.val) + 2 := by
  obtain ⟨_, ending, last, run, stops⟩ :=
    decode_loop_trace input limits mode index cursor outcome within returned
  obtain ⟨continued, reads, readsBound⟩ := run.dispatch_reads within
  obtain ⟨moves, lastBound⟩ := run.bounded within
  have terminalTrace : ∃ terminal, TerminalDispatchReads input limits mode ending last outcome terminal ∧
      terminal ≤ input.length - last.position.val + 2 := by
    rcases stops with ⟨closed, finished⟩ | ⟨opened, error, refused, attempt, same⟩
    · have unfolded := finished
      unfold parse.finish at unfolded
      obtain ⟨skipped, skipRead, _⟩ := (bind_returns _ _ _).mp unfolded
      obtain ⟨count, traced, bounded⟩ := skip_byte_reads skipRead
      exact ⟨count, .finish closed finished skipRead traced, by omega⟩
    · cases same
      obtain ⟨count, traced, bounded⟩ := step_dispatch_reads attempt
      exact ⟨count, .refuse opened attempt traced, bounded⟩
  obtain ⟨terminal, traced, bounded⟩ := terminalTrace
  exact ⟨ending, last, continued, terminal, reads, traced, by omega⟩

/-- Include the initial whitespace scan in the budget. The input limit
bypasses it, and a refusal during initialization has no outer-loop reads. -/
theorem decode_dispatch_reads_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
    (decoded : parse.decode capacity input limits mode = ok outcome) :
    (Slice.len input > limits.input_bytes_max) ∨
      (∃ skipped initial, parse.skip input 0#usize mode = ok skipped ∧
        SkipByteReads input mode 0#usize skipped initial ∧
        ((∃ error, skipped = .Err error) ∨
          (∃ start error, skipped = .Ok start ∧ parse.value input start 0#usize limits mode = ok (.Err error)) ∨
          (∃ start root error refused, skipped = .Ok start ∧
            parse.value input start 0#usize limits mode = ok (.Ok root) ∧
            parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root =
              ok (.Err error, refused))) ∧ initial ≤ 2 * input.length + 2) ∨
      ∃ start root slot first cursor ending last initial continued terminal,
        parse.skip input 0#usize mode = ok (.Ok start) ∧ SkipByteReads input mode 0#usize (.Ok start) initial ∧
        parse.value input start 0#usize limits mode = ok (.Ok root) ∧
        parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root = ok (.Ok slot, first) ∧
        parse.enter 0#usize root 0#usize = ok cursor ∧
        ParserDispatchReads input limits mode first cursor continued ending last ∧
        TerminalDispatchReads input limits mode ending last outcome terminal ∧
        initial + continued + terminal ≤ 2 * input.length + 2 := by
  unfold parse.decode at decoded
  dsimp only at decoded
  split at decoded
  · rename_i exceeded
    exact .inl exceeded
  · obtain ⟨skipped, skipRead, decoded⟩ := (bind_returns _ _ _).mp decoded
    obtain ⟨initial, initialReads, initialBound⟩ := skip_byte_reads skipRead
    cases skipped with
    | Err error => exact .inr (.inl ⟨_, initial, skipRead, initialReads, .inl ⟨error, rfl⟩, by omega⟩)
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decoded
      obtain ⟨parsed, parsedRead, decoded⟩ := (bind_returns _ _ _).mp decoded
      cases parsed with
      | Err error =>
        exact .inr (.inl ⟨_, initial, skipRead, initialReads, .inr (.inl ⟨start, error, rfl, parsedRead⟩), by omega⟩)
      | Ok root =>
        simp only [bind_ok] at decoded
        obtain ⟨⟨reserved, first⟩, pushed, decoded⟩ := (bind_returns _ _ _).mp decoded
        dsimp only [uncurry] at decoded
        cases reserved with
        | Err error =>
          exact .inr (.inl ⟨_, initial, skipRead, initialReads,
            .inr (.inr ⟨start, root, error, first, rfl, parsedRead, pushed⟩), by omega⟩)
        | Ok slot =>
          simp only [bind_ok] at decoded
          obtain ⟨cursor, entered, returned⟩ := (bind_returns _ _ _).mp decoded
          have ⟨_, progresses, bound⟩ := value_progress parsedRead
          have same := enter_position entered
          have within : cursor.position.val ≤ input.length := by rw [same]; exact bound
          obtain ⟨ending, last, continued, terminal, run, final, bounded⟩ :=
            decode_loop_dispatch_reads_bound within returned
          have initialExact := initialReads.success_count
          have positionEq := congrArg (fun position : Usize => position.val) same
          change 0 + initial = start.val + 1 at initialExact
          refine .inr (.inr ⟨start, root, slot, first, cursor, ending, last, initial, continued, terminal,
            skipRead, initialReads, parsedRead, pushed, entered, run, final, ?_⟩)
          omega

end JsonProtoSpec.Runtime
