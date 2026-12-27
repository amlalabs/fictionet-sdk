module

public import JsonProofs.Lemmas.ParserRefusalWork
import all JsonProofs.Lemmas.ParserWhitespace

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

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
  cases result with
  | Ok following =>
    cases step_ok_of_eval attempt with
    | close _ _ _ skipped _ byteRead _ _ =>
      obtain ⟨count, reads, bounded⟩ := skip_byte_reads skipped
      exact ⟨count + 1, .dispatch skipped reads byteRead, by omega⟩
    | child _ _ _ skipped _ byteRead _ _ _ =>
      obtain ⟨count, reads, bounded⟩ := skip_byte_reads skipped
      exact ⟨count + 1, .dispatch skipped reads byteRead, by omega⟩
    | comma _ _ _ skipped _ byteRead _ _ _ _ _ _ =>
      obtain ⟨count, reads, bounded⟩ := skip_byte_reads skipped
      exact ⟨count + 1, .dispatch skipped reads byteRead, by omega⟩
  | Err err =>
    cases step_err_of_eval attempt with
    | skip_err skipped _ =>
      obtain ⟨count, reads, bounded⟩ := skip_byte_reads skipped
      exact ⟨count, .refused skipped reads, by omega⟩
    | close_err _ _ _ skipped _ byteRead _ _ =>
      obtain ⟨count, reads, bounded⟩ := skip_byte_reads skipped
      exact ⟨count + 1, .dispatch skipped reads byteRead, by omega⟩
    | child_err _ _ _ skipped _ byteRead _ _ _ =>
      obtain ⟨count, reads, bounded⟩ := skip_byte_reads skipped
      exact ⟨count + 1, .dispatch skipped reads byteRead, by omega⟩
    | comma_err _ _ _ skipped _ byteRead _ _ _ _ _ =>
      obtain ⟨count, reads, bounded⟩ := skip_byte_reads skipped
      exact ⟨count + 1, .dispatch skipped reads byteRead, by omega⟩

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
  cases step_ok_of_eval stepped with
  | close position parent token spaces _ byteRead isClose closed =>
    have nonzero : closeDelimiter parent.kind ≠ 0#u8 := by cases parent.kind <;> decide
    have _ := byte_in_bounds byteRead (isClose ▸ nonzero)
    have advance := (close_progress closed).2
    exact ⟨position, spaces, by omega⟩
  | child position _ _ spaces _ _ _ _ added =>
    have ⟨_, positionBound⟩ := skip_progress within spaces
    have ⟨advance, _⟩ := child_position_progress positionBound added
    exact ⟨position, spaces, advance⟩
  | comma position nextPos _ spaces _ byteRead _ _ _ advVal followingEq _ =>
    have _ := byte_in_bounds byteRead (by decide)
    have ends : following.position = nextPos := by rw [followingEq]
    exact ⟨position, spaces, by rw [ends, advVal]; omega⟩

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

/-- Outer-loop whitespace and dispatch read budget for a `DecodeLoopTrace`. -/
structure DecodeLoopDispatchReads {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (index : parse.Index capacity)
    (cursor : parse.Cursor)
    (outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error) where
  ending : parse.Index capacity
  last : parse.Cursor
  continued : Nat
  terminal : Nat
  reads : ParserDispatchReads input limits mode index cursor continued ending last
  final : TerminalDispatchReads input limits mode ending last outcome terminal
  bound : continued + terminal ≤ 2 * (input.length - cursor.position.val) + 2

/-- The translated loop's outer whitespace and dispatch reads have a
finite budget for either success or refusal. This includes the final
finish or failed step and excludes calls inside child processing. -/
theorem decode_loop_dispatch_reads_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index : parse.Index capacity}
    {cursor : parse.Cursor} {outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
    (within : cursor.position.val ≤ input.length)
    (returned : DecodeLoopTrace input limits mode index cursor outcome) :
    Nonempty (DecodeLoopDispatchReads input limits mode index cursor outcome) := by
  obtain ⟨tr⟩ := decode_loop_trace input limits mode index cursor outcome returned
  obtain ⟨continued, reads, readsBound⟩ := tr.steps.dispatch_reads within
  obtain ⟨moves, lastBound⟩ := tr.steps.bounded within
  have terminalTrace : ∃ terminal, TerminalDispatchReads input limits mode tr.ending tr.finalCursor outcome terminal ∧
      terminal ≤ input.length - tr.finalCursor.position.val + 2 := by
    cases tr.stop with
    | finished closed finished =>
      cases outcome with
      | Ok final =>
        have skipRead := ((finish_ok_iff input tr.ending final tr.finalCursor.position mode).mp finished).2
        obtain ⟨count, traced, bounded⟩ := skip_byte_reads skipRead
        exact ⟨count, .finish closed finished skipRead traced, by omega⟩
      | Err err =>
        cases finish_err_cases finished with
        | skipErr skipErr =>
          obtain ⟨count, traced, bounded⟩ := skip_byte_reads skipErr
          exact ⟨count, .finish closed finished skipErr traced, by omega⟩
        | trailing stop _ skipOk _ =>
          obtain ⟨count, traced, bounded⟩ := skip_byte_reads skipOk
          exact ⟨count, .finish closed finished skipOk traced, by omega⟩
    | refused opened error refused attempt same =>
      cases same
      obtain ⟨count, traced, bounded⟩ := step_dispatch_reads attempt
      exact ⟨count, .refuse opened attempt traced, bounded⟩
  obtain ⟨terminal, traced, bounded⟩ := terminalTrace
  exact ⟨{
    ending := tr.ending
    last := tr.finalCursor
    continued := continued
    terminal := terminal
    reads := reads
    final := traced
    bound := by omega
  }⟩

/-- Full dispatch-read budget for `parse.decode`, covering input-limit refusal,
initialization refusals, and outer-loop executions. -/
inductive DecodeDispatchReads {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error) : Prop where
  | input_limit (exceeded : Slice.len input > limits.input_bytes_max)
  | skip_err (initial : Nat) (error : fictionet_proto_json.Error)
      (skip : parse.skip input 0#usize mode = ok (.Err error))
      (reads : SkipByteReads input mode 0#usize (.Err error) initial)
      (bound : initial ≤ 2 * input.length + 2)
  | value_err (start : Usize) (initial : Nat) (error : fictionet_proto_json.Error)
      (skip : parse.skip input 0#usize mode = ok (.Ok start))
      (reads : SkipByteReads input mode 0#usize (.Ok start) initial)
      (valErr : parse.value input start 0#usize limits mode = ok (.Err error))
      (bound : initial ≤ 2 * input.length + 2)
  | push_err (start : Usize) (root : Node) (initial : Nat) (error : fictionet_proto_json.Error)
      (refused : parse.Index capacity)
      (skip : parse.skip input 0#usize mode = ok (.Ok start))
      (reads : SkipByteReads input mode 0#usize (.Ok start) initial)
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
      (pushErr : parse.Index.push (emptyIndex capacity) root = ok (.Err error, refused))
      (bound : initial ≤ 2 * input.length + 2)
  | loop (start : Usize) (root : Node) (slot : Usize) (first : parse.Index capacity)
      (cursor : parse.Cursor) (ending : parse.Index capacity) (last : parse.Cursor)
      (initial continued terminal : Nat)
      (skip : parse.skip input 0#usize mode = ok (.Ok start))
      (reads : SkipByteReads input mode 0#usize (.Ok start) initial)
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
      (pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, first))
      (entered : parse.enter 0#usize root 0#usize = ok cursor)
      (run : ParserDispatchReads input limits mode first cursor continued ending last)
      (final : TerminalDispatchReads input limits mode ending last outcome terminal)
      (bound : initial + continued + terminal ≤ 2 * input.length + 2)

/-- Include the initial whitespace scan in the budget. The input limit
bypasses it, and a refusal during initialization has no outer-loop reads. -/
theorem decode_dispatch_reads_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
    (decoded : parse.decode capacity input limits mode = ok outcome) :
    DecodeDispatchReads input limits mode outcome := by
  cases outcome with
  | Ok final =>
    obtain ⟨rt⟩ := decode_ok_of_eval decoded
    obtain ⟨initial, initialReads, _⟩ := skip_byte_reads rt.skipped
    have ⟨_, progresses, bound⟩ := value_progress rt.parsed
    have same := enter_position rt.entered
    have within : rt.cursor.position.val ≤ input.length := by rw [same]; exact bound
    obtain ⟨res⟩ := decode_loop_dispatch_reads_bound within rt.trace
    have initialExact := initialReads.success_count
    have positionEq := congrArg (fun position : Usize => position.val) same
    change 0 + initial = rt.start.val + 1 at initialExact
    have := res.bound
    exact .loop rt.start rt.root rt.slot rt.index rt.cursor res.ending res.last
      initial res.continued res.terminal rt.skipped initialReads rt.parsed rt.pushed rt.entered
      res.reads res.final (by omega)
  | Err err =>
    cases decode_err_of_eval decoded with
    | input_limit tooLarge _ =>
      have exceeded : Slice.len input > limits.input_bytes_max := by
        change limits.input_bytes_max < Slice.len input
        rw [UScalar.lt_equiv, Slice.len_val]
        exact tooLarge
      exact .input_limit exceeded
    | skip_err _ skipErr =>
      obtain ⟨initial, initialReads, initialBound⟩ := skip_byte_reads skipErr
      exact .skip_err initial err skipErr initialReads (by omega)
    | value_err _ start skipOk valErr =>
      obtain ⟨initial, initialReads, initialBound⟩ := skip_byte_reads skipOk
      exact .value_err start initial err skipOk initialReads valErr (by omega)
    | push_err _ start root refused skipOk parsed pushErr =>
      obtain ⟨initial, initialReads, initialBound⟩ := skip_byte_reads skipOk
      exact .push_err start root initial err refused skipOk initialReads parsed pushErr (by omega)
    | loop_err _ start slot root first cursor skipOk parsed pushed entered loopTrace =>
      obtain ⟨initial, initialReads, _⟩ := skip_byte_reads skipOk
      have ⟨_, progresses, bound⟩ := value_progress parsed
      have same := enter_position entered
      have within : cursor.position.val ≤ input.length := by rw [same]; exact bound
      obtain ⟨res⟩ := decode_loop_dispatch_reads_bound within loopTrace
      have initialExact := initialReads.success_count
      have positionEq := congrArg (fun position : Usize => position.val) same
      change 0 + initial = start.val + 1 at initialExact
      have := res.bound
      exact .loop start root slot first cursor res.ending res.last
        initial res.continued res.terminal skipOk initialReads parsed pushed entered
        res.reads res.final (by omega)

end JsonProtoSpec.Runtime
