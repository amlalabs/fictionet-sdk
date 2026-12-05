module

public import JsonProofs.Lemmas.ValueProgress
public import JsonProofs.Effect.Parser.Decode

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- For a successful object child, the prefix consumes the quoted name and
colon. For an array child, the value starts at the original position. -/
theorem child_prefix_progress {input : Slice U8} {parent : Node}
    {position start : Usize} {limits : fictionet_proto_json.Limits} {spelling : Spelling} {memberName : Span}
    (bounded : position.val ≤ input.length)
    (accepted : parse.child_prefix input parent position limits spelling = ok (.Ok (start, memberName))) :
    position.val ≤ start.val ∧ start.val ≤ input.length := by
  by_cases isObj : parent.kind = .Object
  · obtain ⟨st⟩ := child_prefix_object_ok isObj accepted
    have nameBounds := string_progress st.quoted
    have before := skip_progress nameBounds.2.1 st.beforeColon
    have colonInside := byte_in_bounds st.colon (by decide)
    have after := skip_progress (by have := st.afterColon_val; omega) st.afterName
    exact ⟨by have := st.afterColon_val; omega, after.2⟩
  · rw [child_prefix_non_object input parent position limits spelling isObj] at accepted
    have same := congrArg Prod.fst (core.result.Result.Ok.inj (ok_injective accepted))
    change position = start at same
    subst start
    exact ⟨Nat.le_refl _, bounded⟩

/-- A successful child step consumes a value after any member prefix. -/
theorem child_position_progress {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (within : position.val ≤ input.length)
    (added : parse.Index.child index input cursor position limits spelling = ok (.Ok following, next)) :
    position.val < following.position.val ∧ following.position.val ≤ input.length := by
  obtain ⟨st⟩ := child_stages added
  have start := child_prefix_progress within st.prefix_read
  have ⟨_, consumed, bounded⟩ := value_progress st.parsed
  have positionEq := enter_position st.entered
  dsimp only at positionEq
  rw [positionEq]
  exact ⟨by omega, bounded⟩

/-- Every successful outer parser step moves strictly forward in the source.
Closing delimiters and commas consume one byte; child steps consume a value. -/
theorem step_position_progress {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (within : cursor.position.val ≤ input.length)
    (stepped : parse.Index.step index input cursor limits spelling = ok (.Ok following, next)) :
    cursor.position.val < following.position.val ∧ following.position.val ≤ input.length := by
  cases step_ok_of_eval stepped with
  | close position parent token skipped _ byteRead isClose closed =>
    have ⟨afterSpace, _⟩ := skip_progress within skipped
    have nonzero : closeDelimiter parent.kind ≠ 0#u8 := by cases parent.kind <;> decide
    have positionInside := byte_in_bounds byteRead (isClose ▸ nonzero)
    have advance := (close_progress closed).2
    exact ⟨by omega, by omega⟩
  | child position _ _ skipped _ _ _ _ added =>
    have ⟨afterSpace, positionBound⟩ := skip_progress within skipped
    have ⟨advance, bounded⟩ := child_position_progress positionBound added
    exact ⟨by omega, bounded⟩
  | comma position nextPos _ skipped _ byteRead _ _ _ advVal followingEq _ =>
    have ⟨afterSpace, _⟩ := skip_progress within skipped
    have commaInside := byte_in_bounds byteRead (by decide)
    have ends : following.position = nextPos := by rw [followingEq]
    rw [ends]
    exact ⟨by omega, by omega⟩

/-- A finite sequence of successful steps of the translated outer loop. -/
inductive ParserSteps {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits) (spelling : Spelling) :
    parse.Index capacity → parse.Cursor → Nat → parse.Index capacity → parse.Cursor → Prop where
  | stopped : ParserSteps input limits spelling index cursor 0 index cursor
  | continued (openContainer : cursor.parent ≠ NO_NODE)
      (success : parse.Index.step index input cursor limits spelling = ok (.Ok following, next))
      (tail : ParserSteps input limits spelling next following count ending finalCursor) :
      ParserSteps input limits spelling index cursor (count + 1) ending finalCursor

/-- A sequence from an in-bounds cursor has at most one successful outer
step per source byte available at its starting cursor. -/
theorem ParserSteps.bounded {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {spelling : Spelling} {index ending : parse.Index capacity} {cursor finalCursor : parse.Cursor}
    {count : Nat}
    (run : ParserSteps input limits spelling index cursor count ending finalCursor)
    (within : cursor.position.val ≤ input.length) :
    cursor.position.val + count ≤ finalCursor.position.val ∧ finalCursor.position.val ≤ input.length := by
  induction run with
  | stopped => exact ⟨by omega, within⟩
  | continued _ success _ ih =>
    have ⟨advance, bounded⟩ := step_position_progress within success
    obtain ⟨consumption, endBound⟩ := ih bounded
    exact ⟨by omega, endBound⟩

/-- There is no infinite sequence of outer parser continuations from an
in-bounds cursor. The well-founded rank is the number of unread bytes. -/
theorem step_well_founded (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (spelling : Spelling) :
    WellFounded (fun (next current : parse.Index capacity × parse.Cursor) =>
      current.2.position.val ≤ input.length ∧ current.2.parent ≠ NO_NODE ∧
        parse.Index.step current.1 input current.2 limits spelling = ok (.Ok next.2, next.1)) := by
  apply Subrelation.wf (r := (measure fun state : parse.Index capacity × parse.Cursor =>
    input.length - state.2.position.val).rel)
  · intro next current ⟨inside, _, step⟩
    obtain ⟨advancing, bounded⟩ := step_position_progress inside step
    exact Nat.sub_lt_sub_left (advancing.trans_le bounded) advancing
  · exact (measure _).wf

/-- Terminal outcome reached at the end of a `ParserSteps` run. -/
inductive ParserStop {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (spelling : Spelling) (ending : parse.Index capacity) (finalCursor : parse.Cursor)
    (outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error) : Prop where
  | finished (atRoot : finalCursor.parent = NO_NODE)
      (finish : parse.finish input ending finalCursor.position spelling = ok outcome)
  | refused (openContainer : finalCursor.parent ≠ NO_NODE)
      (error : fictionet_proto_json.Error) (refusedIndex : parse.Index capacity)
      (stepErr : parse.Index.step ending input finalCursor limits spelling = ok (.Err error, refusedIndex))
      (outcome_eq : outcome = .Err error)

/-- A finite step-count trace paired with its terminal finish or refusal. -/
structure ParserTraceOutcome {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (spelling : Spelling)
    (index : parse.Index capacity) (cursor : parse.Cursor)
    (outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error) where
  count : Nat
  ending : parse.Index capacity
  finalCursor : parse.Cursor
  steps : ParserSteps input limits spelling index cursor count ending finalCursor
  stop : ParserStop input limits spelling ending finalCursor outcome

/-- A translated loop trace has a finite sequence of successful continuations
followed by a finish or an explicit refusal. -/
theorem decode_loop_trace {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (spelling : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor)
    (outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error)
    (decoded : DecodeLoopTrace input limits spelling index cursor outcome) :
    Nonempty (ParserTraceOutcome input limits spelling index cursor outcome) := by
  induction decoded with
  | done atRoot finished =>
    exact ⟨{
      count := 0
      ending := _
      finalCursor := _
      steps := .stopped
      stop := .finished atRoot finished
    }⟩
  | step_err running refused =>
    exact ⟨{
      count := 0
      ending := _
      finalCursor := _
      steps := .stopped
      stop := .refused running _ _ refused rfl
    }⟩
  | step_ok running stepped _ ih =>
    obtain ⟨ih⟩ := ih
    exact ⟨{
      count := ih.count + 1
      ending := ih.ending
      finalCursor := ih.finalCursor
      steps := .continued running stepped ih.steps
      stop := ih.stop
    }⟩

/-- Bounded outer-step trace for an accepted document decode. -/
structure DocumentStepBound {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (spelling : Spelling)
    (document : fictionet_proto_json.Document capacity) where
  count : Nat
  index : parse.Index capacity
  cursor : parse.Cursor
  ending : parse.Index capacity
  finalCursor : parse.Cursor
  steps : ParserSteps input limits spelling index cursor count ending finalCursor
  bound : count < input.length
  atRoot : finalCursor.parent = NO_NODE
  finished : parse.finish input ending finalCursor.position spelling = ok (.Ok document.index)

/-- Either successful document decoder has a finite outer trace with
strictly fewer steps than source bytes. The separately read root consumed
at least one byte before that trace began. -/
theorem document_step_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits spelling = ok (.Ok document)) :
    Nonempty (DocumentStepBound input limits spelling document) := by
  have parsed := (document_parse_result decoded).2.2
  obtain ⟨rootSt⟩ := decode_initial_stages parsed
  have ends : rootSt.cursor.position = rootSt.root.span.end := enter_position rootSt.entered
  have ⟨_, advances, bounded⟩ := value_progress rootSt.parsed
  have within : rootSt.cursor.position.val ≤ input.length := ends ▸ bounded
  obtain ⟨tr⟩ := decode_loop_trace input limits spelling rootSt.index rootSt.cursor
    (.Ok document.index) rootSt.trace
  have ⟨consumed, completed⟩ := tr.steps.bounded within
  cases tr.stop with
  | finished atRoot fin =>
    rw [ends] at consumed
    exact ⟨{
      count := tr.count
      index := rootSt.index
      cursor := rootSt.cursor
      ending := tr.ending
      finalCursor := tr.finalCursor
      steps := tr.steps
      bound := by omega
      atRoot := atRoot
      finished := fin
    }⟩
  | refused _ _ _ _ eqErr => cases eqErr

end JsonProtoSpec.Runtime
