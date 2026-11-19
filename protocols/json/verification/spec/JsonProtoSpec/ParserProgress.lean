module

public import JsonProtoSpec.ValueProgress

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem colon_prefix_progress {input : Slice U8} {ending start : Usize}
    {span parsedSpan : Span} {mode : Spelling}
    (inside : ending.val ≤ input.length)
    (accepted : (do
      let result ← parse.skip input ending mode
      let branch ← core.result.Result.Insts.CoreOpsTry.branch result
      match branch with
      | .Continue separator =>
        let token ← parse.byte input separator
        if token != 58#u8 then ok (core.result.Result.Err fictionet_proto_json.Error.Syntax)
        else
          let next ← separator + 1#usize
          let result ← parse.skip input next mode
          let branch ← core.result.Result.Insts.CoreOpsTry.branch result
          match branch with
          | .Continue afterColon => ok (core.result.Result.Ok (afterColon, span))
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Usize × Span) (core.convert.FromSame fictionet_proto_json.Error) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Usize × Span) (core.convert.FromSame fictionet_proto_json.Error) residual) = ok (.Ok (start, parsedSpan))) :
    ending.val < start.val ∧ start.val ≤ input.length := by
  obtain ⟨skipped, skipBefore, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases skipped with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok separator =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
    obtain ⟨token, read, accepted⟩ := (bind_returns _ _ _).mp accepted
    by_cases colon : token = 58#u8
    · subst token
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at accepted
      have separatorInside := byte_in_bounds read (by decide)
      obtain ⟨next, addition, accepted⟩ := (bind_returns _ _ _).mp accepted
      have advances := advance_value addition
      obtain ⟨tail, skipAfter, accepted⟩ := (bind_returns _ _ _).mp accepted
      cases tail with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok afterColon =>
        simp only [bind_ok] at accepted
        have same := congrArg Prod.fst (core.result.Result.Ok.inj (ok_injective accepted))
        change afterColon = start at same
        subst start
        have before := skip_progress inside skipBefore
        have after := skip_progress (by omega) skipAfter
        exact ⟨by omega, after.2⟩
    · rw [ite_eq_left (bne_iff_ne.mpr colon)] at accepted
      simp at accepted

/-- For a successful object child, the prefix consumes the quoted name and
colon. For an array child, the value starts at the original position. -/
theorem child_prefix_progress {input : Slice U8} {parent : Node}
    {position start : Usize} {limits : fictionet_proto_json.Limits} {spelling : Spelling} {memberName : Span}
    (bounded : position.val ≤ input.length)
    (accepted : parse.child_prefix input parent position limits spelling = ok (.Ok (start, memberName))) :
    position.val ≤ start.val ∧ start.val ≤ input.length := by
  cases kind : parent.kind <;>
    simp only [parse.child_prefix, kind, bind_ok, Bool.false_eq_true, ↓reduceIte] at accepted
  case Object =>
    split at accepted
    · simp at accepted
    · obtain ⟨quoted, nameRead, accepted⟩ := (bind_returns _ _ _).mp accepted
      cases quoted with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok ending =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
        have nameBounds := string_progress nameRead
        have afterName := colon_prefix_progress (span := ⟨position, ending⟩) nameBounds.2.1 accepted
        exact ⟨by omega, afterName.2⟩
  all_goals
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
  obtain ⟨_, _, _, node, _, _, _, _, prefixRead, value, _, _, _, entered⟩ := child_stages added
  have start := child_prefix_progress within prefixRead
  have ⟨_, consumed, bounded⟩ := value_progress value
  have positionEq := enter_position entered
  change following.position = node.span.end at positionEq
  rw [positionEq]
  exact ⟨by omega, bounded⟩

/-- Every successful outer parser step moves strictly forward in the source.
Closing delimiters and commas consume one byte; child steps consume a value. -/
theorem step_position_progress {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (within : cursor.position.val ≤ input.length)
    (stepped : parse.Index.step index input cursor limits spelling = ok (.Ok following, next)) :
    cursor.position.val < following.position.val ∧ following.position.val ≤ input.length := by
  unfold parse.Index.step at stepped
  obtain ⟨skipped, spaces, rest⟩ := (bind_returns _ _ _).mp stepped
  cases skipped with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
    have ⟨afterSpace, positionBound⟩ := skip_progress within spaces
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
      exact ⟨by omega, by omega⟩
    · cases phase : cursor.phase <;> rw [phase] at rest
      · have ⟨advance, bounded⟩ := child_position_progress positionBound rest
        exact ⟨by omega, bounded⟩
      · have ⟨advance, bounded⟩ := child_position_progress positionBound rest
        exact ⟨by omega, bounded⟩
      · dsimp only at rest
        by_cases comma : token = 44#u8
        · subst token
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at rest
          obtain ⟨ending, added, returned⟩ := (bind_returns _ _ _).mp rest
          have same := core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective returned))
          have ends : following.position = ending := (congrArg parse.Cursor.position same).symm
          have advance := advance_value added
          have commaInside := byte_in_bounds read (by decide)
          rw [ends]
          exact ⟨by omega, by omega⟩
        · rw [ite_eq_left (bne_iff_ne.mpr comma)] at rest
          simp at rest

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

/-- A translated loop that returns to its caller has a finite trace of
successful continuations followed by a finish or an explicit refusal. -/
theorem decode_loop_trace {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (spelling : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor)
    (outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error)
    (within : cursor.position.val ≤ input.length)
    (decoded : parse.decode_loop input limits.input_bytes_max limits.depth_max
      limits.object_members_max limits.string_bytes_max spelling index cursor = ok outcome) :
    ∃ count ending finalCursor,
      ParserSteps input limits spelling index cursor count ending finalCursor ∧
      ((finalCursor.parent = NO_NODE ∧
        parse.finish input ending finalCursor.position spelling = ok outcome) ∨
        (finalCursor.parent ≠ NO_NODE ∧ ∃ error refused,
          parse.Index.step ending input finalCursor limits spelling = ok (.Err error, refused) ∧
          outcome = .Err error)) := by
  induction rank : input.length - cursor.position.val using Nat.strong_induction_on
      generalizing index cursor with
  | h remaining ih =>
    rw [parse.decode_loop] at decoded
    split at decoded
    · rename_i finished
      exact ⟨0, index, cursor, .stopped, Or.inl ⟨finished, decoded⟩⟩
    · rename_i openContainer
      obtain ⟨⟨stepped, next⟩, step, rest⟩ := (bind_returns _ _ _).mp decoded
      dsimp only [uncurry] at rest
      cases stepped with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
        exact ⟨0, index, cursor, .stopped, Or.inr ⟨openContainer, error, next, step, rest.symm⟩⟩
      | Ok following =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
        have ⟨moves, bounded⟩ := step_position_progress within step
        have decreasing : input.length - following.position.val < remaining := by omega
        obtain ⟨count, ending, finalCursor, path, stop⟩ :=
          ih _ decreasing next following bounded rest rfl
        exact ⟨count + 1, ending, finalCursor, .continued openContainer step path, stop⟩

/-- Either successful document decoder has a finite outer trace with
strictly fewer steps than source bytes. The separately read root consumed
at least one byte before that trace began. -/
theorem document_step_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits spelling = ok (.Ok document)) :
    ∃ count index cursor ending finalCursor,
      ParserSteps input limits spelling index cursor count ending finalCursor ∧
      count < input.length ∧ finalCursor.parent = NO_NODE ∧
      parse.finish input ending finalCursor.position spelling = ok (.Ok document.index) := by
  have parsed := (document_parse_result decoded).2.2
  obtain ⟨_, root, _, index, cursor, _, read, _, entered, loop⟩ := decode_initial_stages parsed
  have ends : cursor.position = root.span.end := enter_position entered
  have ⟨_, advances, bounded⟩ := value_progress read
  have within : cursor.position.val ≤ input.length := ends ▸ bounded
  obtain ⟨count, ending, finalCursor, trace, stopped⟩ :=
    decode_loop_trace input limits spelling index cursor (.Ok document.index) within loop
  have ⟨consumed, completed⟩ := trace.bounded within
  rcases stopped with finish | ⟨_, error, _, _, refused⟩
  · rw [ends] at consumed
    exact ⟨count, index, cursor, ending, finalCursor, trace, by omega, finish⟩
  · cases refused

end JsonProtoSpec.Runtime
