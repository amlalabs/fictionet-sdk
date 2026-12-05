module

public import JsonProofs.Lemmas.ParserScannerWork
import all JsonProofs.Lemmas.ParserWork
import all JsonProofs.Lemmas.ParserRefusalWork

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- An object prefix runs two whitespace scans around its colon probe.
An array prefix starts directly at its value. -/
inductive ChildPrefixReads (input : Slice U8) (mode : Spelling) (parent : Node)
    (position : Usize) : Nat → Prop where
  | array (nonobject : parent.kind ≠ .Object) : ChildPrefixReads input mode parent position 0
  | object (objectKind : parent.kind = .Object)
      (quoted : parse.string input position limits mode = ok (.Ok nameEnd))
      (beforeColon : parse.skip input nameEnd mode = ok (.Ok separator))
      (beforeReads : SkipByteReads input mode nameEnd (.Ok separator) before)
      (colon : parse.byte input separator = ok 58#u8)
      (advanced : afterColon.val = separator.val + 1)
      (afterName : parse.skip input afterColon mode = ok (.Ok start))
      (afterReads : SkipByteReads input mode afterColon (.Ok start) after) :
      ChildPrefixReads input mode parent position (before + 1 + after)

theorem child_prefix_reads {input : Slice U8} {mode : Spelling} {parent : Node}
    {position start : Usize} {limits : fictionet_proto_json.Limits} {span : Span}
    (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    ∃ count, ChildPrefixReads input mode parent position count ∧ count ≤ start.val - position.val := by
  by_cases objectKind : parent.kind = .Object
  · obtain ⟨_, quoted, _, separator, afterColon, beforeColon, colon, advanced, afterName⟩ :=
      child_prefix_stages objectKind accepted
    obtain ⟨before, beforeReads, _⟩ := skip_byte_reads beforeColon
    obtain ⟨after, afterReads, _⟩ := skip_byte_reads afterName
    have beforeExact := beforeReads.success_count
    have afterExact := afterReads.success_count
    obtain ⟨_, _, _, quotedBody, _⟩ := string_progress quoted
    obtain ⟨first, _, _, _, opening, body, _⟩ := quotedBody
    have openingAdvance := advance_value opening
    have bodyAdvance := body.work.1
    refine ⟨before + 1 + after, .object objectKind quoted beforeColon beforeReads colon advanced afterName afterReads, ?_⟩
    omega
  · exact ⟨0, .array objectKind, Nat.zero_le _⟩

/-- Only the child branch reaches prefix scans. The stored row count
distinguishes successful comma and close steps from successful insertion. -/
inductive StepChildPrefixReads {capacity : Usize} (input : Slice U8) (mode : Spelling)
    (limits : fictionet_proto_json.Limits) (index next : parse.Index capacity)
    (cursor following : parse.Cursor) : Nat → Prop where
  | noChild (unchanged : next.len = index.len) :
      StepChildPrefixReads input mode limits index next cursor following 0
  | child (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next))
      (parentRead : readNode index cursor.parent = ok parent)
      (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, span)))
      (reads : ChildPrefixReads input mode parent position count) :
      StepChildPrefixReads input mode limits index next cursor following count

theorem step_child_prefix_reads {capacity : Usize} {input : Slice U8} {mode : Spelling}
    {limits : fictionet_proto_json.Limits} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} (within : cursor.position.val ≤ input.length)
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    ∃ count, StepChildPrefixReads input mode limits index next cursor following count ∧
      count ≤ following.position.val - cursor.position.val := by
  rcases step_has_child_or_preserves_count step with sameLength | ⟨position, skipped, added⟩
  · exact ⟨0, .noChild sameLength, Nat.zero_le _⟩
  obtain ⟨parent, start, span, node, _, _, _, parentRead, prefixRead, parsed, _, _, _, entered⟩ :=
    child_stages added
  obtain ⟨count, reads, countBound⟩ := child_prefix_reads prefixRead
  have skippedForward := (skip_progress within skipped).1
  have ⟨_, valueForward, _⟩ := value_progress parsed
  have endValue := congrArg (fun position : Usize => position.val) (enter_position entered)
  change following.position.val = node.span.end.val at endValue
  exact ⟨count, .child skipped added parentRead prefixRead reads, by omega⟩

/-- Accumulate the object-prefix scans and colon probes along the actual
successful outer steps. Their source intervals fit in the consumed input. -/
inductive ParserChildPrefixReads {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : parse.Index capacity → parse.Cursor → Nat → parse.Index capacity →
      parse.Cursor → Prop where
  | stopped : ParserChildPrefixReads input limits mode index cursor 0 index cursor
  | continued (opened : cursor.parent ≠ NO_NODE)
      (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (reads : StepChildPrefixReads input mode limits index next cursor following count)
      (tail : ParserChildPrefixReads input limits mode next following total ending last) :
      ParserChildPrefixReads input limits mode index cursor (count + total) ending last

theorem ParserSteps.child_prefix_reads {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index ending : parse.Index capacity}
    {cursor last : parse.Cursor} (run : ParserSteps input limits mode index cursor steps ending last)
    (within : cursor.position.val ≤ input.length) :
    ∃ count, ParserChildPrefixReads input limits mode index cursor count ending last ∧
      count ≤ last.position.val - cursor.position.val := by
  induction run with
  | stopped => exact ⟨0, .stopped, by simp⟩
  | continued opened step rest ih =>
    obtain ⟨advance, bounded⟩ := step_position_progress within step
    obtain ⟨count, reads, countBound⟩ := step_child_prefix_reads within step
    obtain ⟨consumed, _⟩ := rest.bounded bounded
    obtain ⟨total, tail, totalBound⟩ := ih bounded
    exact ⟨count + total, .continued opened step reads tail, by omega⟩

/-- A refused object prefix charges only the whitespace scans and colon
probe reached before refusal. A member-limit or string refusal reaches none. -/
inductive RefusedPrefixReads (input : Slice U8) (mode : Spelling)
    (limits : fictionet_proto_json.Limits) (parent : Node) (position : Usize) : Nat → Prop where
  | full (full : parent.members = limits.object_members_max) :
      RefusedPrefixReads input mode limits parent position 0
  | name (quoted : parse.string input position limits mode = ok (.Err error)) :
      RefusedPrefixReads input mode limits parent position 0
  | beforeColon (quoted : parse.string input position limits mode = ok (.Ok nameEnd))
      (skip : parse.skip input nameEnd mode = ok (.Err error))
      (reads : SkipByteReads input mode nameEnd (.Err error) count) :
      RefusedPrefixReads input mode limits parent position count
  | colon (quoted : parse.string input position limits mode = ok (.Ok nameEnd))
      (skip : parse.skip input nameEnd mode = ok (.Ok separator))
      (reads : SkipByteReads input mode nameEnd (.Ok separator) count)
      (byte : parse.byte input separator = ok token) (wrong : token ≠ 58#u8) :
      RefusedPrefixReads input mode limits parent position (count + 1)
  | afterColon (quoted : parse.string input position limits mode = ok (.Ok nameEnd))
      (before : parse.skip input nameEnd mode = ok (.Ok separator))
      (beforeReads : SkipByteReads input mode nameEnd (.Ok separator) beforeCount)
      (byte : parse.byte input separator = ok 58#u8)
      (advanced : separator + 1#usize = ok afterColon)
      (after : parse.skip input afterColon mode = ok (.Err error))
      (afterReads : SkipByteReads input mode afterColon (.Err error) afterCount) :
      RefusedPrefixReads input mode limits parent position (beforeCount + 1 + afterCount)

theorem refused_prefix_reads {input : Slice U8} {mode : Spelling} {parent : Node}
    {position : Usize} {limits : fictionet_proto_json.Limits} {error : fictionet_proto_json.Error}
    (refused : parse.child_prefix input parent position limits mode = ok (.Err error)) :
    ∃ count, RefusedPrefixReads input mode limits parent position count ∧
      count ≤ input.length - position.val + 2 := by
  by_cases objectKind : parent.kind = .Object
  · simp only [parse.child_prefix, objectKind, bind_ok, ↓reduceIte] at refused
    split at refused
    · rename_i full
      exact ⟨0, .full full, Nat.zero_le _⟩
    · obtain ⟨quoted, nameRead, refused⟩ := (bind_returns _ _ _).mp refused
      cases quoted with
      | Err reason => exact ⟨0, .name nameRead, Nat.zero_le _⟩
      | Ok nameEnd =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at refused
        obtain ⟨skipped, before, refused⟩ := (bind_returns _ _ _).mp refused
        obtain ⟨beforeCount, beforeReads, beforeBound⟩ := skip_byte_reads before
        have ⟨advances, nameInside, _⟩ := string_progress nameRead
        cases skipped with
        | Err reason =>
          exact ⟨beforeCount, .beforeColon nameRead before beforeReads, by omega⟩
        | Ok separator =>
          simp only [bind_ok] at refused
          obtain ⟨token, byte, refused⟩ := (bind_returns _ _ _).mp refused
          by_cases colon : token = 58#u8
          · subst token
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at refused
            obtain ⟨afterColon, advanced, refused⟩ := (bind_returns _ _ _).mp refused
            obtain ⟨skipped, after, refused⟩ := (bind_returns _ _ _).mp refused
            cases skipped with
            | Ok start =>
              simp at refused
            | Err reason =>
              obtain ⟨afterCount, afterReads, afterBound⟩ := skip_byte_reads after
              have beforeExact := beforeReads.success_count
              have moves := advance_value advanced
              have inside := byte_in_bounds byte (by decide)
              exact ⟨_, .afterColon nameRead before beforeReads byte advanced after afterReads, by omega⟩
          · exact ⟨_, .colon nameRead before beforeReads byte colon, by omega⟩
  · cases kind : parent.kind <;> simp_all [parse.child_prefix]

/-- A failed outer step can reach a successful or refused child prefix
only after dispatch to the child branch. -/
inductive TerminalPrefixReads {capacity : Usize} (input : Slice U8) (mode : Spelling)
    (limits : fictionet_proto_json.Limits) (index : parse.Index capacity) (cursor : parse.Cursor) :
    core.result.Result (parse.Index capacity) fictionet_proto_json.Error → Nat → Prop where
  | finish (closed : cursor.parent = NO_NODE)
      (attempt : parse.finish input index cursor.position mode = ok outcome) :
      TerminalPrefixReads input mode limits index cursor outcome 0
  | skip (checked : parse.skip input cursor.position mode = ok (.Err error)) :
      TerminalPrefixReads input mode limits index cursor (.Err error) 0
  | close (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byte : parse.byte input position = ok (closingByte parent.kind))
      (attempt : parse.Index.close index cursor position = ok (.Err error, refused)) :
      TerminalPrefixReads input mode limits index cursor (.Err error) 0
  | delimiter (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byte : parse.byte input position = ok token)
      (notClose : token ≠ closingByte parent.kind)
      (phase : cursor.phase = .After) (notComma : token ≠ 44#u8) :
      TerminalPrefixReads input mode limits index cursor (.Err error) 0
  | child (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (attempt : parse.Index.child index input cursor position limits mode = ok (.Err error, refused))
      (parentRead : readNode index cursor.parent = ok parent)
      (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span)))
      (reads : ChildPrefixReads input mode parent position count) :
      TerminalPrefixReads input mode limits index cursor (.Err error) count
  | refused (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (attempt : parse.Index.child index input cursor position limits mode = ok (.Err error, refused))
      (parentRead : readNode index cursor.parent = ok parent)
      (failed : parse.child_prefix input parent position limits mode = ok (.Err error))
      (reads : RefusedPrefixReads input mode limits parent position count) :
      TerminalPrefixReads input mode limits index cursor (.Err error) count

theorem StepRefusalNameWork.prefix_reads {capacity : Usize} {input : Slice U8} {mode : Spelling}
    {limits : fictionet_proto_json.Limits} {index refused : parse.Index capacity} {cursor : parse.Cursor}
    {error : fictionet_proto_json.Error}
    (traced : StepRefusalNameWork input index refused cursor limits mode error work)
    (within : cursor.position.val ≤ input.length) :
    ∃ count, TerminalPrefixReads input mode limits index cursor (.Err error) count ∧
      count ≤ input.length - cursor.position.val + 2 := by
  cases traced with
  | skip checked => exact ⟨0, .skip checked, Nat.zero_le _⟩
  | close skipped parentRead byte attempt => exact ⟨0, .close skipped parentRead byte attempt, Nat.zero_le _⟩
  | delimiter skipped parentRead byte notClose phase notComma =>
    exact ⟨0, .delimiter skipped parentRead byte notClose phase notComma, Nat.zero_le _⟩
  | child skipped parentRead byteRead notClose phase attempt child =>
    rename_i position parent token
    have ⟨lower, upper⟩ := skip_progress within skipped
    have acceptedReads {parent : Node} {start : Usize} {span : Span}
        (parentRead : readNode index cursor.parent = ok parent)
        (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
        ∃ count, TerminalPrefixReads input mode limits index cursor (.Err error) count ∧
          count ≤ input.length - cursor.position.val + 2 := by
      obtain ⟨count, reads, bounded⟩ := child_prefix_reads accepted
      have inside := (child_prefix_progress upper accepted).2
      exact ⟨count, .child skipped attempt parentRead accepted reads, by omega⟩
    cases child with
    | «prefix» parentRead failed =>
      obtain ⟨count, reads, bounded⟩ := refused_prefix_reads failed
      exact ⟨count, .refused skipped attempt parentRead failed reads, by omega⟩
    | value parentRead accepted _ => exact acceptedReads parentRead accepted
    | push parentRead accepted _ _ => exact acceptedReads parentRead accepted
    | predecessor parentRead _ accepted _ _ _ _ _ _ => exact acceptedReads parentRead accepted

/-- Include the final failed prefix, if one is reached, in the loop budget. -/
theorem decode_loop_child_prefix_reads_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index : parse.Index capacity}
    {cursor : parse.Cursor} {outcome : core.result.Result (parse.Index capacity) fictionet_proto_json.Error}
    (known : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (within : cursor.position.val ≤ input.length)
    (returned : parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
      limits.string_bytes_max mode index cursor = ok outcome) :
    ∃ ending last continued terminal,
      ParserChildPrefixReads input limits mode index cursor continued ending last ∧
      TerminalPrefixReads input mode limits ending last outcome terminal ∧
      continued + terminal ≤ input.length - cursor.position.val + 2 := by
  obtain ⟨_, ending, last, run, stops⟩ := decode_loop_trace input limits mode index cursor outcome within returned
  obtain ⟨continued, reads, bounded⟩ := run.child_prefix_reads within
  obtain ⟨moves, lastWithin⟩ := run.bounded within
  rcases stops with ⟨closed, finished⟩ | ⟨opened, error, refused, attempt, same⟩
  · exact ⟨ending, last, continued, 0, reads, .finish closed finished, by omega⟩
  · cases same
    obtain ⟨_, step, _⟩ := step_refusal_name_work (run.members known valid)
      (reached_cursor_valid run known valid) opened attempt
    obtain ⟨terminal, traced, charged⟩ := step.prefix_reads lastWithin
    exact ⟨ending, last, continued, terminal, reads, traced, by omega⟩

end JsonProtoSpec.Runtime
