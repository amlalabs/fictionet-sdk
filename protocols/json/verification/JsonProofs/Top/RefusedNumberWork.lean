module

public import JsonProofs.Lemmas.DocumentNumberWork
public import JsonProofs.Lemmas.ParserRefusalWork
import all JsonProofs.Lemmas.DocumentNumberWork
import all JsonProofs.Lemmas.ParserWork
import all JsonProofs.Lemmas.ValueProgress

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The translated value parser dispatches to the number scanner on these bytes. -/
def NumberDispatch (byte : U8) : Prop :=
  byte = 45#u8 ∨ 48#u8 ≤ byte ∧ byte ≤ 57#u8

inductive ValueAttemptNumberWork (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (start depth : Usize) :
    core.result.Result Node fictionet_proto_json.Error → Nat → Nat → Prop where
  | other (parsed : parse.value input start depth limits mode = ok result)
      (dispatch : parse.byte input start = ok byte) (different : ¬ NumberDispatch byte) :
      ValueAttemptNumberWork input limits mode start depth result 0 0
  | number (parsed : parse.value input start depth limits mode = ok result)
      (dispatch : parse.byte input start = ok byte) (numeric : NumberDispatch byte)
      (scanned : lex.scan_number input start = ok scannedResult)
      (work : NumberScanWork input start scannedResult visits reads) :
      ValueAttemptNumberWork input limits mode start depth result visits reads

private theorem numeric_dispatch_scan {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start depth : Usize} {byte : U8}
    (dispatch : parse.byte input start = ok byte) (numeric : NumberDispatch byte)
    (parsed : parse.value input start depth limits mode = ok result) :
    ∃ scannedResult, lex.scan_number input start = ok scannedResult := by
  have fromEnding {returned : core.result.Result Usize fictionet_proto_json.Error} (ending : parse.value_end input start .Number depth limits mode = ok returned) :
      ∃ scannedResult, lex.scan_number input start = ok scannedResult := by
    unfold parse.value_end at ending
    obtain ⟨scanned, scan, _⟩ := (bind_returns _ _ _).mp ending
    exact ⟨scanned, scan⟩
  obtain ⟨_, parts⟩ := value_parts_returned parsed
  rw [parse.value_parts, dispatch, bind_ok] at parts
  split at parts
  all_goals try (solve | exfalso; revert numeric; unfold NumberDispatch; decide)
  case h_8 =>
    rcases numeric with minus | ⟨lower, upper⟩
    · subst byte
      contradiction
    · rw [ite_eq_left lower, ite_eq_left upper] at parts
      exact fromEnding ((bind_returns _ _ _).mp parts).choose_spec.1
  exact fromEnding ((bind_returns _ _ _).mp parts).choose_spec.1

private theorem value_attempt_number_work {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start depth : Usize}
    (parsed : parse.value input start depth limits mode = ok result) :
    ∃ visits reads, ValueAttemptNumberWork input limits mode start depth result visits reads ∧
      visits ≤ 4 * (input.length + 1) ∧ reads ≤ 5 * input.length := by
  obtain ⟨_, stages⟩ := value_parts_returned parsed
  unfold parse.value_parts at stages
  obtain ⟨byte, dispatch, _⟩ := (bind_returns _ _ _).mp stages
  by_cases numeric : NumberDispatch byte
  · obtain ⟨_, scanned⟩ := numeric_dispatch_scan dispatch numeric parsed
    obtain ⟨visits, reads, work, visitBound, readBound⟩ := scan_number_work scanned
    exact ⟨visits, reads, .number parsed dispatch numeric scanned work,
      visitBound.trans (Nat.mul_le_mul_left 4 (by omega)), readBound.trans (Nat.mul_le_mul_left 5 (by omega))⟩
  · exact ⟨0, 0, .other parsed dispatch numeric, Nat.zero_le _, Nat.zero_le _⟩

inductive RefusedChildNumberWork {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (cursor : parse.Cursor) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) : Nat → Nat → Prop where
  | headerError (parentRead : readNode index cursor.parent = ok parent)
      (refused : parse.child_prefix input parent position limits mode = ok (.Err error)) :
      RefusedChildNumberWork input index cursor position limits mode 0 0
  | valueReached (parentRead : readNode index cursor.parent = ok parent)
      (named : parse.child_prefix input parent position limits mode = ok (.Ok (start, span)))
      (value : ValueAttemptNumberWork input limits mode start cursor.depth result visits reads) :
      RefusedChildNumberWork input index cursor position limits mode visits reads

private theorem refusal_reaches_number_work {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {cursor : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {parent : Node} {start : Usize} {span : Span}
    (parentRead : readNode index cursor.parent = ok parent)
    (named : parse.child_prefix input parent position limits mode = ok (.Ok (start, span)))
    (parsed : parse.value input start cursor.depth limits mode = ok result) :
    ∃ visits reads, RefusedChildNumberWork input index cursor position limits mode visits reads ∧
      visits ≤ 4 * (input.length + 1) ∧ reads ≤ 5 * input.length := by
  obtain ⟨visits, reads, work, visitBound, readBound⟩ := value_attempt_number_work parsed
  exact ⟨visits, reads, .valueReached parentRead named work, visitBound, readBound⟩

private theorem refused_child_number_work {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {cursor : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (refusal : ChildRefusalNameWork input index cursor position limits mode error names) :
    ∃ visits reads, RefusedChildNumberWork input index cursor position limits mode visits reads ∧
      visits ≤ 4 * (input.length + 1) ∧ reads ≤ 5 * input.length := by
  cases refusal with
  | «prefix» parentRead refused => exact ⟨0, 0, .headerError parentRead refused, Nat.zero_le _, Nat.zero_le _⟩
  | value parentRead named parsed | push parentRead named parsed _ =>
    exact refusal_reaches_number_work parentRead named parsed
  | predecessor parentRead _ named parsed _ _ _ _ _ =>
    exact refusal_reaches_number_work parentRead named parsed

inductive TerminalNumberWork {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor) (error : fictionet_proto_json.Error) :
    Nat → Nat → Prop where
  | finish (closed : cursor.parent = NO_NODE)
      (attempt : parse.finish input index cursor.position mode = ok (.Err error)) :
      TerminalNumberWork input limits mode index cursor error 0 0
  | skip (checked : parse.skip input cursor.position mode = ok (.Err error)) :
      TerminalNumberWork input limits mode index cursor error 0 0
  | close (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok (closingByte parent.kind))
      (closed : parse.Index.close index cursor position = ok (.Err error, refused)) :
      TerminalNumberWork input limits mode index cursor error 0 0
  | delimiter (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok token) (notClose : token ≠ closingByte parent.kind)
      (phase : cursor.phase = .After) (notComma : token ≠ 44#u8) :
      TerminalNumberWork input limits mode index cursor error 0 0
  | child (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok token) (notClose : token ≠ closingByte parent.kind)
      (phase : cursor.phase ≠ .After)
      (attempt : parse.Index.child index input cursor position limits mode = ok (.Err error, refused))
      (work : RefusedChildNumberWork input index cursor position limits mode visits reads) :
      TerminalNumberWork input limits mode index cursor error visits reads

theorem terminal_refusal_number_work {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {cursor : parse.Cursor} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {error : fictionet_proto_json.Error}
    (refusal : TerminalRefusalNameWork input index cursor limits mode error names) :
    ∃ visits reads, TerminalNumberWork input limits mode index cursor error visits reads ∧
      visits ≤ 4 * (input.length + 1) ∧ reads ≤ 5 * input.length := by
  cases refusal with
  | finish closed attempt => exact ⟨0, 0, .finish closed attempt, Nat.zero_le _, Nat.zero_le _⟩
  | step _ _ work =>
    cases work with
    | skip checked => exact ⟨0, 0, .skip checked, Nat.zero_le _, Nat.zero_le _⟩
    | close skipped parentRead byteRead closed =>
      exact ⟨0, 0, .close skipped parentRead byteRead closed, Nat.zero_le _, Nat.zero_le _⟩
    | delimiter skipped parentRead byteRead notClose phase notComma =>
      exact ⟨0, 0, .delimiter skipped parentRead byteRead notClose phase notComma, Nat.zero_le _, Nat.zero_le _⟩
    | child skipped parentRead byteRead notClose phase attempt work =>
      obtain ⟨visits, reads, traced, visitBound, readBound⟩ := refused_child_number_work work
      exact ⟨visits, reads, .child skipped parentRead byteRead notClose phase attempt traced, visitBound, readBound⟩

inductive InitialRefusalNumberWork {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) : fictionet_proto_json.Error → Nat → Nat → Prop where
  | inputLimit (large : Slice.len input > limits.input_bytes_max) :
      InitialRefusalNumberWork (capacity := capacity) input limits mode .InputLimit 0 0
  | skip (fits : ¬ Slice.len input > limits.input_bytes_max)
      (attempt : parse.skip input 0#usize mode = ok (.Err error)) :
      InitialRefusalNumberWork (capacity := capacity) input limits mode error 0 0
  | value (fits : ¬ Slice.len input > limits.input_bytes_max)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (work : ValueAttemptNumberWork input limits mode start 0#usize (.Err error) visits reads) :
      InitialRefusalNumberWork (capacity := capacity) input limits mode error visits reads
  | push (fits : ¬ Slice.len input > limits.input_bytes_max)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (work : ValueAttemptNumberWork input limits mode start 0#usize (.Ok root) visits reads)
      (attempt : parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root =
        ok (.Err error, refused)) :
      InitialRefusalNumberWork (capacity := capacity) input limits mode error visits reads

theorem initial_refusal_number_work {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (refusal : InitialRefusal (capacity := capacity) input limits mode error) :
    ∃ visits reads, InitialRefusalNumberWork (capacity := capacity) input limits mode error visits reads ∧
      visits ≤ 4 * (input.length + 1) ∧ reads ≤ 5 * input.length := by
  cases refusal with
  | inputLimit large => exact ⟨0, 0, .inputLimit large, Nat.zero_le _, Nat.zero_le _⟩
  | skip fits attempt => exact ⟨0, 0, .skip fits attempt, Nat.zero_le _, Nat.zero_le _⟩
  | value fits skipped attempt =>
    obtain ⟨visits, reads, traced, visitBound, readBound⟩ := value_attempt_number_work attempt
    exact ⟨visits, reads, .value fits skipped traced, visitBound, readBound⟩
  | push fits skipped parsed attempt =>
    obtain ⟨visits, reads, traced, visitBound, readBound⟩ := value_attempt_number_work parsed
    exact ⟨visits, reads, .push fits skipped traced attempt, visitBound, readBound⟩

inductive SuccessfulStepNumberWork {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (index next : parse.Index capacity)
    (cursor following : parse.Cursor) : Nat → Nat → Prop where
  | noChild (unchanged : next.len = index.len) :
      SuccessfulStepNumberWork input limits mode index next cursor following 0 0
  | child (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next))
      (parentRead : readNode index cursor.parent = ok parent)
      (named : parse.child_prefix input parent position limits mode = ok (.Ok (start, span)))
      (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (value : ValueNumberWork input start node visits reads) :
      SuccessfulStepNumberWork input limits mode index next cursor following visits reads

private theorem successful_step_number_work {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index next : parse.Index capacity}
    {cursor following : parse.Cursor}
    (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
    (within : cursor.position.val ≤ input.length) :
    ∃ visits reads, SuccessfulStepNumberWork input limits mode index next cursor following visits reads ∧
      visits ≤ 8 * (following.position.val - cursor.position.val) ∧
      reads ≤ 10 * (following.position.val - cursor.position.val) := by
  rcases step_has_child_or_preserves_count stepped with unchanged | ⟨position, skipped, added⟩
  · exact ⟨0, 0, .noChild unchanged, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨parent, start, span, node, _, _, _, parentRead, named, parsed, _, _, _, entered⟩ :=
    child_stages added
  obtain ⟨visits, reads, value, visitBound, readBound⟩ := value_number_work parsed
  obtain ⟨skipLower, skipUpper⟩ := skip_progress within skipped
  have startLower := (child_prefix_progress skipUpper named).1
  have advance := enter_position entered
  change following.position = node.span.end at advance
  refine ⟨visits, reads, .child skipped added parentRead named parsed value, ?_, ?_⟩
  · rw [advance]
    exact visitBound.trans (Nat.mul_le_mul_left _ (by omega))
  · rw [advance]
    exact readBound.trans (Nat.mul_le_mul_left _ (by omega))

inductive SuccessfulNumberWorkFrom {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.Index capacity → parse.Cursor → parse.Index capacity → parse.Cursor → Nat → Nat → Prop where
  | stopped : SuccessfulNumberWorkFrom input limits mode index cursor index cursor 0 0
  | continued (running : cursor.parent ≠ NO_NODE)
      (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (work : SuccessfulStepNumberWork input limits mode index next cursor following headVisits headReads)
      (tail : SuccessfulNumberWorkFrom input limits mode next following last ending tailVisits tailReads) :
      SuccessfulNumberWorkFrom input limits mode index cursor last ending
        (headVisits + tailVisits) (headReads + tailReads)

private theorem successful_number_work_from {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index final : parse.Index capacity}
    {cursor finalCursor : parse.Cursor}
    (run : ParserNameWork input limits mode index cursor names final finalCursor)
    (within : cursor.position.val ≤ input.length) :
    ∃ visits reads, SuccessfulNumberWorkFrom input limits mode index cursor final finalCursor visits reads ∧
      visits ≤ 8 * (finalCursor.position.val - cursor.position.val) ∧
      reads ≤ 10 * (finalCursor.position.val - cursor.position.val) ∧
      cursor.position.val ≤ finalCursor.position.val ∧ finalCursor.position.val ≤ input.length := by
  induction run with
  | stopped => exact ⟨0, 0, .stopped, Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, within⟩
  | continued running stepped _ _ ih =>
    obtain ⟨advance, bounded⟩ := step_position_progress within stepped
    obtain ⟨headVisits, headReads, current, headVisitBound, headReadBound⟩ := successful_step_number_work stepped within
    obtain ⟨tailVisits, tailReads, tail, tailVisitBound, tailReadBound, later, finalBound⟩ := ih bounded
    exact ⟨headVisits + tailVisits, headReads + tailReads, .continued running stepped current tail,
      combine_work_bounds advance.le later headVisitBound tailVisitBound,
      combine_work_bounds advance.le later headReadBound tailReadBound, advance.le.trans later, finalBound⟩

def RefusedDocumentNumberWork (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (error : fictionet_proto_json.Error)
    (visits reads : Nat) : Prop :=
  InitialRefusalNumberWork (capacity := capacity) input limits mode error visits reads ∨
    ∃ (start : Usize) (root : Node) (slot : Usize) (index ending : parse.Index capacity)
      (first last : parse.Cursor) (rootVisits rootReads continuedVisits continuedReads terminalVisits terminalReads : Nat),
      (¬ Slice.len input > limits.input_bytes_max) ∧
      parse.skip input 0#usize mode = ok (.Ok start) ∧
      parse.value input start 0#usize limits mode = ok (.Ok root) ∧
      parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root = ok (.Ok slot, index) ∧
      parse.enter 0#usize root 0#usize = ok first ∧
      ValueNumberWork input start root rootVisits rootReads ∧
      SuccessfulNumberWorkFrom input limits mode index first ending last continuedVisits continuedReads ∧
      TerminalNumberWork input limits mode ending last error terminalVisits terminalReads ∧
      visits = rootVisits + continuedVisits + terminalVisits ∧ reads = rootReads + continuedReads + terminalReads

/-- A refused decode charges number-scanner work for each reached number
dispatch. Successful spans telescope, and the terminal attempt reaches at
most one number scanner. -/
theorem document_refusal_number_work {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (decoded : decode_with capacity input limits mode = ok (.Err error)) :
    ∃ visits reads, RefusedDocumentNumberWork capacity input limits mode error visits reads ∧
      visits ≤ 12 * input.length + 4 ∧ reads ≤ 15 * input.length := by
  rcases document_refusal_name_work_bound decoded with initial |
    ⟨start, root, slot, index, first, ending, last, _, _, fits, skipped, parsed, pushed, entered, run, refusal, _⟩
  · obtain ⟨visits, reads, work, visitBound, readBound⟩ := initial_refusal_number_work initial
    exact ⟨visits, reads, .inl work, by omega, by omega⟩
  · obtain ⟨rootVisits, rootReads, value, rootVisitBound, rootReadBound⟩ := value_number_work parsed
    have position := enter_position entered
    have advances := (value_progress parsed).2.1
    have within : first.position.val ≤ input.length := position.symm ▸ (value_progress parsed).2.2
    obtain ⟨continuedVisits, continuedReads, trace, traceVisitBound, traceReadBound, later, lastBound⟩ :=
      successful_number_work_from run within
    obtain ⟨terminalVisits, terminalReads, final, finalVisitBound, finalReadBound⟩ := terminal_refusal_number_work refusal
    refine ⟨rootVisits + continuedVisits + terminalVisits, rootReads + continuedReads + terminalReads, .inr
      ⟨start, root, slot, index, ending, first, last, rootVisits, rootReads, continuedVisits, continuedReads,
        terminalVisits, terminalReads, fits, skipped, parsed, pushed, entered, value, trace, final, rfl, rfl⟩, ?_, ?_⟩
    · rw [position] at later traceVisitBound
      have charged := combine_work_bounds advances.le later rootVisitBound traceVisitBound
      omega
    · rw [position] at later traceReadBound
      have charged := combine_work_bounds advances.le later rootReadBound traceReadBound
      omega


end JsonProtoSpec.Runtime
