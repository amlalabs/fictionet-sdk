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

structure NumberWorkBound (P : Nat → Nat → Prop) (vBound rBound : Nat) where
  visits : Nat
  reads : Nat
  witness : P visits reads
  visit_bound : visits ≤ vBound
  read_bound : reads ≤ rBound

private theorem value_attempt_number_work {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start depth : Usize}
    (parsed : parse.value input start depth limits mode = ok result) :
    Nonempty (NumberWorkBound (ValueAttemptNumberWork input limits mode start depth result)
      (4 * (input.length + 1)) (5 * input.length)) := by
  obtain ⟨byte, dispatch⟩ := value_byte_read_of_eval parsed
  by_cases numeric : NumberDispatch byte
  · obtain ⟨_, scanned⟩ := value_number_scan_of_eval dispatch numeric parsed
    obtain ⟨visits, reads, w⟩ := scan_number_work scanned
    exact ⟨{
      visits := visits
      reads := reads
      witness := .number parsed dispatch numeric scanned w.work
      visit_bound := w.visit_bound.trans (Nat.mul_le_mul_left 4 (by omega))
      read_bound := w.read_bound.trans (Nat.mul_le_mul_left 5 (by omega))
    }⟩
  · exact ⟨{
      visits := 0
      reads := 0
      witness := .other parsed dispatch numeric
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
    }⟩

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
    Nonempty (NumberWorkBound (RefusedChildNumberWork input index cursor position limits mode)
      (4 * (input.length + 1)) (5 * input.length)) := by
  obtain ⟨w⟩ := value_attempt_number_work parsed
  exact ⟨{
    visits := w.visits
    reads := w.reads
    witness := .valueReached parentRead named w.witness
    visit_bound := w.visit_bound
    read_bound := w.read_bound
  }⟩

private theorem refused_child_number_work {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {cursor : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (refusal : ChildRefusalNameWork input index cursor position limits mode error names) :
    Nonempty (NumberWorkBound (RefusedChildNumberWork input index cursor position limits mode)
      (4 * (input.length + 1)) (5 * input.length)) := by
  cases refusal with
  | «prefix» parentRead refused =>
    exact ⟨{
      visits := 0
      reads := 0
      witness := .headerError parentRead refused
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
    }⟩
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
    Nonempty (NumberWorkBound (TerminalNumberWork input limits mode index cursor error)
      (4 * (input.length + 1)) (5 * input.length)) := by
  cases refusal with
  | finish closed attempt =>
    exact ⟨{
      visits := 0
      reads := 0
      witness := .finish closed attempt
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
    }⟩
  | step _ _ work =>
    cases work with
    | skip checked =>
      exact ⟨{
        visits := 0
        reads := 0
        witness := .skip checked
        visit_bound := Nat.zero_le _
        read_bound := Nat.zero_le _
      }⟩
    | close skipped parentRead byteRead closed =>
      exact ⟨{
        visits := 0
        reads := 0
        witness := .close skipped parentRead byteRead closed
        visit_bound := Nat.zero_le _
        read_bound := Nat.zero_le _
      }⟩
    | delimiter skipped parentRead byteRead notClose phase notComma =>
      exact ⟨{
        visits := 0
        reads := 0
        witness := .delimiter skipped parentRead byteRead notClose phase notComma
        visit_bound := Nat.zero_le _
        read_bound := Nat.zero_le _
      }⟩
    | child skipped parentRead byteRead notClose phase attempt work =>
      obtain ⟨w⟩ := refused_child_number_work work
      exact ⟨{
        visits := w.visits
        reads := w.reads
        witness := .child skipped parentRead byteRead notClose phase attempt w.witness
        visit_bound := w.visit_bound
        read_bound := w.read_bound
      }⟩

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
      (attempt : parse.Index.push (emptyIndex capacity) root = ok (.Err error, refused)) :
      InitialRefusalNumberWork (capacity := capacity) input limits mode error visits reads

theorem initial_refusal_number_work {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (refusal : InitialRefusal (capacity := capacity) input limits mode error) :
    Nonempty (NumberWorkBound (InitialRefusalNumberWork (capacity := capacity) input limits mode error)
      (4 * (input.length + 1)) (5 * input.length)) := by
  cases refusal with
  | inputLimit large =>
    exact ⟨{
      visits := 0
      reads := 0
      witness := .inputLimit large
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
    }⟩
  | skip fits attempt =>
    exact ⟨{
      visits := 0
      reads := 0
      witness := .skip fits attempt
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
    }⟩
  | value fits skipped attempt =>
    obtain ⟨w⟩ := value_attempt_number_work attempt
    exact ⟨{
      visits := w.visits
      reads := w.reads
      witness := .value fits skipped w.witness
      visit_bound := w.visit_bound
      read_bound := w.read_bound
    }⟩
  | push fits skipped parsed attempt =>
    obtain ⟨w⟩ := value_attempt_number_work parsed
    exact ⟨{
      visits := w.visits
      reads := w.reads
      witness := .push fits skipped w.witness attempt
      visit_bound := w.visit_bound
      read_bound := w.read_bound
    }⟩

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
    Nonempty (NumberWorkBound (SuccessfulStepNumberWork input limits mode index next cursor following)
      (8 * (following.position.val - cursor.position.val))
      (10 * (following.position.val - cursor.position.val))) := by
  rcases step_has_child_or_preserves_count stepped with unchanged | ⟨position, skipped, added⟩
  · exact ⟨{
      visits := 0
      reads := 0
      witness := .noChild unchanged
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
    }⟩
  obtain ⟨st⟩ := child_stages added
  obtain ⟨visits, reads, w⟩ := value_number_work st.parsed
  obtain ⟨skipLower, skipUpper⟩ := skip_progress within skipped
  have startLower := (child_prefix_progress skipUpper st.prefix_read).1
  have advance := enter_position st.entered
  change following.position = st.node.span.end at advance
  exact ⟨{
    visits := visits
    reads := reads
    witness := .child skipped added st.parent_read st.prefix_read st.parsed w.witness
    visit_bound := by rw [advance]; exact w.visit_bound.trans (Nat.mul_le_mul_left _ (by omega))
    read_bound := by rw [advance]; exact w.read_bound.trans (Nat.mul_le_mul_left _ (by omega))
  }⟩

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

private structure SuccessfulNumberWorkBound {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (index final : parse.Index capacity)
    (cursor finalCursor : parse.Cursor) where
  visits : Nat
  reads : Nat
  trace : SuccessfulNumberWorkFrom input limits mode index cursor final finalCursor visits reads
  visit_bound : visits ≤ 8 * (finalCursor.position.val - cursor.position.val)
  read_bound : reads ≤ 10 * (finalCursor.position.val - cursor.position.val)
  le_final : cursor.position.val ≤ finalCursor.position.val
  final_le : finalCursor.position.val ≤ input.length

private theorem successful_number_work_from {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index final : parse.Index capacity}
    {cursor finalCursor : parse.Cursor}
    (run : ParserNameWork input limits mode index cursor names final finalCursor)
    (within : cursor.position.val ≤ input.length) :
    Nonempty (SuccessfulNumberWorkBound input limits mode index final cursor finalCursor) := by
  induction run with
  | stopped =>
    exact ⟨{
      visits := 0
      reads := 0
      trace := .stopped
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
      le_final := Nat.le_refl _
      final_le := within
    }⟩
  | continued running stepped _ _ ih =>
    obtain ⟨advance, bounded⟩ := step_position_progress within stepped
    obtain ⟨hd⟩ := successful_step_number_work stepped within
    obtain ⟨tl⟩ := ih bounded
    exact ⟨{
      visits := hd.visits + tl.visits
      reads := hd.reads + tl.reads
      trace := .continued running stepped hd.witness tl.trace
      visit_bound := combine_work_bounds advance.le tl.le_final hd.visit_bound tl.visit_bound
      read_bound := combine_work_bounds advance.le tl.le_final hd.read_bound tl.read_bound
      le_final := advance.le.trans tl.le_final
      final_le := tl.final_le
    }⟩

inductive RefusedDocumentNumberWork (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (error : fictionet_proto_json.Error) :
    Nat → Nat → Prop where
  | initial (work : InitialRefusalNumberWork (capacity := capacity) input limits mode error visits reads) :
      RefusedDocumentNumberWork capacity input limits mode error visits reads
  | loop (start : Usize) (root : Node) (slot : Usize) (index ending : parse.Index capacity)
      (first last : parse.Cursor) (rootVisits rootReads continuedVisits continuedReads terminalVisits terminalReads : Nat)
      (fits : ¬ Slice.len input > limits.input_bytes_max)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
      (pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index))
      (entered : parse.enter 0#usize root 0#usize = ok first)
      (value : ValueNumberWork input start root rootVisits rootReads)
      (trace : SuccessfulNumberWorkFrom input limits mode index first ending last continuedVisits continuedReads)
      (final : TerminalNumberWork input limits mode ending last error terminalVisits terminalReads) :
      RefusedDocumentNumberWork capacity input limits mode error
        (rootVisits + continuedVisits + terminalVisits) (rootReads + continuedReads + terminalReads)

/-- A refused decode charges number-scanner work for each reached number
dispatch. Successful spans telescope, and the terminal attempt reaches at
most one number scanner. -/
theorem document_refusal_number_work {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (decoded : decode_with capacity input limits mode = ok (.Err error)) :
    Nonempty (NumberWorkBound (RefusedDocumentNumberWork capacity input limits mode error)
      (12 * input.length + 4) (15 * input.length)) := by
  cases document_refusal_name_work_bound decoded with
  | initial ref =>
    obtain ⟨w⟩ := initial_refusal_number_work ref
    have := w.visit_bound; have := w.read_bound
    exact ⟨{
      visits := w.visits
      reads := w.reads
      witness := .initial w.witness
      visit_bound := by omega
      read_bound := by omega
    }⟩
  | loop start root slot index first ending last _ _ fits skipped parsed pushed entered run refusal _ =>
    obtain ⟨rootVisits, rootReads, rootW⟩ := value_number_work parsed
    have position := enter_position entered
    have advances := (value_progress parsed).2.1
    have within : first.position.val ≤ input.length := position.symm ▸ (value_progress parsed).2.2
    obtain ⟨tl⟩ := successful_number_work_from run within
    obtain ⟨fin⟩ := terminal_refusal_number_work refusal
    have later := tl.le_final
    have traceVisitBound := tl.visit_bound
    have traceReadBound := tl.read_bound
    have lastBound := tl.final_le
    have := fin.visit_bound; have := fin.read_bound
    rw [position] at later traceVisitBound traceReadBound
    have chargedV := combine_work_bounds advances.le later rootW.visit_bound traceVisitBound
    have chargedR := combine_work_bounds advances.le later rootW.read_bound traceReadBound
    exact ⟨{
      visits := rootVisits + tl.visits + fin.visits
      reads := rootReads + tl.reads + fin.reads
      witness := .loop start root slot index ending first last rootVisits rootReads
        tl.visits tl.reads fin.visits fin.reads fits skipped parsed pushed entered rootW.witness tl.trace fin.witness
      visit_bound := by omega
      read_bound := by omega
    }⟩

end JsonProtoSpec.Runtime
