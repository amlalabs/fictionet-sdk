module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.DocumentStringWork
public import JsonProofs.Lemmas.ParserRefusalWork
import all JsonProofs.Lemmas.ValueProgress
import all JsonProofs.Lemmas.DocumentStringWork
import all JsonProofs.Lemmas.ParserWork

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A translated string scanner result has a scalar trace that includes
the terminal probe. -/
inductive StringInvocation (input : Slice U8) (limit start : Usize) (visits : Nat) : Prop where
  | of (result : StringScanResult) (scanned : lex.scan_string input start limit = ok result)
      (trace : StringScanTrace input limit start result visits)

private theorem string_invocation (input : Slice U8) (limit start : Usize) :
    ∃ visits, StringInvocation input limit start visits ∧ visits ≤ limit.val + 2 := by
  obtain ⟨result, scanned, visits, trace⟩ := ok_value (scan_string_trace input limit start)
  exact ⟨visits, .of result scanned trace, trace.work.2⟩

/-- Value dispatch invokes the scanner exactly on an opening quote. -/
inductive ValueAttemptStringWork (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (start depth : Usize) :
    core.result.Result Node fictionet_proto_json.Error → Nat → Prop where
  | other (parsed : parse.value input start depth limits mode = ok result)
      (dispatch : parse.byte input start = ok byte) (different : byte ≠ 34#u8) :
      ValueAttemptStringWork input limits mode start depth result 0
  | quoted (parsed : parse.value input start depth limits mode = ok result)
      (dispatch : parse.byte input start = ok 34#u8)
      (scanner : StringInvocation input limits.string_bytes_max start visits) :
      ValueAttemptStringWork input limits mode start depth result visits

private theorem value_attempt_string_work {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start depth : Usize}
    (parsed : parse.value input start depth limits mode = ok result) :
    ∃ visits, ValueAttemptStringWork input limits mode start depth result visits ∧
      visits ≤ limits.string_bytes_max.val + 2 := by
  obtain ⟨byte, dispatch⟩ := value_byte_read_of_eval parsed
  by_cases quote : byte = 34#u8
  · obtain ⟨visits, scanner, bounded⟩ := string_invocation input limits.string_bytes_max start
    exact ⟨visits, .quoted parsed (quote ▸ dispatch) scanner, bounded⟩
  · exact ⟨0, .other parsed dispatch quote, Nat.zero_le _⟩

/-- Member-name dispatch runs even for bad input bytes, provided the parent
is an object with room for another member. -/
inductive PrefixAttemptStringWork (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (parent : Node) (position : Usize) :
    core.result.Result (Usize × Span) fictionet_proto_json.Error → Nat → Prop where
  | noName (parsed : parse.child_prefix input parent position limits mode = ok result)
      (guard : parent.kind ≠ .Object ∨ parent.members = limits.object_members_max) :
      PrefixAttemptStringWork input limits mode parent position result 0
  | name (parsed : parse.child_prefix input parent position limits mode = ok result)
      (object : parent.kind = .Object) (room : parent.members ≠ limits.object_members_max)
      (scanner : StringInvocation input limits.string_bytes_max position visits) :
      PrefixAttemptStringWork input limits mode parent position result visits

private theorem prefix_attempt_string_work {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {position : Usize}
    (parsed : parse.child_prefix input parent position limits mode = ok result) :
    ∃ visits, PrefixAttemptStringWork input limits mode parent position result visits ∧
      visits ≤ limits.string_bytes_max.val + 2 := by
  by_cases object : parent.kind = .Object
  · by_cases full : parent.members = limits.object_members_max
    · exact ⟨0, .noName parsed (.inr full), Nat.zero_le _⟩
    · obtain ⟨visits, scanner, bounded⟩ := string_invocation input limits.string_bytes_max position
      exact ⟨visits, .name parsed object full scanner, bounded⟩
  · exact ⟨0, .noName parsed (.inl object), Nat.zero_le _⟩

inductive ChildAttemptStringWork {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (cursor : parse.Cursor) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) : Nat → Prop where
  | prefixError (parentRead : readNode index cursor.parent = ok parent)
      (attempt : PrefixAttemptStringWork input limits mode parent position (.Err reason) nameVisits) :
      ChildAttemptStringWork input index cursor position limits mode nameVisits
  | valueReached (parentRead : readNode index cursor.parent = ok parent)
      (named : PrefixAttemptStringWork input limits mode parent position (.Ok (start, span)) nameVisits)
      (value : ValueAttemptStringWork input limits mode start cursor.depth result valueVisits) :
      ChildAttemptStringWork input index cursor position limits mode (nameVisits + valueVisits)

private theorem child_reaches_value_work {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {cursor : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {parent : Node} {start : Usize} {span : Span}
    (parentRead : readNode index cursor.parent = ok parent)
    (named : parse.child_prefix input parent position limits mode = ok (.Ok (start, span)))
    (parsed : parse.value input start cursor.depth limits mode = ok result) :
    ∃ visits, ChildAttemptStringWork input index cursor position limits mode visits ∧
      visits ≤ 2 * (limits.string_bytes_max.val + 2) := by
  obtain ⟨nameVisits, nameWork, nameBound⟩ := prefix_attempt_string_work named
  obtain ⟨valueVisits, valueWork, valueBound⟩ := value_attempt_string_work parsed
  exact ⟨nameVisits + valueVisits, .valueReached parentRead nameWork valueWork, by omega⟩

private theorem refused_child_string_work {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {cursor : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (refusal : ChildRefusalNameWork input index cursor position limits mode error nameCount) :
    ∃ visits, ChildAttemptStringWork input index cursor position limits mode visits ∧
      visits ≤ 2 * (limits.string_bytes_max.val + 2) := by
  cases refusal with
  | «prefix» parentRead refused =>
    obtain ⟨visits, work, bounded⟩ := prefix_attempt_string_work refused
    exact ⟨visits, .prefixError parentRead work, by omega⟩
  | value parentRead named parsed | push parentRead named parsed _ =>
    exact child_reaches_value_work parentRead named parsed
  | predecessor parentRead _ named parsed _ _ _ _ _ =>
    exact child_reaches_value_work parentRead named parsed

/-- Refusal during the terminal operation either reaches no child, or
charges the scans performed by the last child attempt. -/
inductive TerminalStringWork {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor) (error : fictionet_proto_json.Error) :
    Nat → Prop where
  | finish (closed : cursor.parent = NO_NODE)
      (attempt : parse.finish input index cursor.position mode = ok (.Err error)) :
      TerminalStringWork input limits mode index cursor error 0
  | skip (checked : parse.skip input cursor.position mode = ok (.Err error)) :
      TerminalStringWork input limits mode index cursor error 0
  | close (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok (closingByte parent.kind))
      (closed : parse.Index.close index cursor position = ok (.Err error, refused)) :
      TerminalStringWork input limits mode index cursor error 0
  | delimiter (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok token) (notClose : token ≠ closingByte parent.kind)
      (phase : cursor.phase = .After) (notComma : token ≠ 44#u8) :
      TerminalStringWork input limits mode index cursor error 0
  | child (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (byteRead : parse.byte input position = ok token) (notClose : token ≠ closingByte parent.kind)
      (phase : cursor.phase ≠ .After)
      (attempt : parse.Index.child index input cursor position limits mode = ok (.Err error, refused))
      (work : ChildAttemptStringWork input index cursor position limits mode visits) :
      TerminalStringWork input limits mode index cursor error visits

theorem terminal_refusal_string_work {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {cursor : parse.Cursor} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {error : fictionet_proto_json.Error}
    (refusal : TerminalRefusalNameWork input index cursor limits mode error nameCount) :
    ∃ visits, TerminalStringWork input limits mode index cursor error visits ∧
      visits ≤ 2 * (limits.string_bytes_max.val + 2) := by
  cases refusal with
  | finish closed attempt => exact ⟨0, .finish closed attempt, Nat.zero_le _⟩
  | step _ _ work =>
    cases work with
    | skip checked => exact ⟨0, .skip checked, Nat.zero_le _⟩
    | close skipped parentRead byteRead closed =>
      exact ⟨0, .close skipped parentRead byteRead closed, Nat.zero_le _⟩
    | delimiter skipped parentRead byteRead notClose phase notComma =>
      exact ⟨0, .delimiter skipped parentRead byteRead notClose phase notComma, Nat.zero_le _⟩
    | child skipped parentRead byteRead notClose phase attempt work =>
      obtain ⟨visits, traced, bounded⟩ := refused_child_string_work work
      exact ⟨visits, .child skipped parentRead byteRead notClose phase attempt traced, bounded⟩

inductive InitialRefusalStringWork {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) : fictionet_proto_json.Error → Nat → Prop where
  | inputLimit (large : Slice.len input > limits.input_bytes_max) :
      InitialRefusalStringWork (capacity := capacity) input limits mode .InputLimit 0
  | skip (fits : ¬ Slice.len input > limits.input_bytes_max)
      (attempt : parse.skip input 0#usize mode = ok (.Err error)) :
      InitialRefusalStringWork (capacity := capacity) input limits mode error 0
  | value (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (work : ValueAttemptStringWork input limits mode start 0#usize (.Err error) visits) :
      InitialRefusalStringWork (capacity := capacity) input limits mode error visits
  | push (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (work : ValueAttemptStringWork input limits mode start 0#usize (.Ok root) visits)
      (attempt : parse.Index.push (emptyIndex capacity) root = ok (.Err error, refused)) :
      InitialRefusalStringWork (capacity := capacity) input limits mode error visits

theorem initial_refusal_string_work {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (refusal : InitialRefusal (capacity := capacity) input limits mode error) :
    ∃ visits, InitialRefusalStringWork (capacity := capacity) input limits mode error visits ∧
      visits ≤ limits.string_bytes_max.val + 2 := by
  cases refusal with
  | inputLimit large => exact ⟨0, .inputLimit large, Nat.zero_le _⟩
  | skip fits attempt => exact ⟨0, .skip fits attempt, Nat.zero_le _⟩
  | value _ skipped attempt =>
    obtain ⟨visits, traced, bounded⟩ := value_attempt_string_work attempt
    exact ⟨visits, .value skipped traced, bounded⟩
  | push _ skipped parsed attempt =>
    obtain ⟨visits, traced, bounded⟩ := value_attempt_string_work parsed
    exact ⟨visits, .push skipped traced attempt, bounded⟩

inductive SuccessfulPrefixStringWork (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (parent : Node) (position start : Usize) (span : Span) : Nat → Prop where
  | unnamed (notObject : parent.kind ≠ .Object)
      (read : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
      SuccessfulPrefixStringWork input limits mode parent position start span 0
  | named (object : parent.kind = .Object)
      (read : parse.child_prefix input parent position limits mode = ok (.Ok (start, span)))
      (scanner : ParsedStringWork input limits mode position span.end visits) :
      SuccessfulPrefixStringWork input limits mode parent position start span visits

inductive SuccessfulStepStringWork {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (index next : parse.Index capacity)
    (cursor following : parse.Cursor) : Nat → Prop where
  | noChild (unchanged : next.len = index.len) :
      SuccessfulStepStringWork input limits mode index next cursor following 0
  | child (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next))
      (parentRead : readNode index cursor.parent = ok parent)
      (header : SuccessfulPrefixStringWork input limits mode parent position start span nameVisits)
      (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (value : ValueStringWork input limits mode start node valueVisits) :
      SuccessfulStepStringWork input limits mode index next cursor following (nameVisits + valueVisits)

private theorem successful_step_string_work {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index next : parse.Index capacity}
    {cursor following : parse.Cursor}
    (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
    (within : cursor.position.val ≤ input.length) :
    ∃ visits, SuccessfulStepStringWork input limits mode index next cursor following visits ∧
      visits + cursor.position.val ≤ following.position.val := by
  rcases step_has_child_or_preserves_count stepped with unchanged | ⟨position, skipped, added⟩
  · exact ⟨0, .noChild unchanged, by simpa using (step_position_progress within stepped).1.le⟩
  obtain ⟨st⟩ := child_stages added
  obtain ⟨valueVisits, value, valueBound⟩ := value_string_work st.parsed
  obtain ⟨skipLower, skipUpper⟩ := skip_progress within skipped
  have advance := enter_position st.entered
  change following.position = st.node.span.end at advance
  by_cases object : st.parent.kind = .Object
  · obtain ⟨_, nameRead, _, beforeValue⟩ := child_prefix_read object st.prefix_read
    obtain ⟨nameVisits, scanner⟩ := parsed_string_work nameRead
    have nameBound := scanner.bound.1
    refine ⟨nameVisits + valueVisits, .child skipped added st.parent_read
      (.named object st.prefix_read scanner) st.parsed value, ?_⟩
    rw [advance]
    omega
  · have startLower := (child_prefix_progress skipUpper st.prefix_read).1
    refine ⟨0 + valueVisits, .child skipped added st.parent_read
      (.unnamed object st.prefix_read) st.parsed value, ?_⟩
    rw [advance]
    omega

inductive SuccessfulStringWorkFrom {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.Index capacity → parse.Cursor → parse.Index capacity → parse.Cursor → Nat → Prop where
  | stopped : SuccessfulStringWorkFrom input limits mode index cursor index cursor 0
  | continued (running : cursor.parent ≠ NO_NODE)
      (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (work : SuccessfulStepStringWork input limits mode index next cursor following current)
      (tail : SuccessfulStringWorkFrom input limits mode next following last ending remaining) :
      SuccessfulStringWorkFrom input limits mode index cursor last ending (current + remaining)

private theorem successful_string_work_from {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index final : parse.Index capacity}
    {cursor finalCursor : parse.Cursor}
    (run : ParserNameWork input limits mode index cursor names final finalCursor)
    (within : cursor.position.val ≤ input.length) :
    ∃ visits, SuccessfulStringWorkFrom input limits mode index cursor final finalCursor visits ∧
      visits + cursor.position.val ≤ finalCursor.position.val ∧ finalCursor.position.val ≤ input.length := by
  induction run with
  | stopped => exact ⟨0, .stopped, by simp, within⟩
  | continued running stepped _ _ ih =>
    obtain ⟨headVisits, current, advance⟩ := successful_step_string_work stepped within
    obtain ⟨tailVisits, tail, remaining, bounded⟩ := ih (step_position_progress within stepped).2
    exact ⟨headVisits + tailVisits, .continued running stepped current tail, by omega, bounded⟩

inductive RefusedDocumentStringWork (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (error : fictionet_proto_json.Error) :
    Nat → Prop where
  | initial (work : InitialRefusalStringWork (capacity := capacity) input limits mode error visits) :
      RefusedDocumentStringWork capacity input limits mode error visits
  | loop (start : Usize) (root : Node) (slot : Usize) (index ending : parse.Index capacity)
      (first last : parse.Cursor) (rootVisits continued terminal : Nat)
      (fits : ¬ Slice.len input > limits.input_bytes_max)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
      (pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index))
      (entered : parse.enter 0#usize root 0#usize = ok first)
      (value : ValueStringWork input limits mode start root rootVisits)
      (trace : SuccessfulStringWorkFrom input limits mode index first ending last continued)
      (final : TerminalStringWork input limits mode ending last error terminal) :
      RefusedDocumentStringWork capacity input limits mode error (rootVisits + continued + terminal)

/-- A refused public decode charges scalar reference visits for the root,
successful child steps, and the final refused child step. The successful
spans telescope and the terminal attempt reaches at most two strings. -/
theorem document_refusal_string_work {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (decoded : decode_with capacity input limits mode = ok (.Err error)) :
    ∃ visits, RefusedDocumentStringWork capacity input limits mode error visits ∧
      visits ≤ input.length + 2 * (limits.string_bytes_max.val + 2) := by
  cases document_refusal_name_work_bound decoded with
  | initial ref =>
    obtain ⟨visits, work, bounded⟩ := initial_refusal_string_work ref
    exact ⟨visits, .initial work, by omega⟩
  | loop start root slot index first ending last _ _ fits skipped parsed pushed entered run refusal _ =>
    obtain ⟨rootVisits, value, rootBound⟩ := value_string_work parsed
    have position := enter_position entered
    have within : first.position.val ≤ input.length := position.symm ▸ (value_progress parsed).2.2
    obtain ⟨continued, trace, traceBound, lastBound⟩ := successful_string_work_from run within
    obtain ⟨terminal, final, finalBound⟩ := terminal_refusal_string_work refusal
    refine ⟨rootVisits + continued + terminal, .loop start root slot index ending first last
      rootVisits continued terminal fits skipped parsed pushed entered value trace final, ?_⟩
    rw [position] at traceBound
    omega

end JsonProtoSpec.Runtime
