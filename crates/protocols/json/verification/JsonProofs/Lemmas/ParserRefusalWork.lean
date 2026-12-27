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
  cases child_err_of_eval attempt with
  | prefix_err parent parentRead ref _ =>
    exact ⟨0, .prefix parentRead ref, Nat.zero_le _⟩
  | value_err parent start nameSpan parentRead prefixRead ref _ =>
    exact ⟨0, .value parentRead prefixRead ref, Nat.zero_le _⟩
  | push_err parent start nameSpan node parentRead prefixRead valueRead ref =>
    have nodeEq :
        { Node.EMPTY with kind := node.kind, span := node.span, «name» := nameSpan, parent := cursor.parent } =
        { node with «name» := nameSpan, parent := cursor.parent } := by
      have f := (value_progress valueRead).1
      have h1 := congrArg Node.first f
      have h2 := congrArg Node.last f
      have h3 := congrArg Node.next f
      have h4 := congrArg Node.members f
      dsimp only at h1 h2 h3 h4
      cases node
      simp only [Node.mk.injEq, true_and]
      exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
    exact ⟨0, .push parentRead prefixRead valueRead (nodeEq ▸ ref), Nat.zero_le _⟩
  | predecessor_err parent start nameSpan node slot parentRead prefixRead valueRead pushed predecessorRead =>
    have nodeEq :
        { Node.EMPTY with kind := node.kind, span := node.span, «name» := nameSpan, parent := cursor.parent } =
        { node with «name» := nameSpan, parent := cursor.parent } := by
      have f := (value_progress valueRead).1
      have h1 := congrArg Node.first f
      have h2 := congrArg Node.last f
      have h3 := congrArg Node.next f
      have h4 := congrArg Node.members f
      dsimp only at h1 h2 h3 h4
      cases node
      simp only [Node.mk.injEq, true_and]
      exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
    have pushed' : parse.Index.push index { node with «name» := nameSpan, parent := cursor.parent } =
        ok (.Ok slot, refused) := nodeEq ▸ pushed
    have kind : parent.kind = .Object := by
      by_contra nonobject
      rw [nonobject_predecessor_eval input refused parent nameSpan mode nonobject] at predecessorRead
      cases ok_injective predecessorRead
    have parentUsed := valid.1.occupied openContainer
    have emptyLinks := value_empty_member_links valueRead
    have staged := before.after_push pushed' emptyLinks.first emptyLinks.last emptyLinks.count
      emptyLinks.next (.inr parentUsed)
    have pr := push_reads pushed'
    have used : cursor.parent.val < refused.len.val := by have := pr.len_val; omega
    have found := pr.read_old cursor.parent parent parentUsed parentRead
    have object := (staged.2 cursor.parent parent used found).2.2
    simp only [ContainerMembers, kind] at object
    obtain ⟨members, model, countBound⟩ := object
    obtain ⟨atName, nameRead, _⟩ := child_prefix_name kind prefixRead
    obtain ⟨actual, ⟨quoted⟩, _⟩ := (string_progress nameRead).2.2
    obtain ⟨nb⟩ := quoted.name_budget
    have advance : nameSpan.start + 1#usize = ok nb.first := atName.symm ▸ nb.advance
    refine ⟨_, .predecessor parentRead kind prefixRead valueRead pushed' model advance nb.names predecessorRead,
      (predecessorRounds_bound nb.chars mode members).trans ?_⟩
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_min.mpr ⟨model.chain.capacity_bound, countBound⟩) 1)
      (Nat.add_le_add_right nb.bounded 1)

def closingByte : Kind → U8
  | .Object => 125#u8
  | _ => 93#u8

private theorem closeDelimiter_eq_closingByte (kind : Kind) :
    closeDelimiter kind = closingByte kind := by
  cases kind <;> rfl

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
  cases step_err_of_eval attempt with
  | skip_err skipped _ =>
    exact ⟨0, .skip skipped, Nat.zero_le _⟩
  | close_err position parent token skipped parentRead byteRead isClose closed =>
    rw [closeDelimiter_eq_closingByte] at isClose
    exact ⟨0, .close skipped parentRead (isClose ▸ byteRead) closed, Nat.zero_le _⟩
  | child_err position parent token skipped parentRead byteRead notClose phaseOk childAttempt =>
    rw [closeDelimiter_eq_closingByte] at notClose
    have notAfter : cursor.phase ≠ .After := by rcases phaseOk with hp | hp <;> simp [hp]
    obtain ⟨work, charged, bounded⟩ := child_refusal_name_work before valid openContainer childAttempt
    exact ⟨work, .child skipped parentRead byteRead notClose notAfter childAttempt charged, bounded⟩
  | comma_err position parent token skipped parentRead byteRead notClose isAfter notComma _ _ =>
    rw [closeDelimiter_eq_closingByte] at notClose
    exact ⟨0, .delimiter skipped parentRead byteRead notClose isAfter notComma, Nat.zero_le _⟩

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

/-- Refusal name-work trace and bound for a refused outer-loop run. -/
structure DecodeLoopRefusalNameWork {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (index : parse.Index capacity) (cursor : parse.Cursor)
    (error : fictionet_proto_json.Error) where
  ending : parse.Index capacity
  last : parse.Cursor
  continued : Nat
  terminal : Nat
  work : ParserNameWork input limits mode index cursor continued ending last
  terminal_work : TerminalRefusalNameWork input ending last limits mode error terminal
  bound : continued + terminal ≤ (input.length - cursor.position.val + 1) *
    ((min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1))

/-- A refused translated outer run has a bounded comparison trace.
The charge includes the actual terminal comparison, when present. -/
theorem decode_loop_refusal_name_work_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {index : parse.Index capacity}
    {cursor : parse.Cursor} {error : fictionet_proto_json.Error}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor)
    (within : cursor.position.val ≤ input.length)
    (returned : DecodeLoopTrace input limits mode index cursor (.Err error)) :
    Nonempty (DecodeLoopRefusalNameWork input limits mode index cursor error) := by
  obtain ⟨tr⟩ := decode_loop_trace input limits mode index cursor (.Err error) returned
  obtain ⟨work, charged, bounded⟩ := tr.steps.name_work before valid
  obtain ⟨consumed, lastIn⟩ := tr.steps.bounded within
  have countBound : tr.count + 1 ≤ input.length - cursor.position.val + 1 := by omega
  have terminalCharge : ∃ terminal, TerminalRefusalNameWork input tr.ending tr.finalCursor limits mode error terminal ∧
      terminal ≤ (min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1) := by
    cases tr.stop with
    | finished closed finished =>
      exact ⟨0, .finish closed finished, Nat.zero_le _⟩
    | refused openContainer reason refused attempt same =>
      cases same
      obtain ⟨terminal, twork, tbounded⟩ :=
        step_refusal_name_work (tr.steps.members before valid)
          (reached_cursor_valid tr.steps before valid) openContainer attempt
      exact ⟨terminal, .step openContainer attempt twork, tbounded⟩
  obtain ⟨terminal, terminalWork, terminalBound⟩ := terminalCharge
  exact ⟨{
    ending := tr.ending
    last := tr.finalCursor
    continued := work
    terminal := terminal
    work := charged
    terminal_work := terminalWork
    bound := by
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ countBound)
      simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_le_add bounded terminalBound
  }⟩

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
      (attempt : parse.Index.push (emptyIndex capacity) root = ok (.Err error, refused)) :
      InitialRefusal (capacity := capacity) input limits mode error

/-- Full refusal decomposition for `decode_with` with name-comparison work bound. -/
inductive DocumentRefusalNameWork {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (error : fictionet_proto_json.Error) : Prop where
  | initial (ref : InitialRefusal (capacity := capacity) input limits mode error)
  | loop (start : Usize) (root : Node) (slot : Usize) (index : parse.Index capacity)
      (first : parse.Cursor) (ending : parse.Index capacity) (last : parse.Cursor)
      (continued terminal : Nat)
      (fits : ¬ Slice.len input > limits.input_bytes_max)
      (skipped : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
      (pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index))
      (entered : parse.enter 0#usize root 0#usize = ok first)
      (work : ParserNameWork input limits mode index first continued ending last)
      (terminal_work : TerminalRefusalNameWork input ending last limits mode error terminal)
      (bound : continued + terminal ≤ (input.length + 1) *
        ((min capacity.val limits.object_members_max.val + 1) * (limits.string_bytes_max.val + 1)))

/-- A public refusal either occurs during comparison-free initialization
or has a comparison trace with a charge for its final attempt. -/
theorem document_refusal_name_work_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {error : fictionet_proto_json.Error}
    (decoded : decode_with capacity input limits mode = ok (.Err error)) :
    DocumentRefusalNameWork (capacity := capacity) input limits mode error := by
  have refused := (decode_with_err_iff capacity input limits mode error).mp decoded
  cases decode_err_of_eval refused with
  | input_limit tooLarge errEq =>
    subst errEq
    have large : Slice.len input > limits.input_bytes_max := by
      change limits.input_bytes_max < Slice.len input
      rw [UScalar.lt_equiv, Slice.len_val]
      exact tooLarge
    exact .initial (.inputLimit large)
  | skip_err withinInput skipErr =>
    have fits : ¬ Slice.len input > limits.input_bytes_max := by
      change ¬ limits.input_bytes_max < Slice.len input
      rw [UScalar.lt_equiv, Slice.len_val]
      omega
    exact .initial (.skip fits skipErr)
  | value_err withinInput start skipped valErr =>
    have fits : ¬ Slice.len input > limits.input_bytes_max := by
      change ¬ limits.input_bytes_max < Slice.len input
      rw [UScalar.lt_equiv, Slice.len_val]
      omega
    exact .initial (.value fits skipped valErr)
  | push_err withinInput start root _ skipped parsed pushErr =>
    have fits : ¬ Slice.len input > limits.input_bytes_max := by
      change ¬ limits.input_bytes_max < Slice.len input
      rw [UScalar.lt_equiv, Slice.len_val]
      omega
    exact .initial (.push fits skipped parsed pushErr)
  | loop_err withinInput start slot root index cursor skipped parsed pushed entered loopTrace =>
    have fits : ¬ Slice.len input > limits.input_bytes_max := by
      change ¬ limits.input_bytes_max < Slice.len input
      rw [UScalar.lt_equiv, Slice.len_val]
      omega
    obtain ⟨before, valid, within⟩ := initialized_parser parsed pushed entered
    obtain ⟨res⟩ := decode_loop_refusal_name_work_bound before valid within loopTrace
    exact .loop start root slot index cursor res.ending res.last res.continued res.terminal
      fits skipped parsed pushed entered res.work res.terminal_work
      (res.bound.trans (Nat.mul_le_mul_right _ (by omega)))

end JsonProtoSpec.Runtime
