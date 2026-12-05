module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.ParserGrammarTrace
public import JsonProofs.Lemmas.NumberScannerWork
import all JsonProofs.Lemmas.ParserGrammar
import all JsonProofs.Lemmas.ValueProgress

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A successful numeric value carries its actual translated number scan
and the measured scanner operations. Other values reach no number scan. -/
inductive ValueNumberWork (input : Slice U8) (start : Usize) (node : Node) : Nat → Nat → Prop where
  | other (kind : node.kind ≠ .Number) : ValueNumberWork input start node 0 0
  | number (kind : node.kind = .Number)
      (scan : lex.scan_number input start = ok (.Ok number)) (ending : number.end = node.span.end)
      (work : NumberScanWork input start (.Ok number) visits reads) :
      ValueNumberWork input start node visits reads

private theorem value_number_work {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start depth : Usize} {node : Node}
    (parsed : parse.value input start depth limits mode = ok (.Ok node)) :
    ∃ visits reads, ValueNumberWork input start node visits reads ∧
      visits ≤ 8 * (node.span.end.val - start.val) ∧
      reads ≤ 10 * (node.span.end.val - start.val) := by
  by_cases isNumber : node.kind = .Number
  · have last := value_end_read parsed
    rw [isNumber] at last
    obtain ⟨number, scan, ending⟩ := number_value_scan last
    obtain ⟨visits, reads, work, visitBound, readBound⟩ := scan_number_success_work scan
    have progresses := (value_progress parsed).2.1
    rw [ending] at visitBound readBound
    exact ⟨visits, reads, .number isNumber scan ending work, by omega, by omega⟩
  · exact ⟨0, 0, .other isNumber, Nat.zero_le _, Nat.zero_le _⟩

/-- The structural step fixes which translated value read can reach a
number scanner. Delimiters and object names contribute no numeric work. -/
inductive StepNumberWork {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index next : parse.Index capacity) (cursor following : parse.Cursor) :
    List Token → Nat → Nat → Prop where
  | punctuation (emitted : StepTokens input limits mode index next cursor following [token])
      (delimiter : token = .comma ∨ ∃ kind : ContainerKind, token = kind.closer) :
      StepNumberWork input limits mode index next cursor following [token] 0 0
  | child (emitted : StepTokens input limits mode index next cursor following (header ++ [token]))
      (spaces : parse.skip input cursor.position mode = ok (.Ok position))
      (parentRead : readNode index cursor.parent = ok parent)
      (named : PrefixTokens input limits mode parent position start nameSpan header)
      (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (read : ValueNumberWork input start node visits reads) :
      StepNumberWork input limits mode index next cursor following (header ++ [token]) visits reads

private theorem prefix_starts_value {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {position start : Usize} {nameSpan : Span}
    (named : PrefixTokens input limits mode parent position start nameSpan header) :
    parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)) := by
  cases named with
  | array _ parsed | object _ parsed _ _ => exact parsed

private theorem step_number_work {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {index next : parse.Index capacity} {cursor following : parse.Cursor}
    (emitted : StepTokens input limits mode index next cursor following tokens)
    (within : cursor.position.val ≤ input.length) :
    ∃ visits reads, StepNumberWork input limits mode index next cursor following tokens visits reads ∧
      visits ≤ 8 * (following.position.val - cursor.position.val) ∧
      reads ≤ 10 * (following.position.val - cursor.position.val) := by
  cases emitted with
  | close _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨0, 0, .punctuation (by constructor <;> assumption) (.inr ⟨_, rfl⟩), Nat.zero_le _, Nat.zero_le _⟩
  | comma _ _ _ _ _ _ _ =>
    exact ⟨0, 0, .punctuation (by constructor <;> assumption) (.inl rfl), Nat.zero_le _, Nat.zero_le _⟩
  | child spaces parentRead named parsed opened advanced before maintained frame entered used stored owner opening insertion fresh empty =>
    obtain ⟨visits, reads, work, visitBound, readBound⟩ := value_number_work parsed
    have skipped := skip_progress within spaces
    have prior := child_prefix_progress skipped.2 (prefix_starts_value named)
    have child := StepTokens.child spaces parentRead named parsed opened advanced before maintained
      frame entered used stored owner opening insertion fresh empty
    refine ⟨visits, reads, .child child spaces parentRead named parsed work, ?_, ?_⟩
    · rw [advanced]
      exact visitBound.trans (Nat.mul_le_mul_left _ (by omega))
    · rw [advanced]
      exact readBound.trans (Nat.mul_le_mul_left _ (by omega))

/-- The visits and byte reads summed along the successful translated steps. -/
inductive NumberWorkFrom {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : parse.Index capacity → parse.Cursor → parse.Index capacity → parse.Cursor →
      List Token → Nat → Nat → Prop where
  | stopped : NumberWorkFrom input limits mode index cursor index cursor [] 0 0
  | continued (running : cursor.parent ≠ NO_NODE)
      (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (step : StepNumberWork input limits mode index next cursor following head headVisits headReads)
      (tail : NumberWorkFrom input limits mode next following final finalCursor tokens visits reads) :
      NumberWorkFrom input limits mode index cursor final finalCursor (head ++ tokens)
        (headVisits + visits) (headReads + reads)

private theorem combine_work_bounds {coefficient start middle ending first rest : Nat}
    (afterStart : start ≤ middle) (beforeEnd : middle ≤ ending)
    (head : first ≤ coefficient * (middle - start)) (tail : rest ≤ coefficient * (ending - middle)) :
    first + rest ≤ coefficient * (ending - start) := by
  have span : (middle - start) + (ending - middle) = ending - start := by omega
  rw [← span, Nat.mul_add]
  exact Nat.add_le_add head tail

private theorem number_work_from {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {index final : parse.Index capacity} {cursor finalCursor : parse.Cursor}
    (trace : TokensFrom input limits mode index cursor final finalCursor tokens)
    (within : cursor.position.val ≤ input.length) :
    ∃ visits reads, NumberWorkFrom input limits mode index cursor final finalCursor tokens visits reads ∧
      visits ≤ 8 * (finalCursor.position.val - cursor.position.val) ∧
      reads ≤ 10 * (finalCursor.position.val - cursor.position.val) ∧
      cursor.position.val ≤ finalCursor.position.val ∧ finalCursor.position.val ≤ input.length := by
  induction trace with
  | stopped => exact ⟨0, 0, .stopped, Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, within⟩
  | continued running stepped emitted _ ih =>
    obtain ⟨advance, bound⟩ := step_position_progress within stepped
    obtain ⟨headVisits, headReads, head, headVisitBound, headReadBound⟩ := step_number_work emitted within
    obtain ⟨visits, reads, tail, visitBound, readBound, later, bounded⟩ := ih bound
    exact ⟨headVisits + visits, headReads + reads, .continued running stepped head tail,
      combine_work_bounds advance.le later headVisitBound visitBound,
      combine_work_bounds advance.le later headReadBound readBound, advance.le.trans later, bounded⟩

/-- Actual number-scanner work at the root and in the successful parser
trace, with the exact tokens of the translated decoder. -/
def DocumentNumberWork {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (final : parse.Index capacity) (tokens : List Token) (visits reads : Nat) : Prop :=
  ∃ (start : Usize) (node : Node) (slot : Usize) (index : parse.Index capacity)
      (cursor finalCursor : parse.Cursor) (token : Token) (rest : List Token)
      (rootVisits rootReads tailVisits tailReads : Nat),
    parse.skip input 0#usize mode = ok (.Ok start) ∧
    parse.value input start 0#usize limits mode = ok (.Ok node) ∧
    parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ node = ok (.Ok slot, index) ∧
    parse.enter 0#usize node 0#usize = ok cursor ∧ OpeningToken input node token ∧
    ValueNumberWork input start node rootVisits rootReads ∧
    NumberWorkFrom input limits mode index cursor final finalCursor rest tailVisits tailReads ∧
    finalCursor.parent = NO_NODE ∧ parse.skip input finalCursor.position mode = ok (.Ok (Slice.len input)) ∧
    tokens = token :: rest ∧ visits = rootVisits + tailVisits ∧ reads = rootReads + tailReads

/-- Number spans are disjoint. Recursive mantissa, exponent and range
comparison work therefore grows linearly with the source length. -/
theorem document_number_work {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    ∃ tokens value visits reads, JsonProtoSpec.Document tokens value ∧
      DocumentNumberWork input limits mode document.index tokens visits reads ∧
      visits ≤ 8 * input.length ∧ reads ≤ 10 * input.length := by
  obtain ⟨tokens, value, observed, grammar⟩ := document_token_grammar decoded
  obtain ⟨start, node, slot, index, cursor, finalCursor, token, rest, leading, parsed, reserved, entered,
    opened, steps, closed, trailing, sameTokens⟩ := observed
  obtain ⟨rootVisits, rootReads, root, rootVisitBound, rootReadBound⟩ := value_number_work parsed
  have position : cursor.position = node.span.end := enter_position entered
  have rootAdvance := (value_progress parsed).2.1
  have within : cursor.position.val ≤ input.length := position.symm ▸ (value_progress parsed).2.2
  obtain ⟨tailVisits, tailReads, tail, visitBound, readBound, later, bounded⟩ := number_work_from steps within
  refine ⟨tokens, value, rootVisits + tailVisits, rootReads + tailReads, grammar,
    ⟨start, node, slot, index, cursor, finalCursor, token, rest, rootVisits, rootReads, tailVisits, tailReads,
      leading, parsed, reserved, entered, opened, root, tail, closed, trailing, sameTokens, rfl, rfl⟩, ?_, ?_⟩
  · rw [position] at later visitBound
    exact (combine_work_bounds rootAdvance.le later rootVisitBound visitBound).trans
      (Nat.mul_le_mul_left _ (by omega))
  · rw [position] at later readBound
    exact (combine_work_bounds rootAdvance.le later rootReadBound readBound).trans
      (Nat.mul_le_mul_left _ (by omega))

end JsonProtoSpec.Runtime
