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

structure NumberWorkSummary (P : Nat → Nat → Prop) (vBound rBound : Nat) (visits reads : Nat) : Prop where
  witness : P visits reads
  visit_bound : visits ≤ vBound
  read_bound : reads ≤ rBound

private theorem value_number_work {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start depth : Usize} {node : Node}
    (parsed : parse.value input start depth limits mode = ok (.Ok node)) :
    ∃ visits reads, NumberWorkSummary (ValueNumberWork input start node)
      (8 * (node.span.end.val - start.val)) (10 * (node.span.end.val - start.val)) visits reads := by
  by_cases isNumber : node.kind = .Number
  · have last := value_end_read parsed
    rw [isNumber] at last
    obtain ⟨number, scan, ending⟩ := number_value_scan last
    obtain ⟨visits, reads, w⟩ := scan_number_success_work scan
    have progresses := (value_progress parsed).2.1
    have visitBound := w.visit_bound
    have readBound := w.read_bound
    rw [ending] at visitBound readBound
    exact ⟨visits, reads, {
      witness := .number isNumber scan ending w.work
      visit_bound := by omega
      read_bound := by omega
    }⟩
  · exact ⟨0, 0, { witness := .other isNumber, visit_bound := Nat.zero_le _, read_bound := Nat.zero_le _ }⟩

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
    ∃ visits reads, NumberWorkSummary (StepNumberWork input limits mode index next cursor following tokens)
      (8 * (following.position.val - cursor.position.val))
      (10 * (following.position.val - cursor.position.val)) visits reads := by
  cases emitted with
  | close _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨0, 0, {
      witness := .punctuation (by constructor <;> assumption) (.inr ⟨_, rfl⟩)
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
    }⟩
  | comma _ _ _ _ _ _ _ =>
    exact ⟨0, 0, {
      witness := .punctuation (by constructor <;> assumption) (.inl rfl)
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
    }⟩
  | child spaces parentRead named parsed opened advanced before maintained frame entered used stored owner opening insertion fresh empty =>
    obtain ⟨visits, reads, w⟩ := value_number_work parsed
    have skipped := skip_progress within spaces
    have prior := child_prefix_progress skipped.2 (prefix_starts_value named)
    have child := StepTokens.child spaces parentRead named parsed opened advanced before maintained
      frame entered used stored owner opening insertion fresh empty
    exact ⟨visits, reads, {
      witness := .child child spaces parentRead named parsed w.witness
      visit_bound := by rw [advanced]; exact w.visit_bound.trans (Nat.mul_le_mul_left _ (by omega))
      read_bound := by rw [advanced]; exact w.read_bound.trans (Nat.mul_le_mul_left _ (by omega))
    }⟩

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

private structure NumberWorkFromResult {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (index final : parse.Index capacity)
    (cursor finalCursor : parse.Cursor) (tokens : List Token) (visits reads : Nat) : Prop where
  trace : NumberWorkFrom input limits mode index cursor final finalCursor tokens visits reads
  visit_bound : visits ≤ 8 * (finalCursor.position.val - cursor.position.val)
  read_bound : reads ≤ 10 * (finalCursor.position.val - cursor.position.val)
  le_final : cursor.position.val ≤ finalCursor.position.val
  final_le : finalCursor.position.val ≤ input.length

private theorem number_work_from {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {index final : parse.Index capacity} {cursor finalCursor : parse.Cursor}
    (trace : TokensFrom input limits mode index cursor final finalCursor tokens)
    (within : cursor.position.val ≤ input.length) :
    ∃ visits reads, NumberWorkFromResult input limits mode index final cursor finalCursor tokens visits reads := by
  induction trace with
  | stopped =>
    exact ⟨0, 0, {
      trace := .stopped
      visit_bound := Nat.zero_le _
      read_bound := Nat.zero_le _
      le_final := Nat.le_refl _
      final_le := within
    }⟩
  | continued running stepped emitted _ ih =>
    obtain ⟨advance, bound⟩ := step_position_progress within stepped
    obtain ⟨headVisits, headReads, hd⟩ := step_number_work emitted within
    obtain ⟨visits, reads, tl⟩ := ih bound
    exact ⟨headVisits + visits, headReads + reads, {
      trace := .continued running stepped hd.witness tl.trace
      visit_bound := combine_work_bounds advance.le tl.le_final hd.visit_bound tl.visit_bound
      read_bound := combine_work_bounds advance.le tl.le_final hd.read_bound tl.read_bound
      le_final := advance.le.trans tl.le_final
      final_le := tl.final_le
    }⟩

/-- Actual number-scanner work at the root and in the successful parser
trace, with the exact tokens of the translated decoder. -/
inductive DocumentNumberWork {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (final : parse.Index capacity) (tokens : List Token) (visits reads : Nat) : Prop where
  | mk (start : Usize) (node : Node) (slot : Usize) (index : parse.Index capacity)
      (cursor finalCursor : parse.Cursor) (token : Token) (rest : List Token)
      (rootVisits rootReads tailVisits tailReads : Nat)
      (leading : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok node))
      (reserved : parse.Index.push (emptyIndex capacity) node = ok (.Ok slot, index))
      (entered : parse.enter 0#usize node 0#usize = ok cursor)
      (opened : OpeningToken input node token)
      (root : ValueNumberWork input start node rootVisits rootReads)
      (tail : NumberWorkFrom input limits mode index cursor final finalCursor rest tailVisits tailReads)
      (closed : finalCursor.parent = NO_NODE)
      (trailing : parse.skip input finalCursor.position mode = ok (.Ok (Slice.len input)))
      (sameTokens : tokens = token :: rest)
      (visits_eq : visits = rootVisits + tailVisits)
      (reads_eq : reads = rootReads + tailReads) :
      DocumentNumberWork input limits mode final tokens visits reads

structure DocumentNumberWorkBound {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (document : fictionet_proto_json.Document capacity) where
  tokens : List Token
  value : Value
  visits : Nat
  reads : Nat
  grammar : JsonProtoSpec.Document tokens value
  work : DocumentNumberWork input limits mode document.index tokens visits reads
  visit_bound : visits ≤ 8 * input.length
  read_bound : reads ≤ 10 * input.length

/-- Number spans are disjoint. Recursive mantissa, exponent and range
comparison work therefore grows linearly with the source length. -/
theorem document_number_work {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    Nonempty (DocumentNumberWorkBound input limits mode document) := by
  obtain ⟨tokens, value, ⟨observed⟩, grammar⟩ := document_token_grammar decoded
  obtain ⟨rootVisits, rootReads, rootW⟩ := value_number_work observed.parsed
  have position : observed.cursor.position = observed.node.span.end := enter_position observed.entered
  have rootAdvance := (value_progress observed.parsed).2.1
  have within : observed.cursor.position.val ≤ input.length :=
    position.symm ▸ (value_progress observed.parsed).2.2
  obtain ⟨tailVisits, tailReads, tl⟩ := number_work_from observed.observed within
  have later := tl.le_final
  have visitBound := tl.visit_bound
  have readBound := tl.read_bound
  have bounded := tl.final_le
  rw [position] at later visitBound readBound
  exact ⟨{
    tokens := tokens
    value := value
    visits := rootVisits + tailVisits
    reads := rootReads + tailReads
    grammar := grammar
    work := .mk observed.start observed.node observed.slot observed.index observed.cursor observed.finalCursor
      observed.token observed.rest rootVisits rootReads tailVisits tailReads observed.initial observed.parsed
      observed.pushed observed.entered observed.opened rootW.witness tl.trace observed.completed
      observed.trailing observed.tokens_eq rfl rfl
    visit_bound := (combine_work_bounds rootAdvance.le later rootW.visit_bound visitBound).trans
      (Nat.mul_le_mul_left _ (by omega))
    read_bound := (combine_work_bounds rootAdvance.le later rootW.read_bound readBound).trans
      (Nat.mul_le_mul_left _ (by omega))
  }⟩

end JsonProtoSpec.Runtime
