module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.ParserGrammarTrace
public import JsonProofs.Lemmas.StringScannerWork
import all JsonProofs.Lemmas.ParserGrammar
import all JsonProofs.Lemmas.ValueProgress
import all JsonProofs.Lemmas.StringScannerWork
import all FictionetProtoJson.Groups.parse_value_end

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A successful parser string read and the attempts made by its translated scanner. -/
structure ParsedStringWork (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (start ending : Usize) (visits : Nat) : Prop where
  parsed : parse.string input start limits mode = ok (.Ok ending)
  scanned : ∃ spelling, lex.scan_string input start limits.string_bytes_max = ok (.Ok (ending, spelling)) ∧
    StringScanTrace input limits.string_bytes_max start (.Ok (ending, spelling)) visits

private theorem loop_success_work {input : Slice U8} {limit start decoded : Usize} {prior : Spelling}
    (trace : StringLoopTrace input limit start decoded prior result visits) :
    ∀ ending spelling, result = .Ok (ending, spelling) → visits + start.val ≤ ending.val := by
  induction trace with
  | stopped terminal =>
    intro ending spelling same
    cases terminal with
    | quote _ advanced =>
      cases same
      have advances := advance_value advanced
      omega
    | _ => cases same
  | continued iteration _ _ ih =>
    intro ending spelling same
    have remaining := ih ending spelling same
    have advances := iteration.sourceProgress.1
    omega

theorem ParsedStringWork.bound {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start ending : Usize} {visits : Nat}
    (work : ParsedStringWork input limits mode start ending visits) :
    visits + start.val ≤ ending.val ∧ visits ≤ limits.string_bytes_max.val + 2 := by
  obtain ⟨spelling, _, trace⟩ := work.scanned
  refine ⟨?_, trace.work.2⟩
  cases trace with
  | opened _ advanced _ body =>
    have next := advance_value advanced
    have count := loop_success_work body ending spelling rfl
    omega

private theorem parsed_string_work {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start ending : Usize}
    (parsed : parse.string input start limits mode = ok (.Ok ending)) :
    ∃ visits, ParsedStringWork input limits mode start ending visits := by
  obtain ⟨spelling, scanned, _⟩ := (parse_string_ok_iff ..).mp parsed
  have scanner := scan_string_trace input limits.string_bytes_max start
  rw [scanned, WP.spec_ok] at scanner
  obtain ⟨visits, trace⟩ := scanner
  exact ⟨visits, { parsed := parsed, scanned := ⟨spelling, scanned, trace⟩ }⟩

inductive ValueStringWork (input : Slice U8) (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (start : Usize) (node : Node) : Nat → Prop where
  | other (kind : node.kind ≠ .String) : ValueStringWork input limits mode start node 0
  | string (kind : node.kind = .String)
      (read : ParsedStringWork input limits mode start node.span.end visits) :
      ValueStringWork input limits mode start node visits

private theorem value_string_work {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start depth : Usize} {node : Node}
    (parsed : parse.value input start depth limits mode = ok (.Ok node)) :
    ∃ visits, ValueStringWork input limits mode start node visits ∧
      visits + start.val ≤ node.span.end.val := by
  by_cases string : node.kind = .String
  · have read := value_end_read parsed
    rw [string] at read
    change parse.string input start limits mode = ok (.Ok node.span.end) at read
    obtain ⟨visits, work⟩ := parsed_string_work read
    exact ⟨visits, .string string work, work.bound.1⟩
  · exact ⟨0, .other string, by simpa using (value_progress parsed).2.1.le⟩

/-- A successful structural step only scans strings while reading a child.
An object child has a member-name scan before its value read. -/
inductive StepStringWork {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index next : parse.Index capacity) (cursor following : parse.Cursor) :
    List Token → Nat → Prop where
  | punctuation (emitted : StepTokens input limits mode index next cursor following [token])
      (delimiter : token = .comma ∨ ∃ kind : ContainerKind, token = kind.closer) :
      StepStringWork input limits mode index next cursor following [token] 0
  | arrayChild (emitted : StepTokens input limits mode index next cursor following [token])
      (spaces : parse.skip input cursor.position mode = ok (.Ok position))
      (headerRead : PrefixTokens input limits mode parent position start span [])
      (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (read : ValueStringWork input limits mode start node visits) :
      StepStringWork input limits mode index next cursor following [token] visits
  | objectChild (emitted : StepTokens input limits mode index next cursor following [.string label, .colon, token])
      (spaces : parse.skip input cursor.position mode = ok (.Ok position))
      (headerRead : PrefixTokens input limits mode parent position start span [.string label, .colon])
      (nameRead : ParsedStringWork input limits mode position span.end nameVisits)
      (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (read : ValueStringWork input limits mode start node valueVisits) :
      StepStringWork input limits mode index next cursor following [.string label, .colon, token]
        (nameVisits + valueVisits)

private theorem step_string_work {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {index next : parse.Index capacity} {cursor following : parse.Cursor}
    (emitted : StepTokens input limits mode index next cursor following tokens)
    (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
    (within : cursor.position.val ≤ input.length) :
    ∃ visits, StepStringWork input limits mode index next cursor following tokens visits ∧
      visits + cursor.position.val ≤ following.position.val := by
  have advances := step_position_progress within stepped
  cases emitted with
  | close _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨0, .punctuation (by constructor <;> assumption) (.inr ⟨_, rfl⟩),
      by simpa using advances.1.le⟩
  | comma _ _ _ _ _ _ _ =>
    exact ⟨0, .punctuation (by constructor <;> assumption) (.inl rfl),
      by simpa using advances.1.le⟩
  | child spaces parentRead named parsed opened advanced before maintained frame entered used stored owner opening insertion fresh empty =>
    obtain ⟨valueVisits, valueWork, valueBound⟩ := value_string_work parsed
    have skipped := skip_progress within spaces
    cases named with
    | array kind headerRead =>
      have startBound := child_prefix_progress skipped.2 headerRead
      have header := PrefixTokens.array kind headerRead
      have child := StepTokens.child spaces parentRead header parsed opened advanced before maintained
        frame entered used stored owner opening insertion fresh empty
      refine ⟨valueVisits, .arrayChild child spaces header parsed valueWork, ?_⟩
      rw [advanced]
      omega
    | object kind headerRead advance names =>
      obtain ⟨_, nameRead, _, beforeValue⟩ := child_prefix_read kind headerRead
      obtain ⟨nameVisits, nameWork⟩ := parsed_string_work nameRead
      have nameBound := nameWork.bound.1
      have header := PrefixTokens.object kind headerRead advance names
      have child := StepTokens.child spaces parentRead header parsed opened advanced before maintained
        frame entered used stored owner opening insertion fresh empty
      refine ⟨nameVisits + valueVisits,
        .objectChild child spaces header nameWork parsed valueWork, ?_⟩
      rw [advanced]
      omega

inductive StringWorkFrom {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) :
    parse.Index capacity → parse.Cursor → parse.Index capacity → parse.Cursor → List Token → Nat → Prop where
  | stopped : StringWorkFrom input limits mode index cursor index cursor [] 0
  | continued (running : cursor.parent ≠ NO_NODE)
      (stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
      (step : StepStringWork input limits mode index next cursor following head headVisits)
      (tail : StringWorkFrom input limits mode next following final finalCursor tokens visits) :
      StringWorkFrom input limits mode index cursor final finalCursor (head ++ tokens) (headVisits + visits)

private theorem string_work_from {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {index final : parse.Index capacity} {cursor finalCursor : parse.Cursor}
    (trace : TokensFrom input limits mode index cursor final finalCursor tokens)
    (within : cursor.position.val ≤ input.length) :
    ∃ visits, StringWorkFrom input limits mode index cursor final finalCursor tokens visits ∧
      visits + cursor.position.val ≤ finalCursor.position.val ∧ finalCursor.position.val ≤ input.length := by
  induction trace with
  | stopped => exact ⟨0, .stopped, by simp, within⟩
  | continued running stepped emitted _ ih =>
    obtain ⟨headVisits, head, advanced⟩ := step_string_work emitted stepped within
    obtain ⟨visits, tail, remaining, bounded⟩ := ih (step_position_progress within stepped).2
    exact ⟨headVisits + visits, .continued running stepped head tail, by omega, bounded⟩

inductive DocumentStringWork {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (final : parse.Index capacity) (tokens : List Token) (visits : Nat) : Prop where
  | mk (start : Usize) (node : Node) (slot : Usize) (index : parse.Index capacity)
      (cursor finalCursor : parse.Cursor) (token : Token) (rest : List Token) (rootVisits tailVisits : Nat)
      (leading : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok node))
      (reserved : parse.Index.push (emptyIndex capacity) node = ok (.Ok slot, index))
      (entered : parse.enter 0#usize node 0#usize = ok cursor)
      (opened : OpeningToken input node token)
      (root : ValueStringWork input limits mode start node rootVisits)
      (tail : StringWorkFrom input limits mode index cursor final finalCursor rest tailVisits)
      (closed : finalCursor.parent = NO_NODE)
      (trailing : parse.skip input finalCursor.position mode = ok (.Ok (Slice.len input)))
      (sameTokens : tokens = token :: rest)
      (visits_eq : visits = rootVisits + tailVisits) :
      DocumentStringWork input limits mode final tokens visits

structure DocumentStringWorkResult {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (document : fictionet_proto_json.Document capacity) (tokens : List Token)
    (value : Value) (visits : Nat) : Prop where
  grammar : JsonProtoSpec.Document tokens value
  work : DocumentStringWork input limits mode document.index tokens visits
  bound : visits ≤ input.length

/-- The aggregate counts scalar reference visits at the quotes and within
each successfully read name or string value. The scan spans are disjoint,
so the total is at most the length of the original source. -/
theorem document_string_work {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    ∃ tokens value visits, DocumentStringWorkResult input limits mode document tokens value visits := by
  obtain ⟨tokens, value, ⟨observed⟩, grammar⟩ := document_token_grammar decoded
  obtain ⟨rootVisits, root, rootBound⟩ := value_string_work observed.parsed
  have position : observed.cursor.position = observed.node.span.end := enter_position observed.entered
  have within : observed.cursor.position.val ≤ input.length :=
    position.symm ▸ (value_progress observed.parsed).2.2
  obtain ⟨tailVisits, tail, tailBound, sourceBound⟩ := string_work_from observed.observed within
  rw [position] at tailBound
  exact ⟨tokens, value, rootVisits + tailVisits, {
    grammar := grammar
    work := .mk observed.start observed.node observed.slot observed.index observed.cursor observed.finalCursor
      observed.token observed.rest rootVisits tailVisits observed.initial observed.parsed observed.pushed
      observed.entered observed.opened root tail observed.completed observed.trailing observed.tokens_eq rfl
    bound := by omega
  }⟩

end JsonProtoSpec.Runtime
