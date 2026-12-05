module

public import JsonProofs.Lemmas.NumberProgress
public import JsonProofs.Lemmas.ParserWhitespace
public import JsonProofs.Lemmas.StringScan
public import JsonProofs.Lemmas.Literal
public import JsonProofs.Lemmas.ParserBounds
public import JsonProofs.Effect.Parser.Value

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

theorem byte_in_bounds {input : Slice U8} {start : Usize} {byte : U8}
    (read : parse.byte input start = ok byte) (nonzero : byte ≠ 0#u8) :
    start.val < input.length := by
  have checked := parser_byte_spec input start
  rw [read, WP.spec_ok] at checked
  by_contra! outside
  have absent : input.val[start.val]? = none := List.getElem?_eq_none outside
  exact nonzero (by simpa [absent] using checked)

theorem skip_progress {input : Slice U8} {start ending : Usize} {mode : Spelling}
    (within : start.val ≤ input.length)
    (skipped : parse.skip input start mode = ok (.Ok ending)) :
    start.val ≤ ending.val ∧ ending.val ≤ input.length := by
  have checked := skip_spec input start mode
  rw [skipped, WP.spec_ok] at checked
  exact ⟨checked.le_end, by have := checked.le_end; have := checked.within; omega⟩

/-- A string value or member name advances past its closing quote and
provides its decoded quoted-body derivation in the selected spelling mode. -/
theorem string_progress {input : Slice U8} {start ending : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} (accepted : parse.string input start limits mode = ok (.Ok ending)) :
    start.val < ending.val ∧ ending.val ≤ input.length ∧
      ∃ spelling, Nonempty (QuotedBody input start ending limits.string_bytes_max spelling) ∧
        (mode = .Canonical → spelling = .Canonical) := by
  obtain ⟨spelling, scanned, allowed⟩ := (parse_string_ok_iff ..).mp accepted
  have checked := scan_string_spec input start limits.string_bytes_max
  rw [scanned, WP.spec_ok] at checked
  have body : ∃ spelling, Nonempty (QuotedBody input start ending limits.string_bytes_max spelling) ∧
      (mode = .Canonical → spelling = .Canonical) := ⟨spelling, checked.2.2, allowed⟩
  exact ⟨checked.1, checked.2.1, body⟩

private theorem literal_progress {input literal : Slice U8} {start ending : Usize}
    (bounded : start.val ≤ input.length) (nonempty : 0 < literal.length)
    (read : parse.literal input start literal = ok (.Ok ending)) :
    start.val < ending.val ∧ ending.val ≤ input.length := by
  have checked := literal_spec input literal start bounded
  rw [read, WP.spec_ok] at checked
  obtain ⟨endingEq, within, _⟩ := checked
  exact ⟨by omega, by omega⟩

private theorem number_progress {input : Slice U8} {start ending : Usize} {depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (read : parse.value_end input start .Number depth limits mode = ok (.Ok ending)) :
    start.val < ending.val ∧ ending.val ≤ input.length := by
  obtain ⟨number, scan, rfl, _⟩ := (value_end_number_ok_iff ..).mp read
  exact scan_number_progress scan

private theorem value_end_progress {input : Slice U8} {start ending depth : Usize}
    {kind : Kind} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (inside : start.val < input.length)
    (accepted : parse.value_end input start kind depth limits mode = ok (.Ok ending)) :
    start.val < ending.val ∧ ending.val ≤ input.length := by
  cases kind with
  | String =>
    rw [value_end_string_eq] at accepted
    exact ⟨(string_progress accepted).1, (string_progress accepted).2.1⟩
  | Number => exact number_progress accepted
  | Null =>
    rw [value_end_null_eq] at accepted
    exact literal_progress (Nat.le_of_lt inside) (by decide) accepted
  | True =>
    rw [value_end_true_eq] at accepted
    exact literal_progress (Nat.le_of_lt inside) (by decide) accepted
  | False =>
    rw [value_end_false_eq] at accepted
    exact literal_progress (Nat.le_of_lt inside) (by decide) accepted
  | Object =>
    rw [value_end_object_eq] at accepted
    split at accepted
    · simp at accepted
    · obtain ⟨last, addition, returned⟩ := (bind_returns _ _ _).mp accepted
      have same := core.result.Result.Ok.inj (ok_injective returned)
      cases same
      have advances := advance_value addition
      exact ⟨by omega, by omega⟩
  | Array =>
    rw [value_end_array_eq] at accepted
    split at accepted
    · simp at accepted
    · obtain ⟨last, addition, returned⟩ := (bind_returns _ _ _).mp accepted
      have same := core.result.Result.Ok.inj (ok_injective returned)
      cases same
      have advances := advance_value addition
      exact ⟨by omega, by omega⟩

private theorem value_parts_scanned {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {kind : Kind} {span : Span}
    (accepted : parse.value_parts input start depth limits mode = ok (.Ok (kind, span))) :
    span.start = start ∧ parse.value_end input start kind depth limits mode = ok (.Ok span.end) ∧
      start.val < span.end.val ∧ span.end.val ≤ input.length := by
  obtain ⟨parts⟩ := value_parts_ok_of_eval accepted
  have inside := byte_in_bounds parts.read (byteValueKind_nonzero parts.dispatch)
  exact ⟨parts.span_start, parts.value_end, value_end_progress inside parts.value_end⟩

private theorem value_scanned {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {node : Node} (accepted : parse.value input start depth limits mode = ok (.Ok node)) :
    node = { Node.EMPTY with kind := node.kind, span := Span.mk start node.span.end } ∧
      parse.value_end input start node.kind depth limits mode = ok (.Ok node.span.end) ∧
      start.val < node.span.end.val ∧ node.span.end.val ≤ input.length := by
  obtain ⟨kind, span, read, rfl⟩ := (value_ok_iff ..).mp accepted
  obtain ⟨sameStart, scanned, bounds⟩ := value_parts_scanned read
  have spanEq : span = Span.mk start span.end := by
    cases span
    cases sameStart
    rfl
  exact ⟨by rw [← spanEq], scanned, bounds⟩

/-- Dispatching to a successful value preserves the selected kind and the
ending offset returned by that kind's reader. -/
theorem value_end_read {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {node : Node}
    (accepted : parse.value input start depth limits mode = ok (.Ok node)) :
    parse.value_end input start node.kind depth limits mode = ok (.Ok node.span.end) :=
  (value_scanned accepted).2.1

/-- Each accepted scalar or container opener yields a freshly initialized
node with a nonempty span inside the source. -/
theorem value_progress {input : Slice U8} {start depth : Usize} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {node : Node} (accepted : parse.value input start depth limits mode = ok (.Ok node)) :
    node = { Node.EMPTY with kind := node.kind, span := Span.mk start node.span.end } ∧
      start.val < node.span.end.val ∧ node.span.end.val ≤ input.length := by
  obtain ⟨initialized, _, bounds⟩ := value_scanned accepted
  exact ⟨initialized, bounds⟩

/-- An accepted container opener has room for one more container depth. -/
theorem value_depth_room {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {node : Node}
    (accepted : parse.value input start depth limits mode = ok (.Ok node))
    (bounded : depth.val ≤ limits.depth_max.val)
    (container : node.kind = .Object ∨ node.kind = .Array) : depth.val < limits.depth_max.val := by
  by_contra! full
  have same : depth = limits.depth_max := UScalar.eq_of_val_eq (by omega)
  have completed := value_end_read accepted
  rw [container_at_depth_limit _ _ _ _ _ _ container same] at completed
  cases ok_injective completed

theorem number_value_scan {input : Slice U8} {start ending depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (accepted : parse.value_end input start .Number depth limits mode = ok (.Ok ending)) :
    ∃ number, lex.scan_number input start = ok (.Ok number) ∧ number.end = ending := by
  obtain ⟨number, scan, ends, _⟩ := (value_end_number_ok_iff ..).mp accepted
  exact ⟨number, scan, ends⟩

/-- Entering a freshly read value, including a container, puts the cursor
immediately after the source bytes read for that value. -/
theorem enter_position {slot depth : Usize} {node : Node} {cursor : parse.Cursor}
    (entered : parse.enter slot node depth = ok cursor) :
    cursor.position = node.span.end := by
  rw [enter_eq_enter_parts] at entered
  exact enter_parts_position entered

end JsonProtoSpec.Runtime
