module

public import JsonProofs.Lemmas.NumberProgress
public import JsonProofs.Lemmas.ParserWhitespace
public import JsonProofs.Lemmas.StringScan
public import JsonProofs.Lemmas.Literal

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
  obtain ⟨lower, consumed, _, _, _⟩ := checked
  exact ⟨lower, by omega⟩

/-- A string value or member name advances past its closing quote and
provides its decoded quoted-body derivation in the selected spelling mode. -/
theorem string_progress {input : Slice U8} {start ending : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} (accepted : parse.string input start limits mode = ok (.Ok ending)) :
    start.val < ending.val ∧ ending.val ≤ input.length ∧
      ∃ spelling, QuotedBody input start ending limits.string_bytes_max spelling ∧
        (mode = .Canonical → spelling = .Canonical) := by
  unfold parse.string at accepted
  obtain ⟨read, scanned, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases read with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok pair =>
    obtain ⟨last, spelling⟩ := pair
    have checked := scan_string_spec input start limits.string_bytes_max
    rw [scanned, WP.spec_ok] at checked
    cases mode <;> cases spelling <;>
      simp [parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    all_goals
      subst last
      exact ⟨checked.1, checked.2.1, _, checked.2.2, fun h => by first | rfl | cases h⟩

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
  unfold parse.value_end at read
  obtain ⟨scanned, scan, read⟩ := (bind_returns _ _ _).mp read
  cases scanned with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
  | Ok number =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at read
    obtain ⟨spelling, _, read⟩ := (bind_returns _ _ _).mp read
    cases mode <;> cases spelling <;>
      simp [parse.check_spelling,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
    all_goals
      subst ending
      exact scan_number_progress scan

private theorem value_end_progress {input : Slice U8} {start ending depth : Usize}
    {kind : Kind} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (inside : start.val < input.length)
    (accepted : parse.value_end input start kind depth limits mode = ok (.Ok ending)) :
    start.val < ending.val ∧ ending.val ≤ input.length := by
  cases kind with
  | String => exact ⟨(string_progress accepted).1, (string_progress accepted).2.1⟩
  | Number => exact number_progress accepted
  | Null | True | False =>
    simp only [parse.value_end, lift, bind_ok] at accepted
    exact literal_progress (Nat.le_of_lt inside) (by decide) accepted
  | Object | Array =>
    simp only [parse.value_end] at accepted
    split at accepted
    · simp at accepted
    · obtain ⟨last, addition, returned⟩ := (bind_returns _ _ _).mp accepted
      have same := core.result.Result.Ok.inj (ok_injective returned)
      cases same
      have advances := advance_value addition
      exact ⟨by omega, by omega⟩

private theorem value_parts_returned {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (parsed : parse.value input start depth limits mode = ok result) :
    ∃ parts, parse.value_parts input start depth limits mode = ok parts := by
  unfold parse.value at parsed
  obtain ⟨parts, read, _⟩ := (bind_returns _ _ _).mp parsed
  exact ⟨parts, read⟩

private theorem value_parts_row {input : Slice U8} {start depth : Usize} {scannedKind kind : Kind}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {span : Span}
    (accepted : (do
      let result ← parse.value_end input start scannedKind depth limits mode
      let branch ← core.result.Result.Insts.CoreOpsTry.branch result
      match branch with
      | .Continue ending => ok (core.result.Result.Ok (scannedKind, Span.mk start ending))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Kind × Span)
          (core.convert.FromSame fictionet_proto_json.Error) residual) = ok (.Ok (kind, span))) :
    kind = scannedKind ∧ span.start = start ∧
      parse.value_end input start kind depth limits mode = ok (.Ok span.end) := by
  obtain ⟨result, computed, returned⟩ := (bind_returns _ _ _).mp accepted
  cases result with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at returned
  | Ok last =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at returned
    have same := core.result.Result.Ok.inj (ok_injective returned)
    have kinds : scannedKind = kind := congrArg Prod.fst same
    have spans : Span.mk start last = span := congrArg Prod.snd same
    subst kind
    subst span
    exact ⟨rfl, rfl, computed⟩

private theorem value_parts_scanned {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {kind : Kind} {span : Span}
    (accepted : parse.value_parts input start depth limits mode = ok (.Ok (kind, span))) :
    span.start = start ∧ parse.value_end input start kind depth limits mode = ok (.Ok span.end) ∧
      start.val < span.end.val ∧ span.end.val ≤ input.length := by
  by_cases inside : start.val < input.length
  · unfold parse.value_parts at accepted
    obtain ⟨byte, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    split at accepted
    case' h_8 =>
      split at accepted
      case' isTrue => split at accepted
    all_goals try (solve | simp at accepted)
    all_goals
      obtain ⟨_, starts, scanned⟩ := value_parts_row accepted
      exact ⟨starts, scanned, value_end_progress inside scanned⟩
  · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
    obtain ⟨byte, read, ⟨⟩⟩ := ok_value (parser_byte_spec input start)
    simp only [List.getElem?_eq_none outside, Option.getD_none] at read
    unfold parse.value_parts at accepted
    rw [read, bind_ok] at accepted
    change ok (core.result.Result.Err fictionet_proto_json.Error.Syntax) =
      ok (core.result.Result.Ok (kind, span)) at accepted
    have impossible : (core.result.Result.Err fictionet_proto_json.Error.Syntax :
      core.result.Result (Kind × Span) fictionet_proto_json.Error) = .Ok (kind, span) :=
        ok_injective accepted
    cases impossible

private theorem value_scanned {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {node : Node} (accepted : parse.value input start depth limits mode = ok (.Ok node)) :
    node = { Node.EMPTY with kind := node.kind, span := ⟨start, node.span.end⟩ } ∧
      parse.value_end input start node.kind depth limits mode = ok (.Ok node.span.end) ∧
      start.val < node.span.end.val ∧ node.span.end.val ≤ input.length := by
  unfold parse.value at accepted
  obtain ⟨parts, read, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases parts with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok parts =>
    obtain ⟨kind, first, ending⟩ := parts
    obtain ⟨sameStart, scanned, bounds⟩ := value_parts_scanned read
    have startEq : first = start := sameStart
    subst first
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
    have same := core.result.Result.Ok.inj (ok_injective accepted)
    subst node
    exact ⟨rfl, scanned, bounds⟩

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
    node = { Node.EMPTY with kind := node.kind, span := ⟨start, node.span.end⟩ } ∧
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
  unfold parse.value_end at accepted
  obtain ⟨scanned, read, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases scanned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok number =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
    obtain ⟨spelling, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    cases mode <;> cases spelling <;>
      simp [parse.check_spelling,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    all_goals exact ⟨number, read, accepted⟩

/-- Entering a freshly read value, including a container, puts the cursor
immediately after the source bytes read for that value. -/
theorem enter_position {slot depth : Usize} {node : Node} {cursor : parse.Cursor}
    (entered : parse.enter slot node depth = ok cursor) :
    cursor.position = node.span.end := by
  simp only [parse.enter, parse.enter_parts] at entered
  cases kind : node.kind <;> simp only [kind] at entered
  all_goals
    first
    | exact (congrArg parse.Cursor.position (ok_injective entered)).symm
    | obtain ⟨_, _, returned⟩ := (bind_returns _ _ _).mp entered
      exact (congrArg parse.Cursor.position (ok_injective returned)).symm

end JsonProtoSpec.Runtime
