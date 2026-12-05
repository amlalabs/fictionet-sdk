module

public import JsonProofs.Lemmas.NumberBridge
public import JsonProofs.Lemmas.ParserProgress

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The translated number scan always returns a parsed number or its Rust
error. Its checked additions and exponent accumulation stay in range. -/
theorem scan_number_total (input : Slice U8) (start : Usize) :
    WP.spec (lex.scan_number input start) (fun _ => True) := by
  unfold lex.scan_number
  by_cases inside : start.val < input.length
  · rw [lexerByteInBounds input start inside]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    all_goals
      simp only [bind_ok, lift, core.convert.num.FromUsizeBool.from]
      apply WP.spec_bind (Usize.add_spec (by scalar_tac))
      intro integer _
      apply WP.spec_bind (scan_mantissa_spec input integer)
      intro result checked
      cases result with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok mantissa =>
        simp only [bind_ok]
        apply WP.spec_bind (scan_exponent_spec input mantissa.end checked.progress.2.2)
        intro result exponent
        cases result with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok exp =>
          simp only [bind_ok]
          split
          · apply WP.spec_bind (Usize.add_spec (by scalar_tac))
            intro ending _
            split <;> simp
          · rename_i nonzero
            obtain ⟨digits, _, finished⟩ := finish_nonzero_interoperable checked exponent nonzero
            exact WP.spec_mono finished (fun _ _ => trivial)
  · rw [lexerByteOutOfBounds input start (Nat.le_of_not_gt inside)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem string_total (input : Slice U8) (position : Usize) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : WP.spec (parse.string input position limits mode) (fun _ => True) := by
  unfold parse.string
  apply WP.spec_bind (scan_string_spec input position limits.string_bytes_max)
  intro result _
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok pair =>
    obtain ⟨ending, actual⟩ := pair
    cases mode <;> cases actual <;>
      simp [parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem value_end_total (input : Slice U8) (start depth : Usize) (kind : Kind)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (inside : start.val < input.length) :
    WP.spec (parse.value_end input start kind depth limits mode) (fun _ => True) := by
  have literalStart : start.val ≤ input.length := Nat.le_of_lt inside
  cases kind <;> simp only [parse.value_end]
  case Object | Array =>
    split
    · simp
    · apply WP.spec_bind (Usize.add_spec (by scalar_tac))
      intro ending _
      simp
  case String => exact string_total input start limits mode
  case Number =>
    apply WP.spec_bind (scan_number_total input start)
    intro result _
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok number =>
      cases mode <;> cases actual : number.spelling <;>
        simp [lex.number_spelling, actual, parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  case Null | False | True =>
    simp only [lift, bind_ok]
    exact WP.spec_mono (literal_spec _ _ _ literalStart) (fun _ _ => trivial)

/-- Reading the fields for a value at any offset returns a typed result. -/
theorem value_parts_total (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    WP.spec (parse.value_parts input start depth limits mode) (fun _ => True) := by
  unfold parse.value_parts
  apply WP.spec_bind (parser_byte_spec input start)
  intro byte read
  by_cases inside : start.val < input.length
  · have ends := value_end_total input start depth (limits := limits) (mode := mode) (inside := inside)
    split
    case' h_8 =>
      split
      case' isTrue => split
    all_goals try (solve | simp)
    all_goals
      apply WP.spec_bind (ends _)
      intro result _
      cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have absent : input.val[start.val]? = none := List.getElem?_eq_none (Nat.le_of_not_gt inside)
    rw [absent, Option.getD_none] at read
    subst byte
    change WP.spec (ok (core.result.Result.Err fictionet_proto_json.Error.Syntax :
      core.result.Result (Kind × Span) fictionet_proto_json.Error)) (fun _ => True)
    simp

/-- Reading a value from any byte offset yields a node or an explicit Rust
error. A start at or past the end returns syntax refusal. -/
theorem value_total (input : Slice U8) (start depth : Usize) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : WP.spec (parse.value input start depth limits mode) (fun _ => True) := by
  unfold parse.value
  apply WP.spec_bind (value_parts_total input start depth limits mode)
  intro result _
  cases result with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok parts =>
    obtain ⟨kind, span⟩ := parts
    simp [core.result.Result.Insts.CoreOpsTry.branch]

/-- Reading a member prefix finishes with a name and colon, a direct array
position, or a Rust error. -/
theorem child_prefix_total (input : Slice U8) (parent : Node) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    WP.spec (parse.child_prefix input parent position limits mode) (fun _ => True) := by
  unfold parse.child_prefix
  cases parent.kind <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  case Object =>
    split
    · simp
    · obtain ⟨quoted, quotedRead, _⟩ := ok_value (string_total input position limits mode)
      rw [quotedRead, bind_ok]
      cases quoted with
      | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok ending =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨whitespace, skipped, _⟩ := ok_value (skip_spec input ending mode)
        rw [skipped, bind_ok]
        cases whitespace with
        | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok separator =>
          simp only [bind_ok]
          obtain ⟨token, read, _⟩ := ok_value (parser_byte_spec input separator)
          rw [read, bind_ok]
          by_cases atColon : token = 58#u8
          · rw [atColon]
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have inside := byte_in_bounds (atColon ▸ read) (by decide)
            apply WP.spec_bind (Usize.add_spec (x := separator) (y := 1#usize) (by scalar_tac))
            intro next _
            apply WP.spec_bind (skip_spec input next mode)
            intro result _
            cases result <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          · simp [bne_iff_ne.mpr atColon]
  all_goals simp

end JsonProtoSpec.Runtime
