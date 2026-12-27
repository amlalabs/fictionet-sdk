module

public import FictionetProtoJson.Groups.parse_check_spelling
public import JsonProofs.Effect.Lex.StringScan
public import JsonProofs.Record.Common
public import FictionetProtoJson.Groups.parse_string
import all FictionetProtoJson.Groups.parse_check_spelling
import all FictionetProtoJson.Groups.parse_string

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- `parse.check_spelling` accepts any spelling in alternate mode and requires
canonical spelling in canonical mode. -/
theorem check_spelling_eq (required actual : Spelling) :
    parse.check_spelling required actual =
      match required, actual with
      | .Canonical, .Alternate => ok (.Err .NonCanonical)
      | _, _ => ok (.Ok ()) := by
  cases required <;> cases actual <;> rfl

/-- `parse.string` is total for every input, position, limits, and spelling mode. -/
theorem parse_string_total (input : Slice U8) (start : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    WP.spec (parse.string input start limits mode) (fun _ => True) := by
  unfold parse.string
  apply WP.spec_bind (scan_string_spec input start limits.string_bytes_max)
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

/-- Exact acceptance characterization of `parse.string` in terms of `lex.scan_string`. -/
theorem parse_string_ok_iff (input : Slice U8) (start ending : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.string input start limits mode = ok (.Ok ending) ↔
      ∃ actual, lex.scan_string input start limits.string_bytes_max = ok (.Ok (ending, actual)) ∧
        (mode = .Canonical → actual = .Canonical) := by
  have total := scan_string_spec input start limits.string_bytes_max
  cases evaluated : lex.scan_string input start limits.string_bytes_max with
  | div => simp [evaluated] at total
  | vis _ _ => simp [evaluated] at total
  | ret outcome =>
    cases outcome with
    | Err error =>
      simp [parse.string, evaluated, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok pair =>
      obtain ⟨next, actual⟩ := pair
      cases mode <;> cases actual <;>
        simp [parse.string, evaluated, parse.check_spelling,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, eq_comm]

end JsonProtoSpec.Runtime
