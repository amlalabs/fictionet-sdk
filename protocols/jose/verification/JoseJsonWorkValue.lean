module

public import JoseJsonWorkNumber
public import JoseJsonWorkPrefix

@[expose] public section

namespace JoseCodec.JsonChains

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec.Runtime

def literalText : Kind → Option (Slice U8)
  | .Null => some (Array.to_slice (Array.make 4#usize [110#u8, 117#u8, 108#u8, 108#u8]))
  | .False => some (Array.to_slice (Array.make 5#usize [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]))
  | .True => some (Array.to_slice (Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8]))
  | _ => none

/-- The translated value kind determines which nested scanner is used.
Container opens and immediate refusals have no inner loop work. -/
inductive ValueEndRounds (input : Slice U8) (start : Usize) (limits : Limits) (mode : Spelling) :
    Kind → core.result.Result Usize fictionet_proto_json.Error → Nat → Prop where
  | container (container : kind = .Object ∨ kind = .Array) :
      ValueEndRounds input start limits mode kind outcome 0
  | string (trace : ParserStringRounds input start limits mode outcome count) :
      ValueEndRounds input start limits mode .String outcome count
  | number (read : lex.scan_number input start = ok parsed)
      (trace : NumberRounds input start parsed count) :
      ValueEndRounds input start limits mode .Number outcome count
  | literal (text : literalText kind = some bytes)
      (trace : LiteralReadRounds input bytes start outcome count) :
      ValueEndRounds input start limits mode kind outcome count

theorem value_end_rounds (input : Slice U8) (start depth : Usize) (kind : Kind) (limits : Limits) (mode : Spelling)
    (inside : start.val < input.length) :
    WP.spec (parse.value_end input start kind depth limits mode) (fun outcome =>
      ∃ count, ValueEndRounds input start limits mode kind outcome count ∧
        count ≤ input.length - start.val + 754 ∧
        ∀ ending, outcome = .Ok ending → count ≤ ending.val - start.val + 754) := by
  have literalStart := Nat.le_of_lt inside
  have containerBudget (result : core.result.Result Usize fictionet_proto_json.Error) :
      0 ≤ input.length - start.val + 754 ∧ ∀ ending, result = .Ok ending → 0 ≤ ending.val - start.val + 754 :=
    ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  cases kind <;> simp only [parse.value_end]
  case Object | Array =>
    split
    · rw [WP.spec_ok]
      exact ⟨0, .container (by simp), containerBudget _⟩
    · apply WP.spec_bind (Usize.add_spec (by scalar_tac))
      intro ending _
      rw [WP.spec_ok]
      exact ⟨0, .container (by simp), containerBudget _⟩
  case String =>
    obtain ⟨outcome, count, read, trace, bound, consumed⟩ := parser_string_rounds input start limits mode
    rw [read, WP.spec_ok]
    exact ⟨count, .string trace, by omega, fun ending matching => by have := consumed ending matching; omega⟩
  case Number =>
    obtain ⟨number, read, count, trace, bound, consumed⟩ := ok_value (scan_number_work input start)
    rw [read, bind_ok]
    cases number with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨count, .number read trace, bound⟩
    | Ok number =>
      have localBound := consumed number rfl
      cases mode <;> cases actual : number.spelling <;>
        simp [lex.number_spelling, actual, parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      all_goals
        first
        | exact ⟨count, .number read trace, bound, localBound⟩
        | exact ⟨count, .number read trace, bound⟩
  case Null | False | True =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (literal_read_rounds input _ start literalStart)
    rintro outcome ⟨count, trace, bound⟩
    have small : count ≤ 6 := by
      first | change count ≤ 4 + 1 at bound | change count ≤ 5 + 1 at bound
      omega
    exact ⟨count, .literal rfl trace, by omega, fun _ _ => by omega⟩

def valueKind (byte : U8) : Option Kind :=
  match byte with
  | 123#uscalar => some .Object
  | 91#uscalar => some .Array
  | 34#uscalar => some .String
  | 110#uscalar => some .Null
  | 116#uscalar => some .True
  | 102#uscalar => some .False
  | 45#uscalar => some .Number
  | _ => if 48#u8 ≤ byte then if byte ≤ 57#u8 then some .Number else none else none

/-- Proof of the lexer invocation reached by the translated value dispatch. -/
inductive ValueRounds (input : Slice U8) (start depth : Usize) (limits : Limits) (mode : Spelling) :
    core.result.Result Node fictionet_proto_json.Error → Nat → Prop where
  | invalid (read : parse.byte input start = ok byte) (kind : valueKind byte = none) :
      ValueRounds input start depth limits mode (.Err .Syntax) 0
  | lexed (read : parse.byte input start = ok byte) (kind : valueKind byte = some token)
      (ending : parse.value_end input start token depth limits mode = ok outcome)
      (trace : ValueEndRounds input start limits mode token outcome count) :
      ValueRounds input start depth limits mode
        (match outcome with
         | .Err error => .Err error
         | .Ok endPos => .Ok { Node.EMPTY with kind := token, span := ⟨start, endPos⟩ }) count

/-- The node the translated value reader builds from the parts it reads. -/
def partsNode : core.result.Result (Kind × Span) fictionet_proto_json.Error →
    core.result.Result Node fictionet_proto_json.Error
  | .Err error => .Err error
  | .Ok (kind, span) => .Ok { Node.EMPTY with kind, span }

/-- The translated part reader dispatches on the first byte and runs the
selected lexer. Its rounds are those of the node built from its parts. -/
theorem value_parts_rounds (input : Slice U8) (start depth : Usize) (limits : Limits)
    (mode : Spelling) :
    WP.spec (parse.value_parts input start depth limits mode) (fun parts =>
      ∃ count, ValueRounds input start depth limits mode (partsNode parts) count ∧
      count ≤ input.length - start.val + 754 ∧
      ∀ node, partsNode parts = .Ok node → count ≤ node.span.end.val - start.val + 754) := by
  unfold parse.value_parts
  obtain ⟨byte, read, source⟩ := ok_value (parser_byte_spec input start)
  rw [read, bind_ok]
  by_cases inside : start.val < input.length
  · clear source
    have ends (kind : Kind) := value_end_rounds input start depth kind limits mode inside
    split
    case' h_8 =>
      split
      case' isTrue => split
    all_goals
      try (rw [WP.spec_ok]; exact ⟨0, .invalid read (by simp_all [valueKind]), by omega, by simp [partsNode]⟩)
    all_goals
      obtain ⟨outcome, evaluated, count, trace, bound, localBound⟩ := ok_value (ends _)
      rw [evaluated, bind_ok]
      cases outcome with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, partsNode]
        exact ⟨count, .lexed read (by simp_all [valueKind]) evaluated trace, bound⟩
      | Ok ending =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        refine ⟨count, .lexed read (by simp_all [valueKind]) evaluated trace, bound, ?_⟩
        intro node matching
        have same := core.result.Result.Ok.inj matching
        rw [← same]
        exact localBound ending rfl
  · have absent : input.val[start.val]? = none := List.getElem?_eq_none (Nat.le_of_not_gt inside)
    have zero : byte = 0#u8 := by simpa [absent] using source
    rw [zero] at read ⊢
    change WP.spec (ok (core.result.Result.Err (T := Kind × Span) fictionet_proto_json.Error.Syntax)) _
    rw [WP.spec_ok]
    exact ⟨0, .invalid read (by decide), by omega, by simp [partsNode]⟩

theorem value_rounds (input : Slice U8) (start depth : Usize) (limits : Limits) (mode : Spelling) :
    ∃ outcome count, parse.value input start depth limits mode = ok outcome ∧
      ValueRounds input start depth limits mode outcome count ∧
      count ≤ input.length - start.val + 754 ∧
      ∀ node, outcome = .Ok node → count ≤ node.span.end.val - start.val + 754 := by
  suffices verified : WP.spec (parse.value input start depth limits mode) (fun outcome =>
      ∃ count, ValueRounds input start depth limits mode outcome count ∧
      count ≤ input.length - start.val + 754 ∧
      ∀ node, outcome = .Ok node → count ≤ node.span.end.val - start.val + 754) by
    obtain ⟨outcome, eval, count, rest⟩ := ok_value verified
    exact ⟨outcome, count, eval, rest⟩
  unfold parse.value
  apply WP.spec_bind (value_parts_rounds input start depth limits mode)
  intro parts rounds
  cases parts with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    change WP.spec (Std.bind (ok error) (fun value => ok (core.result.Result.Err (T := Node) value))) _
    rw [bind_ok, WP.spec_ok]
    exact rounds
  | Ok parts =>
    obtain ⟨kind, span⟩ := parts
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact (WP.spec_ok _).mpr rounds

end JoseCodec.JsonChains
