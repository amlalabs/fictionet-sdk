module

public import JoseJsonWorkLexemes
public import JoseJsonProgress

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec.Runtime JoseJsonProgress

namespace JoseCodec.JsonChains

abbrev JsonResult (α : Type) := core.result.Result α fictionet_proto_json.Error

/-- The string wrapper charges the scanner and then checks its spelling. -/
inductive ParserStringRounds (input : Slice U8) (start : Usize) (limits : Limits) (mode : Spelling) :
    JsonResult Usize → Nat → Prop where
  | scanError (trace : QuotedRounds input start limits.string_bytes_max (.Err error) count) :
      ParserStringRounds input start limits mode (.Err error) count
  | accepted (trace : QuotedRounds input start limits.string_bytes_max (.Ok (ending, actual)) count)
      (checked : parse.check_spelling mode actual = ok (.Ok ())) :
      ParserStringRounds input start limits mode (.Ok ending) count
  | spellingError (trace : QuotedRounds input start limits.string_bytes_max (.Ok (ending, actual)) count)
      (checked : parse.check_spelling mode actual = ok (.Err error)) :
      ParserStringRounds input start limits mode (.Err error) count

theorem parser_string_rounds (input : Slice U8) (start : Usize) (limits : Limits) (mode : Spelling) :
    ∃ outcome count, parse.string input start limits mode = ok outcome ∧
      ParserStringRounds input start limits mode outcome count ∧ count ≤ input.length - start.val + 1 ∧
      ∀ ending, outcome = .Ok ending → start.val + count ≤ ending.val := by
  obtain ⟨outcome, scanned, count, trace, bounded, consumes⟩ :=
    ok_value (quoted_rounds input start limits.string_bytes_max)
  cases outcome with
  | Err error =>
    exact ⟨.Err error, count, by simp [parse.string, scanned, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], .scanError trace, bounded, by simp⟩
  | Ok result =>
    obtain ⟨ending, actual⟩ := result
    by_cases alternate : mode = .Canonical ∧ actual = .Alternate
    · have checked : parse.check_spelling mode actual = ok (.Err .NonCanonical) := by
        obtain ⟨rfl, rfl⟩ := alternate
        rfl
      exact ⟨.Err .NonCanonical, count, by simp [parse.string, scanned, checked,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        .spellingError trace checked, bounded, by simp⟩
    · have checked : parse.check_spelling mode actual = ok (.Ok ()) := by
        cases mode <;> cases actual <;> first | rfl | simp at alternate
      refine ⟨.Ok ending, count, by simp [parse.string, scanned, checked,
        core.result.Result.Insts.CoreOpsTry.branch], .accepted trace checked, bounded, ?_⟩
      rintro _ ⟨⟩
      exact consumes ending actual rfl

def prefixedValue (position ending : Usize) : JsonResult Usize → JsonResult (Usize × Span)
  | .Ok start => .Ok (start, ⟨position, ending⟩)
  | .Err error => .Err error

/-- Exactly the variable-length operations executed while reading the
prefix of a child value. An object member can stop before either of its
whitespace scans. -/
inductive PrefixRounds (input : Slice U8) (parent : Node) (position : Usize)
    (limits : Limits) (mode : Spelling) : JsonResult (Usize × Span) → Nat → Prop where
  | nonObject (kind : parent.kind ≠ .Object) :
      PrefixRounds input parent position limits mode (.Ok (position, parse.NO_NAME)) 0
  | full (kind : parent.kind = .Object) (capacity : parent.members = limits.object_members_max) :
      PrefixRounds input parent position limits mode (.Err .MemberLimit) 0
  | nameError (kind : parent.kind = .Object) (room : parent.members ≠ limits.object_members_max)
      (scanned : ParserStringRounds input position limits mode (.Err error) nameChecks) :
      PrefixRounds input parent position limits mode (.Err error) nameChecks
  | beforeColonError (kind : parent.kind = .Object) (room : parent.members ≠ limits.object_members_max)
      (scanned : ParserStringRounds input position limits mode (.Ok ending) nameChecks)
      (before : WhitespaceChecks input mode ending (.Err error) beforeChecks) :
      PrefixRounds input parent position limits mode (.Err error) (nameChecks + beforeChecks)
  | missingColon (kind : parent.kind = .Object) (room : parent.members ≠ limits.object_members_max)
      (scanned : ParserStringRounds input position limits mode (.Ok ending) nameChecks)
      (before : WhitespaceChecks input mode ending (.Ok separator) beforeChecks)
      (read : parse.byte input separator = ok token) (different : token ≠ 58#u8) :
      PrefixRounds input parent position limits mode (.Err .Syntax) (nameChecks + beforeChecks)
  | afterColon (kind : parent.kind = .Object) (room : parent.members ≠ limits.object_members_max)
      (scanned : ParserStringRounds input position limits mode (.Ok ending) nameChecks)
      (before : WhitespaceChecks input mode ending (.Ok separator) beforeChecks)
      (read : parse.byte input separator = ok 58#u8) (advanced : separator + 1#usize = ok next)
      (after : WhitespaceChecks input mode next result afterChecks) :
      PrefixRounds input parent position limits mode (prefixedValue position ending result)
        (nameChecks + beforeChecks + afterChecks)

/-- The actual named prefix costs at most one round per consumed byte
plus the two stopping checks, including a prefix that refuses. -/
theorem prefix_rounds (input : Slice U8) (parent : Node) (position : Usize)
    (limits : Limits) (mode : Spelling) :
    ∃ outcome count, parse.child_prefix input parent position limits mode = ok outcome ∧
      PrefixRounds input parent position limits mode outcome count ∧
      count ≤ input.length - position.val + 2 ∧
      ∀ start span, outcome = .Ok (start, span) → count ≤ start.val - position.val + 2 := by
  by_cases kind : parent.kind = .Object
  swap
  · refine ⟨.Ok (position, parse.NO_NAME), 0, ?_, .nonObject kind, by omega, by simp⟩
    cases tag : parent.kind <;> simp_all [parse.child_prefix]
  by_cases full : parent.members = limits.object_members_max
  · exact ⟨.Err .MemberLimit, 0, by simp [parse.child_prefix, kind, full], .full kind full,
      by omega, by simp⟩
  obtain ⟨nameResult, nameChecks, nameRead, nameTrace, nameBound, nameConsumed⟩ :=
    parser_string_rounds input position limits mode
  cases nameResult with
  | Err error =>
    exact ⟨.Err error, nameChecks, by simp [parse.child_prefix, kind, full, nameRead,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
      .nameError kind full nameTrace, by omega, by simp⟩
  | Ok ending =>
    have consumed := nameConsumed ending rfl
    have nameProgress := string_progress nameRead
    have endFits : ending.val ≤ input.length := nameProgress.2.1
    obtain ⟨before, beforeChecks, beforeRun, beforeTrace, beforeBound, beforeCount⟩ :=
      skip_loop_work input mode ending
    have beforeRead : parse.skip input ending mode = ok before := by simpa [parse.skip] using beforeRun
    cases before with
    | Err error =>
      exact ⟨.Err error, nameChecks + beforeChecks, by simp [parse.child_prefix, kind, full, nameRead,
        beforeRead, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        .beforeColonError kind full nameTrace beforeTrace, by omega, by simp⟩
    | Ok separator =>
      have between := skip_progress endFits beforeRead
      change beforeChecks = separator.val - ending.val + 1 at beforeCount
      obtain ⟨token, read, _⟩ := ok_value (parser_byte_spec input separator)
      by_cases atColon : token = 58#u8
      swap
      · have missing : token.val ≠ 58 := fun equal => atColon (UScalar.eq_of_val_eq equal)
        exact ⟨.Err .Syntax, nameChecks + beforeChecks, by simp [parse.child_prefix, kind, full, nameRead,
          beforeRead, read, missing, core.result.Result.Insts.CoreOpsTry.branch],
          .missingColon kind full nameTrace beforeTrace read atColon, by omega, by simp⟩
      rw [atColon] at read
      have inside := byte_in_bounds read (by decide)
      obtain ⟨next, advanced, nextVal⟩ := ok_value
        (Usize.add_spec (x := separator) (y := 1#usize) (by scalar_tac))
      change next.val = separator.val + 1 at nextVal
      obtain ⟨after, afterChecks, afterRun, afterTrace, afterBound, afterCount⟩ := skip_loop_work input mode next
      have afterRead : parse.skip input next mode = ok after := by simpa [parse.skip] using afterRun
      have trace := PrefixRounds.afterColon kind full nameTrace beforeTrace read advanced afterTrace
      have maxCost : nameChecks + beforeChecks + afterChecks ≤ input.length - position.val + 2 := by omega
      cases after with
      | Err error =>
        exact ⟨.Err error, _, by simp [parse.child_prefix, kind, full, nameRead, beforeRead, read, advanced,
          afterRead, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], trace, maxCost, by simp⟩
      | Ok start =>
        have ordered := (skip_progress (show next.val ≤ input.length by omega) afterRead).1
        change afterChecks = start.val - next.val + 1 at afterCount
        refine ⟨.Ok (start, ⟨position, ending⟩), _, by simp [parse.child_prefix, kind, full, nameRead,
          beforeRead, read, advanced, afterRead, core.result.Result.Insts.CoreOpsTry.branch], trace, maxCost, ?_⟩
        rintro _ _ ⟨⟩
        omega

end JoseCodec.JsonChains
