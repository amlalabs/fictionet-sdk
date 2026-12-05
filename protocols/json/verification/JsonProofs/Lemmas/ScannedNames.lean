module

public import JsonProofs.Lemmas.NameComparison
public import JsonProofs.Lemmas.StringScan
public import FictionetProtoJson.Groups.parse_check_spelling

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private def codeCharacter (scalar : U32) (valid : InteroperableCode scalar) : Char :=
  ⟨UInt32.ofNatLT scalar.val (Char.isValidUInt32 scalar.val valid.1),
    Char.isValidChar_of_isValidCharNat scalar.val valid.1⟩

private theorem codeCharacter_toNat (scalar : U32) (valid : InteroperableCode scalar) :
    (codeCharacter scalar valid).toNat = scalar.val := by
  simp [codeCharacter, Char.toNat]

/-- Every successful quoted-body derivation provides exactly the Unicode
scalars used by the translated member-name comparator. -/
theorem StringBody.name_scalars (body : StringBody input start ending codes bytes spelling) :
    ∃ chars, NameScalars input start chars ∧ chars.map Char.toNat = codes.map (·.val) ∧
      ∀ c ∈ chars, Rfc.InteroperableScalar c := by
  induction body with
  | close quote _ => exact ⟨[], .close quote, rfl, by simp⟩
  | @scalar position byte next scalar spelling width ending codes bytes tailSpelling
      head unquoted read _ _ ih =>
    have checked := scalar_at_progress input position
    rw [read, WP.spec_ok] at checked
    have valid : InteroperableCode scalar := checked.2.1
    have decoded : lex.decode_scalar input position = ok (.Ok (next, scalar)) := by
      simp [lex.decode_scalar, read, core.result.Result.Insts.CoreOpsTry.branch]
    have code := codeCharacter_toNat scalar valid
    obtain ⟨tail, names, agreement, allowed⟩ := ih
    refine ⟨codeCharacter scalar valid :: tail, .more head unquoted decoded code.symm names,
      by simp [code, agreement], ?_⟩
    intro c member
    rcases List.mem_cons.mp member with rfl | inside
    · simpa [Rfc.InteroperableScalar, code] using valid.2
    · exact allowed c inside

/-- The translated scanner establishes the name-comparator precondition,
including for names spelled with escapes. -/
theorem scan_string_name
    (accepted : lex.scan_string input start limit = ok (.Ok (ending, spelling)))
    (advance : start + 1#usize = ok first) :
    ∃ chars, NameScalars input first chars ∧ ∀ c ∈ chars, Rfc.InteroperableScalar c := by
  obtain ⟨bodyStart, codes, bytes, _, opening, body, _⟩ :=
    (scan_string_iff input start ending limit spelling).mp accepted
  have same := Result.ok_injective (opening.symm.trans advance)
  subst bodyStart
  obtain ⟨chars, names, _, allowed⟩ := body.name_scalars
  exact ⟨chars, names, allowed⟩

/-- The decoded string budget also bounds the number of rounds that can
advance through the candidate's Unicode scalars during a name comparison. -/
theorem QuotedBody.name_budget (quoted : QuotedBody input start ending limit spelling) :
    ∃ first chars, start + 1#usize = ok first ∧ NameScalars input first chars ∧
      chars.length ≤ limit.val := by
  obtain ⟨first, codes, bytes, _, advance, body, fits⟩ := quoted
  obtain ⟨chars, names, agreement, _⟩ := body.name_scalars
  have sameLength : chars.length = codes.length := by
    simpa using congrArg List.length agreement
  exact ⟨first, chars, advance, names, sameLength ▸ body.scalar_count_le_bytes.trans fits⟩

/-- The string entry point used for canonical member names and values
accepts exactly the scanner's canonical quoted bodies. -/
theorem parse_canonical_string_iff (input : Slice U8) (start ending : Usize)
    (limits : fictionet_proto_json.Limits) :
    parse.string input start limits .Canonical = ok (.Ok ending) ↔
      QuotedBody input start ending limits.string_bytes_max .Canonical := by
  rw [← scan_string_iff]
  have total := scan_string_spec input start limits.string_bytes_max
  cases eval : lex.scan_string input start limits.string_bytes_max with
  | div => simp [eval] at total
  | vis _ _ => simp [eval] at total
  | ret outcome =>
    cases outcome with
    | Err _ =>
      simp [parse.string, eval, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok pair =>
      obtain ⟨next, spelling⟩ := pair
      cases spelling <;>
        simp [parse.string, eval, parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end JsonProtoSpec
