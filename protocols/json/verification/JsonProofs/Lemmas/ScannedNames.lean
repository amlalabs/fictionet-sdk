module

public import JsonProofs.Lemmas.NameComparison
public import JsonProofs.Lemmas.StringScan
public import JsonProofs.Effect.Parser.String

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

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
    obtain ⟨checked⟩ := checked
    have valid : InteroperableCode scalar := checked.interoperable
    have decoded := decode_scalar_of_scalar_at read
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
  obtain ⟨quoted⟩ := (scan_string_iff input start ending limit spelling).mp accepted
  have same := Result.ok_injective (quoted.advance.symm.trans advance)
  obtain ⟨chars, names, _, allowed⟩ := quoted.body.name_scalars
  exact ⟨chars, same ▸ names, allowed⟩

/-- Decoded scalar stream and length bound derived from a scanned quoted body. -/
structure NameBudget (input : Slice U8) (start limit : Usize) where
  first : Usize
  chars : List Char
  advance : start + 1#usize = ok first
  names : NameScalars input first chars
  bounded : chars.length ≤ limit.val

/-- The decoded string budget also bounds the number of rounds that can
advance through the candidate's Unicode scalars during a name comparison. -/
theorem QuotedBody.name_budget (quoted : QuotedBody input start ending limit spelling) :
    Nonempty (NameBudget input start limit) := by
  obtain ⟨chars, names, agreement, _⟩ := quoted.body.name_scalars
  have sameLength : chars.length = quoted.scalars.length := by
    simpa using congrArg List.length agreement
  exact ⟨{
    first := quoted.first
    chars := chars
    advance := quoted.advance
    names := names
    bounded := sameLength ▸ quoted.body.scalar_count_le_bytes.trans quoted.fits
  }⟩

/-- The string entry point used for canonical member names and values
accepts exactly the scanner's canonical quoted bodies. -/
theorem parse_canonical_string_iff (input : Slice U8) (start ending : Usize)
    (limits : fictionet_proto_json.Limits) :
    parse.string input start limits .Canonical = ok (.Ok ending) ↔
      Nonempty (QuotedBody input start ending limits.string_bytes_max .Canonical) := by
  rw [Runtime.parse_string_ok_iff]
  constructor
  · rintro ⟨actual, eval, isCanon⟩
    rw [isCanon rfl] at eval
    exact (scan_string_iff ..).mp eval
  · intro body
    exact ⟨.Canonical, (scan_string_iff ..).mpr body, fun _ => rfl⟩

end JsonProtoSpec
