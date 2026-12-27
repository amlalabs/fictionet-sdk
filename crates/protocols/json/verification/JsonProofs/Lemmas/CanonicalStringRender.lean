module

public import JsonProofs.Lemmas.StringChunks
public import JsonProofs.Lemmas.Render
import all JsonProofs.Lemmas.StringChunks
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProofs.Lemmas.Render
import Mathlib.Tactic.IntervalCases

public section

namespace JsonProtoSpec

private theorem read_escaped_scalar (scalar : Char)
    (suffix : readStringBody true fuel source = some (chars, rest)) :
    readStringBody true (fuel + 1) (escapeScalar scalar ++ source) = some (scalar :: chars, rest) := by
  change quoted true fuel source = _ at suffix
  change quoted true (fuel + 1) (escapeScalar scalar ++ source) = _
  by_cases quote : scalar = '"'
  · subst scalar
    simp [escapeScalar, quoted, shortEscape, suffix]
  by_cases slash : scalar = '\\'
  · subst scalar
    simp [escapeScalar, quoted, shortEscape, suffix]
  by_cases control : scalar.toNat < 32
  · interval_cases code : scalar.toNat
    all_goals
      have same := (Char.ofNat_toNat scalar).symm
      rw [code] at same
      rw [same]
      simp [escapeScalar, hexDigit, quoted, canonicalUnicodeEscape, lowerHex, shortEscape, decimalDigit, digitValue, suffix]
  · have plain : escapeScalar scalar = [scalar] := by
      unfold escapeScalar
      split
      all_goals first
        | omega
        | exact (quote (Char.toNat_inj.mp (by assumption))).elim
        | exact (slash (Char.toNat_inj.mp (by assumption))).elim
        | simp [control]
    rw [plain]
    change quoted true (fuel + 1) (scalar :: source) = _
    rw [quoted]
    split
    all_goals simp_all

private theorem read_rendered_string_body (scalars rest : List Char) (fuel : Nat)
    (enough : scalars.length < fuel) :
    readStringBody true fuel (scalars.flatMap escapeScalar ++ '"' :: rest) = some (scalars, rest) := by
  induction scalars generalizing fuel with
  | nil =>
    cases fuel
    · simp at enough
    · rfl
  | cons scalar tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      simp only [List.flatMap_cons, List.append_assoc]
      exact read_escaped_scalar scalar (ih fuel (by simpa using enough))

/-- Rendering produces a leading quote and a body accepted by the
independent canonical string lexer, preserving arbitrary trailing text. -/
theorem render_string_readable (scalars rest : List Char) :
    ∃ body, renderString scalars = '"' :: body ∧
      ∀ fuel, scalars.length < fuel →
        readStringBody true fuel (body ++ rest) = some (scalars, rest) := by
  refine ⟨_, rfl, ?_⟩
  intro fuel enough
  change readStringBody true fuel ((scalars.flatMap escapeScalar ++ ['"']) ++ rest) = _
  rw [List.append_assoc, List.singleton_append]
  exact read_rendered_string_body scalars rest fuel enough

end JsonProtoSpec
