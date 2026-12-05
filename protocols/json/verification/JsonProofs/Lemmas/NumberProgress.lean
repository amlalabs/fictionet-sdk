module

public import JsonProofs.Lemmas.NumberExponent
public import JsonProofs.Lemmas.ParserBounds

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

private theorem nonzero_end {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exponent : lex.Exp} {sign : lex.Sign} {number : lex.Number}
    (accepted : lex.finish_nonzero source integer mantissa exponent sign = ok (.Ok number)) :
    number.end = exponent.end := by
  unfold lex.finish_nonzero at accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨range, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases range with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    split at accepted <;>
      exact (congrArg lex.Number.end (core.result.Result.Ok.inj (ok_injective accepted))).symm

/-- Every successfully translated number consumes at least one byte and ends
inside the source. The bound includes a signed exponent and the zero case. -/
theorem scan_number_progress {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) :
    start.val < number.end.val ∧ number.end.val ≤ source.length := by
  unfold lex.scan_number at accepted
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside] at accepted
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨offset, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨integer, integerRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    have arithmetic := UScalar.add_equiv start offset
    rw [integerRead] at arithmetic
    have offsetEq : integer.val = start.val + offset.val := arithmetic.2.1
    have integerProgress : start.val ≤ integer.val := by omega
    obtain ⟨whole, mantissaRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    cases whole with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok mantissa =>
      simp only [bind_ok] at accepted
      have scannedMantissa := scan_mantissa_spec source integer
      rw [mantissaRead, WP.spec_ok] at scannedMantissa
      obtain ⟨nonempty, point, within⟩ := scannedMantissa.progress
      obtain ⟨option, exponentRead, accepted⟩ := (bind_returns _ _ _).mp accepted
      cases option with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok exponent =>
        simp only [bind_ok] at accepted
        have scannedExponent := scan_exponent_spec source mantissa.end within
        rw [exponentRead, WP.spec_ok] at scannedExponent
        obtain ⟨endAfter, endWithin⟩ := scannedExponent.end_bound within
        have ending : number.end = exponent.end := by
          split at accepted
          · obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
            split at accepted <;>
              exact (congrArg lex.Number.end (core.result.Result.Ok.inj (ok_injective accepted))).symm
          · exact nonzero_end accepted
        rw [ending]
        exact ⟨by omega, endWithin⟩
  · rw [lexerByteOutOfBounds source start (Nat.le_of_not_gt inside)] at accepted
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted

end JsonProtoSpec
