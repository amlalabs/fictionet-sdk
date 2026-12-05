module

public import JsonProofs.Lemmas.EscapeProgress
public import JsonProofs.Lemmas.StringPlainRun

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec

private abbrev StringResult :=
  Result (core.result.Result (Usize × Spelling) fictionet_proto_json.Error)

private abbrev ScanContinuation := Usize → Usize → Spelling → StringResult

/-- A closing quote or a scalar step followed by the next scan iteration. -/
private def stringStep (input : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) (recur : ScanContinuation) : StringResult := do
  let head ← lex.byte input position
  let headFlow ← core.result.Result.Insts.CoreOpsTry.branch head
  match headFlow with
  | .Continue value =>
    if value = 34#u8 then
      let ending ← position + 1#usize
      ok (.Ok (ending, spelling))
    else
      let read ← lex.scalar_at input position
      let scalarFlow ← core.result.Result.Insts.CoreOpsTry.branch read
      match scalarFlow with
      | .Continue triple =>
        let (ending, scalar, found) := triple
        let width ← lex.utf8_width scalar
        let count ← decoded + width
        if count > limit then
          ok (.Err Error.StringLimit)
        else
          let alternate ← match found with
            | .Canonical => ok false
            | .Alternate => ok true
          if alternate then recur ending count .Alternate
          else recur ending count spelling
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Usize × Spelling) (core.convert.FromSame fictionet_proto_json.Error) residual
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Usize × Spelling) (core.convert.FromSame fictionet_proto_json.Error) residual

private theorem reference_step (input : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) :
    lex.scan_string_reference_body_loop input position limit decoded spelling =
      stringStep input position limit decoded spelling
        (fun endPos count found => lex.scan_string_reference_body_loop input endPos limit count found) := by
  rw [lex.scan_string_reference_body_loop]
  rfl

private theorem fast_step (input : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) :
    lex.scan_string_loop input limit position decoded spelling =
      Std.bind (lex.scan_plain_run input position limit decoded) (fun outcome =>
        match outcome with
        | .Err err => ok (.Err err)
        | .Ok (next, count) => stringStep input next limit count spelling
            (fun endPos newCount found => lex.scan_string_loop input limit endPos newCount found)) := by
  rw [lex.scan_string_loop]
  apply congrArg (Std.bind (lex.scan_plain_run input position limit decoded))
  funext outcome
  cases outcome with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok pair =>
    rcases pair with ⟨next, count⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rfl

private theorem result_from_spec {m : Result α} {p : α → Prop} (verified : WP.spec m p) :
    ∃ found, m = ok found ∧ p found := by
  cases m with
  | ret found => exact ⟨found, rfl, (WP.spec_ok found).mp verified⟩
  | vis _ _ => simp at verified
  | div => simp at verified

private theorem stringStep_congr (input : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) (left right : ScanContinuation)
    (same : ∀ (next count : Usize) (found : Spelling),
      position.val < next.val → next.val ≤ input.length → left next count found = right next count found) :
    stringStep input position limit decoded spelling left =
      stringStep input position limit decoded spelling right := by
  unfold stringStep
  by_cases inside : position.val < input.length
  · rw [lexerByteInBounds input position inside]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases quote : input.val[position.val] = 34#u8
    · simp only [quote, ↓reduceIte]
    · simp only [quote, ↓reduceIte]
      obtain ⟨outcome, eval, progress⟩ := result_from_spec (scalar_at_progress input position)
      rw [eval]
      cases outcome with
      | Err err =>
        simp only [bind_ok]
      | Ok triple =>
        rcases triple with ⟨next, scalar, found⟩
        obtain ⟨nextWithin, _, width, measured, positive, consumed⟩ := progress
        have advances : position.val < next.val := by omega
        simp only [bind_ok]
        dsimp only [uncurry]
        simp only [measured, bind_ok]
        apply congrArg (Std.bind (decoded + width))
        funext count
        by_cases over : count > limit
        · simp [over]
        · cases found
          · simpa [over] using same next count spelling advances nextWithin
          · simpa [over] using same next count .Alternate advances nextWithin
  · rw [lexerByteOutOfBounds input position (Nat.le_of_not_gt inside)]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

private theorem bind_eq_on_returned {m : Result α} {left right : α → Result β}
    (same : ∀ x, m = ok x → left x = right x) : Std.bind m left = Std.bind m right := by
  cases evaluated : m with
  | ret x => simpa only [bind_ok] using same x evaluated
  | div => simp only [bind_div]
  | vis effect next =>
    simp only [bind_vis]
    apply congrArg (Result.vis effect)
    funext answer
    cases effect
    exact PEmpty.elim answer

/-- The translated plain-byte fast path agrees with the old scalar scan on
the exact result, including spelling and the first error reported. -/
theorem scan_string_loop_eq_reference (input : Slice U8) (limit position decoded : Usize)
    (spelling : Spelling) :
    lex.scan_string_loop input limit position decoded spelling =
      lex.scan_string_reference_body_loop input position limit decoded spelling := by
  induction rank : input.length - position.val using Nat.strong_induction_on
      generalizing position decoded spelling with
  | h remaining ih =>
    rw [fast_step, ← scan_plain_run_reference input position limit decoded spelling]
    apply bind_eq_on_returned
    intro outcome evaluated
    cases outcome with
    | Err err => rfl
    | Ok pair =>
      rcases pair with ⟨endRun, count⟩
      have prefixRun := scan_plain_run_prefix input position limit decoded endRun count evaluated
      change stringStep input endRun limit count spelling _ =
        lex.scan_string_reference_body_loop input endRun limit count spelling
      rw [reference_step]
      apply stringStep_congr
      intro next nextCount found advance within
      have later : position.val ≤ endRun.val := prefixRun.advances
      exact ih _ (by omega) next nextCount found rfl

end JsonProtoSpec
