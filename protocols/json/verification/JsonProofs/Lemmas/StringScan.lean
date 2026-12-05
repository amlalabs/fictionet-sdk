module

public import JsonProofs.Lemmas.StringScanFast

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

def combineSpelling (earlier later : Spelling) : Spelling :=
  match later with
  | .Canonical => earlier
  | .Alternate => .Alternate

/-- The scanner consumes a closing quote, or one decoded scalar followed by
the remaining characters. The indices record byte positions, the decoded
UTF-8 size, and the spelling of the full body up to the closing quote. -/
inductive StringBody (input : Slice U8) : Usize → Usize → List U32 → Nat → Spelling → Prop where
  | close (quote : lex.byte input position = ok (.Ok 34#u8))
      (advance : position + 1#usize = ok ending) :
      StringBody input position ending [] 0 .Canonical
  | scalar (head : lex.byte input position = ok (.Ok byte)) (unquoted : byte ≠ 34#u8)
      (read : lex.scalar_at input position = ok (.Ok (next, scalar, spelling)))
      (width : lex.utf8_width scalar = ok size)
      (tail : StringBody input next ending scalars bytes spellingTail) :
      StringBody input position ending (scalar :: scalars) (size.val + bytes)
        (combineSpelling spelling spellingTail)

/-- The same input position has only one complete scalar sequence, end
position, decoded size and spelling in the scanner's body relation. -/
theorem StringBody.unique (left : StringBody input start ending scalars bytes spelling)
    (right : StringBody input start otherEnd otherScalars otherBytes otherSpelling) :
    ending = otherEnd ∧ scalars = otherScalars ∧ bytes = otherBytes ∧ spelling = otherSpelling := by
  induction left generalizing otherEnd otherScalars otherBytes otherSpelling with
  | close quote advance =>
    cases right with
    | close _ otherAdvance => simp_all
    | scalar head unquoted _ _ _ => simp_all
  | scalar head unquoted read width _ ih =>
    cases right with
    | close quote _ => simp_all
    | scalar _ _ otherRead otherWidth tail =>
      have pair := core.result.Result.Ok.inj (Result.ok_injective (read.symm.trans otherRead))
      have sameNext := congrArg Prod.fst pair
      have sameScalar := congrArg (fun item => item.2.1) pair
      have sameSpelling := congrArg (fun item => item.2.2) pair
      subst_vars
      have sameWidth := Result.ok_injective (width.symm.trans otherWidth)
      subst_vars
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih tail
      simp

private theorem combine_assoc (earlier current later : Spelling) :
    combineSpelling (combineSpelling earlier current) later =
      combineSpelling earlier (combineSpelling current later) := by
  cases later <;> rfl

private theorem add_exact {left right : Usize} (room : left.val + right.val ≤ Usize.max) :
    ∃ sum, left + right = ok sum ∧ sum.val = left.val + right.val := by
  have checked := Usize.add_spec (x := left) (y := right) room
  cases h : left + right with
  | ret sum => exact ⟨sum, rfl, (WP.spec_ok sum).mp (h ▸ checked)⟩
  | vis _ _ => simp [h] at checked
  | div => simp [h] at checked

/-- Every finite body within the decoded-byte budget is scanned successfully.
The result combines the incoming spelling with the spelling of the body. -/
theorem scan_string_loop_complete
    (body : StringBody input start ending scalars bytes bodySpelling)
    (room : decoded.val + bytes ≤ limit.val) :
    lex.scan_string_loop input limit start decoded prior =
      ok (.Ok (ending, combineSpelling prior bodySpelling)) := by
  rw [scan_string_loop_eq_reference]
  induction body generalizing decoded prior with
  | close quote advance =>
    rw [lex.scan_string_reference_body_loop]
    simp [quote, advance, core.result.Result.Insts.CoreOpsTry.branch, combineSpelling]
  | @scalar position byte next scalar spelling size ending scalars bytes spellingTail
      head unquoted read width tail ih =>
    have maximum : limit.val ≤ Usize.max := by scalar_tac
    obtain ⟨sum, add, sumVal⟩ := add_exact (left := decoded) (right := size) (by omega)
    have fits : sum ≤ limit := (UScalar.le_equiv _ _).mpr (by omega)
    have restFits : sum.val + bytes ≤ limit.val := by omega
    rw [lex.scan_string_reference_body_loop]
    simp only [head, read, unquoted, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte]
    dsimp only [uncurry]
    rw [width, bind_ok, add, bind_ok, ite_eq_right (not_lt_of_ge fits), ← combine_assoc]
    cases spelling
    · simpa [combineSpelling] using ih (decoded := sum) (prior := prior) restFits
    · simpa [combineSpelling] using ih (decoded := sum) (prior := .Alternate) restFits

private theorem add_one (input : Slice U8) (position : Usize)
    (inside : position.val < input.length) :
    ∃ next, position + 1#usize = ok next ∧ next.val = position.val + 1 := by
  have bound := input.length_ineq
  apply add_exact
  scalar_tac

private theorem ret_of_spec {m : Result α} {p : α → Prop} (verified : WP.spec m p) :
    ∃ found, m = ok found ∧ p found := by
  cases m with
  | ret found => exact ⟨found, rfl, (WP.spec_ok found).mp verified⟩
  | vis _ _ => simp at verified
  | div => simp at verified

/-- The translated scan loop terminates. A successful scan has a complete
derivation, fits the decoded-byte budget, and stays within the input. -/
theorem scan_string_loop_spec (input : Slice U8) (limit start decoded : Usize) (prior : Spelling)
    (decodedFits : decoded.val ≤ limit.val) (decodedConsumed : decoded.val ≤ start.val) :
    WP.spec (lex.scan_string_loop input limit start decoded prior) (fun result =>
      match result with
      | .Err _ => True
      | .Ok (ending, foundSpelling) =>
        start.val < ending.val ∧ ending.val ≤ input.length ∧
          ∃ scalars size bodySpelling, StringBody input start ending scalars size bodySpelling ∧
            decoded.val + size ≤ limit.val ∧ foundSpelling = combineSpelling prior bodySpelling) := by
  rw [scan_string_loop_eq_reference]
  induction rank : input.length - start.val using Nat.strong_induction_on generalizing start decoded prior with
  | h remaining ih =>
    rw [lex.scan_string_reference_body_loop]
    by_cases inside : start.val < input.length
    · have head := lexerByteInBounds input start inside
      by_cases quote : input.val[start.val] = 34#u8
      · obtain ⟨next, add, nextVal⟩ := add_one input start inside
        simp only [head, quote, add, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          ↓reduceIte, WP.spec_ok]
        exact ⟨by omega, by omega, [], 0, .Canonical, .close (quote ▸ head) add,
          by omega, rfl⟩
      · obtain ⟨outcome, eval, checked⟩ := ret_of_spec (scalar_at_progress input start)
        rw [head]
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, quote, ↓reduceIte, eval]
        cases outcome with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok read =>
          obtain ⟨next, scalar, spelling⟩ := read
          obtain ⟨nextWithin, _, width, widthEval, positive, consumed⟩ := checked
          have bound : input.length ≤ Usize.max := input.length_ineq
          obtain ⟨sum, add, sumVal⟩ := add_exact (left := decoded) (right := width) (by omega)
          simp only [bind_ok]
          dsimp only [uncurry]
          rw [widthEval, bind_ok, add, bind_ok]
          by_cases fits : sum ≤ limit
          · simp only [not_lt_of_ge fits, ↓reduceIte]
            have smaller : input.length - next.val < remaining := by omega
            have sumFits : sum.val ≤ limit.val := (UScalar.le_equiv _ _).mp fits
            have sumConsumed : sum.val ≤ next.val := by omega
            have recur := ih _ smaller next sum (combineSpelling prior spelling)
              sumFits sumConsumed rfl
            have sameCall : ∀ (p : core.result.Result (Usize × Spelling) fictionet_proto_json.Error → Prop),
                WP.spec (lex.scan_string_reference_body_loop input next limit sum
                  (combineSpelling prior spelling)) p →
                WP.spec (Std.bind (match spelling with
                  | .Canonical => ok false
                  | .Alternate => ok true) (fun alternate =>
                    if alternate then lex.scan_string_reference_body_loop input next limit sum .Alternate
                    else lex.scan_string_reference_body_loop input next limit sum prior)) p := by
              intro p h
              cases spelling <;> simpa [combineSpelling] using h
            apply sameCall
            apply WP.spec_mono recur
            intro result valid
            cases result with
            | Err _ => trivial
            | Ok pair =>
              obtain ⟨ending, found⟩ := pair
              obtain ⟨advanced, within, scalars, size, tailSpelling, body, budget, spell⟩ := valid
              exact ⟨by omega, within, scalar :: scalars, width.val + size, _,
                .scalar head quote eval widthEval body, by omega, spell.trans (combine_assoc ..)⟩
          · simp [lt_of_not_ge fits]
    · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
      rw [lexerByteOutOfBounds input start outside]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A complete quoted token with its decoded-byte limit and wire spelling. -/
def QuotedBody (input : Slice U8) (start ending limit : Usize) (spelling : Spelling) : Prop :=
  ∃ first scalars size, lex.byte input start = ok (.Ok 34#u8) ∧
    start + 1#usize = ok first ∧ StringBody input first ending scalars size spelling ∧ size ≤ limit.val

/-- The translated scanner terminates on every input and reaches a complete
quoted token on success. -/
theorem scan_string_spec (input : Slice U8) (start limit : Usize) :
    WP.spec (lex.scan_string input start limit) (fun result =>
      match result with
      | .Err _ => True
      | .Ok (ending, spelling) => start.val < ending.val ∧ ending.val ≤ input.length ∧
          QuotedBody input start ending limit spelling) := by
  unfold lex.scan_string
  by_cases inside : start.val < input.length
  · have head := lexerByteInBounds input start inside
    rw [head]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases quote : input.val[start.val] = 34#u8
    · obtain ⟨first, advance, firstVal⟩ := add_one input start inside
      simp only [quote, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, advance, bind_ok]
      apply WP.spec_mono (scan_string_loop_spec input limit first 0#usize .Canonical
        (by scalar_tac) (by scalar_tac))
      intro result checked
      cases result with
      | Err _ => trivial
      | Ok pair =>
        obtain ⟨ending, spelling⟩ := pair
        obtain ⟨advanced, within, scalars, size, spellingBody, body, fits, agreement⟩ := checked
        have sameSpelling : spelling = spellingBody := by cases spellingBody <;> exact agreement
        have zero : (0#usize).val = 0 := rfl
        rw [sameSpelling]
        exact ⟨by omega, within, first, scalars, size, quote ▸ head, advance, body, by omega⟩
    · simp [quote]
  · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
    rw [lexerByteOutOfBounds input start outside]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A translated scan succeeds with the supplied end and spelling exactly
when there is a complete quoted derivation within the decoded-byte limit. -/
theorem scan_string_iff (input : Slice U8) (start ending limit : Usize) (spelling : Spelling) :
    lex.scan_string input start limit = ok (.Ok (ending, spelling)) ↔
      QuotedBody input start ending limit spelling := by
  constructor
  · intro evaluated
    have checked := scan_string_spec input start limit
    rw [evaluated, WP.spec_ok] at checked
    exact checked.2.2
  · rintro ⟨first, scalars, size, opening, advance, body, fits⟩
    have enough : (0#usize).val + size ≤ limit.val := by simpa using fits
    have scanned := scan_string_loop_complete (decoded := 0#usize) (prior := .Canonical) body enough
    have combined : combineSpelling .Canonical spelling = spelling := by cases spelling <;> rfl
    rw [combined] at scanned
    simpa [lex.scan_string, opening, advance, core.result.Result.Insts.CoreOpsTry.branch] using scanned

/-- Each body transition is charged at least one source byte. The decoded
UTF-8 payload and closing quote also fit inside the consumed source prefix. -/
theorem StringBody.work (body : StringBody input start ending scalars bytes spelling) :
    start.val + scalars.length + 1 ≤ ending.val ∧ start.val + bytes + 1 ≤ ending.val := by
  induction body with
  | @close position ending quote advance =>
    have inside : position.val < input.length := by
      by_contra! outside
      have refused := lexerByteOutOfBounds input position outside
      cases Result.ok_injective (quote.symm.trans refused)
    obtain ⟨next, added, nextVal⟩ := add_one input position inside
    have same := Result.ok_injective (advance.symm.trans added)
    simp [same, nextVal]
  | @scalar position byte next scalar scalarSpelling width ending scalars bytes bodySpelling
      _ _ read measured _ ih =>
    have checked := scalar_at_progress input position
    rw [read, WP.spec_ok] at checked
    obtain ⟨_, _, widthProof, eval, positive, consumed⟩ := checked
    have same := Result.ok_injective (eval.symm.trans measured)
    subst widthProof
    obtain ⟨steps, size⟩ := ih
    simp only [List.length_cons]
    omega

/-- Each decoded scalar requires at least one UTF-8 byte. -/
theorem StringBody.scalar_count_le_bytes (body : StringBody input start ending scalars bytes spelling) :
    scalars.length ≤ bytes := by
  induction body with
  | close _ _ => simp
  | @scalar _ _ _ _ _ width _ _ _ _ _ _ _ measured _ ih =>
    have positive : 0 < width.val := by
      unfold lex.utf8_width at measured
      repeat' split at measured
      all_goals
        rw [← ok_injective measured]
        decide
    simp only [List.length_cons]
    omega

end JsonProtoSpec
