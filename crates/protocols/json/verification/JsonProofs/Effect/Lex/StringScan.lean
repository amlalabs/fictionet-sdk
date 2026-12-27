module

public import FictionetProtoJson.Groups.lex_scan_string_reference_body_loop
public import JsonProofs.Record.Common
public import JsonProofs.Effect.Lex.Byte
public import JsonProofs.Effect.Lex.Escape
public import JsonProofs.Effect.Lex.StringSimd
import all FictionetProtoJson.Groups.lex_decode_scalar
import all FictionetProtoJson.Groups.lex_scan_string_loop
import all FictionetProtoJson.Groups.lex_scan_string_reference_body_loop
public import FictionetProtoJson.Groups.lex_decode_scalar
public import FictionetProtoJson.Groups.lex_scan_string_loop

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec

/-! ### Reference scanner vs optimized plain-run fast path -/

/-- The reference consumes a plain byte with one checked increment and keeps
the existing spelling. -/
theorem reference_plain_step (input : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) (inside : position.val < input.length)
    (plain : PlainStringByte input.val[position.val]) :
    lex.scan_string_reference_body_loop input position limit decoded spelling = (do
      let count ← decoded + 1#usize
      if count > limit then ok (.Err Error.StringLimit)
      else
        let next ← position + 1#usize
        lex.scan_string_reference_body_loop input next limit count spelling) := by
  obtain ⟨next, advance, _⟩ := next_position_of_lt input position inside
  have hwidth : lex.utf8_width (core.convert.num.FromU32U8.from input.val[position.val]) =
      ok 1#usize := by
    apply lexer_utf8_width_ascii
    rw [core.convert.num.FromU32U8.from_val_eq]
    exact plain.2.1
  have read := lexerByteInBounds input position inside
  rw [lex.scan_string_reference_body_loop, read]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, plain.2.2.1, ↓reduceIte,
    scalar_at_plain_ascii input position next _ read plain advance, advance]
  dsimp only [uncurry]
  simp [hwidth]

/-- A budgeted run of plain bytes can advance the reference scanner while
preserving its result and incoming spelling. -/
theorem reference_advance_plain (input : Slice U8) (spelling : Spelling)
    (start stop limit decoded updated : Usize) (ordered : start.val ≤ stop.val)
    (within : stop.val ≤ input.val.length) (fits : updated.val ≤ limit.val)
    (count : updated.val = decoded.val + (stop.val - start.val))
    (plain : ∀ i (inside : i < input.val.length), start.val ≤ i → i < stop.val →
      PlainStringByte input.val[i]) :
    lex.scan_string_reference_body_loop input start limit decoded spelling =
      lex.scan_string_reference_body_loop input stop limit updated spelling :=
  advance_plain input limit
    (fun position size => lex.scan_string_reference_body_loop input position limit size spelling)
    (fun position size inside byte => reference_plain_step input position limit size spelling inside byte)
    start stop decoded updated ordered within fits count plain

/-- Continue the scalar reference scanner at the end of a successful run. -/
def afterPlainRun (input : Slice U8) (limit : Usize) (spelling : Spelling)
    (result : core.result.Result (Usize × Usize) fictionet_proto_json.Error) :
    Result (core.result.Result (Usize × Spelling) fictionet_proto_json.Error) :=
  match result with
  | .Ok (next, count) => lex.scan_string_reference_body_loop input next limit count spelling
  | .Err err => ok (.Err err)

/-- Running the scalar scanner after the plain-byte run produces exactly the
same translated result as starting the scalar scanner at the original position. -/
theorem scan_plain_run_loop_reference (input : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) :
    Std.bind (lex.scan_plain_run_loop input position limit decoded) (afterPlainRun input limit spelling) =
      lex.scan_string_reference_body_loop input position limit decoded spelling := by
  induction rank : input.length - position.val using Nat.strong_induction_on
      generalizing position decoded with
  | h remaining ih =>
    by_cases startsPlain : ∃ h : position.val < input.length, PlainStringByte input.val[position.val]
    · obtain ⟨inside, plain⟩ := startsPlain
      obtain ⟨next, advance, bumped⟩ := next_position_of_lt input position inside
      rw [scan_plain_run_step input position limit decoded inside plain,
        reference_plain_step input position limit decoded spelling inside plain]
      simp only [Std.bind_assoc]
      apply congrArg (Std.bind (decoded + 1#usize))
      funext count
      by_cases over : count > limit
      · simp [over, afterPlainRun]
      · simp only [ite_eq_right over, advance, bind_ok]
        have smaller : input.length - next.val < remaining := by omega
        exact ih _ smaller next count rfl
    · have stopped := scan_plain_run_loop_stop input position limit decoded
        (fun inside plain => startsPlain ⟨inside, plain⟩)
      rw [stopped, bind_ok]
      rfl

/-- The scanner continues from the same point after the wrapper's plain run. -/
theorem scan_plain_run_reference (input : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) :
    Std.bind (lex.scan_plain_run input position limit decoded) (afterPlainRun input limit spelling) =
      lex.scan_string_reference_body_loop input position limit decoded spelling := by
  rw [scan_plain_run_eq_loop]
  exact scan_plain_run_loop_reference input position limit decoded spelling

private abbrev StringResult :=
  Result (core.result.Result (Usize × Spelling) fictionet_proto_json.Error)

private abbrev ScanContinuation := Usize → Usize → Spelling → StringResult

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
      obtain ⟨outcome, eval, progress⟩ := Runtime.ok_value (scalar_at_progress input position)
      rw [eval]
      cases outcome with
      | Err err =>
        simp only [bind_ok]
      | Ok triple =>
        rcases triple with ⟨next, scalar, found⟩
        obtain ⟨progress⟩ := progress
        have nextWithin := progress.within
        have measured := progress.width_eq
        have positive := progress.width_pos
        have consumed := progress.consumed
        have advances : position.val < next.val := by omega
        simp only [bind_ok]
        dsimp only [uncurry]
        simp only [measured, bind_ok]
        apply congrArg (Std.bind (decoded + progress.width))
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

/-- At a closing quote the scanner ends exactly one byte later, within the
source, and reports the spelling accumulated over the string contents. -/
theorem lexerStringClosingQuote (bytes : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) (inBounds : position.val < bytes.length)
    (quote : bytes.val[position.val] = 34#u8) :
    WP.spec (lex.scan_string_loop bytes limit position decoded spelling)
      (fun outcome =>
        ∃ ending, outcome = .Ok (ending, spelling) ∧
          ending.val = position.val + 1 ∧ ending.val ≤ bytes.length) := by
  have stopped := scan_plain_run_stop bytes position limit decoded
    (fun _ plain => plain.2.2.1 quote)
  rw [lex.scan_string_loop, stopped]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  dsimp only [uncurry]
  rw [lexerByteInBounds bytes position inBounds, quote]
  simp only [bind_ok, ↓reduceIte]
  have bound := bytes.length_ineq
  apply WP.spec_bind (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
  intro ending hEnding
  simp only [WP.spec_ok]
  exact ⟨ending, rfl, by scalar_tac, by scalar_tac⟩

/-- Reaching the end of the source inside a string is a syntax error. -/
theorem lexerStringMissingClosingQuote (bytes : Slice U8) (position limit decoded : Usize)
    (spelling : Spelling) (atEnd : bytes.length ≤ position.val) :
    lex.scan_string_loop bytes limit position decoded spelling = .ok (.Err Error.Syntax) := by
  have stopped := scan_plain_run_stop bytes position limit decoded
    (fun inside _ => Nat.not_lt.mpr atEnd inside)
  rw [lex.scan_string_loop, stopped]
  simp [lexerByteOutOfBounds bytes position atEnd, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ### String body derivation and `lex.scan_string` -/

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

theorem add_exact {left right : Usize} (room : left.val + right.val ≤ Usize.max) :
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

/-- Named witness for a successful `lex.scan_string_loop` execution. -/
structure StringLoopOk (input : Slice U8) (limit start decoded ending : Usize)
    (prior foundSpelling : Spelling) where
  advances : start.val < ending.val
  within : ending.val ≤ input.length
  scalars : List U32
  size : Nat
  body_spelling : Spelling
  body : StringBody input start ending scalars size body_spelling
  fits : decoded.val + size ≤ limit.val
  spelling_eq : foundSpelling = combineSpelling prior body_spelling

/-- The translated scan loop terminates. A successful scan has a complete
derivation, fits the decoded-byte budget, and stays within the input. -/
theorem scan_string_loop_spec (input : Slice U8) (limit start decoded : Usize) (prior : Spelling)
    (decodedFits : decoded.val ≤ limit.val) (decodedConsumed : decoded.val ≤ start.val) :
    WP.spec (lex.scan_string_loop input limit start decoded prior) (fun result =>
      match result with
      | .Err _ => True
      | .Ok (ending, foundSpelling) =>
        Nonempty (StringLoopOk input limit start decoded ending prior foundSpelling)) := by
  rw [scan_string_loop_eq_reference]
  induction rank : input.length - start.val using Nat.strong_induction_on generalizing start decoded prior with
  | h remaining ih =>
    rw [lex.scan_string_reference_body_loop]
    by_cases inside : start.val < input.length
    · have head := lexerByteInBounds input start inside
      by_cases quote : input.val[start.val] = 34#u8
      · obtain ⟨next, add, nextVal⟩ := next_position_of_lt input start inside
        simp only [head, quote, add, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          ↓reduceIte, WP.spec_ok]
        exact
          ⟨{ advances := by omega
             within := by omega
             scalars := []
             size := 0
             body_spelling := .Canonical
             body := .close (quote ▸ head) add
             fits := by omega
             spelling_eq := rfl }⟩
      · obtain ⟨outcome, eval, checked⟩ := Runtime.ok_value (scalar_at_progress input start)
        rw [head]
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, quote, ↓reduceIte, eval]
        cases outcome with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok read =>
          obtain ⟨next, scalar, spelling⟩ := read
          obtain ⟨checked⟩ := checked
          have nextWithin := checked.within
          have widthEval := checked.width_eq
          have positive := checked.width_pos
          have consumed := checked.consumed
          have bound : input.length ≤ Usize.max := input.length_ineq
          obtain ⟨sum, add, sumVal⟩ := add_exact (left := decoded) (right := checked.width) (by omega)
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
              obtain ⟨valid⟩ := valid
              exact
                ⟨{ advances := by have := valid.advances; omega
                   within := valid.within
                   scalars := scalar :: valid.scalars
                   size := checked.width.val + valid.size
                   body_spelling := combineSpelling spelling valid.body_spelling
                   body := .scalar head quote eval widthEval valid.body
                   fits := by have := valid.fits; omega
                   spelling_eq := valid.spelling_eq.trans (combine_assoc ..) }⟩
          · simp [lt_of_not_ge fits]
    · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
      rw [lexerByteOutOfBounds input start outside]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A complete quoted token with its decoded-byte limit and wire spelling. -/
structure QuotedBody (input : Slice U8) (start ending limit : Usize) (spelling : Spelling) where
  first : Usize
  scalars : List U32
  size : Nat
  opening : lex.byte input start = ok (.Ok 34#u8)
  advance : start + 1#usize = ok first
  body : StringBody input first ending scalars size spelling
  fits : size ≤ limit.val

/-- The translated scanner terminates on every input and reaches a complete
quoted token on success. -/
theorem scan_string_spec (input : Slice U8) (start limit : Usize) :
    WP.spec (lex.scan_string input start limit) (fun result =>
      match result with
      | .Err _ => True
      | .Ok (ending, spelling) => start.val < ending.val ∧ ending.val ≤ input.length ∧
          Nonempty (QuotedBody input start ending limit spelling)) := by
  unfold lex.scan_string
  by_cases inside : start.val < input.length
  · have head := lexerByteInBounds input start inside
    rw [head]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases quote : input.val[start.val] = 34#u8
    · obtain ⟨first, advance, firstVal⟩ := next_position_of_lt input start inside
      simp only [quote, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, advance, bind_ok]
      apply WP.spec_mono (scan_string_loop_spec input limit first 0#usize .Canonical
        (by scalar_tac) (by scalar_tac))
      intro result checked
      cases result with
      | Err _ => trivial
      | Ok pair =>
        obtain ⟨ending, spelling⟩ := pair
        obtain ⟨checked⟩ := checked
        have sameSpelling : spelling = checked.body_spelling := by
          cases h : checked.body_spelling <;> simpa [h, combineSpelling] using checked.spelling_eq
        have zero : (0#usize).val = 0 := rfl
        rw [sameSpelling]
        refine ⟨by have := checked.advances; omega, checked.within, ?_⟩
        exact
          ⟨{ first := first
             scalars := checked.scalars
             size := checked.size
             opening := quote ▸ head
             advance := advance
             body := checked.body
             fits := by have := checked.fits; omega }⟩
    · simp [quote]
  · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
    rw [lexerByteOutOfBounds input start outside]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A translated scan succeeds with the supplied end and spelling exactly
when there is a complete quoted derivation within the decoded-byte limit. -/
theorem scan_string_iff (input : Slice U8) (start ending limit : Usize) (spelling : Spelling) :
    lex.scan_string input start limit = ok (.Ok (ending, spelling)) ↔
      Nonempty (QuotedBody input start ending limit spelling) := by
  constructor
  · intro evaluated
    have checked := scan_string_spec input start limit
    rw [evaluated, WP.spec_ok] at checked
    exact checked.2.2
  · rintro ⟨quoted⟩
    have enough : (0#usize).val + quoted.size ≤ limit.val := by simpa using quoted.fits
    have scanned := scan_string_loop_complete (decoded := 0#usize) (prior := .Canonical) quoted.body enough
    have combined : combineSpelling .Canonical spelling = spelling := by cases spelling <;> rfl
    rw [combined] at scanned
    simpa [lex.scan_string, quoted.opening, quoted.advance, core.result.Result.Insts.CoreOpsTry.branch] using scanned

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
    obtain ⟨next, added, nextVal⟩ := next_position_of_lt input position inside
    have same := Result.ok_injective (advance.symm.trans added)
    simp [same, nextVal]
  | @scalar position byte next scalar scalarSpelling width ending scalars bytes bodySpelling
      _ _ read measured _ ih =>
    have checked := scalar_at_progress input position
    rw [read, WP.spec_ok] at checked
    obtain ⟨checked⟩ := checked
    have same := Result.ok_injective (checked.width_eq.symm.trans measured)
    have positive := checked.width_pos
    have consumed := checked.consumed
    rw [same] at positive consumed
    obtain ⟨steps, size⟩ := ih
    simp only [List.length_cons]
    omega

/-- Each decoded scalar requires at least one UTF-8 byte. -/
theorem StringBody.scalar_count_le_bytes (body : StringBody input start ending scalars bytes spelling) :
    scalars.length ≤ bytes := by
  induction body with
  | close _ _ => simp
  | @scalar _ _ _ scalar _ width _ _ _ _ _ _ _ measured _ ih =>
    have pos := lexer_width_positive scalar
    rw [measured, WP.spec_ok] at pos
    simp only [List.length_cons]
    omega

/-! ### String scanner work traces -/

namespace Runtime

abbrev StringScanResult := core.result.Result (Usize × Spelling) fictionet_proto_json.Error

structure StringScalarRead (input : Slice U8) (start decoded next sum : Usize)
    (spelling : Spelling) (scalar : U32) (width : Usize) : Prop where
  scalarEq : lex.scalar_at input start = ok (.Ok (next, scalar, spelling))
  widthEq : lex.utf8_width scalar = ok width
  addEq : decoded + width = ok sum

/-- One nonquote iteration of the translated string loop observes the
dispatch byte, reads a scalar and charges its decoded UTF-8 width. -/
structure StringScalarIteration (input : Slice U8) (start decoded next sum : Usize)
    (spelling : Spelling) : Prop where
  dispatch : ∃ byte, lex.byte input start = ok (.Ok byte) ∧ byte ≠ 34#u8
  read : ∃ scalar width, StringScalarRead input start decoded next sum spelling scalar width
  sourceProgress : start.val < next.val ∧ next.val ≤ input.length
  budgetProgress : decoded.val < sum.val

inductive StringLoopStop (input : Slice U8) (limit start decoded : Usize) (prior : Spelling) :
    StringScanResult → Prop where
  | eof (probe : lex.byte input start = ok (.Err error)) : StringLoopStop input limit start decoded prior (.Err error)
  | quote (probe : lex.byte input start = ok (.Ok 34#u8)) (advanced : start + 1#usize = ok ending) :
      StringLoopStop input limit start decoded prior (.Ok (ending, prior))
  | malformed (probe : lex.byte input start = ok (.Ok byte)) (notQuote : byte ≠ 34#u8)
      (refused : lex.scalar_at input start = ok (.Err error)) : StringLoopStop input limit start decoded prior (.Err error)
  | full (iteration : StringScalarIteration input start decoded next sum spelling) (exceeds : limit.val < sum.val) :
      StringLoopStop input limit start decoded prior (.Err .StringLimit)

/-- One visit charges one dispatch in the reference loop. Each skipped
plain byte in the optimized scanner corresponds to one reference visit. -/
inductive StringLoopTrace (input : Slice U8) (limit : Usize) :
    Usize → Usize → Spelling → StringScanResult → Nat → Prop where
  | stopped (terminal : StringLoopStop input limit start decoded prior result) :
      StringLoopTrace input limit start decoded prior result 1
  | continued (iteration : StringScalarIteration input start decoded next sum spelling)
      (room : sum.val ≤ limit.val) (tail : StringLoopTrace input limit next sum (combineSpelling prior spelling) result visits) :
      StringLoopTrace input limit start decoded prior result (visits + 1)

theorem StringLoopTrace.work {input : Slice U8} {limit start decoded : Usize} {prior : Spelling}
    (trace : StringLoopTrace input limit start decoded prior result visits) :
    visits ≤ input.length - start.val + 1 ∧ visits ≤ limit.val - decoded.val + 1 := by
  induction trace with
  | stopped => omega
  | continued iteration room _ ih =>
    obtain ⟨advances, within⟩ := iteration.sourceProgress
    have charged := iteration.budgetProgress
    omega

/-- The optimized scanner returns the result of a finite scalar trace,
including its terminal dispatch attempt for rejected strings. -/
theorem scan_string_loop_trace (input : Slice U8) (limit start decoded : Usize) (prior : Spelling)
    (decodedFits : decoded.val ≤ limit.val) (decodedConsumed : decoded.val ≤ start.val) :
    WP.spec (lex.scan_string_loop input limit start decoded prior) (fun result =>
      ∃ visits, StringLoopTrace input limit start decoded prior result visits) := by
  rw [scan_string_loop_eq_reference]
  induction rank : input.length - start.val using Nat.strong_induction_on generalizing start decoded prior with
  | h remaining ih =>
    rw [lex.scan_string_reference_body_loop]
    by_cases inside : start.val < input.length
    · have head := lexerByteInBounds input start inside
      by_cases quote : input.val[start.val] = 34#u8
      · obtain ⟨next, add, _⟩ := next_position_of_lt input start inside
        simp only [head, quote, add, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, WP.spec_ok]
        exact ⟨1, .stopped (.quote (quote ▸ head) add)⟩
      · obtain ⟨outcome, eval, checked⟩ := ok_value (scalar_at_progress input start)
        rw [head]
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, quote, ↓reduceIte, eval]
        cases outcome with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨1, .stopped (.malformed head quote eval)⟩
        | Ok read =>
          obtain ⟨next, scalar, spelling⟩ := read
          obtain ⟨checked⟩ := checked
          have nextWithin := checked.within
          have widthEval := checked.width_eq
          have positive := checked.width_pos
          have consumed := checked.consumed
          have bound : input.length ≤ Usize.max := input.length_ineq
          obtain ⟨sum, add, sumVal⟩ := add_exact (left := decoded) (right := checked.width) (by omega)
          have iteration : StringScalarIteration input start decoded next sum spelling :=
            { dispatch := ⟨_, head, quote⟩
              read := ⟨scalar, checked.width,
                { scalarEq := eval, widthEq := widthEval, addEq := add }⟩
              sourceProgress := ⟨by omega, nextWithin⟩
              budgetProgress := by omega }
          simp only [bind_ok]
          dsimp only [uncurry]
          rw [widthEval, bind_ok, add, bind_ok]
          by_cases fits : sum ≤ limit
          · simp only [not_lt_of_ge fits, ↓reduceIte]
            have smaller : input.length - next.val < remaining := by omega
            have sumFits : sum.val ≤ limit.val := (UScalar.le_equiv _ _).mp fits
            have sumConsumed : sum.val ≤ next.val := by omega
            have recur := ih _ smaller next sum (combineSpelling prior spelling) sumFits sumConsumed rfl
            have lifted := WP.spec_mono recur (fun result ⟨visits, trace⟩ =>
              show ∃ count, StringLoopTrace input limit start decoded prior result count from
                ⟨visits + 1, .continued iteration sumFits trace⟩)
            cases spelling <;> simpa [combineSpelling] using lifted
          · have exceeds : limit < sum := lt_of_not_ge fits
            simp only [exceeds, ↓reduceIte, WP.spec_ok]
            exact ⟨1, .stopped (.full iteration ((UScalar.lt_equiv _ _).mp exceeds))⟩
    · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
      have probe := lexerByteOutOfBounds input start outside
      rw [probe]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨1, .stopped (.eof probe)⟩

inductive StringScanTrace (input : Slice U8) (limit start : Usize) : StringScanResult → Nat → Prop where
  | missing (probe : lex.byte input start = ok (.Err error)) :
      StringScanTrace input limit start (.Err error) 1
  | wrong (probe : lex.byte input start = ok (.Ok byte)) (notQuote : byte ≠ 34#u8) :
      StringScanTrace input limit start (.Err .Syntax) 1
  | opened (probe : lex.byte input start = ok (.Ok 34#u8)) (advance : start + 1#usize = ok next)
      (within : next.val ≤ input.length)
      (body : StringLoopTrace input limit next 0#usize .Canonical result bodyVisits) :
      StringScanTrace input limit start result (bodyVisits + 1)

theorem StringScanTrace.work {input : Slice U8} {limit start : Usize}
    (trace : StringScanTrace input limit start result visits) :
    visits ≤ input.length - start.val + 1 ∧ visits ≤ limit.val + 2 := by
  cases trace with
  | missing | wrong => omega
  | opened _ advanced within body =>
    obtain ⟨sourceRoom, decodedRoom⟩ := body.work
    have nextAt := advance_value advanced
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero] at decodedRoom
    omega

/-- The public scanner's scalar trace charges at most the available source bytes
plus one probe, or the decoded-byte limit plus two probes, in either outcome. -/
theorem scan_string_trace (input : Slice U8) (limit start : Usize) :
    WP.spec (lex.scan_string input start limit) (fun result =>
      ∃ visits, StringScanTrace input limit start result visits) := by
  unfold lex.scan_string
  by_cases inside : start.val < input.length
  · have head := lexerByteInBounds input start inside
    by_cases quote : input.val[start.val] = 34#u8
    · obtain ⟨next, add, nextVal⟩ := next_position_of_lt input start inside
      simp only [head, quote, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, add]
      have trace := scan_string_loop_trace input limit next 0#usize .Canonical (by scalar_tac) (by scalar_tac)
      exact WP.spec_mono trace (fun result ⟨visits, body⟩ =>
        ⟨visits + 1, .opened (quote ▸ head) add (by omega) body⟩)
    · simp only [head, bne_iff_ne.mpr quote, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]
      exact ⟨1, .wrong head quote⟩
  · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
    have probe := lexerByteOutOfBounds input start outside
    simp [probe, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨1, .missing probe⟩

end Runtime

/-! ### `lex.decode_scalar` and `string_scalar` -/

/-- A successful `lex.scalar_at` yields the corresponding `lex.decode_scalar` result. -/
theorem decode_scalar_of_scalar_at {input : Slice U8} {position next : Usize}
    {scalar : U32} {spelling : Spelling}
    (read : lex.scalar_at input position = ok (.Ok (next, scalar, spelling))) :
    lex.decode_scalar input position = ok (.Ok (next, scalar)) := by
  simp [lex.decode_scalar, read, core.result.Result.Insts.CoreOpsTry.branch]

/-- Every successful `lex.decode_scalar` comes from a successful `lex.scalar_at`. -/
theorem decode_scalar_to_scalar_at {input : Slice U8} {position next : Usize} {scalar : U32}
    (decoded : lex.decode_scalar input position = ok (.Ok (next, scalar))) :
    ∃ spelling, lex.scalar_at input position = ok (.Ok (next, scalar, spelling)) := by
  have checked := scalar_at_progress input position
  cases read : lex.scalar_at input position with
  | ret status =>
    cases status with
    | Ok parsed =>
      rcases parsed with ⟨ending, code, spelling⟩
      have step := decode_scalar_of_scalar_at read
      have same := core.result.Result.Ok.inj (Result.ok_injective (decoded.symm.trans step))
      have hEnd : next = ending := congrArg Prod.fst same
      have hCode : scalar = code := congrArg Prod.snd same
      subst hEnd
      subst hCode
      exact ⟨spelling, rfl⟩
    | Err error =>
      simp [lex.decode_scalar, read, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
  | vis _ _ => simp [read] at checked
  | div => simp [read] at checked

end JsonProtoSpec
