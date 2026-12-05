module

public import JsonProofs.Lemmas.StringScan
import JsonProofs.Lemmas.ParserBounds
import all JsonProofs.Lemmas.StringScan

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

abbrev StringScanResult := core.result.Result (Usize × Spelling) fictionet_proto_json.Error

/-- One nonquote iteration of the translated string loop observes the
dispatch byte, reads a scalar and charges its decoded UTF-8 width. -/
structure StringScalarIteration (input : Slice U8) (start decoded next sum : Usize)
    (spelling : Spelling) : Prop where
  dispatch : ∃ byte, lex.byte input start = ok (.Ok byte) ∧ byte ≠ 34#u8
  read : ∃ scalar width, lex.scalar_at input start = ok (.Ok (next, scalar, spelling)) ∧
    lex.utf8_width scalar = ok width ∧ decoded + width = ok sum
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
      · obtain ⟨next, add, _⟩ := add_one input start inside
        simp only [head, quote, add, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, WP.spec_ok]
        exact ⟨1, .stopped (.quote (quote ▸ head) add)⟩
      · obtain ⟨outcome, eval, checked⟩ := ret_of_spec (scalar_at_progress input start)
        rw [head]
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, quote, ↓reduceIte, eval]
        cases outcome with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨1, .stopped (.malformed head quote eval)⟩
        | Ok read =>
          obtain ⟨next, scalar, spelling⟩ := read
          obtain ⟨nextWithin, _, width, widthEval, positive, consumed⟩ := checked
          have bound : input.length ≤ Usize.max := input.length_ineq
          obtain ⟨sum, add, sumVal⟩ := add_exact (left := decoded) (right := width) (by omega)
          have iteration : StringScalarIteration input start decoded next sum spelling :=
            ⟨⟨_, head, quote⟩, ⟨scalar, width, eval, widthEval, add⟩, ⟨by omega, nextWithin⟩, by omega⟩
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
    · obtain ⟨next, add, nextVal⟩ := add_one input start inside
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

end JsonProtoSpec.Runtime
