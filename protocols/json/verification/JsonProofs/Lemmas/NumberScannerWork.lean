module

public import JsonProofs.Lemmas.NumberProgress
public import JsonProofs.Lemmas.NumberSignificand
import all JsonProofs.Lemmas.NumberProgress
import all JsonProofs.Lemmas.MantissaScan
import all JsonProofs.Lemmas.ExponentScan

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

/-- One visit charges the translated loop's end check. An in-bounds visit
also performs a source read, even when the byte terminates the digit run. -/
inductive DigitLoopWork {State : Type} (source : Slice U8) (cursor : State → Usize)
    (advance : State → U8 → Result State) : State → State → Nat → Nat → Prop where
  | exhausted (outside : source.length ≤ (cursor state).val) :
      DigitLoopWork source cursor advance state state 1 0
  | stop (inside : (cursor state).val < source.length)
      (read : Slice.index_usize source (cursor state) = ok octet)
      (nondigit : lex.is_digit octet = ok false) :
      DigitLoopWork source cursor advance state state 1 1
  | digit (inside : (cursor state).val < source.length)
      (read : Slice.index_usize source (cursor state) = ok octet)
      (decimal : lex.is_digit octet = ok true) (stepped : advance state octet = ok next)
      (position : (cursor next).val = (cursor state).val + 1)
      (tail : DigitLoopWork source cursor advance next final visits reads) :
      DigitLoopWork source cursor advance state final (visits + 1) (reads + 1)

theorem DigitLoopWork.counts {State : Type} {source : Slice U8} {cursor : State → Usize}
    {advance : State → U8 → Result State} {start final : State} {visits reads : Nat}
    (work : DigitLoopWork source cursor advance start final visits reads)
    (inside : (cursor start).val ≤ source.length) :
    (cursor start).val ≤ (cursor final).val ∧ (cursor final).val ≤ source.length ∧
    visits = (cursor final).val - (cursor start).val + 1 ∧
    reads = (cursor final).val - (cursor start).val +
      (if (cursor final).val < source.length then 1 else 0) ∧
    reads ≤ source.length - (cursor start).val := by
  induction work with
  | exhausted outside =>
    have atEnd : (cursor _).val = source.length := Nat.le_antisymm inside outside
    simp [atEnd]
  | stop within _ _ =>
    refine ⟨Nat.le_refl _, within.le, by simp, by rw [ite_eq_left within]; simp, ?_⟩
    omega
  | digit within _ _ _ position _ ih =>
    obtain ⟨forward, bounded, visitCount, readCount, readBound⟩ := ih (by omega)
    split <;> rename_i branch <;> simp only [branch, ↓reduceIte] at readCount <;> omega

private theorem digit_loop_witness {State : Type} (source : Slice U8) (cursor : State → Usize)
    (advance : State → U8 → Result State) (valid : State → Prop)
    (advanceSpec : ∀ state octet, valid state → (cursor state).val < source.length →
      decimalOctet octet = true →
      WP.spec (advance state octet) (fun next => valid next ∧ (cursor next).val = (cursor state).val + 1))
    (start : State) (validStart : valid start) :
    ∃ final visits reads, DigitLoopWork source cursor advance start final visits reads := by
  induction remaining : source.length - (cursor start).val using Nat.strong_induction_on generalizing start with
  | h remaining ih =>
    subst remaining
    by_cases inside : (cursor start).val < source.length
    · obtain ⟨octet, read, _⟩ := ok_value (Slice.index_usize_spec source (cursor start) inside)
      cases decimal : decimalOctet octet with
      | false =>
        exact ⟨start, 1, 1, .stop inside read (by rw [lexerDecimalDigit]; exact congrArg ok decimal)⟩
      | true =>
        obtain ⟨next, update, validNext, nextPosition⟩ := ok_value (advanceSpec start octet validStart inside decimal)
        obtain ⟨final, visits, reads, tail⟩ := ih _ (by omega) next validNext rfl
        exact ⟨final, visits + 1, reads + 1,
          .digit inside read (by rw [lexerDecimalDigit]; exact congrArg ok decimal) update nextPosition tail⟩
    · exact ⟨start, 1, 0, .exhausted (Nat.le_of_not_gt inside)⟩

theorem DigitLoopWork.mantissa_result {source : Slice U8} {start final : lex.Mantissa} {visits reads : Nat}
    (work : DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe start final visits reads) :
    lex.Mantissa.scan_digits start source = ok final := by
  unfold lex.Mantissa.scan_digits
  have loopResult : lex.Mantissa.scan_digits_loop start source =
      ok (final.first, final.last, final.point, final.end) := by
    induction work with
    | exhausted outside =>
      rw [lex.Mantissa.scan_digits_loop]
      simp [UScalar.lt_equiv, Nat.not_lt_of_ge outside]
    | stop inside read nondigit =>
      rw [lex.Mantissa.scan_digits_loop]
      simp [UScalar.lt_equiv, inside, read, nondigit]
    | digit inside read decimal update _ _ ih =>
      rw [lex.Mantissa.scan_digits_loop]
      simpa [UScalar.lt_equiv, Slice.len_val, inside, read, decimal, update] using ih
  simp [loopResult]

/-- The translated mantissa digit loop has a trace with exact visit and
source-read counts. The scanner may use it for either mantissa run. -/
theorem mantissa_digit_loop_work (source : Slice U8) (state : lex.Mantissa) :
    ∃ final visits reads, lex.Mantissa.scan_digits state source = ok final ∧
      DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe state final visits reads := by
  obtain ⟨final, visits, reads, work⟩ := digit_loop_witness source lex.Mantissa.end lex.Mantissa.observe
    (fun _ => True) (by
      intro current octet _ inside _
      apply WP.spec_mono (observe_digit current octet (inside.trans_le source.length_ineq))
      intro next checked
      exact ⟨trivial, checked.1⟩) state trivial
  exact ⟨final, visits, reads, work.mantissa_result, work⟩

/-- The capped accumulator does not shorten the translated exponent run.
After the cutoff it visits each remaining digit but keeps the accumulator. -/
def exponentDigitAdvance (cap : I128) (state : Usize × I128) (octet : U8) : Result (Usize × I128) := do
  let value ← if state.2 < cap then lex.accumulate_exponent state.2 octet else ok state.2
  let next ← state.1 + 1#usize
  ok (next, value)

theorem DigitLoopWork.exponent_result {source : Slice U8} {cap : I128}
    {start final : Usize × I128} {visits reads : Nat}
    (work : DigitLoopWork source Prod.fst (exponentDigitAdvance cap) start final visits reads) :
    lex.exponent_digits_loop source start.1 cap start.2 = ok final := by
  induction work with
  | exhausted outside =>
    rw [lex.exponent_digits_loop]
    simp [UScalar.lt_equiv, Nat.not_lt_of_ge outside]
  | stop inside read nondigit =>
    rw [lex.exponent_digits_loop]
    simp [UScalar.lt_equiv, inside, read, nondigit]
  | digit inside read decimal update _ _ ih =>
    rw [lex.exponent_digits_loop]
    simp only [UScalar.lt_equiv, Slice.len_val, inside, ↓reduceIte, read, bind_ok, decimal]
    obtain ⟨value, valueEq, update⟩ := (bind_returns _ _ _).mp update
    obtain ⟨next, nextEq, done⟩ := (bind_returns _ _ _).mp update
    rw [valueEq, bind_ok, nextEq, bind_ok]
    cases ok_injective done
    exact ih

/-- Each exponent digit is read exactly once by the translated exponent
loop, with at most one additional read to detect the end of the run. -/
theorem exponent_digit_loop_work (source : Slice U8) (start : Usize) (cap value : I128)
    (capBound : cap.val ≤ (2 : Int) ^ 64 + 400) (capNonnegative : 0 ≤ cap.val)
    (valueNonnegative : 0 ≤ value.val) (valueBound : value.val ≤ 10 * cap.val + 9) :
    ∃ final visits reads, lex.exponent_digits_loop source start cap value = ok final ∧
      DigitLoopWork source Prod.fst (exponentDigitAdvance cap) (start, value) final visits reads := by
  obtain ⟨final, visits, reads, work⟩ := digit_loop_witness source Prod.fst (exponentDigitAdvance cap)
    (fun state => 0 ≤ state.2.val ∧ state.2.val ≤ 10 * cap.val + 9) (by
      intro state octet valid inside decimal
      unfold exponentDigitAdvance
      apply WP.spec_bind (exponent_step cap state.2 octet capBound capNonnegative valid.1 valid.2
        (of_decide_eq_true decimal))
      intro next checked
      have bound := source.length_ineq
      apply WP.spec_bind (Usize.add_spec (x := state.1) (y := 1#usize) (by
        change state.1.val < source.length at inside
        scalar_tac))
      intro position valueEq
      rw [WP.spec_ok]
      exact ⟨checked.2, valueEq⟩) (start, value) ⟨valueNonnegative, valueBound⟩
  exact ⟨final, visits, reads, work.exponent_result, work⟩

/-- On each nonterminal visit the comparison reads one significant source
digit and one limit digit. It recurs exactly when those digits agree. -/
inductive SignificandCompareWork : List U8 → List U8 → Nat → Nat → Prop where
  | sourceEnd : SignificandCompareWork [] limit 1 0
  | limitEnd : SignificandCompareWork (digit :: digits) [] 1 0
  | different (unequal : digit ≠ boundary) :
      SignificandCompareWork (digit :: digits) (boundary :: boundaries) 1 1
  | same (tail : SignificandCompareWork digits boundaries visits pairs) :
      SignificandCompareWork (digit :: digits) (digit :: boundaries) (visits + 1) (pairs + 1)

private theorem significand_compare_work (digits boundaries : List U8) :
    ∃ visits pairs, SignificandCompareWork digits boundaries visits pairs := by
  induction digits generalizing boundaries with
  | nil => exact ⟨1, 0, .sourceEnd⟩
  | cons digit digits ih =>
    cases boundaries with
    | nil => exact ⟨1, 0, .limitEnd⟩
    | cons boundary boundaries =>
      by_cases equal : digit = boundary
      · subst boundary
        obtain ⟨visits, pairs, tail⟩ := ih boundaries
        exact ⟨visits + 1, pairs + 1, .same tail⟩
      · exact ⟨1, 1, .different equal⟩

theorem SignificandCompareWork.bounds {digits boundaries : List U8} {visits pairs : Nat}
    (work : SignificandCompareWork digits boundaries visits pairs) :
    pairs ≤ digits.length ∧ pairs ≤ boundaries.length ∧ visits ≤ pairs + 1 := by
  induction work <;> simp_all

/-- Every modeled significant digit advances past a source byte. Skipping
the decimal point also advances the source cursor without reading a pair. -/
theorem SignificandDigits.length_le_interval {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits) :
    digits.length ≤ last.val + 1 - cursor.val := by
  induction run with
  | exhausted => simp
  | digit inside located _ advance _ ih =>
    simp only [List.length_cons]
    split at located <;> omega

/-- The translated endpoint comparison follows the significant source run
and limit suffix, with the work of its stopping and recursive branches. -/
theorem compare_significands_loop_work {source limit : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits)
    (index : Usize) (indexBound : index.val ≤ limit.length) :
    ∃ visits pairs,
      lex.compare_significands_loop source last point limit cursor index =
        ok (compareSignificantOctets digits (limit.val.drop index.val)) ∧
      SignificandCompareWork digits (limit.val.drop index.val) visits pairs ∧
      pairs ≤ last.val + 1 - cursor.val ∧ pairs ≤ limit.length - index.val ∧ visits ≤ pairs + 1 := by
  obtain ⟨visits, pairs, work⟩ := significand_compare_work digits (limit.val.drop index.val)
  obtain ⟨sourceBound, limitBound, visitBound⟩ := work.bounds
  exact ⟨visits, pairs, compare_significands_loop_refines run index indexBound, work,
    sourceBound.trans run.length_le_interval, by simpa using limitBound, visitBound⟩

/-- The phases actually reached by the translated number scanner. A syntax
refusal stops before the following phase. A nonzero mantissa reaches the
range check, which may itself refuse the number. -/
inductive NumberScanPhases (source : Slice U8) (start : Usize) :
    core.result.Result lex.Number fictionet_proto_json.Error → Prop where
  | noStart (outside : source.length ≤ start.val) : NumberScanPhases source start (.Err .Syntax)
  | mantissaRefused (position : start.val ≤ integer.val ∧ integer.val ≤ start.val + 1)
      (scanned : lex.scan_mantissa source integer = ok (.Err error)) :
      NumberScanPhases source start (.Err error)
  | exponentRefused (position : start.val ≤ integer.val ∧ integer.val ≤ start.val + 1)
      (mantissa : lex.scan_mantissa source integer = ok (.Ok state))
      (exponent : lex.scan_exponent source state.end = ok (.Err error)) :
      NumberScanPhases source start (.Err error)
  | zero (position : start.val ≤ integer.val ∧ integer.val ≤ start.val + 1)
      (mantissa : lex.scan_mantissa source integer = ok (.Ok state))
      (exponent : lex.scan_exponent source state.end = ok (.Ok exp))
      (zeroSignificand : state.first = core.num.Usize.MAX)
      (ending : number.end = exp.end) : NumberScanPhases source start (.Ok number)
  | nonzero (position : start.val ≤ integer.val ∧ integer.val ≤ start.val + 1)
      (mantissa : lex.scan_mantissa source integer = ok (.Ok state))
      (exponent : lex.scan_exponent source state.end = ok (.Ok exp))
      (nonzeroSignificand : state.first ≠ core.num.Usize.MAX)
      (finished : lex.finish_nonzero source integer state exp sign = ok result) :
      NumberScanPhases source start result

theorem scan_number_phases {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Number fictionet_proto_json.Error}
    (executed : lex.scan_number source start = ok result) :
    NumberScanPhases source start result := by
  unfold lex.scan_number at executed
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside] at executed
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at executed
    obtain ⟨sign, _, executed⟩ := (bind_returns _ _ _).mp executed
    obtain ⟨negative, _, executed⟩ := (bind_returns _ _ _).mp executed
    obtain ⟨offset, cast, executed⟩ := (bind_returns _ _ _).mp executed
    have offsetBound : offset.val ≤ 1 := by
      cases negative
      · change ok (0#usize) = ok offset at cast
        cases ok_injective cast
        decide
      · change ok (1#usize) = ok offset at cast
        cases ok_injective cast
        decide
    obtain ⟨integer, added, executed⟩ := (bind_returns _ _ _).mp executed
    have arithmetic := UScalar.add_equiv start offset
    rw [added] at arithmetic
    have position : start.val ≤ integer.val ∧ integer.val ≤ start.val + 1 := by
      have integerEq := arithmetic.2.1
      omega
    obtain ⟨mantissa, mantissaRead, executed⟩ := (bind_returns _ _ _).mp executed
    cases mantissa with
    | Err error =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at executed
      have same : (ok (.Err error) : Result _) = ok result := by simpa using executed
      cases ok_injective same
      exact .mantissaRefused position mantissaRead
    | Ok state =>
      simp only [bind_ok] at executed
      obtain ⟨exponent, exponentRead, executed⟩ := (bind_returns _ _ _).mp executed
      cases exponent with
      | Err error =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at executed
        have same : (ok (.Err error) : Result _) = ok result := by simpa using executed
        cases ok_injective same
        exact .exponentRefused position mantissaRead exponentRead
      | Ok exponent =>
        simp only [bind_ok] at executed
        split at executed
        · rename_i zero
          obtain ⟨_, _, executed⟩ := (bind_returns _ _ _).mp executed
          split at executed <;> cases ok_injective executed <;>
            exact .zero position mantissaRead exponentRead zero rfl
        · rename_i nonzero
          exact .nonzero position mantissaRead exponentRead nonzero executed
  · have outside := Nat.le_of_not_gt inside
    rw [lexerByteOutOfBounds source start outside] at executed
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at executed
    have same : (ok (.Err Error.Syntax) : Result _) = ok result := by simpa using executed
    cases ok_injective same
    exact .noStart outside

theorem SignificandDigits.length_le_source {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits) :
    digits.length ≤ source.length - cursor.val := by
  induction run with
  | exhausted => simp
  | digit _ located read advance _ ih =>
    have within := (List.getElem?_eq_some_iff.mp read).1
    change _ < source.length at within
    simp only [List.length_cons]
    split at located <;> omega

/-- The range check only compares significands at the two binary64
endpoints. The count is of comparison-loop visits and read pairs. -/
inductive NumberRangeWork (source : Slice U8) (mantissa : lex.Mantissa) (adjusted : I128) :
    Nat → Nat → Prop where
  | noComparison (lower : adjusted ≠ (-324)#i128) (upper : adjusted ≠ 308#i128) :
      NumberRangeWork source mantissa adjusted 0 0
  | lower (endpoint : adjusted = (-324)#i128)
      (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
      (compared : lex.compare_significands source mantissa (Array.to_slice lex.BINARY64_MIN_DIGITS) =
        ok (compareSignificantOctets digits (Array.to_slice lex.BINARY64_MIN_DIGITS).val))
      (work : SignificandCompareWork digits (Array.to_slice lex.BINARY64_MIN_DIGITS).val visits pairs) :
      NumberRangeWork source mantissa adjusted visits pairs
  | upper (endpoint : adjusted = 308#i128)
      (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
      (compared : lex.compare_significands source mantissa (Array.to_slice lex.BINARY64_MAX_DIGITS) =
        ok (compareSignificantOctets digits (Array.to_slice lex.BINARY64_MAX_DIGITS).val))
      (work : SignificandCompareWork digits (Array.to_slice lex.BINARY64_MAX_DIGITS).val visits pairs) :
      NumberRangeWork source mantissa adjusted visits pairs

private theorem range_comparison_work {source : Slice U8} {mantissa : lex.Mantissa}
    {digits : List U8} (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (adjusted : I128) :
    ∃ visits pairs, NumberRangeWork source mantissa adjusted visits pairs ∧
      pairs ≤ source.length - mantissa.first.val ∧ visits ≤ pairs + 1 := by
  by_cases lower : adjusted = (-324)#i128
  · let limit := Array.to_slice lex.BINARY64_MIN_DIGITS
    obtain ⟨visits, pairs, work⟩ := significand_compare_work digits limit.val
    exact ⟨visits, pairs, .lower lower run (compare_significands_refines run) work,
      work.bounds.1.trans run.length_le_source, work.bounds.2.2⟩
  by_cases upper : adjusted = 308#i128
  · let limit := Array.to_slice lex.BINARY64_MAX_DIGITS
    obtain ⟨visits, pairs, work⟩ := significand_compare_work digits limit.val
    exact ⟨visits, pairs, .upper upper run (compare_significands_refines run) work,
      work.bounds.1.trans run.length_le_source, work.bounds.2.2⟩
  exact ⟨0, 0, .noComparison lower upper, Nat.zero_le _, by decide⟩

/-- Both acceptance and range refusal of a nonzero mantissa reach the
translated range check. Its optional comparison has a bounded source span. -/
theorem finish_nonzero_range_work {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} {sign : lex.Sign} {result : core.result.Result lex.Number fictionet_proto_json.Error}
    (scanned : lex.scan_mantissa source integer = ok (.Ok mantissa))
    (nonzero : mantissa.first ≠ core.num.Usize.MAX)
    (finished : lex.finish_nonzero source integer mantissa exp sign = ok result) :
    ∃ adjusted checked visits pairs,
      lex.check_range source mantissa adjusted = ok checked ∧
      NumberRangeWork source mantissa adjusted visits pairs ∧
      pairs ≤ source.length - mantissa.first.val ∧ visits ≤ pairs + 1 ∧
      (∀ error, checked = .Err error → result = .Err error) := by
  have semantic := scan_mantissa_spec source integer
  rw [scanned, WP.spec_ok] at semantic
  obtain ⟨digits, run⟩ := semantic.significant_digits nonzero
  unfold lex.finish_nonzero at finished
  obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
  obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
  obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
  obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
  obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
  obtain ⟨adjusted, _, finished⟩ := (bind_returns _ _ _).mp finished
  obtain ⟨checked, read, finished⟩ := (bind_returns _ _ _).mp finished
  obtain ⟨visits, pairs, work, pairBound, visitBound⟩ := range_comparison_work run adjusted
  refine ⟨adjusted, checked, visits, pairs, read, work, pairBound, visitBound, ?_⟩
  intro error refused
  subst checked
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at finished
  have same : (ok (.Err error) : Result _) = ok result := by simpa using finished
  exact (ok_injective same).symm

private theorem mantissa_work_of_return {source : Slice U8} {before after : lex.Mantissa}
    (scanned : lex.Mantissa.scan_digits before source = ok after) :
    ∃ visits reads, DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe before after visits reads := by
  obtain ⟨final, visits, reads, run, work⟩ := mantissa_digit_loop_work source before
  cases ok_injective (run.symm.trans scanned)
  exact ⟨visits, reads, work⟩

/-- The optional integer-tail loop operates on the mantissa after the first
digit. A leading zero goes directly to the fraction check. -/
inductive IntegerTailWork (source : Slice U8) (head : U8) (first last : lex.Mantissa) :
    Nat → Nat → Prop where
  | zero (zeroHead : head = 48#u8) (same : first = last) : IntegerTailWork source head first last 0 0
  | scanned (nonzeroHead : head ≠ 48#u8)
      (trace : DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe first last visits reads) :
      IntegerTailWork source head first last visits reads

private theorem integer_tail_work {source : Slice U8} {head : U8} {first last : lex.Mantissa}
    (scanned : (if head != 48#u8 then lex.Mantissa.scan_digits first source else ok first) = ok last)
    (inside : first.end.val ≤ source.length) :
    ∃ visits reads, IntegerTailWork source head first last visits reads ∧
      first.end.val ≤ last.end.val ∧ last.end.val ≤ source.length ∧
      visits ≤ last.end.val - first.end.val + 1 ∧
      reads ≤ source.length - first.end.val ∧ reads ≤ visits := by
  by_cases zero : head = 48#u8
  · simp [zero] at scanned
    cases scanned
    exact ⟨0, 0, .zero zero rfl, Nat.le_refl _, inside, Nat.zero_le _, Nat.zero_le _, Nat.le_refl _⟩
  · rw [ite_eq_left (bne_iff_ne.mpr zero)] at scanned
    obtain ⟨visits, reads, work⟩ := mantissa_work_of_return scanned
    obtain ⟨forward, bounded, visitsEq, readsEq, readsBound⟩ := work.counts inside
    exact ⟨visits, reads, .scanned zero work, forward, bounded, by omega, readsBound, by
      split at readsEq <;> omega⟩

/-- Recursive mantissa work is either absent, an integer-tail run, or an
integer-tail run followed by a fraction run. The integer trace survives a
missing or invalid first fraction digit. -/
inductive MantissaLoopWork (source : Slice U8) (start : Usize) :
    Nat → Nat → Prop where
  | noDigit : MantissaLoopWork source start 0 0
  | integer (observed : lex.Mantissa.observe ⟨core.num.Usize.MAX, start, start, start⟩ head = ok first)
      (tail : IntegerTailWork source head first last visits reads) :
      MantissaLoopWork source start visits reads
  | fraction (observed : lex.Mantissa.observe ⟨core.num.Usize.MAX, start, start, start⟩ head = ok first)
      (tail : IntegerTailWork source head first last integerVisits integerReads)
      (dotAdvance : last.end + 1#usize = ok afterDot)
      (fraction : DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe
        { last with point := last.end, «end» := afterDot } final fractionVisits fractionReads) :
      MantissaLoopWork source start (integerVisits + fractionVisits) (integerReads + fractionReads)

/-- This inverts the translated mantissa wrapper, including syntax
refusals. The counts include the ending lookahead in each entered loop. -/
private theorem scan_mantissa_loop_bounds {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Mantissa fictionet_proto_json.Error}
    (scanned : lex.scan_mantissa source start = ok result) :
    ∃ visits reads, MantissaLoopWork source start visits reads ∧
      visits ≤ 2 * (source.length - start.val + 1) ∧ reads ≤ 2 * (source.length - start.val) ∧
      (∀ state, result = .Ok state → visits ≤ 2 * (state.end.val - start.val + 1) ∧ reads ≤ visits) := by
  unfold lex.scan_mantissa at scanned
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside] at scanned
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at scanned
    obtain ⟨decimal, _, scanned⟩ := (bind_returns _ _ _).mp scanned
    split at scanned
    · obtain ⟨first, observed, scanned⟩ := (bind_returns _ _ _).mp scanned
      obtain ⟨expected, returned, firstEnd, _, _⟩ := ok_value
        (observe_digit ⟨core.num.Usize.MAX, start, start, start⟩ source.val[start.val]
          (inside.trans_le source.length_ineq))
      cases ok_injective (returned.symm.trans observed)
      obtain ⟨last, swept, scanned⟩ := (bind_returns _ _ _).mp scanned
      have firstBound : first.end.val ≤ source.length := by
        change first.end.val = start.val + 1 at firstEnd
        omega
      obtain ⟨integerVisits, integerReads, integer, forward, lastBound, integerVisitBound, integerReadBound,
        integerReadVisits⟩ :=
        integer_tail_work swept firstBound
      have integerBudget : integerVisits ≤ 2 * (source.length - start.val + 1) ∧
          integerReads ≤ 2 * (source.length - start.val) := by
        change first.end.val = start.val + 1 at firstEnd
        omega
      split at scanned
      · refine ⟨_, _, .integer observed integer, integerBudget.1, integerBudget.2, ?_⟩
        intro state resultEq
        rw [resultEq] at scanned
        cases ok_injective scanned
        refine ⟨?_, integerReadVisits⟩
        change first.end.val = start.val + 1 at firstEnd
        dsimp only
        omega
      · obtain ⟨_, _, scanned⟩ := (bind_returns _ _ _).mp scanned
        split at scanned
        · refine ⟨_, _, .integer observed integer, integerBudget.1, integerBudget.2, ?_⟩
          intro state resultEq
          rw [resultEq] at scanned
          cases ok_injective scanned
          refine ⟨?_, integerReadVisits⟩
          change first.end.val = start.val + 1 at firstEnd
          dsimp only
          omega
        · obtain ⟨afterDot, dotAdvance, scanned⟩ := (bind_returns _ _ _).mp scanned
          obtain ⟨read, firstFraction, scanned⟩ := (bind_returns _ _ _).mp scanned
          cases read with
          | Err error =>
            refine ⟨_, _, .integer observed integer, integerBudget.1, integerBudget.2, ?_⟩
            intro state resultEq
            rw [resultEq] at scanned
            simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at scanned
            simp at scanned
          | Ok digit =>
            have fractionInside : afterDot.val < source.length := by
              by_contra outside
              rw [lexerByteOutOfBounds source afterDot (Nat.le_of_not_gt outside)] at firstFraction
              cases ok_injective firstFraction
            simp only [bind_ok] at scanned
            obtain ⟨decimal, _, scanned⟩ := (bind_returns _ _ _).mp scanned
            split at scanned
            · obtain ⟨final, loop, finalRead⟩ := (bind_returns _ _ _).mp scanned
              obtain ⟨fractionVisits, fractionReads, fraction⟩ := mantissa_work_of_return loop
              have advance := UScalar.add_equiv last.end 1#usize
              rw [dotAdvance] at advance
              have offset : afterDot.val = last.end.val + 1 := advance.2.1
              obtain ⟨fractionForward, fractionEnd, fractionVisitEq, fractionReadEq, fractionReadBound⟩ :=
                fraction.counts fractionInside.le
              dsimp only at fractionForward fractionVisitEq fractionReadEq fractionReadBound
              change first.end.val = start.val + 1 at firstEnd
              refine ⟨_, _, .fraction observed integer dotAdvance fraction, ?_, ?_, ?_⟩
              · omega
              · omega
              · intro state resultEq
                rw [resultEq] at finalRead
                cases ok_injective finalRead
                constructor
                · omega
                · split at fractionReadEq <;> omega
            · refine ⟨_, _, .integer observed integer, integerBudget.1, integerBudget.2, ?_⟩
              intro state resultEq
              rw [resultEq] at scanned
              cases ok_injective scanned
    · exact ⟨0, 0, .noDigit, Nat.zero_le _, Nat.zero_le _, fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩⟩
  · exact ⟨0, 0, .noDigit, Nat.zero_le _, Nat.zero_le _, fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩⟩

theorem scan_mantissa_loop_work {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Mantissa fictionet_proto_json.Error}
    (scanned : lex.scan_mantissa source start = ok result) :
    ∃ visits reads, MantissaLoopWork source start visits reads ∧
      visits ≤ 2 * (source.length - start.val + 1) ∧ reads ≤ 2 * (source.length - start.val) := by
  obtain ⟨visits, reads, work, visitBound, readBound, _⟩ := scan_mantissa_loop_bounds scanned
  exact ⟨visits, reads, work, visitBound, readBound⟩

/-- Absent and malformed exponents bypass the exponent digit loop. A
present digit run includes a terminal loop visit. -/
inductive ExponentLoopWork (source : Slice U8) : Nat → Nat → Prop where
  | skipped : ExponentLoopWork source 0 0
  | entered (trace : DigitLoopWork source Prod.fst (exponentDigitAdvance cap)
      (start, 0#i128) final visits reads) : ExponentLoopWork source visits reads

private theorem exponent_digits_work {source : Slice U8} {start : Usize} {marker : U8}
    {result : core.result.Result lex.Exp fictionet_proto_json.Error}
    (scanned : lex.exponent_digits source start marker = ok result) :
    ∃ visits reads, ExponentLoopWork source visits reads ∧
      visits ≤ source.length - start.val + 1 ∧ reads ≤ source.length - start.val ∧
      (∀ state, result = .Ok state → visits ≤ state.end.val - start.val + 1 ∧ reads ≤ visits) := by
  unfold lex.exponent_digits at scanned
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside] at scanned
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at scanned
    obtain ⟨signed, classified, scanned⟩ := (bind_returns _ _ _).mp scanned
    obtain ⟨digits, moved, scanned⟩ := (bind_returns _ _ _).mp scanned
    have forward : start.val ≤ digits.val := by
      cases signed
      · have same : ok start = ok digits := by simpa using moved
        cases ok_injective same
        exact Nat.le_refl _
      · have run : start + 1#usize = ok digits := by simpa using moved
        have eq := UScalar.add_equiv start 1#usize
        rw [run] at eq
        have pos : digits.val = start.val + 1 := eq.2.1
        omega
    by_cases digitInside : digits.val < source.length
    · rw [lexerByteInBounds source digits digitInside] at scanned
      simp only [bind_ok] at scanned
      obtain ⟨decimal, _, scanned⟩ := (bind_returns _ _ _).mp scanned
      split at scanned
      · obtain ⟨widened, cast, scanned⟩ := (bind_returns _ _ _).mp scanned
        obtain ⟨cap, capped, scanned⟩ := (bind_returns _ _ _).mp scanned
        obtain ⟨⟨final, magnitude⟩, digitsRun, finished⟩ := (bind_returns _ _ _).mp scanned
        have lengthBound := source.length_ineq
        have lengthValue := Slice.len_val source
        have usizeBound : Usize.max ≤ 18446744073709551615 := by
          rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
        obtain ⟨sameWidth, widenedRead, widenedEq⟩ := ok_value
          (UScalar.hcast_inBounds_spec .I128 (Slice.len source) (by scalar_tac))
        change lift (UScalar.hcast .I128 (Slice.len source)) = ok widened at cast
        cases ok_injective (widenedRead.symm.trans cast)
        obtain ⟨sameCap, capRead, capValue⟩ := ok_value
          (I128.add_spec (x := widened) (y := 400#i128) (by scalar_tac) (by scalar_tac))
        have capEq := ok_injective (capRead.symm.trans capped)
        have actualCap : cap.val = (source.length : Int) + 400 := by
          rw [← capEq, capValue, widenedEq, lengthValue]
          rfl
        obtain ⟨out, visits, reads, run, trace⟩ := exponent_digit_loop_work source digits cap 0#i128
          (by rw [actualCap]; scalar_tac) (by rw [actualCap]; omega) (by decide)
          (by rw [actualCap]; scalar_tac)
        cases ok_injective (run.symm.trans digitsRun)
        obtain ⟨_, ending, visitEq, readEq, readBound⟩ := trace.counts digitInside.le
        dsimp only at visitEq readEq readBound ending
        refine ⟨visits, reads, .entered trace, by omega, by omega, ?_⟩
        intro state resultEq
        have beforeEnd : visits ≤ final.val - start.val + 1 := by omega
        have readVisits : reads ≤ visits := by split at readEq <;> omega
        rw [resultEq] at finished
        obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
        split at finished
        · obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
          cases ok_injective finished
          exact ⟨beforeEnd, readVisits⟩
        · cases ok_injective finished
          exact ⟨beforeEnd, readVisits⟩
      · exact ⟨0, 0, .skipped, Nat.zero_le _, Nat.zero_le _, fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩⟩
    · exact ⟨0, 0, .skipped, Nat.zero_le _, Nat.zero_le _, fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩⟩
  · exact ⟨0, 0, .skipped, Nat.zero_le _, Nat.zero_le _, fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩⟩

private theorem scan_exponent_loop_bounds {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Exp fictionet_proto_json.Error}
    (scanned : lex.scan_exponent source start = ok result) :
    ∃ visits reads, ExponentLoopWork source visits reads ∧
      visits ≤ source.length - start.val + 1 ∧ reads ≤ source.length - start.val ∧
      (∀ state, result = .Ok state → visits ≤ state.end.val - start.val + 1 ∧ reads ≤ visits) := by
  unfold lex.scan_exponent at scanned
  dsimp only at scanned
  split at scanned
  · exact ⟨0, 0, .skipped, Nat.zero_le _, Nat.zero_le _, fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩⟩
  · obtain ⟨marker, _, scanned⟩ := (bind_returns _ _ _).mp scanned
    obtain ⟨classified, _, scanned⟩ := (bind_returns _ _ _).mp scanned
    split at scanned
    · obtain ⟨next, advanced, scanned⟩ := (bind_returns _ _ _).mp scanned
      have applied := UScalar.add_equiv start 1#usize
      rw [advanced] at applied
      have offset : next.val = start.val + 1 := applied.2.1
      obtain ⟨visits, reads, work, visitBound, readBound, successBound⟩ := exponent_digits_work scanned
      refine ⟨visits, reads, work, by omega, by omega, ?_⟩
      intro state same
      obtain ⟨v, r⟩ := successBound state same
      exact ⟨by omega, r⟩
    · exact ⟨0, 0, .skipped, Nat.zero_le _, Nat.zero_le _, fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩⟩

theorem scan_exponent_loop_work {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Exp fictionet_proto_json.Error}
    (scanned : lex.scan_exponent source start = ok result) :
    ∃ visits reads, ExponentLoopWork source visits reads ∧
      visits ≤ source.length - start.val + 1 ∧ reads ≤ source.length - start.val := by
  obtain ⟨visits, reads, work, visitBound, readBound, _⟩ := scan_exponent_loop_bounds scanned
  exact ⟨visits, reads, work, visitBound, readBound⟩

/-- Counts the recursive scanner visits and their byte reads along the
translated number action. A comparison pair includes two byte reads. -/
inductive NumberScanWork (source : Slice U8) (start : Usize) :
    core.result.Result lex.Number fictionet_proto_json.Error → Nat → Nat → Prop where
  | noStart (outside : source.length ≤ start.val) : NumberScanWork source start (.Err .Syntax) 0 0
  | mantissaRefused (scanned : lex.scan_mantissa source integer = ok (.Err error))
      (work : MantissaLoopWork source integer visits reads) :
      NumberScanWork source start (.Err error) visits reads
  | exponentRefused (scanned : lex.scan_mantissa source integer = ok (.Ok state))
      (refused : lex.scan_exponent source state.end = ok (.Err error))
      (mantissa : MantissaLoopWork source integer mv mr) (exponent : ExponentLoopWork source ev er) :
      NumberScanWork source start (.Err error) (mv + ev) (mr + er)
  | zero (scanned : lex.scan_mantissa source integer = ok (.Ok state))
      (exponentScan : lex.scan_exponent source state.end = ok (.Ok exp))
      (zeroSignificand : state.first = core.num.Usize.MAX) (ending : number.end = exp.end)
      (mantissa : MantissaLoopWork source integer mv mr) (exponent : ExponentLoopWork source ev er) :
      NumberScanWork source start (.Ok number) (mv + ev) (mr + er)
  | nonzero (scanned : lex.scan_mantissa source integer = ok (.Ok state))
      (exponentScan : lex.scan_exponent source state.end = ok (.Ok exp))
      (nonzeroSignificand : state.first ≠ core.num.Usize.MAX)
      (finished : lex.finish_nonzero source integer state exp sign = ok result)
      (mantissa : MantissaLoopWork source integer mv mr) (exponent : ExponentLoopWork source ev er)
      (ranged : lex.check_range source state adjusted = ok checked)
      (rangeWork : NumberRangeWork source state adjusted rv pairs) :
      NumberScanWork source start result (mv + ev + rv) (mr + er + 2 * pairs)

private theorem mantissa_starts_before_significant_digits {source : Slice U8} {start : Usize}
    {state : lex.Mantissa} (semantic : MantissaScanResult source start (.Ok state))
    (nonzero : state.first ≠ core.num.Usize.MAX) : start.val ≤ state.first.val := by
  obtain ⟨fraction, _, _, _, _, _, first, _⟩ := semantic
  let positions := nonzeroPositions start.val (integerDigits source start.val) ++
    nonzeroPositions (start.val + (integerDigits source start.val).length + 1) fraction
  change state.first.val = positions.head?.getD Usize.max at first
  cases head : positions.head? with
  | none =>
    rw [head] at first
    exact False.elim (nonzero (UScalar.eq_of_val_eq (by simpa [core.num.Usize.MAX] using first)))
  | some position =>
    have member : position ∈ positions := List.mem_of_head? head
    rw [head] at first
    change state.first.val = position at first
    rcases List.mem_append.mp member with left | right
    · exact first ▸ (nonzeroPositions_mem left).1
    · have forward := (nonzeroPositions_mem right).1
      omega

private theorem successful_mantissa_spec {source : Slice U8} {start : Usize} {state : lex.Mantissa}
    (scanned : lex.scan_mantissa source start = ok (.Ok state)) :
    MantissaScanResult source start (.Ok state) := by
  have semantic := scan_mantissa_spec source start
  rwa [scanned, WP.spec_ok] at semantic

private theorem mantissa_ends_after_significant_digits {source : Slice U8} {start : Usize}
    {state : lex.Mantissa} (semantic : MantissaScanResult source start (.Ok state))
    (nonzero : state.first ≠ core.num.Usize.MAX) : state.last.val < state.end.val := by
  obtain ⟨fraction, _, _, point, ending, _, first, last⟩ := semantic
  let integer := integerDigits source start.val
  let positions := nonzeroPositions start.val integer ++
    nonzeroPositions (start.val + integer.length + 1) fraction
  change state.first.val = positions.head?.getD Usize.max at first
  change state.last.val = positions.getLast?.getD start.val at last
  change state.end.val = start.val + integer.length +
    (if fraction.isEmpty then 0 else fraction.length + 1) at ending
  have nonempty : positions ≠ [] := by
    intro empty
    exact nonzero (UScalar.eq_of_val_eq (by simpa [empty, core.num.Usize.MAX] using first))
  rw [List.getLast?_eq_some_getLast nonempty] at last
  have member : state.last.val ∈ positions := last ▸ List.getLast_mem nonempty
  rcases List.mem_append.mp member with inInteger | inFraction
  · have before := (nonzeroPositions_mem inInteger).2
    change state.last.val < start.val + integer.length at before
    change state.point.val = start.val + integer.length at point
    have offset : state.point.val ≤ state.end.val := by
      rw [point]
      omega
    omega
  · have before := (nonzeroPositions_mem inFraction).2
    change state.last.val < start.val + integer.length + 1 + fraction.length at before
    have present : fraction.isEmpty = false := by
      cases fraction with
      | nil => simp [nonzeroPositions] at inFraction
      | cons _ _ => rfl
    simp only [present, Bool.false_eq_true, ↓reduceIte] at ending
    omega

theorem NumberRangeWork.span_bound {source : Slice U8} {mantissa : lex.Mantissa}
    {adjusted : I128} {visits pairs : Nat}
    (work : NumberRangeWork source mantissa adjusted visits pairs) :
    pairs ≤ mantissa.last.val + 1 - mantissa.first.val := by
  cases work with
  | noComparison => exact Nat.zero_le _
  | lower _ run _ compared => exact compared.bounds.1.trans run.length_le_interval
  | upper _ run _ compared => exact compared.bounds.1.trans run.length_le_interval

/-- The recursive work of any success or JSON refusal is bounded by the
remaining source length. Fixed wrapper reads are outside these loop counts. -/
theorem scan_number_work {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Number fictionet_proto_json.Error}
    (scanned : lex.scan_number source start = ok result) :
    ∃ visits reads, NumberScanWork source start result visits reads ∧
      visits ≤ 4 * (source.length - start.val + 1) ∧ reads ≤ 5 * (source.length - start.val) := by
  cases scan_number_phases scanned with
  | noStart outside =>
    exact ⟨0, 0, .noStart outside, Nat.zero_le _, Nat.zero_le _⟩
  | mantissaRefused position mantissa =>
    obtain ⟨visits, reads, work, visitBound, readBound⟩ := scan_mantissa_loop_work mantissa
    have forward := position.1
    exact ⟨visits, reads, .mantissaRefused mantissa work, by omega, by omega⟩
  | exponentRefused position mantissa exponent =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    obtain ⟨mv, mr, mantissaWork, mvBound, mrBound⟩ := scan_mantissa_loop_work mantissa
    obtain ⟨ev, er, exponentWork, evBound, erBound⟩ := scan_exponent_loop_work exponent
    exact ⟨_, _, .exponentRefused mantissa exponent mantissaWork exponentWork, by omega, by omega⟩
  | zero position mantissa exponent zero ending =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    obtain ⟨mv, mr, mantissaWork, mvBound, mrBound⟩ := scan_mantissa_loop_work mantissa
    obtain ⟨ev, er, exponentWork, evBound, erBound⟩ := scan_exponent_loop_work exponent
    exact ⟨_, _, .zero mantissa exponent zero ending mantissaWork exponentWork, by omega, by omega⟩
  | nonzero position mantissa exponent nonzero finished =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    have first := mantissa_starts_before_significant_digits semantic nonzero
    obtain ⟨mv, mr, mantissaWork, mvBound, mrBound⟩ := scan_mantissa_loop_work mantissa
    obtain ⟨ev, er, exponentWork, evBound, erBound⟩ := scan_exponent_loop_work exponent
    obtain ⟨_, _, rv, pairs, ranged, rangeWork, pairBound, rvBound, _⟩ :=
      finish_nonzero_range_work mantissa nonzero finished
    exact ⟨_, _, .nonzero mantissa exponent nonzero finished mantissaWork exponentWork ranged rangeWork,
      by omega, by omega⟩

/-- Successful number work can be charged to the consumed number span, with
the additive constant covering terminal checks and digit lookahead. -/
theorem scan_number_success_work {source : Slice U8} {start : Usize} {number : lex.Number}
    (scanned : lex.scan_number source start = ok (.Ok number)) :
    ∃ visits reads, NumberScanWork source start (.Ok number) visits reads ∧
      visits ≤ 4 * (number.end.val - start.val + 1) ∧ reads ≤ 5 * (number.end.val - start.val + 1) := by
  cases scan_number_phases scanned with
  | zero position mantissa exponent zero ending =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    have expSemantic := scan_exponent_spec source _ endBound
    rw [exponent, WP.spec_ok] at expSemantic
    have expForward := (expSemantic.end_bound endBound).1
    obtain ⟨mv, mr, mantissaWork, _, _, mb⟩ := scan_mantissa_loop_bounds mantissa
    obtain ⟨ev, er, exponentWork, _, _, eb⟩ := scan_exponent_loop_bounds exponent
    obtain ⟨mvBound, mrBound⟩ := mb _ rfl
    obtain ⟨evBound, erBound⟩ := eb _ rfl
    exact ⟨_, _, .zero mantissa exponent zero ending mantissaWork exponentWork, by
      rw [ending]; omega, by rw [ending]; omega⟩
  | nonzero position mantissa exponent nonzero finished =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    have first := mantissa_starts_before_significant_digits semantic nonzero
    have last := mantissa_ends_after_significant_digits semantic nonzero
    have expSemantic := scan_exponent_spec source _ endBound
    rw [exponent, WP.spec_ok] at expSemantic
    have expForward := (expSemantic.end_bound endBound).1
    obtain ⟨mv, mr, mantissaWork, _, _, mb⟩ := scan_mantissa_loop_bounds mantissa
    obtain ⟨ev, er, exponentWork, _, _, eb⟩ := scan_exponent_loop_bounds exponent
    obtain ⟨mvBound, mrBound⟩ := mb _ rfl
    obtain ⟨evBound, erBound⟩ := eb _ rfl
    obtain ⟨_, _, rv, pairs, ranged, rangeWork, _, rvBound, _⟩ :=
      finish_nonzero_range_work mantissa nonzero finished
    have pairBound := rangeWork.span_bound
    have ending := nonzero_end finished
    exact ⟨_, _, .nonzero mantissa exponent nonzero finished mantissaWork exponentWork ranged rangeWork,
      by rw [ending]; omega, by rw [ending]; omega⟩

end JsonProtoSpec
