module

public import JsonProofs.Record.Lex.Number
public import JsonProofs.Effect.Lex.Byte
public import FictionetProtoJson.Groups.lex_Mantissa_observe
public import FictionetProtoJson.Groups.lex_Mantissa_scan_digits_loop
public import FictionetProtoJson.Groups.lex_scan_mantissa
import all FictionetProtoJson.Groups.lex_Mantissa_observe
import all FictionetProtoJson.Groups.lex_Mantissa_scan_digits_loop
import all FictionetProtoJson.Groups.lex_scan_mantissa

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

/-- Outcome of `lex.Mantissa.scan_digits` over a maximal consecutive decimal run. -/
structure ScanDigitsOk (state : lex.Mantissa) (source : Slice U8) (result : lex.Mantissa) : Prop where
  endEq : result.end.val = state.end.val + (exponentDigits source state.end.val).length
  within : result.end.val ≤ source.length
  pointEq : result.point = state.point
  offsets :
    let nonzeros := nonzeroPositions state.end.val (exponentDigits source state.end.val)
    MantissaOffsets result
      (if state.first = core.num.Usize.MAX then nonzeros.head?.getD state.first.val else state.first.val)
      (nonzeros.getLast?.getD state.last.val)

theorem observe_digit (state : lex.Mantissa) (digit : U8)
    (room : state.end.val < Usize.max) :
    WP.spec (lex.Mantissa.observe state digit) (fun next =>
      next.end.val = state.end.val + 1 ∧ next.point = state.point ∧
      MantissaOffsets next
        (if digit ≠ 48#u8 ∧ state.first = core.num.Usize.MAX then state.end.val else state.first.val)
        (if digit = 48#u8 then state.last.val else state.end.val)) := by
  unfold lex.Mantissa.observe
  by_cases zero : digit = 48#u8 <;> by_cases unset : state.first = core.num.Usize.MAX <;>
    simp [zero, unset, bne_iff_ne] <;>
    apply WP.spec_bind (Usize.add_spec (x := state.end) (y := 1#usize) (by scalar_tac)) <;>
    intro ending step <;> simp [step, MantissaOffsets]

private theorem digit_run_offsets (state next : lex.Mantissa) (digit : U8) (tail : List Nat)
    (bound : state.end.val < Usize.max)
    (nextOffsets : MantissaOffsets next
      (if digit ≠ 48#u8 ∧ state.first = core.num.Usize.MAX then state.end.val else state.first.val)
      (if digit = 48#u8 then state.last.val else state.end.val)) :
    let nonzeros := if digit = 48#u8 then tail else state.end.val :: tail
    (if next.first = core.num.Usize.MAX then tail.head?.getD next.first.val else next.first.val) =
      (if state.first = core.num.Usize.MAX then nonzeros.head?.getD state.first.val else state.first.val) ∧
    tail.getLast?.getD next.last.val = nonzeros.getLast?.getD state.last.val := by
  dsimp only
  obtain ⟨first, last⟩ := nextOffsets
  by_cases zero : digit = 48#u8 <;> by_cases unset : state.first = core.num.Usize.MAX
  · have same : next.first = state.first := UScalar.eq_of_val_eq (by simpa [zero] using first)
    simp [zero, same, last]
  · have same : next.first = state.first := UScalar.eq_of_val_eq (by simpa [zero] using first)
    simp [zero, same, last]
  · have set : next.first ≠ core.num.Usize.MAX := by
      intro equal
      simp [zero, unset, equal, core.num.Usize.MAX] at first
      omega
    cases tail <;> simp [zero, unset, set, first, last, List.getLast?_eq_some_getLast]
  · have same : next.first = state.first := UScalar.eq_of_val_eq (by simpa [unset] using first)
    cases tail <;> simp [zero, unset, same, last, List.getLast?_eq_some_getLast]

/-- The translated loop reads the maximal consecutive decimal run. Its
first and last nonzero offsets are the extrema of that run together with
the offsets already recorded by the caller. -/
theorem scan_digits_spec (state : lex.Mantissa) (source : Slice U8)
    (inBounds : state.end.val ≤ source.length) :
    WP.spec (lex.Mantissa.scan_digits state source) (ScanDigitsOk state source) := by
  unfold lex.Mantissa.scan_digits
  let pack : Usize × Usize × Usize × Usize → lex.Mantissa
    | (first, last, point, ending) => lex.Mantissa.mk first last point ending
  apply WP.spec_bind (Pₘ := fun fields => ScanDigitsOk state source (pack fields))
  · induction rank : source.length - state.end.val using Nat.strong_induction_on generalizing state with
    | h remaining ih =>
      rw [lex.Mantissa.scan_digits_loop]
      simp only [UScalar.lt_equiv, Slice.len_val]
      split
      · rename_i inside
        apply WP.spec_bind (Slice.index_usize_spec source state.end inside)
        intro digit read
        have suffix : source.val.drop state.end.val = digit :: source.val.drop (state.end.val + 1) := by
          rw [List.drop_eq_getElem_cons inside, read]
        rw [lexerDecimalDigit, bind_ok]
        change WP.spec (if decimalOctet digit then _ else _) _
        by_cases decimal : decimalOctet digit = true
        · simp only [decimal, ↓reduceIte]
          have room : state.end.val < Usize.max := Nat.lt_of_lt_of_le inside source.length_ineq
          apply WP.spec_bind (observe_digit state digit room)
          intro next checked
          obtain ⟨advance, point, offsets⟩ := checked
          have smaller : source.length - next.end.val < remaining := by
            change state.end.val < source.length at inside
            omega
          apply WP.spec_mono (ih _ smaller next (by omega) rfl)
          intro fields result
          have digits : exponentDigits source state.end.val = digit :: exponentDigits source next.end.val := by
            simp only [exponentDigits, suffix, advance, List.takeWhile_cons, decimal, ↓reduceIte]
          have offsetsEq := digit_run_offsets state next digit
            (nonzeroPositions next.end.val (exponentDigits source next.end.val)) room offsets
          have ending := result.endEq
          have bounded := result.within
          have samePoint := result.pointEq
          obtain ⟨firstEq, lastEq⟩ := result.offsets
          refine {
            endEq := by rw [digits]; simp only [List.length_cons]; omega
            within := bounded
            pointEq := samePoint.trans point
            offsets := by
              rw [digits, nonzeroPositions, ← advance]
              exact ⟨firstEq.trans offsetsEq.1, lastEq.trans offsetsEq.2⟩
          }
        · have empty : exponentDigits source state.end.val = [] := by
            simp [exponentDigits, suffix, decimal]
          simp only [decimal, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact {
            endEq := by simp [pack, empty]
            within := by simpa [pack] using inBounds
            pointEq := rfl
            offsets := by simp [pack, empty, nonzeroPositions, MantissaOffsets]
          }
      · rename_i outside
        have empty : exponentDigits source state.end.val = [] := by
          simp [exponentDigits, List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)]
        simp only [WP.spec_ok]
        exact {
          endEq := by simp [pack, empty]
          within := by simpa [pack] using inBounds
          pointEq := rfl
          offsets := by simp [pack, empty, nonzeroPositions, MantissaOffsets]
        }
  · rintro ⟨first, last, point, ending⟩ result
    change WP.spec (ok (pack (first, last, point, ending))) _
    rwa [WP.spec_ok]

private structure IntegerTailOk (source : Slice U8) (start : Usize) (result : lex.Mantissa) : Prop where
  endEq : result.end.val = start.val + (integerDigits source start.val).length
  advances : start.val < result.end.val
  within : result.end.val ≤ source.length
  offsets : MantissaOffsets result
    ((nonzeroPositions start.val (integerDigits source start.val)).head?.getD Usize.max)
    ((nonzeroPositions start.val (integerDigits source start.val)).getLast?.getD start.val)

private theorem scan_integer_tail (source : Slice U8) (start : Usize) (digit : U8)
    (inside : start.val < source.length)
    (head : source.val[start.val]? = some digit) (decimal : decimalOctet digit = true) :
    WP.spec (do
      let seen ← lex.Mantissa.observe (lex.Mantissa.mk core.num.Usize.MAX start start start) digit
      if digit != 48#u8 then lex.Mantissa.scan_digits seen source else ok seen)
      (IntegerTailOk source start) := by
  have room := Nat.lt_of_lt_of_le inside source.length_ineq
  apply WP.spec_bind (observe_digit _ digit room)
  intro seen checked
  obtain ⟨advance, _, first, last⟩ := checked
  change seen.end.val = start.val + 1 at advance
  have seenBound : seen.end.val ≤ source.length := by omega
  have tail := decimal_run_head source start.val digit head
  by_cases zero : digit = 48#u8
  · simp only [zero, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, WP.spec_ok]
    exact {
      endEq := by simp [integerDigits, head, zero, advance]
      advances := by omega
      within := seenBound
      offsets := ⟨by simpa [integerDigits, head, zero, nonzeroPositions] using first,
        by simpa [integerDigits, head, zero, nonzeroPositions] using last⟩
    }
  · have seenFirst : seen.first.val = start.val := by simpa [zero] using first
    have seenLast : seen.last.val = start.val := by simpa [zero] using last
    have set : seen.first ≠ core.num.Usize.MAX := by
      intro equal
      simp [equal, core.num.Usize.MAX] at seenFirst
      omega
    have digits : integerDigits source start.val = digit :: exponentDigits source seen.end.val := by
      simpa [integerDigits, head, zero, decimal, advance] using tail
    rw [ite_eq_left (bne_iff_ne.mpr zero)]
    apply WP.spec_mono (scan_digits_spec seen source seenBound)
    intro result scanned
    have ending := scanned.endEq
    have bounded := scanned.within
    obtain ⟨firstResult, lastResult⟩ := scanned.offsets
    exact {
      endEq := by rw [digits, List.length_cons]; omega
      advances := by omega
      within := bounded
      offsets := by
        rw [digits, nonzeroPositions, ite_eq_right zero, ← advance]
        exact ⟨by simpa [set, seenFirst] using firstResult,
          by simpa [seenLast, List.getLast?_cons] using lastResult⟩
    }

private theorem whole_mantissa (source : Slice U8) (start : Usize)
    (state : lex.Mantissa)
    (ending : state.end.val = start.val + (integerDigits source start.val).length)
    (advances : start.val < state.end.val) (bounded : state.end.val ≤ source.length)
    (offsets : MantissaOffsets state
      ((nonzeroPositions start.val (integerDigits source start.val)).head?.getD Usize.max)
      ((nonzeroPositions start.val (integerDigits source start.val)).getLast?.getD start.val))
    (noPoint : source.val[state.end.val]? ≠ some 46#u8) :
    MantissaScanResult source start (.Ok {state with point := state.end}) := by
  have nonempty : integerDigits source start.val ≠ [] := by
    intro empty
    rw [empty, List.length_nil, Nat.add_zero] at ending
    omega
  have fracNone : fractionDigits source (start.val + (integerDigits source start.val).length) = some [] := by
    rw [← ending]; simp [fractionDigits, noPoint]
  have fracEq : scannedFraction source start = [] := by
    simp [scannedFraction, fracNone]
  exact {
    integerNonempty := nonempty
    fractionRead := by rw [fracEq]; exact fracNone
    pointEq := ending
    endEq := by simpa [fracEq] using ending
    within := bounded
    offsets := by simpa [fracEq, nonzeroPositions, MantissaOffsets] using offsets
  }

private theorem source_get_none (source : Slice U8) (start : Usize)
    (outside : source.length ≤ start.val) : source.val[start.val]? = none :=
  List.getElem?_eq_none outside

/-- The translated mantissa reads the RFC's integer and optional fraction
and records their exact boundaries and nonzero endpoints. It returns a
syntax error exactly when either required digit run is missing. -/
theorem scan_mantissa_spec (source : Slice U8) (start : Usize) :
    WP.spec (lex.scan_mantissa source start) (MantissaScanResult source start) := by
  unfold lex.scan_mantissa
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside]
    let digit := source.val[start.val]
    have read : source.val[start.val]? = some digit := List.getElem?_eq_getElem inside
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lexerDecimalDigit]
    change WP.spec (if decimalOctet digit then _ else _) _
    by_cases decimal : decimalOctet digit = true
    · simp only [decimal, ↓reduceIte]
      rw [← Std.bind_assoc]
      apply WP.spec_bind (scan_integer_tail source start digit inside read decimal)
      intro whole facts
      have ending := facts.endEq
      have advances := facts.advances
      have bounded := facts.within
      have offsets := facts.offsets
      by_cases endOfSource : whole.end = Slice.len source
      · rw [ite_eq_left endOfSource, WP.spec_ok]
        have atEnd : source.length ≤ whole.end.val := by scalar_tac
        exact whole_mantissa source start whole ending advances bounded offsets
          (by rw [source_get_none source whole.end atEnd]; simp)
      · rw [ite_eq_right endOfSource]
        have pointInside : whole.end.val < source.length := by
          have notEqual : whole.end.val ≠ source.length := by
            intro same
            apply endOfSource
            exact UScalar.eq_of_val_eq (by simpa using same)
          omega
        apply WP.spec_bind (Slice.index_usize_spec source whole.end pointInside)
        intro marker markerRead
        have head : source.val[whole.end.val]? = some marker := by
          rw [List.getElem?_eq_getElem pointInside, markerRead]
        by_cases point : marker = 46#u8
        · rw [ite_eq_right (fun bne => (bne_iff_ne.mp bne) point)]
          have room := Nat.lt_of_lt_of_le pointInside source.length_ineq
          apply WP.spec_bind (Usize.add_spec (x := whole.end) (y := 1#usize) (by scalar_tac))
          intro fractionStart step
          have next : fractionStart.val = whole.end.val + 1 := step
          have dot : source.val[whole.end.val]? = some 46#u8 := head.trans (congrArg some point)
          have integerPresent : integerDigits source start.val ≠ [] := by
            intro empty
            rw [empty, List.length_nil, Nat.add_zero] at ending
            omega
          by_cases hasByte : fractionStart.val < source.length
          · rw [lexerByteInBounds source fractionStart hasByte]
            let first := source.val[fractionStart.val]
            have fractionRead : source.val[fractionStart.val]? = some first :=
              List.getElem?_eq_getElem hasByte
            simp only [bind_ok]
            change WP.spec (if decimalOctet first then _ else _) _
            have digitsHead := decimal_run_head source fractionStart.val first fractionRead
            by_cases decimalFirst : decimalOctet first = true
            · simp only [decimalFirst, ↓reduceIte]
              apply WP.spec_bind (scan_digits_spec
                {whole with point := whole.end, «end» := fractionStart} source (by exact Nat.le_of_lt hasByte))
              intro result checked
              have stop := checked.endEq
              have within := checked.within
              have pointEq := checked.pointEq
              obtain ⟨firstEq, lastEq⟩ := checked.offsets
              dsimp only at stop pointEq firstEq lastEq
              rw [WP.spec_ok]
              let digits := exponentDigits source fractionStart.val
              have digitsPresent : digits ≠ [] := by
                simpa [digits, decimalFirst] using congrArg List.isEmpty digitsHead
              have digitsEq : fractionDigits source whole.end.val = some digits := by
                unfold fractionDigits
                rw [ite_eq_left dot, ← next]
                cases hd : exponentDigits source fractionStart.val with
                | nil => exact (digitsPresent hd).elim
                | cons => simp [digits, hd]
              have fracRead : fractionDigits source (start.val + (integerDigits source start.val).length) = some digits := by
                simpa only [← ending] using digitsEq
              have fracEq : scannedFraction source start = digits := by
                simp [scannedFraction, fracRead]
              refine {
                integerNonempty := integerPresent
                fractionRead := by rw [fracEq]; exact fracRead
                pointEq := congrArg UScalar.val pointEq |>.trans ending
                endEq := ?_
                within := within
                offsets := ?_
              }
              · rw [fracEq]
                have notEmpty : digits.isEmpty = false := List.isEmpty_eq_false_iff.mpr digitsPresent
                simp only [notEmpty, Bool.false_eq_true, ↓reduceIte, ← ending]
                change result.end.val = whole.end.val + (digits.length + 1)
                change result.end.val = fractionStart.val + digits.length at stop
                omega
              · rw [fracEq, ← ending, ← next]
                obtain ⟨integerFirst, integerLast⟩ := offsets
                let left := nonzeroPositions start.val (integerDigits source start.val)
                let right := nonzeroPositions fractionStart.val digits
                change MantissaOffsets result ((left ++ right).head?.getD Usize.max)
                  ((left ++ right).getLast?.getD start.val)
                refine ⟨?_, ?_⟩
                · have unset : whole.first = core.num.Usize.MAX ↔ left = [] := by
                    constructor
                    · intro equal
                      cases leftEq : left with
                      | nil => rfl
                      | cons position tail =>
                        have member : position ∈ nonzeroPositions start.val (integerDigits source start.val) := by
                          change position ∈ left
                          simp [leftEq]
                        have lt := (nonzeroPositions_mem member).2
                        change whole.first.val = left.head?.getD Usize.max at integerFirst
                        simp [equal, leftEq, core.num.Usize.MAX] at integerFirst
                        have total := source.length_ineq
                        omega
                    · intro empty
                      apply UScalar.eq_of_val_eq
                      change whole.first.val = left.head?.getD Usize.max at integerFirst
                      simpa [empty, core.num.Usize.MAX] using integerFirst
                  change result.first.val = (if whole.first = core.num.Usize.MAX then
                    right.head?.getD whole.first.val else whole.first.val) at firstEq
                  change whole.first.val = left.head?.getD Usize.max at integerFirst
                  cases l : left with
                  | nil => simpa [l, unset, integerFirst] using firstEq
                  | cons => simpa [l, unset, integerFirst] using firstEq
                · change result.last.val = right.getLast?.getD whole.last.val at lastEq
                  change whole.last.val = left.getLast?.getD start.val at integerLast
                  rw [lastEq, integerLast, List.getLast?_append]
                  cases right.getLast? <;> rfl
            · simp only [decimalFirst, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              have none : fractionDigits source whole.end.val = none := by
                simp [fractionDigits, dot, ← next, digitsHead, decimalFirst]
              exact ⟨rfl, Or.inr (by simpa only [← ending] using none)⟩
          · have outside : source.length ≤ fractionStart.val := Nat.le_of_not_gt hasByte
            rw [lexerByteOutOfBounds source fractionStart outside]
            have none : fractionDigits source whole.end.val = none := by
              simp [fractionDigits, dot, ← next, exponentDigits, List.drop_eq_nil_of_le outside]
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              MantissaScanResult, ← ending, none]
        · simp [bne_iff_ne, point]
          exact whole_mantissa source start whole ending advances bounded offsets
            (by simpa [head] using point)
    · simp only [decimal, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have empty : integerDigits source start.val = [] := by
        have nonzero : digit ≠ 48#u8 := by
          intro equality
          rw [equality] at decimal
          exact decimal (by decide)
        simp [integerDigits, read, nonzero, decimal_run_head source start.val digit read, decimal]
      exact ⟨rfl, Or.inl empty⟩
  · have outside : source.length ≤ start.val := Nat.le_of_not_gt inside
    rw [lexerByteOutOfBounds source start outside]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, MantissaScanResult,
      integerDigits, source_get_none source start outside, exponentDigits, List.drop_eq_nil_of_le outside]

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

/-- Witness of recursive work for a single `lex.Mantissa.scan_digits` run. -/
structure MantissaDigitWork (source : Slice U8) (state : lex.Mantissa) where
  final : lex.Mantissa
  visits : Nat
  reads : Nat
  run : lex.Mantissa.scan_digits state source = ok final
  work : DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe state final visits reads

/-- The translated mantissa digit loop has a trace with exact visit and
source-read counts. The scanner may use it for either mantissa run. -/
theorem mantissa_digit_loop_work (source : Slice U8) (state : lex.Mantissa) :
    Nonempty (MantissaDigitWork source state) := by
  obtain ⟨final, visits, reads, work⟩ := digit_loop_witness source lex.Mantissa.end lex.Mantissa.observe
    (fun _ => True) lexerDecimalDigit (by
      intro current octet _ inside _
      apply WP.spec_mono (observe_digit current octet (inside.trans_le source.length_ineq))
      intro next checked
      exact ⟨trivial, checked.1⟩) state trivial
  exact ⟨{
    final := final
    visits := visits
    reads := reads
    run := work.mantissa_result
    work := work
  }⟩

private theorem mantissa_work_of_return {source : Slice U8} {before after : lex.Mantissa}
    (scanned : lex.Mantissa.scan_digits before source = ok after) :
    ∃ visits reads, DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe before after visits reads := by
  obtain ⟨found⟩ := mantissa_digit_loop_work source before
  cases ok_injective (found.run.symm.trans scanned)
  exact ⟨found.visits, found.reads, found.work⟩

/-- The optional integer-tail loop operates on the mantissa after the first
digit. A leading zero goes directly to the fraction check. -/
inductive IntegerTailWork (source : Slice U8) (head : U8) (first last : lex.Mantissa) :
    Nat → Nat → Prop where
  | zero (zeroHead : head = 48#u8) (same : first = last) : IntegerTailWork source head first last 0 0
  | scanned (nonzeroHead : head ≠ 48#u8)
      (trace : DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe first last visits reads) :
      IntegerTailWork source head first last visits reads

private structure IntegerTailBounds (source : Slice U8) (head : U8) (first last : lex.Mantissa) where
  visits : Nat
  reads : Nat
  work : IntegerTailWork source head first last visits reads
  forward : first.end.val ≤ last.end.val
  bounded : last.end.val ≤ source.length
  visitBound : visits ≤ last.end.val - first.end.val + 1
  readBound : reads ≤ source.length - first.end.val
  readVisits : reads ≤ visits

private theorem integer_tail_work {source : Slice U8} {head : U8} {first last : lex.Mantissa}
    (scanned : (if head != 48#u8 then lex.Mantissa.scan_digits first source else ok first) = ok last)
    (inside : first.end.val ≤ source.length) :
    Nonempty (IntegerTailBounds source head first last) := by
  by_cases zero : head = 48#u8
  · simp [zero] at scanned
    cases scanned
    exact ⟨{
      visits := 0
      reads := 0
      work := .zero zero rfl
      forward := Nat.le_refl _
      bounded := inside
      visitBound := Nat.zero_le _
      readBound := Nat.zero_le _
      readVisits := Nat.le_refl _
    }⟩
  · rw [ite_eq_left (bne_iff_ne.mpr zero)] at scanned
    obtain ⟨visits, reads, work⟩ := mantissa_work_of_return scanned
    have counted := work.counts inside
    have visitsEq := counted.visitsEq
    have readsEq := counted.readsEq
    exact ⟨{
      visits := visits
      reads := reads
      work := .scanned zero work
      forward := counted.forward
      bounded := counted.bounded
      visitBound := by omega
      readBound := counted.readsBound
      readVisits := by split at readsEq <;> omega
    }⟩

/-- Recursive mantissa work is either absent, an integer-tail run, or an
integer-tail run followed by a fraction run. The integer trace survives a
missing or invalid first fraction digit. -/
inductive MantissaLoopWork (source : Slice U8) (start : Usize) :
    Nat → Nat → Prop where
  | noDigit : MantissaLoopWork source start 0 0
  | integer (observed : lex.Mantissa.observe (lex.Mantissa.mk core.num.Usize.MAX start start start) head = ok first)
      (tail : IntegerTailWork source head first last visits reads) :
      MantissaLoopWork source start visits reads
  | fraction (observed : lex.Mantissa.observe (lex.Mantissa.mk core.num.Usize.MAX start start start) head = ok first)
      (tail : IntegerTailWork source head first last integerVisits integerReads)
      (dotAdvance : last.end + 1#usize = ok afterDot)
      (fraction : DigitLoopWork source lex.Mantissa.end lex.Mantissa.observe
        { last with point := last.end, «end» := afterDot } final fractionVisits fractionReads) :
      MantissaLoopWork source start (integerVisits + fractionVisits) (integerReads + fractionReads)

/-- Loop visit and read bounds for `lex.scan_mantissa`. -/
structure MantissaLoopBounds (source : Slice U8) (start : Usize)
    (result : core.result.Result lex.Mantissa fictionet_proto_json.Error) where
  visits : Nat
  reads : Nat
  work : MantissaLoopWork source start visits reads
  visitBound : visits ≤ 2 * (source.length - start.val + 1)
  readBound : reads ≤ 2 * (source.length - start.val)
  successBound : ∀ state, result = .Ok state → visits ≤ 2 * (state.end.val - start.val + 1) ∧ reads ≤ visits

/-- This inverts the translated mantissa wrapper, including syntax
refusals. The counts include the ending lookahead in each entered loop. -/
theorem scan_mantissa_loop_bounds {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Mantissa fictionet_proto_json.Error}
    (scanned : lex.scan_mantissa source start = ok result) :
    Nonempty (MantissaLoopBounds source start result) := by
  unfold lex.scan_mantissa at scanned
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside] at scanned
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at scanned
    obtain ⟨decimal, _, scanned⟩ := (bind_returns _ _ _).mp scanned
    split at scanned
    · obtain ⟨first, observed, scanned⟩ := (bind_returns _ _ _).mp scanned
      obtain ⟨expected, returned, obsSpec⟩ := ok_value
        (observe_digit (lex.Mantissa.mk core.num.Usize.MAX start start start) source.val[start.val]
          (inside.trans_le source.length_ineq))
      have firstEnd := obsSpec.1
      cases ok_injective (returned.symm.trans observed)
      obtain ⟨last, swept, scanned⟩ := (bind_returns _ _ _).mp scanned
      have firstBound : first.end.val ≤ source.length := by
        change first.end.val = start.val + 1 at firstEnd
        omega
      obtain ⟨tail⟩ := integer_tail_work swept firstBound
      have forward := tail.forward
      have lastBound := tail.bounded
      have integerVisitBound := tail.visitBound
      have integerReadBound := tail.readBound
      have integerReadVisits := tail.readVisits
      have integerBudget : tail.visits ≤ 2 * (source.length - start.val + 1) ∧
          tail.reads ≤ 2 * (source.length - start.val) := by
        change first.end.val = start.val + 1 at firstEnd
        omega
      split at scanned
      · refine ⟨{
          visits := tail.visits
          reads := tail.reads
          work := .integer observed tail.work
          visitBound := integerBudget.1
          readBound := integerBudget.2
          successBound := ?_
        }⟩
        intro state resultEq
        rw [resultEq] at scanned
        cases ok_injective scanned
        refine ⟨?_, integerReadVisits⟩
        change first.end.val = start.val + 1 at firstEnd
        dsimp only
        omega
      · obtain ⟨_, _, scanned⟩ := (bind_returns _ _ _).mp scanned
        split at scanned
        · refine ⟨{
            visits := tail.visits
            reads := tail.reads
            work := .integer observed tail.work
            visitBound := integerBudget.1
            readBound := integerBudget.2
            successBound := ?_
          }⟩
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
            refine ⟨{
              visits := tail.visits
              reads := tail.reads
              work := .integer observed tail.work
              visitBound := integerBudget.1
              readBound := integerBudget.2
              successBound := ?_
            }⟩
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
              have counted := fraction.counts fractionInside.le
              have fractionForward := counted.forward
              have fractionEnd := counted.bounded
              have fractionVisitEq := counted.visitsEq
              have fractionReadEq := counted.readsEq
              have fractionReadBound := counted.readsBound
              dsimp only at fractionForward fractionVisitEq fractionReadEq fractionReadBound
              change first.end.val = start.val + 1 at firstEnd
              refine ⟨{
                visits := tail.visits + fractionVisits
                reads := tail.reads + fractionReads
                work := .fraction observed tail.work dotAdvance fraction
                visitBound := by omega
                readBound := by omega
                successBound := ?_
              }⟩
              intro state resultEq
              rw [resultEq] at finalRead
              cases ok_injective finalRead
              constructor
              · omega
              · split at fractionReadEq <;> omega
            · refine ⟨{
                visits := tail.visits
                reads := tail.reads
                work := .integer observed tail.work
                visitBound := integerBudget.1
                readBound := integerBudget.2
                successBound := ?_
              }⟩
              intro state resultEq
              rw [resultEq] at scanned
              cases ok_injective scanned
    · exact ⟨{
        visits := 0
        reads := 0
        work := .noDigit
        visitBound := Nat.zero_le _
        readBound := Nat.zero_le _
        successBound := fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
      }⟩
  · exact ⟨{
      visits := 0
      reads := 0
      work := .noDigit
      visitBound := Nat.zero_le _
      readBound := Nat.zero_le _
      successBound := fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
    }⟩

end JsonProtoSpec
