module

public import JsonProofs.Lemmas.ExponentScan
public import FictionetProtoJson.Groups.lex_Mantissa_observe

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Source offsets of the nonzero digits of a consecutive decimal run. -/
def nonzeroPositions (start : Nat) : List U8 → List Nat
  | [] => []
  | digit :: tail =>
    if digit = 48#u8 then nonzeroPositions (start + 1) tail
    else start :: nonzeroPositions (start + 1) tail

theorem nonzeroPositions_mem {start : Nat} {digits : List U8} {position : Nat}
    (member : position ∈ nonzeroPositions start digits) :
    start ≤ position ∧ position < start + digits.length := by
  induction digits generalizing start with
  | nil => simp [nonzeroPositions] at member
  | cons digit tail ih =>
    by_cases zero : digit = 48#u8
    · have inside := ih (start := start + 1) (by simpa [nonzeroPositions, zero] using member)
      simp only [List.length_cons]
      omega
    · simp only [nonzeroPositions, zero, ↓reduceIte, List.mem_cons] at member
      rcases member with rfl | later
      · simp
      · have inside := ih later
        simp only [List.length_cons]
        omega

/-- The mantissa stores the earliest and latest nonzero source offsets. The
machine maximum denotes the absence of a first nonzero digit. -/
def MantissaOffsets (state : lex.Mantissa) (first last : Nat) : Prop :=
  state.first.val = first ∧ state.last.val = last

private theorem observe_digit (state : lex.Mantissa) (digit : U8)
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
    WP.spec (lex.Mantissa.scan_digits state source) (fun result =>
      let digits := exponentDigits source state.end.val
      let nonzeros := nonzeroPositions state.end.val digits
      result.end.val = state.end.val + digits.length ∧ result.end.val ≤ source.length ∧
      result.point = state.point ∧ MantissaOffsets result
        (if state.first = core.num.Usize.MAX then nonzeros.head?.getD state.first.val else state.first.val)
        (nonzeros.getLast?.getD state.last.val)) := by
  unfold lex.Mantissa.scan_digits
  let pack (fields : Usize × Usize × Usize × Usize) : lex.Mantissa :=
    ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2⟩
  apply WP.spec_bind (Pₘ := fun fields =>
    let digits := exponentDigits source state.end.val
    let nonzeros := nonzeroPositions state.end.val digits
    (pack fields).end.val = state.end.val + digits.length ∧ (pack fields).end.val ≤ source.length ∧
    (pack fields).point = state.point ∧ MantissaOffsets (pack fields)
      (if state.first = core.num.Usize.MAX then nonzeros.head?.getD state.first.val else state.first.val)
      (nonzeros.getLast?.getD state.last.val))
  · induction rank : source.length - state.end.val using Nat.strong_induction_on generalizing state with
    | h remaining ih =>
      rw [lex.Mantissa.scan_digits_loop]
      dsimp only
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
          rw [digits, nonzeroPositions, ← advance]
          obtain ⟨first, last⟩ := digit_run_offsets state next digit
            (nonzeroPositions next.end.val (exponentDigits source next.end.val)) room offsets
          obtain ⟨ending, bounded, samePoint, firstEq, lastEq⟩ := result
          refine ⟨?_, bounded, samePoint.trans point, firstEq.trans first, lastEq.trans last⟩
          simp only [List.length_cons]
          omega
        · have empty : exponentDigits source state.end.val = [] := by
            simp [exponentDigits, suffix, decimal]
          simp [decimal, empty, nonzeroPositions, pack, MantissaOffsets, inBounds]
      · rename_i outside
        have empty : exponentDigits source state.end.val = [] := by
          simp [exponentDigits, List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)]
        simp [empty, nonzeroPositions, pack, MantissaOffsets, inBounds]
  · rintro ⟨first, last, point, ending⟩ result
    change WP.spec (ok (pack (first, last, point, ending))) _
    rwa [WP.spec_ok]

/-- The integer part has no leading zero. A zero first byte forms the entire
integer part, leaving any later digit for the enclosing grammar to refuse. -/
def integerDigits (source : Slice U8) (start : Nat) : List U8 :=
  if source.val[start]? = some 48#u8 then [48#u8] else exponentDigits source start

theorem decimal_run_head (source : Slice U8) (start : Nat) (digit : U8)
    (read : source.val[start]? = some digit) :
    exponentDigits source start =
      if decimalOctet digit then digit :: exponentDigits source (start + 1) else [] := by
  have inside : start < source.length := List.getElem?_eq_some_iff.mp read |>.1
  have suffix : source.val.drop start = digit :: source.val.drop (start + 1) := by
    rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp read).2]
  simp only [exponentDigits, suffix, List.takeWhile_cons]

private theorem scan_integer_tail (source : Slice U8) (start : Usize) (digit : U8)
    (inside : start.val < source.length)
    (head : source.val[start.val]? = some digit) (decimal : decimalOctet digit = true) :
    WP.spec (do
      let seen ← lex.Mantissa.observe ⟨core.num.Usize.MAX, start, start, start⟩ digit
      if digit != 48#u8 then lex.Mantissa.scan_digits seen source else ok seen)
      (fun result =>
        let digits := integerDigits source start.val
        let nonzeros := nonzeroPositions start.val digits
        result.end.val = start.val + digits.length ∧ start.val < result.end.val ∧
        result.end.val ≤ source.length ∧ MantissaOffsets result
          (nonzeros.head?.getD Usize.max) (nonzeros.getLast?.getD start.val)) := by
  have room := Nat.lt_of_lt_of_le inside source.length_ineq
  apply WP.spec_bind (observe_digit _ digit room)
  intro seen checked
  obtain ⟨advance, _, first, last⟩ := checked
  change seen.end.val = start.val + 1 at advance
  have seenBound : seen.end.val ≤ source.length := by omega
  have tail := decimal_run_head source start.val digit head
  by_cases zero : digit = 48#u8
  · simp only [integerDigits, head, zero, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
      WP.spec_ok]
    refine ⟨advance, by omega, seenBound, ?_⟩
    exact ⟨by simpa [zero, nonzeroPositions] using first, by simpa [zero, nonzeroPositions] using last⟩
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
    obtain ⟨ending, bounded, _, firstResult, lastResult⟩ := scanned
    dsimp only
    rw [digits, nonzeroPositions, ite_eq_right zero, ← advance]
    refine ⟨?_, by omega, bounded, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simpa [set, seenFirst] using firstResult
    · simpa [seenLast, List.getLast?_cons] using lastResult

/-- The optional fraction starts at the decimal point and consumes at least
one decimal digit. A missing fraction leaves the point at the integer end. -/
def fractionDigits (source : Slice U8) (point : Nat) : Option (List U8) :=
  if source.val[point]? = some 46#u8 then
    match exponentDigits source (point + 1) with
    | [] => none
    | digits => some digits
  else some []

def MantissaScanResult (source : Slice U8) (start : Usize) :
    core.result.Result lex.Mantissa fictionet_proto_json.Error → Prop :=
  let integer := integerDigits source start.val
  let point := start.val + integer.length
  let fraction := fractionDigits source point
  fun result =>
    match result with
    | .Err error => error = .Syntax ∧ (integer = [] ∨ fraction = none)
    | .Ok state =>
      ∃ digits, integer ≠ [] ∧ fraction = some digits ∧
        state.point.val = point ∧
        state.end.val = point + (if digits.isEmpty then 0 else digits.length + 1) ∧
        state.end.val ≤ source.length ∧
        let positions := nonzeroPositions start.val integer ++ nonzeroPositions (point + 1) digits
        MantissaOffsets state (positions.head?.getD Usize.max) (positions.getLast?.getD start.val)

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
  refine ⟨[], nonempty, ?_, ending, ?_, bounded, ?_⟩
  · rw [← ending]
    simp [fractionDigits, noPoint]
  · simpa using ending
  · simpa [nonzeroPositions, MantissaOffsets] using offsets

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
      obtain ⟨ending, advances, bounded, offsets⟩ := facts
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
              obtain ⟨stop, within, pointEq, firstEq, lastEq⟩ := checked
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
              refine ⟨digits, integerPresent, by simpa only [← ending] using digitsEq,
                congrArg UScalar.val pointEq |>.trans ending, ?_, within, ?_⟩
              · have notEmpty : digits.isEmpty = false := List.isEmpty_eq_false_iff.mpr digitsPresent
                simp only [notEmpty, Bool.false_eq_true, ↓reduceIte, ← ending]
                change result.end.val = whole.end.val + (digits.length + 1)
                change result.end.val = fractionStart.val + digits.length at stop
                omega
              · rw [← ending, ← next]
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

/-- A successful mantissa consumes at least the integer digit and stays
within the source, whether a decimal point was present or absent. -/
theorem MantissaScanResult.progress {source : Slice U8} {start : Usize} {state : lex.Mantissa}
    (result : MantissaScanResult source start (.Ok state)) :
    start.val < state.point.val ∧ state.point.val ≤ state.end.val ∧ state.end.val ≤ source.length := by
  obtain ⟨_, integer, _, point, ending, bounded, _⟩ := result
  have positive := List.length_pos_iff.mpr integer
  exact ⟨by omega, by omega, bounded⟩

end JsonProtoSpec
