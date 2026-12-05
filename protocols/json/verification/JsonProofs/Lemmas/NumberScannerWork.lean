module

public import JsonProofs.Lemmas.NumberProgress
public import JsonProofs.Lemmas.NumberSignificand
public import JsonProofs.Effect.Lex.Mantissa
public import JsonProofs.Effect.Lex.Exponent
public import JsonProofs.Effect.Lex.Number

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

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
  let fraction := semantic.fraction
  have first := semantic.offsets.1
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
  let fraction := semantic.fraction
  have point := semantic.pointEq
  have ending := semantic.endEq
  have first := semantic.offsets.1
  have last := semantic.offsets.2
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
      cases hf : fraction with
      | nil => simp [nonzeroPositions, hf] at inFraction
      | cons _ _ => rfl
    simp only [present, Bool.false_eq_true, ↓reduceIte] at ending
    omega

structure ScanNumberWorkResult (source : Slice U8) (start : Usize)
    (result : core.result.Result lex.Number fictionet_proto_json.Error)
    (vBound rBound visits reads : Nat) : Prop where
  work : NumberScanWork source start result visits reads
  visit_bound : visits ≤ vBound
  read_bound : reads ≤ rBound

/-- The recursive work of any success or JSON refusal is bounded by the
remaining source length. Fixed wrapper reads are outside these loop counts. -/
theorem scan_number_work {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Number fictionet_proto_json.Error}
    (scanned : lex.scan_number source start = ok result) :
    ∃ visits reads, ScanNumberWorkResult source start result
      (4 * (source.length - start.val + 1)) (5 * (source.length - start.val)) visits reads := by
  cases scan_number_phases scanned with
  | noStart outside =>
    exact ⟨0, 0, { work := .noStart outside, visit_bound := Nat.zero_le _, read_bound := Nat.zero_le _ }⟩
  | mantissaRefused position mantissa =>
    obtain ⟨mb⟩ := scan_mantissa_loop_bounds mantissa
    have forward := position.1
    have visitBound := mb.visitBound
    have readBound := mb.readBound
    exact ⟨mb.visits, mb.reads,
      { work := .mantissaRefused mantissa mb.work
        visit_bound := by omega
        read_bound := by omega }⟩
  | exponentRefused position mantissa exponent =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    obtain ⟨mb⟩ := scan_mantissa_loop_bounds mantissa
    obtain ⟨eb⟩ := scan_exponent_loop_bounds exponent
    have mvBound := mb.visitBound
    have mrBound := mb.readBound
    have evBound := eb.visitBound
    have erBound := eb.readBound
    exact ⟨_, _,
      { work := .exponentRefused mantissa exponent mb.work eb.work
        visit_bound := by omega
        read_bound := by omega }⟩
  | zero position mantissa exponent zero ending =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    obtain ⟨mb⟩ := scan_mantissa_loop_bounds mantissa
    obtain ⟨eb⟩ := scan_exponent_loop_bounds exponent
    have mvBound := mb.visitBound
    have mrBound := mb.readBound
    have evBound := eb.visitBound
    have erBound := eb.readBound
    exact ⟨_, _,
      { work := .zero mantissa exponent zero ending mb.work eb.work
        visit_bound := by omega
        read_bound := by omega }⟩
  | nonzero position mantissa exponent nonzero finished =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    have first := mantissa_starts_before_significant_digits semantic nonzero
    obtain ⟨mb⟩ := scan_mantissa_loop_bounds mantissa
    obtain ⟨eb⟩ := scan_exponent_loop_bounds exponent
    obtain ⟨rb⟩ := finish_nonzero_range_work mantissa nonzero finished
    have mvBound := mb.visitBound
    have mrBound := mb.readBound
    have evBound := eb.visitBound
    have erBound := eb.readBound
    have pairBound := rb.pairBound
    have rvBound := rb.visitBound
    exact ⟨_, _,
      { work := .nonzero mantissa exponent nonzero finished mb.work eb.work rb.ranged rb.work
        visit_bound := by omega
        read_bound := by omega }⟩

/-- Successful number work can be charged to the consumed number span, with
the additive constant covering terminal checks and digit lookahead. -/
theorem scan_number_success_work {source : Slice U8} {start : Usize} {number : lex.Number}
    (scanned : lex.scan_number source start = ok (.Ok number)) :
    ∃ visits reads, ScanNumberWorkResult source start (.Ok number)
      (4 * (number.end.val - start.val + 1)) (5 * (number.end.val - start.val + 1)) visits reads := by
  cases scan_number_phases scanned with
  | zero position mantissa exponent zero ending =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    have expSemantic := scan_exponent_spec source _ endBound
    rw [exponent, WP.spec_ok] at expSemantic
    have expForward := (expSemantic.end_bound endBound).1
    obtain ⟨mb⟩ := scan_mantissa_loop_bounds mantissa
    obtain ⟨eb⟩ := scan_exponent_loop_bounds exponent
    obtain ⟨mvBound, mrBound⟩ := mb.successBound _ rfl
    obtain ⟨evBound, erBound⟩ := eb.successBound _ rfl
    exact ⟨_, _,
      { work := .zero mantissa exponent zero ending mb.work eb.work
        visit_bound := by rw [ending]; omega
        read_bound := by rw [ending]; omega }⟩
  | nonzero position mantissa exponent nonzero finished =>
    have forward := position.1
    have semantic := successful_mantissa_spec mantissa
    obtain ⟨progress, pointBound, endBound⟩ := semantic.progress
    have first := mantissa_starts_before_significant_digits semantic nonzero
    have last := mantissa_ends_after_significant_digits semantic nonzero
    have expSemantic := scan_exponent_spec source _ endBound
    rw [exponent, WP.spec_ok] at expSemantic
    have expForward := (expSemantic.end_bound endBound).1
    obtain ⟨mb⟩ := scan_mantissa_loop_bounds mantissa
    obtain ⟨eb⟩ := scan_exponent_loop_bounds exponent
    obtain ⟨mvBound, mrBound⟩ := mb.successBound _ rfl
    obtain ⟨evBound, erBound⟩ := eb.successBound _ rfl
    obtain ⟨rb⟩ := finish_nonzero_range_work mantissa nonzero finished
    have rvBound := rb.visitBound
    have pairBound := rb.work.span_bound
    have ending := nonzero_end finished
    exact ⟨_, _,
      { work := .nonzero mantissa exponent nonzero finished mb.work eb.work rb.ranged rb.work
        visit_bound := by rw [ending]; omega
        read_bound := by rw [ending]; omega }⟩

end JsonProtoSpec
