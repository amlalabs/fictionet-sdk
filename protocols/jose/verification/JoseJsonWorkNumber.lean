module

public import JoseJsonWorkLexemes
public import JoseJsonProgress
public import JsonProtoSpec.NumberExponent

@[expose] public section

namespace JoseCodec.JsonChains

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec JsonProtoSpec.Runtime

/-- The first integer digit is handled before the mantissa's scan loop.
Only a nonzero decimal digit invokes that loop. -/
def integerLoopRounds (input : Slice U8) (start : Nat) : Nat :=
  match input.val[start]? with
  | some digit => if decimalOctet digit = true ∧ digit ≠ 48#u8 then
      (exponentDigits input (start + 1)).length + 1 else 0
  | none => 0

/-- A fraction enters the scan loop only after the decimal point and a
successful first-digit guard. -/
def fractionLoopRounds (input : Slice U8) (point : Nat) : Nat :=
  match fractionDigits input point with
  | some (digit :: rest) => (digit :: rest).length + 1
  | _ => 0

def mantissaLoopRounds (input : Slice U8) (start : Nat) : Nat :=
  integerLoopRounds input start +
    if integerDigits input start = [] then 0 else fractionLoopRounds input (start + (integerDigits input start).length)

theorem integer_loop_rounds_bound (input : Slice U8) (start : Nat) :
    integerLoopRounds input start ≤ (integerDigits input start).length := by
  unfold integerLoopRounds
  split
  · rename_i digit read
    split
    · rename_i good
      have run := decimal_run_head input start digit read
      simp [integerDigits, read, good.1, good.2] at run ⊢
      rw [run]
      simp
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem fraction_loop_rounds_bound {input : Slice U8} {point : Nat} {digits : List U8}
    (fraction : fractionDigits input point = some digits) :
    fractionLoopRounds input point ≤ digits.length + 1 := by
  cases digits <;> simp [fractionLoopRounds, fraction]

/-- Count both mantissa digit runs justified by the translated scan's
integer and fraction result, even when the fraction is refused. -/
theorem scan_mantissa_work (input : Slice U8) (start : Usize) :
    WP.spec (lex.scan_mantissa input start) (fun outcome =>
      MantissaScanResult input start outcome ∧
      mantissaLoopRounds input start.val ≤ input.length - start.val + 1 ∧
      ∀ mantissa, outcome = .Ok mantissa →
        mantissaLoopRounds input start.val ≤ mantissa.end.val - start.val + 1) := by
  apply WP.spec_mono (scan_mantissa_spec input start)
  intro outcome model
  have integerBound := integer_loop_rounds_bound input start.val
  have integerIn : (integerDigits input start.val).length ≤ input.length - start.val := by
    unfold integerDigits
    split
    · rename_i zero
      have inside := (List.getElem?_eq_some_iff.mp zero).1
      simp
      omega
    · exact (List.takeWhile_prefix decimalOctet).length_le.trans (by simp)
  cases outcome with
  | Err error =>
    refine ⟨model, ?_, by simp⟩
    rcases model.2 with absent | invalid
    · simp only [mantissaLoopRounds, absent, ↓reduceIte, Nat.add_zero]
      omega
    · unfold mantissaLoopRounds
      rw [show fractionLoopRounds input (start.val + (integerDigits input start.val).length) = 0 by
        simp [fractionLoopRounds, invalid]]
      simp only [ite_self, Nat.add_zero]
      omega
  | Ok mantissa =>
    have details := model
    obtain ⟨digits, nonempty, fraction, point, ending, within, _⟩ := details
    have localBound : mantissaLoopRounds input start.val ≤ mantissa.end.val - start.val + 1 := by
      have fractionBound := fraction_loop_rounds_bound fraction
      simp only [mantissaLoopRounds, nonempty, ↓reduceIte]
      rw [← point] at fractionBound ⊢
      cases digits with
      | nil =>
        rw [← point] at fraction
        simp [fractionLoopRounds, fraction]
        simp at ending
        omega
      | cons digit tail =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ending
        omega
    refine ⟨model, localBound.trans (by omega), ?_⟩
    intro actual same
    obtain rfl := core.result.Result.Ok.inj same
    exact localBound

/-- The optional exponent invokes its loop only when its marker is present
and the first digit after the optional sign is valid. -/
def exponentLoopRounds (input : Slice U8) (start : Nat) : Nat :=
  match input.val[start]? with
  | some marker =>
    if marker = 101#u8 ∨ marker = 69#u8 then
      match exponentDigits input (exponentDigitStart input (start + 1)) with
      | [] => 0
      | digit :: rest => (digit :: rest).length + 1
    else 0
  | none => 0

theorem scan_exponent_work (input : Slice U8) (start : Usize) (inside : start.val ≤ input.length) :
    WP.spec (lex.scan_exponent input start) (fun outcome =>
      ExponentResult input start outcome ∧
      exponentLoopRounds input start.val ≤ input.length - start.val + 1 ∧
      ∀ exponent, outcome = .Ok exponent →
        exponentLoopRounds input start.val ≤ exponent.end.val - start.val + 1) := by
  apply WP.spec_mono (scan_exponent_spec input start inside)
  intro outcome model
  refine ⟨model, ?_, ?_⟩
  · unfold exponentLoopRounds
    split
    · split
      · split
        · omega
        · rename_i head rest run
          have digitPosition : start.val ≤ exponentDigitStart input (start.val + 1) := by
            unfold exponentDigitStart
            split <;> omega
          have countBound : (exponentDigits input (exponentDigitStart input (start.val + 1))).length ≤
              input.length - exponentDigitStart input (start.val + 1) :=
            (List.takeWhile_prefix decimalOctet).length_le.trans (by simp)
          rw [run] at countBound
          omega
      · omega
    · omega
  · intro exponent matching
    subst outcome
    cases read : input.val[start.val]? with
    | none => simp [exponentLoopRounds, read]
    | some marker =>
      by_cases isMarker : marker = 101#u8 ∨ marker = 69#u8
      · simp only [ExponentResult, read, isMarker, ↓reduceIte] at model
        simp only [exponentLoopRounds, read, isMarker, ↓reduceIte]
        obtain ⟨nonempty, ending, _, _, _⟩ := model
        cases run : exponentDigits input (exponentDigitStart input (start.val + 1)) with
        | nil => exact (nonempty run).elim
        | cons head tail =>
          have digitPosition : start.val ≤ exponentDigitStart input (start.val + 1) := by
            unfold exponentDigitStart
            split <;> omega
          rw [run] at ending
          change (head :: tail).length + 1 ≤ exponent.end.val - start.val + 1
          omega
      · simp [exponentLoopRounds, read, isMarker]

abbrev EndpointRounds (input : Slice U8) (mantissa : lex.Mantissa) (adjusted : I128) (count : Nat) : Prop :=
  if adjusted = (-324)#i128 then
    JoseJsonProgress.SignificandChecks input (Array.to_slice lex.BINARY64_MIN_DIGITS)
      mantissa.point mantissa.last mantissa.first 0#usize count
  else if adjusted = 308#i128 then
    JoseJsonProgress.SignificandChecks input (Array.to_slice lex.BINARY64_MAX_DIGITS)
      mantissa.point mantissa.last mantissa.first 0#usize count
  else count = 0

def adjustedExponent (mantissa : lex.Mantissa) (exponent : lex.Exp) : Result I128 := do
  let point ← lift (UScalar.hcast .I128 mantissa.point)
  let first ← lift (UScalar.hcast .I128 mantissa.first)
  let offset ← point - first
  let positive ← lift (core.convert.num.FromI128Bool.from (offset > 0#i128))
  let shift ← offset - positive
  exponent.value + shift

/-- An endpoint trace comes from the actual `check_range` call after the
checked exponent adjustment, regardless of the range decision. -/
theorem finish_endpoint_work {input : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exponent : lex.Exp} {sign : lex.Sign} {digits : List U8} {outcome}
    (run : SignificandDigits input mantissa.point mantissa.last mantissa.first digits)
    (returned : lex.finish_nonzero input integer mantissa exponent sign = ok outcome) :
    ∃ adjusted count, adjustedExponent mantissa exponent = ok adjusted ∧
      EndpointRounds input mantissa adjusted count ∧ count ≤ 752 := by
  unfold lex.finish_nonzero at returned
  obtain ⟨_, point, returned⟩ := (bind_returns _ _ _).mp returned
  obtain ⟨_, first, returned⟩ := (bind_returns _ _ _).mp returned
  obtain ⟨_, offset, returned⟩ := (bind_returns _ _ _).mp returned
  obtain ⟨_, positive, returned⟩ := (bind_returns _ _ _).mp returned
  obtain ⟨_, shift, returned⟩ := (bind_returns _ _ _).mp returned
  obtain ⟨adjusted, adjustedRead, _⟩ := (bind_returns _ _ _).mp returned
  obtain ⟨count, _, bounded, trace, _⟩ := JoseJsonProgress.check_range_comparison_work run adjusted
  exact ⟨adjusted, count, by simp only [adjustedExponent, point, first, offset, positive, shift, bind_ok, adjustedRead],
    trace, bounded⟩

/-- The counted loops visited by the number scanner. The first-byte guard,
mantissa refusal, exponent refusal, zero path and range test are distinct. -/
inductive NumberRounds (input : Slice U8) (start : Usize) :
    core.result.Result lex.Number fictionet_proto_json.Error → Nat → Prop where
  | byteError (read : lex.byte input start = ok (.Err error)) : NumberRounds input start (.Err error) 0
  | mantissaError (read : lex.byte input start = ok (.Ok byte))
      (integerAt : integer.val = start.val + if byte = 45#u8 then 1 else 0)
      (scan : lex.scan_mantissa input integer = ok (.Err error)) :
      NumberRounds input start (.Err error) (mantissaLoopRounds input integer.val)
  | exponentError (read : lex.byte input start = ok (.Ok byte))
      (integerAt : integer.val = start.val + if byte = 45#u8 then 1 else 0)
      (scan : lex.scan_mantissa input integer = ok (.Ok mantissa))
      (exp : lex.scan_exponent input mantissa.end = ok (.Err error)) :
      NumberRounds input start (.Err error)
        (mantissaLoopRounds input integer.val + exponentLoopRounds input mantissa.end.val)
  | zero (read : lex.byte input start = ok (.Ok byte))
      (integerAt : integer.val = start.val + if byte = 45#u8 then 1 else 0)
      (scan : lex.scan_mantissa input integer = ok (.Ok mantissa))
      (exp : lex.scan_exponent input mantissa.end = ok (.Ok exponent))
      (zero : mantissa.first = core.num.Usize.MAX) (ending : number.end = exponent.end) :
      NumberRounds input start (.Ok number)
        (mantissaLoopRounds input integer.val + exponentLoopRounds input mantissa.end.val)
  | nonzero (read : lex.byte input start = ok (.Ok byte))
      (integerAt : integer.val = start.val + if byte = 45#u8 then 1 else 0)
      (scan : lex.scan_mantissa input integer = ok (.Ok mantissa))
      (exp : lex.scan_exponent input mantissa.end = ok (.Ok exponent))
      (nonzero : mantissa.first ≠ core.num.Usize.MAX)
      (finished : lex.finish_nonzero input integer mantissa exponent sign = ok outcome)
      (adjustment : adjustedExponent mantissa exponent = ok adjusted)
      (compared : EndpointRounds input mantissa adjusted count) :
      NumberRounds input start outcome
        (mantissaLoopRounds input integer.val + exponentLoopRounds input mantissa.end.val + count)

theorem scan_number_work (input : Slice U8) (start : Usize) :
    WP.spec (lex.scan_number input start) (fun outcome =>
      ∃ count, NumberRounds input start outcome count ∧
        count ≤ input.length - start.val + 754 ∧
        ∀ number, outcome = .Ok number → count ≤ number.end.val - start.val + 754) := by
  unfold lex.scan_number
  by_cases inside : start.val < input.length
  · have read := lexerByteInBounds input start inside
    rw [read]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    all_goals
      simp only [bind_ok, lift, core.convert.num.FromUsizeBool.from]
      apply WP.spec_bind (Usize.add_spec (by scalar_tac))
      intro integer advance
      have integerAt : integer.val = start.val + if input.val[start.val] = 45#u8 then 1 else 0 := by
        rename_i _ guard
        first
        | have minus : input.val[start.val] = 45#u8 := guard
          simpa [minus] using advance
        | have other : input.val[start.val] ≠ 45#u8 := guard
          simpa [other] using advance
      have integerAfter : start.val ≤ integer.val := by rw [integerAt]; exact Nat.le_add_right _ _
      obtain ⟨mantissaResult, scanned, mantissaModel, mantissaBound, mantissaLocal⟩ :=
        ok_value (scan_mantissa_work input integer)
      rw [scanned, bind_ok]
      cases mantissaResult with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨_, .mantissaError read integerAt scanned, by
          change _ ≤ input.length - start.val + 754
          omega⟩
      | Ok mantissa =>
        simp only [bind_ok]
        have mantissaEnds := mantissaModel.progress
        obtain ⟨exponentResult, expRead, exponentModel, exponentBound, exponentLocal⟩ :=
          ok_value (scan_exponent_work input mantissa.end mantissaEnds.2.2)
        rw [expRead, bind_ok]
        have consumed := mantissaLocal mantissa rfl
        cases exponentResult with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨_, .exponentError read integerAt scanned expRead, by
            change _ ≤ input.length - start.val + 754
            omega⟩
        | Ok exponent =>
          simp only [bind_ok]
          have exponentEnds := ExponentResult.end_bound mantissaEnds.2.2 exponentModel
          have consumedExp := exponentLocal exponent rfl
          split
          · rename_i zero
            apply WP.spec_bind (Usize.add_spec (by scalar_tac))
            intro ending _
            split <;> rw [WP.spec_ok] <;> refine ⟨_, .zero read integerAt scanned expRead zero rfl, by omega, ?_⟩ <;>
              intro number matching <;> cases core.result.Result.Ok.inj matching <;> dsimp only <;> omega
          · rename_i nonzero
            obtain ⟨digits, run, verified⟩ := finish_nonzero_interoperable mantissaModel exponentModel nonzero
            obtain ⟨result, finished, checked⟩ := ok_value verified
            rw [finished, WP.spec_ok]
            obtain ⟨adjusted, count, adjustment, compared, bounded⟩ := finish_endpoint_work run finished
            refine ⟨_, .nonzero read integerAt scanned expRead nonzero finished adjustment compared, by omega, ?_⟩
            intro number matching
            split at checked
            · obtain ⟨actual, reported, _, ending, _⟩ := checked
              have same := core.result.Result.Ok.inj (matching.symm.trans reported)
              rw [same, ending]
              omega
            · rw [matching] at checked
              cases checked
  · have read := lexerByteOutOfBounds input start (Nat.le_of_not_gt inside)
    rw [read]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨0, .byteError read, by omega⟩

end JoseCodec.JsonChains
