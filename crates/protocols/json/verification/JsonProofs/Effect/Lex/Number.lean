module

public import JsonProofs.Record.Lex.Number
public import JsonProofs.Effect.Lex.Byte
public import JsonProofs.Effect.Lex.Mantissa
public import JsonProofs.Effect.Lex.Exponent
public import FictionetProtoJson.Groups.lex_compare_significands_loop
public import FictionetProtoJson.Groups.lex_number_spelling
import all FictionetProtoJson.Groups.lex_Exp
import all FictionetProtoJson.Groups.lex_check_range
import all FictionetProtoJson.Groups.lex_compare_significands_loop
import all FictionetProtoJson.Groups.lex_number_spelling
import all FictionetProtoJson.Groups.lex_scan_number
public import FictionetProtoJson.Groups.lex_scan_number
import all FictionetProtoJson.Groups.Document

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

private theorem next_byte {position following : Usize} (advance : following.val = position.val + 1) :
    position + 1#usize = ok following := by
  have capacity : following.val ≤ Usize.max := by scalar_tac
  have checked := Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac)
  obtain ⟨actual, computed, value⟩ := ok_value checked
  have same : actual = following := UScalar.eq_of_val_eq (value.trans advance.symm)
  exact same ▸ computed

private theorem slice_byte {source : Slice U8} {position : Usize} {octet : U8}
    (read : source.val[position.val]? = some octet) :
    Slice.index_usize source position = ok octet := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨value, computed, equals⟩ := ok_value (Slice.index_usize_spec source position inside)
  have same : value = octet := equals.trans (List.getElem?_eq_some_iff.mp read).2
  exact same ▸ computed

private theorem skip_decimal_point (cursor point slot : Usize)
    (located : slot.val = cursor.val + if cursor = point then 1 else 0) :
    (if cursor = point then cursor + 1#usize else ok cursor) = ok slot := by
  by_cases atPoint : cursor = point
  · rw [ite_eq_left atPoint]
    exact next_byte (by simpa only [atPoint, ↓reduceIte] using located)
  · rw [ite_eq_right atPoint]
    have same : slot = cursor := UScalar.eq_of_val_eq (by simpa [atPoint] using located)
    rw [same]

private theorem negative_boolean (test : Bool) :
    (-. IScalar.cast_fromBool .I8 test) = ok (if test then (-1)#i8 else 0#i8) := by
  let value := IScalar.cast_fromBool .I8 test
  have nonnegative : 0 ≤ value.val := by
    change 0 ≤ (IScalar.cast_fromBool .I8 test).val
    rw [IScalar.cast_fromBool_val_eq]
    cases test <;> decide
  have notMin : value ≠ IScalar.min .I8 := by
    intro same
    rw [same] at nonnegative
    scalar_tac
  obtain ⟨actual, result, negative⟩ := ok_value (IScalar.neg_step value notMin)
  refine result.trans (congrArg ok (IScalar.eq_of_val_eq ?_))
  rw [negative]
  change -(IScalar.cast_fromBool .I8 test).val = _
  rw [IScalar.cast_fromBool_val_eq]
  cases test <;> rfl

/-- The translated comparison reaches the same result as comparing the
entire remaining significant run and the remaining limit digits. -/
theorem compare_significands_loop_refines {source limit : Slice U8} {point last cursor : Usize}
    (run : SignificandDigits source point last cursor digits) (index : Usize)
    (indexBound : index.val ≤ limit.length) :
    lex.compare_significands_loop source last point limit cursor index =
      ok (compareSignificantOctets digits (limit.val.drop index.val)) := by
  induction run generalizing index with
  | @exhausted cursor past =>
    rw [lex.compare_significands_loop]
    have done : last < cursor := (UScalar.lt_equiv _ _).mpr past
    rw [ite_eq_left done]
    simp only [lift, bind_ok, negative_boolean]
    by_cases remaining : index.val < limit.length
    · have within : index < Slice.len limit := (UScalar.lt_equiv _ _).mpr (by simpa using remaining)
      rw [decide_eq_true within, ite_eq_left rfl, List.drop_eq_getElem_cons remaining]
      rfl
    · have atEnd : limit.val.length ≤ index.val := Nat.le_of_not_gt remaining
      have stop : ¬ index < Slice.len limit := by simpa only [UScalar.lt_equiv, Slice.len_val] using remaining
      rw [decide_eq_false stop, ite_eq_right (by decide), List.drop_eq_nil_of_le atEnd]
      rfl
  | @digit cursor slot following octet digits within located read advance _ ih =>
    rw [lex.compare_significands_loop]
    have unread : ¬ last < cursor := by simpa only [UScalar.lt_equiv] using Nat.not_lt_of_ge within
    rw [ite_eq_right unread]
    by_cases endLimit : index = Slice.len limit
    · rw [ite_eq_left endLimit]
      have consumed : limit.val.length ≤ index.val := by rw [endLimit]; simp
      rw [List.drop_eq_nil_of_le consumed]
      rfl
    · rw [ite_eq_right endLimit]
      have room : index.val < limit.length := by
        have different : index.val ≠ limit.length := fun h =>
          endLimit (UScalar.eq_of_val_eq (by simpa using h))
        omega
      let other := limit.val[index.val]
      have otherRead : limit.val[index.val]? = some other := List.getElem?_eq_getElem room
      rw [skip_decimal_point cursor point slot located, bind_ok, slice_byte read, bind_ok,
        slice_byte otherRead, bind_ok, List.drop_eq_getElem_cons room]
      simp only [compareSignificantOctets, UScalar.lt_equiv]
      split
      · rfl
      · split
        · rfl
        · have top := limit.length_ineq
          obtain ⟨next, added, nextVal⟩ := ok_value
            (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
          have nextOffset : next.val = index.val + 1 := nextVal
          rw [next_byte advance, bind_ok, added, bind_ok, ← nextOffset]
          exact ih next (by omega)

/-- At the range boundary, the translated scanner compares its selected
significant bytes with the endpoint significand in lexicographic order. -/
theorem compare_significands_refines {source limit : Slice U8} {mantissa : lex.Mantissa}
    (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits) :
    lex.compare_significands source mantissa limit = ok (compareSignificantOctets digits limit.val) := by
  simpa [lex.compare_significands] using compare_significands_loop_refines (limit := limit) run
    0#usize (by scalar_tac)

/-- A normalized exponent beyond the binary64 magnitude envelope is refused
without inspecting the significand. -/
theorem lexerExponentOutOfRange (bytes : Slice U8) (mantissa : lex.Mantissa) (exponent : I128)
    (h : exponent.val < -324 ∨ 308 < exponent.val) :
    lex.check_range bytes mantissa exponent = .ok (.Err Error.NumberRange) := by
  simp [lex.check_range, IScalar.lt_equiv, h]

/-- A normalized exponent strictly between the boundary exponents suffices
for magnitude acceptance regardless of the significand. -/
theorem lexerExponentInRange (bytes : Slice U8) (mantissa : lex.Mantissa) (exponent : I128)
    (lower : -324 < exponent.val) (upper : exponent.val < 308) :
    lex.check_range bytes mantissa exponent = .ok (.Ok ()) := by
  have hmin : exponent ≠ (-324)#i128 := by
    intro he
    have hv := congrArg IScalar.val he
    simp at hv
    omega
  have hmax : exponent ≠ 308#i128 := by
    intro he
    have hv := congrArg IScalar.val he
    simp at hv
    omega
  simp [lex.check_range, IScalar.lt_equiv, hmin, hmax, not_lt_of_ge (le_of_lt lower),
    not_lt_of_ge (le_of_lt upper)]

/-- The translated range check is total for a finite significant run. It
refuses exterior exponents and checks exactly the relevant endpoint on
either boundary. -/
theorem check_range_refines {source : Slice U8} {mantissa : lex.Mantissa}
    (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (adjusted : I128) :
    lex.check_range source mantissa adjusted =
      ok (if binary64RangeOctets digits adjusted.val then .Ok () else .Err .NumberRange) := by
  have lower := compare_significands_refines
    (limit := Aeneas.Std.Array.to_slice lex.BINARY64_MIN_DIGITS) run
  have upper := compare_significands_refines
    (limit := Aeneas.Std.Array.to_slice lex.BINARY64_MAX_DIGITS) run
  simp only [Aeneas.Std.Array.val_to_slice] at lower upper
  simp only [lex.check_range, binary64RangeOctets, IScalar.lt_equiv, IScalar.eq_equiv,
    Bool.or_eq_true, decide_eq_true_eq, lift, bind_ok, lower, upper, IScalar.le_equiv,
    show ((-324)#i128).val = -324 from rfl,
    show (308#i128).val = 308 from rfl, show (0#i8).val = 0 from rfl]
  split
  · rfl
  · split
    · simp only [bind_ok]
      split <;> rfl
    · split
      · simp only [bind_ok]
        split <;> rfl
      · simp

/-- After finding the significant digits, the translated normalizer adds the
decimal-point adjustment exactly. On acceptance its signed 16-bit exponent
has that exact value and the number retains the scanned source positions. -/
theorem finish_nonzero_spec {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} {sign : lex.Sign} {digits : List U8}
    (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (integerBound : integer.val < Usize.max) (lastBound : mantissa.last.val < Usize.max)
    (exponentLow : -((2 : Int) ^ 80) ≤ exp.value.val)
    (exponentHigh : exp.value.val ≤ (2 : Int) ^ 80) :
    let adjusted := exp.value.val + numberAdjustment mantissa.point.val mantissa.first.val
    WP.spec (lex.finish_nonzero source integer mantissa exp sign) (fun result =>
      if binary64RangeOctets digits adjusted then
        ∃ number, result = .Ok number ∧ NonzeroNumberOk integer mantissa exp sign number
      else result = .Err .NumberRange) := by
  dsimp only
  have pointBound := usize_to_int_bound mantissa.point
  have firstBound := usize_to_int_bound mantissa.first
  norm_num at pointBound firstBound exponentLow exponentHigh
  unfold lex.finish_nonzero
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 mantissa.point (by
    rw [IScalar.max_IScalarTy_I128_eq]
    scalar_tac))
  intro point pointValue
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 mantissa.first (by
    rw [IScalar.max_IScalarTy_I128_eq]
    scalar_tac))
  intro first firstValue
  apply WP.spec_bind (I128.sub_spec (x := point) (y := first) (by scalar_tac) (by scalar_tac))
  intro offset offsetValue
  simp only [lift, bind_ok]
  let correction := core.convert.num.FromI128Bool.from (decide (offset > 0#i128))
  have correctionValue : correction.val = if 0 < offset.val then 1 else 0 := by
    simp only [correction, core.convert.num.FromI128Bool.from, IScalar.lt_equiv,
      show (0#i128).val = 0 from rfl]
    by_cases positive : 0 < offset.val <;> simp [positive]
  have correctionBound : 0 ≤ correction.val ∧ correction.val ≤ 1 := by
    rw [correctionValue]
    split <;> omega
  apply WP.spec_bind (I128.sub_spec (x := offset) (y := correction) (by scalar_tac) (by scalar_tac))
  intro shift shiftValue
  have shiftEq : shift.val = numberAdjustment mantissa.point.val mantissa.first.val := by
    rw [shiftValue, correctionValue, offsetValue, pointValue, firstValue, numberAdjustment]
  apply WP.spec_bind (I128.add_spec (x := exp.value) (y := shift) (by scalar_tac) (by scalar_tac))
  intro adjusted adjustedValue
  have adjustedEq : adjusted.val = exp.value.val +
      numberAdjustment mantissa.point.val mantissa.first.val := by rw [adjustedValue, shiftEq]
  rw [← adjustedEq, check_range_refines run adjusted]
  cases range : binary64RangeOctets digits adjusted.val with
  | false => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | true =>
    simp only [↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (Usize.add_spec (x := integer) (y := 1#usize) (by scalar_tac))
    intro nextInteger nextIntegerValue
    apply WP.spec_bind (Usize.add_spec (x := mantissa.last) (y := 1#usize) (by scalar_tac))
    intro nextLast nextLastValue
    have checked := rangeOctets_bounds range
    have exponentValue : (IScalar.cast .I16 adjusted).val = adjusted.val := by
      simpa only [lift, WP.spec_ok] using IScalar.cast_inBounds_spec .I16 adjusted (by
        simpa using (show I16.min ≤ adjusted.val ∧ adjusted.val ≤ I16.max from
          ⟨by scalar_tac, by scalar_tac⟩))
    cases expSpelling : exp.spelling
    all_goals
      simp only [bind_ok, Bool.and_eq_true, decide_eq_true_eq,
        eq_self, Bool.false_eq_true, and_true, and_false, and_assoc, ↓reduceIte,
        UScalar.eq_equiv, IScalar.eq_equiv, nextIntegerValue, nextLastValue,
        show (1#usize).val = 1 from rfl]
    · split <;> rename_i spellingTest <;> rw [WP.spec_ok]
      · refine ⟨_, rfl, ?_⟩
        exact {
          exponentEq := exponentValue.trans adjustedEq
          endEq := rfl
          firstEq := rfl
          lastEq := rfl
          pointEq := rfl
          signEq := rfl
          magnitudeEq := rfl
          spellingEq := by
            simp only [expSpelling, ← adjustedEq]
            rw [ite_eq_left]
            obtain ⟨h1, h2, h3, h4⟩ := spellingTest
            exact ⟨UScalar.eq_of_val_eq h1, h2, h3, h4⟩
        }
      · refine ⟨_, rfl, ?_⟩
        exact {
          exponentEq := exponentValue.trans adjustedEq
          endEq := rfl
          firstEq := rfl
          lastEq := rfl
          pointEq := rfl
          signEq := rfl
          magnitudeEq := rfl
          spellingEq := by
            simp only [expSpelling, ← adjustedEq]
            rw [ite_eq_right]
            intro ⟨h1, h2, h3, h4⟩
            exact spellingTest ⟨congrArg UScalar.val h1, h2, h3, h4⟩
        }
    · rw [WP.spec_ok]
      refine ⟨_, rfl, ?_⟩
      exact {
        exponentEq := exponentValue.trans adjustedEq
        endEq := rfl
        firstEq := rfl
        lastEq := rfl
        pointEq := rfl
        signEq := rfl
        magnitudeEq := rfl
        spellingEq := by simp [expSpelling]
      }

theorem nonzero_end {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} {sign : lex.Sign} {number : lex.Number}
    (accepted : lex.finish_nonzero source integer mantissa exp sign = ok (.Ok number)) :
    number.end = exp.end := by
  unfold lex.finish_nonzero at accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨checked, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases checked with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    split at accepted <;>
      exact (congrArg lex.Number.end (core.result.Result.Ok.inj (ok_injective accepted))).symm

/-- `lex.number_spelling` simply projects the `spelling` field. -/
theorem number_spelling_eq (number : lex.Number) :
    lex.number_spelling number = ok number.spelling := by
  simp [lex.number_spelling]

/-- Reading a number at or past end of source returns a syntax error. -/
theorem scan_number_out_of_bounds (source : Slice U8) (start : Usize)
    (outside : source.length ≤ start.val) :
    lex.scan_number source start = ok (.Err Error.Syntax) := by
  unfold lex.scan_number
  rw [lexerByteOutOfBounds source start outside]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Expanding `lex.scan_number` once the leading byte and sign advance are known. -/
theorem scan_number_at_byte (source : Slice U8) (start integer : Usize) (byte : U8)
    (negative : Bool) (first : lex.byte source start = ok (.Ok byte))
    (signRead : byte = 45#u8 ↔ negative = true)
    (advance : start + core.convert.num.FromUsizeBool.from negative = ok integer) :
    lex.scan_number source start = (do
      let result ← lex.scan_mantissa source integer
      match result with
      | .Err error => ok (.Err error)
      | .Ok mantissa =>
        let result ← lex.scan_exponent source mantissa.end
        match result with
        | .Err error => ok (.Err error)
        | .Ok exp =>
          if mantissa.first = core.num.Usize.MAX then
            let ending ← start + 1#usize
            ok (.Ok (lex.Number.mk exp.end integer integer mantissa.point 0#i16
              (if negative then .Negative else .Positive) .Zero
              (if exp.end = ending then .Canonical else .Alternate)))
          else lex.finish_nonzero source integer mantissa exp (if negative then .Negative else .Positive)) := by
  unfold lex.scan_number
  simp only [first, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  all_goals
    first
    | have mode := signRead.mp rfl
      simp only [bind_ok, lift, mode, ↓reduceIte] at advance ⊢
      rw [advance, bind_ok]
    | have mode : negative = false := by
        cases negative
        · rfl
        · exact (‹byte = 45#u8 → False› (signRead.mpr rfl)).elim
      simp only [bind_ok, lift, mode, Bool.false_eq_true, ↓reduceIte] at advance ⊢
      rw [advance, bind_ok]
  all_goals
    congr 1
    funext result
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok _ =>
      simp only [bind_ok]
      congr 1
      funext result
      cases result with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok _ =>
        simp only [bind_ok]
        split
        · congr 1
          funext ending
          split <;> rfl
        · rfl

/-- Decomposition of a successful `lex.scan_number` call into its zero and
nonzero cases with sign, integer offset, mantissa, and exponent witnesses. -/
inductive ScanNumberOk (source : Slice U8) (start : Usize) (number : lex.Number) : Prop where
  | zero {sign : lex.Sign} {integer : Usize} {mantissa : lex.Mantissa} {exp : lex.Exp} {next : Usize}
      (inside : start.val < source.length)
      (integerEq : integer.val = start.val + if numberNegative sign then 1 else 0)
      (negativeRead : numberNegative sign = true → source.val[start.val]? = some 45#u8)
      (mantissaRead : lex.scan_mantissa source integer = ok (.Ok mantissa))
      (exponentRead : lex.scan_exponent source mantissa.end = ok (.Ok exp))
      (sentinel : mantissa.first = core.num.Usize.MAX)
      (nextVal : next.val = start.val + 1)
      (numberEq : number = lex.Number.mk exp.end integer integer mantissa.point 0#i16 sign .Zero
        (if exp.end = next then .Canonical else .Alternate)) :
      ScanNumberOk source start number
  | nonzero {sign : lex.Sign} {integer : Usize} {mantissa : lex.Mantissa} {exp : lex.Exp}
      (inside : start.val < source.length)
      (integerEq : integer.val = start.val + if numberNegative sign then 1 else 0)
      (negativeRead : numberNegative sign = true → source.val[start.val]? = some 45#u8)
      (mantissaRead : lex.scan_mantissa source integer = ok (.Ok mantissa))
      (exponentRead : lex.scan_exponent source mantissa.end = ok (.Ok exp))
      (nonzero : mantissa.first ≠ core.num.Usize.MAX)
      (finished : lex.finish_nonzero source integer mantissa exp sign = ok (.Ok number)) :
      ScanNumberOk source start number

/-- Every accepted `lex.scan_number` comes from either the zero or nonzero branch. -/
theorem scan_number_ok {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) :
    ScanNumberOk source start number := by
  unfold lex.scan_number at accepted
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside] at accepted
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at accepted
    obtain ⟨sign, signRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨flag, flagRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨offset, offsetRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨integer, integerRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    have flagValue : flag = numberNegative sign := by
      cases sign <;> exact (ok_injective flagRead).symm
    have offsetValue : offset.val = if numberNegative sign then 1 else 0 := by
      have offsetEq := ok_injective offsetRead
      rw [← offsetEq, flagValue]
      cases sign <;> rfl
    have arithmetic := UScalar.add_equiv start offset
    rw [integerRead] at arithmetic
    have integerEq : integer.val = start.val + if numberNegative sign then 1 else 0 := by
      rw [arithmetic.2.1, offsetValue]
    have negativeRead : numberNegative sign = true → source.val[start.val]? = some 45#u8 := by
      intro negative
      split at signRead
      · rw [List.getElem?_eq_getElem inside]
        rename_i _ _ read
        rw [read]
        rfl
      · have state : sign = .Positive := (ok_injective signRead).symm
        rw [state] at negative
        contradiction
    obtain ⟨whole, mantissaRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    cases whole with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok mantissa =>
      simp only [bind_ok] at accepted
      obtain ⟨option, exponentRead, accepted⟩ := (bind_returns _ _ _).mp accepted
      cases option with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok exp =>
        simp only [bind_ok] at accepted
        split at accepted
        · rename_i sentinel
          obtain ⟨next, nextRead, accepted⟩ := (bind_returns _ _ _).mp accepted
          have nextEq := UScalar.add_equiv start 1#usize
          rw [nextRead] at nextEq
          have nextVal : next.val = start.val + 1 := nextEq.2.1
          have numberEq : number = lex.Number.mk exp.end integer integer mantissa.point 0#i16 sign .Zero
              (if exp.end = next then .Canonical else .Alternate) := by
            split at accepted <;> rename_i cond
            · rw [ite_eq_left cond]
              exact (core.result.Result.Ok.inj (ok_injective accepted)).symm
            · rw [ite_eq_right cond]
              exact (core.result.Result.Ok.inj (ok_injective accepted)).symm
          exact .zero inside integerEq negativeRead mantissaRead exponentRead sentinel nextVal numberEq
        · rename_i nonzero
          exact .nonzero inside integerEq negativeRead mantissaRead exponentRead nonzero accepted
  · rw [lexerByteOutOfBounds source start (Nat.le_of_not_gt inside)] at accepted
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted

/-- A successful translated number scan advances at least one byte and stays
within the source slice. -/
theorem scan_number_progress {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) :
    start.val < number.end.val ∧ number.end.val ≤ source.length := by
  cases scan_number_ok accepted with
  | @zero _ integer mantissa _ _ _ integerEq _ mantissaRead exponentRead _ _ numberEq =>
    have mantissaSpec := scan_mantissa_spec source integer
    rw [mantissaRead, WP.spec_ok] at mantissaSpec
    have mp := mantissaSpec.progress
    have exponentSpec := scan_exponent_spec source mantissa.end mp.2.2
    rw [exponentRead, WP.spec_ok] at exponentSpec
    have ep := exponentSpec.end_bound mp.2.2
    rw [numberEq]
    dsimp only
    exact ⟨by omega, ep.2⟩
  | @nonzero _ integer mantissa _ _ integerEq _ mantissaRead exponentRead _ finished =>
    have mantissaSpec := scan_mantissa_spec source integer
    rw [mantissaRead, WP.spec_ok] at mantissaSpec
    have mp := mantissaSpec.progress
    have exponentSpec := scan_exponent_spec source mantissa.end mp.2.2
    rw [exponentRead, WP.spec_ok] at exponentSpec
    have ep := exponentSpec.end_bound mp.2.2
    have ending := nonzero_end finished
    rw [ending]
    exact ⟨by omega, ep.2⟩

/-- The translated number scan always returns a parsed number or its Rust
error. Its checked additions and exponent accumulation stay in range. -/
theorem scan_number_total (input : Slice U8) (start : Usize) :
    WP.spec (lex.scan_number input start) (fun _ => True) := by
  unfold lex.scan_number
  by_cases inside : start.val < input.length
  · rw [lexerByteInBounds input start inside]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    all_goals
      simp only [bind_ok, lift, core.convert.num.FromUsizeBool.from]
      apply WP.spec_bind (Usize.add_spec (by scalar_tac))
      intro integer integerEq
      apply WP.spec_bind (scan_mantissa_spec input integer)
      intro result checked
      cases result with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok mantissa =>
        simp only [bind_ok]
        have mp := checked.progress
        apply WP.spec_bind (scan_exponent_spec input mantissa.end mp.2.2)
        intro result exponent
        cases result with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok exp =>
          simp only [bind_ok]
          split
          · apply WP.spec_bind (Usize.add_spec (by scalar_tac))
            intro ending _
            split <;> simp
          · rename_i nonzero
            obtain ⟨digits, run⟩ := checked.significant_digits nonzero
            have size : input.length ≤ Usize.max := input.length_ineq
            have integerBound : integer.val < Usize.max := by
              have h1 := mp.1
              have h2 := mp.2.1
              have h3 := mp.2.2
              omega
            have lastBound : mantissa.last.val < Usize.max := by
              have point := checked.pointEq
              have ending := checked.endEq
              have bounded := checked.within
              have offsets := checked.offsets
              have fracEq : checked.fraction = scannedFraction input integer := rfl
              let left := nonzeroPositions integer.val (integerDigits input integer.val)
              let right := nonzeroPositions (integer.val + (integerDigits input integer.val).length + 1) checked.fraction
              have nonempty : left ++ right ≠ [] := by
                intro empty
                apply nonzero
                apply UScalar.eq_of_val_eq
                simpa [empty, core.num.Usize.MAX, left, right] using offsets.1
              have lastEq : mantissa.last.val = (left ++ right).getLast nonempty := by
                have h := offsets.2
                rw [List.getLast?_eq_some_getLast nonempty] at h
                exact h
              have mem : mantissa.last.val ∈ left ++ right := lastEq ▸ List.getLast_mem nonempty
              rcases List.mem_append.mp mem with inL | inR
              · have lt := (nonzeroPositions_mem inL).2
                omega
              · have lt := (nonzeroPositions_mem inR).2
                have notEmpty : (scannedFraction input integer).isEmpty = false := by
                  cases hf : scannedFraction input integer with
                  | nil => simp [right, fracEq, hf, nonzeroPositions] at inR
                  | cons _ _ => rfl
                simp only [notEmpty, Bool.false_eq_true, ↓reduceIte] at ending
                rw [fracEq] at lt
                omega
            have expBounds := exponent.arithmetic_bound
            exact WP.spec_mono
              (finish_nonzero_spec run integerBound lastBound expBounds.1 expBounds.2)
              (fun _ _ => trivial)
  · rw [lexerByteOutOfBounds input start (Nat.le_of_not_gt inside)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Work witness for `lex.compare_significands_loop`. -/
structure CompareSignificandsWork (source limit : Slice U8) (point last cursor index : Usize)
    (digits : List U8) where
  visits : Nat
  pairs : Nat
  run : lex.compare_significands_loop source last point limit cursor index =
    ok (compareSignificantOctets digits (limit.val.drop index.val))
  work : SignificandCompareWork digits (limit.val.drop index.val) visits pairs
  spanBound : pairs ≤ last.val + 1 - cursor.val
  limitBound : pairs ≤ limit.length - index.val
  visitBound : visits ≤ pairs + 1

/-- The translated endpoint comparison follows the significant source run
and limit suffix, with the work of its stopping and recursive branches. -/
theorem compare_significands_loop_work {source limit : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits)
    (index : Usize) (indexBound : index.val ≤ limit.length) :
    Nonempty (CompareSignificandsWork source limit point last cursor index digits) := by
  obtain ⟨visits, pairs, work⟩ := significand_compare_work digits (limit.val.drop index.val)
  obtain ⟨sourceBound, limitBound, visitBound⟩ := work.bounds
  exact ⟨{
    visits := visits
    pairs := pairs
    run := compare_significands_loop_refines run index indexBound
    work := work
    spanBound := sourceBound.trans run.length_le_interval
    limitBound := by simpa using limitBound
    visitBound := visitBound
  }⟩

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

theorem NumberRangeWork.span_bound {source : Slice U8} {mantissa : lex.Mantissa}
    {adjusted : I128} {visits pairs : Nat}
    (work : NumberRangeWork source mantissa adjusted visits pairs) :
    pairs ≤ mantissa.last.val + 1 - mantissa.first.val := by
  cases work with
  | noComparison => exact Nat.zero_le _
  | lower _ run _ compared => exact compared.bounds.1.trans run.length_le_interval
  | upper _ run _ compared => exact compared.bounds.1.trans run.length_le_interval

private structure RangeComparisonWork (source : Slice U8) (mantissa : lex.Mantissa)
    (adjusted : I128) where
  visits : Nat
  pairs : Nat
  work : NumberRangeWork source mantissa adjusted visits pairs
  pairBound : pairs ≤ source.length - mantissa.first.val
  visitBound : visits ≤ pairs + 1

private theorem range_comparison_work {source : Slice U8} {mantissa : lex.Mantissa}
    {digits : List U8} (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (adjusted : I128) :
    Nonempty (RangeComparisonWork source mantissa adjusted) := by
  by_cases lower : adjusted = (-324)#i128
  · let limit := Array.to_slice lex.BINARY64_MIN_DIGITS
    obtain ⟨visits, pairs, work⟩ := significand_compare_work digits limit.val
    exact
      ⟨{ visits := visits
         pairs := pairs
         work := .lower lower run (compare_significands_refines run) work
         pairBound := work.bounds.1.trans run.length_le_source
         visitBound := work.bounds.2.2 }⟩
  by_cases upper : adjusted = 308#i128
  · let limit := Array.to_slice lex.BINARY64_MAX_DIGITS
    obtain ⟨visits, pairs, work⟩ := significand_compare_work digits limit.val
    exact
      ⟨{ visits := visits
         pairs := pairs
         work := .upper upper run (compare_significands_refines run) work
         pairBound := work.bounds.1.trans run.length_le_source
         visitBound := work.bounds.2.2 }⟩
  exact
    ⟨{ visits := 0
       pairs := 0
       work := .noComparison lower upper
       pairBound := Nat.zero_le _
       visitBound := by decide }⟩

/-- Range-check work witness for `lex.finish_nonzero`. -/
structure RangeWorkBounds (source : Slice U8) (mantissa : lex.Mantissa)
    (result : core.result.Result lex.Number fictionet_proto_json.Error) where
  adjusted : I128
  checked : core.result.Result Unit fictionet_proto_json.Error
  visits : Nat
  pairs : Nat
  ranged : lex.check_range source mantissa adjusted = ok checked
  work : NumberRangeWork source mantissa adjusted visits pairs
  pairBound : pairs ≤ source.length - mantissa.first.val
  visitBound : visits ≤ pairs + 1
  onErr : ∀ error, checked = .Err error → result = .Err error

/-- Both acceptance and range refusal of a nonzero mantissa reach the
translated range check. Its optional comparison has a bounded source span. -/
theorem finish_nonzero_range_work {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} {sign : lex.Sign} {result : core.result.Result lex.Number fictionet_proto_json.Error}
    (scanned : lex.scan_mantissa source integer = ok (.Ok mantissa))
    (nonzero : mantissa.first ≠ core.num.Usize.MAX)
    (finished : lex.finish_nonzero source integer mantissa exp sign = ok result) :
    Nonempty (RangeWorkBounds source mantissa result) := by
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
  obtain ⟨found⟩ := range_comparison_work run adjusted
  refine ⟨{
    adjusted := adjusted
    checked := checked
    visits := found.visits
    pairs := found.pairs
    ranged := read
    work := found.work
    pairBound := found.pairBound
    visitBound := found.visitBound
    onErr := ?_
  }⟩
  intro error refused
  subst checked
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] at finished
  have same : (ok (.Err error) : Result _) = ok result := by simpa using finished
  exact (ok_injective same).symm

end JsonProtoSpec
