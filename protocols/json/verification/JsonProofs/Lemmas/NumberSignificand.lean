module

public import JsonProofs.Lemmas.ParserBounds
public import JsonProofs.Lemmas.LexerBoundaryConstants
public import JsonProofs.Lemmas.MantissaScan
public import FictionetProtoJson.Groups.lex_compare_significands_loop

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The significant source bytes are read in order between their first and
last positions, skipping the decimal point when it lies between them. -/
inductive SignificandDigits (source : Slice U8) (point last : Usize) : Usize → List U8 → Prop where
  | exhausted (past : last.val < cursor.val) : SignificandDigits source point last cursor []
  | digit {cursor slot following : Usize} {octet : U8} {digits : List U8}
      (inside : cursor.val ≤ last.val)
      (located : slot.val = cursor.val + if cursor = point then 1 else 0)
      (read : source.val[slot.val]? = some octet)
      (advance : following.val = slot.val + 1)
      (tail : SignificandDigits source point last following digits) :
      SignificandDigits source point last cursor (octet :: digits)

/-- Compare normalized significant digit sequences as octets. With
nonzero last digits, their order also agrees after padding with zeroes. -/
def compareSignificantOctets : List U8 → List U8 → I8
  | [], [] => 0#i8
  | [], _ :: _ => (-1)#i8
  | _ :: _, [] => 1#i8
  | left :: leftTail, right :: rightTail =>
    if left.val < right.val then (-1)#i8
    else if right.val < left.val then 1#i8
    else compareSignificantOctets leftTail rightTail

private theorem next_byte {position following : Usize} (advance : following.val = position.val + 1) :
    position + 1#usize = ok following := by
  have capacity : following.val ≤ Usize.max := by scalar_tac
  have checked := Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac)
  obtain ⟨actual, computed, value⟩ := Runtime.ok_value checked
  have same : actual = following := UScalar.eq_of_val_eq (value.trans advance.symm)
  exact same ▸ computed

private theorem slice_byte {source : Slice U8} {position : Usize} {octet : U8}
    (read : source.val[position.val]? = some octet) :
    Slice.index_usize source position = ok octet := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨value, computed, equals⟩ := Runtime.ok_value (Slice.index_usize_spec source position inside)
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

/-- An in-bounds interval whose final position differs from the decimal
point has a finite significant-byte sequence. -/
theorem SignificandDigits.of_span (source : Slice U8) (point last cursor : Usize)
    (bounded : last.val < source.length) (pointNotLast : point ≠ last) :
    ∃ digits, SignificandDigits source point last cursor digits := by
  induction rank : last.val + 1 - cursor.val using Nat.strong_induction_on generalizing cursor with
  | h remaining ih =>
    by_cases past : last.val < cursor.val
    · exact ⟨[], .exhausted past⟩
    · have within : cursor.val ≤ last.val := Nat.le_of_not_gt past
      have maximum : source.length ≤ Usize.max := source.length_ineq
      have slotSpec : WP.spec
          (if cursor = point then cursor + 1#usize else ok cursor)
          (fun slot => slot.val = cursor.val + (if cursor = point then 1 else 0) ∧
            slot.val ≤ last.val) := by
        by_cases atPoint : cursor = point
        · rw [ite_eq_left atPoint, ite_eq_left atPoint]
          have equalEnd : cursor ≠ last := atPoint ▸ pointNotLast
          have short : cursor.val < last.val := Nat.lt_of_le_of_ne within
            (fun same => equalEnd (UScalar.eq_of_val_eq same))
          apply WP.spec_mono (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
          intro slot advanced
          exact ⟨advanced, by scalar_tac⟩
        · simp [atPoint, within]
      obtain ⟨slot, _, located, slotBound⟩ := Runtime.ok_value slotSpec
      have inSource : slot.val < source.length := Nat.lt_of_le_of_lt slotBound bounded
      have read : source.val[slot.val]? = some source.val[slot.val] :=
        List.getElem?_eq_getElem inSource
      obtain ⟨following, _, advance⟩ := Runtime.ok_value
        (Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
      have afterSlot : following.val = slot.val + 1 := advance
      have lower : cursor.val ≤ slot.val := by rw [located]; exact Nat.le_add_right _ _
      have smaller : last.val + 1 - following.val < remaining := by omega
      obtain ⟨tail, next⟩ := ih _ smaller following rfl
      exact ⟨_, .digit within located read afterSlot next⟩

/-- The translated mantissa yields an in-bounds significant-byte sequence
whenever it found a nonzero digit. -/
theorem MantissaScanResult.significant_digits {source : Slice U8} {start : Usize}
    {state : lex.Mantissa} (scanned : MantissaScanResult source start (.Ok state))
    (nonzero : state.first ≠ core.num.Usize.MAX) :
    ∃ digits, SignificandDigits source state.point state.last state.first digits := by
  obtain ⟨fraction, _, _, point, ending, bounded, offsets⟩ := scanned
  let integer := integerDigits source start.val
  let left := nonzeroPositions start.val integer
  let right := nonzeroPositions (state.point.val + 1) fraction
  change MantissaOffsets state
    ((left ++ nonzeroPositions (start.val + integer.length + 1) fraction).head?.getD Usize.max)
    ((left ++ nonzeroPositions (start.val + integer.length + 1) fraction).getLast?.getD start.val) at offsets
  change state.point.val = start.val + integer.length at point
  rw [← point] at offsets
  change MantissaOffsets state ((left ++ right).head?.getD Usize.max)
    ((left ++ right).getLast?.getD start.val) at offsets
  obtain ⟨first, last⟩ := offsets
  have present : left ++ right ≠ [] := by
    intro empty
    apply nonzero
    apply UScalar.eq_of_val_eq
    simpa [empty, core.num.Usize.MAX] using first
  rw [List.getLast?_eq_some_getLast present] at last
  change state.last.val = (left ++ right).getLast present at last
  have lastMember : state.last.val ∈ left ++ right :=
    last ▸ List.getLast_mem present
  have endOffset : state.end.val = state.point.val +
      (if fraction.isEmpty then 0 else fraction.length + 1) := by simpa only [point] using ending
  have ⟨inSource, pointNotLast⟩ : state.last.val < source.length ∧ state.point ≠ state.last := by
    rcases List.mem_append.mp lastMember with inInteger | inFraction
    · have position := (nonzeroPositions_mem inInteger).2
      change state.last.val < start.val + integer.length at position
      refine ⟨by omega, ?_⟩
      intro equal
      rw [equal] at point
      omega
    · have position := nonzeroPositions_mem inFraction
      change state.point.val + 1 ≤ state.last.val ∧
        state.last.val < (state.point.val + 1) + fraction.length at position
      have notEmpty : fraction.isEmpty = false := by
        cases fraction <;> simp_all [right, nonzeroPositions]
      simp only [notEmpty, Bool.false_eq_true, ↓reduceIte] at endOffset
      refine ⟨by omega, ?_⟩
      intro equal
      rw [equal] at position
      omega
  exact SignificandDigits.of_span source state.point state.last state.first inSource pointNotLast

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
  obtain ⟨actual, result, negative⟩ := Runtime.ok_value (IScalar.neg_step value notMin)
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
          obtain ⟨next, added, nextVal⟩ := Runtime.ok_value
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

/-- The binary64 endpoint comparison applied to an already-normalized
decimal. Interior exponents require no digit comparison. -/
def binary64RangeOctets (significant : List U8) (adjusted : Int) : Bool :=
  if adjusted < -324 ∨ 308 < adjusted then false
  else if adjusted = -324 then
    decide (0 ≤ (compareSignificantOctets significant lex.BINARY64_MIN_DIGITS.val).val)
  else if adjusted = 308 then
    decide ((compareSignificantOctets significant lex.BINARY64_MAX_DIGITS.val).val ≤ 0)
  else true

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

end JsonProtoSpec
