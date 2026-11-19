module

public import JsonProtoSpec.ParserProgress
public import JsonProtoSpec.NumberSignificand

@[expose] public section

namespace JoseJsonProgress

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec JsonProtoSpec.Runtime

/-- Every entry into the binary64 endpoint comparison either stops or
reads equal digits and advances both cursors. -/
inductive SignificandChecks (source limit : Slice U8) (point last : Usize) :
    Usize → Usize → Nat → Prop where
  | sourceEnd (past : last.val < cursor.val) :
      SignificandChecks source limit point last cursor index 1
  | limitEnd (within : cursor.val ≤ last.val) (done : index = Slice.len limit) :
      SignificandChecks source limit point last cursor index 1
  | unequal {slot : Usize} (within : cursor.val ≤ last.val) (more : index.val < limit.length)
      (located : slot.val = cursor.val + if cursor = point then 1 else 0)
      (sourceRead : source.val[slot.val]? = some left) (limitRead : limit.val[index.val]? = some right)
      (distinct : left ≠ right) : SignificandChecks source limit point last cursor index 1
  | equal {slot : Usize} (within : cursor.val ≤ last.val) (more : index.val < limit.length)
      (located : slot.val = cursor.val + if cursor = point then 1 else 0)
      (sourceRead : source.val[slot.val]? = some byte) (limitRead : limit.val[index.val]? = some byte)
      (advanceSource : next.val = slot.val + 1) (advanceLimit : nextIndex.val = index.val + 1)
      (tail : SignificandChecks source limit point last next nextIndex checks) :
      SignificandChecks source limit point last cursor index (checks + 1)

/-- The limit advances by one on every recursive call, including when the
source contains a decimal point between the first and last digits. -/
theorem SignificandChecks.bound {source limit : Slice U8} {point last cursor index : Usize}
    {checks : Nat} (run : SignificandChecks source limit point last cursor index checks) :
    checks ≤ limit.length - index.val + 1 := by
  induction run with
  | sourceEnd _ | limitEnd _ _ | unequal _ _ _ _ _ _ => omega
  | equal _ more _ _ _ _ advanceLimit _ ih => omega

/-- The endpoint comparison follows a finite check trace. The number of
entries is bounded by each side's remaining digits plus one final entry. -/
theorem compare_significands_loop_work {source limit : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits)
    (index : Usize) (withinLimit : index.val ≤ limit.length) :
    ∃ checks, SignificandChecks source limit point last cursor index checks ∧
      checks ≤ digits.length + 1 ∧ checks ≤ limit.length - index.val + 1 ∧
      lex.compare_significands_loop source last point limit cursor index =
        ok (compareSignificantOctets digits (limit.val.drop index.val)) := by
  have compared := compare_significands_loop_refines (limit := limit) run index withinLimit
  suffices ∃ checks, SignificandChecks source limit point last cursor index checks ∧ checks ≤ digits.length + 1 by
    obtain ⟨checks, trace, count⟩ := this
    exact ⟨checks, trace, count, trace.bound, compared⟩
  clear compared
  induction run generalizing index with
  | exhausted past => exact ⟨1, .sourceEnd past, by simp⟩
  | @digit cursor slot following byte digits within located read advance tail ih =>
    by_cases done : index = Slice.len limit
    · exact ⟨1, .limitEnd within done, by simp⟩
    have more : index.val < limit.length := by
      have different : index.val ≠ limit.length := fun same =>
        done (UScalar.eq_of_val_eq (by simpa using same))
      omega
    let other := limit.val[index.val]
    have limitRead : limit.val[index.val]? = some other := List.getElem?_eq_getElem more
    by_cases same : byte = other
    · have lengthFits := limit.length_ineq
      obtain ⟨next, _, added⟩ := ok_value (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextOffset : next.val = index.val + 1 := added
      obtain ⟨checks, rest, bounded⟩ := ih next (by omega)
      exact ⟨checks + 1, .equal within more located read (same.symm ▸ limitRead) advance nextOffset rest,
        by simp [Nat.add_le_add_right bounded 1]⟩
    · exact ⟨1, .unequal within more located read limitRead same, by simp⟩

/-- A binary64 endpoint scan starts at the mantissa's first significant
digit and the first byte of the selected constant. -/
theorem compare_significands_work {source limit : Slice U8} {mantissa : lex.Mantissa}
    {digits : List U8} (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits) :
    ∃ checks, SignificandChecks source limit mantissa.point mantissa.last mantissa.first 0#usize checks ∧
      checks ≤ digits.length + 1 ∧ checks ≤ limit.length + 1 ∧
      lex.compare_significands source mantissa limit = ok (compareSignificantOctets digits limit.val) := by
  simpa [lex.compare_significands] using
    compare_significands_loop_work (limit := limit) run 0#usize (by scalar_tac)

/-- The range check visits a significand loop only at an endpoint exponent.
The fixed endpoint arrays bound its work in either spelling mode. -/
theorem check_range_comparison_work {source : Slice U8} {mantissa : lex.Mantissa}
    {digits : List U8} (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (adjusted : I128) :
    ∃ checks, checks ≤ digits.length + 1 ∧ checks ≤ 752 ∧
      (if adjusted = (-324)#i128 then
        SignificandChecks source (Aeneas.Std.Array.to_slice lex.BINARY64_MIN_DIGITS)
          mantissa.point mantissa.last mantissa.first 0#usize checks
      else if adjusted = 308#i128 then
        SignificandChecks source (Aeneas.Std.Array.to_slice lex.BINARY64_MAX_DIGITS)
          mantissa.point mantissa.last mantissa.first 0#usize checks
      else checks = 0) ∧
      lex.check_range source mantissa adjusted =
        ok (if binary64RangeOctets digits adjusted.val then .Ok () else .Err .NumberRange) := by
  have range := check_range_refines run adjusted
  by_cases low : adjusted = (-324)#i128
  · obtain ⟨checks, trace, sourceBound, limitBound, _⟩ :=
      compare_significands_work (limit := Aeneas.Std.Array.to_slice lex.BINARY64_MIN_DIGITS) run
    exact ⟨checks, sourceBound, by simpa using limitBound, by simpa only [low, ↓reduceIte] using trace, range⟩
  · by_cases high : adjusted = 308#i128
    · obtain ⟨checks, trace, sourceBound, limitBound, _⟩ :=
        compare_significands_work (limit := Aeneas.Std.Array.to_slice lex.BINARY64_MAX_DIGITS) run
      have atMost : checks ≤ 310 := by simpa using limitBound
      exact ⟨checks, sourceBound, by omega, by simpa only [ite_eq_right low, ite_eq_left high] using trace, range⟩
    · exact ⟨0, by omega, by decide, by simp only [low, high, ↓reduceIte], range⟩

private theorem advance_inside {input : Slice U8} {position : Usize}
    (inside : position.val < input.length) : ∃ ending, position + 1#usize = ok ending := by
  have lengthBound := input.length_ineq
  obtain ⟨ending, added, _⟩ := ok_value
    (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
  exact ⟨ending, added⟩

/-- One entry into the translated whitespace loop either stops, refuses
canonical whitespace, or advances one byte in the alternate spelling. -/
inductive WhitespaceChecks (input : Slice U8) (spelling : Spelling) :
    Usize → core.result.Result Usize fictionet_proto_json.Error → Nat → Prop where
  | stop (done : ¬ WhitespaceAt input start.val) :
      WhitespaceChecks input spelling start (.Ok start) 1
  | refuse (canonical : spelling = .Canonical) (space : WhitespaceAt input start.val) :
      WhitespaceChecks input spelling start (.Err .NonCanonical) 1
  | next (alternate : spelling = .Alternate) (space : WhitespaceAt input start.val)
      (advance : start + 1#usize = ok following)
      (tail : WhitespaceChecks input spelling following result checks) :
      WhitespaceChecks input spelling start result (checks + 1)

private theorem whitespace_inside {input : Slice U8} {start : Usize}
    (space : WhitespaceAt input start.val) : start.val < input.length := by
  obtain ⟨_, found, _⟩ := space
  exact (List.getElem?_eq_some_iff.mp found).1

private theorem whitespace_trace {input : Slice U8} {start ending : Usize}
    (ordered : start.val ≤ ending.val)
    (spaces : ∀ offset, start.val ≤ offset → offset < ending.val → WhitespaceAt input offset)
    (done : ¬ WhitespaceAt input ending.val) :
    WhitespaceChecks input .Alternate start (.Ok ending) (ending.val - start.val + 1) := by
  induction rank : ending.val - start.val using Nat.strong_induction_on generalizing start with
  | h remaining ih =>
    by_cases equal : start = ending
    · subst start
      have one : remaining + 1 = 1 := by omega
      simpa only [one] using (WhitespaceChecks.stop (input := input) (spelling := .Alternate) done)
    · have different : start.val ≠ ending.val := fun same => equal (UScalar.eq_of_val_eq same)
      have space := spaces start.val (Nat.le_refl _) (by omega)
      obtain ⟨following, advanced⟩ := advance_inside (whitespace_inside space)
      have nextOffset := advance_value advanced
      have smaller : ending.val - following.val < remaining := by omega
      have tail := ih _ smaller (start := following) (by omega)
        (fun offset lower upper => spaces offset (by omega) upper) rfl
      have count : ending.val - following.val + 1 + 1 = remaining + 1 := by omega
      rw [← count]
      exact .next rfl space advanced tail

/-- The charged whitespace trace takes one entry per consumed byte and
one more to stop. A canonical refusal takes one entry. The bound also
covers starting positions at or beyond the end of the source. -/
theorem skip_loop_work (input : Slice U8) (spelling : Spelling) (start : Usize) :
    ∃ result checks, parse.skip_loop input spelling start = ok result ∧
      WhitespaceChecks input spelling start result checks ∧
      checks ≤ input.length - start.val + 1 ∧
      (match result with
       | .Ok ending => checks = ending.val - start.val + 1
       | .Err _ => checks = 1) := by
  obtain ⟨result, returned, checked⟩ := ok_value (skip_loop_spec input start spelling)
  cases result with
  | Err error =>
    obtain ⟨rfl, canonical, space⟩ := checked
    exact ⟨_, 1, returned, .refuse canonical space, by omega, rfl⟩
  | Ok ending =>
    obtain ⟨ordered, bounded, spaces, done, unchanged⟩ := checked
    cases spelling with
    | Canonical =>
      have equal := unchanged rfl
      subst ending
      exact ⟨_, 1, returned, .stop done, by omega, by simp⟩
    | Alternate =>
      exact ⟨_, _, returned, whitespace_trace ordered spaces done, by omega, rfl⟩

end JoseJsonProgress
