module

public import JsonProofs.Lemmas.LexerByte
public import JsonProofs.Lemmas.StringSimdPrefix
public import FictionetProtoJson.Groups.lex_scan_plain_run_loop
public import FictionetProtoJson.Groups.lex_scan_string_reference_body_loop

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec

/-- An unescaped ASCII byte of a JSON string body. -/
def PlainStringByte (byte : U8) : Prop :=
  32 ≤ byte.val ∧ byte.val ≤ 127 ∧ byte ≠ 34#u8 ∧ byte ≠ 92#u8

instance (byte : U8) : Decidable (PlainStringByte byte) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The translated byte predicate recognizes exactly the plain ASCII cases. -/
theorem plain_string_byte_spec (byte : U8) :
    lex.plain_string_byte byte = ok (decide (PlainStringByte byte)) := by
  unfold lex.plain_string_byte PlainStringByte
  by_cases lo : 32 ≤ byte.val
  · by_cases hi : byte.val ≤ 127
    · by_cases quote : byte = 34#u8 <;> by_cases slash : byte = 92#u8 <;>
        simp [UScalar.le_equiv, lo, hi, quote, slash]
    · simp [UScalar.le_equiv, lo, hi]
  · simp [UScalar.le_equiv, lo]

private theorem slice_read (input : Slice U8) (position : Usize)
    (inside : position.val < input.length) :
    Slice.index_usize input position = ok input.val[position.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem inside]

private theorem below_end (input : Slice U8) (position : Usize) :
    position < Slice.len input ↔ position.val < input.length := by
  rw [UScalar.lt_equiv, Slice.len_val]

private theorem next_position (input : Slice U8) (position : Usize)
    (inside : position.val < input.length) :
    ∃ next, position + 1#usize = ok next ∧ next.val = position.val + 1 := by
  have bound := input.length_ineq
  have add := Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac)
  cases h : position + 1#usize with
  | ret next => exact ⟨next, rfl, (WP.spec_ok next).mp (h ▸ add)⟩
  | vis _ _ => simp [h] at add
  | div => simp [h] at add

/-- A scan stops before a special byte or at the end of the input. -/
theorem scan_plain_run_loop_stop (input : Slice U8) (position limit decoded : Usize)
    (special : ∀ h : position.val < input.length, ¬ PlainStringByte input.val[position.val]) :
    lex.scan_plain_run_loop input position limit decoded = ok (.Ok (position, decoded)) := by
  rw [lex.scan_plain_run_loop]
  by_cases inside : position.val < input.length
  · simp only [ite_eq_left ((below_end input position).mpr inside), slice_read input position inside,
      bind_ok, plain_string_byte_spec, decide_eq_false (special inside), Bool.false_eq_true, ↓reduceIte]
  · rw [ite_eq_right (mt (below_end input position).mp inside)]

private theorem scan_plain_run_step (input : Slice U8) (position limit decoded : Usize)
    (inside : position.val < input.length) (plain : PlainStringByte input.val[position.val]) :
    lex.scan_plain_run_loop input position limit decoded = (do
      let count ← decoded + 1#usize
      if count > limit then ok (.Err Error.StringLimit)
      else
        let next ← position + 1#usize
        lex.scan_plain_run_loop input next limit count) := by
  rw [lex.scan_plain_run_loop]
  simp only [ite_eq_left ((below_end input position).mpr inside), slice_read input position inside,
    bind_ok, plain_string_byte_spec, decide_eq_true plain, ↓reduceIte]

private theorem scalar_at_plain (input : Slice U8) (position next : Usize)
    (inside : position.val < input.length) (plain : PlainStringByte input.val[position.val])
    (positionAdd : position + 1#usize = ok next) :
    lex.scalar_at input position =
      ok (.Ok (next, core.convert.num.FromU32U8.from input.val[position.val], .Canonical)) := by
  obtain ⟨lo, hi, quote, slash⟩ := plain
  rw [lex.scalar_at, lexerByteInBounds input position inside]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  · contradiction
  · contradiction
  · have lower : 32#u8 ≤ (input.val[position.val]'inside) := (UScalar.le_equiv _ _).mpr lo
    have upper : (input.val[position.val]'inside) ≤ 127#u8 := (UScalar.le_equiv _ _).mpr hi
    have nonzero : ¬ (input.val[position.val]'inside) ≤ 31#u8 := by
      rw [UScalar.le_equiv, show (31#u8).val = 31 by rfl]
      omega
    have zeroLower : 0#u8 ≤ (input.val[position.val]'inside) := by scalar_tac
    simp [zeroLower, nonzero, lower, upper, positionAdd, lift]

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
  obtain ⟨next, advance, _⟩ := next_position input position inside
  have hwidth : lex.utf8_width (core.convert.num.FromU32U8.from input.val[position.val]) =
      ok 1#usize := by
    have hi : input.val[position.val].val ≤ 127 := plain.2.1
    simp [lex.utf8_width, UScalar.le_equiv, core.convert.num.FromU32U8.from_val_eq, hi]
  rw [lex.scan_string_reference_body_loop, lexerByteInBounds input position inside]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, plain.2.2.1, ↓reduceIte,
    scalar_at_plain input position next inside plain advance, advance]
  dsimp only [uncurry]
  simp [hwidth]

private theorem bump (value : Usize) (room : value.val + 1 ≤ Usize.max) :
    ∃ next, value + 1#usize = ok next ∧ next.val = value.val + 1 := by
  have checked := Usize.add_spec (x := value) (y := 1#usize) (by simpa using room)
  cases h : value + 1#usize with
  | ret next => exact ⟨next, rfl, (WP.spec_ok next).mp (h ▸ checked)⟩
  | vis _ _ => simp [h] at checked
  | div => simp [h] at checked

private theorem advance_plain {α : Type} (input : Slice U8) (limit : Usize)
    (run : Usize → Usize → Result (core.result.Result α fictionet_proto_json.Error))
    (runStep : ∀ (pos decoded : Usize) (inside : pos.val < input.val.length),
      PlainStringByte input.val[pos.val] →
      run pos decoded = (do
        let count ← decoded + 1#usize
        if count > limit then ok (.Err Error.StringLimit)
        else
          let next ← pos + 1#usize
          run next count))
    (start stop decoded updated : Usize) (ordered : start.val ≤ stop.val)
    (within : stop.val ≤ input.val.length) (fits : updated.val ≤ limit.val)
    (count : updated.val = decoded.val + (stop.val - start.val))
    (plain : ∀ i (inside : i < input.val.length), start.val ≤ i → i < stop.val →
      PlainStringByte input.val[i]) :
    run start decoded = run stop updated := by
  induction fuelEq : stop.val - start.val using Nat.strong_induction_on generalizing start decoded with
  | h fuel ih =>
    by_cases active : start.val < stop.val
    · have sourceBound := input.length_ineq
      have limitBound : limit.val ≤ Usize.max := by scalar_tac
      have inside : start.val < input.val.length := by omega
      have here := plain start.val inside (Nat.le_refl _) active
      obtain ⟨next, advanced, nextVal⟩ := bump start (by omega)
      obtain ⟨consumed, added, consumedVal⟩ := bump decoded (by omega)
      have allowed : consumed ≤ limit := (UScalar.le_equiv _ _).mpr (by omega)
      rw [runStep start decoded inside here, added, bind_ok,
        ite_eq_right (not_lt_of_ge allowed), advanced, bind_ok]
      apply ih (stop.val - next.val) (by omega) next consumed
      · omega
      · omega
      · intro i hi lower upper
        exact plain i hi (by omega) upper
      · rfl
    · have sameStart : start = stop := UScalar.eq_of_val_eq (by omega)
      have sameCount : decoded = updated := UScalar.eq_of_val_eq (by omega)
      rw [sameStart, sameCount]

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

private theorem plain_bv_iff (byte : U8) : StringSimd.Plain byte.bv ↔ PlainStringByte byte := by
  constructor
  · rintro ⟨lo, hi, quote, slash⟩
    exact ⟨lo, hi, fun h => quote (congrArg UScalar.val h), fun h => slash (congrArg UScalar.val h)⟩
  · rintro ⟨lo, hi, quote, slash⟩
    exact ⟨lo, hi, fun h => quote (UScalar.eq_of_val_eq h), fun h => slash (UScalar.eq_of_val_eq h)⟩

/-- The optional SIMD prefix has exactly the effect of the scalar run,
including its checked additions and first error. -/
theorem scan_plain_run_eq_loop (input : Slice U8) (position limit decoded : Usize) :
    lex.scan_plain_run input position limit decoded = lex.scan_plain_run_loop input position limit decoded := by
  have checked := StringSimd.vector_plain_prefix_spec input position limit decoded
  cases evaluated : lex.vector_plain_prefix input position limit decoded with
  | ret pair =>
    rw [evaluated, WP.spec_ok] at checked
    rcases pair with ⟨next, count⟩
    obtain ⟨ordered, counted, bounded, skipped⟩ := checked
    rw [lex.scan_plain_run, evaluated, bind_ok]
    by_cases active : position.val < next.val
    · obtain ⟨within, fits⟩ := bounded active
      have bytesPlain (i : Nat) (inside : i < input.val.length)
          (lower : position.val ≤ i) (upper : i < next.val) : PlainStringByte input.val[i] := by
        have h := skipped i lower upper
        rw [getElem!_pos input.val i inside] at h
        exact (plain_bv_iff _).mp h
      exact (advance_plain input limit (fun atPos size => lex.scan_plain_run_loop input atPos limit size)
        (fun atPos size inside byte => scan_plain_run_step input atPos limit size inside byte)
        position next decoded count ordered within fits counted bytesPlain).symm
    · have samePos : next = position := UScalar.eq_of_val_eq (by omega)
      have sameCount : count = decoded := UScalar.eq_of_val_eq (by omega)
      rw [samePos, sameCount]
      rfl
  | vis _ _ => simp [evaluated] at checked
  | div => simp [evaluated] at checked

/-- A special initial byte leaves the position and count unchanged. -/
theorem scan_plain_run_stop (input : Slice U8) (position limit decoded : Usize)
    (special : ∀ h : position.val < input.length, ¬ PlainStringByte input.val[position.val]) :
    lex.scan_plain_run input position limit decoded = ok (.Ok (position, decoded)) := by
  rw [scan_plain_run_eq_loop]
  exact scan_plain_run_loop_stop input position limit decoded special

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
      obtain ⟨next, advance, bumped⟩ := next_position input position inside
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

/-- A successful run advanced by plain bytes and stopped before a special
byte or at the end of the input. -/
structure PlainStringRun (input : Slice U8) (start limit decoded ending count : Usize) : Prop where
  advances : start.val ≤ ending.val
  measures : count.val + start.val = decoded.val + ending.val
  skipped : ∀ i, start.val ≤ i → i < ending.val →
    ∃ h : i < input.length, PlainStringByte input.val[i]
  boundary : ∀ h : ending.val < input.length, ¬ PlainStringByte input.val[ending.val]
  budget : decoded.val ≤ limit.val → count.val ≤ limit.val

/-- A translated scalar run counts exactly one decoded byte for each byte
it skips, and leaves the first special byte for the scalar scanner. -/
theorem scan_plain_run_loop_prefix (input : Slice U8) (start limit decoded ending count : Usize)
    (evaluated : lex.scan_plain_run_loop input start limit decoded = ok (.Ok (ending, count))) :
    PlainStringRun input start limit decoded ending count := by
  induction rank : input.length - start.val using Nat.strong_induction_on
      generalizing start decoded with
  | h remaining ih =>
    by_cases startsPlain : ∃ h : start.val < input.length, PlainStringByte input.val[start.val]
    · obtain ⟨inside, plain⟩ := startsPlain
      obtain ⟨next, advance, bumped⟩ := next_position input start inside
      rw [scan_plain_run_step input start limit decoded inside plain] at evaluated
      cases hcount : decoded + 1#usize with
      | ret increment =>
        have sum := UScalar.add_equiv decoded 1#usize
        rw [hcount, Result.match.ok] at sum
        have counted : increment.val = decoded.val + 1 := sum.2.1
        simp only [hcount, bind_ok] at evaluated
        by_cases over : increment > limit
        · simp [over] at evaluated
        · rw [ite_eq_right over, advance, bind_ok] at evaluated
          have fits : increment.val ≤ limit.val :=
            (UScalar.le_equiv _ _).mp (le_of_not_gt over)
          have smaller : input.length - next.val < remaining := by omega
          obtain ⟨advances, measures, skipped, boundary, budget⟩ :=
            ih _ smaller next increment evaluated rfl
          refine ⟨by omega, by omega, ?_, boundary, fun _ => budget fits⟩
          intro i low high
          by_cases first : i = start.val
          · subst first
            exact ⟨inside, plain⟩
          · exact skipped i (by omega) high
      | vis _ _ => simp [hcount] at evaluated
      | div => simp [hcount] at evaluated
    · have stopped := scan_plain_run_loop_stop input start limit decoded
        (fun inside plain => startsPlain ⟨inside, plain⟩)
      rw [stopped] at evaluated
      have pair := core.result.Result.Ok.inj (Result.ok_injective evaluated)
      have sameEnd : start = ending := congrArg Prod.fst pair
      have sameCount : decoded = count := congrArg Prod.snd pair
      subst ending
      subst count
      refine ⟨le_rfl, rfl, ?_, fun inside plain => startsPlain ⟨inside, plain⟩, id⟩
      intro i low high
      omega

/-- The plain-run wrapper has the same finite-prefix contract. -/
theorem scan_plain_run_prefix (input : Slice U8) (start limit decoded ending count : Usize)
    (evaluated : lex.scan_plain_run input start limit decoded = ok (.Ok (ending, count))) :
    PlainStringRun input start limit decoded ending count := by
  rw [scan_plain_run_eq_loop] at evaluated
  exact scan_plain_run_loop_prefix input start limit decoded ending count evaluated

end JsonProtoSpec
