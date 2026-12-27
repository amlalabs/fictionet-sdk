module

public import SimdSpec
public import FictionetProtoJson.Groups.lex_special_mask
public import FictionetProtoJson.Groups.lex_scan_plain_run_loop
public import JsonProofs.Effect.Lex.Byte
import all Aeneas.Std.Scalar.SaturatingOps
public import FictionetProtoJson.Groups.lex_first_special_loop
public import FictionetProtoJson.Groups.lex_vector_plain_prefix
import all FictionetProtoJson.Groups.lex_first_special_loop
import all FictionetProtoJson.Groups.lex_scan_plain_run_loop
import all FictionetProtoJson.Groups.lex_special_mask
import all FictionetProtoJson.Groups.lex_vector_plain_prefix

@[expose] public section

open Aeneas Aeneas.Std Result SimdSpec
open fictionet_proto_json

namespace JsonProtoSpec.StringSimd

/-- Literal ASCII bytes which need neither scalar validation nor escape handling. -/
abbrev Plain (byte : BitVec 8) : Prop :=
  32 ≤ byte.toNat ∧ byte.toNat ≤ 127 ∧ byte.toNat ≠ 34 ∧ byte.toNat ≠ 92

/-- The scan advances only across plain bytes inside the input. -/
structure PlainPrefix (input : Slice U8) (start stop : Usize) : Prop where
  le_stop : start.val ≤ stop.val
  stop_le : start.val < stop.val → stop.val ≤ input.val.length
  plain : ∀ i, start.val ≤ i → i < stop.val → Plain input.val[i]!.bv

/-- Put a set high bit on each byte that ends a plain run. -/
def special (block : Lanes 16) : Lanes 16 :=
  Lanes.or
    (Lanes.or (Lanes.eq block (Lanes.splat 16 34#8)) (Lanes.eq block (Lanes.splat 16 92#8)))
    (Lanes.or (Lanes.lt block (Lanes.splat 16 32#8)) block)

private theorem special_octet (byte : BitVec 8) :
    (((if byte = 34#8 then 255#8 else 0#8) ||| (if byte = 92#8 then 255#8 else 0#8)) |||
      ((if byte < 32#8 then 255#8 else 0#8) ||| byte)).getLsbD 7 = decide (¬ Plain byte) := by
  revert byte
  decide

private theorem getD_lane (bytes : Lanes n) (i : Nat) (hi : i < n) :
    bytes.getD i 0 = bytes[i] := by
  rw [Vector.getD, _root_.Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
    Vector.getD_getElem?, dite_eq_left hi]

private theorem special_lane (bytes : Lanes 16) (i : Nat) (hi : i < 16) :
    ((special bytes).getD i 0).getLsbD 7 = decide (¬ Plain (bytes.getD i 0)) := by
  rw [getD_lane _ _ hi, getD_lane _ _ hi]
  simp only [special, Lanes.or, Lanes.eq, Lanes.lt, Lanes.splat, Vector.getElem_ofFn,
    Vector.getElem_replicate, Fin.getElem_fin]
  exact special_octet bytes[i]

/-- A zero mask establishes that the whole block consists of plain bytes. -/
theorem mask_clear (bytes : Lanes 16) (clear : Lanes.mask (special bytes) = 0) :
    ∀ i, i < 16 → Plain (bytes.getD i 0) := by
  intro i hi
  have h := (Lanes.mask_eq_zero_iff _).mp clear i hi
  rw [special_lane _ _ hi] at h
  simpa using h

/-- For a nonzero mask, every byte before its first set bit is plain. That
first set bit lies inside the block and names a special byte. -/
theorem least_mark (bytes : Lanes 16) (bits : U64)
    (masked : bits.val = Lanes.mask (special bytes)) (nonzero : bits.bv ≠ 0) :
    let index := bits.bv.ctz.toNat
    index < 16 ∧ ¬ Plain (bytes.getD index 0) ∧
      ∀ i, i < index → Plain (bytes.getD i 0) := by
  dsimp
  have first := BitVec.getLsbD_true_ctz_of_ne_zero nonzero
  change bits.val.testBit bits.bv.ctz.toNat = true at first
  rw [masked, Lanes.mask_testBit] at first
  simp only [Bool.and_eq_true] at first
  obtain ⟨inside, marked⟩ := first
  have bound : bits.bv.ctz.toNat < 16 := of_decide_eq_true inside
  refine ⟨bound, ?_, ?_⟩
  · rw [special_lane _ _ bound] at marked
    exact of_decide_eq_true marked
  · intro i earlier
    have excluded := BitVec.getLsbD_false_of_lt_ctz (x := bits.bv) earlier
    change bits.val.testBit i = false at excluded
    rw [masked, Lanes.mask_testBit, decide_eq_true (by omega : i < 16), Bool.true_and,
      special_lane _ _ (by omega)] at excluded
    simpa using excluded

/-- The translated mask computes the lane circuit used by the string scan. -/
@[step] theorem special_mask_spec (block : fictionet_simd.plain.Bytes 16#usize) :
    lex.special_mask block ⦃ bits => bits.val = Lanes.mask (special (lanes block)) ⦄ := by
  rw [lex.special_mask]
  step as ⟨quote, hquote⟩
  step as ⟨quotes, hquotes⟩
  step as ⟨slash, hslash⟩
  step as ⟨slashes, hslashes⟩
  step as ⟨escapes, hescapes⟩
  step as ⟨limit, hlimit⟩
  step as ⟨controls, hcontrols⟩
  step as ⟨nonPlain, hnonPlain⟩
  step as ⟨masked, hmasked⟩
  step as ⟨bits, hbits⟩
  simp only [hbits, hmasked, hnonPlain, hcontrols, hlimit, hescapes,
    hslashes, hslash, hquotes, hquote, special]
  rfl

private theorem prefix_refl (input : Slice U8) (start : Usize) :
    PlainPrefix input start start where
  le_stop := Nat.le_refl _
  stop_le := by omega
  plain := fun _ _ _ => by omega

private theorem loaded_lane (input : Slice U8) (start : Usize)
    (block : fictionet_simd.plain.Bytes 16#usize)
    (loaded : block.val = input.val.slice start.val (start.val + 16))
    (fits : start.val + 16 ≤ input.val.length)
    (j : Nat) (inside : j < 16) :
    (lanes block).getD j 0 = input.val[start.val + j]!.bv := by
  rw [getD_lanes_of_lt block j (by simpa using inside), Array.getElem!_Nat_eq, loaded,
    List.getElem!_slice _ _ _ _ ⟨fits, by omega⟩]

/-- Witness for a special byte found inside a full 16-byte SIMD block. -/
structure MarkedBlockStop (input : Slice U8) (start stop : Usize) (blocks : Nat) : Prop where
  lower : start.val + 16 * blocks ≤ stop.val
  upper : stop.val < start.val + 16 * (blocks + 1)
  fits : start.val + 16 * (blocks + 1) ≤ input.val.length
  marked : ¬ Plain input.val[stop.val]!.bv

/-- The scan stops at a special byte in a full block or at the first
position where a full block cannot be loaded. Blocks start at `start`. -/
inductive StopReason (input : Slice U8) (start stop : Usize) : Prop where
  | short (blocks : Nat) (ending : stop.val = start.val + 16 * blocks)
      (short : input.val.length < stop.val + 16)
  | marked (blocks : Nat) (m : MarkedBlockStop input start stop blocks)

private theorem StopReason.prepend {input : Slice U8} {start next stop : Usize}
    (advance : next.val = start.val + 16) (reason : StopReason input next stop) :
    StopReason input start stop := by
  cases reason with
  | short blocks boundary short =>
    exact .short (blocks + 1) (by omega) short
  | marked blocks m =>
    exact .marked (blocks + 1)
      { lower := by have := m.lower; omega
        upper := by have := m.upper; omega
        fits := by have := m.fits; omega
        marked := m.marked }

private theorem first_special_loop_spec (input : Slice U8) (start : Usize) :
    lex.first_special_loop start input ⦃ stop =>
      PlainPrefix input start stop ∧ StopReason input start stop ⦄ := by
  rw [lex.first_special_loop]
  apply WP.spec_bind (load_spec 16#usize input start)
  intro loaded loadSpec
  by_cases fits : start.val + 16 ≤ input.val.length
  · obtain ⟨block, rfl, blockBytes⟩ : ∃ block, loaded = some block ∧
        block.val = input.val.slice start.val (start.val + 16) := by
      simpa [fits] using loadSpec
    apply WP.spec_bind (special_mask_spec block)
    intro bits masked
    have inputBound := input.length_ineq
    by_cases zero : bits = 0#u64
    · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have clear : Lanes.mask (special (lanes block)) = 0 :=
        masked.symm.trans (congrArg UScalar.val zero)
      apply WP.spec_bind (Usize.add_spec (x := start) (y := 16#usize) (by simpa using fits.trans inputBound))
      intro advanced advancedVal
      have advance : advanced.val = start.val + 16 := advancedVal
      apply WP.spec_mono (first_special_loop_spec input advanced)
      intro stop walked
      have ordered := walked.1.le_stop
      have bound := walked.1.stop_le
      have plain := walked.1.plain
      refine ⟨{ le_stop := by omega, stop_le := ?_, plain := ?_ }, walked.2.prepend advance⟩
      · intro _
        by_cases progressed : advanced.val < stop.val
        · exact bound progressed
        · omega
      · intro i lower upper
        by_cases localByte : i < advanced.val
        · have plainByte := mask_clear (lanes block) clear (i - start.val) (by omega)
          rw [loaded_lane input start block blockBytes fits _ (by omega),
            show start.val + (i - start.val) = i by omega] at plainByte
          exact plainByte
        · exact plain i (by omega) upper
    · rw [ite_eq_left (bne_iff_ne.mpr zero)]
      have nonzero : bits.val ≠ 0 := fun h =>
        zero (UScalar.eq_of_val_eq (by simpa using h))
      have nonzeroBits : bits.bv ≠ 0 := fun h => nonzero (congrArg BitVec.toNat h)
      obtain ⟨inside, marked, plain⟩ := least_mark (lanes block) bits masked nonzeroBits
      apply WP.spec_bind (lowest_spec bits nonzero)
      intro index indexVal
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize index (by
        rw [UScalar.max_USize_eq]
        omega))
      intro offset offsetVal
      apply WP.spec_mono (Usize.add_spec (x := start) (y := offset) (by omega))
      intro stop stopVal
      refine ⟨{ le_stop := by omega, stop_le := by omega, plain := ?_ }, .marked 0 ?_⟩
      · intro i lower upper
        have plainByte := plain (i - start.val) (by omega)
        rw [loaded_lane input start block blockBytes fits _ (by omega),
          show start.val + (i - start.val) = i by omega] at plainByte
        exact plainByte
      · exact
          { lower := by omega
            upper := by omega
            fits := by omega
            marked := by
              rw [loaded_lane input start block blockBytes fits _ inside,
                show start.val + bits.bv.ctz.toNat = stop.val by omega] at marked
              exact marked }
  · have noBlock : loaded = none := by simpa [fits] using loadSpec
    simp only [noBlock, WP.spec_ok]
    exact ⟨prefix_refl input start, .short 0 (by omega) (by omega)⟩
termination_by input.val.length - start.val
decreasing_by omega

/-- The translated scan returns the first special byte in a full block
or the boundary before a partial tail. Every preceding byte is plain. -/
theorem first_special_exact (input : Slice U8) (start : Usize) :
    lex.first_special input start ⦃ stop =>
      PlainPrefix input start stop ∧ StopReason input start stop ⦄ :=
  first_special_loop_spec input start

/-- Probe-count summary for a `lex.first_special` scan. -/
inductive FirstSpecialProbeOutcome (input : Slice U8) (start stop : Usize) (blocks : Nat) : Prop where
  | shortTail (ending : stop.val = start.val + 16 * blocks)
      (short : input.val.length < stop.val + 16)
  | markedByte (pos : 0 < blocks) (lower : start.val + 16 * (blocks - 1) ≤ stop.val)
      (upper : stop.val < start.val + 16 * blocks) (marked : ¬ Plain input.val[stop.val]!.bv)

/-- The full-block probes are the clear blocks crossed plus the final marked
block, when present. A short tail adds one failed load and no mask operation. -/
theorem first_special_probe_bound (input : Slice U8) (start : Usize) :
    lex.first_special input start ⦃ stop =>
      ∃ blocks : Nat, blocks ≤ (input.val.length - start.val) / 16 ∧
        FirstSpecialProbeOutcome input start stop blocks ⦄ := by
  apply WP.spec_mono (first_special_exact input start)
  intro stop walked
  cases walked.2 with
  | short cleared ending short =>
    have within := walked.1.stop_le
    have bounded : cleared ≤ (input.val.length - start.val) / 16 := by
      by_cases zero : cleared = 0 <;> omega
    exact ⟨cleared, bounded, .shortTail ending short⟩
  | marked cleared m =>
    have := m.lower; have := m.upper; have := m.fits
    exact ⟨cleared + 1, by omega, .markedByte (by omega) (by omega) m.upper m.marked⟩

/-- The translated scan skips only plain bytes and stays within the input
whenever it advances. -/
@[step] theorem first_special_spec (input : Slice U8) (start : Usize) :
    lex.first_special input start ⦃ stop => PlainPrefix input start stop ⦄ :=
  WP.spec_mono (first_special_exact input start) fun _ result => result.1

private theorem saturating_sub_val (limit decoded : Usize) :
    (core.num.Usize.saturating_sub limit decoded).val = limit.val - decoded.val := by
  change (max 0 (limit.val - decoded.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := limit.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

/-- A vector prefix advances only across plain bytes that fit the remaining
decoded-byte budget. When no bytes are skipped, the original state is kept. -/
def VectorPrefix (input : Slice U8) (start limit decoded next count : Usize) : Prop :=
  start.val ≤ next.val ∧ count.val = decoded.val + (next.val - start.val) ∧
    (start.val < next.val → next.val ≤ input.val.length ∧ count.val ≤ limit.val) ∧
    ∀ i, start.val ≤ i → i < next.val → Plain input.val[i]!.bv

/-- Both compile-time choices supply an admissible plain prefix. When the
budget prevents the full vector skip, the scalar loop starts at its old state. -/
@[step] theorem vector_plain_prefix_spec (input : Slice U8) (start limit decoded : Usize) :
    lex.vector_plain_prefix input start limit decoded ⦃ (next : Usize) (count : Usize) =>
      VectorPrefix input start limit decoded next count ⦄ := by
  rw [lex.vector_plain_prefix]
  split
  · step with first_special_spec as ⟨stop, stopSpec⟩
    have monotone := stopSpec.le_stop
    have within := stopSpec.stop_le
    have plain := stopSpec.plain
    step as ⟨length, lengthVal, _⟩
    simp only [lift, bind_ok]
    split
    · simp [VectorPrefix]
      intro i lower upper
      omega
    · rename_i fits
      have allowed : length.val ≤ limit.val - decoded.val := by
        simpa only [gt_iff_lt, UScalar.lt_equiv, saturating_sub_val, Nat.not_lt]
          using fits
      have addRoom : decoded.val + length.val ≤ Usize.max := by
        have hd : decoded.val ≤ Usize.max := by scalar_tac
        have hl : limit.val ≤ Usize.max := by scalar_tac
        omega
      step as ⟨count, countVal⟩
      refine ⟨monotone, ?_, ?_, plain⟩
      · rw [countVal, lengthVal]
      · intro active
        exact ⟨within active, by omega⟩
  · simp [VectorPrefix]
    intro i lower upper
    omega

end JsonProtoSpec.StringSimd

namespace JsonProtoSpec

private theorem slice_read (input : Slice U8) (position : Usize)
    (inside : position.val < input.length) :
    Slice.index_usize input position = ok input.val[position.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem inside]

private theorem below_end (input : Slice U8) (position : Usize) :
    position < Slice.len input ↔ position.val < input.length := by
  rw [UScalar.lt_equiv, Slice.len_val]

theorem next_position_of_lt (input : Slice U8) (position : Usize)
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

theorem scan_plain_run_step (input : Slice U8) (position limit decoded : Usize)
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

private theorem bump (value : Usize) (room : value.val + 1 ≤ Usize.max) :
    ∃ next, value + 1#usize = ok next ∧ next.val = value.val + 1 := by
  have checked := Usize.add_spec (x := value) (y := 1#usize) (by simpa using room)
  cases h : value + 1#usize with
  | ret next => exact ⟨next, rfl, (WP.spec_ok next).mp (h ▸ checked)⟩
  | vis _ _ => simp [h] at checked
  | div => simp [h] at checked

/-- Advance any step-compatible plain-byte scanner over a budgeted plain prefix. -/
theorem advance_plain {α : Type} (input : Slice U8) (limit : Usize)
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
      obtain ⟨next, advance, bumped⟩ := next_position_of_lt input start inside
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
          have tailRun := ih _ smaller next increment evaluated rfl
          exact
            { advances := by have := tailRun.advances; omega
              measures := by have := tailRun.measures; omega
              skipped := fun i low high => by
                by_cases first : i = start.val
                · subst first
                  exact ⟨inside, plain⟩
                · exact tailRun.skipped i (by omega) high
              boundary := tailRun.boundary
              budget := fun _ => tailRun.budget fits }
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
      exact
        { advances := le_rfl
          measures := rfl
          skipped := fun i low high => by omega
          boundary := fun inside plain => startsPlain ⟨inside, plain⟩
          budget := id }

/-- The plain-run wrapper has the same finite-prefix contract. -/
theorem scan_plain_run_prefix (input : Slice U8) (start limit decoded ending count : Usize)
    (evaluated : lex.scan_plain_run input start limit decoded = ok (.Ok (ending, count))) :
    PlainStringRun input start limit decoded ending count := by
  rw [scan_plain_run_eq_loop] at evaluated
  exact scan_plain_run_loop_prefix input start limit decoded ending count evaluated

end JsonProtoSpec
