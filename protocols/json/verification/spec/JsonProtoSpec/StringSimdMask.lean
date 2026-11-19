module

public import SimdSpec
public import FictionetProtoJson.Groups.lex_special_mask

@[expose] public section

namespace JsonProtoSpec.StringSimd

open Aeneas Aeneas.Std Result SimdSpec
open fictionet_proto_json

/-- Literal ASCII bytes which need neither scalar validation nor escape handling. -/
abbrev Plain (byte : BitVec 8) : Prop :=
  32 ≤ byte.toNat ∧ byte.toNat ≤ 127 ∧ byte.toNat ≠ 34 ∧ byte.toNat ≠ 92

/-- The scan advances only across plain bytes inside the input. -/
def PlainPrefix (input : Slice U8) (start stop : Usize) : Prop :=
  start.val ≤ stop.val ∧ (start.val < stop.val → stop.val ≤ input.val.length) ∧
    ∀ i, start.val ≤ i → i < stop.val → Plain input.val[i]!.bv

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
    PlainPrefix input start start := by
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · omega
  · intro i lower upper
    omega

private theorem loaded_lane (input : Slice U8) (start : Usize)
    (block : fictionet_simd.plain.Bytes 16#usize)
    (loaded : block.val = input.val.slice start.val (start.val + 16))
    (fits : start.val + 16 ≤ input.val.length)
    (j : Nat) (inside : j < 16) :
    (lanes block).getD j 0 = input.val[start.val + j]!.bv := by
  rw [getD_lanes_of_lt block j (by simpa using inside), Array.getElem!_Nat_eq, loaded,
    List.getElem!_slice _ _ _ _ ⟨fits, by omega⟩]

/-- The scan stops at a special byte in a full block or at the first
position where a full block cannot be loaded. Blocks start at `start`. -/
def StopReason (input : Slice U8) (start stop : Usize) : Prop :=
  (∃ blocks : Nat, stop.val = start.val + 16 * blocks ∧
    input.val.length < stop.val + 16) ∨
  (∃ blocks : Nat, start.val + 16 * blocks ≤ stop.val ∧
    stop.val < start.val + 16 * (blocks + 1) ∧
    start.val + 16 * (blocks + 1) ≤ input.val.length ∧
    ¬ Plain input.val[stop.val]!.bv)

private theorem StopReason.prepend {input : Slice U8} {start next stop : Usize}
    (advance : next.val = start.val + 16) (reason : StopReason input next stop) :
    StopReason input start stop := by
  rcases reason with ⟨blocks, boundary, short⟩ | ⟨blocks, lo, hi, fits, marked⟩
  · exact Or.inl ⟨blocks + 1, by omega, short⟩
  · exact Or.inr ⟨blocks + 1, by omega, by omega, by omega, marked⟩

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
      obtain ⟨⟨ordered, bound, plain⟩, reason⟩ := walked
      refine ⟨⟨by omega, ?_, ?_⟩, reason.prepend advance⟩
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
      refine ⟨⟨by omega, by omega, ?_⟩, Or.inr ⟨0, by omega, by omega, by omega, ?_⟩⟩
      · intro i lower upper
        have plainByte := plain (i - start.val) (by omega)
        rw [loaded_lane input start block blockBytes fits _ (by omega),
          show start.val + (i - start.val) = i by omega] at plainByte
        exact plainByte
      · rw [loaded_lane input start block blockBytes fits _ inside,
          show start.val + bits.bv.ctz.toNat = stop.val by omega] at marked
        exact marked
  · have noBlock : loaded = none := by simpa [fits] using loadSpec
    simp only [noBlock, WP.spec_ok]
    exact ⟨prefix_refl input start, Or.inl ⟨0, by omega, by omega⟩⟩
termination_by input.val.length - start.val
decreasing_by omega

/-- The translated scan returns the first special byte in a full block
or the boundary before a partial tail. Every preceding byte is plain. -/
theorem first_special_exact (input : Slice U8) (start : Usize) :
    lex.first_special input start ⦃ stop =>
      PlainPrefix input start stop ∧ StopReason input start stop ⦄ :=
  first_special_loop_spec input start

/-- The full-block probes are the clear blocks crossed plus the final marked
block, when present. A short tail adds one failed load and no mask operation. -/
theorem first_special_probe_bound (input : Slice U8) (start : Usize) :
    lex.first_special input start ⦃ stop =>
      ∃ blocks : Nat, blocks ≤ (input.val.length - start.val) / 16 ∧
        ((stop.val = start.val + 16 * blocks ∧ input.val.length < stop.val + 16) ∨
          (0 < blocks ∧ start.val + 16 * (blocks - 1) ≤ stop.val ∧
            stop.val < start.val + 16 * blocks ∧ ¬ Plain input.val[stop.val]!.bv)) ⦄ := by
  apply WP.spec_mono (first_special_exact input start)
  intro stop walked
  rcases walked.2 with ⟨cleared, ending, short⟩ | ⟨cleared, lower, upper, fits, marked⟩
  · have within := walked.1.2.1
    have bounded : cleared ≤ (input.val.length - start.val) / 16 := by
      by_cases zero : cleared = 0 <;> omega
    exact ⟨cleared, bounded, Or.inl ⟨ending, short⟩⟩
  · exact ⟨cleared + 1, by omega, Or.inr ⟨by omega, by omega, upper, marked⟩⟩

/-- The translated scan skips only plain bytes and stays within the input
whenever it advances. -/
@[step] theorem first_special_spec (input : Slice U8) (start : Usize) :
    lex.first_special input start ⦃ stop => PlainPrefix input start stop ⦄ :=
  WP.spec_mono (first_special_exact input start) fun _ result => result.1

end JsonProtoSpec.StringSimd
