module

public import SimdSpec.Lanes
public import SimdSpec.Lowest
public import SimdSpec.Mask
public import SimdSpec.Transfer
public import SimdSpec.Words

public section

/-! Concrete checks for the translated SIMD operations. -/

open Aeneas Aeneas.Std Result
open fictionet_simd SimdSpec

namespace SimdExamples

/-- The empty array is a valid width for broadcast. -/
theorem empty_splat : plain.splat 0#usize 42#u8 ⦃ out => (lanes out).toList = [] ⦄ := by
  apply WP.spec_mono (splat_spec _ _)
  intro out h
  rw [h]
  decide

def left : plain.Bytes 2#usize := Array.make _ [255#u8, 0#u8]
def right : plain.Bytes 2#usize := Array.make _ [1#u8, 1#u8]

/-- 255 plus 1 wraps to zero in the first lane. -/
theorem wrapping_sum : plain.add left right ⦃ out => (lanes out).toList = [0#8, 1#8] ⦄ := by
  apply WP.spec_mono (add_spec _ _)
  intro out h
  rw [h]
  decide

/-- Subtracting 1 from zero saturates in the second lane. -/
theorem saturating_difference :
    plain.subs left right ⦃ out => (lanes out).toList = [254#8, 0#8] ⦄ := by
  apply WP.spec_mono (subs_spec _ _)
  intro out h
  rw [h]
  decide

def table : plain.Bytes 32#usize :=
  Array.make _ ((List.range 32).map fun i => (UScalar.mk (BitVec.ofNat 8 i) : U8))

/-- A high index byte still selects lane 15 in each of the two table blocks. -/
theorem shuffle_two_blocks :
    plain.shuffle table (Array.repeat 32#usize 255#u8) ⦃ out =>
      (lanes out).toList = List.replicate 16 15#8 ++ List.replicate 16 31#8 ⦄ := by
  apply WP.spec_mono (shuffle_spec _ _ (by decide))
  intro out h
  rw [h]
  decide

/-- A partial table block fails the translated width assertion. -/
theorem shuffle_refuses_partial_block :
    plain.shuffle (Array.repeat 3#usize 0#u8) (Array.repeat 3#usize 255#u8) =
      fail .assertionFailure := by
  simp [plain.shuffle, core.num.Usize.is_multiple_of, UScalar.is_multiple_of, massert]

def input : Slice U8 := Slice.from [8#u8, 13#u8, 21#u8, 34#u8] (by scalar_tac)
def replacement : plain.Bytes 2#usize := Array.make _ [55#u8, 89#u8]

/-- A load may end exactly at the end of the slice. -/
theorem load_at_end :
    plain.load 2#usize input 2#usize ⦃ out =>
      ∃ value, out = some value ∧ value.val = [21#u8, 34#u8] ⦄ := by
  apply WP.spec_mono (load_spec _ _ _)
  intro out h
  simpa [input, List.slice] using h

/-- A load one byte past the slice returns no value. -/
theorem load_past_end : plain.load 2#usize input 3#usize ⦃ out => out = none ⦄ := by
  apply WP.spec_mono (load_spec _ _ _)
  intro out h
  simpa [input] using h

/-- A successful store replaces the chosen bytes and preserves the outer bytes. -/
theorem store_in_middle :
    plain.store input 1#usize replacement ⦃ out =>
      out.1 = some () ∧ out.2.val = [8#u8, 55#u8, 89#u8, 34#u8] ⦄ := by
  apply WP.spec_mono (store_spec _ _ _)
  intro out h
  simpa [input, replacement, List.setSlice!] using h

/-- A store past the end returns the original slice. -/
theorem store_past_end :
    plain.store input 3#usize replacement ⦃ out => out = (none, input) ⦄ := by
  apply WP.spec_mono (store_spec _ _ _)
  intro out h
  simpa [input] using h

def words : plain.Bytes 8#usize :=
  Array.make _ [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8]

private theorem word_bytes (word : BitVec 32) :
    let tail1 := (word >>> 8).setWidth 24
    let tail2 := (tail1 >>> 8).setWidth 16
    let tail3 := (tail2 >>> 8).setWidth 8
    word.toLEBytes = [word.setWidth 8, tail1.setWidth 8, tail2.setWidth 8, tail3] := by
  dsimp only
  conv_lhs =>
    rw [BitVec.toLEBytes, ite_eq_left (show (32 : Nat) > 0 by decide)]
    rw [BitVec.toLEBytes, ite_eq_left (show (24 : Nat) > 0 by decide)]
    rw [BitVec.toLEBytes, ite_eq_left (show (16 : Nat) > 0 by decide)]
    rw [BitVec.toLEBytes, ite_eq_left (show (8 : Nat) > 0 by decide)]
    rw [BitVec.toLEBytes, ite_eq_right (show ¬ (0 : Nat) > 0 by decide)]
  rfl

set_option maxRecDepth 4096 in
/-- A left shift moves bytes within each word and drops each word's high byte. -/
theorem independent_word_shift :
    plain.shl32 8#u32 words ⦃ out => (lanes out).toList = [0#8, 1#8, 2#8, 3#8, 0#8, 5#8, 6#8, 7#8] ⦄ := by
  apply WP.spec_mono (shl32_spec _ _ (by decide))
  intro out h
  rw [h]
  simp only [Lanes.shl32, Lanes.mapWords, word_bytes]
  decide +kernel

set_option maxRecDepth 4096 in
/-- A right shift by the word width yields zero in every lane. -/
theorem shift_full_word_width :
    plain.shr32 32#u32 words ⦃ out => (lanes out).toList = List.replicate 8 0#8 ⦄ := by
  apply WP.spec_mono (shr32_spec _ _ (by decide))
  intro out h
  rw [h]
  simp only [Lanes.shr32, Lanes.mapWords, word_bytes]
  decide +kernel

/-- The high bits of lanes 1 and 2 pack to the integer 6. -/
theorem pack_high_bits :
    plain.mask (Array.make 4#usize [127#u8, 128#u8, 255#u8, 0#u8]) ⦃ out => out.val = 6 ⦄ := by
  apply WP.spec_mono (mask_spec _ (by decide))
  intro out h
  rw [h]
  decide

set_option maxRecDepth 4096 in
/-- The least significant set bit of 6 is bit 1. -/
theorem locate_lowest_bit : plain.lowest 6#u64 ⦃ out => out.val = 1 ⦄ := by
  apply WP.spec_mono (lowest_spec _ (by decide))
  intro out h
  rw [h]
  decide

end SimdExamples
