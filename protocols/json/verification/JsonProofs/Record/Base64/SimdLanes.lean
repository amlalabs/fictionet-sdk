module

public import JsonProofs.Record.Base64.SimdAlphabet
public import JsonProofs.Record.Base64.SimdWords
public import SimdSpec.Dispatch
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace JsonProtoSpec.Base64.Simd

open Aeneas Aeneas.Std Result SimdSpec

/-- Four copies of a little-endian 32-bit word. -/
def repeatedWord (word : BitVec 32) : Lanes 16 :=
  Vector.ofFn fun i => word.toLEBytes[i.val % 4]!

/-- Map the first twelve input bytes to four little-endian words in group order. -/
def encodeGather : Lanes 16 :=
  #v[2#8, 1, 0, 15, 5, 4, 3, 15, 8, 7, 6, 15, 11, 10, 9, 15]

/-- Collect the three decoded bytes of every word in output order. -/
def decodeGather : Lanes 16 :=
  #v[2#8, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, 15, 15, 15, 15]

/-- Extract the four sextets of each input group into four separate lanes. -/
def encodeSextets (block : Lanes 16) : Lanes 16 :=
  let groups := Lanes.shuffle block encodeGather
  let first := Lanes.and (Lanes.shr32 groups 18) (repeatedWord 0x3f)
  let second := Lanes.and (Lanes.shr32 groups 4) (repeatedWord 0x3f00)
  let third := Lanes.and (Lanes.shl32 groups 10) (repeatedWord 0x003f_0000)
  let fourth := Lanes.and (Lanes.shl32 groups 24) (repeatedWord 0x3f00_0000)
  Lanes.or (Lanes.or first second) (Lanes.or third fourth)

/-- Pack the four decoded sextets into each little-endian word. -/
def decodePacked (sextets : Lanes 16) : Lanes 16 :=
  let lead := Lanes.and (Lanes.shl32 sextets 6) (repeatedWord 0x0fc0_0fc0)
  let trail := Lanes.and (Lanes.shr32 sextets 8) (repeatedWord 0x00ff_003f)
  let pairs := Lanes.or lead trail
  let upper := Lanes.and (Lanes.shl32 pairs 12) (repeatedWord 0x00ff_f000)
  Lanes.or upper (Lanes.shr32 pairs 16)

/-- Gather the twelve decoded bytes in output order. -/
def decodeGathered (sextets : Lanes 16) : Lanes 16 :=
  Lanes.shuffle (decodePacked sextets) decodeGather

/-- The high nibble of each decoder lane. -/
def decodeHigh (block : Lanes 16) : Lanes 16 :=
  Lanes.and (Lanes.shr32 block 4) (Lanes.splat 16 15)

/-- Bit i of the mask records whether lane i has a zero character class. -/
def classMask (block : Lanes 16) : Nat :=
  Lanes.mask (Lanes.eq (classes block (decodeHigh block)) (Lanes.splat 16 0))

private theorem highNibble_word (word : BitVec 32) (i : Nat) :
    (word >>> 4).toLEBytes[i]! &&& 15#8 = highNibble word.toLEBytes[i]! := by
  rw [highNibble, word_byte_eq (word >>> 4), word_byte_eq word]
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases nibble : bit < 4
  · have h₄ : 4 + bit < 8 := by omega
    have pos : 4 + (8 * i + bit) = 8 * i + (4 + bit) := by omega
    simp only [decide_eq_true hb, decide_eq_true h₄, Bool.true_and, pos]
  · have zero : (15#8).getLsbD bit = false := by
      change (15 : Nat).testBit bit = false
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [zero, Bool.and_false]

/-- The mask drops the bits shifted in from the next lane and keeps the
original lane's high nibble. -/
theorem decodeHigh_lane (block : Lanes 16) (i : Nat) (hi : i < 16) :
    (decodeHigh block)[i] = highNibble block[i] := by
  have lane : i % 4 < 4 := by omega
  have lanePos : 4 * (i / 4) + i % 4 = i := by omega
  have h := highNibble_word (Lanes.word block (i / 4)) (i % 4)
  rw [word_byte block _ _ lane (by omega)] at h
  simp only [decodeHigh, Lanes.and, Lanes.shr32, Lanes.mapWords, Lanes.splat,
    Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_replicate]
  rw [show (15 : BitVec 8) = 15#8 by rfl]
  simpa only [lanePos] using h

/-- The complete mask means every byte is a member of the alphabet. -/
theorem classMask_refines (block : Lanes 16) :
    classMask block = 65535 ↔
      ∀ i (hi : i < 16), (b64Digit block[i].toNat).getD 255 < 64 := by
  rw [classMask, show (65535 : Nat) = 2 ^ 16 - 1 by decide, Lanes.mask_eq_all_ones_iff]
  have lane (i : Nat) (hi : i < 16) :
      ((Lanes.eq (classes block (decodeHigh block)) (Lanes.splat 16 0)).getD i 0).getLsbD 7 = true ↔
        (b64Digit block[i].toNat).getD 255 < 64 := by
    simp only [getD_lane _ _ hi, Lanes.eq, Lanes.splat, Vector.getElem_ofFn, Fin.getElem_fin,
      Vector.getElem_replicate, classes_lane block _ i hi (decodeHigh_lane block i hi)]
    rw [← classLane_refines]
    change (if classLane block[i] = 0#8 then 255#8 else 0#8).getLsbD 7 = true ↔
      classLane block[i] = 0#8
    by_cases valid : classLane block[i] = 0#8
    · simp [valid]
    · simp [valid]
  exact ⟨fun all i hi => (lane i hi).mp (all i hi), fun all i hi => (lane i hi).mpr (all i hi)⟩

/-- In a valid block each candidate is the exact scalar-decoder sextet. -/
theorem candidates_refines (block : Lanes 16) (valid : classMask block = 65535)
    (i : Nat) (hi : i < 16) :
    b64Digit block[i].toNat = some (candidates block (decodeHigh block))[i].toNat := by
  rw [candidates_lane block _ i hi (decodeHigh_lane block i hi)]
  exact candidateLane_refines _ ((classLane_refines _).mpr ((classMask_refines block).mp valid i hi))

private theorem mask_sextet (byte : BitVec 8) : byte.toNat < 64 →
    byte &&& 0x3f#8 = byte &&& 0xff#8 := by
  revert byte
  decide

/-- The two trailing sextets can use the same six-bit mask after validation. -/
theorem decodeTrail_masks_eq (sextets : Lanes 16)
    (fits : ∀ i (hi : i < 16), sextets[i].toNat < 64) :
    Lanes.and (Lanes.shr32 sextets 8) (repeatedWord 0x003f_003f) =
      Lanes.and (Lanes.shr32 sextets 8) (repeatedWord 0x00ff_003f) := by
  apply Vector.ext
  intro i hi
  simp only [Lanes.and, Lanes.shr32, Lanes.mapWords, repeatedWord,
    Vector.getElem_ofFn, Fin.getElem_fin]
  have positions : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases positions with h | h | h | h <;> rw [h]
  · congr 1
    decide +kernel
  · congr 1
    decide +kernel
  · have source : 4 * (i / 4) + 3 < 16 := by omega
    have shifted : ((Lanes.word sextets (i / 4)) >>> 8).toLEBytes[2]! =
        (Lanes.word sextets (i / 4)).toLEBytes[3]! := by
      apply BitVec.eq_of_toNat_eq
      simp only [word_byte_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [shifted, word_byte sextets _ _ (by decide) source]
    rw [show (0x003f_003f : BitVec 32).toLEBytes[2]! = 0x3f#8 by decide +kernel,
      show (0x00ff_003f : BitVec 32).toLEBytes[2]! = 0xff#8 by decide +kernel]
    exact mask_sextet _ (fits _ source)
  · congr 1
    decide +kernel

/-- Mask marking any lane whose class byte is nonzero. -/
def invalidClassMask (block : Lanes 16) : Nat :=
  Lanes.mask (Lanes.add (classes block (decodeHigh block)) (Lanes.splat 16 127))

private theorem classLane_mark (byte : BitVec 8) : byte.toNat < 128 →
    ((byte + 127#8).getLsbD 7 = false ↔ byte = 0) := by
  revert byte
  decide

private theorem lowClass_lt (byte : BitVec 8) : (lookup lowClasses byte).toNat < 128 := by
  revert byte
  decide

/-- The invalid-class mask is zero exactly when every lane has a zero class. -/
theorem invalidClassMask_eq_zero (block : Lanes 16) :
    invalidClassMask block = 0 ↔ classMask block = 65535 := by
  rw [invalidClassMask, classMask, Lanes.mask_eq_zero_iff,
    show (65535 : Nat) = 2 ^ 16 - 1 by decide, Lanes.mask_eq_all_ones_iff]
  have lane (i : Nat) (inside : i < 16) :
      ((Lanes.add (classes block (decodeHigh block)) (Lanes.splat 16 127)).getD i 0).getLsbD 7 = false ↔
      ((Lanes.eq (classes block (decodeHigh block)) (Lanes.splat 16 0)).getD i 0).getLsbD 7 = true := by
    simp only [Vector.getD, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
      Vector.getD_getElem?, dite_eq_left inside, Lanes.add, Lanes.eq, Lanes.splat,
      Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_replicate]
    let category := (classes block (decodeHigh block))[i]
    have bound : category.toNat < 128 := by
      simp only [category, classes, Lanes.and, Vector.getElem_ofFn, Fin.getElem_fin,
        shuffle_lane, BitVec.toNat_and]
      exact lt_of_le_of_lt Nat.and_le_left (lowClass_lt block[i])
    change (category + 127#8).getLsbD 7 = false ↔
      (if category = 0#8 then 255#8 else 0#8).getLsbD 7 = true
    rw [classLane_mark category bound]
    by_cases valid : category = 0#8
    · simp [valid]
    · simp [valid]
  exact ⟨fun all i hi => (lane i hi).mp (all i hi), fun all i hi => (lane i hi).mpr (all i hi)⟩

/-- Discard the final four lanes of a decoded block. -/
def first12 (block : Lanes 16) : Lanes 12 :=
  Vector.ofFn fun i => block[i.val]'(by have := i.isLt; omega)

/-- The vector and translated array have the same list of byte values. -/
theorem lanes_toNat {N : Usize} (bytes : fictionet_simd.plain.Bytes N) :
    (lanes bytes).toList.map BitVec.toNat = bytes.val.map UScalar.val := by
  simp [lanes, Vector.toList, List.map_map, Function.comp_def]

end JsonProtoSpec.Base64.Simd
