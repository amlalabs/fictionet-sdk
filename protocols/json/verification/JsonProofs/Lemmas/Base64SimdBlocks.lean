module

public import FictionetProtoJson.Groups.base64_repeated_word
public import JsonProofs.Lemmas.Base64SimdAlphabet
public import JsonProofs.Lemmas.Base64SimdWords
public import SimdSpec.Dispatch
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace JsonProtoSpec.Base64.Simd

open Aeneas Aeneas.Std Result SimdSpec
open fictionet_proto_json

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
      ∀ i (hi : i < 16), (digit block[i].toNat).getD 255 < 64 := by
  rw [classMask, show (65535 : Nat) = 2 ^ 16 - 1 by decide, Lanes.mask_eq_all_ones_iff]
  have lane (i : Nat) (hi : i < 16) :
      ((Lanes.eq (classes block (decodeHigh block)) (Lanes.splat 16 0)).getD i 0).getLsbD 7 = true ↔
        (digit block[i].toNat).getD 255 < 64 := by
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
    digit block[i].toNat = some (candidates block (decodeHigh block))[i].toNat := by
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

private def invalidClassMask (block : Lanes 16) : Nat :=
  Lanes.mask (Lanes.add (classes block (decodeHigh block)) (Lanes.splat 16 127))

private theorem classLane_mark (byte : BitVec 8) : byte.toNat < 128 →
    ((byte + 127#8).getLsbD 7 = false ↔ byte = 0) := by
  revert byte
  decide

private theorem lowClass_lt (byte : BitVec 8) : (lookup lowClasses byte).toNat < 128 := by
  revert byte
  decide

private theorem invalidClassMask_eq_zero (block : Lanes 16) :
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

private theorem encodeGather_refines : lanes base64.ENCODE_GATHER = encodeGather := by
  rw [base64.ENCODE_GATHER, encodeGather]
  rfl

private theorem decodeGather_refines : lanes base64.DECODE_GATHER = decodeGather := by
  rw [base64.DECODE_GATHER, decodeGather]
  rfl

private theorem symbolOffsets_refines : lanes base64.ENCODE_OFFSETS = symbolOffsets := by
  rw [base64.ENCODE_OFFSETS, symbolOffsets]
  rfl

private theorem lowClasses_refines : lanes base64.LOW_CLASS = lowClasses := by
  rw [base64.LOW_CLASS, lowClasses]
  rfl

private theorem highClasses_refines : lanes base64.HIGH_CLASS = highClasses := by
  rw [base64.HIGH_CLASS, highClasses]
  rfl

private theorem decodeOffsets_refines : lanes base64.DECODE_OFFSETS = decodeOffsets := by
  rw [base64.DECODE_OFFSETS, decodeOffsets]
  rfl

/-- The translated broadcast writes the same little-endian bytes in each word. -/
@[step] theorem repeated_word_spec (word : U32) :
    base64.repeated_word word ⦃ r => lanes r = repeatedWord word.bv ⦄ := by
  rw [base64.repeated_word]
  step as ⟨bytes, hbytes⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have hinput : [a, b, c, d] = bytes.val := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hbits : [a.bv, b.bv, c.bv, d.bv] = word.bv.toLEBytes := by
    change [a, b, c, d].map U8.bv = _
    rw [hinput, hbytes, List.map_map, U8.bv_UScalar_mk, List.map_id]
  apply Vector.ext
  intro i hi
  have range : i < 16 := by scalar_tac
  simp only [getElem_lanes, Array.getElem!_Nat_eq, Array.make_val,
    repeatedWord, Vector.getElem_ofFn]
  rw [← hbits]
  interval_cases i <;> rfl

/-- The translated encoder runs the lane circuit for a full four-group block. -/
@[step] theorem encode_block_reduces (block : fictionet_simd.plain.Bytes 16#usize) :
    base64.encode_block block ⦃ r => lanes r = symbols (encodeSextets (lanes block)) ⦄ := by
  rw [base64.encode_block]
  step as ⟨groups, hg⟩
  step as ⟨b, hb⟩
  step as ⟨m0, hm0⟩
  step as ⟨first, hfirst⟩
  step as ⟨c, hc⟩
  step as ⟨m1, hm1⟩
  step as ⟨second, hsecond⟩
  step as ⟨d, hd⟩
  step as ⟨m2, hm2⟩
  step as ⟨third, hthird⟩
  step as ⟨e, he⟩
  step as ⟨m3, hm3⟩
  step as ⟨fourth, hfourth⟩
  step as ⟨left, hleft⟩
  step as ⟨right, hright⟩
  step as ⟨sextets, hsextets⟩
  step as ⟨bound, hbound⟩
  step as ⟨sat, hsat⟩
  step as ⟨lowercase, hlowercase⟩
  step as ⟨adjust, hadjust⟩
  step as ⟨reduced, hreduced⟩
  step as ⟨offsets, hoffsets⟩
  step as ⟨r, hr⟩
  simp only [hr, hoffsets, hreduced, hadjust, hlowercase, hsat, hbound,
    hsextets, hright, hleft, hfourth, hm3, he, hthird, hm2, hd, hsecond, hm1, hc,
    hfirst, hm0, hb, hg, symbols, encodeSextets, encodeGather_refines, symbolOffsets_refines]
  rfl

/-- The translated decoder rejects a block whenever a character class is invalid.
A valid block returns the first twelve lanes of the packing circuit. -/
@[step] theorem decode_block_reduces (block : fictionet_simd.plain.Bytes 16#usize) :
    base64.decode_block block ⦃ r =>
      if classMask (lanes block) = 65535 then
        ∃ bytes, r = some bytes ∧
          lanes bytes = first12 (decodeGathered (candidates (lanes block) (decodeHigh (lanes block))))
      else r = none ⦄ := by
  rw [base64.decode_block]
  step as ⟨shifted, hshifted⟩
  step as ⟨nibble, hnibble⟩
  step as ⟨high, hhigh⟩
  step as ⟨lowClass, hlowClass⟩
  step as ⟨highClass, hhighClass⟩
  step as ⟨classified, hclass⟩
  step as ⟨bias, hbias⟩
  step as ⟨marked, hmarked⟩
  step as ⟨bits, hbits⟩
  have hhigh' : lanes high = decodeHigh (lanes block) := by
    simp only [hhigh, hshifted, hnibble, decodeHigh]
    rfl
  have hmask : bits.val = invalidClassMask (lanes block) := by
    simp only [hbits, hmarked, hbias, hclass, hlowClass, hhighClass, hhigh',
      classes, invalidClassMask, lowClasses_refines, highClasses_refines]
    rfl
  have valid : bits.val = 0 ↔ classMask (lanes block) = 65535 := by
    rw [hmask, invalidClassMask_eq_zero]
  split
  · rename_i bad
    have hinvalid : classMask (lanes block) ≠ 65535 :=
      mt valid.mpr (by scalar_tac)
    simp only [WP.spec_ok, ite_eq_right hinvalid]
  · rename_i good
    have hvalid : classMask (lanes block) = 65535 := valid.mp (by scalar_tac)
    step as ⟨offsets, hoffsets⟩
    step as ⟨underscore, hunderscore⟩
    step as ⟨isUnderscore, hisUnderscore⟩
    step as ⟨underOffset, hunderOffset⟩
    step as ⟨under, hunder⟩
    step as ⟨sum, hsum⟩
    step as ⟨sextets, hsextets⟩
    step as ⟨leadShift, hLeadShift⟩
    step as ⟨leadMask, hLeadMask⟩
    step as ⟨lead, hLead⟩
    step as ⟨trailShift, hTrailShift⟩
    step as ⟨trailMask, hTrailMask⟩
    step as ⟨trail, hTrail⟩
    step as ⟨pairs, hPairs⟩
    step as ⟨upperShift, hUpperShift⟩
    step as ⟨upperMask, hUpperMask⟩
    step as ⟨upper, hUpper⟩
    step as ⟨lower, hLower⟩
    step as ⟨groups, hgroups⟩
    step as ⟨gathered, hgathered⟩
    have decoded : lanes sextets = candidates (lanes block) (decodeHigh (lanes block)) := by
      simp only [hsextets, hsum, hoffsets, hunder, hisUnderscore, hunderscore, hunderOffset,
        hhigh', candidates, decodeOffsets_refines]
      rfl
    have fits (i : Nat) (hi : i < 16) : (lanes sextets)[i].toNat < 64 := by
      rw [decoded]
      have digitAt := (classMask_refines _).mp hvalid i hi
      rwa [candidates_refines _ hvalid i hi] at digitAt
    have trailRefines : lanes trail =
        Lanes.and (Lanes.shr32 (lanes sextets) 8) (repeatedWord 0x00ff_003f) := by
      rw [← decodeTrail_masks_eq _ fits, hTrail, hTrailShift, hTrailMask]
      rfl
    have hbytes : lanes gathered =
        decodeGathered (candidates (lanes block) (decodeHigh (lanes block))) := by
      simp only [hgathered, hgroups, hUpper, hLower, hUpperShift, hUpperMask, hPairs,
        hLead, hLeadShift, hLeadMask, trailRefines, decoded,
        decodeGathered, decodePacked, decodeGather_refines]
      rfl
    step as ⟨a0, ha0⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨a4, ha4⟩
    step as ⟨a5, ha5⟩
    step as ⟨a6, ha6⟩
    step as ⟨a7, ha7⟩
    step as ⟨a8, ha8⟩
    step as ⟨a9, ha9⟩
    step as ⟨a10, ha10⟩
    step as ⟨a11, ha11⟩
    simp only [ite_eq_left hvalid]
    refine ⟨_, rfl, ?_⟩
    rw [← hbytes]
    unfold first12
    apply Vector.ext
    intro i hi
    have range : i < 12 := by scalar_tac
    have inside : i < (16#usize).val := by scalar_tac
    rw [getElem_lanes _ i hi, Vector.getElem_ofFn, getElem_lanes gathered i inside]
    simp only [Array.getElem!_Nat_eq, Array.make_val]
    rw [getElem!_pos gathered.val i (by scalar_tac)]
    interval_cases i
    · exact congrArg U8.bv ha0
    · exact congrArg U8.bv ha1
    · exact congrArg U8.bv ha2
    · exact congrArg U8.bv ha3
    · exact congrArg U8.bv ha4
    · exact congrArg U8.bv ha5
    · exact congrArg U8.bv ha6
    · exact congrArg U8.bv ha7
    · exact congrArg U8.bv ha8
    · exact congrArg U8.bv ha9
    · exact congrArg U8.bv ha10
    · exact congrArg U8.bv ha11

end JsonProtoSpec.Base64.Simd
