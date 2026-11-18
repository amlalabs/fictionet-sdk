module

public import FictionetProtoJson.Groups.base64_repeated_word
public import JsonProtoSpec.Base64SimdAlphabet
public import SimdSpec.Dispatch
public import SimdSpec.Words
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
  let first := Lanes.shl32 (Lanes.and sextets (repeatedWord 0x3f)) 18
  let second := Lanes.shl32 (Lanes.and sextets (repeatedWord 0x3f00)) 4
  let third := Lanes.and (Lanes.shr32 sextets 10) (repeatedWord 0x0fc0)
  let fourth := Lanes.shr32 sextets 24
  Lanes.or (Lanes.or first second) (Lanes.or third fourth)

/-- Gather the twelve decoded bytes in output order. -/
def decodeGathered (sextets : Lanes 16) : Lanes 16 :=
  Lanes.shuffle (decodePacked sextets) decodeGather

/-- The high nibble of each decoder lane. -/
def decodeHigh (block : Lanes 16) : Lanes 16 :=
  Lanes.and (Lanes.shr32 block 4) (Lanes.splat 16 15)

/-- Bit i of the mask records whether lane i has a zero character class. -/
def classMask (block : Lanes 16) : Nat :=
  Lanes.mask (Lanes.eq (classes block (decodeHigh block)) (Lanes.splat 16 0))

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
  step as ⟨zero, hzero⟩
  step as ⟨equals, hequals⟩
  step as ⟨bits, hbits⟩
  have hhigh' : lanes high = decodeHigh (lanes block) := by
    simp only [hhigh, hshifted, hnibble, decodeHigh]
    rfl
  have hmask : bits.val = classMask (lanes block) := by
    simp only [hbits, hequals, hzero, hclass, hlowClass, hhighClass, hhigh',
      classes, classMask, lowClasses_refines, highClasses_refines]
    rfl
  split
  · rename_i bad
    have hinvalid : classMask (lanes block) ≠ 65535 := by scalar_tac
    simp only [WP.spec_ok, ite_eq_right hinvalid]
  · rename_i good
    have hvalid : classMask (lanes block) = 65535 := by scalar_tac
    step as ⟨offsets, hoffsets⟩
    step as ⟨underscore, hunderscore⟩
    step as ⟨isUnderscore, hisUnderscore⟩
    step as ⟨underOffset, hunderOffset⟩
    step as ⟨under, hunder⟩
    step as ⟨sum, hsum⟩
    step as ⟨sextets, hsextets⟩
    step as ⟨m0, hm0⟩
    step as ⟨a, ha⟩
    step as ⟨first, hfirst⟩
    step as ⟨m1, hm1⟩
    step as ⟨b, hb⟩
    step as ⟨second, hsecond⟩
    step as ⟨c, hc⟩
    step as ⟨m2, hm2⟩
    step as ⟨third, hthird⟩
    step as ⟨fourth, hfourth⟩
    step as ⟨left, hleft⟩
    step as ⟨right, hright⟩
    step as ⟨groups, hgroups⟩
    step as ⟨gathered, hgathered⟩
    have hbytes : lanes gathered =
        decodeGathered (candidates (lanes block) (decodeHigh (lanes block))) := by
      simp only [hgathered, hgroups, hleft, hright, hfirst, hsecond, hthird, hfourth, ha, hb, hc,
        hm0, hm1, hm2, hsextets, hsum, hoffsets, hunder, hisUnderscore, hunderscore, hunderOffset,
        hhigh', decodeGathered, decodePacked, candidates, decodeOffsets_refines, decodeGather_refines]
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
