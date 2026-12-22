module

public import FictionetProtoJson.Groups.base64_repeated_word
public import JsonProofs.Record.Base64.SimdLanes
import Mathlib.Tactic.IntervalCases
public import FictionetProtoJson.Groups.base64_decode_block
public import FictionetProtoJson.Groups.base64_encode_block
import all FictionetProtoJson.Groups.base64_DECODE_GATHER
import all FictionetProtoJson.Groups.base64_DECODE_OFFSETS
import all FictionetProtoJson.Groups.base64_ENCODE_GATHER
import all FictionetProtoJson.Groups.base64_ENCODE_OFFSETS
import all FictionetProtoJson.Groups.base64_HIGH_CLASS
import all FictionetProtoJson.Groups.base64_LOW_CLASS
import all FictionetProtoJson.Groups.base64_decode_block
import all FictionetProtoJson.Groups.base64_encode_block
import all FictionetProtoJson.Groups.base64_repeated_word

@[expose] public section

namespace JsonProtoSpec.Base64.Simd

open Aeneas Aeneas.Std Result SimdSpec
open fictionet_proto_json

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
