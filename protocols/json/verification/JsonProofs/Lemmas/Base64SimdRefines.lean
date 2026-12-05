module

public import JsonProofs.Lemmas.Base64SimdContract
public import JsonProofs.Lemmas.Base64SimdLists
public import JsonProofs.Lemmas.Base64SimdPacking
import all JsonProtoSpec.Base64

@[expose] public section

open Aeneas Aeneas.Std Result SimdSpec

namespace JsonProtoSpec.Base64

open Simd

private theorem first12_laneNat (bytes : Lanes 16) (i : Nat) (hi : i < 12) :
    laneNat (first12 bytes) i = laneNat bytes i := by
  have inside : i < 16 := by omega
  simp only [laneNat, getD_lane _ i hi, getD_lane _ i inside, first12, Vector.getElem_ofFn]

/-- The translated encoder agrees with the RFC on a block's four full groups. -/
theorem encode_block_refines : EncodeBlockRefines := by
  intro block
  apply WP.spec_mono (encode_block_reduces block)
  intro result reduced
  rw [List.map_take, ← lanes_toNat result, ← lanes_toNat block, reduced]
  apply encode_lists
  intro g hg
  obtain ⟨first, second, third, fourth⟩ := encode_group_refines (lanes block) g hg
  simp only [groupNats, List.range', List.map_cons, List.map_nil, laneNat, encode,
    first, second, third, fourth]

/-- The translated decoder agrees with the RFC on all sixteen-symbol blocks. -/
theorem decode_block_refines : DecodeBlockRefines := by
  intro block
  apply WP.spec_mono (decode_block_reduces block)
  intro result reduced
  let text := lanes block
  let sextets := candidates text (decodeHigh text)
  change (if classMask text = 65535 then
    ∃ bytes, result = some bytes ∧ lanes bytes = first12 (decodeGathered sextets)
    else result = none) at reduced
  split at reduced
  · rename_i valid
    obtain ⟨bytes, rfl, bytesRefine⟩ := reduced
    simp only [Option.map_some]
    rw [← lanes_toNat bytes, ← lanes_toNat block, bytesRefine]
    symm
    apply decode_lists text sextets (first12 (decodeGathered sextets))
    · intro i hi
      simp only [laneNat, getD_lane _ i hi]
      rw [← b64Digit_eq]
      exact candidates_refines text valid i hi
    · intro g hg
      have fits (i : Nat) (hi : i < 16) : sextets[i].toNat < 64 :=
        (b64Symbol_of_digit (candidates_refines text valid i hi)).1
      obtain ⟨first, second, third⟩ := decode_group_refines sextets g hg fits
      have h0 : 3 * g < 12 := by omega
      have h1 : 3 * g + 1 < 12 := by omega
      have h2 : 3 * g + 2 < 12 := by omega
      change [laneNat (first12 (decodeGathered sextets)) (3 * g),
        laneNat (first12 (decodeGathered sextets)) (3 * g + 1),
        laneNat (first12 (decodeGathered sextets)) (3 * g + 2)] = _
      rw [first12_laneNat _ _ h0, first12_laneNat _ _ h1, first12_laneNat _ _ h2]
      simp only [laneNat, decodedGroup, first, second, third]
  · rename_i invalid
    have fails : ¬ (∀ i (hi : i < 16), (b64Digit text[i].toNat).getD 255 < 64) :=
      mt (classMask_refines text).mpr invalid
    obtain ⟨i, failsAt⟩ := Classical.not_forall.mp fails
    obtain ⟨hi, bad⟩ := Classical.not_forall.mp failsAt
    have badDigit : digit (laneNat text i) = none := by
      rw [laneNat, getD_lane text i hi, ← b64Digit_eq]
      cases h : b64Digit text[i].toNat with
      | none => rfl
      | some sextet =>
        exfalso
        apply bad
        rw [h]
        exact (b64Symbol_of_digit h).1
    have reference := decode_list_invalid text i hi badDigit
    rw [reduced]
    change none = decode (block.val.map UScalar.val)
    rw [← lanes_toNat block]
    exact reference.symm

end JsonProtoSpec.Base64
