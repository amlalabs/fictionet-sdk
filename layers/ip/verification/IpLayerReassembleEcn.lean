import FictionetLayerIp
import Ip.Facts.ProtoSpec

/-! # Reassembly: RFC 3168 section 5.3 for `reasm::ecn_of` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

/-- The bits of a mask built by setting bit `c` for every `c` of a list. -/
theorem testBit_fold (codes : List Nat) (acc k : Nat) :
    (codes.foldl (fun acc c => acc ||| 2 ^ c) acc).testBit k =
      (acc.testBit k || decide (k ∈ codes)) := by
  induction codes generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons]
    by_cases h : k = c
    · subst h; simp
    · have h' : ¬ c = k := fun e => h e.symm
      simp [h, h']

/-- A mask's bit 3 set, read as `&&& 8`. -/
theorem and_eight (n : Nat) : (n &&& 8 ≠ 0) ↔ n.testBit 3 = true := by
  have : n &&& 8 = n &&& 2 ^ 3 := rfl
  rw [this, Nat.and_two_pow]
  cases n.testBit 3 <;> simp

/-- The translated `ecn_of`. -/
theorem ecn_of_eq (seen first : U8) :
    reasm.ecn_of seen first =
      ok (if seen.val &&& 8 ≠ 0 then 3#u8 else first &&& 3#u8) := by
  unfold reasm.ecn_of
  simp only [lift]
  by_cases h : seen.val &&& 8 ≠ 0
  · simp [h]
  · have hv : (seen &&& 8#u8) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and]
      simpa using h
    simp [hv, h]

/-- RFC 3168 section 5.3 (`EcnReassembly`): the codepoint the layer writes
into a reassembled datagram. `codes` are the fragments' ECN codepoints,
`seen` the mask the layer holds of them, `first` the offset-zero fragment's
TOS or Traffic Class bits (its codepoint is the low two). -/
theorem ecn_rfc (codes : List Nat) (seen first : U8)
    (hseen : seen.val = codes.foldl (fun acc c => acc ||| 2 ^ c) 0)
    (hfirst : first.val % 4 ∈ codes)
    (hmix : ¬ (0 ∈ codes ∧ 3 ∈ codes)) :
    ∃ r, reasm.ecn_of seen first = ok r ∧ FictionetSpec.Ip.EcnReassembly codes r.val := by
  have bit : (seen.val &&& 8 ≠ 0) ↔ 3 ∈ codes := by
    rw [and_eight, hseen, testBit_fold]
    simp
  rw [ecn_of_eq]
  refine ⟨_, rfl, ?_⟩
  by_cases ce : 3 ∈ codes
  · have hs : seen.val &&& 8 ≠ 0 := bit.mpr ce
    simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte]
    have three : (3#u8).val = 3 := rfl
    rw [three]
    refine ⟨by omega, fun _ => ⟨fun z => hmix ⟨z, ce⟩, rfl⟩, ?_⟩
    intro code _ all
    exact all 3 ce
  · have hs : ¬ (seen.val &&& 8 ≠ 0) := fun h => ce (bit.mp h)
    simp only [hs, ↓reduceIte]
    have hv : (first &&& 3#u8).val = first.val % 4 := by
      simp only [UScalar.val_and]
      have : (3#u8).val = 2 ^ 2 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    rw [hv]
    refine ⟨Nat.mod_lt _ (by decide), fun h => absurd h ce, ?_⟩
    intro code _ all
    exact all _ hfirst

#print axioms ecn_rfc

/-! ## Multi-slot IPv4/IPv6 reassembly engine (`layers/ip/src/reasm.rs`) -/
end IpLayerReassemble
