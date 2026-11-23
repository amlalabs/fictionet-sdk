import FictionetLayerIp
import IpProtoSpec

/-! # Reassembly against RFC 3168 section 5.3

The layer records the ECN codepoint of every fragment of a datagram in
reassembly as one bit of a mask (`reasm::Reassembly::mark_ecn`: bit `c` for
codepoint `c`), refuses the set when CE (3) and Not-ECT (0) are both seen,
and writes into the reassembled header the codepoint `reasm::ecn_of` gives
from the mask and the offset-zero fragment's codepoint.

`ecn_rfc`: for every list of codepoints of the fragments, every mask that
holds exactly their bits, and every offset-zero codepoint among them, when
CE and Not-ECT are not both among them, the translated `ecn_of` gives a
codepoint that meets `FictionetSpec.Ip.EcnReassembly`, RFC 3168 section 5.3
as `rfc/ip` states it: "if any fragment of an IP packet to be reassembled
has the CE codepoint set" the result is CE, and "Reassembly of a fragmented
packet MUST NOT change the ECN codepoint when all of the fragments carry the
same codepoint". -/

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

end IpLayerReassemble
