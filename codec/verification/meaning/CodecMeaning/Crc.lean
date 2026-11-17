import Library
import FictionetCodec.Groups.checksum_Crc

open Aeneas Aeneas.Std Result fictionet_codec

namespace CodecMeaning.Crc

/-- One reflected polynomial step over GF(2). The polynomial is in
least-significant-bit-first representation. -/
def reflectedBit (polynomial state : BitVec 32) : BitVec 32 :=
  if state &&& 1#32 = 0#32 then state >>> 1 else polynomial ^^^ (state >>> 1)

def reflectedBits (polynomial : BitVec 32) : Nat → BitVec 32 → BitVec 32
  | 0, state => state
  | n+1, state => reflectedBits polynomial n (reflectedBit polynomial state)

/-- The bit loop that generates the first CRC lookup table performs
one reflected polynomial step for each remaining bit. The theorem is
uniform in the polynomial, including IEEE and Castagnoli. -/
theorem table_bits {polynomial state : U32} {bit : I32} (remaining : Nat)
    (hbit : bit.val + (remaining : Int) = 8) (hn : 0 ≤ bit.val) :
    ∃ result, checksum.Crc.TABLES_loop0_loop0 polynomial state bit = ok result ∧
      result.bv = reflectedBits polynomial.bv remaining state.bv := by
  induction remaining generalizing bit state with
  | zero =>
    have hstop : ¬ bit < 8#i32 := by scalar_tac
    refine ⟨state, ?_, rfl⟩
    rw [checksum.Crc.TABLES_loop0_loop0]
    simp only [hstop, ↓reduceIte]
  | succ remaining ih =>
    have hgo : bit < 8#i32 := by scalar_tac
    obtain ⟨shifted, hshift, _, hshifted⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec state 1#i32 (by decide) (by decide))
    obtain ⟨next, hnext, hnextVal⟩ := Library.ok_of_spec
      (I32.add_spec (x := bit) (y := 1#i32) (by scalar_tac) (by scalar_tac))
    let step := if state &&& 1#u32 = 0#u32 then shifted else polynomial ^^^ shifted
    have hstep : step.bv = reflectedBit polynomial.bv state.bv := by
      have hzero : state &&& 1#u32 = 0#u32 ↔ state.bv &&& 1#32 = 0#32 := by
        constructor
        · exact fun h => congrArg UScalar.bv h
        · exact fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
      by_cases h : state &&& 1#u32 = 0#u32
      · simp only [step, reflectedBit, h, hzero.mp h, ↓reduceIte]
        exact hshifted
      · simp only [step, reflectedBit, h, mt hzero.mpr h, ↓reduceIte]
        exact congrArg (fun b => polynomial.bv ^^^ b) hshifted
    obtain ⟨result, hrec, hv⟩ := ih (state := step) (bit := next)
      (by scalar_tac) (by scalar_tac)
    refine ⟨result, ?_, ?_⟩
    · rw [checksum.Crc.TABLES_loop0_loop0]
      by_cases h : state &&& 1#u32 = 0#u32 <;>
      simp only [hgo, ↓reduceIte, lift, bind_ok, h, bne_iff_ne, ne_eq, not_true_eq_false,
        not_false_eq_true, hshift, hnext] <;> simpa only [step, h, ↓reduceIte] using hrec
    · simp only [reflectedBits, hv, hstep]

theorem first_table_entry (polynomial state : U32) :
    ∃ result, checksum.Crc.TABLES_loop0_loop0 polynomial state 0#i32 = ok result ∧
      result.bv = reflectedBits polynomial.bv 8 state.bv :=
  table_bits 8 (by decide) (by decide)

end CodecMeaning.Crc
