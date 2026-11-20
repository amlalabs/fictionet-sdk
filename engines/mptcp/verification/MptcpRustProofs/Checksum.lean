module

public import FictionetEngineMptcp.Groups.dss_checksum_valid
public import CodecMeaning.Checksum
public import Table

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp Wire

namespace MptcpRustProofs.Checksum

private abbrev Internet := fictionet_codec.checksum.Internet

private theorem word_bytes (w : U16) :
    (core.num.U16.to_be_bytes w).val = beBytes 2 w.val := by
  simp only [core.num.U16.to_be_bytes, Array.from_val, BitVec.toBEBytes]
  norm_num [BitVec.toLEBytes, UScalarTy.numBits, beBytes]
  constructor <;> apply UScalar.eq_of_val_eq
  all_goals simp only [UScalar.val, byte, UScalarTy.numBits]
  all_goals rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem add_word_spec {ty : UScalarTy} (s : Internet) (l : Wire.Bytes)
    (hs : CodecMeaning.Holds s l) (w : UScalar ty) :
    dss.add_word s (UScalar.cast .U16 w) ⦃ t => CodecMeaning.Holds t (l ++ beBytes 2 w.val) ⦄ := by
  let word := UScalar.cast .U16 w
  have hi : Array.index_usize (core.num.U16.to_be_bytes word) 0#usize =
      ok (byte (word.val / 256)) := by simp [Array.index_usize, word_bytes, beBytes]
  have lo : Array.index_usize (core.num.U16.to_be_bytes word) 1#usize =
      ok (byte word.val) := by simp [Array.index_usize, word_bytes, beBytes]
  change dss.add_word s word ⦃ t => CodecMeaning.Holds t (l ++ beBytes 2 w.val) ⦄
  simp only [dss.add_word, lift, bind_ok, hi, lo, CodecMeaning.byte_ok]
  have high := CodecMeaning.holds_byte s l (byte (word.val / 256)) hs
  have low := CodecMeaning.holds_byte _ _ (byte word.val) high
  have cast : beBytes 2 word.val = beBytes 2 w.val := by
    rw [show word.val = w.val % 65536 from by
      simp only [word, UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]]
    exact beBytes_beNat.beBytes_mod 2 w.val
  rw [← cast]
  simpa [beBytes, List.append_assoc] using low

private theorem add_exact_word_spec (s : Internet) (l : Wire.Bytes)
    (hs : CodecMeaning.Holds s l) (w : U16) :
    dss.add_word s w ⦃ t => CodecMeaning.Holds t (l ++ beBytes 2 w.val) ⦄ := by
  have same : UScalar.cast .U16 w = w := by cases w; rfl
  simpa only [same] using add_word_spec s l hs w

def header (dsn ssn length : Nat) : Wire.Bytes :=
  beBytes 8 dsn ++ beBytes 4 ssn ++ beBytes 2 length ++ beBytes 2 0

/-- RFC 9293 section 3.1, RFC 1071 section 1: the checksum a sender writes
for a word sum `n`, the complement of the folded sum. An all-ones sum gives
zero. -/
def complement (n : Nat) : Nat := 65535 - if n = 0 then 0 else (n - 1) % 65535 + 1

/-- RFC 1071 section 1: a receiver's test on the word sum `n` that includes
the checksum field. The folded sum is all ones. -/
def accepts (n : Nat) : Bool := n != 0 && n % 65535 == 0

theorem complement_eq (l : Wire.Bytes) : internetChecksum l = complement (words16 l).sum := by
  unfold internetChecksum onesSum complement
  rw [foldCarries_eq]

theorem accepts_iff (n : Nat) : accepts n = true ↔ foldCarries n = 65535 := by
  unfold accepts
  rw [foldCarries_eq]
  by_cases zero : n = 0
  · simp [zero]
  · simp only [bne_iff_ne, ne_eq, zero, not_false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, true_and, ↓reduceIte]
    omega

theorem checksum_words (dsn : U64) (ssn : U32) (length : U16) (payload : Slice U8) :
    dss.checksum dsn ssn length payload ⦃ v =>
      v.val = complement (words16 (header dsn.val ssn.val length.val ++ payload.val)).sum ⦄ := by
  unfold dss.checksum
  rw [CodecMeaning.new_spec, bind_ok]
  simp only [lift, bind_ok]
  step
  step with add_word_spec _ [] CodecMeaning.holds_new
  step
  step with add_word_spec
  step
  step with add_word_spec
  step with add_word_spec
  step
  step with add_word_spec
  step with add_word_spec
  step with add_exact_word_spec
  step with add_exact_word_spec as ⟨state, holds⟩
  have headerHolds : CodecMeaning.Holds state (header dsn.val ssn.val length.val) := by
    simpa only [header, Nat.shiftRight_eq_div_pow, beBytes, List.append_assoc,
      List.cons_append, List.nil_append, Nat.reducePow, Nat.div_div_eq_div_mul,
      Nat.reduceMul, Nat.div_one, *] using holds
  step with CodecMeaning.run_spec as ⟨_, sum, _, consumed⟩
  rw [consumed]
  apply WP.spec_mono (CodecMeaning.value_holds _ _
    (CodecMeaning.holds_foldl payload.val state _ headerHolds))
  intro value valueFacts
  rw [valueFacts, complement_eq]

/-- The receiver's rule in terms of the sender's value: the field is that
value, or all ones where that value is zero. -/
private theorem accepts_complement (n value : Nat) (bound : value ≤ 65535) :
    accepts (n + value) =
      decide (complement n = value ∨ (complement n = 0 ∧ value = 65535)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold accepts complement
  by_cases zero : n = 0
  · subst zero
    by_cases none : value = 0
    · subst none
      simp
    · simp only [Nat.zero_add, bne_iff_ne, ne_eq, none, not_false_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, true_and, ↓reduceIte, Nat.sub_zero]
      omega
  · have positive : n + value ≠ 0 := by omega
    simp only [bne_iff_ne, ne_eq, positive, not_false_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, true_and, zero, ↓reduceIte]
    omega

/-- Validation is the receiver's test on the sum that includes the received
checksum field: zero and all ones both pass where the rest sums to all ones. -/
theorem checksum_valid_words (dsn : U64) (ssn : U32) (length : U16)
    (payload : Slice U8) (value : U16) :
    dss.checksum_valid dsn ssn length payload value =
      ok (accepts ((words16 (header dsn.val ssn.val length.val ++ payload.val)).sum
        + value.val)) := by
  unfold dss.checksum_valid
  obtain ⟨expected, computed, agrees⟩ := TableProofs.ok_of_spec (checksum_words dsn ssn length payload)
  have valueBound : value.val ≤ 65535 := by scalar_tac
  rw [accepts_complement _ _ valueBound, ← agrees]
  simp only [computed, bind_ok]
  by_cases same : expected = value
  · simp [same]
  · have unequal : expected.val ≠ value.val := fun eq => same (UScalar.eq_of_val_eq eq)
    by_cases zero : expected = 0#u16
    · have none : expected.val = 0 := by rw [zero]; rfl
      have ones : value = core.num.U16.MAX ↔ value.val = 65535 :=
        ⟨fun eq => by rw [eq]; rfl, fun eq => UScalar.eq_of_val_eq (by rw [eq]; rfl)⟩
      rw [if_neg same, if_pos zero]
      congr 1
      apply decide_eq_decide.mpr
      rw [ones]
      constructor
      · exact fun all => .inr ⟨none, all⟩
      · rintro (equal | ⟨-, all⟩)
        · exact absurd equal unequal
        · exact all
    · have some : expected.val ≠ 0 := fun eq => zero (UScalar.eq_of_val_eq (by rw [eq]; rfl))
      simp [same, zero, unequal, some]

end MptcpRustProofs.Checksum
