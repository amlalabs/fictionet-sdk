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

private theorem normalized_checksum (l : Wire.Bytes) :
    (if internetChecksum l = 0 then 65535 else internetChecksum l) =
      65535 - (words16 l).sum % 65535 := by
  unfold internetChecksum onesSum
  rw [foldCarries_eq]
  split <;> split <;> omega

theorem checksum_words (dsn : U64) (ssn : U32) (length : U16) (payload : Slice U8) :
    dss.checksum dsn ssn length payload ⦃ v =>
      v.val = 65535 - (words16 (header dsn.val ssn.val length.val ++ payload.val)).sum % 65535 ⦄ := by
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
  step with CodecMeaning.value_holds _ _
    (CodecMeaning.holds_foldl payload.val state _ headerHolds) as ⟨value, valueFacts⟩
  rw [← normalized_checksum, ← valueFacts]
  split
  · rename_i zero
    simp [zero, core.num.U16.MAX]
    rfl
  · rename_i nonzero
    have nz : value.val ≠ 0 := by scalar_tac
    simp [nz]

/-- Validation agrees with the spec for any received checksum, including
the two legal representations of zero. -/
theorem checksum_valid_words (dsn : U64) (ssn : U32) (length : U16)
    (payload : Slice U8) (value : U16) :
    dss.checksum_valid dsn ssn length payload value =
      ok (((65535 - (words16 (header dsn.val ssn.val length.val ++ payload.val)).sum % 65535)
        % 65535) == value.val % 65535) := by
  unfold dss.checksum_valid
  obtain ⟨expected, computed, agrees⟩ := TableProofs.ok_of_spec (checksum_words dsn ssn length payload)
  simp only [computed, bind_ok, ← agrees]
  split
  · rename_i eq
    simp [eq]
  · rename_i diff
    have unequal : expected.val ≠ value.val := fun eq => diff (UScalar.eq_of_val_eq eq)
    have expectedBound : expected.val ≤ 65535 := by scalar_tac
    have valueBound : value.val ≤ 65535 := by scalar_tac
    have positive : 0 < expected.val := by rw [agrees]; omega
    split
    · rename_i ones
      have largest : expected.val = 65535 := by rw [ones]; rfl
      have zero : value = 0#u16 ↔ value.val % 65535 = 0 := by
        constructor
        · rintro rfl; decide
        · intro residues
          apply UScalar.eq_of_val_eq
          change value.val = 0
          omega
      simp only [largest, Nat.mod_self]
      by_cases empty : value = 0#u16
      · simp [empty]
      · have nonzero : 0 ≠ value.val % 65535 := Ne.symm (mt zero.mpr empty)
        simp [empty, nonzero]
    · rename_i notOnes
      have notMax : expected.val ≠ 65535 := fun e => notOnes (UScalar.eq_of_val_eq e)
      have below : expected.val < 65535 := by omega
      have differs : expected.val % 65535 ≠ value.val % 65535 := by omega
      simp [differs]

end MptcpRustProofs.Checksum
