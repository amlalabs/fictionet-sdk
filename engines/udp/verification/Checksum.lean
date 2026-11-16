import Engine
import CodecMeaning.Checksum

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine Wire

namespace UdpChecksum

abbrev Internet := fictionet_codec.checksum.Internet

/-- The two octets Rust extracts from a UDP word are its network-order
digits. -/
theorem word_bytes (w : U16) :
    (core.num.U16.to_be_bytes w).val = beBytes 2 w.val := by
  simp only [core.num.U16.to_be_bytes, Array.from_val, BitVec.toBEBytes]
  norm_num [BitVec.toLEBytes, UScalarTy.numBits, beBytes]
  constructor <;> apply UScalar.eq_of_val_eq
  all_goals simp only [UScalar.val, byte, UScalarTy.numBits]
  all_goals rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Adding one UDP word to the Internet checksum adds its two big-endian
octets, including when a preceding byte is pending. -/
theorem add_word_spec (s : Internet) (l : Bytes) (hs : CodecMeaning.Holds s l) (w : U16) :
    ∃ t, add_word s w = ok t ∧ CodecMeaning.Holds t (l ++ beBytes 2 w.val) := by
  have hw := word_bytes w
  have hi : Array.index_usize (core.num.U16.to_be_bytes w) 0#usize =
      ok (byte (w.val / 256)) := by
    simp [Array.index_usize, hw, beBytes]
  have hlo : Array.index_usize (core.num.U16.to_be_bytes w) 1#usize =
      ok (byte w.val) := by
    simp [Array.index_usize, hw, beBytes]
  refine ⟨CodecMeaning.ibyte (CodecMeaning.ibyte s (byte (w.val / 256))) (byte w.val), ?_, ?_⟩
  · simp only [add_word, lift, bind_ok, hi, hlo, CodecMeaning.byte_ok]
  · have h1 := CodecMeaning.holds_byte s l (byte (w.val / 256)) hs
    have h2 := CodecMeaning.holds_byte _ _ (byte w.val) h1
    simpa [beBytes, List.append_assoc] using h2

#print axioms add_word_spec

end UdpChecksum
