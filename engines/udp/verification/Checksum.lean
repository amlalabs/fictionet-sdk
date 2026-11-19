import Engine
import CodecMeaning.Checksum

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine Wire
open fictionet_core.net.header fictionet_core.endpoints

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

def addressBytes : Address → Bytes
  | .V4 n => beBytes 4 n.val
  | .V6 n => beBytes 16 n.val

theorem cast_word_bytes {ty : UScalarTy} (x : UScalar ty) :
    beBytes 2 (UScalar.cast .U16 x).val = beBytes 2 x.val := by
  have hv : (UScalar.cast .U16 x).val = x.val % 65536 := by
    simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
  rw [hv]
  exact beBytes_beNat.beBytes_mod 2 x.val

theorem add_word_cast_spec {ty : UScalarTy} (s : Internet) (l : Bytes)
    (hs : CodecMeaning.Holds s l) (x : UScalar ty) :
    add_word s (UScalar.cast .U16 x) ⦃ t => CodecMeaning.Holds t (l ++ beBytes 2 x.val) ⦄ := by
  obtain ⟨t, ht, hholds⟩ := add_word_spec s l hs (UScalar.cast .U16 x)
  rw [cast_word_bytes] at hholds
  simp [ht, hholds]

/-- Address words enter the checksum in network order for both IP
families. -/
theorem add_address_spec (s : Internet) (l : Bytes) (hs : CodecMeaning.Holds s l)
    (a : Address) :
    add_address s a ⦃ t => CodecMeaning.Holds t (l ++ addressBytes a) ⦄ := by
  cases a with
  | V4 n =>
    obtain ⟨hi, hhi, hhiv⟩ := EndpointsProofs.shr_val n 16#i32 (by decide) (by decide)
    unfold add_address
    simp only [hhi, bind_ok, lift]
    step with add_word_cast_spec s l hs hi
    step with add_word_cast_spec
    have hv : hi.val = n.val / 65536 := by simpa using hhiv
    simpa only [hv, addressBytes, beBytes, List.append_assoc, List.cons_append,
      List.nil_append, Nat.reducePow, Nat.div_div_eq_div_mul, Nat.reduceMul,
      Nat.div_one] using t_post
  | V6 n =>
    unfold add_address
    simp only [lift, bind_ok]
    repeat' (step; step with add_word_cast_spec)
    step with add_word_cast_spec
    simpa only [i_post, i2_post, i4_post, i6_post, i8_post, i10_post, i12_post,
      Nat.shiftRight_eq_div_pow, addressBytes, beBytes, List.append_assoc,
      List.cons_append, List.nil_append, Nat.reducePow, Nat.div_div_eq_div_mul,
      Nat.reduceMul, Nat.div_one] using t_post

#print axioms add_address_spec

/-- UDP supplies the address octets, protocol and length pseudo-header,
four header words and payload to the codec's Internet checksum. -/
theorem checksum_spec (source destination : Address) (ports : U16 × U16)
    (length field : U16) (data : Slice U8) :
    checksum source destination ports length field data ⦃ v =>
      v.val = internetChecksum (addressBytes source ++ addressBytes destination ++
        beBytes 2 17 ++ beBytes 2 length.val ++ beBytes 2 ports.1.val ++
        beBytes 2 ports.2.val ++ beBytes 2 length.val ++ beBytes 2 field.val ++ data.val) ⦄ := by
  have wordSpec (s : Internet) (l : Bytes) (hs : CodecMeaning.Holds s l) (w : U16) :
      add_word s w ⦃ t => CodecMeaning.Holds t (l ++ beBytes 2 w.val) ⦄ := by
    obtain ⟨t, ht, hh⟩ := add_word_spec s l hs w
    simp [ht, hh]
  rcases ports with ⟨src, dst⟩
  unfold checksum
  rw [CodecMeaning.new_spec, bind_ok]
  step with add_address_spec _ [] CodecMeaning.holds_new
  step with add_address_spec
  step with wordSpec
  step with wordSpec
  step with wordSpec
  step with wordSpec
  step with wordSpec
  step with wordSpec
  step with CodecMeaning.run_spec
  rw [sum9_post]
  simpa only [List.nil_append] using CodecMeaning.value_holds _ _
    (CodecMeaning.holds_foldl data.val sum8 _ sum8_post)

#print axioms checksum_spec

end UdpChecksum
