import IpLayer.Effect.Constants
import IpLayer.Lemmas.V4.Base.Taken
import Ip.Facts.EncodeUnique

/-! # The Echo Request an ICMPv4 message is, as native code reads it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV4

/-- The two octets of `message` at `at_`, and the number they are. -/
private theorem word_read {message : Slice U8} {at_ : Nat} (inside : at_ + 1 < message.length) {i j : Usize}
    (first : i.val = at_) (second : j.val = at_ + 1) :
    ∃ high low, Slice.index_usize message i = ok high ∧ Slice.index_usize message j = ok low ∧
      (core.num.U16.from_be_bytes (Array.make 2#usize [high, low])).bv =
        BitVec.ofNat 16 (be16 (wire message.val) at_) := by
  obtain ⟨high, readHigh, isHigh⟩ := slice_idx_ok message i at_ first (by omega)
  obtain ⟨low, readLow, isLow⟩ := slice_idx_ok message j (at_ + 1) second (by omega)
  refine ⟨high, low, readHigh, readLow, BitVec.eq_of_toNat_eq ?_⟩
  simp only [Slice.length] at inside
  have read : be16 (wire message.val) at_ = high.val * 256 + low.val := by
    simp [be16, beNat, byteAt, wire, List.range_succ, isHigh, isLow, List.getElem?_eq_getElem inside,
      List.getElem?_eq_getElem (Nat.lt_of_succ_lt inside)]
  rw [read, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := u8_lt high; have := u8_lt low; omega), UScalar.bv_toNat,
    CodecMeaning.u16_from_be_bytes, Array.make_val]
  simp [Wire.beNat]

/-- A message with the type of an Echo Request is one, with the identifier and the sequence number read from it. -/
theorem echo_request {message : Slice U8} (long : 8 ≤ (wire message.val).length)
    (kind : byteAt (wire message.val) 0 = 8) :
    ∃ i2 i3 i5 i6, Slice.index_usize message 4#usize = ok i2 ∧ Slice.index_usize message 5#usize = ok i3 ∧
      Slice.index_usize message 6#usize = ok i5 ∧ Slice.index_usize message 7#usize = ok i6 ∧
      icmp4Meaning (wire message.val) = some (.echo (BitVec.ofNat 8 (byteAt (wire message.val) 1))
        (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])).bv
        (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6])).bv ((wire message.val).drop 8)) := by
  have inside : 8 ≤ message.length := by rwa [wire_length] at long
  obtain ⟨i2, i3, read2, read3, identifier⟩ := word_read (message := message) (at_ := 4) (by omega) (i := 4#usize)
    (j := 5#usize) rfl rfl
  obtain ⟨i5, i6, read5, read6, sequence⟩ := word_read (message := message) (at_ := 6) (by omega) (i := 6#usize)
    (j := 7#usize) rfl rfl
  refine ⟨i2, i3, i5, i6, read2, read3, read5, read6, ?_⟩
  unfold icmp4Meaning icmp4MinLength icmpType icmpCode
  rw [kind, identifier, sequence]
  simpa using inside

/-- The octets of the reply to an Echo Request: its message behind a header without options. -/
theorem echo_octets (p : Slice U8) : ∃ len : Usize, len.val = 20 + (payload4 (wire p.val)).length := by
  have most : (payload4 (wire p.val)).length ≤ v4TotalLength (wire p.val) := by
    unfold payload4 slice
    rw [List.length_take]; omega
  have small := Witness.be16_lt (wire p.val) 2
  exact ⟨Usize.ofNatCore _ (by unfold v4TotalLength at most; scalar_tac), rfl⟩

/-- `v4::icmp` reckons them from the message. -/
theorem echo_reply_length {message : Slice U8} {len : Usize} (octets : len.val = 20 + message.length) :
    v4.HEADER + Slice.len message = ok len := by
  obtain ⟨sum, run, value⟩ := ok_of_spec (Usize.add_spec (x := v4.HEADER) (y := Slice.len message)
    (by rw [IpEffect.v4_HEADER_eq]; change 20 + message.length ≤ _; scalar_tac))
  rw [run, UScalar.eq_of_val_eq (value.trans (by rw [IpEffect.v4_HEADER_eq]; exact octets.symm))]

end IpLayerV4
