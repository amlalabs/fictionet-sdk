import FictionetProtoIp
import IpProtoSpec
import CodecMeaning.Checksum

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning

namespace IpWire

def octets (bytes : List U8) : List UInt8 :=
  bytes.map fun b => UInt8.ofBitVec b.bv

theorem toWire_octets (bytes : List U8) : FictionetSpec.Ip.toWire (octets bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    change ⟨(UInt8.ofBitVec b.bv).toBitVec⟩ :: FictionetSpec.Ip.toWire (octets rest) = b :: rest
    cases b
    simp [ih]

/-- The complete-buffer checksum used by both translated IPv4 operations is
zero exactly for the header octets that pass the wire specification. -/
theorem checksum_verifies (bytes : Slice U8) :
    checksum.internet bytes ⦃ value =>
      value.val = 0 ↔ FictionetSpec.Ip.ChecksumVerifies (octets bytes.val) ⦄ := by
  let inst := parse.Borrowed.Insts.CoreConvertAsRefSliceU8
  unfold checksum.internet
  rw [new_spec, bind_ok]
  obtain ⟨piece, tick, rest, creates, reads⟩ :=
    step_buffer id inst (fun _ => rfl) { sum := 0#u16, odd := none } (0#u64 : U64) bytes
  rw [creates, bind_ok, reads, bind_ok]
  have sum := holds_foldl bytes.val { sum := 0#u16, odd := none } [] holds_new
  apply WP.spec_mono (value_holds _ _ (by simpa using sum))
  intro value equals
  rw [equals, FictionetSpec.Ip.ChecksumVerifies, toWire_octets]
  unfold Wire.internetChecksum
  have range : Wire.onesSum bytes.val < 65536 := Wire.foldCarries_lt _
  omega

private theorem next_at_header (s : ip.ReadIpv4) (last : s.at.val + 1 = s.length.val) :
    Usize.checked_add s.at 1#usize = some s.length := by
  have checked := Usize.checked_add_bv_spec s.at 1#usize
  cases h : Usize.checked_add s.at 1#usize with
  | none =>
    rw [h] at checked
    have bound := s.length.hBounds
    simp at checked
    scalar_tac
  | some next =>
    rw [h] at checked
    congr 1
    apply UScalar.eq_of_val_eq
    simpa [last] using checked.2.1

/-- With a complete, framed header, the translated finish operation accepts
exactly when the IPv4 wire checksum verifies over those header bytes. -/
theorem ipv4_finish_checksum (s : ip.ReadIpv4) (last : s.at.val + 1 = s.length.val)
    (fits : s.length.val ≤ 60) (total : s.length.val ≤ s.total.val)
    (optionsDone : s.option_length = false) (optionBytes : s.option_left = 0#usize) :
    ip.ReadIpv4.finish_byte s ⦃ result =>
      (result.1 = .Ok () ↔ FictionetSpec.Ip.ChecksumVerifies
        (octets (s.header.val.take s.length.val))) ∧
      (result.1 = .Ok () → result.2.at = s.length ∧ result.2.done = true ∧
        result.2.value.payload_length.val = s.total.val - s.length.val) ⦄ := by
  have add := next_at_header s last
  let wide := core.convert.num.FromUsizeU16.from s.total
  have wideVal : wide.val = s.total.val := core.convert.num.FromUsizeU16.from_val_eq _
  have checked := Usize.checked_sub_bv_spec wide s.length
  cases subtract : Usize.checked_sub wide s.length with
  | none =>
    rw [subtract] at checked
    omega
  | some payload =>
    rw [subtract] at checked
    unfold ip.ReadIpv4.finish_byte
    simp only [lift, add, bind_ok, core.option.Option.ok_or_some,
      core.result.Result.Insts.CoreOpsTry.branch, bne_self_eq_false, Bool.false_eq_true,
      ite_false, optionsDone, optionBytes]
    dsimp only [wide] at subtract
    simp only [subtract, core.option.Option.ok_or_some, bind_ok]
    have headerFits : s.length ≤ (Array.to_slice s.header).length := by
      have h := s.header.property
      scalar_tac
    simp only [bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      ite_eq_left headerFits, core.option.Option.ok_or_some]
    apply WP.spec_bind (checksum_verifies _)
    intro sum verified
    simp only [List.slice, Nat.sub_zero, List.drop_zero, Slice.from_val, Array.to_slice] at verified
    have lengthEq : (UScalar.cast .U16 payload).val = s.total.val - s.length.val := by
      rw [UScalar.cast_val_eq, checked.2.1, wideVal]
      apply Nat.mod_eq_of_lt
      have bound := s.total.hBounds
      scalar_tac
    split
    · rename_i bad
      have nz : sum.val ≠ 0 := by scalar_tac
      simp [WP.spec_ok, ← verified, nz]
    · rename_i good
      have same : sum = 0#u16 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr good)
      have zero : sum.val = 0 := by rw [same]; rfl
      simp [WP.spec_ok, ← verified, zero, lengthEq]

/-- Echo Request types used by the wire readers in IPv4 and IPv6. -/
def echoRequestType : icmp.Family → U8
  | .V4 => 8#u8
  | .V6 => 128#u8

/-- The translated code check accepts a request exactly when its code is
zero, as used by the wire specification for conforming echo requests. -/
theorem echo_request_code (family : icmp.Family) (code : U8) :
    icmp.check_code family (echoRequestType family) code =
      .ok (if code.val = 0 then .Ok () else .Err .Code) := by
  have zero : code ≤ (0#u8 : U8) ↔ code.val = 0 := by scalar_tac
  cases family <;>
    change (if code ≤ (0#u8 : U8) then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ <;>
    simp only [zero] <;> split <;> rfl

#print axioms checksum_verifies
#print axioms ipv4_finish_checksum
#print axioms echo_request_code

end IpWire
