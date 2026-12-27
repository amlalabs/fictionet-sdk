import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Lemmas.SpecFields.Ipv4Codec
import IpLayer.Lemmas.SpecFields.WireSpec

/-! # An atomic ICMPv4 datagram around any payload

`atomicOut4`: there is a datagram with Don't Fragment set, no options and Identification zero around every payload it
has room for, and the octets that encode it. -/

open Aeneas Aeneas.Std
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerV4

/-- The header of an atomic ICMPv4 datagram without options. -/
def atomicHeader4 (src dst : U32) (ttl : U8) (total : Nat) (checksum : BitVec 16) : Ipv4Header where
  ihl := 5
  tos := 0
  totalLength := BitVec.ofNat 16 total
  identification := 0
  reservedFlag := false
  df := true
  mf := false
  fragmentOffset := 0
  ttl := ttl.bv
  protocol := 1
  checksum := checksum
  src := src.bv
  dst := dst.bv
  options := []

/-- `bytes` encode `out`, the atomic ICMPv4 datagram from `src` to `dst` around `payload`. -/
structure AtomicOut4 (src dst : U32) (ttl : U8) (payload : Bytes) (out : Ipv4Datagram) (bytes : Bytes) : Prop where
  encodes : Ipv4Encodes out bytes
  header : out.header = atomicHeader4 src dst ttl (20 + payload.length) out.header.checksum
  carries : out.payload = payload
  length : bytes.length = 20 + payload.length
  meaning : ipv4Meaning bytes false true = some out
  version : v4Version bytes = 4
  source : source4 bytes = natBytes 4 src.val
  destination : destination4 bytes = natBytes 4 dst.val
  tos : v4Tos bytes = 0

theorem atomicOut4 (src dst : U32) (ttl : U8) (payload : Bytes) (short : 20 + payload.length < 65536) :
    ∃ out bytes, AtomicOut4 src dst ttl payload out bytes := by
  let tot : Nat := 20 + payload.length
  let s : List U8 := (core.num.U32.to_be_bytes src).val
  let dd : List U8 := (core.num.U32.to_be_bytes dst).val
  let H := Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd []
  let hcsum : Nat := Wire.internetChecksum H
  have hhcsum_lt : hcsum < 65536 := by unfold hcsum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  let bout : Bytes := wire (Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (hcsum / 256)) (Wire.byte hcsum) s dd []) ++ payload
  obtain ⟨d, hef⟩ :=
    Ipv4Encode.encodes_of_fields 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (hcsum / 256)) (Wire.byte hcsum) s dd []
      payload true false 0 (by simp [s]) (by simp [dd]) (by simp) (by simp) (by decide)
      (by simp only [Wire.byte_val, List.length_nil, Nat.add_zero]; dsimp only [tot]; omega)
      (by decide) (by omega) (fun h => by cases h)
      (by simp only [Wire.byte_val]; change (hcsum / 256) % 256 * 256 + hcsum % 256 = hcsum; omega)
      (by simp [frameIpv4Options]) (by intro k hk; simp [frameIpv4Options] at hk)
      (by simp [frameIpv4Options, Ipv4Options.walkOk])
  have henc := hef.encodes
  have htos := hef.tos_eq
  have hdf := hef.df_eq
  have hmf := hef.mf_eq
  have hfo := hef.offset_eq
  have httl := hef.ttl_eq
  have hpr := hef.protocol_eq
  have hsrc := hef.src_eq
  have hdst := hef.dst_eq
  have hpay := hef.payload_eq
  have hbe_s : beNat (wire s) 0 4 = src.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt src)
  have hbe_d : beNat (wire dd) 0 4 = dst.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt dst)
  have hmf_f := Ipv4Write.meaning_fields (henc.fields).meaning
  have hihl5 : d.header.ihl.toNat = 5 := by
    rw [hmf_f.1, BitVec.toNat_ofNat]
    have : v4Ihl bout = 5 := by unfold v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    change v4Ihl bout % 2 ^ 4 = 5
    rw [this]
  have hblen : bout.length = 20 + payload.length := by
    simp only [bout, List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil,
      show s.length = 4 by simp [s], show dd.length = 4 by simp [dd]]
  have htl_eq : d.header.totalLength.toNat = 20 + payload.length := by
    rw [hmf_f.2.1, BitVec.toNat_ofNat]
    change v4TotalLength bout % 2 ^ 16 = 20 + payload.length
    have h1 : v4TotalLength bout = bout.length := (henc.fields).length_eq.symm
    rw [h1, hblen]
    exact Nat.mod_eq_of_lt (by omega)
  have hopt_nil : slice bout 20 (v4HeaderLen bout - 20) = [] := by
    have : v4HeaderLen bout = 20 := by
      unfold v4HeaderLen v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    rw [this]; unfold slice; simp
  have hmean_ft : ipv4Meaning bout false true = some d := by
    have hmean_t : ipv4Meaning bout true = some d := (henc.fields).meaning
    unfold ipv4Meaning at hmean_t ⊢; dsimp only at hmean_t ⊢
    rw [hopt_nil] at hmean_t ⊢
    simpa [frameIpv4Options, interpretAll] using hmean_t
  have hv4_b : v4Version bout = 4 := by
    unfold v4Version bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
  have htos_b : v4Tos bout = 0 := by
    unfold v4Tos bout; simp [Ipv4Encode.hdrList, byteAt, wire]
  have hsrc_b : source4 bout = natBytes 4 src.val := by
    unfold source4 slice bout
    simp only [Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s).length = 4 := by simp [s]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact u32_to_be_bytes_wire src
  have hdst_b : destination4 bout = natBytes 4 dst.val := by
    unfold destination4 slice bout
    simp only [Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
    have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s).length = 4 := by simp [s]
    have h4' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) dd).length = 4 := by simp [dd]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h4, show (4 : Nat) - 4 = 0 from rfl, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact u32_to_be_bytes_wire dst
  have header : d.header = atomicHeader4 src dst ttl tot d.header.checksum := by
    have options := hmf_f.2.2 hopt_nil
    have identification := hef.identification_eq
    have reserved := hef.reserved_clear
    obtain ⟨⟨ihl, tos, total, identification, reserved, df, mf, offset, ttl', protocol, checksum, src', dst', opts⟩,
      _⟩ := d
    simp only [atomicHeader4, Ipv4Header.mk.injEq]
    refine ⟨BitVec.eq_of_toNat_eq hihl5, BitVec.eq_of_toNat_eq htos, BitVec.eq_of_toNat_eq ?_,
      BitVec.eq_of_toNat_eq ‹_›, ‹_›, hdf, hmf, BitVec.eq_of_toNat_eq hfo, BitVec.eq_of_toNat_eq httl,
      BitVec.eq_of_toNat_eq hpr, trivial, BitVec.eq_of_toNat_eq (hsrc.trans hbe_s),
      BitVec.eq_of_toNat_eq (hdst.trans hbe_d), options⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]; exact htl_eq
  exact ⟨d, bout, {
    encodes := henc, header, carries := hpay, length := hblen, meaning := hmean_ft, version := hv4_b
    source := hsrc_b, destination := hdst_b, tos := htos_b }⟩

end IpLayerV4
