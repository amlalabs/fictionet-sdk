import IcmpWrite
import IpLayer.Lemmas.Wire
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Ipv4Codec
import IpLayer.Lemmas.SpecFields.WireSpec

/-! IPv4 Echo Reply bytes and their decoded meaning. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4
open scoped Classical

/-- Pure ICMPv4 Echo Reply payload bytes (`Icmp4Encodes`). -/
theorem echo_reply_payload_exists (id sq : BitVec 16) (pay : Bytes) :
    ∃ m : List U8, m.length = 8 + pay.length ∧ Icmp4Encodes (.echoReply 0 id sq pay) (wire m) := by
  let raw : List U8 :=
    [0#u8, 0#u8, 0#u8, 0#u8,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  let csum : Nat := Wire.internetChecksum raw
  let m : List U8 :=
    [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  refine ⟨m, by dsimp only [m]; simp; omega, ?_⟩
  have hdrop8 : (wire m).drop 8 = pay := by
    let hd8 : List U8 := [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
      Wire.byte (id.toNat / 256), Wire.byte id.toNat, Wire.byte (sq.toNat / 256), Wire.byte sq.toNat]
    have hhd_len : (wire hd8).length = 8 := by simp [hd8, wire]
    have h1 : wire m = wire hd8 ++ pay.map (fun b => UInt8.ofBitVec b.toBitVec) := by
      dsimp only [m, hd8]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.map_map,
        List.cons_append, List.nil_append]; rfl
    rw [h1, ← hhd_len, List.drop_left]
    exact List.map_id pay
  have hlen : (wire m).length = 8 + pay.length := by dsimp only [m]; simp [wire]; omega
  have hb0 : byteAt (wire m) 0 = 0 := rfl
  have hb1 : byteAt (wire m) 1 = 0 := rfl
  have hbe4 : be16 (wire m) 4 = id.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 4 = (Wire.byte (id.toNat / 256)).val from rfl,
      show byteAt (wire m) 5 = (Wire.byte id.toNat).val from rfl, Wire.byte_val]
    have := id.isLt; omega
  have hbe6 : be16 (wire m) 6 = sq.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 6 = (Wire.byte (sq.toNat / 256)).val from rfl,
      show byteAt (wire m) 7 = (Wire.byte sq.toNat).val from rfl, Wire.byte_val]
    have := sq.isLt; omega
  have hraw_eq : overwrite (wire m) 2 [0, 0] = wire raw := by
    simp [overwrite, m, raw, wire]
  have htoW : toWire (wire raw) = raw := by
    change toWire (IpCodecWire.octets raw) = raw
    exact IpCodecWire.toWire_octets raw
  have hwith : withChecksum (wire m) 2 = wire m := by
    unfold withChecksum
    rw [hraw_eq]; dsimp only; rw [htoW]
    have hnat2 : natBytes 2 csum = [UInt8.ofBitVec (Wire.byte (csum / 256)).bv, UInt8.ofBitVec (Wire.byte csum).bv] := by
      have hlt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum raw); omega
      unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil]
      congr 1
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
      · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
    rw [show Wire.internetChecksum raw = csum from rfl, hnat2]
    simp [overwrite, m, raw, wire]
  have hcv : ChecksumVerifies (wire m) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire m) 2 rfl (by omega) hwith.symm
  have hmean_er : icmp4Meaning (wire m) = some (.echoReply 0 id sq pay) := by
    unfold icmp4Meaning icmpType icmpCode; dsimp only; rw [hb0, hb1]
    rw [show icmp4MinLength 0 = 8 by decide]
    simp only [show ¬ (wire m).length < 8 by omega, ↓reduceIte, hbe4, hbe6, hdrop8, Option.some.injEq]
    have hid_bv : BitVec.ofNat 16 id.toNat = id := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt id.isLt])
    have hsq_bv : BitVec.ofNat 16 sq.toNat = sq := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sq.isLt])
    rw [hid_bv, hsq_bv]; rfl
  have hunused : ∀ k ∈ icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)), byteAt (wire m) k = 0 := by
    intro k hk
    have : icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)) = [] := by
      unfold icmp4UnusedOctets icmpType icmpCode; rw [hb0, hb1]; rfl
    rw [this] at hk; cases hk
  refine Icmp4EncodesFields.spec { no_error := ?_, meaning := hmean_er, checksummed := hwith.symm,
                                   unused_zero := hunused, quote_ok := trivial, code_known := trivial }
  · intro e he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [hb0, hlen] at he
      rw [show icmp4MinLength 0 = 8 by decide] at he
      omega
    | badChecksum => exact he.right hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [hb0] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [hb0, hb1] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [hb0] at he; simp at he

/-- The ICMPv4 Echo Reply datagram `out`, encoded as `b`, from `from_` to `to_` with hop limit
`ttl`, answering identifier `id` and sequence `sq` with the data `pay`. -/
structure EchoReply4Out (from_ to_ : U32) (ttl : U8) (id sq : BitVec 16) (pay : Bytes)
    (out : Ipv4Datagram) (b : Bytes) : Prop where
  encodes : Ipv4Encodes out b
  whole : Ipv4Whole out
  header_ihl : out.header.ihl.toNat = 5
  header_total_length : out.header.totalLength.toNat = 28 + pay.length
  header_tos : out.header.tos.toNat = 0
  header_ttl : out.header.ttl.toNat = ttl.val
  header_protocol : out.header.protocol.toNat = 1
  header_src : out.header.src = from_.bv
  header_dst : out.header.dst = to_.bv
  icmp : Icmp4Encodes (.echoReply 0 id sq pay) out.payload

/-- Pure witness `Ipv4Datagram` for a direct ICMPv4 Echo Reply (used when
`hop4For = none`, so `Answer4` takes its `owe = [] ∧ ¬ ∃ hop, FirstHop` branch). -/
theorem direct_echo_reply_witness (from_ to_ : U32) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 28 + pay.length ≤ 65535) :
    ∃ out b, EchoReply4Out from_ to_ ttl id sq pay out b := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let tot : Nat := 28 + pay.length
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes to_).val
  let H := Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd []
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, hdf⟩ :=
    Ipv4Encode.encodes_of_fields 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []
      (wire m) true false 0 (by simp [s]) (by simp [dd]) (by simp) (by simp) (by decide)
      (by simp only [Wire.byte_val, wire_length, hmlen, List.length_nil, Nat.add_zero]; dsimp only [tot]; omega)
      (by decide) (by omega) (fun h => by cases h)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
      (by simp [frameIpv4Options]) (by intro k hk; simp [frameIpv4Options] at hk)
      (by simp [frameIpv4Options, Ipv4Options.walkOk])
  have henc := hdf.encodes; have htos := hdf.tos_eq; have hmf := hdf.mf_eq
  have hfo := hdf.offset_eq; have httl := hdf.ttl_eq; have hpr := hdf.protocol_eq
  have hsrc := hdf.src_eq; have hdst := hdf.dst_eq; have hpay := hdf.payload_eq
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = to_.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt to_)
  have hmf_f := Ipv4Write.meaning_fields (Ipv4Encodes.fields henc).meaning
  let bout := wire (Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []) ++ wire m
  have hihl5 : d.header.ihl.toNat = 5 := by
    rw [hmf_f.left, BitVec.toNat_ofNat]
    have : v4Ihl bout = 5 := by unfold v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    change v4Ihl bout % 2 ^ 4 = 5
    rw [this]
  have htl_eq : d.header.totalLength.toNat = 28 + pay.length := by
    rw [hmf_f.right.left, BitVec.toNat_ofNat]
    change v4TotalLength bout % 2 ^ 16 = 28 + pay.length
    have h1 : v4TotalLength bout = bout.length := (Ipv4Encodes.fields henc).length_eq.symm
    have hblen : bout.length = 28 + pay.length := by
      simp only [bout, List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil,
        show s.length = 4 by simp [s], show dd.length = 4 by simp [dd], hmlen]
      omega
    rw [h1, hblen]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨d, bout, {
    encodes := henc,
    whole := ⟨hfo, hmf⟩,
    header_ihl := hihl5,
    header_total_length := htl_eq,
    header_tos := htos,
    header_ttl := httl,
    header_protocol := hpr,
    header_src := BitVec.eq_of_toNat_eq (by rw [hsrc]; change beNat (wire s) 0 4 = from_.val; exact hbe_s),
    header_dst := BitVec.eq_of_toNat_eq (by rw [hdst]; change beNat (wire dd) 0 4 = to_.val; exact hbe_d),
    icmp := by rw [hpay]; exact hmenc }⟩

end IpLayerV4
