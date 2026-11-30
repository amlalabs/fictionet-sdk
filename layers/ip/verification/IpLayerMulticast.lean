import FictionetLayerIp
import Ip.Facts.Multicast
import Ip.Facts.ProtoSpec
import Ipv4Write
import Ipv6Write
import IcmpChecksum
import IcmpWrite
import CodecMeaning.Checksum

/-! # IPv4 IGMPv2 (RFC 2236) and IPv6 MLDv2 (RFC 3810) verification

Proves the translated `layers/ip` IGMPv2, MLDv2, and multicast membership/packet
functions against `rfc/ip/IpMulticastSpec.lean` with zero axioms:

* `igmp_decode_rfc` (RFC 2236 §2): `igmp.decode` accepts iff `Igmp2Valid` and
  matches `Igmp2Meaning`.
* `igmp_write_rfc` (RFC 2236 §2): `igmp.write` produces an 8-octet encoding
  satisfying `Igmp2Encodes` whenever `out.length ≥ 8`, and refuses otherwise.
* `mld_max_response_delay_rfc` (RFC 3810 §5.1.3): `mld.max_response_delay_ms`
  equals `mldMaxResponseDelayMs`.
* `mld_decode_query_rfc` (RFC 3810 §5.1): `mld.decode_query` matches
  `Mld2QueryValid` and `Mld2QueryMeaning` (and enforces Code = 0).
* `mld_decode_report_single_rfc` (RFC 3810 §5.2): `mld.decode_v2_report_single`
  matches `Mld2ReportValid` and `Mld2SingleReportMeaning` (and enforces Reserved = 0).
* `mld_write_report_single_rfc` (RFC 3810 §5.2): `mld.write_v2_report_single`
  produces a 28-octet encoding satisfying `Mld2SingleReportEncodes`.
* `is_reportable_group4_rfc`, `is_reportable_group6_rfc`,
  `valid_mld_report_source_rfc` (RFC 2236 §§2.4, 6; RFC 3810 §§5.2.13, 6).
* `has_group4_rfc`, `join_group4_rfc`, `leave_group4_rfc` (RFC 2236 §§3, 6):
  against `Igmp2HostFilter`, `Igmp2JoinTransition`, `Igmp2LeaveTransition`.
* `has_group6_rfc`, `join_group6_rfc`, `leave_group6_rfc` (RFC 3810 §§3, 6):
  against `Mld2HostFilter`, `Mld2JoinTransition`, `Mld2LeaveTransition`.
* `write_igmp_report_packet_rfc`, `write_igmp_leave_packet_rfc`,
  `write_mld_report_packet_rfc` (RFC 2236 §§2, 3, 6; RFC 3810 §§3, 5, 6.1, 6.3):
  full IPv4/IPv6 packets encoding `Igmp2JoinReport`, `Igmp2QueryResponse`,
  `Igmp2LeaveMessage`, `Mld2JoinReport`, `Mld2LeaveReport`, and
  `Mld2QueryResponse`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerMulticast

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Basic scalar, BitVec, constant, and wire helpers -/

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem u8_lt (x : U8) : x.val < 256 := by scalar_tac
private theorem u16_lt (x : U16) : x.val < 65536 := by scalar_tac
private theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by scalar_tac
private theorem u128_lt (x : U128) : x.val < 2 ^ 128 := by scalar_tac

private theorem bv8_ofNat_val (x : U8) : BitVec.ofNat 8 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt x)]
  rfl

private theorem bv16_ofNat_val (x : U16) : BitVec.ofNat 16 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u16_lt x)]
  rfl

private theorem bv32_ofNat_val (x : U32) : BitVec.ofNat 32 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt x)]
  rfl

private theorem bv128_ofNat_val (x : U128) : BitVec.ofNat 128 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u128_lt x)]
  rfl

private theorem k_igmp_hdr : igmp.HEADER_LEN = 8#usize := by unfold igmp.HEADER_LEN; rfl
private theorem k_igmp_proto : igmp.PROTOCOL = 2#u8 := by unfold igmp.PROTOCOL; rfl
private theorem k_igmp_all_hosts : igmp.ALL_HOSTS = 3758096385#u32 := by
  unfold igmp.ALL_HOSTS; rfl
private theorem k_igmp_all_routers : igmp.ALL_ROUTERS = 3758096386#u32 := by
  unfold igmp.ALL_ROUTERS; rfl
private theorem k_igmp_query : igmp.QUERY = 17#u8 := by unfold igmp.QUERY; rfl
private theorem k_igmp_v1 : igmp.V1_REPORT = 18#u8 := by unfold igmp.V1_REPORT; rfl
private theorem k_igmp_v2 : igmp.V2_REPORT = 22#u8 := by unfold igmp.V2_REPORT; rfl
private theorem k_igmp_leave : igmp.LEAVE = 23#u8 := by unfold igmp.LEAVE; rfl

private theorem k_mld_query_type : mld.QUERY_TYPE = 130#u8 := by unfold mld.QUERY_TYPE; rfl
private theorem k_mld_v2_report_type : mld.V2_REPORT_TYPE = 143#u8 := by
  unfold mld.V2_REPORT_TYPE; rfl
private theorem k_mld_query_min : mld.QUERY_MIN_LEN = 28#usize := by
  unfold mld.QUERY_MIN_LEN; rfl
private theorem k_mld_single_report : mld.SINGLE_REPORT_LEN = 28#usize := by
  unfold mld.SINGLE_REPORT_LEN; rfl
private theorem k_mld_all_nodes :
    mld.ALL_NODES = 338963523518870617245727861364146307073#u128 := by
  unfold mld.ALL_NODES; rfl
private theorem k_mld_all_routers :
    mld.ALL_MLDV2_ROUTERS = 338963523518870617245727861364146307094#u128 := by
  unfold mld.ALL_MLDV2_ROUTERS; rfl

private theorem k_ipv4_hdr_min : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl
private theorem k_ipv6_hdr : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl
private theorem k_ipv6_icmpv6 : ipv6.ICMPV6 = 58#u8 := by unfold ipv6.ICMPV6; rfl

private theorem k_igmp_pkt_len : multicast.IGMP_PACKET_LEN = ok 28#usize := by
  unfold multicast.IGMP_PACKET_LEN
  rw [k_ipv4_hdr_min, k_igmp_hdr]
  have h : (20#usize : Usize) + 8#usize ⦃ x => x = 28#usize ⦄ := by
    step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
  obtain ⟨x, hx, rfl⟩ := ok_of_spec h
  exact hx

private theorem k_mld_pkt_len : multicast.MLD_REPORT_PACKET_LEN = ok 68#usize := by
  unfold multicast.MLD_REPORT_PACKET_LEN
  rw [k_ipv6_hdr, k_mld_single_report]
  have h : (40#usize : Usize) + 28#usize ⦃ x => x = 68#usize ⦄ := by
    step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
  obtain ⟨x, hx, rfl⟩ := ok_of_spec h
  exact hx

private theorem igmp_all_hosts_bv : igmp.ALL_HOSTS.bv = igmpAllSystems :=
  BitVec.eq_of_toNat_eq (by unfold igmpAllSystems; rw [k_igmp_all_hosts]; decide)

private theorem igmp_all_routers_bv : igmp.ALL_ROUTERS.bv = igmpAllRouters :=
  BitVec.eq_of_toNat_eq (by unfold igmpAllRouters; rw [k_igmp_all_routers]; decide)

private theorem mld_all_nodes_bv : mld.ALL_NODES.bv = mldAllNodes :=
  BitVec.eq_of_toNat_eq (by unfold mldAllNodes; rw [k_mld_all_nodes]; decide)

private theorem mld_all_routers_bv : mld.ALL_MLDV2_ROUTERS.bv = mldAllMldv2Routers :=
  BitVec.eq_of_toNat_eq (by unfold mldAllMldv2Routers; rw [k_mld_all_routers]; decide)

private theorem wr_append_left (p q w : List U8) (a : Nat) (h : a + w.length ≤ p.length) :
    Ipv4Write.wr (p ++ q) a w = Ipv4Write.wr p a w ++ q := by
  unfold Ipv4Write.wr
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length h]
  simp only [List.append_assoc]

private theorem beNat_congr_byteAt (b1 b2 : List UInt8) (off n : Nat)
    (h : ∀ k, k < n → byteAt b1 (off + k) = byteAt b2 (off + k)) :
    beNat b1 off n = beNat b2 off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold beNat
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hprev : (List.range n).foldl (fun acc k => acc * 256 + byteAt b1 (off + k)) 0 =
        (List.range n).foldl (fun acc k => acc * 256 + byteAt b2 (off + k)) 0 :=
      ih (fun k hk => h k (by omega))
    rw [hprev, h n (by omega)]

private theorem internet_zero_iff (p : Slice U8) :
    fictionet_codec.checksum.internet p ⦃ v =>
      v.val = 0 ↔ MulticastWire.checksumVerifies (wire p.val) ⦄ := by
  apply WP.spec_mono (CodecMeaning.internet_spec p)
  intro v hv
  change v.val = 0 ↔ Wire.onesSum (toWire (wire p.val)) = 65535
  rw [IcmpChecksum.toWire_wire, hv, Wire.internetChecksum]
  have hlt := Wire.foldCarries_lt (Wire.words16 p.val).sum
  unfold Wire.onesSum
  omega

/-! ## Octet readers and writers for `igmp` and `mld` -/

private theorem igmp_be32_spec (p : Slice U8) (at' : Usize) (h : at'.val + 4 ≤ p.length) :
    igmp.be32 p at' ⦃ v => v.val = MulticastWire.be32 (wire p.val) at'.val ⦄ := by
  unfold igmp.be32
  simp only [lift, bind_ok]
  step with Ipv6Write.idx_spec p at' (by omega) as ⟨b0, hb0⟩
  step as ⟨s0, hs0, _⟩
  step as ⟨a1, ha1⟩
  have ha1_v : a1.val = at'.val + 1 := by scalar_tac
  step with Ipv6Write.idx_spec p a1 (by scalar_tac) as ⟨b1, hb1⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨a2, ha2⟩
  have ha2_v : a2.val = at'.val + 2 := by scalar_tac
  step with Ipv6Write.idx_spec p a2 (by scalar_tac) as ⟨b2, hb2⟩
  step as ⟨s2, hs2, _⟩
  step as ⟨a3, ha3⟩
  have ha3_v : a3.val = at'.val + 3 := by scalar_tac
  step with Ipv6Write.idx_spec p a3 (by scalar_tac) as ⟨b3, hb3⟩
  simp only [WP.spec_ok, UScalar.val_or]
  rw [ha1_v] at hb1; rw [ha2_v] at hb2; rw [ha3_v] at hb3
  have l0 := u8_lt b0; have l1 := u8_lt b1; have l2 := u8_lt b2; have l3 := u8_lt b3
  have hu : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have v0 : s0.val = b0.val * 2 ^ 24 := by
    rw [hs0, U8.cast_U32_val_eq, hu, Nat.shiftLeft_eq]; simp; omega
  have v1 : s1.val = b1.val * 2 ^ 16 := by
    rw [hs1, U8.cast_U32_val_eq, hu, Nat.shiftLeft_eq]; simp; omega
  have v2 : s2.val = b2.val * 2 ^ 8 := by
    rw [hs2, U8.cast_U32_val_eq, hu, Nat.shiftLeft_eq]; simp; omega
  change ((s0.val ||| s1.val) ||| s2.val) ||| (UScalar.cast .U32 b3).val = be32 (wire p.val) at'.val
  rw [v0, v1, v2, U8.cast_U32_val_eq, Ipv6Write.be32_eq, ← hb0, ← hb1, ← hb2, ← hb3]
  have e1 : b0.val * 2 ^ 24 ||| b1.val * 2 ^ 16 = b0.val * 2 ^ 24 + b1.val * 2 ^ 16 :=
    Ipv4Write.lor_eq_add _ _ 24 (by rw [Nat.mul_mod_left]) (by omega)
  have e2 : b0.val * 2 ^ 24 + b1.val * 2 ^ 16 ||| b2.val * 2 ^ 8 =
      b0.val * 2 ^ 24 + b1.val * 2 ^ 16 + b2.val * 2 ^ 8 :=
    Ipv4Write.lor_eq_add _ _ 16 (by omega) (by omega)
  have e3 : b0.val * 2 ^ 24 + b1.val * 2 ^ 16 + b2.val * 2 ^ 8 ||| b3.val =
      b0.val * 2 ^ 24 + b1.val * 2 ^ 16 + b2.val * 2 ^ 8 + b3.val :=
    Ipv4Write.lor_eq_add _ _ 8 (by omega) (by omega)
  rw [e1, e2, e3]
  ring

private theorem mld_be16_spec (p : Slice U8) (at' : Usize) (h : at'.val + 2 ≤ p.length) :
    mld.be16 p at' ⦃ v => v.val = MulticastWire.be16 (wire p.val) at'.val ⦄ := by
  unfold mld.be16
  simp only [lift, bind_ok]
  step with Ipv6Write.idx_spec p at' (by omega) as ⟨b0, hb0⟩
  step as ⟨s0, hs0, _⟩
  step as ⟨a1, ha1⟩
  have ha1_v : a1.val = at'.val + 1 := by scalar_tac
  step with Ipv6Write.idx_spec p a1 (by scalar_tac) as ⟨b1, hb1⟩
  simp only [WP.spec_ok, UScalar.val_or]
  rw [ha1_v] at hb1
  have l0 := u8_lt b0; have l1 := u8_lt b1
  have hu : U16.size = 65536 := by simp [U16.size, U16.numBits]
  have v0 : s0.val = b0.val * 256 := by
    rw [hs0, U8.cast_U16_val_eq, hu, Nat.shiftLeft_eq]; simp; omega
  change s0.val ||| (UScalar.cast .U16 b1).val = be16 (wire p.val) at'.val
  rw [v0, U8.cast_U16_val_eq, Ipv6Write.be16_eq, ← hb0, ← hb1]
  exact Ipv4Write.lor_eq_add _ _ 8 (by simp) (by omega)

private theorem mld_be128_loop_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    ∀ k (i : Usize) (value : U128), i.val + k = 16 → value.val < 2 ^ (8 * i.val) →
      mld.be128_loop p at' value i ⦃ v => v.val =
        (List.range k).foldl (fun acc j => acc * 256 + byteAt (wire p.val) (at'.val + (i.val + j)))
          value.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i value hk hv
    rw [mld.be128_loop]
    have : ¬ i < 16#usize := by scalar_tac
    simp [this]
  | succ k ih =>
    intro i value hk hv
    rw [mld.be128_loop]
    have : i < 16#usize := by scalar_tac
    simp only [this, ↓reduceIte, lift, bind_ok]
    step as ⟨s0, hs0, _⟩
    step as ⟨j, hj⟩
    step with Ipv6Write.idx_spec p j (by scalar_tac) as ⟨x, hx⟩
    step as ⟨i1, hi1⟩
    set v1 : U128 := s0 ||| UScalar.cast .U128 x
    have xl := u8_lt x
    have hu : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
    have hv' : value.val < 2 ^ 120 := by
      have : 2 ^ (8 * i.val) ≤ 2 ^ 120 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have sv : s0.val = value.val * 256 := by
      rw [hs0, hu, Nat.shiftLeft_eq]; simp; omega
    have vv : v1.val = value.val * 256 + x.val := by
      show (s0 ||| UScalar.cast .U128 x).val = _
      rw [UScalar.val_or, sv, U8.cast_U128_val_eq]
      exact Ipv4Write.lor_eq_add _ _ 8 (by simp) (by omega)
    have hrec := ih i1 v1 (by scalar_tac) (by
      have e : 2 ^ (8 * (i.val + 1)) = 2 ^ (8 * i.val) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [vv, hi1, e]; omega)
    apply WP.spec_mono hrec
    intro r hr
    rw [hr, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, vv, hx, hj, hi1]
    simp only [Nat.add_zero]
    congr 1
    funext acc m
    rw [Nat.add_assoc i.val 1 m, Nat.add_comm 1 m]

private theorem mld_be128_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    mld.be128 p at' ⦃ v => v.val = be128 (wire p.val) at'.val ⦄ := by
  unfold mld.be128
  apply WP.spec_mono (mld_be128_loop_spec p at' h 16 0#usize 0#u128 rfl (by simp))
  intro r hr
  rw [hr]
  simp [be128, MulticastWire.beNat, byteAt, MulticastWire.byteAt]

private theorem igmp_put16_spec (bytes : Slice U8) (at' : Usize) (v : U16)
    (h : at'.val + 2 ≤ bytes.length) :
    igmp.put16 bytes at' v ⦃ b =>
      b.val = Ipv4Write.wr bytes.val at'.val (Wire.beBytes 2 v.val) ∧
      b.length = bytes.length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold igmp.put16
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s
    (Array.to_slice (core.num.U16.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have e : (back s2).val = Ipv4Write.wr bytes.val at'.val (Wire.beBytes 2 v.val) := by
    rw [hback, hs2, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [Ipv4Write.u16_to_be_bytes, Ipv4Write.setSlice_wr _ _ _ (by simp [Wire.length_beBytes]; omega)]
  refine ⟨e, ?_⟩
  show (back s2).val.length = bytes.val.length
  rw [e, Ipv4Write.wr_length _ _ _ (by simp [Wire.length_beBytes]; omega)]

private theorem igmp_put32_spec (bytes : Slice U8) (at' : Usize) (v : U32)
    (h : at'.val + 4 ≤ bytes.length) :
    igmp.put32 bytes at' v ⦃ b =>
      b.val = Ipv4Write.wr bytes.val at'.val (Wire.beBytes 4 v.val) ∧
      b.length = bytes.length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold igmp.put32
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s
    (Array.to_slice (core.num.U32.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have e : (back s2).val = Ipv4Write.wr bytes.val at'.val (Wire.beBytes 4 v.val) := by
    rw [hback, hs2, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [CodecMeaning.u32_to_be_bytes, Ipv4Write.setSlice_wr _ _ _ (by simp [Wire.length_beBytes]; omega)]
  refine ⟨e, ?_⟩
  show (back s2).val.length = bytes.val.length
  rw [e, Ipv4Write.wr_length _ _ _ (by simp [Wire.length_beBytes]; omega)]

private theorem mld_put16_spec (bytes : Slice U8) (at' : Usize) (v : U16)
    (h : at'.val + 2 ≤ bytes.length) :
    mld.put16 bytes at' v ⦃ b =>
      b.val = Ipv4Write.wr bytes.val at'.val (Wire.beBytes 2 v.val) ∧
      b.length = bytes.length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold mld.put16
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s
    (Array.to_slice (core.num.U16.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have e : (back s2).val = Ipv4Write.wr bytes.val at'.val (Wire.beBytes 2 v.val) := by
    rw [hback, hs2, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [Ipv4Write.u16_to_be_bytes, Ipv4Write.setSlice_wr _ _ _ (by simp [Wire.length_beBytes]; omega)]
  refine ⟨e, ?_⟩
  show (back s2).val.length = bytes.val.length
  rw [e, Ipv4Write.wr_length _ _ _ (by simp [Wire.length_beBytes]; omega)]

private theorem mld_put128_spec (bytes : Slice U8) (at' : Usize) (v : U128)
    (h : at'.val + 16 ≤ bytes.length) :
    mld.put128 bytes at' v ⦃ b =>
      b.val = Ipv4Write.wr bytes.val at'.val (Wire.beBytes 16 v.val) ∧
      b.length = bytes.length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold mld.put128
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s
    (Array.to_slice (core.num.U128.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have e : (back s2).val = Ipv4Write.wr bytes.val at'.val (Wire.beBytes 16 v.val) := by
    rw [hback, hs2, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [CodecMeaning.u128_to_be_bytes, Ipv4Write.setSlice_wr _ _ _ (by simp [Wire.length_beBytes]; omega)]
  refine ⟨e, ?_⟩
  show (back s2).val.length = bytes.val.length
  rw [e, Ipv4Write.wr_length _ _ _ (by simp [Wire.length_beBytes]; omega)]

/-! ## Part 1. IGMPv2 codec (RFC 2236 §2) -/

private def igmpKindOf : igmp.Kind → Igmp2Kind
  | .Query => .query
  | .V1Report => .v1Report
  | .V2Report => .v2Report
  | .Leave => .leave

private theorem igmp_wire_type_spec (k : igmp.Kind) :
    igmp.Kind.wire_type k ⦃ b => b.val = (igmpKindOf k).wireType ⦄ := by
  cases k <;>
    simp [igmp.Kind.wire_type, k_igmp_query, k_igmp_v1, k_igmp_v2, k_igmp_leave,
      igmpKindOf, Igmp2Kind.wireType]

private theorem igmp_from_wire_type_spec (b : U8) :
    igmp.Kind.from_wire_type b ⦃ o =>
      o.map igmpKindOf = Igmp2Kind.ofWireType b.val ⦄ := by
  unfold igmp.Kind.from_wire_type
  split
  · simp only [WP.spec_ok, Option.map_some, igmpKindOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, igmpKindOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, igmpKindOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, igmpKindOf]; rfl
  · rename_i h1 h2 h3 h4
    simp only [WP.spec_ok, Option.map_none]
    have hv17 : b.val ≠ 17 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv18 : b.val ≠ 18 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv22 : b.val ≠ 22 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv23 : b.val ≠ 23 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    unfold Igmp2Kind.ofWireType
    split <;> simp_all

private theorem igmp_decode_unchecked_spec (p : Slice U8) :
    igmp.decode_unchecked p ⦃ r =>
      match r with
      | .Ok msg =>
        igmpHeaderLen ≤ (wire p.val).length ∧
        (Igmp2Kind.ofWireType (MulticastWire.byteAt (wire p.val) 0)).isSome = true ∧
        Igmp2Meaning (wire p.val) =
          some { kind := igmpKindOf msg.kind, maxRespTime := msg.max_resp_time.bv, group := msg.group.bv }
      | .Err _ =>
        (wire p.val).length < igmpHeaderLen ∨
        (Igmp2Kind.ofWireType (MulticastWire.byteAt (wire p.val) 0)).isSome = false ⦄ := by
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  unfold igmp.decode_unchecked
  rw [k_igmp_hdr]
  by_cases hshort : Slice.len p < 8#usize
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    exact Or.inl (by unfold igmpHeaderLen; scalar_tac)
  · have h8 : 8 ≤ p.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    step with Ipv6Write.idx_spec p 0#usize (by scalar_tac) as ⟨b0, hb0⟩
    step with igmp_from_wire_type_spec b0 as ⟨o, ho⟩
    change b0.val = MulticastWire.byteAt (wire p.val) 0 at hb0
    rw [hb0] at ho
    cases o with
    | none =>
      simp only [WP.spec_ok]
      exact Or.inr (by rw [← ho]; rfl)
    | some kind =>
      have hk : Igmp2Kind.ofWireType (MulticastWire.byteAt (wire p.val) 0) = some (igmpKindOf kind) :=
        ho.symm
      have hnshort : ¬ (wire p.val).length < igmpHeaderLen := by unfold igmpHeaderLen; omega
      cases kind with
      | Query =>
        step with Ipv6Write.idx_spec p 1#usize (by scalar_tac) as ⟨mrt, hmrt⟩
        step with igmp_be32_spec p 4#usize (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega)
          as ⟨grp, hgrp⟩
        refine ⟨by unfold igmpHeaderLen; omega, by rw [hk]; rfl, ?_⟩
        unfold Igmp2Meaning
        simp only [hnshort, ↓reduceIte, hk, igmpKindOf]
        change mrt.val = MulticastWire.byteAt (wire p.val) 1 at hmrt
        rw [← hmrt, ← hgrp, bv8_ofNat_val, bv32_ofNat_val]
      | V1Report =>
        simp only [bind_ok]
        step with igmp_be32_spec p 4#usize (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega)
          as ⟨grp, hgrp⟩
        refine ⟨by unfold igmpHeaderLen; omega, by rw [hk]; rfl, ?_⟩
        unfold Igmp2Meaning
        simp only [hnshort, ↓reduceIte, hk, igmpKindOf, reduceCtorEq]
        rw [← hgrp, bv32_ofNat_val]; rfl
      | V2Report =>
        simp only [bind_ok]
        step with igmp_be32_spec p 4#usize (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega)
          as ⟨grp, hgrp⟩
        refine ⟨by unfold igmpHeaderLen; omega, by rw [hk]; rfl, ?_⟩
        unfold Igmp2Meaning
        simp only [hnshort, ↓reduceIte, hk, igmpKindOf, reduceCtorEq]
        rw [← hgrp, bv32_ofNat_val]; rfl
      | Leave =>
        simp only [bind_ok]
        step with igmp_be32_spec p 4#usize (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega)
          as ⟨grp, hgrp⟩
        refine ⟨by unfold igmpHeaderLen; omega, by rw [hk]; rfl, ?_⟩
        unfold Igmp2Meaning
        simp only [hnshort, ↓reduceIte, hk, igmpKindOf, reduceCtorEq]
        rw [← hgrp, bv32_ofNat_val]; rfl

/-- RFC 2236 §2: `igmp.decode` accepts a received packet iff `Igmp2Valid` holds,
and when accepted decodes it to `Igmp2Meaning` (verifying the checksum over the
entire IP payload, zeroing Max Response Time for non-Query messages, and
ignoring octets past byte 8). -/
theorem igmp_decode_rfc (p : Slice U8) :
    ∃ r, igmp.decode p = ok r ∧
      match r with
      | .Ok msg =>
        Igmp2Valid (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        Igmp2Meaning (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) =
          some {
            kind := match msg.kind with
              | .Query => .query
              | .V1Report => .v1Report
              | .V2Report => .v2Report
              | .Leave => .leave
            maxRespTime := msg.max_resp_time.bv
            group := msg.group.bv
          }
      | .Err _ =>
        ¬ Igmp2Valid (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) := by
  have hspec : igmp.decode p ⦃ r =>
      match r with
      | .Ok msg =>
        Igmp2Valid (wire p.val) ∧
        Igmp2Meaning (wire p.val) =
          some { kind := igmpKindOf msg.kind, maxRespTime := msg.max_resp_time.bv, group := msg.group.bv }
      | .Err _ => ¬ Igmp2Valid (wire p.val) ⦄ := by
    have hlen : (wire p.val).length = p.length := by simp [Slice.length]
    unfold igmp.decode
    rw [k_igmp_hdr]
    by_cases hshort : Slice.len p < 8#usize
    · simp only [hshort, ↓reduceIte, WP.spec_ok]
      intro hv
      have : p.length < 8 := by scalar_tac
      have := hv.1
      unfold igmpHeaderLen at this
      omega
    · simp only [hshort, ↓reduceIte]
      step with internet_zero_iff p as ⟨cs, hcs⟩
      by_cases hbad : cs != 0#u16
      · simp only [hbad, ↓reduceIte, WP.spec_ok]
        intro hv
        have hnz : cs.val ≠ 0 := by
          intro h0
          apply Bool.false_ne_true
          rw [← hbad]
          simp [bne_iff_ne, UScalar.eq_of_val_eq (show cs.val = (0#u16 : U16).val by rw [h0]; rfl)]
        exact hnz (hcs.mpr hv.2.1)
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hcv : MulticastWire.checksumVerifies (wire p.val) := by
          apply hcs.mp
          simp only [bne_iff_ne, ne_eq, not_not] at hbad
          rw [hbad]; rfl
        apply WP.spec_mono (igmp_decode_unchecked_spec p)
        intro r hr
        cases r with
        | Ok msg =>
          obtain ⟨hl, ht, hm⟩ := hr
          exact ⟨⟨hl, hcv, ht⟩, hm⟩
        | Err _ =>
          intro hv
          rcases hr with hlt | hnone
          · have := hv.1; omega
          · rw [hv.2.2] at hnone; cases hnone
  obtain ⟨r, hr, hpost⟩ := ok_of_spec hspec
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok msg => cases msg.kind <;> simpa [igmpKindOf] using hpost
  | Err _ => exact hpost

private theorem igmp_write_spec (out : Slice U8) (msg : igmp.Message) :
    igmp.write out msg ⦃ r =>
      match r.1 with
      | true =>
        igmpHeaderLen ≤ out.length ∧
        r.2.length = out.length ∧
        Igmp2Encodes
          { kind := igmpKindOf msg.kind
            maxRespTime := match msg.kind with | .Query => msg.max_resp_time.bv | _ => 0#8
            group := msg.group.bv }
          (wire (r.2.val.take igmpHeaderLen))
      | false =>
        r.2 = out ∧ out.length < igmpHeaderLen ⦄ := by
  have hav : out.val.length = out.length := rfl
  rcases msg with ⟨kind, max_resp_time, group⟩
  unfold igmp.write
  have kh8 : igmp.HEADER_LEN.val = 8 := by rw [k_igmp_hdr]; rfl
  by_cases hshort : Slice.len out < igmp.HEADER_LEN
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, by unfold igmpHeaderLen; scalar_tac⟩
  · have h8 : 8 ≤ out.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    let mrt : U8 := match kind with | .Query => max_resp_time | _ => 0#u8
    have hpair : (match kind with
        | igmp.Kind.Query => ok (igmp.Kind.Query, max_resp_time)
        | igmp.Kind.V1Report => ok (igmp.Kind.V1Report, 0#u8)
        | igmp.Kind.V2Report => ok (igmp.Kind.V2Report, 0#u8)
        | igmp.Kind.Leave => ok (igmp.Kind.Leave, 0#u8)) ⦃ p => p = (kind, mrt) ⦄ := by
      cases kind <;> simp [mrt]
    apply WP.spec_bind hpair
    rintro ⟨k', m'⟩ hkm
    simp only [Prod.mk.injEq] at hkm
    rw [hkm.1, hkm.2]
    step with igmp_wire_type_spec kind as ⟨wt, hwt⟩
    step as ⟨out1, hout1⟩
    have v1 : out1.val = Ipv4Write.wr out.val 0 [wt] := by
      rw [hout1, Slice.set_val_eq]; exact Ipv4Write.set_wr _ _ _ (by scalar_tac)
    have l1 : out1.length = out.length := by
      show out1.val.length = out.val.length
      rw [v1, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step as ⟨out2, hout2⟩
    have v2 : out2.val = Ipv4Write.wr out.val 0 [wt, mrt] := by
      rw [hout2, Slice.set_val_eq, v1]
      exact Ipv4Write.set_wr' _ _ _ _ _ (by simp) (by simp; omega)
    have l2 : out2.length = out.length := by
      show out2.val.length = out.val.length
      rw [v2, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step with igmp_put16_spec out2 2#usize 0#u16
      (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega) as ⟨out3, v3, l3⟩
    have v3' : out3.val = Ipv4Write.wr out.val 0 ([wt, mrt] ++ [0#u8, 0#u8]) := by
      rw [v3, v2, show Wire.beBytes 2 0 = [0#u8, 0#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with igmp_put32_spec out3 4#usize group
      (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega) as ⟨out4, v4, l4⟩
    let base : List U8 := [wt, mrt, 0#u8, 0#u8] ++ Wire.beBytes 4 group.val
    have hbase_len : base.length = 8 := by simp [base, Wire.length_beBytes]
    have v4' : out4.val = base ++ out.val.drop 8 := by
      rw [v4, v3', Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.length_beBytes]; omega),
        Ipv4Write.wr_zero]
      have hl : ([wt, mrt] ++ [0#u8, 0#u8] ++ Wire.beBytes 4 group.val).length = 8 := by
        simp [Wire.length_beBytes]
      rw [hl]
      simp [base]
    step as ⟨s, hs, hsl⟩
    have hs_val : s.val = base := by
      have ht : s.val = out4.val.take 8 := by rw [kh8] at hs; simpa [List.slice] using hs
      rw [ht, v4', List.take_left' hbase_len]
    step with CodecMeaning.internet_spec s as ⟨sum, hsum⟩
    rw [hs_val] at hsum
    step with igmp_put16_spec out4 2#usize sum
      (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega) as ⟨out5, v5, l5⟩
    have hbase_zero : Ipv4Write.wr base 2 [0#u8, 0#u8] = base := by
      simp [Ipv4Write.wr, base]
    have hout5_take : out5.val.take 8 = Ipv4Write.wr base 2 (Wire.beBytes 2 sum.val) := by
      rw [v5, v4', wr_append_left base (out.val.drop 8) _ 2 (by simp [hbase_len, Wire.length_beBytes]),
        List.take_left' (by rw [Ipv4Write.wr_length _ _ _ (by simp [hbase_len, Wire.length_beBytes])]; exact hbase_len)]
    have hsum0 : sum.val = Wire.internetChecksum (Ipv4Write.wr base 2 [0#u8, 0#u8]) := by
      rw [hbase_zero]; exact hsum
    have hwc : (wire (out5.val.take 8)) = MulticastWire.withChecksum (wire (out5.val.take 8)) 2 := by
      rw [hout5_take, hsum0]
      exact IcmpChecksum.seal_form base 2 (by omega)
    have htake_len : (wire (out5.val.take 8)).length = 8 := by
      rw [List.length_map, hout5_take, Ipv4Write.wr_length _ _ _ (by simp [hbase_len, Wire.length_beBytes])]
      exact hbase_len
    have hcv : MulticastWire.checksumVerifies (wire (out5.val.take 8)) :=
      IcmpWrite.checksum_verifies_of_withChecksum _ 2 rfl (by omega) hwc
    have hpres : ∀ i, i ≠ 2 → i ≠ 3 →
        byteAt (wire (out5.val.take 8)) i = byteAt (wire base) i := fun i h2 h3 => by
      rw [hout5_take]
      exact IcmpChecksum.byteAt_wr base (Wire.beBytes 2 sum.val) 2 i
        (by simp [hbase_len, Wire.length_beBytes]) (by simp [Wire.length_beBytes]; omega)
    have hb0 : MulticastWire.byteAt (wire (out5.val.take 8)) 0 = (igmpKindOf kind).wireType := by
      change byteAt (wire (out5.val.take 8)) 0 = _
      rw [hpres 0 (by omega) (by omega)]
      simp [base, byteAt, hwt]
    have hb1 : MulticastWire.byteAt (wire (out5.val.take 8)) 1 = mrt.val := by
      change byteAt (wire (out5.val.take 8)) 1 = _
      rw [hpres 1 (by omega) (by omega)]
      simp [base, byteAt]
    have hgrp : MulticastWire.be32 (wire (out5.val.take 8)) 4 = group.val := by
      change beNat (wire (out5.val.take 8)) 4 4 = _
      rw [beNat_congr_byteAt _ (wire base) 4 4 (fun k hk => hpres (4 + k) (by omega) (by omega))]
      have h := IcmpWrite.be32_wire_beBytes group.val (u32_lt group) [wt, mrt, 0#u8, 0#u8] []
      simpa [base, be32] using h
    have hof : Igmp2Kind.ofWireType (MulticastWire.byteAt (wire (out5.val.take 8)) 0) =
        some (igmpKindOf kind) := by
      rw [hb0]
      cases kind <;> rfl
    have hmrt_bv : (if igmpKindOf kind = .query then BitVec.ofNat 8 mrt.val else 0#8) =
        (match kind with | .Query => max_resp_time.bv | _ => 0#8) := by
      cases kind <;> simp [igmpKindOf, mrt, bv8_ofNat_val]
    refine ⟨by unfold igmpHeaderLen; omega, by omega, ?_⟩
    unfold Igmp2Encodes igmpHeaderLen
    refine ⟨htake_len, ⟨by unfold igmpHeaderLen; omega, hcv, by rw [hof]; rfl⟩, ?_, hwc, ?_⟩
    · unfold Igmp2Meaning
      simp only [igmpHeaderLen, htake_len, Nat.lt_irrefl, ↓reduceIte, hof, hb1, hgrp,
        hmrt_bv, bv32_ofNat_val]
      cases kind <;> rfl
    · intro hnq
      rw [hb1]
      cases kind with
      | Query => exact absurd rfl hnq
      | V1Report => simp [mrt]
      | V2Report => simp [mrt]
      | Leave => simp [mrt]

/-- RFC 2236 §2: `igmp.write` produces an 8-octet IGMPv2 wire message
satisfying `Igmp2Encodes` (computing the checksum with the checksum field zeroed
and zeroing Max Response Time for all non-Query messages), or refuses without
modifying `out` when `out.length < 8`. -/
theorem igmp_write_rfc (out : Slice U8) (msg : igmp.Message) :
    ∃ r, igmp.write out msg = ok r ∧
      match r.1 with
      | true =>
        igmpHeaderLen ≤ out.length ∧
        r.2.length = out.length ∧
        Igmp2Encodes
          { kind := match msg.kind with
              | .Query => .query
              | .V1Report => .v1Report
              | .V2Report => .v2Report
              | .Leave => .leave
            maxRespTime := match msg.kind with
              | .Query => msg.max_resp_time.bv
              | _ => 0#8
            group := msg.group.bv }
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take igmpHeaderLen))
      | false =>
        r.2 = out ∧ out.length < igmpHeaderLen := by
  rcases msg with ⟨kind, max_resp_time, group⟩
  obtain ⟨r, hr, hpost⟩ := ok_of_spec (igmp_write_spec out ⟨kind, max_resp_time, group⟩)
  refine ⟨r, hr, ?_⟩
  cases h : r.1 <;> cases kind <;> simpa [h, igmpKindOf] using hpost

/-! ## Part 2. MLDv2 codec (RFC 3810 §5) -/

/-- RFC 3810 §5.1.3: `mld.max_response_delay_ms` computes the exact Maximum
Response Delay in milliseconds from the 16-bit Maximum Response Code. -/
theorem mld_max_response_delay_rfc (code : U16) :
    ∃ r, mld.max_response_delay_ms code = ok r ∧
      r.val = mldMaxResponseDelayMs code.val := by
  have hspec : mld.max_response_delay_ms code ⦃ r => r.val = mldMaxResponseDelayMs code.val ⦄ := by
    unfold mld.max_response_delay_ms
    by_cases hlt : code < 32768#u16
    · have hlt' : code.val < 32768 := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok, mldMaxResponseDelayMs, hlt', U16.cast_U32_val_eq]
    · have hge : ¬ code.val < 32768 := by scalar_tac
      simp only [hlt, ↓reduceIte, lift, bind_ok]
      step as ⟨i, hi, _⟩
      have hi_v : i.val = code.val / 4096 := by
        rw [hi, Nat.shiftRight_eq_div_pow]
      set i1 : U16 := i &&& 7#u16
      have hi1_v : i1.val = (code.val / 4096) % 8 := by
        show (i &&& 7#u16).val = _
        rw [UScalar.val_and, show (7#u16 : U16).val = 2 ^ 3 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, hi_v]
      set exp : U32 := UScalar.cast .U32 i1
      have hexp_v : exp.val = (code.val / 4096) % 8 := by
        show (UScalar.cast .U32 i1).val = _
        rw [U16.cast_U32_val_eq, hi1_v]
      set i2 : U16 := code &&& 4095#u16
      have hi2_v : i2.val = code.val % 4096 := by
        show (code &&& 4095#u16).val = _
        rw [UScalar.val_and, show (4095#u16 : U16).val = 2 ^ 12 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      set mant : U32 := UScalar.cast .U32 i2
      have hmant_v : mant.val = code.val % 4096 := by
        show (UScalar.cast .U32 i2).val = _
        rw [U16.cast_U32_val_eq, hi2_v]
      set i3 : U32 := mant ||| 4096#u32
      have hi3_v : i3.val = code.val % 4096 + 4096 := by
        show (mant ||| 4096#u32).val = _
        rw [UScalar.val_or, Nat.lor_comm, show (4096#u32 : U32).val = 4096 from rfl, hmant_v,
          Ipv4Write.lor_eq_add 4096 (code.val % 4096) 12 (by decide) (by omega)]
        omega
      step as ⟨i4, hi4⟩
      have hi4_v : i4.val = (code.val / 4096) % 8 + 3 := by
        rw [hi4, hexp_v]
      have hi4_lt : i4.val < 32 := by omega
      step with U32.ShiftLeft_spec i3 i4 hi4_lt as ⟨r, hr, _⟩
      have hu32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      have hpow : 2 ^ i4.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul_lt : i3.val * 2 ^ i4.val < 2 ^ 32 := by
        have : i3.val ≤ 8191 := by omega
        nlinarith
      rw [hr, Nat.shiftLeft_eq, hu32, Nat.mod_eq_of_lt hmul_lt, hi3_v, hi4_v]
      unfold mldMaxResponseDelayMs
      simp only [hge, ↓reduceIte]
  exact ok_of_spec hspec

private def mldRecordTypeOf : mld.RecordType → Mld2RecordType
  | .ModeIsInclude => .modeIsInclude
  | .ModeIsExclude => .modeIsExclude
  | .ChangeToInclude => .changeToInclude
  | .ChangeToExclude => .changeToExclude
  | .AllowNewSources => .allowNewSources
  | .BlockOldSources => .blockOldSources

private theorem mld_record_type_wire_spec (rt : mld.RecordType) :
    mld.RecordType.wire_type rt ⦃ b => b.val = (mldRecordTypeOf rt).wireType ⦄ := by
  cases rt <;> simp [mld.RecordType.wire_type, mldRecordTypeOf, Mld2RecordType.wireType]

private theorem mld_record_type_from_wire_spec (b : U8) :
    mld.RecordType.from_wire_type b ⦃ o =>
      o.map mldRecordTypeOf = Mld2RecordType.ofWireType b.val ⦄ := by
  unfold mld.RecordType.from_wire_type
  split
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · rename_i h1 h2 h3 h4 h5 h6
    simp only [WP.spec_ok, Option.map_none]
    have hv1 : b.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv2 : b.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv3 : b.val ≠ 3 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv4 : b.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv5 : b.val ≠ 5 := fun e => h5 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv6 : b.val ≠ 6 := fun e => h6 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    unfold Mld2RecordType.ofWireType
    split <;> simp_all

private theorem mld_decode_query_unchecked_spec (p : Slice U8) :
    mld.decode_query_unchecked p ⦃ r =>
      match r with
      | .Ok q =>
        mldQueryMinLen ≤ (wire p.val).length ∧
        MulticastWire.byteAt (wire p.val) 0 = mldQueryType ∧
        MulticastWire.byteAt (wire p.val) 1 = 0 ∧
        mldQueryMinLen + MulticastWire.be16 (wire p.val) 26 * 16 ≤ (wire p.val).length ∧
        Mld2QueryMeaning (wire p.val) =
          some { maxRespCode := q.max_resp_code.bv,
                 multicastAddress := q.multicast_address.bv,
                 numSources := q.num_sources.bv }
      | .Err e =>
        (wire p.val).length < mldQueryMinLen ∨
        MulticastWire.byteAt (wire p.val) 0 ≠ mldQueryType ∨
        (wire p.val).length < mldQueryMinLen + MulticastWire.be16 (wire p.val) 26 * 16 ∨
        (e = .BadCode ∧ MulticastWire.byteAt (wire p.val) 1 ≠ 0) ⦄ := by
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  unfold mld.decode_query_unchecked
  rw [k_mld_query_min, k_mld_query_type]
  by_cases hshort : Slice.len p < 28#usize
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    exact Or.inl (by unfold mldQueryMinLen; scalar_tac)
  · have h28 : 28 ≤ p.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    step with Ipv6Write.idx_spec p 0#usize (by scalar_tac) as ⟨b0, hb0⟩
    change b0.val = MulticastWire.byteAt (wire p.val) 0 at hb0
    by_cases ht : b0 != 130#u8
    · simp only [ht, ↓reduceIte, WP.spec_ok]
      refine Or.inr (Or.inl ?_)
      intro heq
      apply Bool.false_ne_true
      rw [← ht]
      simp [bne_iff_ne, UScalar.eq_of_val_eq (show b0.val = (130#u8 : U8).val by rw [hb0, heq]; rfl)]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hb0_eq : MulticastWire.byteAt (wire p.val) 0 = mldQueryType := by
        simp only [bne_iff_ne, ne_eq, not_not] at ht
        rw [← hb0, ht]; rfl
      step with Ipv6Write.idx_spec p 1#usize (by scalar_tac) as ⟨b1, hb1⟩
      change b1.val = MulticastWire.byteAt (wire p.val) 1 at hb1
      by_cases hc : b1 != 0#u8
      · simp only [hc, ↓reduceIte, WP.spec_ok]
        refine Or.inr (Or.inr (Or.inr ⟨trivial, ?_⟩))
        intro heq
        apply Bool.false_ne_true
        rw [← hc]
        simp [bne_iff_ne, UScalar.eq_of_val_eq (show b1.val = (0#u8 : U8).val by rw [hb1, heq]; rfl)]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hb1_eq : MulticastWire.byteAt (wire p.val) 1 = 0 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hc
          rw [← hb1, hc]; rfl
        step with mld_be16_spec p 26#usize
          (by simp only [show (26#usize : Usize).val = 26 from rfl]; omega) as ⟨ns, hns⟩
        simp only [lift, bind_ok]
        have hns_u : (UScalar.cast .Usize ns : Usize).val = ns.val := U16.cast_Usize_val_eq ns
        have hns_lt := u16_lt ns
        have h32 : 4294967295 ≤ Usize.max := by scalar_tac
        step as ⟨i4, hi4⟩
        have hi4_v : i4.val = ns.val * 16 := by rw [hi4, hns_u]
        step as ⟨needed, hneeded⟩
        have hneeded_v : needed.val = 28 + ns.val * 16 := by rw [hneeded, hi4_v]
        by_cases hlen_lt : Slice.len p < needed
        · simp only [hlen_lt, ↓reduceIte, WP.spec_ok]
          refine Or.inr (Or.inr (Or.inl ?_))
          have : p.length < needed.val := by scalar_tac
          unfold mldQueryMinLen
          rw [← hns]
          omega
        · have hge : 28 + ns.val * 16 ≤ p.length := by scalar_tac
          simp only [hlen_lt, ↓reduceIte]
          step with mld_be16_spec p 4#usize
            (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega) as ⟨mrc, hmrc⟩
          step with mld_be128_spec p 8#usize
            (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega) as ⟨ma, hma⟩
          refine ⟨by unfold mldQueryMinLen; omega, hb0_eq, hb1_eq,
            by unfold mldQueryMinLen; rw [← hns]; omega, ?_⟩
          unfold Mld2QueryMeaning
          have h1 : ¬ (wire p.val).length < mldQueryMinLen := by unfold mldQueryMinLen; omega
          have h2 : ¬ MulticastWire.byteAt (wire p.val) 0 ≠ mldQueryType := fun h => h hb0_eq
          have h3 : ¬ (wire p.val).length < mldQueryMinLen + MulticastWire.be16 (wire p.val) 26 * 16 := by
            unfold mldQueryMinLen; rw [← hns]; omega
          simp only [h1, h2, h3, ↓reduceIte]
          rw [← hmrc, ← hma, ← hns, bv16_ofNat_val, bv128_ofNat_val, bv16_ofNat_val]

/-- RFC 3810 §5.1: `mld.decode_query` accepts a received MLDv2 Multicast
Listener Query with Code = 0 iff `Mld2QueryValid` holds, and decodes it to
`Mld2QueryMeaning` (verifying the ICMPv6 pseudo-header checksum over the entire
message and ignoring additional trailing octets). -/
theorem mld_decode_query_rfc (src dst : U128) (p : Slice U8) :
    ∃ r, mld.decode_query src dst p = ok r ∧
      match r with
      | .Ok q =>
        Mld2QueryValid src.bv dst.bv (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        MulticastWire.byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 1 = 0 ∧
        Mld2QueryMeaning (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) =
          some {
            maxRespCode := q.max_resp_code.bv
            multicastAddress := q.multicast_address.bv
            numSources := q.num_sources.bv
          }
      | .Err e =>
        ¬ Mld2QueryValid src.bv dst.bv (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∨
        (e = .BadCode ∧
          MulticastWire.byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 1 ≠ 0) := by
  have hspec : mld.decode_query src dst p ⦃ r =>
      match r with
      | .Ok q =>
        Mld2QueryValid src.bv dst.bv (wire p.val) ∧
        MulticastWire.byteAt (wire p.val) 1 = 0 ∧
        Mld2QueryMeaning (wire p.val) =
          some { maxRespCode := q.max_resp_code.bv,
                 multicastAddress := q.multicast_address.bv,
                 numSources := q.num_sources.bv }
      | .Err e =>
        ¬ Mld2QueryValid src.bv dst.bv (wire p.val) ∨
        (e = .BadCode ∧ MulticastWire.byteAt (wire p.val) 1 ≠ 0) ⦄ := by
    have hlen : (wire p.val).length = p.length := by simp [Slice.length]
    unfold mld.decode_query
    rw [k_mld_query_min]
    by_cases hshort : Slice.len p < 28#usize
    · simp only [hshort, ↓reduceIte, WP.spec_ok]
      refine Or.inl (fun hv => ?_)
      have : p.length < 28 := by scalar_tac
      have := hv.1
      unfold mldQueryMinLen at this
      omega
    · simp only [hshort, ↓reduceIte]
      step with IcmpChecksum.icmp6_checksum src dst p as ⟨cs, hcs⟩
      by_cases hbad : cs != 0#u16
      · simp only [hbad, ↓reduceIte, WP.spec_ok]
        refine Or.inl (fun hv => ?_)
        have hnz : cs.val ≠ 0 := by
          intro h0
          apply Bool.false_ne_true
          rw [← hbad]
          simp [bne_iff_ne, UScalar.eq_of_val_eq (show cs.val = (0#u16 : U16).val by rw [h0]; rfl)]
        exact hnz (hcs.mpr hv.2.1)
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hcv : MulticastWire.icmp6ChecksumVerifies src.bv dst.bv (wire p.val) := by
          apply hcs.mp
          simp only [bne_iff_ne, ne_eq, not_not] at hbad
          rw [hbad]; rfl
        apply WP.spec_mono (mld_decode_query_unchecked_spec p)
        intro r hr
        cases r with
        | Ok q =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := hr
          exact ⟨⟨h1, hcv, h2, h4⟩, h3, h5⟩
        | Err e =>
          rcases hr with hlt | hbt | hsrc | hcode
          · exact Or.inl (fun hv => by have := hv.1; omega)
          · exact Or.inl (fun hv => hbt hv.2.2.1)
          · exact Or.inl (fun hv => by have := hv.2.2.2; omega)
          · exact Or.inr hcode
  exact ok_of_spec hspec

private theorem mld_decode_report_single_unchecked_spec (p : Slice U8) :
    mld.decode_v2_report_single_unchecked p ⦃ r =>
      match r with
      | .Ok rec =>
        mldReportHeaderLen ≤ (wire p.val).length ∧
        MulticastWire.byteAt (wire p.val) 0 = mldV2ReportType ∧
        MulticastWire.byteAt (wire p.val) 1 = 0 ∧
        Mld2SingleReportMeaning (wire p.val) =
          some { recordType := mldRecordTypeOf rec.record_type,
                 multicastAddress := rec.multicast_address.bv }
      | .Err e =>
        Mld2SingleReportMeaning (wire p.val) = none ∨
        (e = .BadCode ∧ MulticastWire.byteAt (wire p.val) 1 ≠ 0) ⦄ := by
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  unfold mld.decode_v2_report_single_unchecked
  rw [k_mld_single_report, k_mld_v2_report_type]
  by_cases hshort : Slice.len p < 28#usize
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    refine Or.inl ?_
    unfold Mld2SingleReportMeaning
    have hlt' : (wire p.val).length < mldSingleReportLen := by
      unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; scalar_tac
    simp only [hlt', ↓reduceIte]
  · have h28 : 28 ≤ p.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    step with Ipv6Write.idx_spec p 0#usize (by scalar_tac) as ⟨b0, hb0⟩
    change b0.val = MulticastWire.byteAt (wire p.val) 0 at hb0
    by_cases ht : b0 != 143#u8
    · simp only [ht, ↓reduceIte, WP.spec_ok]
      refine Or.inl ?_
      have hne : MulticastWire.byteAt (wire p.val) 0 ≠ mldV2ReportType := by
        intro heq
        apply Bool.false_ne_true
        rw [← ht]
        simp [bne_iff_ne, UScalar.eq_of_val_eq (show b0.val = (143#u8 : U8).val by rw [hb0, heq]; rfl)]
      unfold Mld2SingleReportMeaning
      split_ifs <;> simp_all
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hb0_eq : MulticastWire.byteAt (wire p.val) 0 = mldV2ReportType := by
        simp only [bne_iff_ne, ne_eq, not_not] at ht
        rw [← hb0, ht]; rfl
      step with Ipv6Write.idx_spec p 1#usize (by scalar_tac) as ⟨b1, hb1⟩
      change b1.val = MulticastWire.byteAt (wire p.val) 1 at hb1
      by_cases hc : b1 != 0#u8
      · simp only [hc, ↓reduceIte, WP.spec_ok]
        refine Or.inr ⟨trivial, ?_⟩
        intro heq
        apply Bool.false_ne_true
        rw [← hc]
        simp [bne_iff_ne, UScalar.eq_of_val_eq (show b1.val = (0#u8 : U8).val by rw [hb1, heq]; rfl)]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hb1_eq : MulticastWire.byteAt (wire p.val) 1 = 0 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hc
          rw [← hb1, hc]; rfl
        step with mld_be16_spec p 6#usize
          (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nrec, hnrec⟩
        by_cases hz : nrec = 0#u16
        · simp only [hz, ↓reduceIte, WP.spec_ok]
          refine Or.inl ?_
          have h0 : MulticastWire.be16 (wire p.val) 6 = 0 := by rw [← hnrec, hz]; rfl
          unfold Mld2SingleReportMeaning
          split_ifs <;> simp_all
        · simp only [hz, ↓reduceIte]
          have hnz : MulticastWire.be16 (wire p.val) 6 ≠ 0 := by
            intro h0; exact hz (UScalar.eq_of_val_eq (by rw [hnrec, h0]; rfl))
          step with Ipv6Write.idx_spec p 8#usize (by scalar_tac) as ⟨rtb, hrtb⟩
          change rtb.val = MulticastWire.byteAt (wire p.val) 8 at hrtb
          step with mld_record_type_from_wire_spec rtb as ⟨o, ho⟩
          rw [hrtb] at ho
          cases o with
          | none =>
            simp only [WP.spec_ok]
            refine Or.inl ?_
            unfold Mld2SingleReportMeaning
            split_ifs
            · rfl
            · rfl
            · rfl
            · rw [← ho]; rfl
          | some rt =>
            have hrt : Mld2RecordType.ofWireType (MulticastWire.byteAt (wire p.val) 8) =
                some (mldRecordTypeOf rt) := ho.symm
            step with Ipv6Write.idx_spec p 9#usize (by scalar_tac) as ⟨aux, haux⟩
            change aux.val = MulticastWire.byteAt (wire p.val) 9 at haux
            simp only [lift, bind_ok]
            have haux_u : (UScalar.cast .Usize aux : Usize).val = aux.val := U8.cast_Usize_val_eq aux
            have haux_lt := u8_lt aux
            have h32 : 4294967295 ≤ Usize.max := by scalar_tac
            step as ⟨aux_bytes, haux_b⟩
            have haux_bv : aux_bytes.val = aux.val * 4 := by rw [haux_b, haux_u]
            step with mld_be16_spec p 10#usize
              (by simp only [show (10#usize : Usize).val = 10 from rfl]; omega) as ⟨nsrc, hnsrc⟩
            have hnsrc_u : (UScalar.cast .Usize nsrc : Usize).val = nsrc.val := U16.cast_Usize_val_eq nsrc
            have hnsrc_lt := u16_lt nsrc
            step as ⟨src_bytes, hsrc_b⟩
            have hsrc_bv : src_bytes.val = nsrc.val * 16 := by rw [hsrc_b, hnsrc_u]
            step as ⟨i9, hi9⟩
            have hi9_v : i9.val = 28 + nsrc.val * 16 := by rw [hi9, hsrc_bv]
            step as ⟨rec_end, hrec_end⟩
            have hrec_end_v : rec_end.val = 28 + nsrc.val * 16 + aux.val * 4 := by
              rw [hrec_end, hi9_v, haux_bv]
            by_cases hlt_end : Slice.len p < rec_end
            · simp only [hlt_end, ↓reduceIte, WP.spec_ok]
              refine Or.inl ?_
              have hlt' : (wire p.val).length <
                  mldSingleReportLen + MulticastWire.be16 (wire p.val) 10 * 16 +
                  MulticastWire.byteAt (wire p.val) 9 * 4 := by
                have : p.length < rec_end.val := by scalar_tac
                unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen
                rw [← hnsrc, ← haux]
                omega
              unfold Mld2SingleReportMeaning
              split_ifs <;> simp_all
            · have hge_end : 28 + nsrc.val * 16 + aux.val * 4 ≤ p.length := by scalar_tac
              simp only [hlt_end, ↓reduceIte]
              step with mld_be128_spec p 12#usize
                (by simp only [show (12#usize : Usize).val = 12 from rfl]; omega) as ⟨ma, hma⟩
              refine ⟨by unfold mldReportHeaderLen; omega, hb0_eq, hb1_eq, ?_⟩
              unfold Mld2SingleReportMeaning
              have h1 : ¬ (wire p.val).length < mldSingleReportLen := by
                unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; omega
              have h2 : ¬ MulticastWire.byteAt (wire p.val) 0 ≠ mldV2ReportType := fun h => h hb0_eq
              have h4 : ¬ (wire p.val).length <
                  mldSingleReportLen + MulticastWire.be16 (wire p.val) 10 * 16 +
                  MulticastWire.byteAt (wire p.val) 9 * 4 := by
                unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen
                rw [← hnsrc, ← haux]
                omega
              simp only [h1, h2, hnz, h4, ↓reduceIte, hrt]
              rw [← hma, bv128_ofNat_val]

/-- RFC 3810 §5.2: `mld.decode_v2_report_single` verifies the ICMPv6
pseudo-header checksum over the entire message and decodes the first Multicast
Address Record against `Mld2ReportValid` and `Mld2SingleReportMeaning` (also
checking that the first Reserved octet is zero). -/
theorem mld_decode_report_single_rfc (src dst : U128) (p : Slice U8) :
    ∃ r, mld.decode_v2_report_single src dst p = ok r ∧
      match r with
      | .Ok rec =>
        Mld2ReportValid src.bv dst.bv (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        MulticastWire.byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 1 = 0 ∧
        Mld2SingleReportMeaning (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) =
          some {
            recordType := match rec.record_type with
              | .ModeIsInclude => .modeIsInclude
              | .ModeIsExclude => .modeIsExclude
              | .ChangeToInclude => .changeToInclude
              | .ChangeToExclude => .changeToExclude
              | .AllowNewSources => .allowNewSources
              | .BlockOldSources => .blockOldSources
            multicastAddress := rec.multicast_address.bv
          }
      | .Err e =>
        ¬ Mld2ReportValid src.bv dst.bv (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∨
        Mld2SingleReportMeaning (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none ∨
        (e = .BadCode ∧
          MulticastWire.byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 1 ≠ 0) := by
  have hspec : mld.decode_v2_report_single src dst p ⦃ r =>
      match r with
      | .Ok rec =>
        Mld2ReportValid src.bv dst.bv (wire p.val) ∧
        MulticastWire.byteAt (wire p.val) 1 = 0 ∧
        Mld2SingleReportMeaning (wire p.val) =
          some { recordType := mldRecordTypeOf rec.record_type,
                 multicastAddress := rec.multicast_address.bv }
      | .Err e =>
        ¬ Mld2ReportValid src.bv dst.bv (wire p.val) ∨
        Mld2SingleReportMeaning (wire p.val) = none ∨
        (e = .BadCode ∧ MulticastWire.byteAt (wire p.val) 1 ≠ 0) ⦄ := by
    have hlen : (wire p.val).length = p.length := by simp [Slice.length]
    unfold mld.decode_v2_report_single
    rw [k_mld_single_report]
    by_cases hshort : Slice.len p < 28#usize
    · simp only [hshort, ↓reduceIte, WP.spec_ok]
      refine Or.inr (Or.inl ?_)
      unfold Mld2SingleReportMeaning
      have hlt' : (wire p.val).length < mldSingleReportLen := by
        unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; scalar_tac
      simp only [hlt', ↓reduceIte]
    · simp only [hshort, ↓reduceIte]
      step with IcmpChecksum.icmp6_checksum src dst p as ⟨cs, hcs⟩
      by_cases hbad : cs != 0#u16
      · simp only [hbad, ↓reduceIte, WP.spec_ok]
        refine Or.inl (fun hv => ?_)
        have hnz : cs.val ≠ 0 := by
          intro h0
          apply Bool.false_ne_true
          rw [← hbad]
          simp [bne_iff_ne, UScalar.eq_of_val_eq (show cs.val = (0#u16 : U16).val by rw [h0]; rfl)]
        exact hnz (hcs.mpr hv.2.1)
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hcv : MulticastWire.icmp6ChecksumVerifies src.bv dst.bv (wire p.val) := by
          apply hcs.mp
          simp only [bne_iff_ne, ne_eq, not_not] at hbad
          rw [hbad]; rfl
        apply WP.spec_mono (mld_decode_report_single_unchecked_spec p)
        intro r hr
        cases r with
        | Ok rec =>
          obtain ⟨h1, h2, h3, h4⟩ := hr
          exact ⟨⟨h1, hcv, h2⟩, h3, h4⟩
        | Err e =>
          rcases hr with hnone | hcode
          · exact Or.inr (Or.inl hnone)
          · exact Or.inr (Or.inr hcode)
  obtain ⟨r, hr, hpost⟩ := ok_of_spec hspec
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok rec => cases rec.record_type <;> simpa [mldRecordTypeOf] using hpost
  | Err _ => exact hpost

private theorem mld_write_report_single_spec (src dst : U128) (record : mld.ReportRecord)
    (out : Slice U8) :
    mld.write_v2_report_single src dst record out ⦃ r =>
      match r.1 with
      | true =>
        mldSingleReportLen ≤ out.length ∧
        r.2.length = out.length ∧
        Mld2SingleReportEncodes src.bv dst.bv
          { recordType := mldRecordTypeOf record.record_type,
            multicastAddress := record.multicast_address.bv }
          (wire (r.2.val.take mldSingleReportLen))
      | false =>
        r.2 = out ∧ out.length < mldSingleReportLen ⦄ := by
  have hav : out.val.length = out.length := rfl
  unfold mld.write_v2_report_single
  have klen28 : mld.SINGLE_REPORT_LEN.val = 28 := by rw [k_mld_single_report]; rfl
  have kty143 : mld.V2_REPORT_TYPE = 143#u8 := k_mld_v2_report_type
  by_cases hshort : Slice.len out < mld.SINGLE_REPORT_LEN
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, by unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; scalar_tac⟩
  · have h28 : 28 ≤ out.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    step as ⟨o1, ho1⟩
    have v1 : o1.val = Ipv4Write.wr out.val 0 [143#u8] := by
      rw [ho1, Slice.set_val_eq, kty143]; exact Ipv4Write.set_wr _ _ _ (by scalar_tac)
    have l1 : o1.length = out.length := by
      show o1.val.length = out.val.length
      rw [v1, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step as ⟨o2, ho2⟩
    have v2 : o2.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8] := by
      rw [ho2, Slice.set_val_eq, v1]
      exact Ipv4Write.set_wr' _ _ _ _ _ (by simp) (by simp; omega)
    have l2 : o2.length = out.length := by
      show o2.val.length = out.val.length
      rw [v2, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step with mld_put16_spec o2 2#usize 0#u16
      (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega) as ⟨o3, v3, l3⟩
    have v3' : o3.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8] := by
      rw [v3, v2, show Wire.beBytes 2 0 = [0#u8, 0#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with mld_put16_spec o3 4#usize 0#u16
      (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega) as ⟨o4, v4, l4⟩
    have v4' : o4.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] := by
      rw [v4, v3', show Wire.beBytes 2 0 = [0#u8, 0#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with mld_put16_spec o4 6#usize 1#u16
      (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨o5, v5, l5⟩
    have v5' : o5.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] := by
      rw [v5, v4', show Wire.beBytes 2 1 = [0#u8, 1#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with mld_record_type_wire_spec record.record_type as ⟨wt, hwt⟩
    step as ⟨o6, ho6⟩
    have v6 : o6.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, wt] := by
      rw [ho6, Slice.set_val_eq, v5']
      exact Ipv4Write.set_wr' _ _ _ _ _ (by simp) (by simp; omega)
    have l6 : o6.length = out.length := by
      show o6.val.length = out.val.length
      rw [v6, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step as ⟨o7, ho7⟩
    have v7 : o7.val =
        Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, wt, 0#u8] := by
      rw [ho7, Slice.set_val_eq, v6]
      exact Ipv4Write.set_wr' _ _ _ _ _ (by simp) (by simp; omega)
    have l7 : o7.length = out.length := by
      show o7.val.length = out.val.length
      rw [v7, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step with mld_put16_spec o7 10#usize 0#u16
      (by simp only [show (10#usize : Usize).val = 10 from rfl]; omega) as ⟨o8, v8, l8⟩
    have v8' : o8.val = Ipv4Write.wr out.val 0
        [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, wt, 0#u8, 0#u8, 0#u8] := by
      rw [v8, v7, show Wire.beBytes 2 0 = [0#u8, 0#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with mld_put128_spec o8 12#usize record.multicast_address
      (by simp only [show (12#usize : Usize).val = 12 from rfl]; omega) as ⟨o9, v9, l9⟩
    let pre12 : List U8 := [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, wt, 0#u8, 0#u8, 0#u8]
    let base : List U8 := pre12 ++ Wire.beBytes 16 record.multicast_address.val
    have hpre12_len : pre12.length = 12 := rfl
    have hbase_len : base.length = 28 := by simp [base, hpre12_len, Wire.length_beBytes]
    have v9' : o9.val = base ++ out.val.drop 28 := by
      rw [v9, v8', Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.length_beBytes]; omega),
        Ipv4Write.wr_zero]
      simp [base, pre12]
    have l9' : o9.length = out.length := by omega
    step as ⟨s, back, hs, hsl, hback⟩
    have hs_val : s.val = base := by
      have ht : s.val = o9.val.take 28 := by rw [klen28] at hs; simpa [List.slice] using hs
      rw [ht, v9', List.take_left' hbase_len]
    have hs_len : s.length = 28 := by scalar_tac
    apply WP.spec_bind (IcmpChecksum.icmp6_seal src dst s)
    rintro ⟨b, s1⟩ ⟨hl1, _, hok⟩
    dsimp only at hl1 hok
    obtain ⟨hb, hwc, hpres⟩ := hok (by omega : 4 ≤ s.length)
    subst hb
    change ok (true, back s1) ⦃ _ ⦄
    rw [WP.spec_ok]
    dsimp only
    set out10 := back s1
    have hout10_val : out10.val = o9.val.setSlice! 0 s1.val := by
      show (back s1).val = _
      rw [hback]
    have ho9_len : o9.val.length = out.length := l9'
    have hs1_len : s1.val.length = 28 := by show s1.length = 28; omega
    have hout10_len : out10.length = out.length := by
      show out10.val.length = out.val.length
      rw [hout10_val, List.length_setSlice!]; exact ho9_len
    have hout10_take : out10.val.take 28 = s1.val := by
      rw [hout10_val, Ipv4Write.setSlice_wr _ _ _ (by omega), Ipv4Write.wr_zero,
        List.take_left' hs1_len]
    have hpres' : ∀ i, i ≠ 2 → i ≠ 3 → byteAt (wire s1.val) i = byteAt (wire base) i := by
      intro i h2 h3; rw [← hs_val]; exact hpres i h2 h3
    have hcv : MulticastWire.icmp6ChecksumVerifies src.bv dst.bv (wire s1.val) := by
      change Icmp6ChecksumVerifies src.bv dst.bv (wire s1.val)
      unfold Icmp6ChecksumVerifies
      exact IcmpWrite.checksum_verifies_of_withChecksum _ 42 rfl
        (by simp only [List.length_append, List.length_map, pseudoHeader6, natBytes,
              List.length_cons, List.length_nil, List.length_range, hs1_len]; omega) hwc
    have haddr : be128 (wire s1.val) 12 = record.multicast_address.bv.toNat := by
      change beNat (wire s1.val) 12 16 = record.multicast_address.val
      rw [beNat_congr_byteAt _ (wire base) 12 16 (fun k hk => hpres' (12 + k) (by omega) (by omega))]
      have h1 : beNat (wire (pre12 ++ Wire.beBytes 16 record.multicast_address.val)) pre12.length 16 =
          beNat (wire (Wire.beBytes 16 record.multicast_address.val)) 0 16 :=
        Ipv6Write.beNat_append_right pre12 (Wire.beBytes 16 record.multicast_address.val) 16
      rw [show (12 : Nat) = pre12.length from rfl, h1]
      exact Ipv6Write.beNat_wire_beBytes 16 record.multicast_address.val
        (by have := u128_lt record.multicast_address; norm_num; omega)
    refine ⟨by unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; omega,
      hout10_len, ?_⟩
    have hm_eq : out10.val.take mldSingleReportLen = s1.val := hout10_take
    rw [hm_eq]
    refine ⟨by unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; simp [hs1_len],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, haddr, hcv, hwc⟩
    · change byteAt (wire s1.val) 0 = mldV2ReportType
      rw [hpres' 0 (by omega) (by omega)]; simp [base, pre12, byteAt, mldV2ReportType]; rfl
    · change byteAt (wire s1.val) 1 = 0
      rw [hpres' 1 (by omega) (by omega)]; simp [base, pre12, byteAt]
    · change be16 (wire s1.val) 4 = 0
      rw [Ipv6Write.be16_eq, hpres' 4 (by omega) (by omega), hpres' 5 (by omega) (by omega)]
      simp [base, pre12, byteAt]
    · change be16 (wire s1.val) 6 = 1
      rw [Ipv6Write.be16_eq, hpres' 6 (by omega) (by omega), hpres' 7 (by omega) (by omega)]
      simp [base, pre12, byteAt]; rfl
    · change byteAt (wire s1.val) 8 = (mldRecordTypeOf record.record_type).wireType
      rw [hpres' 8 (by omega) (by omega)]; simp [base, pre12, byteAt, hwt]
    · change byteAt (wire s1.val) 9 = 0
      rw [hpres' 9 (by omega) (by omega)]; simp [base, pre12, byteAt]
    · change be16 (wire s1.val) 10 = 0
      rw [Ipv6Write.be16_eq, hpres' 10 (by omega) (by omega), hpres' 11 (by omega) (by omega)]
      simp [base, pre12, byteAt]

/-- RFC 3810 §5.2: `mld.write_v2_report_single` writes an exact 28-octet
single-record Version 2 Multicast Listener Report satisfying
`Mld2SingleReportEncodes`, or refuses without modifying `out` when
`out.length < 28`. -/
theorem mld_write_report_single_rfc (src dst : U128) (record : mld.ReportRecord) (out : Slice U8) :
    ∃ r, mld.write_v2_report_single src dst record out = ok r ∧
      match r.1 with
      | true =>
        mldSingleReportLen ≤ out.length ∧
        r.2.length = out.length ∧
        Mld2SingleReportEncodes src.bv dst.bv
          { recordType := match record.record_type with
              | .ModeIsInclude => .modeIsInclude
              | .ModeIsExclude => .modeIsExclude
              | .ChangeToInclude => .changeToInclude
              | .ChangeToExclude => .changeToExclude
              | .AllowNewSources => .allowNewSources
              | .BlockOldSources => .blockOldSources
            multicastAddress := record.multicast_address.bv }
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take mldSingleReportLen))
      | false =>
        r.2 = out ∧ out.length < mldSingleReportLen := by
  rcases record with ⟨record_type, multicast_address⟩
  obtain ⟨r, hr, hpost⟩ := ok_of_spec
    (mld_write_report_single_spec src dst ⟨record_type, multicast_address⟩ out)
  refine ⟨r, hr, ?_⟩
  cases h : r.1 <;> cases record_type <;> simpa [h, mldRecordTypeOf] using hpost

/-! ## Part 3. Multicast group & source predicates (RFC 2236 §§2.4, 6; RFC 3810 §§5.2.13, 6) -/

private theorem is_reportable_group4_spec (group : U32) :
    multicast.is_reportable_group4 group ⦃ b => b = true ↔ igmpReportableGroup group.bv ⦄ := by
  unfold multicast.is_reportable_group4 igmpReportableGroup MulticastWire.v4IsMulticast
  step as ⟨i, hi, _⟩
  have hiv : i.val = group.val / 2 ^ 28 := by rw [hi, Nat.shiftRight_eq_div_pow]
  simp only [WP.spec_ok, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hbv : group.bv.toNat = group.val := rfl
  rw [hbv]
  constructor
  · rintro ⟨h14, hne⟩
    refine ⟨by rw [← hiv, h14]; rfl, fun heq => hne ?_⟩
    apply UScalar.eq_of_val_eq
    have := congrArg BitVec.toNat heq
    rw [← igmp_all_hosts_bv] at this
    exact this
  · rintro ⟨h14, hne⟩
    refine ⟨UScalar.eq_of_val_eq (by rw [hiv, h14]; rfl), fun heq => hne ?_⟩
    rw [heq, igmp_all_hosts_bv]

/-- RFC 2236 §§2.4, 6: `multicast.is_reportable_group4` returns `true` iff
`group` satisfies `igmpReportableGroup` (Class D multicast `224.0.0.0/4`,
excluding all-systems `224.0.0.1`). -/
theorem is_reportable_group4_rfc (group : U32) :
    ∃ b, multicast.is_reportable_group4 group = ok b ∧
      (b = true ↔ igmpReportableGroup group.bv) :=
  ok_of_spec (is_reportable_group4_spec group)

private theorem is_reportable_group6_spec (group : U128) :
    multicast.is_reportable_group6 group ⦃ b => b = true ↔ mldReportableGroup group.bv ⦄ := by
  unfold multicast.is_reportable_group6 mldReportableGroup
    MulticastWire.v6IsMulticast MulticastWire.v6MulticastScope
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  simp only [lift, bind_ok, WP.spec_ok, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hiv : i.val = group.val / 2 ^ 120 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have hi1v : i1.val = group.val / 2 ^ 112 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  set scope : U8 := UScalar.cast .U8 i1 &&& 15#u8
  have hscope : scope.val = (group.val / 2 ^ 112) % 16 := by
    show (UScalar.cast .U8 i1 &&& 15#u8).val = _
    rw [UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, UScalar.cast_val_eq,
      show 2 ^ UScalarTy.U8.numBits = 256 from rfl, hi1v]
    omega
  have hbv : group.bv.toNat = group.val := rfl
  rw [hbv]
  constructor
  · rintro ⟨⟨h255, hsc⟩, hne⟩
    refine ⟨by rw [← hiv, h255]; rfl, fun heq => hne ?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      have := congrArg BitVec.toNat heq
      rw [← mld_all_nodes_bv] at this
      exact this
    · have : 2 ≤ scope.val := by scalar_tac
      omega
  · rintro ⟨h255, hne, hsc⟩
    refine ⟨⟨UScalar.eq_of_val_eq (by rw [hiv, h255]; rfl), by scalar_tac⟩, fun heq => hne ?_⟩
    rw [heq, mld_all_nodes_bv]

/-- RFC 3810 §6: `multicast.is_reportable_group6` returns `true` iff `group`
satisfies `mldReportableGroup` (multicast `ff00::/8`, scope ≥ 2, excluding
link-local all-nodes `ff02::1`). -/
theorem is_reportable_group6_rfc (group : U128) :
    ∃ b, multicast.is_reportable_group6 group = ok b ∧
      (b = true ↔ mldReportableGroup group.bv) :=
  ok_of_spec (is_reportable_group6_spec group)

private theorem is_link_local6_spec (addr : U128) :
    multicast.is_link_local6 addr ⦃ b => b = true ↔ MulticastWire.v6IsLinkLocal addr.bv.toNat = true ⦄ := by
  unfold multicast.is_link_local6 MulticastWire.v6IsLinkLocal
  step as ⟨i, hi, _⟩
  have hiv : i.val = addr.val / 2 ^ 118 := by rw [hi, Nat.shiftRight_eq_div_pow]
  simp only [WP.spec_ok, decide_eq_true_eq]
  have hbv : addr.bv.toNat = addr.val := rfl
  rw [hbv]
  constructor
  · intro h; rw [← hiv, h]; rfl
  · intro h; exact UScalar.eq_of_val_eq (by rw [hiv, h]; rfl)

private theorem valid_mld_report_source_spec (src : U128) :
    multicast.valid_mld_report_source src ⦃ b => b = true ↔ mldValidReportSource src.bv ⦄ := by
  unfold multicast.valid_mld_report_source mldValidReportSource
  step with is_link_local6_spec src as ⟨b, hb⟩
  simp only [WP.spec_ok, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h0 | hll)
    · exact Or.inr (by rw [h0]; rfl)
    · exact Or.inl (hb.mp hll)
  · rintro (hll | h0)
    · exact Or.inr (hb.mpr hll)
    · exact Or.inl (UScalar.eq_of_val_eq (congrArg BitVec.toNat h0))

/-- RFC 3810 §5.2.13: `multicast.valid_mld_report_source` returns `true` iff
`src` satisfies `mldValidReportSource` (link-local `fe80::/10` or unspecified `::`). -/
theorem valid_mld_report_source_rfc (src : U128) :
    ∃ b, multicast.valid_mld_report_source src = ok b ∧
      (b = true ↔ mldValidReportSource src.bv) :=
  ok_of_spec (valid_mld_report_source_spec src)

/-! ## Part 4. Multicast membership tables (RFC 2236 §§3, 6; RFC 3810 §§3, 6) -/

private theorem mem_take_of_le {α : Type} (l : List α) (m n : Nat) (x : α)
    (hle : m ≤ n) (hx : x ∈ l.take m) : x ∈ l.take n := by
  rw [List.mem_iff_getElem] at hx ⊢
  obtain ⟨k, hk, hget⟩ := hx
  have hkm : k < m := by simp at hk; omega
  have hkl : k < l.length := by simp at hk; omega
  refine ⟨k, by simp; omega, ?_⟩
  simpa [List.getElem_take] using hget

private theorem take_set_append {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    have hkl : k < n + 1 := by simp at hk1; omega
    rw [List.getElem_take, List.getElem_set]
    by_cases hkn : k < n
    · have hne : n ≠ k := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · have hkeq : k = n := by omega
      subst hkeq
      simp only [↓reduceIte]
      rw [List.getElem_append_right (by simp)]
      have hlen : (l.take k).length = k := by simp; omega
      simp [hlen]

private theorem take_set_ge {α : Type} (l : List α) (n i : Nat) (v : α) (h : n ≤ i) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hkn : k < n := by simp at hk1; omega
    rw [List.getElem_take, List.getElem_set, List.getElem_take]
    split_ifs <;> [omega; rfl]

private theorem swap_remove_spec {α : Type} (l : List α) (len idx : Nat) (zero : α)
    (hlen : len ≤ l.length) (hidx : idx < len) (hnodup : (l.take len).Nodup) :
    let last := len - 1
    let l' := (l.set idx l[last]).set last zero
    (l'.take last).Nodup ∧
    ∀ a : α, a ∈ l'.take last ↔ a ∈ l.take len ∧ a ≠ l[idx] := by
  intro last l'
  have hlast_lt : last < l.length := by omega
  have htake_eq : l'.take last = (l.set idx l[last]).take last :=
    take_set_ge (l.set idx l[last]) last last zero (le_refl _)
  have hL_len : (l.take len).length = len := by simp; omega
  have hL'_len : (l'.take last).length = last := by simp [l']; omega
  have hpair := List.pairwise_iff_getElem.mp hnodup
  have hne_of_ne : ∀ i j (hi : i < len) (hj : j < len), i ≠ j → l[i] ≠ l[j] := by
    intro i j hi hj hij
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have := hpair i j (by omega) (by omega) hlt
      simpa [List.getElem_take] using this
    · have := hpair j i (by omega) (by omega) hgt
      simpa [List.getElem_take] using this.symm
  have hget : ∀ k (hk : k < last), (l'.take last)[k]'(by omega) =
      if idx = k then l[last] else l[k] := by
    intro k hk
    have hk' : k < ((l.set idx l[last]).take last).length := by simp; omega
    have e : (l'.take last)[k]'(by omega) = ((l.set idx l[last]).take last)[k]'hk' := by
      simp only [htake_eq]
    rw [e, List.getElem_take, List.getElem_set]
  constructor
  · unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hget i (by omega), hget j (by omega)]
    split_ifs with h1 h2 h3
    · omega
    · exact hne_of_ne last j (by omega) (by omega) (by omega)
    · exact hne_of_ne i last (by omega) (by omega) (by omega)
    · exact hne_of_ne i j (by omega) (by omega) (by omega)
  · intro a
    rw [List.mem_iff_getElem, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, hka⟩
      rw [hget k (by omega)] at hka
      split_ifs at hka with h1
      · refine ⟨⟨last, by omega, by simpa [List.getElem_take] using hka⟩, ?_⟩
        rw [← hka]; exact hne_of_ne last idx (by omega) hidx (by omega)
      · refine ⟨⟨k, by omega, by simpa [List.getElem_take] using hka⟩, ?_⟩
        rw [← hka]; exact hne_of_ne k idx (by omega) hidx (by omega)
    · rintro ⟨⟨k, hk, hka⟩, hne⟩
      have hk_lt : k < len := by omega
      have hka' : l[k] = a := by simpa [List.getElem_take] using hka
      have hk_ne_idx : k ≠ idx := by intro e; subst e; exact hne hka'.symm
      by_cases hk_last : k = last
      · subst hk_last
        have hidx_lt : idx < last := by omega
        refine ⟨idx, by omega, ?_⟩
        rw [hget idx hidx_lt]; simp [hka']
      · refine ⟨k, by omega, ?_⟩
        rw [hget k (by omega)]
        have : idx ≠ k := fun e => hk_ne_idx e.symm
        simp [this, hka']

private theorem u32_mem_bv_iff (l : List U32) (g : U32) :
    g ∈ l ↔ g.bv ∈ l.map UScalar.bv := by
  simp only [List.mem_map]
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨x, hx, hbv⟩
    have : x = g := UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)
    rwa [← this]

private theorem u128_mem_bv_iff (l : List U128) (g : U128) :
    g ∈ l ↔ g.bv ∈ l.map UScalar.bv := by
  simp only [List.mem_map]
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨x, hx, hbv⟩
    have : x = g := UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)
    rwa [← this]

private theorem has_group4_loop_spec (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) :
    ∀ (n : Nat) (at' : Usize) (found : Bool),
      len.val - at'.val ≤ n →
      at'.val ≤ len.val →
      (found = true ↔ group ∈ groups.val.take at'.val) →
      multicast.has_group4_loop groups len group at' found ⦃ b =>
        b = true ↔ group ∈ groups.val.take len.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' found hle hat hinv
    rw [multicast.has_group4_loop]
    have hnotlt : ¬ at' < len := by scalar_tac
    have hcond : ((at' < len) && (¬ found)) = false := by simp [hnotlt]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have heq : at'.val = len.val := by omega
    rw [← heq]; exact hinv
  | succ n ih =>
    intro at' found hle hat hinv
    rw [multicast.has_group4_loop]
    cases found with
    | true =>
      have hcond : ((at' < len) && (¬ true)) = false := by simp
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => mem_take_of_le groups.val at'.val len.val group hat (hinv.mp rfl), fun _ => trivial⟩
    | false =>
      by_cases hlt : at' < len
      · have hltv : at'.val < len.val := by scalar_tac
        have hcond : ((at' < len) && (¬ false)) = true := by simp [hlt]
        rw [hcond]
        simp only [↓reduceIte]
        step as ⟨x, hx⟩
        let found1 : Bool := decide (x = group)
        have hf1 : (if x = group then ok true else ok false) = ok found1 := by
          by_cases he : x = group <;> simp [found1, he]
        rw [hf1, bind_ok]
        step as ⟨at1, hat1⟩
        have hat1_v : at1.val = at'.val + 1 := by scalar_tac
        have hinv1 : found1 = true ↔ group ∈ groups.val.take at1.val := by
          rw [hat1_v, List.take_succ_eq_append_getElem (by show at'.val < groups.length; omega)]
          simp only [found1, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          have hnb : group ∉ groups.val.take at'.val := fun h => by cases hinv.mpr h
          rw [← hx]
          exact ⟨fun h => Or.inr h.symm, fun h => by rcases h with h1 | h2; exact absurd h1 hnb; exact h2.symm⟩
        exact ih at1 found1 (by omega) (by omega) hinv1
      · have hcond : ((at' < len) && (¬ false)) = false := by simp [hlt]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have heq : at'.val = len.val := by scalar_tac
        rw [← heq]; simpa using hinv

private theorem has_group4_spec (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) :
    multicast.has_group4 groups len group ⦃ b =>
      b = true ↔ group ∈ groups.val.take len.val ⦄ := by
  unfold multicast.has_group4
  exact has_group4_loop_spec groups len group hlen len.val 0#usize false
    (by simp) (by simp) (by simp)

/-- RFC 2236 §6 (`Igmp2HostFilter`): `multicast.has_group4` returns `true` iff
`group` is in the active IPv4 membership table, matching the host multicast
filter together with the permanent all-systems group `224.0.0.1`. -/
theorem has_group4_rfc (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) :
    ∃ b, multicast.has_group4 groups len group = ok b ∧
      (b = true ↔ group.bv ∈ (groups.val.take len.val).map UScalar.bv) ∧
      ((group.bv = igmpAllSystems ∨ (MulticastWire.v4IsMulticast group.bv ∧ b = true)) ↔
        Igmp2HostFilter (fun g => g ∈ (groups.val.take len.val).map UScalar.bv) group.bv) := by
  obtain ⟨b, hb, hmem⟩ := ok_of_spec (has_group4_spec groups len group hlen)
  have hbv : b = true ↔ group.bv ∈ (groups.val.take len.val).map UScalar.bv :=
    hmem.trans (u32_mem_bv_iff _ _)
  refine ⟨b, hb, hbv, ?_⟩
  unfold Igmp2HostFilter
  rw [hbv]

/-- RFC 2236 §§3, 6 (`Igmp2JoinTransition`): `multicast.join_group4` adds a
reportable IPv4 multicast group to the table (preserving `Nodup` and existing
memberships), is idempotent on already-joined groups, and refuses non-reportable
groups (including `224.0.0.1`) or full tables without modifying state. -/
theorem join_group4_rfc (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) :
    ∃ r, multicast.join_group4 groups len group = ok r ∧
      match r.1 with
      | true =>
        r.2.1.length = groups.length ∧
        r.2.2.val ≤ r.2.1.length ∧
        ((groups.val.take len.val).Nodup → (r.2.1.val.take r.2.2.val).Nodup) ∧
        Igmp2JoinTransition
          (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
          (fun a => a ∈ (r.2.1.val.take r.2.2.val).map UScalar.bv)
          group.bv
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ igmpReportableGroup group.bv ∨
          (len.val = groups.length ∧ group.bv ∉ (groups.val.take len.val).map UScalar.bv)) := by
  have hspec : multicast.join_group4 groups len group ⦃ r =>
      match r.1 with
      | true =>
        r.2.1.length = groups.length ∧
        r.2.2.val ≤ r.2.1.length ∧
        ((groups.val.take len.val).Nodup → (r.2.1.val.take r.2.2.val).Nodup) ∧
        Igmp2JoinTransition
          (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
          (fun a => a ∈ (r.2.1.val.take r.2.2.val).map UScalar.bv)
          group.bv
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ igmpReportableGroup group.bv ∨
          (len.val = groups.length ∧ group.bv ∉ (groups.val.take len.val).map UScalar.bv)) ⦄ := by
    unfold multicast.join_group4
    step with is_reportable_group4_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : igmpReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      step with has_group4_spec groups len group hlen as ⟨bhas, hbhas⟩
      cases bhas with
      | true =>
        simp only [↓reduceIte, WP.spec_ok]
        have hmem_bv : group.bv ∈ (groups.val.take len.val).map UScalar.bv :=
          (u32_mem_bv_iff _ _).mp (hbhas.mp rfl)
        refine ⟨trivial, hlen, id, hrep, fun a => ?_⟩
        exact ⟨Or.inl, fun h => by rcases h with h1 | rfl; exact h1; exact hmem_bv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotmem : group ∉ groups.val.take len.val := fun h => by cases hbhas.mpr h
        have hnotmem_bv : group.bv ∉ (groups.val.take len.val).map UScalar.bv :=
          fun h => hnotmem ((u32_mem_bv_iff _ _).mpr h)
        by_cases hfull : len ≥ Slice.len groups
        · simp only [hfull, ↓reduceIte, WP.spec_ok]
          have heq : len.val = groups.length := by scalar_tac
          exact ⟨trivial, trivial, Or.inr ⟨heq, hnotmem_bv⟩⟩
        · have hlt : len.val < groups.length := by scalar_tac
          simp only [hfull, ↓reduceIte]
          step as ⟨groups1, hgroups1⟩
          step as ⟨len1, hlen1⟩
          have hlen1_v : len1.val = len.val + 1 := by scalar_tac
          have hg1_val : groups1.val = groups.val.set len.val group := by
            rw [hgroups1, Slice.set_val_eq]
          have hg1_len : groups1.length = groups.length := by
            show groups1.val.length = groups.val.length
            rw [hg1_val, List.length_set]
          have htake : groups1.val.take len1.val = groups.val.take len.val ++ [group] := by
            rw [hg1_val, hlen1_v]
            exact take_set_append groups.val len.val group (by show len.val < groups.length; omega)
          refine ⟨hg1_len, by omega, ?_, hrep, fun a => ?_⟩
          · intro hnd
            rw [htake, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
            simp only [List.mem_singleton] at hy
            subst hy; subst heq
            exact hnotmem hx
          · dsimp only
            rw [htake, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  exact ok_of_spec hspec

private theorem leave_group4_loop_true (groups : Slice U32) (len : Usize) (group : U32)
    (at' : Usize) :
    multicast.leave_group4_loop groups len group at' true = ok (true, groups, len) := by
  rw [multicast.leave_group4_loop]
  simp

private theorem leave_group4_loop_false (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) (hnodup : (groups.val.take len.val).Nodup) :
    ∀ (n : Nat) (at' : Usize),
      len.val - at'.val ≤ n →
      at'.val ≤ len.val →
      group ∉ groups.val.take at'.val →
      multicast.leave_group4_loop groups len group at' false ⦃ r =>
        match r.1 with
        | true =>
          r.2.1.length = groups.length ∧
          r.2.2.val ≤ r.2.1.length ∧
          (r.2.1.val.take r.2.2.val).Nodup ∧
          ∀ a : U32, a ∈ r.2.1.val.take r.2.2.val ↔ a ∈ groups.val.take len.val ∧ a ≠ group
        | false =>
          r.2.1 = groups ∧ r.2.2 = len ∧ group ∉ groups.val.take len.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' hle hat hnb
    rw [multicast.leave_group4_loop]
    have hnotlt : ¬ at' < len := by scalar_tac
    have hcond : ((at' < len) && (¬ false)) = false := by simp [hnotlt]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have heq : at'.val = len.val := by omega
    rw [← heq]; exact ⟨trivial, trivial, hnb⟩
  | succ n ih =>
    intro at' hle hat hnb
    rw [multicast.leave_group4_loop]
    by_cases hlt : at' < len
    · have hltv : at'.val < len.val := by scalar_tac
      have hcond : ((at' < len) && (¬ false)) = true := by simp [hlt]
      rw [hcond]
      simp only [↓reduceIte]
      step as ⟨x, hx⟩
      by_cases heq : x = group
      · simp only [heq, ↓reduceIte]
        step as ⟨last, hlast⟩
        step as ⟨xlast, hxlast⟩
        step as ⟨groups1, hgroups1⟩
        have hg1_val : groups1.val = groups.val.set at'.val xlast := by
          rw [hgroups1, Slice.set_val_eq]
        have hg1_len : groups1.length = groups.length := by
          show groups1.val.length = groups.val.length
          rw [hg1_val, List.length_set]
        step as ⟨s, hs⟩
        rw [leave_group4_loop_true, WP.spec_ok]
        dsimp only
        have hgv : groups.val.length = groups.length := rfl
        have hlast_eq : last.val = len.val - 1 := by scalar_tac
        have hlast_lt : len.val - 1 < groups.val.length := by omega
        have hxlast' : xlast = groups.val[len.val - 1]'hlast_lt := by
          rw [hxlast]
          exact congrArg (fun k : { k : Nat // k < groups.val.length } => groups.val[k.1]'k.2)
            (Subtype.ext hlast_eq :
              (⟨last.val, by omega⟩ : { k : Nat // k < groups.val.length }) = ⟨len.val - 1, hlast_lt⟩)
        have hs_val : s.val = (groups.val.set at'.val (groups.val[len.val - 1]'hlast_lt)).set (len.val - 1) multicast.NO_GROUP4 := by
          rw [hs, Slice.set_val_eq, hg1_val, hxlast', hlast_eq]
        have hs_len : s.length = groups.length := by
          show s.val.length = groups.val.length
          rw [hs_val, List.length_set, List.length_set]
        have hsr := swap_remove_spec groups.val len.val at'.val multicast.NO_GROUP4 hlen hltv hnodup
        have hidx_eq : groups.val[at'.val] = group := by rw [← hx, heq]
        refine ⟨hs_len, by omega, ?_, ?_⟩
        · rw [hs_val, hlast_eq]; exact hsr.1
        · intro a
          rw [hs_val, hlast_eq, ← hidx_eq]; exact hsr.2 a
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        have hat1_v : at1.val = at'.val + 1 := by scalar_tac
        have hnb1 : group ∉ groups.val.take at1.val := by
          rw [hat1_v, List.take_succ_eq_append_getElem (by show at'.val < groups.length; omega)]
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hnb, fun h => heq (by rw [hx, h])⟩
        exact ih at1 (by omega) (by omega) hnb1
    · have hcond : ((at' < len) && (¬ false)) = false := by simp [hlt]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have heq : at'.val = len.val := by scalar_tac
      rw [← heq]; exact ⟨trivial, trivial, hnb⟩

/-- RFC 2236 §§3, 6 (`Igmp2LeaveTransition`): `multicast.leave_group4` removes a
reportable IPv4 multicast group from a duplicate-free table (preserving `Nodup`
and all other memberships), and returns `false` without modifying state for
non-reportable groups (including `224.0.0.1`) or absent groups. -/
theorem leave_group4_rfc (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length)
    (hnodup : (groups.val.take len.val).Nodup) :
    ∃ r, multicast.leave_group4 groups len group = ok r ∧
      match r.1 with
      | true =>
        r.2.1.length = groups.length ∧
        r.2.2.val ≤ r.2.1.length ∧
        (r.2.1.val.take r.2.2.val).Nodup ∧
        Igmp2LeaveTransition
          (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
          (fun a => a ∈ (r.2.1.val.take r.2.2.val).map UScalar.bv)
          group.bv
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ igmpReportableGroup group.bv ∨ group.bv ∉ (groups.val.take len.val).map UScalar.bv) := by
  have hspec : multicast.leave_group4 groups len group ⦃ r =>
      match r.1 with
      | true =>
        r.2.1.length = groups.length ∧
        r.2.2.val ≤ r.2.1.length ∧
        (r.2.1.val.take r.2.2.val).Nodup ∧
        Igmp2LeaveTransition
          (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
          (fun a => a ∈ (r.2.1.val.take r.2.2.val).map UScalar.bv)
          group.bv
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ igmpReportableGroup group.bv ∨ group.bv ∉ (groups.val.take len.val).map UScalar.bv) ⦄ := by
    unfold multicast.leave_group4
    step with is_reportable_group4_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : igmpReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      apply WP.spec_mono (leave_group4_loop_false groups len group hlen hnodup len.val 0#usize
        (by simp) (by simp) (by simp))
      rintro ⟨b, groups', len'⟩ hpost
      cases b with
      | false =>
        dsimp only at hpost ⊢
        obtain ⟨rfl, rfl, hnm⟩ := hpost
        exact ⟨rfl, rfl, Or.inr (fun h => hnm ((u32_mem_bv_iff _ _).mpr h))⟩
      | true =>
        dsimp only at hpost ⊢
        obtain ⟨hl, hle, hnd, hall⟩ := hpost
        refine ⟨hl, hle, hnd, hrep, fun a => ?_⟩
        dsimp only
        let u : U32 := ⟨a⟩
        have hu : u.bv = a := rfl
        rw [← hu, ← u32_mem_bv_iff, ← u32_mem_bv_iff, hall u]
        constructor
        · rintro ⟨hm, hne⟩
          exact ⟨hm, fun heq => hne (UScalar.eq_of_val_eq (congrArg BitVec.toNat heq))⟩
        · rintro ⟨hm, hne⟩
          exact ⟨hm, fun heq => hne (by rw [heq])⟩
  exact ok_of_spec hspec

private theorem has_group6_loop_spec (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) :
    ∀ (n : Nat) (at' : Usize) (found : Bool),
      len.val - at'.val ≤ n →
      at'.val ≤ len.val →
      (found = true ↔ group ∈ groups.val.take at'.val) →
      multicast.has_group6_loop groups len group at' found ⦃ b =>
        b = true ↔ group ∈ groups.val.take len.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' found hle hat hinv
    rw [multicast.has_group6_loop]
    have hnotlt : ¬ at' < len := by scalar_tac
    have hcond : ((at' < len) && (¬ found)) = false := by simp [hnotlt]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have heq : at'.val = len.val := by omega
    rw [← heq]; exact hinv
  | succ n ih =>
    intro at' found hle hat hinv
    rw [multicast.has_group6_loop]
    cases found with
    | true =>
      have hcond : ((at' < len) && (¬ true)) = false := by simp
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => mem_take_of_le groups.val at'.val len.val group hat (hinv.mp rfl), fun _ => trivial⟩
    | false =>
      by_cases hlt : at' < len
      · have hltv : at'.val < len.val := by scalar_tac
        have hcond : ((at' < len) && (¬ false)) = true := by simp [hlt]
        rw [hcond]
        simp only [↓reduceIte]
        step as ⟨x, hx⟩
        let found1 : Bool := decide (x = group)
        have hf1 : (if x = group then ok true else ok false) = ok found1 := by
          by_cases he : x = group <;> simp [found1, he]
        rw [hf1, bind_ok]
        step as ⟨at1, hat1⟩
        have hat1_v : at1.val = at'.val + 1 := by scalar_tac
        have hinv1 : found1 = true ↔ group ∈ groups.val.take at1.val := by
          rw [hat1_v, List.take_succ_eq_append_getElem (by show at'.val < groups.length; omega)]
          simp only [found1, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          have hnb : group ∉ groups.val.take at'.val := fun h => by cases hinv.mpr h
          rw [← hx]
          exact ⟨fun h => Or.inr h.symm, fun h => by rcases h with h1 | h2; exact absurd h1 hnb; exact h2.symm⟩
        exact ih at1 found1 (by omega) (by omega) hinv1
      · have hcond : ((at' < len) && (¬ false)) = false := by simp [hlt]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have heq : at'.val = len.val := by scalar_tac
        rw [← heq]; simpa using hinv

private theorem has_group6_spec (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) :
    multicast.has_group6 groups len group ⦃ b =>
      b = true ↔ group ∈ groups.val.take len.val ⦄ := by
  unfold multicast.has_group6
  exact has_group6_loop_spec groups len group hlen len.val 0#usize false
    (by simp) (by simp) (by simp)

/-- RFC 3810 §6 (`Mld2HostFilter`): `multicast.has_group6` returns `true` iff
`group` is in the active IPv6 membership table, matching the host multicast
filter together with the permanent link-local all-nodes group `ff02::1`. -/
theorem has_group6_rfc (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) :
    ∃ b, multicast.has_group6 groups len group = ok b ∧
      (b = true ↔ group.bv ∈ (groups.val.take len.val).map UScalar.bv) ∧
      ((group.bv = mldAllNodes ∨ (MulticastWire.v6IsMulticast group.bv.toNat = true ∧ b = true)) ↔
        Mld2HostFilter (fun g => g ∈ (groups.val.take len.val).map UScalar.bv) group.bv) := by
  obtain ⟨b, hb, hmem⟩ := ok_of_spec (has_group6_spec groups len group hlen)
  have hbv : b = true ↔ group.bv ∈ (groups.val.take len.val).map UScalar.bv :=
    hmem.trans (u128_mem_bv_iff _ _)
  refine ⟨b, hb, hbv, ?_⟩
  unfold Mld2HostFilter
  rw [hbv]

/-- RFC 3810 §§3, 6 (`Mld2JoinTransition`): `multicast.join_group6` adds a
reportable IPv6 multicast group to the table (preserving `Nodup` and existing
memberships), is idempotent on already-joined groups, and refuses non-reportable
groups (including `ff02::1` and scopes 0 and 1) or full tables without
modifying state. -/
theorem join_group6_rfc (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) :
    ∃ r, multicast.join_group6 groups len group = ok r ∧
      match r.1 with
      | true =>
        r.2.1.length = groups.length ∧
        r.2.2.val ≤ r.2.1.length ∧
        ((groups.val.take len.val).Nodup → (r.2.1.val.take r.2.2.val).Nodup) ∧
        Mld2JoinTransition
          (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
          (fun a => a ∈ (r.2.1.val.take r.2.2.val).map UScalar.bv)
          group.bv
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ mldReportableGroup group.bv ∨
          (len.val = groups.length ∧ group.bv ∉ (groups.val.take len.val).map UScalar.bv)) := by
  have hspec : multicast.join_group6 groups len group ⦃ r =>
      match r.1 with
      | true =>
        r.2.1.length = groups.length ∧
        r.2.2.val ≤ r.2.1.length ∧
        ((groups.val.take len.val).Nodup → (r.2.1.val.take r.2.2.val).Nodup) ∧
        Mld2JoinTransition
          (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
          (fun a => a ∈ (r.2.1.val.take r.2.2.val).map UScalar.bv)
          group.bv
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ mldReportableGroup group.bv ∨
          (len.val = groups.length ∧ group.bv ∉ (groups.val.take len.val).map UScalar.bv)) ⦄ := by
    unfold multicast.join_group6
    step with is_reportable_group6_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : mldReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      step with has_group6_spec groups len group hlen as ⟨bhas, hbhas⟩
      cases bhas with
      | true =>
        simp only [↓reduceIte, WP.spec_ok]
        have hmem_bv : group.bv ∈ (groups.val.take len.val).map UScalar.bv :=
          (u128_mem_bv_iff _ _).mp (hbhas.mp rfl)
        refine ⟨trivial, hlen, id, hrep, fun a => ?_⟩
        exact ⟨Or.inl, fun h => by rcases h with h1 | rfl; exact h1; exact hmem_bv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotmem : group ∉ groups.val.take len.val := fun h => by cases hbhas.mpr h
        have hnotmem_bv : group.bv ∉ (groups.val.take len.val).map UScalar.bv :=
          fun h => hnotmem ((u128_mem_bv_iff _ _).mpr h)
        by_cases hfull : len ≥ Slice.len groups
        · simp only [hfull, ↓reduceIte, WP.spec_ok]
          have heq : len.val = groups.length := by scalar_tac
          exact ⟨trivial, trivial, Or.inr ⟨heq, hnotmem_bv⟩⟩
        · have hlt : len.val < groups.length := by scalar_tac
          simp only [hfull, ↓reduceIte]
          step as ⟨groups1, hgroups1⟩
          step as ⟨len1, hlen1⟩
          have hlen1_v : len1.val = len.val + 1 := by scalar_tac
          have hg1_val : groups1.val = groups.val.set len.val group := by
            rw [hgroups1, Slice.set_val_eq]
          have hg1_len : groups1.length = groups.length := by
            show groups1.val.length = groups.val.length
            rw [hg1_val, List.length_set]
          have htake : groups1.val.take len1.val = groups.val.take len.val ++ [group] := by
            rw [hg1_val, hlen1_v]
            exact take_set_append groups.val len.val group (by show len.val < groups.length; omega)
          refine ⟨hg1_len, by omega, ?_, hrep, fun a => ?_⟩
          · intro hnd
            rw [htake, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
            simp only [List.mem_singleton] at hy
            subst hy; subst heq
            exact hnotmem hx
          · dsimp only
            rw [htake, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  exact ok_of_spec hspec

private theorem leave_group6_loop_true (groups : Slice U128) (len : Usize) (group : U128)
    (at' : Usize) :
    multicast.leave_group6_loop groups len group at' true = ok (true, groups, len) := by
  rw [multicast.leave_group6_loop]
  simp

private theorem leave_group6_loop_false (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) (hnodup : (groups.val.take len.val).Nodup) :
    ∀ (n : Nat) (at' : Usize),
      len.val - at'.val ≤ n →
      at'.val ≤ len.val →
      group ∉ groups.val.take at'.val →
      multicast.leave_group6_loop groups len group at' false ⦃ r =>
        match r.1 with
        | true =>
          r.2.1.length = groups.length ∧
          r.2.2.val ≤ r.2.1.length ∧
          (r.2.1.val.take r.2.2.val).Nodup ∧
          ∀ a : U128, a ∈ r.2.1.val.take r.2.2.val ↔ a ∈ groups.val.take len.val ∧ a ≠ group
        | false =>
          r.2.1 = groups ∧ r.2.2 = len ∧ group ∉ groups.val.take len.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' hle hat hnb
    rw [multicast.leave_group6_loop]
    have hnotlt : ¬ at' < len := by scalar_tac
    have hcond : ((at' < len) && (¬ false)) = false := by simp [hnotlt]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have heq : at'.val = len.val := by omega
    rw [← heq]; exact ⟨trivial, trivial, hnb⟩
  | succ n ih =>
    intro at' hle hat hnb
    rw [multicast.leave_group6_loop]
    by_cases hlt : at' < len
    · have hltv : at'.val < len.val := by scalar_tac
      have hcond : ((at' < len) && (¬ false)) = true := by simp [hlt]
      rw [hcond]
      simp only [↓reduceIte]
      step as ⟨x, hx⟩
      by_cases heq : x = group
      · simp only [heq, ↓reduceIte]
        step as ⟨last, hlast⟩
        step as ⟨xlast, hxlast⟩
        step as ⟨groups1, hgroups1⟩
        have hg1_val : groups1.val = groups.val.set at'.val xlast := by
          rw [hgroups1, Slice.set_val_eq]
        have hg1_len : groups1.length = groups.length := by
          show groups1.val.length = groups.val.length
          rw [hg1_val, List.length_set]
        step as ⟨s, hs⟩
        rw [leave_group6_loop_true, WP.spec_ok]
        dsimp only
        have hgv : groups.val.length = groups.length := rfl
        have hlast_eq : last.val = len.val - 1 := by scalar_tac
        have hlast_lt : len.val - 1 < groups.val.length := by omega
        have hxlast' : xlast = groups.val[len.val - 1]'hlast_lt := by
          rw [hxlast]
          exact congrArg (fun k : { k : Nat // k < groups.val.length } => groups.val[k.1]'k.2)
            (Subtype.ext hlast_eq :
              (⟨last.val, by omega⟩ : { k : Nat // k < groups.val.length }) = ⟨len.val - 1, hlast_lt⟩)
        have hs_val : s.val = (groups.val.set at'.val (groups.val[len.val - 1]'hlast_lt)).set (len.val - 1) multicast.NO_GROUP6 := by
          rw [hs, Slice.set_val_eq, hg1_val, hxlast', hlast_eq]
        have hs_len : s.length = groups.length := by
          show s.val.length = groups.val.length
          rw [hs_val, List.length_set, List.length_set]
        have hsr := swap_remove_spec groups.val len.val at'.val multicast.NO_GROUP6 hlen hltv hnodup
        have hidx_eq : groups.val[at'.val] = group := by rw [← hx, heq]
        refine ⟨hs_len, by omega, ?_, ?_⟩
        · rw [hs_val, hlast_eq]; exact hsr.1
        · intro a
          rw [hs_val, hlast_eq, ← hidx_eq]; exact hsr.2 a
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        have hat1_v : at1.val = at'.val + 1 := by scalar_tac
        have hnb1 : group ∉ groups.val.take at1.val := by
          rw [hat1_v, List.take_succ_eq_append_getElem (by show at'.val < groups.length; omega)]
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hnb, fun h => heq (by rw [hx, h])⟩
        exact ih at1 (by omega) (by omega) hnb1
    · have hcond : ((at' < len) && (¬ false)) = false := by simp [hlt]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have heq : at'.val = len.val := by scalar_tac
      rw [← heq]; exact ⟨trivial, trivial, hnb⟩

/-- RFC 3810 §§3, 6 (`Mld2LeaveTransition`): `multicast.leave_group6` removes a
reportable IPv6 multicast group from a duplicate-free table (preserving `Nodup`
and all other memberships), and returns `false` without modifying state for
non-reportable groups (including `ff02::1` and scopes 0 and 1) or absent groups. -/
theorem leave_group6_rfc (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length)
    (hnodup : (groups.val.take len.val).Nodup) :
    ∃ r, multicast.leave_group6 groups len group = ok r ∧
      match r.1 with
      | true =>
        r.2.1.length = groups.length ∧
        r.2.2.val ≤ r.2.1.length ∧
        (r.2.1.val.take r.2.2.val).Nodup ∧
        Mld2LeaveTransition
          (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
          (fun a => a ∈ (r.2.1.val.take r.2.2.val).map UScalar.bv)
          group.bv
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ mldReportableGroup group.bv ∨ group.bv ∉ (groups.val.take len.val).map UScalar.bv) := by
  have hspec : multicast.leave_group6 groups len group ⦃ r =>
      match r.1 with
      | true =>
        r.2.1.length = groups.length ∧
        r.2.2.val ≤ r.2.1.length ∧
        (r.2.1.val.take r.2.2.val).Nodup ∧
        Mld2LeaveTransition
          (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
          (fun a => a ∈ (r.2.1.val.take r.2.2.val).map UScalar.bv)
          group.bv
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ mldReportableGroup group.bv ∨ group.bv ∉ (groups.val.take len.val).map UScalar.bv) ⦄ := by
    unfold multicast.leave_group6
    step with is_reportable_group6_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : mldReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      apply WP.spec_mono (leave_group6_loop_false groups len group hlen hnodup len.val 0#usize
        (by simp) (by simp) (by simp))
      rintro ⟨b, groups', len'⟩ hpost
      cases b with
      | false =>
        dsimp only at hpost ⊢
        obtain ⟨rfl, rfl, hnm⟩ := hpost
        exact ⟨rfl, rfl, Or.inr (fun h => hnm ((u128_mem_bv_iff _ _).mpr h))⟩
      | true =>
        dsimp only at hpost ⊢
        obtain ⟨hl, hle, hnd, hall⟩ := hpost
        refine ⟨hl, hle, hnd, hrep, fun a => ?_⟩
        dsimp only
        let u : U128 := ⟨a⟩
        have hu : u.bv = a := rfl
        rw [← hu, ← u128_mem_bv_iff, ← u128_mem_bv_iff, hall u]
        constructor
        · rintro ⟨hm, hne⟩
          exact ⟨hm, fun heq => hne (UScalar.eq_of_val_eq (congrArg BitVec.toNat heq))⟩
        · rintro ⟨hm, hne⟩
          exact ⟨hm, fun heq => hne (by rw [heq])⟩
  exact ok_of_spec hspec

/-! ## Part 5. Multicast packet encoders (RFC 2236 §§2, 3, 6; RFC 3810 §§3, 5, 6.1, 6.3) -/

/-- RFC 2236 §§2, 3, 6 (`Igmp2JoinReport`, `Igmp2QueryResponse`):
`multicast.write_igmp_report_packet` writes a complete 28-octet IPv4-encapsulated
IGMPv2 Version 2 Membership Report (TTL 1, protocol 2, destination `group`,
encoded V2 Report payload) whenever `group` is reportable and `out.length ≥ 28`,
and otherwise returns `none` leaving `out` unchanged. -/
theorem write_igmp_report_packet_rfc (src group : U32) (out : Slice U8) :
    ∃ r, multicast.write_igmp_report_packet src group out = ok r ∧
      match r.1 with
      | some n =>
        igmpReportableGroup group.bv ∧
        n.val = 28 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ d, Ipv4Encodes d (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take n.val)) ∧
          d.header.src = src.bv ∧
          Igmp2JoinReport group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload ∧
          (∀ (joined : BitVec 32 → Prop) (q : Igmp2Message),
            q.kind = .query → joined group.bv → (q.group = 0#32 ∨ q.group = group.bv) →
            Igmp2QueryResponse joined q group.bv d.header.dst
              d.header.ttl.toNat d.header.protocol.toNat d.payload)
      | none =>
        r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 28) := by
  have hspec : multicast.write_igmp_report_packet src group out ⦃ r =>
      match r.1 with
      | some n =>
        igmpReportableGroup group.bv ∧
        n.val = 28 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ d, Ipv4Encodes d (wire (r.2.val.take n.val)) ∧
          d.header.src = src.bv ∧
          Igmp2JoinReport group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload ∧
          (∀ (joined : BitVec 32 → Prop) (q : Igmp2Message),
            q.kind = .query → joined group.bv → (q.group = 0#32 ∨ q.group = group.bv) →
            Igmp2QueryResponse joined q group.bv d.header.dst
              d.header.ttl.toNat d.header.protocol.toNat d.payload)
      | none =>
        r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 28) ⦄ := by
    have hav : out.val.length = out.length := rfl
    unfold multicast.write_igmp_report_packet
    step with is_reportable_group4_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : igmpReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      have h20 : ipv4.HEADER_MIN.val = 20 := by rw [k_ipv4_hdr_min]; rfl
      obtain ⟨i1, hi1_ok, hi1⟩ := ok_of_spec
        (show multicast.IGMP_PACKET_LEN ⦃ x => x = 28#usize ⦄ by rw [k_igmp_pkt_len, WP.spec_ok])
      rw [hi1_ok, bind_ok]
      have hi1_v : i1.val = 28 := by rw [hi1]; rfl
      by_cases hshort : Slice.len out < i1
      · simp only [hshort, ↓reduceIte, WP.spec_ok]
        exact ⟨trivial, Or.inr (by scalar_tac)⟩
      · have hout28 : 28 ≤ out.length := by scalar_tac
        simp only [hshort, ↓reduceIte]
        step as ⟨s, back, hs, hsl, hback⟩
        have hs8 : s.length = 8 := by scalar_tac
        step with igmp_write_spec s { kind := .V2Report, max_resp_time := 0#u8, group := group }
          as ⟨b1, s1, hwr1⟩
        cases b1 with
        | false =>
          have := hwr1.2
          unfold igmpHeaderLen at this
          omega
        | true =>
          obtain ⟨_, hs1_len, henc_igmp⟩ := hwr1
          have hs1_len8 : s1.length = 8 := by omega
          have hs1_take : s1.val.take igmpHeaderLen = s1.val :=
            List.take_of_length_le (by show s1.length ≤ igmpHeaderLen; unfold igmpHeaderLen; omega)
          simp only [↓reduceIte]
          rw [hs1_take] at henc_igmp
          set out1 := back s1
          have hout1_val : out1.val = out.val.setSlice! 20 s1.val := by
            show (back s1).val = _
            rw [hback, Slice.setSlice!_val, h20]
          have hout1_len : out1.length = out.length := by
            show out1.val.length = out.val.length
            rw [hout1_val, List.length_setSlice!]
          step as ⟨s2, back1, hs2, hs2l, hback1⟩
          have hs2_val : s2.val = out1.val.take 28 := by rw [hi1_v] at hs2; simpa [List.slice] using hs2
          have hs2_len : s2.length = 28 := by scalar_tac
          have hs2_drop : s2.val.drop 20 = s1.val := by
            rw [hs2_val, hout1_val]
            have hs1v : s1.val.length = 8 := hs1_len8
            rw [Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1v]; omega)]
            unfold Ipv4Write.wr
            have h1 : (out.val.take 20).length = 20 := by rw [List.length_take, hav]; omega
            rw [List.take_append_of_le_length (by rw [List.length_append, h1, hs1v]),
              List.take_of_length_le (by rw [List.length_append, h1, hs1v]),
              List.drop_left' h1]
          step with Ipv4Write.ipv4_header_write s2
            { tos := 0#u8, identification := 0#u16, dont_fragment := true,
              ttl := 1#u8, protocol := igmp.PROTOCOL, source := src, destination := group }
            as ⟨b2, s3, hwr2⟩
          cases b2 with
          | false => exact absurd ⟨by omega, by omega⟩ hwr2.2
          | true =>
            obtain ⟨_, _, hs3_len, _, d, hd_enc, _, _, _, _, _, _, _, _, hd_ttl, hd_proto,
              hd_src, hd_dst, _, hd_pay⟩ := hwr2
            simp only [↓reduceIte, WP.spec_ok]
            set out2 := back1 s3
            have hout2_val : out2.val = out1.val.setSlice! 0 s3.val := by
              show (back1 s3).val = _
              rw [hback1]
            have hav1 : out1.val.length = out1.length := rfl
            have hs3v : s3.val.length = 28 := by show s3.length = 28; omega
            have hout2_len : out2.length = out.length := by
              show out2.val.length = out.val.length
              rw [hout2_val, List.length_setSlice!]; exact hout1_len
            have hout2_take : out2.val.take 28 = s3.val := by
              rw [hout2_val, Ipv4Write.setSlice_wr _ _ _ (by rw [hav1, hs3v]; omega),
                Ipv4Write.wr_zero, List.take_left' hs3v]
            have hd_pay' : d.payload = wire s1.val := by
              rw [hd_pay, ← List.map_drop, hs2_drop]
            have hd_src' : d.header.src = src.bv := BitVec.eq_of_toNat_eq hd_src
            have hd_dst' : d.header.dst = group.bv := BitVec.eq_of_toNat_eq hd_dst
            have hd_ttl' : d.header.ttl.toNat = 1 := hd_ttl
            have hd_proto' : d.header.protocol.toNat = igmpProtocol := by
              rw [hd_proto, k_igmp_proto]; rfl
            have henc_pay : Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := group.bv }
                d.payload := by
              rw [hd_pay']; simpa [igmpKindOf] using henc_igmp
            refine ⟨hrep, hi1_v, by omega, hout2_len, d, ?_, hd_src',
              ⟨hrep, hd_dst', hd_ttl', hd_proto', henc_pay⟩,
              fun joined q hqk hjoined hqg =>
                ⟨hqk, hrep, hjoined, hqg, hd_dst', hd_ttl', hd_proto', henc_pay⟩⟩
            rw [hi1_v, hout2_take]
            exact hd_enc
  exact ok_of_spec hspec

/-- RFC 2236 §§2, 3, 6 (`Igmp2LeaveMessage`):
`multicast.write_igmp_leave_packet` writes a complete 28-octet IPv4-encapsulated
IGMPv2 Leave Group message (TTL 1, protocol 2, destination `224.0.0.2`, encoded
Leave payload naming `group`) whenever `group` is reportable and `out.length ≥ 28`,
and otherwise returns `none` leaving `out` unchanged. -/
theorem write_igmp_leave_packet_rfc (src group : U32) (out : Slice U8) :
    ∃ r, multicast.write_igmp_leave_packet src group out = ok r ∧
      match r.1 with
      | some n =>
        igmpReportableGroup group.bv ∧
        n.val = 28 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ d, Ipv4Encodes d (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take n.val)) ∧
          d.header.src = src.bv ∧
          Igmp2LeaveMessage group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload
      | none =>
        r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 28) := by
  have hspec : multicast.write_igmp_leave_packet src group out ⦃ r =>
      match r.1 with
      | some n =>
        igmpReportableGroup group.bv ∧
        n.val = 28 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ d, Ipv4Encodes d (wire (r.2.val.take n.val)) ∧
          d.header.src = src.bv ∧
          Igmp2LeaveMessage group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload
      | none =>
        r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 28) ⦄ := by
    have hav : out.val.length = out.length := rfl
    unfold multicast.write_igmp_leave_packet
    step with is_reportable_group4_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : igmpReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      have h20 : ipv4.HEADER_MIN.val = 20 := by rw [k_ipv4_hdr_min]; rfl
      obtain ⟨i1, hi1_ok, hi1⟩ := ok_of_spec
        (show multicast.IGMP_PACKET_LEN ⦃ x => x = 28#usize ⦄ by rw [k_igmp_pkt_len, WP.spec_ok])
      rw [hi1_ok, bind_ok]
      have hi1_v : i1.val = 28 := by rw [hi1]; rfl
      by_cases hshort : Slice.len out < i1
      · simp only [hshort, ↓reduceIte, WP.spec_ok]
        exact ⟨trivial, Or.inr (by scalar_tac)⟩
      · have hout28 : 28 ≤ out.length := by scalar_tac
        simp only [hshort, ↓reduceIte]
        step as ⟨s, back, hs, hsl, hback⟩
        have hs8 : s.length = 8 := by scalar_tac
        step with igmp_write_spec s { kind := .Leave, max_resp_time := 0#u8, group := group }
          as ⟨b1, s1, hwr1⟩
        cases b1 with
        | false =>
          have := hwr1.2
          unfold igmpHeaderLen at this
          omega
        | true =>
          obtain ⟨_, hs1_len, henc_igmp⟩ := hwr1
          have hs1_len8 : s1.length = 8 := by omega
          have hs1_take : s1.val.take igmpHeaderLen = s1.val :=
            List.take_of_length_le (by show s1.length ≤ igmpHeaderLen; unfold igmpHeaderLen; omega)
          simp only [↓reduceIte]
          rw [hs1_take] at henc_igmp
          set out1 := back s1
          have hout1_val : out1.val = out.val.setSlice! 20 s1.val := by
            show (back s1).val = _
            rw [hback, Slice.setSlice!_val, h20]
          have hout1_len : out1.length = out.length := by
            show out1.val.length = out.val.length
            rw [hout1_val, List.length_setSlice!]
          step as ⟨s2, back1, hs2, hs2l, hback1⟩
          have hs2_val : s2.val = out1.val.take 28 := by rw [hi1_v] at hs2; simpa [List.slice] using hs2
          have hs2_len : s2.length = 28 := by scalar_tac
          have hs2_drop : s2.val.drop 20 = s1.val := by
            rw [hs2_val, hout1_val]
            have hs1v : s1.val.length = 8 := hs1_len8
            rw [Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1v]; omega)]
            unfold Ipv4Write.wr
            have h1 : (out.val.take 20).length = 20 := by rw [List.length_take, hav]; omega
            rw [List.take_append_of_le_length (by rw [List.length_append, h1, hs1v]),
              List.take_of_length_le (by rw [List.length_append, h1, hs1v]),
              List.drop_left' h1]
          step with Ipv4Write.ipv4_header_write s2
            { tos := 0#u8, identification := 0#u16, dont_fragment := true,
              ttl := 1#u8, protocol := igmp.PROTOCOL, source := src, destination := igmp.ALL_ROUTERS }
            as ⟨b2, s3, hwr2⟩
          cases b2 with
          | false => exact absurd ⟨by omega, by omega⟩ hwr2.2
          | true =>
            obtain ⟨_, _, hs3_len, _, d, hd_enc, _, _, _, _, _, _, _, _, hd_ttl, hd_proto,
              hd_src, hd_dst, _, hd_pay⟩ := hwr2
            simp only [↓reduceIte, WP.spec_ok]
            set out2 := back1 s3
            have hout2_val : out2.val = out1.val.setSlice! 0 s3.val := by
              show (back1 s3).val = _
              rw [hback1]
            have hav1 : out1.val.length = out1.length := rfl
            have hs3v : s3.val.length = 28 := by show s3.length = 28; omega
            have hout2_len : out2.length = out.length := by
              show out2.val.length = out.val.length
              rw [hout2_val, List.length_setSlice!]; exact hout1_len
            have hout2_take : out2.val.take 28 = s3.val := by
              rw [hout2_val, Ipv4Write.setSlice_wr _ _ _ (by rw [hav1, hs3v]; omega),
                Ipv4Write.wr_zero, List.take_left' hs3v]
            have hd_pay' : d.payload = wire s1.val := by
              rw [hd_pay, ← List.map_drop, hs2_drop]
            have hd_src' : d.header.src = src.bv := BitVec.eq_of_toNat_eq hd_src
            have hd_dst' : d.header.dst = igmpAllRouters := by
              rw [← igmp_all_routers_bv]
              exact BitVec.eq_of_toNat_eq hd_dst
            have hd_ttl' : d.header.ttl.toNat = 1 := hd_ttl
            have hd_proto' : d.header.protocol.toNat = igmpProtocol := by
              rw [hd_proto, k_igmp_proto]; rfl
            have henc_pay : Igmp2Encodes { kind := .leave, maxRespTime := 0#8, group := group.bv }
                d.payload := by
              rw [hd_pay']; simpa [igmpKindOf] using henc_igmp
            refine ⟨hrep, hi1_v, by omega, hout2_len, d, ?_, hd_src',
              ⟨hrep, hd_dst', hd_ttl', hd_proto', henc_pay⟩⟩
            rw [hi1_v, hout2_take]
            exact hd_enc
  exact ok_of_spec hspec

/-- RFC 3810 §§3, 5, 5.2.13, 5.2.14, 6.1, 6.3 (`Mld2JoinReport`,
`Mld2LeaveReport`, `Mld2QueryResponse`): `multicast.write_mld_report_packet`
writes a complete 68-octet IPv6-encapsulated MLDv2 Version 2 Report (Hop Limit 1,
Next Header 58, destination `ff02::16`, valid Report source, single-record MLDv2
payload) whenever `group` is reportable, `src` is a valid Report source, and
`out.length ≥ 68`, and otherwise returns `none` leaving `out` unchanged. -/
theorem write_mld_report_packet_rfc (cfg : Ipv6Config) (src group : U128)
    (record_type : mld.RecordType) (out : Slice U8) :
    ∃ r, multicast.write_mld_report_packet src group record_type out = ok r ∧
      match r.1 with
      | some n =>
        mldReportableGroup group.bv ∧
        mldValidReportSource src.bv ∧
        n.val = 68 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ p, Ipv6Encodes cfg p (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take n.val)) ∧
          p.header.src = src.bv ∧
          p.header.dst = mldAllMldv2Routers ∧
          p.header.hopLimit.toNat = 1 ∧
          p.header.nextHeader.toNat = MulticastWire.nhIcmpv6 ∧
          Mld2SingleReportEncodes p.header.src p.header.dst
            { recordType := match record_type with
                | .ModeIsInclude => .modeIsInclude
                | .ModeIsExclude => .modeIsExclude
                | .ChangeToInclude => .changeToInclude
                | .ChangeToExclude => .changeToExclude
                | .AllowNewSources => .allowNewSources
                | .BlockOldSources => .blockOldSources
              multicastAddress := group.bv } p.body ∧
          (record_type = .ChangeToExclude →
            Mld2JoinReport p.header.src p.header.dst group.bv
              p.header.hopLimit.toNat p.header.nextHeader.toNat p.body) ∧
          (record_type = .ChangeToInclude →
            Mld2LeaveReport p.header.src p.header.dst group.bv
              p.header.hopLimit.toNat p.header.nextHeader.toNat p.body) ∧
          (record_type = .ModeIsExclude →
            ∀ (joined : BitVec 128 → Prop) (qSrc : BitVec 128) (qHopLimit : Nat) (q : Mld2Query),
              MulticastWire.v6IsLinkLocal qSrc.toNat = true → qHopLimit = 1 → joined group.bv →
              ((q.multicastAddress = 0#128 ∧ q.numSources = 0#16) ∨ q.multicastAddress = group.bv) →
              Mld2QueryResponse joined qSrc qHopLimit q p.header.src p.header.dst group.bv
                p.header.hopLimit.toNat p.header.nextHeader.toNat p.body)
      | none =>
        r.2 = out ∧
        (¬ mldReportableGroup group.bv ∨ ¬ mldValidReportSource src.bv ∨ out.length < 68) := by
  have hspec : multicast.write_mld_report_packet src group record_type out ⦃ r =>
      match r.1 with
      | some n =>
        mldReportableGroup group.bv ∧
        mldValidReportSource src.bv ∧
        n.val = 68 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ p, Ipv6Encodes cfg p (wire (r.2.val.take n.val)) ∧
          p.header.src = src.bv ∧
          p.header.dst = mldAllMldv2Routers ∧
          p.header.hopLimit.toNat = 1 ∧
          p.header.nextHeader.toNat = MulticastWire.nhIcmpv6 ∧
          Mld2SingleReportEncodes p.header.src p.header.dst
            { recordType := mldRecordTypeOf record_type, multicastAddress := group.bv } p.body ∧
          (record_type = .ChangeToExclude →
            Mld2JoinReport p.header.src p.header.dst group.bv
              p.header.hopLimit.toNat p.header.nextHeader.toNat p.body) ∧
          (record_type = .ChangeToInclude →
            Mld2LeaveReport p.header.src p.header.dst group.bv
              p.header.hopLimit.toNat p.header.nextHeader.toNat p.body) ∧
          (record_type = .ModeIsExclude →
            ∀ (joined : BitVec 128 → Prop) (qSrc : BitVec 128) (qHopLimit : Nat) (q : Mld2Query),
              MulticastWire.v6IsLinkLocal qSrc.toNat = true → qHopLimit = 1 → joined group.bv →
              ((q.multicastAddress = 0#128 ∧ q.numSources = 0#16) ∨ q.multicastAddress = group.bv) →
              Mld2QueryResponse joined qSrc qHopLimit q p.header.src p.header.dst group.bv
                p.header.hopLimit.toNat p.header.nextHeader.toNat p.body)
      | none =>
        r.2 = out ∧
        (¬ mldReportableGroup group.bv ∨ ¬ mldValidReportSource src.bv ∨ out.length < 68) ⦄ := by
    have hav : out.val.length = out.length := rfl
    unfold multicast.write_mld_report_packet
    step with is_reportable_group6_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : mldReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      step with valid_mld_report_source_spec src as ⟨bsrc, hbsrc⟩
      cases bsrc with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨trivial, Or.inr (Or.inl (fun h => by cases hbsrc.mpr h))⟩
      | true =>
        have hsrc : mldValidReportSource src.bv := hbsrc.mp rfl
        simp only [↓reduceIte]
        have h40 : ipv6.HEADER.val = 40 := by rw [k_ipv6_hdr]; rfl
        obtain ⟨i1, hi1_ok, hi1⟩ := ok_of_spec
          (show multicast.MLD_REPORT_PACKET_LEN ⦃ x => x = 68#usize ⦄ by rw [k_mld_pkt_len, WP.spec_ok])
        rw [hi1_ok, bind_ok]
        have hi1_v : i1.val = 68 := by rw [hi1]; rfl
        by_cases hshort : Slice.len out < i1
        · simp only [hshort, ↓reduceIte, WP.spec_ok]
          exact ⟨trivial, Or.inr (Or.inr (by scalar_tac))⟩
        · have hout68 : 68 ≤ out.length := by scalar_tac
          simp only [hshort, ↓reduceIte]
          step as ⟨s, back, hs, hsl, hback⟩
          have hs28 : s.length = 28 := by scalar_tac
          step with mld_write_report_single_spec src mld.ALL_MLDV2_ROUTERS
            { record_type := record_type, multicast_address := group } s
            as ⟨b2, s1, hwr1⟩
          cases b2 with
          | false =>
            have := hwr1.2
            unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen at this
            omega
          | true =>
            obtain ⟨_, hs1_len, henc_mld⟩ := hwr1
            have hs1_len28 : s1.length = 28 := by omega
            have hs1_take : s1.val.take mldSingleReportLen = s1.val :=
              List.take_of_length_le (by show s1.length ≤ mldSingleReportLen; unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; omega)
            simp only [↓reduceIte]
            rw [hs1_take] at henc_mld
            set out1 := back s1
            have hout1_val : out1.val = out.val.setSlice! 40 s1.val := by
              show (back s1).val = _
              rw [hback, Slice.setSlice!_val, h40]
            have hout1_len : out1.length = out.length := by
              show out1.val.length = out.val.length
              rw [hout1_val, List.length_setSlice!]
            step as ⟨s2, back1, hs2, hs2l, hback1⟩
            have hs2_val : s2.val = out1.val.take 68 := by rw [hi1_v] at hs2; simpa [List.slice] using hs2
            have hs2_len : s2.length = 68 := by scalar_tac
            have hs2_drop : s2.val.drop 40 = s1.val := by
              rw [hs2_val, hout1_val]
              have hs1v : s1.val.length = 28 := hs1_len28
              rw [Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1v]; omega)]
              unfold Ipv4Write.wr
              have h1 : (out.val.take 40).length = 40 := by rw [List.length_take, hav]; omega
              rw [List.take_append_of_le_length (by rw [List.length_append, h1, hs1v]),
                List.take_of_length_le (by rw [List.length_append, h1, hs1v]),
                List.drop_left' h1]
            step with Ipv6Write.ipv6_header_write cfg s2
              { traffic_class := 0#u8, flow_label := 0#u32, next_header := ipv6.ICMPV6,
                hop_limit := 1#u8, source := src, destination := mld.ALL_MLDV2_ROUTERS }
              as ⟨b3, s3, hwr2⟩
            cases b3 with
            | false =>
              exact absurd ⟨by omega, by omega, by scalar_tac⟩ hwr2.2
            | true =>
              obtain ⟨_, _, _, hs3_len, _, _, _, _, _, _, _, _, _, hp_fn⟩ := hwr2
              obtain ⟨p, hp_enc, _, _, _, hp_nh, hp_hl, hp_src, hp_dst, _, _, hp_body⟩ :=
                hp_fn
                  (Or.inl (by rw [k_ipv6_icmpv6]; rfl))
                  (by rw [k_ipv6_icmpv6]; decide)
                  (by rw [k_ipv6_icmpv6]; decide)
                  (by rw [k_ipv6_icmpv6]; decide)
                  (by rw [k_ipv6_icmpv6]; decide)
                  (by rw [k_ipv6_icmpv6]; decide)
                  (by rw [k_ipv6_icmpv6]; decide)
                  (by rw [k_ipv6_icmpv6]; decide)
                  (by rw [k_ipv6_icmpv6]; decide)
              simp only [↓reduceIte, WP.spec_ok]
              set out2 := back1 s3
              have hout2_val : out2.val = out1.val.setSlice! 0 s3.val := by
                show (back1 s3).val = _
                rw [hback1]
              have hav1 : out1.val.length = out1.length := rfl
              have hs3v : s3.val.length = 68 := by show s3.length = 68; omega
              have hout2_len : out2.length = out.length := by
                show out2.val.length = out.val.length
                rw [hout2_val, List.length_setSlice!]; exact hout1_len
              have hout2_take : out2.val.take 68 = s3.val := by
                rw [hout2_val, Ipv4Write.setSlice_wr _ _ _ (by rw [hav1, hs3v]; omega),
                  Ipv4Write.wr_zero, List.take_left' hs3v]
              have hp_body' : p.body = wire s1.val := by
                rw [hp_body, ← List.map_drop, hs2_drop]
              have hp_src' : p.header.src = src.bv := BitVec.eq_of_toNat_eq hp_src
              have hp_dst' : p.header.dst = mldAllMldv2Routers := by
                rw [← mld_all_routers_bv]
                exact BitVec.eq_of_toNat_eq hp_dst
              have hp_hl' : p.header.hopLimit.toNat = 1 := hp_hl
              have hp_nh' : p.header.nextHeader.toNat = MulticastWire.nhIcmpv6 := by
                rw [hp_nh, k_ipv6_icmpv6]; rfl
              have henc_body : Mld2SingleReportEncodes p.header.src p.header.dst
                  { recordType := mldRecordTypeOf record_type, multicastAddress := group.bv } p.body := by
                rw [hp_src', hp_dst', hp_body', ← mld_all_routers_bv]
                exact henc_mld
              refine ⟨hrep, hsrc, hi1_v, by omega, hout2_len, p, ?_, hp_src', hp_dst', hp_hl', hp_nh',
                henc_body, ?_, ?_, ?_⟩
              · rw [hi1_v, hout2_take]
                exact hp_enc
              · intro hrt; subst hrt
                exact ⟨hrep, by rwa [hp_src'], hp_dst', hp_hl', hp_nh', henc_body⟩
              · intro hrt; subst hrt
                exact ⟨hrep, by rwa [hp_src'], hp_dst', hp_hl', hp_nh', henc_body⟩
              · intro hrt joined qSrc qHopLimit q hqSrc hqHl hjoined hqm
                subst hrt
                exact ⟨hqSrc, hqHl, hrep, hjoined, hqm, by rwa [hp_src'], hp_dst', hp_hl', hp_nh',
                  henc_body⟩
  obtain ⟨r, hr, hpost⟩ := ok_of_spec hspec
  refine ⟨r, hr, ?_⟩
  cases h : r.1 <;> cases record_type <;> simpa [h, mldRecordTypeOf] using hpost

#print axioms igmp_decode_rfc
#print axioms igmp_write_rfc
#print axioms mld_max_response_delay_rfc
#print axioms mld_decode_query_rfc
#print axioms mld_decode_report_single_rfc
#print axioms mld_write_report_single_rfc
#print axioms is_reportable_group4_rfc
#print axioms is_reportable_group6_rfc
#print axioms valid_mld_report_source_rfc
#print axioms has_group4_rfc
#print axioms join_group4_rfc
#print axioms leave_group4_rfc
#print axioms has_group6_rfc
#print axioms join_group6_rfc
#print axioms leave_group6_rfc
#print axioms write_igmp_report_packet_rfc
#print axioms write_igmp_leave_packet_rfc
#print axioms write_mld_report_packet_rfc

end IpLayerMulticast
