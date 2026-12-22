import FictionetLayerIp
import Ip.Facts.Multicast
import Ipv6Write

/-! # IPv4 IGMPv2 (RFC 2236) and IPv6 MLDv2 (RFC 3810) verification

This file: `ok_of_spec`, `u8_lt`, `u16_lt`, `u32_lt`, `u128_lt`, `bv8_ofNat_val`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerMulticast
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Basic scalar, BitVec, constant, and wire helpers -/

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem u8_lt (x : U8) : x.val < 256 := by scalar_tac

theorem u16_lt (x : U16) : x.val < 65536 := by scalar_tac

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by scalar_tac

theorem u128_lt (x : U128) : x.val < 2 ^ 128 := by scalar_tac

theorem bv8_ofNat_val (x : U8) : BitVec.ofNat 8 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt x)]
  rfl

theorem bv16_ofNat_val (x : U16) : BitVec.ofNat 16 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u16_lt x)]
  rfl

theorem bv32_ofNat_val (x : U32) : BitVec.ofNat 32 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt x)]
  rfl

theorem bv128_ofNat_val (x : U128) : BitVec.ofNat 128 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u128_lt x)]
  rfl

theorem k_igmp_hdr : igmp.HEADER_LEN = 8#usize := by unfold igmp.HEADER_LEN; rfl

theorem k_igmp_proto : igmp.PROTOCOL = 2#u8 := by unfold igmp.PROTOCOL; rfl

private theorem k_igmp_all_hosts : igmp.ALL_HOSTS = 3758096385#u32 := by
  unfold igmp.ALL_HOSTS; rfl

private theorem k_igmp_all_routers : igmp.ALL_ROUTERS = 3758096386#u32 := by
  unfold igmp.ALL_ROUTERS; rfl

private theorem k_igmp_query : igmp.QUERY = 17#u8 := by unfold igmp.QUERY; rfl

private theorem k_igmp_v1 : igmp.V1_REPORT = 18#u8 := by unfold igmp.V1_REPORT; rfl

private theorem k_igmp_v2 : igmp.V2_REPORT = 22#u8 := by unfold igmp.V2_REPORT; rfl

private theorem k_igmp_leave : igmp.LEAVE = 23#u8 := by unfold igmp.LEAVE; rfl

theorem k_mld_query_type : mld.QUERY_TYPE = 130#u8 := by unfold mld.QUERY_TYPE; rfl

theorem k_mld_v2_report_type : mld.V2_REPORT_TYPE = 143#u8 := by
  unfold mld.V2_REPORT_TYPE; rfl

theorem k_mld_query_min : mld.QUERY_MIN_LEN = 28#usize := by
  unfold mld.QUERY_MIN_LEN; rfl

theorem k_mld_single_report : mld.SINGLE_REPORT_LEN = 28#usize := by
  unfold mld.SINGLE_REPORT_LEN; rfl

private theorem k_mld_all_nodes :
    mld.ALL_NODES = 338963523518870617245727861364146307073#u128 := by
  unfold mld.ALL_NODES; rfl

private theorem k_mld_all_routers :
    mld.ALL_MLDV2_ROUTERS = 338963523518870617245727861364146307094#u128 := by
  unfold mld.ALL_MLDV2_ROUTERS; rfl

theorem k_ipv4_hdr_min : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl

theorem k_ipv6_hdr : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl

theorem k_ipv6_icmpv6 : ipv6.ICMPV6 = 58#u8 := by unfold ipv6.ICMPV6; rfl

theorem k_igmp_ipv4_header : multicast.IGMP_IPV4_HEADER = 24#usize := by
  unfold multicast.IGMP_IPV4_HEADER; rfl

theorem k_igmp_pkt_len : multicast.IGMP_PACKET_LEN = ok 32#usize := by
  unfold multicast.IGMP_PACKET_LEN
  rw [k_igmp_ipv4_header, k_igmp_hdr]
  have h : (24#usize : Usize) + 8#usize ⦃ x => x = 32#usize ⦄ := by
    step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
  obtain ⟨x, hx, rfl⟩ := ok_of_spec h
  exact hx

theorem k_mld_report_at : multicast.MLD_REPORT_AT = ok 48#usize := by
  unfold multicast.MLD_REPORT_AT
  rw [k_ipv6_hdr]
  have h : (40#usize : Usize) + 8#usize ⦃ x => x = 48#usize ⦄ := by
    step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
  obtain ⟨x, hx, rfl⟩ := ok_of_spec h
  exact hx

theorem k_mld_pkt_len : multicast.MLD_REPORT_PACKET_LEN = ok 76#usize := by
  unfold multicast.MLD_REPORT_PACKET_LEN
  rw [k_mld_report_at, k_mld_single_report, bind_ok]
  have h : (48#usize : Usize) + 28#usize ⦃ x => x = 76#usize ⦄ := by
    step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
  obtain ⟨x, hx, rfl⟩ := ok_of_spec h
  exact hx

theorem igmp_all_hosts_bv : igmp.ALL_HOSTS.bv = igmpAllSystems :=
  BitVec.eq_of_toNat_eq (by unfold igmpAllSystems; rw [k_igmp_all_hosts]; decide)

theorem igmp_all_routers_bv : igmp.ALL_ROUTERS.bv = igmpAllRouters :=
  BitVec.eq_of_toNat_eq (by unfold igmpAllRouters; rw [k_igmp_all_routers]; decide)

theorem mld_all_nodes_bv : mld.ALL_NODES.bv = mldAllNodes :=
  BitVec.eq_of_toNat_eq (by unfold mldAllNodes; rw [k_mld_all_nodes]; decide)

theorem mld_all_routers_bv : mld.ALL_MLDV2_ROUTERS.bv = mldAllMldv2Routers :=
  BitVec.eq_of_toNat_eq (by unfold mldAllMldv2Routers; rw [k_mld_all_routers]; decide)

theorem wr_append_left (p q w : List U8) (a : Nat) (h : a + w.length ≤ p.length) :
    Ipv4Write.wr (p ++ q) a w = Ipv4Write.wr p a w ++ q := by
  unfold Ipv4Write.wr
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length h]
  simp only [List.append_assoc]

theorem beNat_congr_byteAt (b1 b2 : List UInt8) (off n : Nat)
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
  simp only [UScalar.val_or]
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

theorem mld_be16_spec (p : Slice U8) (at' : Usize) (h : at'.val + 2 ≤ p.length) :
    mld.be16 p at' ⦃ v => v.val = MulticastWire.be16 (wire p.val) at'.val ⦄ := by
  unfold mld.be16
  simp only [lift, bind_ok]
  step with Ipv6Write.idx_spec p at' (by omega) as ⟨b0, hb0⟩
  step as ⟨s0, hs0, _⟩
  step as ⟨a1, ha1⟩
  have ha1_v : a1.val = at'.val + 1 := by scalar_tac
  step with Ipv6Write.idx_spec p a1 (by scalar_tac) as ⟨b1, hb1⟩
  simp only [UScalar.val_or]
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

theorem mld_be128_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    mld.be128 p at' ⦃ v => v.val = be128 (wire p.val) at'.val ⦄ := by
  unfold mld.be128
  apply WP.spec_mono (mld_be128_loop_spec p at' h 16 0#usize 0#u128 rfl (by simp))
  intro r hr
  rw [hr]
  simp [be128, MulticastWire.beNat, byteAt, MulticastWire.byteAt]

theorem igmp_put16_spec (bytes : Slice U8) (at' : Usize) (v : U16)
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

theorem igmp_put32_spec (bytes : Slice U8) (at' : Usize) (v : U32)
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

theorem mld_put16_spec (bytes : Slice U8) (at' : Usize) (v : U16)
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

theorem mld_put128_spec (bytes : Slice U8) (at' : Usize) (v : U128)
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

def igmpKindOf : igmp.Kind → Igmp2Kind
  | .Query => .query
  | .V1Report => .v1Report
  | .V2Report => .v2Report
  | .Leave => .leave

theorem igmp_wire_type_spec (k : igmp.Kind) :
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
          simp [UScalar.eq_of_val_eq (show cs.val = (0#u16 : U16).val by rw [h0]; rfl)]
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

end IpLayerMulticast
