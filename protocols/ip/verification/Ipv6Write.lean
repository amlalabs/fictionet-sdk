import FictionetProtoIp
import Ip.Facts.ProtoSpec
import Ipv4Write
import IcmpChecksum
import CodecMeaning.Checksum

/-! # The IPv6 fixed header written and read, and the reassembled packet's headers

Against `rfc/ip` (RFC 8200 sections 3, 4 and 4.5, RFC 3168 section 5):

* `ipv6_header_write`: `ipv6::write` writes the fixed header RFC 8200 section
  3 lays out in front of a packet's payload, every field where `rfc/ip` reads
  it, the payload untouched; for a Next Header the node takes as an
  upper-layer protocol the octets are an encoding (`Ipv6Encodes`) of the
  packet with that header, no extension header and the payload as its body.
* `ipv6_fixed_read`: `ipv6::fixed` reads the fixed header's fields where
  `rfc/ip` reads them, and gives none exactly for octets that hold no fixed
  header (`.truncated`, `.badVersion`).
* `ipv6_ecn_read`: `ipv6::ecn` is the ECN field (`ecnField`).
* `ipv6_fragment_read`, `ipv6_fragment_write`, `ipv6_fragment_round`: the
  Fragment header's fields read where `walkChain` reads them, written with
  its reserved fields zero as `Ipv6Encodes` asks, and read back.
* `ipv6_rejoin`: `ipv6::rejoin` makes the first fragment's headers the
  reassembled packet's as `Ipv6Reassembly` builds them.

The octet readers (`octet_spec`, `be16_spec`, `be32_spec`, `be128_spec`) are
copied from `Ipv6Walk` (stack/fused-by-compiler-ipcodec2), which proves the
same translated functions. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip CodecMeaning

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Ipv6Write

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Octets (from `Ipv6Walk`) -/

theorem byteAt_w (m : List U8) (i : Nat) (h : i < m.length) : byteAt (wire m) i = m[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos m i h]

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem bits_lt (x : U8) : x.val < 256 := by
  have := x.hBounds; simpa using this

theorem be16_eq (b : Bytes) (i : Nat) : be16 b i = byteAt b i * 256 + byteAt b (i + 1) := by
  simp [be16, beNat, List.range_succ]

theorem be32_eq (b : Bytes) (i : Nat) :
    be32 b i = ((byteAt b i * 256 + byteAt b (i + 1)) * 256 + byteAt b (i + 2)) * 256 +
      byteAt b (i + 3) := by
  simp [be32, beNat, List.range_succ]

theorem lor_eq_add (a b k : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b := by
  have e : a = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)).symm
  rw [e, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem idx_spec (p : Slice U8) (i : Usize) (h : i.val < p.length) :
    p.index_usize i ⦃ x => x.val = byteAt (wire p.val) i.val ⦄ := by
  apply WP.spec_mono (Slice.index_usize_spec p i h)
  intro x hx
  rw [hx, byteAt_w _ _ (by simpa [Slice.length] using h),
    getElem!_pos p.val i.val (by simpa [Slice.length] using h)]

theorem octet_spec (p : Slice U8) (i : Usize) :
    ipv6.octet p i ⦃ x => x.val = byteAt (wire p.val) i.val ⦄ := by
  unfold ipv6.octet
  dsimp only
  split
  · exact idx_spec p i (by scalar_tac)
  · rename_i h
    rw [WP.spec_ok]
    have : p.val.length ≤ i.val := by have := h; simp [Slice.len, Slice.length] at this; scalar_tac
    simp [byteAt, List.getElem?_eq_none (by simpa using this)]

theorem be32_spec (p : Slice U8) (i : Usize) (h : i.val + 3 < 2 ^ UScalarTy.Usize.numBits) :
    ipv6.be32 p i ⦃ v => v.val = be32 (wire p.val) i.val ⦄ := by
  unfold ipv6.be32
  step with octet_spec as ⟨x0, h0⟩
  step as ⟨c0, hc0⟩
  step as ⟨s0, hs0, _⟩
  step as ⟨j1, hj1⟩
  step with octet_spec as ⟨x1, h1⟩
  step as ⟨c1, hc1⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨o1, ho1⟩
  step as ⟨j2, hj2⟩
  step with octet_spec as ⟨x2, h2⟩
  step as ⟨c2, hc2⟩
  step as ⟨s2, hs2, _⟩
  step as ⟨o2, ho2⟩
  step as ⟨j3, hj3⟩
  step with octet_spec as ⟨x3, h3⟩
  step as ⟨c3, hc3⟩
  simp only [UScalar.val_or]
  rw [hj1] at h1; rw [hj2] at h2; rw [hj3] at h3
  have l0 := bits_lt x0
  have l1 := bits_lt x1
  have l2 := bits_lt x2
  have l3 := bits_lt x3
  have u : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have v0 : s0.val = x0.val * 2 ^ 24 := by
    rw [hs0, hc0, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  have v1 : s1.val = x1.val * 2 ^ 16 := by
    rw [hs1, hc1, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  have v2 : s2.val = x2.val * 2 ^ 8 := by
    rw [hs2, hc2, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  rw [ho2, UScalar.val_or, ho1, UScalar.val_or, v0, v1, v2, hc3, U8.cast_U32_val_eq, be32_eq,
    ← h0, ← h1, ← h2, ← h3]
  have e1 : x0.val * 2 ^ 24 ||| x1.val * 2 ^ 16 = x0.val * 2 ^ 24 + x1.val * 2 ^ 16 :=
    lor_eq_add _ _ 24 (by rw [Nat.mul_mod_left]) (by omega)
  have e2 : x0.val * 2 ^ 24 + x1.val * 2 ^ 16 ||| x2.val * 2 ^ 8 =
      x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 :=
    lor_eq_add _ _ 16 (by omega) (by omega)
  have e3 : x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 ||| x3.val =
      x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 + x3.val :=
    lor_eq_add _ _ 8 (by omega) (by omega)
  rw [e1, e2, e3]
  ring

theorem be16_spec (p : Slice U8) (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ipv6.be16 p i ⦃ v => v.val = be16 (wire p.val) i.val ⦄ := by
  unfold ipv6.be16
  step with octet_spec as ⟨x, hx⟩
  step as ⟨c, hc⟩
  step as ⟨s, hs, _⟩
  step as ⟨j, hj⟩
  step with octet_spec as ⟨y, hy⟩
  step as ⟨d, hd⟩
  simp only [UScalar.val_or]
  rw [hj] at hy
  have bx := bits_lt x
  have by' := bits_lt y
  rw [hs, hc, hd, U8.cast_U16_val_eq, U8.cast_U16_val_eq, be16_eq, ← hx, ← hy, Nat.shiftLeft_eq]
  have u : U16.size = 65536 := by simp [U16.size, U16.numBits]
  rw [u, Nat.mod_eq_of_lt (by omega)]
  exact lor_eq_add _ _ 8 (by simp) (by omega)

theorem be128_loop_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    ∀ k (i : Usize) (value : U128), i.val + k = 16 → value.val < 2 ^ (8 * i.val) →
      ipv6.be128_loop p at' value i ⦃ v => v.val =
        (List.range k).foldl (fun acc j => acc * 256 + byteAt (wire p.val) (at'.val + (i.val + j)))
          value.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i value hk hv
    rw [ipv6.be128_loop]
    have : ¬ i < 16#usize := by scalar_tac
    simp [this]
  | succ k ih =>
    intro i value hk hv
    rw [ipv6.be128_loop]
    have : i < 16#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨s0, hs0, _⟩
    step as ⟨j, hj⟩
    step with idx_spec p j (by scalar_tac) as ⟨x, hx⟩
    step as ⟨c, hc⟩
    step as ⟨v1, hv1⟩
    step as ⟨i1, hi1⟩
    have xl := bits_lt x
    have u : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
    have hv' : value.val < 2 ^ 120 := by
      have : 2 ^ (8 * i.val) ≤ 2 ^ 120 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have sv : s0.val = value.val * 256 := by
      rw [hs0, u, Nat.shiftLeft_eq]; simp; omega
    have vv : v1.val = value.val * 256 + x.val := by
      rw [hv1, UScalar.val_or, sv, hc, U8.cast_U128_val_eq]
      exact lor_eq_add _ _ 8 (by simp) (by omega)
    have := ih i1 v1 (by scalar_tac) (by
      have e : 2 ^ (8 * (i.val + 1)) = 2 ^ (8 * i.val) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [vv, hi1, e]; omega)
    apply WP.spec_mono this
    intro r hr
    rw [hr, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, vv, hx, hj, hi1]
    simp only [Nat.add_zero]
    congr 1
    funext acc j
    rw [Nat.add_assoc i.val 1 j, Nat.add_comm 1 j]

theorem be128_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    ipv6.be128 p at' ⦃ v => v.val = beNat (wire p.val) at'.val 16 ⦄ := by
  unfold ipv6.be128
  apply WP.spec_mono (be128_loop_spec p at' h 16 0#usize 0#u128 rfl (by simp))
  intro r hr
  rw [hr]
  simp [beNat]

theorem usize_max (p : Slice U8) : p.length < 2 ^ UScalarTy.Usize.numBits := by
  have := p.property; simp [Slice.length] at *; scalar_tac

/-! ## The fixed header read: `ipv6::fixed` -/

/-- RFC 8200 section 3, reading the fixed header: `ipv6::fixed` gives the
fields of a fixed header exactly when the octets hold one (forty octets,
version 6), each where `rfc/ip` reads it; otherwise the octets break the
rule a node must reject for (`.truncated`, `.badVersion`). -/
theorem ipv6_fixed_read (cfg : Ipv6Config) (p : Slice U8) :
    ipv6.fixed p ⦃ r =>
      match r with
      | some f =>
        40 ≤ (wire p.val).length ∧ v6Version (wire p.val) = 6 ∧
        f.payload_length.val = v6PayloadLength (wire p.val) ∧
        f.next_header.val = v6NextHeader (wire p.val) ∧
        f.hop_limit.val = v6HopLimit (wire p.val) ∧
        f.source.val = v6Src (wire p.val) ∧ f.destination.val = v6Dst (wire p.val)
      | none =>
        ((wire p.val).length < 40 ∧ Ipv6HasError cfg (wire p.val) .truncated) ∨
        (40 ≤ (wire p.val).length ∧ Ipv6HasError cfg (wire p.val) .badVersion) ⦄ := by
  have hav : (wire p.val).length = p.length := by simp [Slice.length]
  have hmax := usize_max p
  unfold ipv6.fixed
  have hh : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl
  rw [hh]
  by_cases short : p.length < 40
  · have : Slice.len p < 40#usize := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    refine Or.inl ⟨by omega, ?_⟩
    simp only [Ipv6HasError]
    omega
  · have : ¬ Slice.len p < 40#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    step with idx_spec p 0#usize (by scalar_tac) as ⟨x0, hx0⟩
    step as ⟨s, hs, _⟩
    have sv : s.val = byteAt (wire p.val) 0 / 16 := by
      rw [hs, Nat.shiftRight_eq_div_pow, hx0]
    by_cases v : s != 6#u8
    · simp only [v, ↓reduceIte, WP.spec_ok]
      have : s.val ≠ 6 := by
        intro e; apply Bool.false_ne_true; rw [← v]; simp [bne_iff_ne, ne_eq, not_not]
        exact UScalar.eq_of_val_eq (by rw [e]; rfl)
      refine Or.inr ⟨by omega, ?_⟩
      simp only [Ipv6HasError, v6Version]
      exact ⟨by omega, by rw [← sv]; exact this⟩
    · simp only [v, Bool.false_eq_true, ↓reduceIte]
      have s6 : s.val = 6 := by
        simp only [bne_iff_ne, ne_eq, not_not] at v; rw [v]; rfl
      step with be16_spec p 4#usize (by scalar_tac) as ⟨pl, hpl⟩
      step with idx_spec p 6#usize (by scalar_tac) as ⟨nh, hnh⟩
      step with idx_spec p 7#usize (by scalar_tac) as ⟨hl, hhl⟩
      step with be128_spec p 8#usize (by scalar_tac) as ⟨src, hsrc⟩
      step with be128_spec p 24#usize (by scalar_tac) as ⟨dst, hdst⟩
      exact ⟨by omega, by unfold v6Version; omega, hpl, hnh, hhl, hsrc, hdst⟩

/-! ## The ECN field: `ipv6::ecn` -/

/-- RFC 3168 section 5 and RFC 8200 section 3: `ipv6::ecn` is the ECN field
of the fixed header, the low two bits of its Traffic Class (`ecnField`). -/
theorem ipv6_ecn_read (p : Slice U8) (h : 2 ≤ p.length) :
    ipv6.ecn p ⦃ c => c.val = ecnField true (wire p.val) ∧
      c.val = v6TrafficClass (wire p.val) % 4 ⦄ := by
  unfold ipv6.ecn
  step with idx_spec p 1#usize (by scalar_tac) as ⟨x, hx⟩
  step as ⟨s, hs, _⟩
  have sv : s.val = byteAt (wire p.val) 1 / 16 := by
    rw [hs, Nat.shiftRight_eq_div_pow, hx]
  simp only [WP.spec_ok, UScalar.val_and]
  have three : (3#u8 : U8).val = 2 ^ 2 - 1 := rfl
  rw [three, Nat.and_two_pow_sub_one_eq_mod, sv]
  have b0 := byteAt_lt (wire p.val) 0
  have b1 := byteAt_lt (wire p.val) 1
  refine ⟨by simp [ecnField], ?_⟩
  unfold v6TrafficClass
  rw [be16_eq, Nat.zero_add]
  omega

/-! ## The Fragment header: `ipv6::fragment_at` and `ipv6::fragment_octets` -/

theorem byteAt_drop (b : Bytes) (a k : Nat) : byteAt (b.drop a) k = byteAt b (a + k) := by
  simp [byteAt, List.getElem?_drop]

theorem be16_drop (b : Bytes) (a k : Nat) : be16 (b.drop a) k = be16 b (a + k) := by
  rw [be16_eq, be16_eq, byteAt_drop, byteAt_drop, Nat.add_assoc]

theorem be32_drop (b : Bytes) (a k : Nat) : be32 (b.drop a) k = be32 b (a + k) := by
  rw [be32_eq, be32_eq, byteAt_drop, byteAt_drop, byteAt_drop, byteAt_drop, Nat.add_assoc,
    Nat.add_assoc, Nat.add_assoc]

theorem u16_eq_one (x : U16) : (x = 1#u16) ↔ x.val = 1 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

/-- RFC 8200 section 4.5, reading a Fragment header: `ipv6::fragment_at`
gives the header at `at` exactly when its eight octets are there, with its
Next Header, Fragment Offset, M flag and Identification read where
`walkChain` reads them from the octets that start there (`byteAt l 0`,
`be16 l 2 / 8`, `be16 l 2 % 2 = 1`, `be32 l 4`). -/
theorem ipv6_fragment_read (p : Slice U8) (at' : Usize) :
    ipv6.fragment_at p at' ⦃ r =>
      match r with
      | some f =>
        at'.val + 8 ≤ p.length ∧
        f.next_header.val = byteAt ((wire p.val).drop at'.val) 0 ∧
        f.offset.val = be16 ((wire p.val).drop at'.val) 2 / 8 ∧
        f.more = decide (be16 ((wire p.val).drop at'.val) 2 % 2 = 1) ∧
        f.identification.val = be32 ((wire p.val).drop at'.val) 4
      | none => p.length < at'.val + 8 ⦄ := by
  have hmax := usize_max p
  unfold ipv6.fragment_at
  by_cases past : at'.val > p.length
  · have : at' > Slice.len p := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    omega
  · have : ¬ at' > Slice.len p := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨rest, hrest⟩
    by_cases short : p.length - at'.val < 8
    · have : rest < 8#usize := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      omega
    · have : ¬ rest < 8#usize := by scalar_tac
      simp only [this, ↓reduceIte]
      step as ⟨a2, ha2⟩
      step with be16_spec p a2 (by scalar_tac) as ⟨word, hword⟩
      step with idx_spec p at' (by scalar_tac) as ⟨nx, hnx⟩
      step as ⟨off, hoff, _⟩
      step as ⟨m, hm⟩
      step as ⟨a4, ha4⟩
      step with be32_spec p a4 (by scalar_tac) as ⟨ident, hident⟩
      simp only [UScalar.val_and] at hm
      have one : (1#u16 : U16).val = 2 ^ 1 - 1 := rfl
      rw [one, Nat.and_two_pow_sub_one_eq_mod] at hm
      refine ⟨by omega, by rw [hnx, byteAt_drop, Nat.add_zero], ?_, ?_, ?_⟩
      · rw [hoff, Nat.shiftRight_eq_div_pow, hword, ha2, be16_drop]
      · simp only [decide_eq_decide, u16_eq_one, hm, hword, ha2, be16_drop]
      · rw [hident, ha4, be32_drop]

theorem byteAt8 (l : List U8) (h : l.length = 8) (k : Nat) (hk : k < 8) :
    byteAt (wire l) k = l[k]!.val := byteAt_w l k (by omega)

/-- RFC 8200 section 4.5, writing a Fragment header: `ipv6::fragment_octets`
gives eight octets that `walkChain` reads as a Fragment header with the Next
Header, the Fragment Offset (the field's thirteen bits), the M flag and the
Identification it was given, and whose two reserved fields are zero
("Initialized to zero for transmission"; the clause of `Ipv6Encodes` on a
Fragment header: `byteAt b (pos + 1) = 0`, `(be16 b (pos + 2) / 2) % 4 = 0`). -/
theorem ipv6_fragment_write (f : ipv6.Fragment) :
    ipv6.fragment_octets f ⦃ a =>
      (wire a.val).length = 8 ∧
      byteAt (wire a.val) 0 = f.next_header.val ∧
      byteAt (wire a.val) 1 = 0 ∧
      be16 (wire a.val) 2 / 8 = f.offset.val % 8192 ∧
      decide (be16 (wire a.val) 2 % 2 = 1) = f.more ∧
      (be16 (wire a.val) 2 / 2) % 4 = 0 ∧
      be32 (wire a.val) 4 = f.identification.val ⦄ := by
  unfold ipv6.fragment_octets
  obtain ⟨m, hm, mv⟩ : ∃ m : U16, (if f.more then ok 1#u16 else ok 0#u16) = ok m ∧
      m.val = (if f.more then 1 else 0) := by
    cases f.more <;> simp
  rw [hm]
  simp only [bind_ok, lift]
  step as ⟨w0, hw0, _⟩
  step as ⟨hi, hhi, _⟩
  step as ⟨d0, hd0, _⟩
  step as ⟨d1, hd1, _⟩
  step as ⟨d2, hd2, _⟩
  have u16 : U16.size = 65536 := by simp [U16.size, U16.numBits]
  have u32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have mask : (8191#u16 : U16).val = 2 ^ 13 - 1 := rfl
  have ol : f.offset.val < 65536 := by have := f.offset.hBounds; simpa using this
  have il : f.identification.val < 2 ^ 32 := by have := f.identification.hBounds; simpa using this
  have wv : (w0 ||| m).val = (f.offset.val % 8192) * 8 + (if f.more then 1 else 0) := by
    rw [UScalar.val_or, hw0, mv, UScalar.val_and, mask, Nat.and_two_pow_sub_one_eq_mod,
      u16, Nat.shiftLeft_eq]
    have : f.offset.val % 2 ^ 13 * 2 ^ 3 % 65536 = f.offset.val % 8192 * 8 := by omega
    rw [this]
    exact lor_eq_add _ _ 3 (by omega) (by split <;> simp)
  have hiv : hi.val = (w0 ||| m).val / 256 := by rw [hhi, Nat.shiftRight_eq_div_pow]
  have d0v : d0.val = f.identification.val / 2 ^ 24 := by rw [hd0, Nat.shiftRight_eq_div_pow]
  have d1v : d1.val = f.identification.val / 2 ^ 16 := by rw [hd1, Nat.shiftRight_eq_div_pow]
  have d2v : d2.val = f.identification.val / 2 ^ 8 := by rw [hd2, Nat.shiftRight_eq_div_pow]
  have wl : (w0 ||| m).val < 65536 := by rw [wv]; split <;> omega
  simp only [WP.spec_ok, Std.Array.make, Std.Array.from_val]
  have c8 : ∀ (x : UScalar .U16), (UScalar.cast .U8 x).val = x.val % 256 := fun x => by
    rw [UScalar.cast_val_eq]; rfl
  have c8' : ∀ (x : UScalar .U32), (UScalar.cast .U8 x).val = x.val % 256 := fun x => by
    rw [UScalar.cast_val_eq]; rfl
  simp only [be16_eq, be32_eq, byteAt, List.map_cons, List.map_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.length_cons,
    List.length_nil, Nat.reduceAdd, UInt8.toNat_ofBitVec, BitVec.toNat_ofNat]
  have bvn : ∀ {t : UScalarTy} (x : UScalar t), x.bv.toNat = x.val := fun x => rfl
  simp only [bvn, c8, c8', hiv, d0v, d1v, d2v]
  refine ⟨trivial, trivial, rfl, ?_, ?_, ?_, ?_⟩
  · rw [wv]; split <;> omega
  · rw [wv]
    cases f.more <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not] <;> omega
  · rw [wv]; split <;> omega
  · omega

/-- What `ipv6::fragment_octets` writes, `ipv6::fragment_at` reads back: the
Fragment header it was given, for a Fragment Offset that fits its thirteen
bits. -/
theorem ipv6_fragment_round (f : ipv6.Fragment) (hoff : f.offset.val < 8192) :
    ipv6.fragment_octets f ⦃ a => ∀ s : Slice U8, s.val = a.val →
      ipv6.fragment_at s 0#usize ⦃ r => r = some f ⦄ ⦄ := by
  apply WP.spec_mono (ipv6_fragment_write f)
  rintro a ⟨len, nh, -, off, more, -, ident⟩ s hs
  apply WP.spec_mono (ipv6_fragment_read s 0#usize)
  intro r hr
  have l8 : s.length = 8 := by simp [Slice.length, hs] at len ⊢
  cases r with
  | none => simp [Slice.length] at hr l8; omega
  | some g =>
    obtain ⟨-, gn, go, gm, gi⟩ := hr
    simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hs] at gn go gm gi
    have e1 : g.next_header = f.next_header := UScalar.eq_of_val_eq (by rw [gn, nh])
    have e2 : g.offset = f.offset := UScalar.eq_of_val_eq (by
      rw [go, off]; exact Nat.mod_eq_of_lt hoff)
    have e4 : g.identification = f.identification := UScalar.eq_of_val_eq (by rw [gi, ident])
    have e3 : g.more = f.more := by rw [gm, more]
    rcases g with ⟨gn', go', gm', gi'⟩
    rcases f with ⟨fn, fo, fm, fi⟩
    simp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4]

/-! ## Writing the fixed header: `ipv6::write` -/

open Ipv4Write (wr wr_length wr_wr' set_wr' wr_zero setSlice_wr u16_to_be_bytes)
open IcmpChecksum (toWire_wire natBytes_wire overwrite_wire wr_get byteAt_wr)

theorem beNat_wire_beBytes (n v : Nat) (hv : v < 256 ^ n) :
    beNat (wire (Wire.beBytes n v)) 0 n = v := by
  induction n generalizing v with
  | zero => simp [beNat] at hv ⊢; omega
  | succ n ih =>
    unfold beNat
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev : (List.range n).foldl (fun acc j => acc * 256 + byteAt (wire (Wire.beBytes (n + 1) v)) (0 + j)) 0 =
        beNat (wire (Wire.beBytes n (v / 256))) 0 n := by
      unfold beNat
      have hcongr : ∀ {α β : Type} (l : List β) (f g : α → β → α) (init : α),
          (∀ a, ∀ x ∈ l, f a x = g a x) → l.foldl f init = l.foldl g init := by
        intro α β l f g init hfg
        induction l generalizing init with
        | nil => rfl
        | cons x xs ih' =>
          simp only [List.foldl_cons]
          rw [hfg init x (by simp)]
          exact ih' _ (fun a y hy => hfg a y (by simp [hy]))
      apply hcongr
      intro acc j hj
      have hjn : j < n := List.mem_range.mp hj
      congr 1
      rw [Nat.zero_add, byteAt_w _ _ (by simp [Wire.length_beBytes]; omega),
        byteAt_w _ _ (by simp [Wire.length_beBytes]; omega)]
      have g1 := Wire.beBytes_getElem? (n + 1) v j (by omega)
      have g2 := Wire.beBytes_getElem? n (v / 256) j hjn
      have h1 : (Wire.beBytes (n + 1) v)[j]! = Wire.byte (v / 256 ^ (n - j)) := by
        rw [getElem!_pos _ j (by simp [Wire.length_beBytes]; omega)]
        exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans g1)
      have h2 : (Wire.beBytes n (v / 256))[j]! = Wire.byte ((v / 256) / 256 ^ (n - 1 - j)) := by
        rw [getElem!_pos _ j (by simp [Wire.length_beBytes]; omega)]
        exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans g2)
      rw [h1, h2, Nat.div_div_eq_div_mul, ← pow_succ']
      have : n - 1 - j + 1 = n - j := by omega
      rw [this]
    rw [hprev, ih (v / 256) (by rw [pow_succ'] at hv; exact Nat.div_lt_of_lt_mul (by omega))]
    rw [Nat.zero_add, byteAt_w _ _ (by simp [Wire.length_beBytes])]
    have gn := Wire.beBytes_getElem? (n + 1) v n (by omega)
    simp only [Nat.add_sub_cancel, Nat.sub_self] at gn
    have hn : (Wire.beBytes (n + 1) v)[n]! = Wire.byte (v / 256 ^ 0) := by
      rw [getElem!_pos _ n (by simp [Wire.length_beBytes])]
      exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans gn)
    rw [hn, pow_zero, Nat.div_one, Wire.byte_val]
    omega

theorem byteAt_append_left (p q : List U8) (i : Nat) (h : i < p.length) :
    byteAt (wire (p ++ q)) i = byteAt (wire p) i := by
  unfold byteAt
  rw [List.map_append, List.getElem?_append_left (by simpa using h)]

theorem byteAt_append_right (p q : List U8) (k : Nat) :
    byteAt (wire (p ++ q)) (p.length + k) = byteAt (wire q) k := by
  simp [byteAt, List.getElem?_append_right]

theorem beNat_append_left (p q : List U8) (a n : Nat) (h : a + n ≤ p.length) :
    beNat (wire (p ++ q)) a n = beNat (wire p) a n := by
  unfold beNat
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [byteAt_append_left p q (a + n) (by omega)]

theorem beNat_append_right (p q : List U8) (n : Nat) :
    beNat (wire (p ++ q)) p.length n = beNat (wire q) 0 n := by
  unfold beNat
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    rw [byteAt_append_right p q n]

theorem first_word_val (tc : U8) (fl : U32) (hfl : fl.val < 2 ^ 20) :
    ∀ (s : U32), s.val = tc.val * 2 ^ 20 →
      ((1610612736#u32 ||| s) ||| fl).val = 1610612736 + tc.val * 2 ^ 20 + fl.val := by
  intro s hs
  have htc := bits_lt tc
  rw [UScalar.val_or, UScalar.val_or, hs]
  have c6 : (1610612736#u32 : U32).val = 6 <<< 28 := rfl
  rw [c6, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : tc.val * 2 ^ 20 < 2 ^ 28)]
  have : 6 <<< 28 + tc.val * 2 ^ 20 = (6 * 256 + tc.val) <<< 20 := by
    simp only [Nat.shiftLeft_eq]; ring
  rw [this, ← Nat.shiftLeft_add_eq_or_of_lt hfl, Nat.shiftLeft_eq]
  ring

/-- `ipv6::put_fixed` writes the forty octets of the fixed header, with the
Payload Length it is given, in front of the octets of `out` after them. -/
theorem put_fixed_spec (out : Slice U8) (h : ipv6.Outgoing) (payload : U16) (h40 : 40 ≤ out.length)
    (hfl : h.flow_label.val < 2 ^ 20) :
    ipv6.put_fixed out h payload ⦃ r =>
      r.length = out.length ∧
      r.val = Wire.beBytes 4 (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
        Wire.beBytes 2 payload.val ++ [h.next_header, h.hop_limit] ++
        Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val ++ out.val.drop 40 ⦄ := by
  have hav : out.val.length = out.length := rfl
  unfold ipv6.put_fixed
  simp only [lift, bind_ok]
  step as ⟨i6, hi6, _⟩
  have htc := bits_lt h.traffic_class
  have hi6v : i6.val = h.traffic_class.val * 2 ^ 20 := by
    rw [hi6, U8.cast_U32_val_eq, Nat.shiftLeft_eq]
    have : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hfv := first_word_val h.traffic_class h.flow_label hfl i6 hi6v
  step as ⟨s, back0, hs0, hsl0, hback0⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s
    (Array.to_slice (core.num.U32.to_be_bytes ((1610612736#u32 ||| i6) ||| h.flow_label)))
    (by simp [hsl0, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have v1 : (back0 s2).val = wr out.val 0 (Wire.beBytes 4
      (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val)) := by
    rw [hback0, hs2, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [u32_to_be_bytes, hfv, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]
  have l1 : (back0 s2).length = out.length := by
    show (back0 s2).val.length = out.val.length
    rw [v1, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]
  step as ⟨s3, back1, hs3, hsl3, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s3
    (Array.to_slice (core.num.U16.to_be_bytes payload))
    (by simp [hsl3, Array.to_slice, Slice.length]) as ⟨s5, hs5⟩
  have v2 : (back1 s5).val = wr out.val 0 (Wire.beBytes 4
      (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
      Wire.beBytes 2 payload.val) := by
    rw [hback1, hs5, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [u16_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes, l1]; omega), v1]
    exact wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)
  have l2 : (back1 s5).length = out.length := by
    show (back1 s5).val.length = out.val.length
    rw [v2, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]
  step as ⟨o3, ho3⟩
  have v3 : o3.val = wr out.val 0 (Wire.beBytes 4
      (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
      Wire.beBytes 2 payload.val ++ [h.next_header]) := by
    rw [ho3, Slice.set_val_eq, v2]
    exact set_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)
  have l3 : o3.length = out.length := by
    show o3.val.length = out.val.length
    rw [v3, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]
  step as ⟨o4, ho4⟩
  have v4 : o4.val = wr out.val 0 (Wire.beBytes 4
      (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
      Wire.beBytes 2 payload.val ++ [h.next_header] ++ [h.hop_limit]) := by
    rw [ho4, Slice.set_val_eq, v3]
    exact set_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)
  have l4 : o4.length = out.length := by
    show o4.val.length = out.val.length
    rw [v4, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]
  step as ⟨s6, back2, hs6, hsl6, hback2⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s6
    (Array.to_slice (core.num.U128.to_be_bytes h.source))
    (by simp [hsl6, Array.to_slice, Slice.length]) as ⟨s8, hs8⟩
  have v5 : (back2 s8).val = wr out.val 0 (Wire.beBytes 4
      (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
      Wire.beBytes 2 payload.val ++ [h.next_header] ++ [h.hop_limit] ++
      Wire.beBytes 16 h.source.val) := by
    rw [hback2, hs8, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [u128_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes, l4]; omega), v4]
    exact wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)
  have l5 : (back2 s8).length = out.length := by
    show (back2 s8).val.length = out.val.length
    rw [v5, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]
  step as ⟨s9, back3, hs9, hsl9, hback3⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s9
    (Array.to_slice (core.num.U128.to_be_bytes h.destination))
    (by simp [hsl9, Array.to_slice, Slice.length]) as ⟨s11, hs11⟩
  have v6 : (back3 s11).val = wr out.val 0 (Wire.beBytes 4
      (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
      Wire.beBytes 2 payload.val ++ [h.next_header] ++ [h.hop_limit] ++
      Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val) := by
    rw [hback3, hs11, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [u128_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes, l5]; omega), v5]
    exact wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)
  have l6 : (back3 s11).length = out.length := by
    show (back3 s11).val.length = out.val.length
    rw [v6, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]
  refine ⟨l6, ?_⟩
  rw [v6, wr_zero]
  simp only [List.length_append, Wire.length_beBytes, List.length_cons, List.length_nil]
  simp [List.append_assoc]


theorem ipv6_write_ok (out : Slice U8) (h : ipv6.Outgoing) (h40 : 40 ≤ out.length)
    (hmax : out.length - 40 ≤ 65535) (hfl : h.flow_label.val < 2 ^ 20) :
    ipv6.write out h ⦃ r =>
      r.1 = true ∧ r.2.length = out.length ∧
      r.2.val = Wire.beBytes 4 (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
        Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
        Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val ++ out.val.drop 40 ⦄ := by
  have hav : out.val.length = out.length := rfl
  have hh : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl
  have hp : ipv6.PAYLOAD_MAX = 65535#usize := by unfold ipv6.PAYLOAD_MAX; rfl
  unfold ipv6.write
  rw [hh, hp]
  have c1 : ¬ Slice.len out < 40#usize := by scalar_tac
  simp only [c1, ↓reduceIte]
  step as ⟨i2, hi2⟩
  have c2 : ¬ i2 > 65535#usize := by scalar_tac
  simp only [c2, ↓reduceIte]
  have c3 : ¬ h.flow_label > 1048575#u32 := by scalar_tac
  simp only [c3, ↓reduceIte]
  step as ⟨i4, hi4⟩
  simp only [lift, bind_ok]
  have hpayv : (UScalar.cast .U16 i4 : U16).val = out.length - 40 := by
    rw [UScalar.cast_val_eq, hi4]; simp; omega
  apply WP.spec_bind (put_fixed_spec out h (UScalar.cast .U16 i4) h40 hfl)
  intro r ⟨hl, hv⟩
  rw [hpayv] at hv
  rw [WP.spec_ok]
  exact ⟨rfl, hl, hv⟩

theorem ipv6_write_false (out : Slice U8) (h : ipv6.Outgoing)
    (hbad : ¬ (40 ≤ out.length ∧ out.length - 40 ≤ 65535 ∧ h.flow_label.val < 2 ^ 20)) :
    ipv6.write out h ⦃ r => r = (false, out) ⦄ := by
  have hh : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl
  have hp : ipv6.PAYLOAD_MAX = 65535#usize := by unfold ipv6.PAYLOAD_MAX; rfl
  unfold ipv6.write
  rw [hh, hp]
  by_cases h1 : out.length < 40
  · have : Slice.len out < 40#usize := by scalar_tac
    simp [this]
  · have n1 : ¬ Slice.len out < 40#usize := by scalar_tac
    simp only [n1, ↓reduceIte]
    step as ⟨i2, hi2⟩
    by_cases h2 : out.length - 40 > 65535
    · have c2 : i2 > 65535#usize := by scalar_tac
      simp [c2]
    · have n2 : ¬ i2 > 65535#usize := by scalar_tac
      have c3 : h.flow_label > 1048575#u32 := by
        have : ¬ h.flow_label.val < 2 ^ 20 := fun hf => hbad ⟨by omega, by omega, hf⟩
        scalar_tac
      simp [n2, c3]

/-- Helper: the RFC 8200 encoding condition (`Ipv6Encodes`) follows directly
from the written header fields and preserved payload. -/
private theorem ipv6_encodes_of_fields (cfg : Ipv6Config) (b body : List UInt8)
    (tc fl pl nh hl src dst : Nat)
    (h40 : 40 ≤ b.length) (hmax : pl ≤ 65535) (hfl : fl < 2 ^ 20)
    (htc : tc < 256) (hnhb : nh < 256) (hhlb : hl < 256)
    (hsrcb : src < 2 ^ 128) (hdstb : dst < 2 ^ 128)
    (hpl_eq : pl = b.length - 40)
    (hdrop : b.drop 40 = body)
    (hv : v6Version b = 6)
    (htc' : v6TrafficClass b = tc)
    (hfl' : v6FlowLabel b = fl)
    (hpl : v6PayloadLength b = pl)
    (hnh : v6NextHeader b = nh)
    (hhl : v6HopLimit b = hl)
    (hsrc : v6Src b = src)
    (hdst : v6Dst b = dst)
    (hrec : nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true)
    (n0 : nh ≠ nhHopByHop) (n43 : nh ≠ nhRouting) (n44 : nh ≠ nhFragment)
    (n46 : nh ≠ 46) (n50 : nh ≠ 50) (n51 : nh ≠ nhAuth)
    (n59 : nh ≠ nhNoNext) (n60 : nh ≠ nhDestination) :
    ∃ p, Ipv6Encodes cfg p b ∧
      p.header.trafficClass.toNat = tc ∧
      p.header.flowLabel.toNat = fl ∧
      p.header.payloadLength.toNat = pl ∧
      p.header.nextHeader.toNat = nh ∧
      p.header.hopLimit.toNat = hl ∧
      p.header.src.toNat = src ∧
      p.header.dst.toNat = dst ∧
      p.exts = [] ∧ p.tail = .upper nh 40 ∧
      p.body = body := by
  have n0' : nh ≠ 0 := n0
  have hj : v6JumboField b = none := by
    unfold v6JumboField; rw [hnh]; simp [n0']
  have hvj : v6ValidJumboField b = none := by
    simp [v6ValidJumboField, hj]
  have hppl : v6PacketPayloadLength b = pl := by
    unfold v6PacketPayloadLength; rw [hpl, hvj]; simp only [Option.map_none, Option.getD_none]; split <;> omega
  have hearly : v6EarlyHbhError cfg b = none := by
    unfold v6EarlyHbhError; rw [hnh]; simp [n0]
  have hwalk : ipv6Walk cfg b = { exts := [], soft := [], result := .ok (.upper nh 40) } := by
    unfold ipv6Walk
    rw [hnh]
    have : ¬ (v6PayloadLength b = 0 ∧ nh = nhHopByHop ∧ v6ValidJumboField b = none) :=
      fun x => n0 x.2.1
    simp only [this, ↓reduceIte]
    unfold walkChain
    simp [n0, n43, n44, n50, n51, n59, n60, hrec]
  have hvalid : Ipv6Valid cfg b := by
    intro e he
    cases e <;> simp [Ipv6HasError, hppl, hv, hwalk, hearly] at he
    omega
  have hbody : slice b 40 (40 + v6PacketPayloadLength b - 40) = body := by
    unfold slice
    rw [hppl, Nat.add_sub_cancel_left, hdrop, List.take_of_length_le (by rw [← hdrop]; simp; omega)]
  have hmean : ipv6Meaning cfg b = some
      { header :=
          { trafficClass := BitVec.ofNat 8 tc
            flowLabel := BitVec.ofNat 20 fl
            payloadLength := BitVec.ofNat 16 pl
            nextHeader := BitVec.ofNat 8 nh
            hopLimit := BitVec.ofNat 8 hl
            src := BitVec.ofNat 128 src
            dst := BitVec.ofNat 128 dst }
        exts := []
        tail := .upper nh 40
        body := body } := by
    unfold ipv6Meaning
    have hcond : b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧
        v6Version b = 6 := ⟨by omega, by omega, hv⟩
    simp only [hcond, and_self, ↓reduceIte, hwalk]
    simp only [htc', hfl', hpl, hnh, hhl, hsrc, hdst, Ipv6Tail.offset, hbody]
  refine ⟨_, ⟨hvalid, by omega, hmean, by rw [hj]; simp, ?_, by simp, by simp, by simp, by simp⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro off hoff; injection hoff with h1; exact False.elim (n46 h1)
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega

/-- RFC 8200 section 3, sending: `ipv6::write` writes the forty-octet fixed
header into the front of `out`, leaving the payload after it untouched. When
`out` holds forty octets with a payload of at most 65,535 octets and the Flow
Label fits in twenty bits, every field is where `rfc/ip` reads it; and for any
upper-layer protocol recognized by `cfg` (not an extension header, No Next
Header, IPsec or RSVP), the octets are an encoding (`Ipv6Encodes`) of the
packet with that header, no extension header and the payload as its body.
Otherwise it returns `false` and writes nothing. -/
theorem ipv6_header_write (cfg : Ipv6Config) (out : Slice U8) (h : ipv6.Outgoing) :
    ipv6.write out h ⦃ r =>
      match r.1 with
      | true =>
        40 ≤ out.length ∧ out.length - 40 ≤ 65535 ∧ h.flow_label.val < 2 ^ 20 ∧
        r.2.length = out.length ∧
        (wire r.2.val).drop 40 = (wire out.val).drop 40 ∧
        v6Version (wire r.2.val) = 6 ∧
        v6TrafficClass (wire r.2.val) = h.traffic_class.val ∧
        v6FlowLabel (wire r.2.val) = h.flow_label.val ∧
        v6PayloadLength (wire r.2.val) = out.length - 40 ∧
        v6NextHeader (wire r.2.val) = h.next_header.val ∧
        v6HopLimit (wire r.2.val) = h.hop_limit.val ∧
        v6Src (wire r.2.val) = h.source.val ∧
        v6Dst (wire r.2.val) = h.destination.val ∧
        ((h.next_header.val = nhIcmpv6 ∨ cfg.recognizesUpper h.next_header.val = true) →
          h.next_header.val ≠ nhHopByHop → h.next_header.val ≠ nhRouting →
          h.next_header.val ≠ nhFragment → h.next_header.val ≠ 46 →
          h.next_header.val ≠ 50 → h.next_header.val ≠ nhAuth →
          h.next_header.val ≠ nhNoNext → h.next_header.val ≠ nhDestination →
          ∃ p, Ipv6Encodes cfg p (wire r.2.val) ∧
            p.header.trafficClass.toNat = h.traffic_class.val ∧
            p.header.flowLabel.toNat = h.flow_label.val ∧
            p.header.payloadLength.toNat = out.length - 40 ∧
            p.header.nextHeader.toNat = h.next_header.val ∧
            p.header.hopLimit.toNat = h.hop_limit.val ∧
            p.header.src.toNat = h.source.val ∧
            p.header.dst.toNat = h.destination.val ∧
            p.exts = [] ∧ p.tail = .upper h.next_header.val 40 ∧
            p.body = (wire out.val).drop 40)
      | false =>
        r.2 = out ∧ ¬ (40 ≤ out.length ∧ out.length - 40 ≤ 65535 ∧ h.flow_label.val < 2 ^ 20) ⦄ := by
  by_cases hok : 40 ≤ out.length ∧ out.length - 40 ≤ 65535 ∧ h.flow_label.val < 2 ^ 20
  · obtain ⟨h40, hmax, hfl⟩ := hok
    apply WP.spec_mono (ipv6_write_ok out h h40 hmax hfl)
    rintro ⟨flag, r⟩ ⟨hflag, hlen, hr⟩
    dsimp only at hflag hlen hr
    subst hflag
    have hav : out.val.length = out.length := rfl
    set w := 1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val
    have htc := bits_lt h.traffic_class
    have hwlt : w < 256 ^ 4 := by norm_num; omega
    have hprelen : (Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
        Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val).length = 40 := by
      simp [Wire.length_beBytes]
    have hdrop : (wire r.val).drop 40 = (wire out.val).drop 40 := by
      rw [hr, List.map_append, List.map_drop, List.drop_left' (by simp [hprelen])]
    have hr0 : r.val = Wire.beBytes 4 w ++
        (Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
        Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val ++ out.val.drop 40) := by
      rw [hr]; simp [List.append_assoc]
    have hw4 : beNat (wire r.val) 0 4 = w := by
      rw [hr0, beNat_append_left _ _ 0 4 (by simp [Wire.length_beBytes])]
      exact beNat_wire_beBytes 4 w hwlt
    have hb0 : byteAt (wire r.val) 0 = w / 2 ^ 24 := by
      rw [hr0, byteAt_append_left _ _ 0 (by simp [Wire.length_beBytes]),
        byteAt_w _ _ (by simp [Wire.length_beBytes])]
      have g := Wire.beBytes_getElem? 4 w 0 (by omega)
      have e : (Wire.beBytes 4 w)[0]! = Wire.byte (w / 256 ^ 3) := by
        rw [getElem!_pos _ 0 (by simp [Wire.length_beBytes])]
        exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans g)
      rw [e, Wire.byte_val]; norm_num; omega
    have hb1 : byteAt (wire r.val) 1 = w / 2 ^ 16 % 256 := by
      rw [hr0, byteAt_append_left _ _ 1 (by simp [Wire.length_beBytes]),
        byteAt_w _ _ (by simp [Wire.length_beBytes])]
      have g := Wire.beBytes_getElem? 4 w 1 (by omega)
      have e : (Wire.beBytes 4 w)[1]! = Wire.byte (w / 256 ^ 2) := by
        rw [getElem!_pos _ 1 (by simp [Wire.length_beBytes])]
        exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans g)
      rw [e, Wire.byte_val]; norm_num
    have hv : v6Version (wire r.val) = 6 := by
      unfold v6Version; rw [hb0]; omega
    have htc' : v6TrafficClass (wire r.val) = h.traffic_class.val := by
      unfold v6TrafficClass; rw [be16_eq, hb0, hb1]; omega
    have hfl' : v6FlowLabel (wire r.val) = h.flow_label.val := by
      unfold v6FlowLabel be32; rw [hw4]; omega
    have hpl : v6PayloadLength (wire r.val) = out.length - 40 := by
      unfold v6PayloadLength be16
      have hsplit : r.val = Wire.beBytes 4 w ++ (Wire.beBytes 2 (out.length - 40) ++
          ([h.next_header, h.hop_limit] ++ Wire.beBytes 16 h.source.val ++
          Wire.beBytes 16 h.destination.val ++ out.val.drop 40)) := by
        rw [hr]; simp [List.append_assoc]
      rw [hsplit]
      change beNat (wire (Wire.beBytes 4 w ++ _)) (Wire.beBytes 4 w).length 2 = _
      rw [beNat_append_right, beNat_append_left _ _ 0 2 (by simp [Wire.length_beBytes])]
      exact beNat_wire_beBytes 2 (out.length - 40) (by norm_num; omega)
    have hnh : v6NextHeader (wire r.val) = h.next_header.val := by
      unfold v6NextHeader
      have hsplit : r.val = (Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40)) ++
          ([h.next_header, h.hop_limit] ++ Wire.beBytes 16 h.source.val ++
          Wire.beBytes 16 h.destination.val ++ out.val.drop 40) := by
        rw [hr]; simp [List.append_assoc]
      rw [hsplit]
      change byteAt (wire ((Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40)) ++ _))
        ((Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40)).length + 0) = _
      rw [byteAt_append_right]; simp [byteAt]
    have hhl : v6HopLimit (wire r.val) = h.hop_limit.val := by
      unfold v6HopLimit
      have hsplit : r.val = (Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40)) ++
          ([h.next_header, h.hop_limit] ++ Wire.beBytes 16 h.source.val ++
          Wire.beBytes 16 h.destination.val ++ out.val.drop 40) := by
        rw [hr]; simp [List.append_assoc]
      rw [hsplit]
      change byteAt (wire ((Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40)) ++ _))
        ((Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40)).length + 1) = _
      rw [byteAt_append_right]; simp [byteAt]
    have hsrcb : h.source.val < 2 ^ 128 := by
      have := h.source.hBounds; simp only [UScalarTy.U128_numBits_eq] at this; exact this
    have hdstb : h.destination.val < 2 ^ 128 := by
      have := h.destination.hBounds; simp only [UScalarTy.U128_numBits_eq] at this; exact this
    have hsrc : v6Src (wire r.val) = h.source.val := by
      unfold v6Src
      have hsplit : r.val = (Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit]) ++
          (Wire.beBytes 16 h.source.val ++ (Wire.beBytes 16 h.destination.val ++ out.val.drop 40)) := by
        rw [hr]; simp [List.append_assoc]
      rw [hsplit]
      change beNat (wire ((Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit]) ++ _))
        (Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit]).length 16 = _
      rw [beNat_append_right, beNat_append_left _ _ 0 16 (by simp [Wire.length_beBytes])]
      exact beNat_wire_beBytes 16 h.source.val (by norm_num at hsrcb ⊢; omega)
    have hdst : v6Dst (wire r.val) = h.destination.val := by
      unfold v6Dst
      have hsplit : r.val = (Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
          Wire.beBytes 16 h.source.val) ++ (Wire.beBytes 16 h.destination.val ++ out.val.drop 40) := by
        rw [hr]; simp [List.append_assoc]
      rw [hsplit]
      change beNat (wire ((Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
          Wire.beBytes 16 h.source.val) ++ _))
        (Wire.beBytes 4 w ++ Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
          Wire.beBytes 16 h.source.val).length 16 = _
      rw [beNat_append_right, beNat_append_left _ _ 0 16 (by simp [Wire.length_beBytes])]
      exact beNat_wire_beBytes 16 h.destination.val (by norm_num at hdstb ⊢; omega)
    refine ⟨h40, hmax, hfl, hlen, hdrop, hv, htc', hfl', hpl, hnh, hhl, hsrc, hdst, ?_⟩
    intro hrec n0 n43 n44 n46 n50 n51 n59 n60
    have hblen : (wire r.val).length = out.length := by simp [Slice.length] at hlen ⊢; exact hlen
    exact ipv6_encodes_of_fields cfg (wire r.val) ((wire out.val).drop 40)
      h.traffic_class.val h.flow_label.val (out.length - 40) h.next_header.val h.hop_limit.val
      h.source.val h.destination.val
      (by omega) hmax hfl htc (bits_lt h.next_header) (bits_lt h.hop_limit) hsrcb hdstb
      (by omega) hdrop hv htc' hfl' hpl hnh hhl hsrc hdst
      hrec n0 n43 n44 n46 n50 n51 n59 n60
  · apply WP.spec_mono (ipv6_write_false out h hok)
    intro r hr; rw [hr]; exact ⟨rfl, hok⟩

/-! ## Rejoining the reassembled packet's headers: `ipv6::rejoin` -/

theorem ecn6_bits (a e : Nat) (ha : a < 256) :
    (a &&& 207) ||| ((e &&& 3) * 16) = a / 64 * 64 + (e % 4) * 16 + a % 16 := by
  have he : e &&& 3 = e % 4 := by
    rw [show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [he]
  have ha' : a &&& 207 = a / 64 * 64 + a % 16 := by interval_cases a <;> rfl
  have hm : e % 4 < 4 := Nat.mod_lt e (by norm_num)
  rw [ha']
  have h1 : (a / 64 * 64 + a % 16) ||| (e % 4) * 16 = a / 64 * 64 + (e % 4) * 16 + a % 16 := by
    have hq : a / 64 < 4 := by omega
    have hr : a % 16 < 16 := Nat.mod_lt a (by norm_num)
    generalize a / 64 = q at hq ⊢
    generalize a % 16 = r at hr ⊢
    generalize e % 4 = m at hm ⊢
    interval_cases q <;> interval_cases m <;> interval_cases r <;> rfl
  exact h1

theorem wr_get_in (l w : List U8) (a i : Nat) (hw : a + w.length ≤ l.length) (hi : a ≤ i ∧ i < a + w.length) :
    (wr l a w)[i]? = w[i - a]? := by
  unfold wr
  have h1 : (l.take a).length = a := by simp; omega
  rw [List.append_assoc, List.getElem?_append_right (by omega), h1,
    List.getElem?_append_left (by omega)]

theorem wr_comm (l w1 w2 : List U8) (a1 a2 : Nat) (h1 : a1 + w1.length ≤ a2)
    (h2 : a2 + w2.length ≤ l.length) :
    wr (wr l a1 w1) a2 w2 = wr (wr l a2 w2) a1 w1 := by
  apply List.ext_getElem?
  intro i
  have l1 : (wr l a1 w1).length = l.length := wr_length _ _ _ (by omega)
  have l2 : (wr l a2 w2).length = l.length := wr_length _ _ _ h2
  by_cases hi1 : a1 ≤ i ∧ i < a1 + w1.length
  · rw [wr_get _ _ _ _ (by rw [l1]; omega) (Or.inl (by omega)),
      wr_get_in _ _ _ _ (by omega) hi1,
      wr_get_in _ _ _ _ (by rw [l2]; omega) hi1]
  · by_cases hi2 : a2 ≤ i ∧ i < a2 + w2.length
    · rw [wr_get_in _ _ _ _ (by rw [l1]; omega) hi2,
        wr_get _ _ _ _ (by rw [l2]; omega) (Or.inr (by omega)),
        wr_get_in _ _ _ _ h2 hi2]
    · rw [wr_get _ _ _ _ (by rw [l1]; omega) (by omega),
        wr_get _ _ _ _ (by omega) (by omega),
        wr_get _ _ _ _ (by rw [l2]; omega) (by omega),
        wr_get _ _ _ _ h2 (by omega)]

/-- RFC 8200 section 4.5 and RFC 3168 section 5.3, reassembling an IPv6
packet's headers: `ipv6::rejoin` takes octets holding the fixed header (40 to
65,575 octets) and a `field` inside them, and leaves the exact header bytes
`Ipv6Reassembly` specifies — `next` at `field`, Payload Length `unit.length -
40` at octets 4..5, and `ecn`'s low two bits in the ECN field of octet 1, with
every other octet untouched. Otherwise it returns `false` and writes nothing. -/
theorem ipv6_rejoin (unit : Slice U8) (field : Usize) (next ecn : U8) :
    ipv6.rejoin unit field next ecn ⦃ r =>
      (r.1 = true ↔ (40 ≤ unit.length ∧ unit.length - 40 ≤ 65535 ∧ field.val < unit.length)) ∧
      (r.1 = false → r.2 = unit) ∧
      (r.1 = true →
        let base := overwrite (overwrite (wire unit.val) field.val [UInt8.ofNat next.val]) 4
          (natBytes 2 (unit.length - 40))
        (wire r.2.val) = overwrite base 1
          [UInt8.ofNat (byteAt base 1 / 64 * 64 + (ecn.val % 4) * 16 + byteAt base 1 % 16)]) ⦄ := by
  have hav : unit.val.length = unit.length := rfl
  have hh : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl
  have hp : ipv6.PAYLOAD_MAX = 65535#usize := by unfold ipv6.PAYLOAD_MAX; rfl
  by_cases hc : 40 ≤ unit.length ∧ unit.length - 40 ≤ 65535 ∧ field.val < unit.length
  · obtain ⟨h40, hmax, hf⟩ := hc
    unfold ipv6.rejoin
    rw [hh, hp]
    have c1 : ¬ Slice.len unit < 40#usize := by scalar_tac
    simp only [c1, ↓reduceIte]
    step as ⟨i2, hi2⟩
    have c2 : ¬ i2 > 65535#usize := by scalar_tac
    simp only [c2, ↓reduceIte]
    have c3 : ¬ field >= Slice.len unit := by scalar_tac
    simp only [c3, ↓reduceIte]
    step as ⟨i5, hi5⟩
    simp only [lift, bind_ok]
    step as ⟨u1, hu1⟩
    have v1 : u1.val = wr unit.val field.val [next] := by
      rw [hu1, Slice.set_val_eq]; exact Ipv4Write.set_wr _ _ _ (by omega)
    have l1 : u1.length = unit.length := by
      show u1.val.length = unit.val.length; rw [v1, wr_length _ _ _ (by simp; omega)]
    step as ⟨i6, hi6⟩
    have b1 : i6.val = byteAt (wire u1.val) 1 := by
      rw [byteAt_w _ _ (by simp [Slice.length] at l1; omega), hi6,
        getElem!_pos u1.val 1 (by simp [Slice.length] at l1; omega)]
    step as ⟨i9, hi9, _⟩
    have hi10v : ((i6 &&& 207#u8) ||| i9).val =
        byteAt (wire u1.val) 1 / 64 * 64 + (ecn.val % 4) * 16 + byteAt (wire u1.val) 1 % 16 := by
      have hi9v : i9.val = (ecn.val &&& 3) * 16 := by
        rw [hi9, UScalar.val_and, show (3#u8 : U8).val = 3 from rfl, Nat.shiftLeft_eq]
        have : ecn.val &&& 3 < 4 := by
          rw [show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by norm_num)
        have u8s : U8.size = 256 := by simp [U8.size, U8.numBits]
        rw [u8s]; exact Nat.mod_eq_of_lt (by omega)
      rw [UScalar.val_or, UScalar.val_and, show (207#u8 : U8).val = 207 from rfl, hi9v, ← b1]
      exact ecn6_bits i6.val ecn.val (bits_lt i6)
    step as ⟨u2, hu2⟩
    have v2 : u2.val = wr u1.val 1 [(i6 &&& 207#u8) ||| i9] := by
      rw [hu2, Slice.set_val_eq]
      exact Ipv4Write.set_wr _ _ _ (by
        have : u1.val.length = unit.length := l1
        simp only [show (1#usize : Usize).val = 1 from rfl]; omega)
    have l2 : u2.length = unit.length := by
      show u2.val.length = unit.val.length
      have : u1.val.length = unit.length := l1
      rw [v2, wr_length _ _ _ (by simp; omega)]; exact l1
    step as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s
      (Array.to_slice (core.num.U16.to_be_bytes (UScalar.cast .U16 i5)))
      (by simp [hsl, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
    have hpayv : (UScalar.cast .U16 i5 : U16).val = unit.length - 40 := by
      rw [UScalar.cast_val_eq, hi5]; simp; omega
    have v3 : (back s2).val = wr u2.val 4 (Wire.beBytes 2 (unit.length - 40)) := by
      rw [hback, hs2, Slice.setSlice!_val]
      simp only [Array.to_slice, Slice.from_val]
      rw [u16_to_be_bytes, hpayv, setSlice_wr _ _ _ (by simp [Wire.length_beBytes, l2]; omega)]
    refine ⟨by simp [h40, hmax, hf], by simp, fun _ => ?_⟩
    have e_next : [UInt8.ofNat next.val] = wire [next] := by
      simp [Ipv4Encode.u8_wire]
    have e_base : overwrite (overwrite (wire unit.val) field.val [UInt8.ofNat next.val]) 4
        (natBytes 2 (unit.length - 40)) =
        wire (wr u1.val 4 (Wire.beBytes 2 (unit.length - 40))) := by
      rw [e_next, overwrite_wire, ← v1, natBytes_wire, overwrite_wire]
    rw [e_base]
    have e_b1 : byteAt (wire (wr u1.val 4 (Wire.beBytes 2 (unit.length - 40)))) 1 =
        byteAt (wire u1.val) 1 :=
      byteAt_wr _ _ _ _ (by simp [Wire.length_beBytes, Slice.length] at l1 ⊢; omega) (Or.inl (by omega))
    rw [e_b1, ← hi10v]
    have e_ecn : [UInt8.ofNat ((i6 &&& 207#u8) ||| i9).val] = wire [(i6 &&& 207#u8) ||| i9] := by
      simp [Ipv4Encode.u8_wire]
    rw [e_ecn, overwrite_wire, v3, v2]
    congr 1
    exact wr_comm u1.val [(i6 &&& 207#u8) ||| i9] (Wire.beBytes 2 (unit.length - 40)) 1 4
      (by simp) (by simp [Wire.length_beBytes, Slice.length] at l1 ⊢; omega)
  · unfold ipv6.rejoin
    rw [hh, hp]
    by_cases h1 : unit.length < 40
    · have c1 : Slice.len unit < 40#usize := by scalar_tac
      simp only [c1, ↓reduceIte, WP.spec_ok]
      exact ⟨by simp; omega, by simp, by simp⟩
    · have n1 : ¬ Slice.len unit < 40#usize := by scalar_tac
      simp only [n1, ↓reduceIte]
      step as ⟨i2, hi2⟩
      by_cases h2 : unit.length - 40 > 65535
      · have c2 : i2 > 65535#usize := by scalar_tac
        simp only [c2, ↓reduceIte, WP.spec_ok]
        exact ⟨by simp; omega, by simp, by simp⟩
      · have n2 : ¬ i2 > 65535#usize := by scalar_tac
        have c3 : field >= Slice.len unit := by
          have : ¬ field.val < unit.length := fun hf => hc ⟨by omega, by omega, hf⟩
          scalar_tac
        simp only [n2, c3, ↓reduceIte, WP.spec_ok]
        exact ⟨by simp; omega, by simp, by simp⟩

#print axioms ipv6_header_write
#print axioms ipv6_fixed_read
#print axioms ipv6_ecn_read
#print axioms ipv6_fragment_read
#print axioms ipv6_fragment_write
#print axioms ipv6_rejoin

end Ipv6Write
