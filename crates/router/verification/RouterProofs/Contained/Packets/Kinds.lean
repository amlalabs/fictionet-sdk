import RouterAcceptance.Ways
import RouterProofs.Effect.Kinds.Total
import CodecMeaning.Checksum.Folding
import AddressOctets
import CidrFacts

/-! # Address predicates and prefixes

Relates `fictionet_router::kinds` and `fictionet_core::addresses::Cidr::contains`
to the octet-level address predicates of `RouterAccept`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Packets

/-! ## Octets of `Address` -/

/-- The raw big-endian octets of a core `Address`. -/
def addrOctets : fictionet_core.addresses.Address → Octets
  | .V4 a => a.val
  | .V6 a => a.val

theorem addrOctets_eq_octetsOf (a : fictionet_core.addresses.Address) :
    addrOctets a = octetsOf a := by
  cases a <;> rfl

theorem addrOctets_len_v4 (a : Array U8 4#usize) : (addrOctets (.V4 a)).length = 4 :=
  a.property

theorem addrOctets_len_v6 (a : Array U8 16#usize) : (addrOctets (.V6 a)).length = 16 :=
  a.property

theorem addrOctets_eq_iff (a b : fictionet_core.addresses.Address) :
    addrOctets a = addrOctets b ↔ a = b := by
  constructor
  · intro h
    cases a with
    | V4 x =>
      cases b with
      | V4 y => exact congrArg fictionet_core.addresses.Address.V4 ((Array.eq_iff x y).mpr h)
      | V6 y =>
        have hlen := congrArg List.length h
        rw [addrOctets_len_v4, addrOctets_len_v6] at hlen
        omega
    | V6 x =>
      cases b with
      | V4 y =>
        have hlen := congrArg List.length h
        rw [addrOctets_len_v6, addrOctets_len_v4] at hlen
        omega
      | V6 y => exact congrArg fictionet_core.addresses.Address.V6 ((Array.eq_iff x y).mpr h)
  · intro h; rw [h]

theorem byte_eq_getElem {b : Octets} {i : Nat} (hi : i < b.length) :
    byte b i = b[i].val := by
  simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem byte_eq_getElem! {b : Octets} {i : Nat} (hi : i < b.length) :
    byte b i = b[i]!.val := by
  rw [byte_eq_getElem hi, getElem!_pos b i hi]

/-! ## Prefix mask arithmetic -/

private theorem ipMask4_getLsbD {n : Nat} (hn : n ≤ 32) (i : Nat) :
    (IpLayerHost.maskOf n).getLsbD i = decide (32 - n ≤ i ∧ i < 32) := by
  unfold IpLayerHost.maskOf RfcFormIpReading.ipMask4
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceIte, BitVec.getLsbD_zero]
    symm
    exact decide_eq_false (by omega)
  · simp only [h0, ↓reduceIte]
    by_cases h32 : 32 ≤ n
    · have heq : n = 32 := by omega
      subst heq
      simp only [le_refl, ↓reduceIte, BitVec.getLsbD_allOnes, Nat.sub_self, Nat.zero_le, true_and]
    · simp only [h32, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
      by_cases hi1 : i < 32
      · by_cases hi2 : 32 - n ≤ i
        · have hlt : ¬ i < 32 - n := by omega
          have hsub : i - (32 - n) < 32 := by omega
          simp [hi1, hi2, hlt, hsub]
        · have hlt : i < 32 - n := by omega
          simp [hi1, hi2, hlt]
      · simp [hi1]

private theorem ipMask6_getLsbD {n : Nat} (hn : n ≤ 128) (i : Nat) :
    (IpLayerHost.mask6Of n).getLsbD i = decide (128 - n ≤ i ∧ i < 128) := by
  unfold IpLayerHost.mask6Of RfcFormIpReading.ipMask6
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceIte, BitVec.getLsbD_zero]
    symm
    exact decide_eq_false (by omega)
  · simp only [h0, ↓reduceIte]
    by_cases h128 : 128 ≤ n
    · have heq : n = 128 := by omega
      subst heq
      simp only [le_refl, ↓reduceIte, BitVec.getLsbD_allOnes, Nat.sub_self, Nat.zero_le, true_and]
    · simp only [h128, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
      by_cases hi1 : i < 128
      · by_cases hi2 : 128 - n ≤ i
        · have hlt : ¬ i < 128 - n := by omega
          have hsub : i - (128 - n) < 128 := by omega
          simp [hi1, hi2, hlt, hsub]
        · have hlt : i < 128 - n := by omega
          simp [hi1, hi2, hlt]
      · simp [hi1]

private theorem bv_and_mask_toNat {w n : Nat} (_hn : n ≤ w) (m : BitVec w)
    (hm : ∀ i, m.getLsbD i = decide (w - n ≤ i ∧ i < w)) (x : BitVec w) :
    (x &&& m).toNat = (x.toNat / 2 ^ (w - n)) * 2 ^ (w - n) := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  show (x &&& m).getLsbD i = _
  rw [BitVec.getLsbD_and, hm i]
  by_cases hi : i < w
  · by_cases hge : w - n ≤ i
    · have hadd : w - n + (i - (w - n)) = i := by omega
      rw [show x.getLsbD i = x.toNat.testBit i from rfl]
      simp [hi, hge, hadd]
    · simp [hi, hge]
  · have hlt : x.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases hge : w - n ≤ i
    · have hadd : w - n + (i - (w - n)) = i := by omega
      simp [hi, hge, hadd, Nat.testBit_lt_two_pow hlt]
    · simp [hi, hge]

private theorem bv_and_not_mask_toNat {w n : Nat} (hn : n ≤ w) (m : BitVec w)
    (hm : ∀ i, m.getLsbD i = decide (w - n ≤ i ∧ i < w)) (x : BitVec w) :
    (x &&& ~~~m).toNat = x.toNat % 2 ^ (w - n) := by
  rw [← Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  show (x &&& ~~~m).getLsbD i = _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hm i]
  have hbit : x.getLsbD i = x.toNat.testBit i := rfl
  rw [hbit]
  by_cases hlow : i < w - n
  · have hi : i < w := by omega
    have hnge : ¬ (w - n ≤ i) := by omega
    simp [hlow, hi, hnge]
  · by_cases hi : i < w
    · have hge : w - n ≤ i := by omega
      simp [hlow, hi, hge]
    · simp [hlow, hi]

private theorem bv_not_mask_toNat {w n : Nat} (hn : n ≤ w) (m : BitVec w)
    (hm : ∀ i, m.getLsbD i = decide (w - n ≤ i ∧ i < w)) :
    (~~~m).toNat = 2 ^ (w - n) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  show (~~~m).getLsbD i = _
  rw [BitVec.getLsbD_not, hm i]
  by_cases hlow : i < w - n
  · have hi : i < w := by omega
    have hnge : ¬ (w - n ≤ i) := by omega
    simp [hlow, hi, hnge]
  · by_cases hi : i < w
    · have hge : w - n ≤ i := by omega
      simp [hlow, hi, hge]
    · simp [hlow, hi]

private theorem leadingZeros_le {w : Nat} (x : BitVec w) :
    BitVec.leadingZeros x ≤ w := by
  unfold BitVec.leadingZeros
  split <;> omega

private theorem leadingZeros_ge_iff {w : Nat} (x : BitVec w) (n : Nat) :
    n ≤ BitVec.leadingZeros x ↔ n ≤ w ∧ x.toNat < 2 ^ (w - n) := by
  unfold BitVec.leadingZeros
  by_cases hx : x = 0
  · subst hx
    have hpos : 0 < 2 ^ (w - n) := Nat.pow_pos (by decide)
    simp [hpos]
  · simp only [hx, ↓reduceIte]
    have hne : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
    have hpow_le : 2 ^ Nat.log 2 x.toNat ≤ x.toNat := Nat.pow_log_le_self 2 hne
    have hlt_succ : x.toNat < 2 ^ (Nat.log 2 x.toNat + 1) := Nat.lt_pow_succ_log_self (by decide) x.toNat
    have hlog_lt : Nat.log 2 x.toNat < w := by
      by_contra hc
      have : 2 ^ w ≤ 2 ^ Nat.log 2 x.toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have := x.isLt; omega
    constructor
    · intro hle
      have : 2 ^ (Nat.log 2 x.toNat + 1) ≤ 2 ^ (w - n) := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨hnw, hlt⟩
      have hlog_sub : Nat.log 2 x.toNat < w - n := by
        by_contra hc
        have : 2 ^ (w - n) ≤ 2 ^ Nat.log 2 x.toNat := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega

private theorem bv_xor_lt_pow_iff {w k : Nat} (a b : BitVec w) :
    (a ^^^ b).toNat < 2 ^ k ↔ a.toNat / 2 ^ k = b.toNat / 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hlt_zero : (a ^^^ b).toNat < 2 ^ k ↔ (a ^^^ b).toNat / 2 ^ k = 0 := by
    constructor
    · exact Nat.div_eq_of_lt
    · intro h
      have hdm := Nat.div_add_mod (a ^^^ b).toNat (2 ^ k)
      have hml := Nat.mod_lt (a ^^^ b).toNat hpos
      rw [h, Nat.mul_zero, Nat.zero_add] at hdm
      omega
  rw [hlt_zero]
  have hbits : ∀ i, ((a ^^^ b).toNat / 2 ^ k).testBit i =
      xor ((a.toNat / 2 ^ k).testBit i) ((b.toNat / 2 ^ k).testBit i) := fun i => by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      BitVec.toNat_xor, Nat.testBit_xor]
  constructor
  · intro hz
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => n.testBit i) hz
    rw [hbits i, Nat.zero_testBit] at hi
    cases h1 : (a.toNat / 2 ^ k).testBit i <;> cases h2 : (b.toNat / 2 ^ k).testBit i <;> simp_all
  · intro heq
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hbits i, heq, Nat.zero_testBit]
    cases (b.toNat / 2 ^ k).testBit i <;> rfl

private theorem covers_eq_div {net a : Octets} {n : Nat} (hlen : net.length = a.length) :
    Covers net n a ↔
      n ≤ 8 * a.length ∧
      Wire.beNat a / 2 ^ (8 * a.length - n) = Wire.beNat net / 2 ^ (8 * a.length - n) := by
  have hltA : Wire.beNat a < 2 ^ (8 * a.length) := by
    have h := Wire.beNat_lt a
    rwa [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul] at h
  have hltN : Wire.beNat net < 2 ^ (8 * a.length) := by
    have h := Wire.beNat_lt net
    rw [hlen] at h
    rwa [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul] at h
  simp only [Covers, FictionetSpec.Router.Route.covers, hlen, true_and, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltN]

/-! ## Semantic specifications of `kinds` -/

theorem same_spec (a b : fictionet_core.addresses.Address) :
    kinds.same a b = ok (decide (addrOctets a = addrOctets b)) := by
  unfold kinds.same
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      simp only [lift, Std.bind_ok, ok.injEq]
      by_cases heq : core.num.U32.from_be_bytes x = core.num.U32.from_be_bytes y
      · have hxy : x = y := AddressOctets.u32_from_be_bytes_inj x y heq
        subst hxy
        simp [addrOctets]
      · have hne : addrOctets (.V4 x) ≠ addrOctets (.V4 y) := by
          intro h
          exact heq (congrArg core.num.U32.from_be_bytes ((Array.eq_iff x y).mpr h))
        simp [heq, hne]
    | V6 y =>
      have hne : addrOctets (.V4 x) ≠ addrOctets (.V6 y) := by
        intro h
        have hlen := congrArg List.length h
        rw [addrOctets_len_v4, addrOctets_len_v6] at hlen
        omega
      simp [hne]
  | V6 x =>
    cases b with
    | V4 y =>
      have hne : addrOctets (.V6 x) ≠ addrOctets (.V4 y) := by
        intro h
        have hlen := congrArg List.length h
        rw [addrOctets_len_v6, addrOctets_len_v4] at hlen
        omega
      simp [hne]
    | V6 y =>
      simp only [lift, Std.bind_ok, ok.injEq]
      by_cases heq : core.num.U128.from_be_bytes x = core.num.U128.from_be_bytes y
      · have hxy : x = y := AddressOctets.u128_from_be_bytes_inj x y heq
        subst hxy
        simp [addrOctets]
      · have hne : addrOctets (.V6 x) ≠ addrOctets (.V6 y) := by
          intro h
          exact heq (congrArg core.num.U128.from_be_bytes ((Array.eq_iff x y).mpr h))
        simp [heq, hne]

theorem same_eq_true_iff (a b : fictionet_core.addresses.Address) :
    kinds.same a b = ok true ↔ addrOctets a = addrOctets b := by
  rw [same_spec]
  simp only [ok.injEq, decide_eq_true_eq]

theorem same_eq_iff_eq (a b : fictionet_core.addresses.Address) :
    kinds.same a b = ok true ↔ a = b :=
  (same_eq_true_iff a b).trans (addrOctets_eq_iff a b)

theorem same_family_spec (a b : fictionet_core.addresses.Address) :
    kinds.same_family a b = ok (decide ((addrOctets a).length = (addrOctets b).length)) := by
  unfold kinds.same_family
  cases a with
  | V4 x =>
    cases b with
    | V4 y => simp [addrOctets_len_v4]
    | V6 y => simp [addrOctets_len_v4, addrOctets_len_v6]
  | V6 x =>
    cases b with
    | V4 y => simp [addrOctets_len_v6, addrOctets_len_v4]
    | V6 y => simp [addrOctets_len_v6]

theorem is_v4_spec (a : fictionet_core.addresses.Address) :
    kinds.is_v4 a = ok (decide ((addrOctets a).length = 4)) := by
  unfold kinds.is_v4
  cases a with
  | V4 x => simp [addrOctets_len_v4]
  | V6 x => simp [addrOctets_len_v6]

theorem cidr_contains_spec (own : fictionet_core.addresses.Cidr)
    (a : fictionet_core.addresses.Address) :
    ∃ b, fictionet_core.addresses.Cidr.contains own a = ok b ∧
      (b = true ↔ Covers (addrOctets own.address) own.length.val (addrOctets a)) := by
  unfold fictionet_core.addresses.Cidr.contains
  cases haddr : own.address with
  | V4 x =>
    cases a with
    | V4 y =>
      refine ⟨_, by simp only [lift, Std.bind_ok]; rfl, ?_⟩
      have hlen : (addrOctets (.V4 x)).length = (addrOctets (.V4 y)).length := by
        rw [addrOctets_len_v4, addrOctets_len_v4]
      rw [covers_eq_div hlen, addrOctets_len_v4]
      set i := core.num.U32.from_be_bytes x
      set i1 := core.num.U32.from_be_bytes y
      have hlz_le : BitVec.leadingZeros (i.bv ^^^ i1.bv) ≤ 32 := leadingZeros_le _
      have hlz_val : (core.num.U32.leading_zeros (i ^^^ i1)).val = BitVec.leadingZeros (i.bv ^^^ i1.bv) := by
        have hbv : (i ^^^ i1).bv = i.bv ^^^ i1.bv := rfl
        simp only [core.num.U32.leading_zeros, hbv]
        simp [UScalar.val]; omega
      have hcast_val : (UScalar.cast .U32 own.length : U32).val = own.length.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        have : own.length.val < 256 := own.length.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      have hge_iff : decide (core.num.U32.leading_zeros (i ^^^ i1) ≥ UScalar.cast .U32 own.length) = true ↔
          own.length.val ≤ BitVec.leadingZeros (i.bv ^^^ i1.bv) := by
        rw [decide_eq_true_eq, ge_iff_le]
        change (UScalar.cast .U32 own.length : U32).val ≤ (core.num.U32.leading_zeros (i ^^^ i1)).val ↔ _
        rw [hcast_val, hlz_val]
      have hxb : i.bv.toNat = Wire.beNat x.val := CodecMeaning.u32_from_be_bytes x
      have hyb : i1.bv.toNat = Wire.beNat y.val := CodecMeaning.u32_from_be_bytes y
      rw [hge_iff, leadingZeros_ge_iff, bv_xor_lt_pow_iff, hxb, hyb]
      simp only [addrOctets, show 8 * 4 = 32 from rfl, eq_comm]
    | V6 y =>
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro hc; have hlen := hc.1; rw [addrOctets_len_v4, addrOctets_len_v6] at hlen; omega
  | V6 x =>
    cases a with
    | V4 y =>
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro hc; have hlen := hc.1; rw [addrOctets_len_v6, addrOctets_len_v4] at hlen; omega
    | V6 y =>
      refine ⟨_, by simp only [lift, Std.bind_ok]; rfl, ?_⟩
      have hlen : (addrOctets (.V6 x)).length = (addrOctets (.V6 y)).length := by
        rw [addrOctets_len_v6, addrOctets_len_v6]
      rw [covers_eq_div hlen, addrOctets_len_v6]
      set i := core.num.U128.from_be_bytes x
      set i1 := core.num.U128.from_be_bytes y
      have hlz_le : BitVec.leadingZeros (i.bv ^^^ i1.bv) ≤ 128 := leadingZeros_le _
      have hlz_val : (core.num.U128.leading_zeros (i ^^^ i1)).val = BitVec.leadingZeros (i.bv ^^^ i1.bv) := by
        have hbv : (i ^^^ i1).bv = i.bv ^^^ i1.bv := rfl
        simp only [core.num.U128.leading_zeros, hbv]
        simp [UScalar.val]; omega
      have hcast_val : (UScalar.cast .U32 own.length : U32).val = own.length.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        have : own.length.val < 256 := own.length.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      have hge_iff : decide (core.num.U128.leading_zeros (i ^^^ i1) ≥ UScalar.cast .U32 own.length) = true ↔
          own.length.val ≤ BitVec.leadingZeros (i.bv ^^^ i1.bv) := by
        rw [decide_eq_true_eq, ge_iff_le]
        change (UScalar.cast .U32 own.length : U32).val ≤ (core.num.U128.leading_zeros (i ^^^ i1)).val ↔ _
        rw [hcast_val, hlz_val]
      have hxb : i.bv.toNat = Wire.beNat x.val := CodecMeaning.u128_from_be_bytes x
      have hyb : i1.bv.toNat = Wire.beNat y.val := CodecMeaning.u128_from_be_bytes y
      rw [hge_iff, leadingZeros_ge_iff, bv_xor_lt_pow_iff, hxb, hyb]
      simp only [addrOctets, show 8 * 16 = 128 from rfl, eq_comm]

theorem is_broadcast_of_spec (own : fictionet_core.addresses.Cidr)
    (a : fictionet_core.addresses.Address) :
    ∃ b, kinds.is_broadcast_of own a = ok b ∧
      (b = true ↔ BroadcastOf (addrOctets own.address) own.length.val (addrOctets a)) := by
  unfold kinds.is_broadcast_of
  cases a with
  | V4 y =>
    obtain ⟨m, hm, hmbv⟩ := Library.ok_of_spec (IpLayerHost.mask4_spec own.length)
    obtain ⟨cb, hcb, hcb_iff⟩ := cidr_contains_spec own (.V4 y)
    refine ⟨_, by simp only [CidrFacts.length_eq, hm, hcb, lift, Std.bind_ok]; rfl, ?_⟩
    rw [BroadcastOf, addrOctets_len_v4]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_and, hcb_iff]
    have hyb : (core.num.U32.from_be_bytes y).bv.toNat = Wire.beNat y.val :=
      CodecMeaning.u32_from_be_bytes y
    constructor
    · rintro ⟨⟨hlt31, hcov⟩, hhost⟩
      have hlt : own.length.val < 31 := by scalar_tac
      have hle32 : own.length.val ≤ 32 := by omega
      refine ⟨hlt, hcov, ?_⟩
      rcases hhost with hz | hall
      · right
        have hz' := congrArg UScalar.val hz
        change ((core.num.U32.from_be_bytes y).bv &&& ~~~m.bv).toNat = 0 at hz'
        rw [hmbv, bv_and_not_mask_toNat hle32 _ (ipMask4_getLsbD hle32), hyb] at hz'
        exact hz'
      · left
        have ha' := congrArg UScalar.val hall
        change ((core.num.U32.from_be_bytes y).bv &&& ~~~m.bv).toNat = (~~~m.bv).toNat at ha'
        rw [hmbv, bv_and_not_mask_toNat hle32 _ (ipMask4_getLsbD hle32),
          bv_not_mask_toNat hle32 _ (ipMask4_getLsbD hle32), hyb] at ha'
        exact ha'
    · rintro ⟨hlt, hcov, hhost⟩
      have hle32 : own.length.val ≤ 32 := by omega
      refine ⟨⟨by scalar_tac, hcov⟩, ?_⟩
      rcases hhost with hall | hz
      · right
        apply (UScalar.eq_equiv_bv_eq _ _).mpr
        apply BitVec.eq_of_toNat_eq
        show ((core.num.U32.from_be_bytes y).bv &&& ~~~m.bv).toNat = (~~~m.bv).toNat
        rw [hmbv, bv_and_not_mask_toNat hle32 _ (ipMask4_getLsbD hle32),
          bv_not_mask_toNat hle32 _ (ipMask4_getLsbD hle32), hyb]
        exact hall
      · left
        apply (UScalar.eq_equiv_bv_eq _ _).mpr
        apply BitVec.eq_of_toNat_eq
        show ((core.num.U32.from_be_bytes y).bv &&& ~~~m.bv).toNat = 0
        rw [hmbv, bv_and_not_mask_toNat hle32 _ (ipMask4_getLsbD hle32), hyb]
        exact hz
  | V6 y =>
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, BroadcastOf, addrOctets_len_v6]
    intro h; omega

private theorem u8_and_192_eq_128 (x : U8) :
    (x &&& 192#u8) = 128#u8 ↔ 128 ≤ x.val ∧ x.val < 192 := by
  have hx : x.val < 256 := x.hBounds
  have hv : (x &&& 192#u8).val = x.val / 64 * 64 := by
    rw [UScalar.val_and]; change x.val &&& 192 = _
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases h6 : i < 6
    · have h1 : (192 : Nat).testBit i = false := by
        match i, h6 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
        | _ + 6, h => exact absurd h (by omega)
      have h2 : (x.val / 64 * 64).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        match i, h6 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact decide_eq_false (by omega)
        | _ + 6, h => exact absurd h (by omega)
      rw [h1, h2, Bool.and_false]
    · by_cases hi6 : i = 6
      · subst hi6
        rw [show (192 : Nat).testBit 6 = true by decide, Bool.and_true,
          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          show x.val / 64 * 64 / 2 ^ 6 % 2 = x.val / 2 ^ 6 % 2 by omega]
      · by_cases hi7 : i = 7
        · subst hi7
          rw [show (192 : Nat).testBit 7 = true by decide, Bool.and_true,
            Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            show x.val / 64 * 64 / 2 ^ 7 % 2 = x.val / 2 ^ 7 % 2 by omega]
        · have hge : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (by omega : 192 < 2 ^ i),
            Nat.testBit_lt_two_pow (by omega : x.val / 64 * 64 < 2 ^ i), Bool.and_false]
  constructor
  · intro h
    have h1 := congrArg UScalar.val h
    rw [hv] at h1
    change x.val / 64 * 64 = 128 at h1
    omega
  · intro h
    exact UScalar.eq_of_val_eq (by rw [hv]; change x.val / 64 * 64 = 128; omega)

theorem is_link_local_spec (a : fictionet_core.addresses.Address) :
    ∃ b, kinds.is_link_local a = ok b ∧ (b = true ↔ LinkLocal (addrOctets a)) := by
  unfold kinds.is_link_local
  cases a with
  | V4 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    have h1 : Array.index_usize arr 1#usize = ok arr.val[1] := by simp [Array.index_usize, arr.property]
    refine ⟨_, by simp only [h0, h1, Std.bind_ok]; rfl, ?_⟩
    have hb0 : byte arr.val 0 = arr.val[0].val := byte_eq_getElem (by rw [arr.property]; decide)
    have hb1 : byte arr.val 1 = arr.val[1].val := byte_eq_getElem (by rw [arr.property]; decide)
    have hlt0 : arr.val[0].val < 256 := arr.val[0].hBounds
    have hlt1 : arr.val[1].val < 256 := arr.val[1].hBounds
    have hlen : arr.val.length = 4 := arr.property
    simp only [LinkLocal, addrOctets, hlen, pair, hb0, hb1, Bool.and_eq_true,
      decide_eq_true_eq, true_and, (by decide : ¬ (4 = 16)), false_and, or_false]
    constructor
    · rintro ⟨e0, e1⟩
      have v0 : arr.val[0].val = 169 := by rw [e0]; rfl
      have v1 : arr.val[1].val = 254 := by rw [e1]; rfl
      omega
    · intro hp
      exact ⟨UScalar.eq_of_val_eq (by change arr.val[0].val = 169; omega),
             UScalar.eq_of_val_eq (by change arr.val[1].val = 254; omega)⟩
  | V6 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    have h1 : Array.index_usize arr 1#usize = ok arr.val[1] := by simp [Array.index_usize, arr.property]
    refine ⟨_, by simp only [h0, h1, lift, Std.bind_ok]; rfl, ?_⟩
    have hb0 : byte arr.val 0 = arr.val[0].val := byte_eq_getElem (by rw [arr.property]; decide)
    have hb1 : byte arr.val 1 = arr.val[1].val := byte_eq_getElem (by rw [arr.property]; decide)
    have hlt0 : arr.val[0].val < 256 := arr.val[0].hBounds
    have hlt1 : arr.val[1].val < 256 := arr.val[1].hBounds
    have hlen : arr.val.length = 16 := arr.property
    simp only [LinkLocal, addrOctets, hlen, pair, hb0, hb1, Bool.and_eq_true,
      decide_eq_true_eq, true_and, (by decide : ¬ (16 = 4)), false_and, false_or,
      u8_and_192_eq_128]
    constructor
    · rintro ⟨e0, hlo, hhi⟩
      have v0 : arr.val[0].val = 254 := by rw [e0]; rfl
      omega
    · intro hp
      exact ⟨UScalar.eq_of_val_eq (by change arr.val[0].val = 254; omega), by omega, by omega⟩

theorem is_group_of_routers_spec (a : fictionet_core.addresses.Address) :
    ∃ b, kinds.is_group_of_routers a = ok b ∧ (b = true ↔ GroupOfRouters (addrOctets a)) := by
  unfold kinds.is_group_of_routers
  cases a with
  | V4 arr =>
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, GroupOfRouters, addrOctets_len_v4]
    intro h; omega
  | V6 arr =>
    have hval : (core.num.U128.from_be_bytes arr).val = Wire.beNat arr.val :=
      CodecMeaning.u128_from_be_bytes arr
    have hlen : arr.val.length = 16 := arr.property
    simp only [lift, Std.bind_ok]
    split
    · rename_i h
      refine ⟨true, rfl, ?_⟩
      simp only [true_iff, GroupOfRouters, addrOctets, hlen, true_and, List.mem_cons,
        List.not_mem_nil, or_false]
      left; rw [← hval, h]; decide
    · rename_i h
      refine ⟨true, rfl, ?_⟩
      simp only [true_iff, GroupOfRouters, addrOctets, hlen, true_and, List.mem_cons,
        List.not_mem_nil, or_false]
      right; left; rw [← hval, h]; decide
    · rename_i h
      refine ⟨true, rfl, ?_⟩
      simp only [true_iff, GroupOfRouters, addrOctets, hlen, true_and, List.mem_cons,
        List.not_mem_nil, or_false]
      right; right; rw [← hval, h]; decide
    · rename_i hn1 hn2 hn3
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, GroupOfRouters, addrOctets, hlen, true_and,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro (e1 | e2 | e3)
      · exact hn1 (UScalar.eq_of_val_eq (by rw [hval, e1]; decide))
      · exact hn2 (UScalar.eq_of_val_eq (by rw [hval, e2]; decide))
      · exact hn3 (UScalar.eq_of_val_eq (by rw [hval, e3]; decide))

theorem anycast_of_spec (own : fictionet_core.addresses.Cidr) :
    ∃ o, kinds.anycast_of own = ok o ∧
      ∀ a, o = some a ↔ AnycastOf (addrOctets own.address) own.length.val (addrOctets a) := by
  unfold kinds.anycast_of
  simp only [CidrFacts.address_eq, Std.bind_ok]
  cases haddr : own.address with
  | V4 x =>
    refine ⟨none, rfl, fun a => ?_⟩
    simp only [reduceCtorEq, false_iff, AnycastOf]
    rintro ⟨hlen, _, hc, _⟩
    have := hc.1
    rw [addrOctets_len_v4] at this
    omega
  | V6 arr =>
    simp only [CidrFacts.length_eq, Std.bind_ok]
    by_cases hlt : own.length < 127#u8
    · have hlt' : own.length.val < 127 := by scalar_tac
      have hle128 : own.length.val ≤ 128 := by omega
      obtain ⟨m, hm, hmbv⟩ := Library.ok_of_spec (IpLayerHost.mask6_spec own.length)
      set masked : U128 := core.num.U128.from_be_bytes arr &&& m
      set out : Array U8 16#usize := core.num.U128.to_be_bytes masked
      refine ⟨some (.V6 out), ?_, fun a => ?_⟩
      · simp only [hlt, ↓reduceIte, lift, hm, fictionet_core.addresses.Address.v6, Std.bind_ok]
        rfl
      · have hmask_val : masked.val = (Wire.beNat arr.val / 2 ^ (128 - own.length.val)) * 2 ^ (128 - own.length.val) := by
          change ((core.num.U128.from_be_bytes arr).bv &&& m.bv).toNat = _
          rw [hmbv, bv_and_mask_toNat hle128 _ (ipMask6_getLsbD hle128)]
          have : (core.num.U128.from_be_bytes arr).bv.toNat = Wire.beNat arr.val :=
            CodecMeaning.u128_from_be_bytes arr
          rw [this]
        have hout_be : Wire.beNat out.val = masked.val := by
          rw [← CodecMeaning.u128_from_be_bytes out, AddressOctets.u128_from_to]
        constructor
        · intro heq
          cases heq
          have hlen : (addrOctets (.V6 arr)).length = (addrOctets (.V6 out)).length := by
            rw [addrOctets_len_v6, addrOctets_len_v6]
          rw [AnycastOf, covers_eq_div hlen, addrOctets_len_v6]
          have hpos : 0 < 2 ^ (128 - own.length.val) := Nat.pow_pos (by decide)
          refine ⟨rfl, hlt', ⟨hle128, ?_⟩, ?_⟩
          · rw [addrOctets, addrOctets, hout_be, hmask_val, Nat.mul_div_cancel _ hpos]
          · rw [addrOctets, hout_be, hmask_val, Nat.mul_mod_left]
        · intro hany
          cases a with
          | V4 y =>
            have h16 := hany.1
            rw [addrOctets_len_v4] at h16
            omega
          | V6 y =>
            have hlen : (addrOctets (.V6 arr)).length = (addrOctets (.V6 y)).length := by
              rw [addrOctets_len_v6, addrOctets_len_v6]
            rw [AnycastOf, covers_eq_div hlen, addrOctets_len_v6] at hany
            obtain ⟨_, _, ⟨_, hdiv⟩, hmod⟩ := hany
            simp only [addrOctets, show 8 * 16 = 128 from rfl] at hdiv hmod
            have hy_eq : Wire.beNat y.val = masked.val := by
              rw [hmask_val, ← hdiv]
              have hdm := Nat.div_add_mod (Wire.beNat y.val) (2 ^ (128 - own.length.val))
              rw [hmod, Nat.add_zero] at hdm
              rw [Nat.mul_comm]
              exact hdm.symm
            have hfrom : core.num.U128.from_be_bytes out = core.num.U128.from_be_bytes y :=
              UScalar.eq_of_val_eq (by
                rw [CodecMeaning.u128_from_be_bytes out, CodecMeaning.u128_from_be_bytes y,
                  hout_be, hy_eq])
            rw [AddressOctets.u128_from_be_bytes_inj out y hfrom]
    · have hge : 127 ≤ own.length.val := by scalar_tac
      refine ⟨none, by simp only [hlt, ↓reduceIte], fun a => ?_⟩
      simp only [reduceCtorEq, false_iff, AnycastOf]
      rintro ⟨_, hlt', _, _⟩
      omega

theorem is_group_spec (a : fictionet_core.addresses.Address) :
    ∃ b, kinds.is_group a = ok b ∧ (b = true ↔ Group (addrOctets a)) := by
  unfold kinds.is_group
  cases a with
  | V4 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    obtain ⟨i1, hi1, hi1v, _⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec arr.val[0] 4#i32 (by decide) (by decide))
    refine ⟨_, by simp only [h0, hi1, lift, Std.bind_ok]; rfl, ?_⟩
    have hb0 : byte arr.val 0 = arr.val[0].val := byte_eq_getElem (by rw [arr.property]; decide)
    have hsh : i1.val = byte arr.val 0 / 16 := by
      rw [hi1v, hb0, Nat.shiftRight_eq_div_pow]; rfl
    have hbe : (core.num.U32.from_be_bytes arr).val = Wire.beNat arr.val :=
      CodecMeaning.u32_from_be_bytes arr
    have hmax : (core.num.U32.MAX : U32).val = 0xffffffff := by decide
    have hlen : arr.val.length = 4 := arr.property
    simp only [RouterAccept.Group, addrOctets, hlen, Bool.or_eq_true, decide_eq_true_eq, true_and,
      (by decide : ¬ (4 = 16)), false_and, or_false]
    constructor
    · rintro (e1 | e2)
      · left; rw [← hsh, e1]; rfl
      · right; rw [← hbe, e2, hmax]
    · rintro (e1 | e2)
      · left; exact UScalar.eq_of_val_eq (by rw [hsh, e1]; rfl)
      · right; exact UScalar.eq_of_val_eq (by rw [hbe, e2, hmax])
  | V6 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    refine ⟨_, by simp only [h0, Std.bind_ok]; rfl, ?_⟩
    have hb0 : byte arr.val 0 = arr.val[0].val := byte_eq_getElem (by rw [arr.property]; decide)
    have hlen : arr.val.length = 16 := arr.property
    simp only [RouterAccept.Group, addrOctets, hlen, decide_eq_true_eq, true_and,
      (by decide : ¬ (16 = 4)), false_and, false_or, hb0]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)

theorem is_group_of_link_spec (a : fictionet_core.addresses.Address) :
    ∃ b, kinds.is_group_of_link a = ok b ∧ (b = true ↔ GroupOfLink (addrOctets a)) := by
  unfold kinds.is_group_of_link
  cases a with
  | V4 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    have h1 : Array.index_usize arr 1#usize = ok arr.val[1] := by simp [Array.index_usize, arr.property]
    have h2 : Array.index_usize arr 2#usize = ok arr.val[2] := by simp [Array.index_usize, arr.property]
    refine ⟨_, by simp only [h0, h1, h2, Std.bind_ok]; rfl, ?_⟩
    have hlen : arr.val.length = 4 := arr.property
    have hlist : arr.val = [arr.val[0], arr.val[1], arr.val[2], arr.val[3]] := by
      apply List.ext_getElem (by simp [hlen])
      intro k hk1 _
      have hk4 : k < 4 := by omega
      match k, hk4 with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, h => exact absurd h (by omega)
    have hbe : Wire.beNat arr.val =
        ((arr.val[0].val * 256 + arr.val[1].val) * 256 + arr.val[2].val) * 256 + arr.val[3].val := by
      conv_lhs => rw [hlist]
      simp [Wire.beNat]
    have hb0 : byte arr.val 0 = arr.val[0].val := byte_eq_getElem (by rw [arr.property]; decide)
    have hlt0 : arr.val[0].val < 256 := arr.val[0].hBounds
    have hlt1 : arr.val[1].val < 256 := arr.val[1].hBounds
    have hlt2 : arr.val[2].val < 256 := arr.val[2].hBounds
    have hlt3 : arr.val[3].val < 256 := arr.val[3].hBounds
    simp only [GroupOfLink, addrOctets, hlen, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, true_and, (by decide : ¬ (4 = 16)), false_and, or_false, hb0, hbe]
    constructor
    · rintro (e0 | ⟨⟨e0, e1⟩, e2⟩)
      · left; rw [e0]; rfl
      · right
        have v0 : arr.val[0].val = 224 := by rw [e0]; rfl
        have v1 : arr.val[1].val = 0 := by rw [e1]; rfl
        have v2 : arr.val[2].val = 0 := by rw [e2]; rfl
        omega
    · rintro (e0 | hdiv)
      · left; exact UScalar.eq_of_val_eq (by rw [e0]; rfl)
      · right
        exact ⟨⟨UScalar.eq_of_val_eq (by change arr.val[0].val = 224; omega),
                UScalar.eq_of_val_eq (by change arr.val[1].val = 0; omega)⟩,
               UScalar.eq_of_val_eq (by change arr.val[2].val = 0; omega)⟩
  | V6 arr =>
    have h1 : Array.index_usize arr 1#usize = ok arr.val[1] := by simp [Array.index_usize, arr.property]
    refine ⟨_, by simp only [h1, lift, Std.bind_ok]; rfl, ?_⟩
    have hb1 : byte arr.val 1 = arr.val[1].val := byte_eq_getElem (by rw [arr.property]; decide)
    have hand : (arr.val[1] &&& 15#u8).val = byte arr.val 1 % 16 := by
      rw [UScalar.val_and, hb1, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have hlen : arr.val.length = 16 := arr.property
    simp only [GroupOfLink, addrOctets, hlen, decide_eq_true_eq, true_and,
      (by decide : ¬ (16 = 4)), false_and, false_or]
    constructor
    · intro hle
      have : (arr.val[1] &&& 15#u8).val ≤ 2 := by scalar_tac
      omega
    · intro hle
      scalar_tac

theorem is_unicast_spec (a : fictionet_core.addresses.Address) :
    ∃ b, kinds.is_unicast a = ok b ∧
      (b = true ↔ match a with
        | .V4 x => Wire.beNat x.val / 2 ^ 24 ≠ 0 ∧ Wire.beNat x.val / 2 ^ 24 ≠ 127 ∧
            Wire.beNat x.val / 2 ^ 28 < 14 ∧ Wire.beNat x.val ≠ 2852061183
        | .V6 x => 1 < Wire.beNat x.val ∧ Wire.beNat x.val / 2 ^ 120 ≠ 255) := by
  unfold kinds.is_unicast
  cases a with
  | V4 arr =>
    obtain ⟨b, hb, hiff⟩ := Library.ok_of_spec (IpLayerRoutes.is_unicast4_spec (core.num.U32.from_be_bytes arr))
    refine ⟨b, by simp only [lift, Std.bind_ok, hb], ?_⟩
    have hbe : (core.num.U32.from_be_bytes arr).bv.toNat = Wire.beNat arr.val :=
      CodecMeaning.u32_from_be_bytes arr
    unfold FictionetSpec.Ip.validUnicast4 at hiff
    rw [hbe] at hiff
    have hne : (core.num.U32.from_be_bytes arr).bv ≠ 0xA9FEFFFF#32 ↔ Wire.beNat arr.val ≠ 2852061183 := by
      constructor
      · intro h heq; exact h (BitVec.eq_of_toNat_eq (by rw [hbe, heq]; rfl))
      · intro h heq; exact h (by rw [← hbe, heq]; rfl)
    exact hiff.trans (by simp [hne])
  | V6 arr =>
    simp only [lift, Std.bind_ok]
    unfold kinds.may_hold
    obtain ⟨b, hb, hiff⟩ := IpLayerTop.addrs_valid_answers _
      (Array.to_slice (Std.Array.empty fictionet_layer_ip.Cidr4))
      (Array.to_slice (Array.make 1#usize [
        ({ address := core.num.U128.from_be_bytes arr, «prefix» := 128#u8 } : fictionet_layer_ip.Cidr6)]))
    refine ⟨b, hb, ?_⟩
    have hnot : b = true ↔ ¬ b = false := by cases b <;> simp
    rw [hnot, hiff]
    have hbe : (core.num.U128.from_be_bytes arr).val = Wire.beNat arr.val :=
      CodecMeaning.u128_from_be_bytes arr
    have h128 : ¬ (128 < (128#u8 : U8).val) := by decide
    simp only [Array.val_to_slice, Array.make, Array.from_val, Std.Array.empty,
      List.not_mem_nil, false_and, exists_false, false_or, List.mem_singleton, exists_eq_left,
      IpLayerTop.NotForHosts6, hbe, h128, not_or, not_le]

end RouterProofs.Contained.Packets
