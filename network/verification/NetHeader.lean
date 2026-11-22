module

public import FictionetCore
public import FictionetNetwork
public import NetworkSpec
public import WirePrelude
public import AddressOctets

@[expose] public section

/-! # The destination of a packet

`fictionet_network.header.destination`, translated from `network/src/header.rs`, reads
exactly the destination `NetworkSpec.destination` reads, for every slice of
bytes. The spec's bytes are Lean's `UInt8`; the translation's are Aeneas's
`U8`. `specBytes` carries each octet's bits across unchanged.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core

namespace NetHeader

/-- The translation's octets as the spec's. -/
def specBytes (l : List U8) : NetworkSpec.Bytes := l.map (fun b => UInt8.ofBitVec b.bv)

/-- The translation's address as the spec's: the number its octets spell. -/
def specAddress : fictionet_core.addresses.Address → NetworkSpec.Address
  | .V4 v => .v4 (core.num.U32.from_be_bytes v).val
  | .V6 v => .v6 (core.num.U128.from_be_bytes v).val

theorem specByte_toNat (b : U8) : (UInt8.ofBitVec b.bv).toNat = b.val := rfl

theorem length_specBytes (l : List U8) : (specBytes l).length = l.length := by
  simp [specBytes]

theorem byte_specBytes (l : List U8) (i : Nat) (h : i < l.length) :
    NetworkSpec.byte (specBytes l) i = l[i].val := by
  simp [NetworkSpec.byte, specBytes, List.getElem?_eq_getElem h]

theorem number_specBytes (l : List U8) (start count : Nat) :
    NetworkSpec.number (specBytes l) start count = Wire.beNat ((l.drop start).take count) := by
  simp only [NetworkSpec.number, specBytes, ← List.map_drop, ← List.map_take, List.foldl_map,
    Wire.beNat]
  rfl

/-- The byte at `start + k` extends the number read from `start`. -/
theorem beNat_take_succ (l : List U8) (start k : Nat) (h : start + k < l.length) :
    Wire.beNat ((l.drop start).take (k + 1)) =
      Wire.beNat ((l.drop start).take k) * 256 + l[start + k].val := by
  have hk : k < (l.drop start).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, Wire.beNat_append_byte]
  simp

theorem beNat_take_lt (l : List U8) (start k : Nat) :
    Wire.beNat ((l.drop start).take k) < 256 ^ k := by
  have h := Wire.beNat_lt ((l.drop start).take k)
  have hl : ((l.drop start).take k).length ≤ k := List.length_take_le _ _
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hl)

theorem ite_none {α : Type} {c : Prop} [Decidable c] (a : α) (h : ¬ c) :
    none = (if c then some a else none) := by simp [h]

theorem ite_some {α : Type} {c : Prop} [Decidable c] (a : α) (h : c) :
    (if c then some a else none) = some a := by simp [h]

/-- Two bytes from `start`, big-endian. -/
theorem beNat_two (l : List U8) (start : Nat) (h : start + 1 < l.length) :
    Wire.beNat ((l.drop start).take 2) = l[start].val * 256 + l[start + 1].val := by
  have h1 := beNat_take_succ l start 1 (by omega)
  have h0 := beNat_take_succ l start 0 (by omega)
  simp only [List.take_zero, Wire.beNat_nil, zero_mul, zero_add, Nat.add_zero] at h0
  rw [h1, h0]

/-! ## One theorem per translated function -/

/-- From byte `at'` on, the loop finishes the big-endian number of bytes
16 to 19. -/
theorem ipv4_loop_spec (bytes : Slice U8) (hlen : 20 ≤ bytes.val.length) :
    ∀ (k : Nat) (value : U32) (at' : Usize), 20 - at'.val = k → 16 ≤ at'.val → at'.val ≤ 20 →
      value.val = Wire.beNat ((bytes.val.drop 16).take (at'.val - 16)) →
      fictionet_network.header.ipv4_loop bytes value at' ⦃ v => v.val = Wire.beNat ((bytes.val.drop 16).take 4) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro value at' hk h16 h20 hv
    have he : at'.val = 20 := by omega
    rw [fictionet_network.header.ipv4_loop, loop]
    simp only [fictionet_network.header.ipv4_loop.body]
    have hn : ¬ at' < 20#usize := by scalar_tac
    simp only [hn, ↓reduceIte, bind_ok, spec_ok]
    rw [hv, he]
  | succ k ih =>
    intro value at' hk h16 h20 hv
    have hlt : at'.val < 20 := by omega
    rw [fictionet_network.header.ipv4_loop, loop]
    simp only [fictionet_network.header.ipv4_loop.body]
    have hc : at' < 20#usize := by scalar_tac
    simp only [hc, ↓reduceIte]
    have hb := beNat_take_lt bytes.val 16 (at'.val - 16)
    have hpow : 256 ^ (at'.val - 16) ≤ 256 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbyte := Wire.val_lt (bytes.val[at'.val]'(by omega))
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = bytes.val[at'.val].val := by
      rw [hi2, hi1]; simp
    step as ⟨value1, hvalue1⟩
    step as ⟨at1, hat1⟩
    change fictionet_network.header.ipv4_loop bytes value1 at1 ⦃ v => v.val = Wire.beNat ((bytes.val.drop 16).take 4) ⦄
    apply ih value1 at1 (by omega) (by omega) (by omega)
    have hstep := beNat_take_succ bytes.val 16 (at'.val - 16) (by omega)
    rw [show at1.val - 16 = at'.val - 16 + 1 by omega, hstep]
    simp only [show 16 + (at'.val - 16) = at'.val by omega]
    omega

/-- From byte `at'` on, the loop finishes the big-endian number of bytes
24 to 39. -/
theorem ipv6_loop_spec (bytes : Slice U8) (hlen : 40 ≤ bytes.val.length) :
    ∀ (k : Nat) (value : U128) (at' : Usize), 40 - at'.val = k → 24 ≤ at'.val → at'.val ≤ 40 →
      value.val = Wire.beNat ((bytes.val.drop 24).take (at'.val - 24)) →
      fictionet_network.header.ipv6_loop bytes value at' ⦃ v => v.val = Wire.beNat ((bytes.val.drop 24).take 16) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro value at' hk h24 h40 hv
    have he : at'.val = 40 := by omega
    rw [fictionet_network.header.ipv6_loop, loop]
    simp only [fictionet_network.header.ipv6_loop.body]
    have hn : ¬ at' < 40#usize := by scalar_tac
    simp only [hn, ↓reduceIte, bind_ok, spec_ok]
    rw [hv, he]
  | succ k ih =>
    intro value at' hk h24 h40 hv
    have hlt : at'.val < 40 := by omega
    rw [fictionet_network.header.ipv6_loop, loop]
    simp only [fictionet_network.header.ipv6_loop.body]
    have hc : at' < 40#usize := by scalar_tac
    simp only [hc, ↓reduceIte]
    have hb := beNat_take_lt bytes.val 24 (at'.val - 24)
    have hpow : 256 ^ (at'.val - 24) ≤ 256 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbyte := Wire.val_lt (bytes.val[at'.val]'(by omega))
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = bytes.val[at'.val].val := by
      rw [hi2, hi1]; simp
    step as ⟨value1, hvalue1⟩
    step as ⟨at1, hat1⟩
    change fictionet_network.header.ipv6_loop bytes value1 at1 ⦃ v => v.val = Wire.beNat ((bytes.val.drop 24).take 16) ⦄
    apply ih value1 at1 (by omega) (by omega) (by omega)
    have hstep := beNat_take_succ bytes.val 24 (at'.val - 24) (by omega)
    rw [show at1.val - 24 = at'.val - 24 + 1 by omega, hstep]
    simp only [show 24 + (at'.val - 24) = at'.val by omega]
    omega

theorem ipv4_spec (bytes : Slice U8) (hv : NetworkSpec.byte (specBytes bytes.val) 0 / 16 = 4) :
    fictionet_network.header.ipv4 bytes ⦃ r => r.map specAddress = NetworkSpec.destination (specBytes bytes.val) ⦄ := by
  unfold fictionet_network.header.ipv4
  have hspec : NetworkSpec.destination (specBytes bytes.val) =
      if 20 ≤ NetworkSpec.byte (specBytes bytes.val) 0 % 16 * 4 ∧
          NetworkSpec.byte (specBytes bytes.val) 0 % 16 * 4 ≤ NetworkSpec.number (specBytes bytes.val) 2 2 ∧
          NetworkSpec.number (specBytes bytes.val) 2 2 = (specBytes bytes.val).length then
        some (.v4 (NetworkSpec.number (specBytes bytes.val) 16 4))
      else none := by
    simp only [NetworkSpec.destination, hv, ↓reduceIte]
  rw [hspec, length_specBytes, number_specBytes, number_specBytes]
  by_cases hl : bytes.val.length < 20
  · have hc : Slice.len bytes < 20#usize := by scalar_tac
    simp only [hc, ↓reduceIte, spec_ok, Option.map_none]
    exact ite_none _ (by omega)
  · have hc : ¬ Slice.len bytes < 20#usize := by scalar_tac
    simp only [hc, ↓reduceIte]
    have hb0 := byte_specBytes bytes.val 0 (by omega)
    have hb2 := Wire.val_lt (bytes.val[2]'(by omega))
    have hb3 := Wire.val_lt (bytes.val[3]'(by omega))
    have htotal : Wire.beNat ((bytes.val.drop 2).take 2) = bytes.val[2].val * 256 + bytes.val[3].val :=
      beNat_two bytes.val 2 (by omega)
    rw [hb0, htotal]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1, _⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = bytes.val[0].val % 16 := by
      rw [hi2, U8.cast_Usize_val_eq, hi1, UScalar.val_and, hi]
      have : (15#u8).val = 2 ^ 4 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    step as ⟨header, hheader⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = bytes.val[2].val := by
      rw [hi4, U8.cast_Usize_val_eq, hi3]
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have hi7v : i7.val = bytes.val[3].val := by
      rw [hi7, U8.cast_Usize_val_eq, hi6]
    step as ⟨total, htot⟩
    have hhv : header.val = bytes.val[0].val % 16 * 4 := by rw [hheader, hi2v]
    have htv : total.val = bytes.val[2].val * 256 + bytes.val[3].val := by
      rw [htot, hi5, hi4v, hi7v]
    by_cases h1 : header < 20#usize
    · simp only [h1, ↓reduceIte, spec_ok, Option.map_none]
      exact ite_none _ (by scalar_tac)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : total < header
      · simp only [h2, ↓reduceIte, spec_ok, Option.map_none]
        exact ite_none _ (by scalar_tac)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : total.val = bytes.val.length
        · have he : total = Slice.len bytes := UScalar.eq_of_val_eq (by simp [h3])
          simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [ite_some]
          swap
          · scalar_tac
          step with (ipv4_loop_spec bytes (by omega) 4 0#u32 16#usize rfl
            (by simp) (by simp) (by simp)) as ⟨v, hv⟩
          simp [fictionet_core.addresses.Address.v4, lift, specAddress, AddressOctets.u32_from_to, hv]
        · have he : (total != Slice.len bytes) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro e; apply h3; rw [e]; simp
          simp only [he, ↓reduceIte, spec_ok, Option.map_none]
          exact ite_none _ (by scalar_tac)

theorem ipv6_spec (bytes : Slice U8) (hv : NetworkSpec.byte (specBytes bytes.val) 0 / 16 = 6) :
    fictionet_network.header.ipv6 bytes ⦃ r => r.map specAddress = NetworkSpec.destination (specBytes bytes.val) ⦄ := by
  unfold fictionet_network.header.ipv6

  have hspec : NetworkSpec.destination (specBytes bytes.val) =
      if 40 ≤ (specBytes bytes.val).length ∧
          40 + NetworkSpec.number (specBytes bytes.val) 4 2 = (specBytes bytes.val).length then
        some (.v6 (NetworkSpec.number (specBytes bytes.val) 24 16))
      else none := by
    simp only [NetworkSpec.destination, hv, Nat.reduceEqDiff, ↓reduceIte]
  rw [hspec, length_specBytes, number_specBytes, number_specBytes]
  by_cases hl : bytes.val.length < 40
  · have hc : Slice.len bytes < 40#usize := by scalar_tac
    simp only [hc, ↓reduceIte, spec_ok, Option.map_none]
    exact ite_none _ (by omega)
  · have hc : ¬ Slice.len bytes < 40#usize := by scalar_tac
    simp only [hc, ↓reduceIte]
    have hb4 := Wire.val_lt (bytes.val[4]'(by omega))
    have hb5 := Wire.val_lt (bytes.val[5]'(by omega))
    rw [beNat_two bytes.val 4 (by omega)]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = bytes.val[4].val := by
      rw [hi1, U8.cast_Usize_val_eq, hi]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = bytes.val[5].val := by
      rw [hi4, U8.cast_Usize_val_eq, hi3]
    step as ⟨payload, hpayload⟩
    step as ⟨i5, hi5⟩
    have hpv : payload.val = bytes.val[4].val * 256 + bytes.val[5].val := by
      rw [hpayload, hi2, hi1v, hi4v]
    simp only [Slice.len_val] at hi5
    by_cases h1 : i5.val = payload.val
    · have he : i5 = payload := UScalar.eq_of_val_eq h1
      simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [ite_some]
      swap
      · scalar_tac
      step with (ipv6_loop_spec bytes (by omega) 16 0#u128 24#usize rfl
        (by simp) (by simp) (by simp)) as ⟨v, hv⟩
      simp [fictionet_core.addresses.Address.v6, lift, specAddress, AddressOctets.u128_from_to, hv]
    · have he : (i5 != payload) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro e; apply h1; rw [e]
      simp only [he, ↓reduceIte, spec_ok, Option.map_none]
      exact ite_none _ (by scalar_tac)

theorem destination_spec (bytes : Slice U8) :
    fictionet_network.header.destination bytes ⦃ r => r.map specAddress = NetworkSpec.destination (specBytes bytes.val) ⦄ := by
  unfold fictionet_network.header.destination
  by_cases h0 : bytes.val.length = 0
  · have hz : Slice.len bytes = 0#usize := by scalar_tac
    simp only [hz, ↓reduceIte, spec_ok, Option.map_none]
    have : bytes.val = [] := List.eq_nil_of_length_eq_zero h0
    simp [this, specBytes, NetworkSpec.destination, NetworkSpec.byte]
  · have hz : ¬ Slice.len bytes = 0#usize := by scalar_tac
    simp only [hz, ↓reduceIte]
    have hb0 := byte_specBytes bytes.val 0 (by omega)
    step as ⟨i, hi⟩
    step as ⟨version, hversion⟩
    have hvv : version.val = bytes.val[0].val / 16 := by
      rw [hversion, hi]; simp [Nat.shiftRight_eq_div_pow]
    by_cases h4 : version = 4#u8
    · simp only [h4, ↓reduceIte]
      apply ipv4_spec
      rw [hb0, ← hvv, h4]; rfl
    · simp only [h4, ↓reduceIte]
      by_cases h6 : version = 6#u8
      · simp only [h6, ↓reduceIte]
        apply ipv6_spec
        rw [hb0, ← hvv, h6]; rfl
      · simp only [h6, ↓reduceIte, spec_ok, Option.map_none]
        have h4' : version.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have h6' : version.val ≠ 6 := fun e => h6 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [NetworkSpec.destination, hb0, ← hvv, h4', h6', ↓reduceIte]

#print axioms destination_spec

end NetHeader
