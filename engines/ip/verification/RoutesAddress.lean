module
public import RoutesBasic
import all RoutesBasic
@[expose] public section

/-! # Addresses, prefixes and classes

One theorem per translated function of the address part of
`engines/ip/src/routes.rs`, each stated for every input against the
`AddressesRoutes` spec: `width`, `Prefix::new`, `same_lead4`, `same_lead6`,
`contains`, `network`, `classify4`, `classify6`, `classify`, the four class
tests, and `decode`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core
open RoutesBasic

namespace RoutesAddress

/-! ## Classes -/

/-- The translated class for a spec class. -/
def codeClass : AddressesRoutes.AddressClass → fictionet_engine_ip.routes.Class
  | .unspecified => .Unspecified
  | .loopback => .Loopback
  | .multicast => .Multicast
  | .linkLocal => .LinkLocal
  | .limitedBroadcast => .LimitedBroadcast
  | .ordinary => .Ordinary

theorem is_multicast_spec (c : AddressesRoutes.AddressClass) :
    fictionet_engine_ip.routes.is_multicast (codeClass c) = ok (decide (c = .multicast)) := by
  cases c <;> rfl

theorem is_loopback_spec (c : AddressesRoutes.AddressClass) :
    fictionet_engine_ip.routes.is_loopback (codeClass c) = ok (decide (c = .loopback)) := by
  cases c <;> rfl

theorem is_link_local_spec (c : AddressesRoutes.AddressClass) :
    fictionet_engine_ip.routes.is_link_local (codeClass c) = ok (decide (c = .linkLocal)) := by
  cases c <;> rfl

theorem is_limited_broadcast_spec (c : AddressesRoutes.AddressClass) :
    fictionet_engine_ip.routes.is_limited_broadcast (codeClass c) = ok (decide (c = .limitedBroadcast)) := by
  cases c <;> rfl

/-- A right shift of a `u32` by a constant in range. -/
theorem shr32 (n : U32) (k : I32) (h0 : 0 ≤ k.val) (h1 : k.val < 32) :
    n >>> k = ok ⟨BitVec.ofNat 32 (n.val / 2 ^ k.toNat)⟩ := by
  apply eq_ok_of_spec
  have hs := U32.ShiftRight_IScalar_spec n k h0 h1
  apply WP.spec_mono hs
  intro z ⟨hz, _⟩
  apply UScalar.eq_of_val_eq
  show z.val = (BitVec.ofNat 32 (n.val / 2 ^ k.toNat)).toNat
  rw [hz, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have : n.val < 2 ^ 32 := by scalar_tac
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) this)).symm

theorem shr32_24 (n : U32) : n >>> 24#i32 = ok ⟨BitVec.ofNat 32 (n.val / 2 ^ 24)⟩ := by
  rw [shr32 n 24#i32 (by decide) (by decide)]; rfl

/-- A right shift of a `u128` by a constant in range. -/
theorem shr128 (n : U128) (k : I32) (h0 : 0 ≤ k.val) (h1 : k.val < 128) :
    n >>> k = ok ⟨BitVec.ofNat 128 (n.val / 2 ^ k.toNat)⟩ := by
  apply eq_ok_of_spec
  have hs := U128.ShiftRight_IScalar_spec n k h0 h1
  apply WP.spec_mono hs
  intro z ⟨hz, _⟩
  apply UScalar.eq_of_val_eq
  show z.val = (BitVec.ofNat 128 (n.val / 2 ^ k.toNat)).toNat
  rw [hz, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have : n.val < 2 ^ 128 := by scalar_tac
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) this)).symm

/-- A `u32` built from `BitVec.ofNat` equals a literal when the number does. -/
theorem mk32_eq (x : Nat) (hx : x < 2 ^ 32) (c : U32) :
    ((⟨BitVec.ofNat 32 x⟩ : U32) = c) ↔ x = c.val := by
  rw [scalar_eq_iff]
  show (BitVec.ofNat 32 x).toNat = c.val ↔ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem mk128_eq (x : Nat) (hx : x < 2 ^ 128) (c : U128) :
    ((⟨BitVec.ofNat 128 x⟩ : U128) = c) ↔ x = c.val := by
  rw [scalar_eq_iff]
  show (BitVec.ofNat 128 x).toNat = c.val ↔ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem val_eq_lit32 (n c : U32) : n = c ↔ n.bv.toNat = c.val := scalar_eq_iff n c

theorem val_eq_lit128 (n c : U128) : n = c ↔ n.bv.toNat = c.val := scalar_eq_iff n c

theorem classify4_spec (n : U32) :
    fictionet_engine_ip.routes.classify4 n = ok (codeClass (AddressesRoutes.classify (.v4 n.bv))) := by
  have hn : n.val < 2 ^ 32 := by scalar_tac
  unfold fictionet_engine_ip.routes.classify4
  simp only [shr32 n 24#i32 (by decide) (by decide), shr32 n 28#i32 (by decide) (by decide),
    shr32 n 16#i32 (by decide) (by decide), bind_ok, val_eq_lit32,
    AddressesRoutes.classify]
  have : n.bv.toNat = n.val := rfl
  simp only [this]
  split_ifs <;> first | rfl | (exfalso; simp at *; omega)

theorem classify6_spec (n : U128) :
    fictionet_engine_ip.routes.classify6 n = ok (codeClass (AddressesRoutes.classify (.v6 n.bv))) := by
  have hn : n.val < 2 ^ 128 := by scalar_tac
  unfold fictionet_engine_ip.routes.classify6
  simp only [shr128 n 120#i32 (by decide) (by decide), shr128 n 118#i32 (by decide) (by decide),
    bind_ok, val_eq_lit128, AddressesRoutes.classify]
  have : n.bv.toNat = n.val := rfl
  simp only [this]
  split_ifs <;> first | rfl | (exfalso; simp at *; omega)

theorem classify_spec (a : fictionet_core.addresses.Address) :
    fictionet_engine_ip.routes.classify a = ok (codeClass (AddressesRoutes.classify (specAddr a))) := by
  cases a with
  | V4 n => exact classify4_spec n
  | V6 n => exact classify6_spec n


/-! ## Prefixes and containment -/

theorem width_spec (a : fictionet_core.addresses.Address) : ∃ w, fictionet_core.addresses.width a = ok w ∧ w.val = codeWidth a := by
  cases a <;> exact ⟨_, rfl, rfl⟩

theorem prefix_new_spec (a : fictionet_core.addresses.Address) (l : U8) :
    fictionet_core.addresses.Prefix.new a l =
      ok (if l.val ≤ codeWidth a then some { address := a, length := l } else none) := by
  unfold fictionet_core.addresses.Prefix.new
  obtain ⟨w, hw, hv⟩ := width_spec a
  simp only [hw, bind_ok]
  by_cases h : l.val ≤ codeWidth a
  · have : ¬ l > w := by scalar_tac
    simp [this, h]
  · have : l > w := by scalar_tac
    simp [this, h]

/-- Whether the first `l` of 32 bits agree, as the spec reads it. -/
theorem same_lead4_spec (a b : U32) (l : U8) (hl : l.val ≤ 32) :
    fictionet_engine_ip.routes.same_lead4 a b l = ok (decide (a.val / 2 ^ (32 - l.val) = b.val / 2 ^ (32 - l.val))) := by
  unfold fictionet_engine_ip.routes.same_lead4
  have ha : a.val < 2 ^ 32 := by scalar_tac
  have hb : b.val < 2 ^ 32 := by scalar_tac
  by_cases h0 : l = 0#u8
  · subst h0
    have e : (0#u8 : U8).val = 0 := rfl
    simp only [↓reduceIte, e, Nat.sub_zero, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
      decide_true]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : l ≥ 32#u8
    · have e : l.val = 32 := by scalar_tac
      simp only [h1, ↓reduceIte, e, Nat.sub_self, pow_zero, Nat.div_one, scalar_eq_iff]
    · simp only [h1, ↓reduceIte]
      have hl1 : 1 ≤ l.val := by
        have : l.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
        omega
      apply eq_ok_of_spec
      step with UScalar.cast_inBounds_spec as ⟨i, hi⟩
      step as ⟨s, hs⟩
      step as ⟨i1, hi1, _⟩
      step as ⟨i2, hi2, _⟩
      simp only [scalar_eq_iff, hi1, hi2, hs, hi, Nat.shiftRight_eq_div_pow]

/-- Whether the first `l` of 128 bits agree, as the spec reads it. -/
theorem same_lead6_spec (a b : U128) (l : U8) (hl : l.val ≤ 128) :
    fictionet_engine_ip.routes.same_lead6 a b l =
      ok (decide (a.val / 2 ^ (128 - l.val) = b.val / 2 ^ (128 - l.val))) := by
  unfold fictionet_engine_ip.routes.same_lead6
  have ha : a.val < 2 ^ 128 := by scalar_tac
  have hb : b.val < 2 ^ 128 := by scalar_tac
  by_cases h0 : l = 0#u8
  · subst h0
    have e : (0#u8 : U8).val = 0 := rfl
    simp only [↓reduceIte, e, Nat.sub_zero, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
      decide_true]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : l ≥ 128#u8
    · have e : l.val = 128 := by scalar_tac
      simp only [h1, ↓reduceIte, e, Nat.sub_self, pow_zero, Nat.div_one, scalar_eq_iff]
    · simp only [h1, ↓reduceIte]
      have hl1 : 1 ≤ l.val := by
        have : l.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
        omega
      apply eq_ok_of_spec
      step with UScalar.cast_inBounds_spec as ⟨i, hi⟩
      step as ⟨s, hs⟩
      step as ⟨i1, hi1, _⟩
      step as ⟨i2, hi2, _⟩
      simp only [scalar_eq_iff, hi1, hi2, hs, hi, Nat.shiftRight_eq_div_pow]

theorem contains_spec (p : fictionet_core.addresses.Prefix) (hp : Valid p) (a : fictionet_core.addresses.Address) :
    fictionet_engine_ip.routes.contains p a = ok (AddressesRoutes.contains (specPrefix p) (specAddr a)) := by
  obtain ⟨pa, l⟩ := p
  have hlen := specPrefix_length ⟨pa, l⟩ hp
  simp only [Valid] at hp
  unfold fictionet_engine_ip.routes.contains
  simp only [fictionet_core.addresses.Prefix.impl.address,
    fictionet_core.addresses.Prefix.impl.length, bind_ok]
  cases pa <;> cases a <;> simp only at hp ⊢
  · rw [same_lead4_spec _ _ _ hp]
    simp only [AddressesRoutes.contains, specPrefix_address, specAddr, hlen,
      AddressesRoutes.Address.width, AddressesRoutes.Address.value, beq_self_eq_true,
      Bool.true_and]
    rfl
  · rfl
  · rfl
  · rw [same_lead6_spec _ _ _ hp]
    simp only [AddressesRoutes.contains, specPrefix_address, specAddr, hlen,
      AddressesRoutes.Address.width, AddressesRoutes.Address.value, beq_self_eq_true,
      Bool.true_and]
    rfl

theorem v4_eq_iff (x y : U32) : fictionet_core.addresses.Address.V4 x = .V4 y ↔ x.val = y.val := by
  rw [← scalar_eq_iff]; simp

theorem v6_eq_iff (x y : U128) : fictionet_core.addresses.Address.V6 x = .V6 y ↔ x.val = y.val := by
  rw [← scalar_eq_iff]; simp

theorem mk32_val (n : Nat) : (⟨BitVec.ofNat 32 n⟩ : U32).val = n % 2 ^ 32 := by
  show (BitVec.ofNat 32 n).toNat = _
  rw [BitVec.toNat_ofNat]

theorem mk128_val (n : Nat) : (⟨BitVec.ofNat 128 n⟩ : U128).val = n % 2 ^ 128 := by
  show (BitVec.ofNat 128 n).toNat = _
  rw [BitVec.toNat_ofNat]

theorem network_spec (p : fictionet_core.addresses.Prefix) (hp : Valid p) :
    fictionet_engine_ip.routes.network p = ok (codeAddr (AddressesRoutes.network (specPrefix p))) := by
  obtain ⟨pa, l⟩ := p
  have hlen := specPrefix_length ⟨pa, l⟩ hp
  simp only [Valid] at hp
  unfold fictionet_engine_ip.routes.network
  simp only [fictionet_core.addresses.Prefix.impl.address,
    fictionet_core.addresses.Prefix.impl.length, bind_ok]
  cases pa with
  | V4 v =>
    simp only [codeWidth] at hp ⊢
    have key : AddressesRoutes.network (specPrefix ⟨.V4 v, l⟩) =
        .v4 (BitVec.ofNat 32 (v.val / 2 ^ (32 - l.val) * 2 ^ (32 - l.val))) := by
      simp only [AddressesRoutes.network, specPrefix_address, specAddr, hlen,
        AddressesRoutes.Address.width, AddressesRoutes.Address.value]
      rfl
    rw [key]
    have hv : v.val < 2 ^ 32 := by scalar_tac
    apply eq_ok_of_spec
    by_cases h0 : l = 0#u8
    · subst h0
      have e : (0#u8 : U8).val = 0 := rfl
      simp only [↓reduceIte, spec_ok, codeAddr, v4_eq_iff, mk32_val, e, Nat.sub_zero,
        Nat.div_eq_of_lt hv]
      rfl
    · simp only [h0, ↓reduceIte]
      by_cases h1 : l ≥ 32#u8
      · have e : l.val = 32 := by scalar_tac
        simp only [h1, ↓reduceIte, spec_ok, codeAddr, v4_eq_iff, mk32_val, e, Nat.sub_self,
          pow_zero, Nat.div_one, Nat.mul_one]
        exact (Nat.mod_eq_of_lt hv).symm
      · simp only [h1, ↓reduceIte]
        have hl1 : 1 ≤ l.val := by
          have : l.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
          omega
        step with UScalar.cast_inBounds_spec as ⟨i, hi⟩
        step as ⟨s, hs⟩
        step as ⟨i1, hi1, _⟩
        step as ⟨i2, hi2, _⟩
        simp only [codeAddr, v4_eq_iff, mk32_val, hi2, hi1, hs, hi, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq]
        simp [U32.size, U32.numBits]
  | V6 v =>
    simp only [codeWidth] at hp ⊢
    have key : AddressesRoutes.network (specPrefix ⟨.V6 v, l⟩) =
        .v6 (BitVec.ofNat 128 (v.val / 2 ^ (128 - l.val) * 2 ^ (128 - l.val))) := by
      simp only [AddressesRoutes.network, specPrefix_address, specAddr, hlen,
        AddressesRoutes.Address.width, AddressesRoutes.Address.value]
      rfl
    rw [key]
    have hv : v.val < 2 ^ 128 := by scalar_tac
    apply eq_ok_of_spec
    by_cases h0 : l = 0#u8
    · subst h0
      have e : (0#u8 : U8).val = 0 := rfl
      simp only [↓reduceIte, spec_ok, codeAddr, v6_eq_iff, mk128_val, e, Nat.sub_zero,
        Nat.div_eq_of_lt hv]
      rfl
    · simp only [h0, ↓reduceIte]
      by_cases h1 : l ≥ 128#u8
      · have e : l.val = 128 := by scalar_tac
        simp only [h1, ↓reduceIte, spec_ok, codeAddr, v6_eq_iff, mk128_val, e, Nat.sub_self,
          pow_zero, Nat.div_one, Nat.mul_one]
        exact (Nat.mod_eq_of_lt hv).symm
      · simp only [h1, ↓reduceIte]
        have hl1 : 1 ≤ l.val := by
          have : l.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
          omega
        step with UScalar.cast_inBounds_spec as ⟨i, hi⟩
        step as ⟨s, hs⟩
        step as ⟨i1, hi1, _⟩
        step as ⟨i2, hi2, _⟩
        simp only [codeAddr, v6_eq_iff, mk128_val, hi2, hi1, hs, hi, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq]
        simp [U128.size, U128.numBits]

/-! ## Decoding -/

/-- What `decode` returns for the bytes `bytes`, as translated addresses. -/
def decoded (ipv6 : Bool) (bytes : Wire.Bytes) : Option fictionet_core.addresses.Address :=
  (AddressesRoutes.decodeAddress ipv6 bytes).map codeAddr

theorem decoded_of_ne (ipv6 : Bool) (bytes : Wire.Bytes)
    (h : bytes.length ≠ if ipv6 then 16 else 4) : decoded ipv6 bytes = none := by
  cases ipv6 <;> simp_all [decoded, AddressesRoutes.decodeAddress]

/-- The source is empty: the bytes read so far are the whole input. -/
theorem decode_step_end {S : Type} (inst : Source S U8) (ipv6 : Bool) (wanted : U32)
    (hw : wanted.val = if ipv6 then 16 else 4) (s s' : S) (pre : List U8) (value : U128)
    (count : U32) (hnext : inst.next s = ok (none, s')) (hc : count.val = pre.length)
    (hv : value.val = Wire.beNat pre) :
    fictionet_engine_ip.routes.decode_loop inst s ipv6 wanted value count = ok (decoded ipv6 pre, s') := by
  unfold fictionet_engine_ip.routes.decode_loop
  rw [hnext]
  by_cases hcw : count = wanted
  · have hlen : pre.length = if ipv6 then 16 else 4 := by rw [← hw, ← hc, hcw]
    have hb := Wire.beNat_lt pre
    subst hcw
    cases ipv6 with
    | true =>
      simp only [↓reduceIte] at hlen
      have hlt : Wire.beNat pre < 2 ^ 128 := by rw [hlen] at hb; simpa using hb
      have hval : value = ⟨BitVec.ofNat 128 (Wire.beNat pre)⟩ := by
        apply UScalar.eq_of_val_eq; rw [mk128_val, hv, Nat.mod_eq_of_lt hlt]
      simp [decoded, AddressesRoutes.decodeAddress, hlen, codeAddr, hval]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlen
      have hlt : Wire.beNat pre < 2 ^ 32 := by rw [hlen] at hb; simpa using hb
      have hval : UScalar.cast UScalarTy.U32 value = ⟨BitVec.ofNat 32 (Wire.beNat pre)⟩ := by
        apply UScalar.eq_of_val_eq
        rw [mk32_val, UScalar.cast_val_eq, hv]
        simp only [UScalarTy.U32_numBits_eq]
      simp [decoded, AddressesRoutes.decodeAddress, hlen, codeAddr, hval, lift]
  · have hne : pre.length ≠ if ipv6 then 16 else 4 := by
      rw [← hw, ← hc]; exact fun h => hcw (UScalar.eq_of_val_eq h)
    simp [hcw, decoded_of_ne _ _ hne]

/-- A byte past the address: no address. -/
theorem decode_step_extra {S : Type} (inst : Source S U8) (ipv6 : Bool) (wanted : U32)
    (s s' : S) (x : U8) (value : U128) (count : U32)
    (hnext : inst.next s = ok (some x, s')) (hcw : count = wanted) :
    fictionet_engine_ip.routes.decode_loop inst s ipv6 wanted value count = ok (none, s') := by
  unfold fictionet_engine_ip.routes.decode_loop
  rw [hnext]
  simp [hcw]

/-- `u128::from` on a `u8` is the zero-extending cast `as u128`. -/
theorem from_u8 (x : U8) : core.convert.num.FromU128U8.from x = UScalar.cast .U128 x := rfl

set_option maxRecDepth 8192 in
/-- A byte of the address: shifted into the value. -/
theorem decode_step_byte {S : Type} (inst : Source S U8) (ipv6 : Bool) (wanted : U32)
    (s s' : S) (x : U8) (value : U128) (count : U32)
    (hnext : inst.next s = ok (some x, s')) (hcw : count ≠ wanted)
    (hsum : value.val * 256 + x.val ≤ U128.max) (hc1 : count.val + 1 ≤ U32.max) :
    ∃ v1 c1, fictionet_engine_ip.routes.decode_loop inst s ipv6 wanted value count =
        fictionet_engine_ip.routes.decode_loop inst s' ipv6 wanted v1 c1 ∧
      v1.val = value.val * 256 + x.val ∧ c1.val = count.val + 1 := by
  have hx : x.val < 256 := by scalar_tac
  have e256 : (256#u128 : U128).val = 256 := rfl
  have e1 : (1#u32 : U32).val = 1 := rfl
  have hm := U128.mul_spec (x := value) (y := 256#u128) (by rw [e256]; omega)
  obtain ⟨m, hm1, hm2⟩ := ok_of_spec hm
  have hb := UScalar.cast_inBounds_spec UScalarTy.U128 x (by scalar_tac)
  obtain ⟨b, hb1, hb2⟩ := ok_of_spec hb
  have ha := U128.add_spec (x := m) (y := b) (by rw [hm2, hb2, e256]; omega)
  obtain ⟨v1, ha1, ha2⟩ := ok_of_spec ha
  have hc := U32.add_spec (x := count) (y := 1#u32) (by rw [e1]; omega)
  obtain ⟨c1, hc1', hc2⟩ := ok_of_spec hc
  refine ⟨v1, c1, ?_, by rw [ha2, hm2, hb2, e256], by rw [hc2, e1]⟩
  conv_lhs => unfold fictionet_engine_ip.routes.decode_loop
  rw [hnext]
  simp [hcw, hm1, from_u8, hb1, ha1, hc1']

theorem decode_loop_spec {S : Type} (inst : Source S U8) (view : S → List U8)
    (hlaw : Lawful inst view) (ipv6 : Bool) (wanted : U32)
    (hw : wanted.val = if ipv6 then 16 else 4) :
    ∀ (n : Nat) (s : S) (pre : List U8) (value : U128) (count : U32),
      (view s).length = n → count.val = pre.length → pre.length ≤ wanted.val →
      value.val = Wire.beNat pre →
      ∃ s', fictionet_engine_ip.routes.decode_loop inst s ipv6 wanted value count =
        ok (decoded ipv6 (pre ++ view s), s') := by
  have hw16 : wanted.val ≤ 16 := by split at hw <;> omega
  intro n
  induction n with
  | zero =>
    intro s pre value count hn hc hle hv
    have hnil : view s = [] := List.length_eq_zero_iff.mp hn
    rcases lawful_next hlaw s with ⟨_, s', hnext⟩ | ⟨x, xs, s', hv', _, _⟩
    · refine ⟨s', ?_⟩
      rw [hnil, List.append_nil]
      exact decode_step_end inst ipv6 wanted hw s s' pre value count hnext hc hv
    · rw [hnil] at hv'; cases hv'
  | succ n ih =>
    intro s pre value count hn hc hle hv
    rcases lawful_next hlaw s with ⟨hnil, _⟩ | ⟨x, xs, s', hvs, hnext, hrest⟩
    · rw [hnil] at hn; cases hn
    · have hxs : xs.length = n := by rw [hvs] at hn; simpa using hn
      by_cases hcw : count = wanted
      · refine ⟨s', ?_⟩
        rw [decode_step_extra inst ipv6 wanted s s' x value count hnext hcw]
        have hne : (pre ++ view s).length ≠ if ipv6 then 16 else 4 := by
          rw [← hw, List.length_append, hvs, ← hc, hcw]; simp
        rw [decoded_of_ne _ _ hne]
      · have hlt : count.val < wanted.val := by
          have : count.val ≠ wanted.val := fun h => hcw (UScalar.eq_of_val_eq h)
          omega
        have hb : Wire.beNat pre < 256 ^ pre.length := Wire.beNat_lt pre
        have hp15 : 256 ^ pre.length ≤ 256 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
        have hx : x.val < 256 := by scalar_tac
        have hsum : value.val * 256 + x.val ≤ U128.max := by
          have hm : (256 : Nat) ^ 16 - 1 ≤ U128.max := by simp [U128.max, U128.numBits]
          have h2 : (Wire.beNat pre + 1) * 256 ≤ 256 ^ 15 * 256 :=
            Nat.mul_le_mul_right _ (by omega)
          have h3 : (256 : Nat) ^ 15 * 256 = 256 ^ 16 := by norm_num
          rw [hv]; omega
        have hc1 : count.val + 1 ≤ U32.max := by
          have : (17 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
          omega
        obtain ⟨v1, c1, hbody, hv1, hc1v⟩ :=
          decode_step_byte inst ipv6 wanted s s' x value count hnext hcw hsum hc1
        obtain ⟨s'', hs''⟩ := ih s' (pre ++ [x]) v1 c1 (by rw [hrest]; exact hxs)
          (by rw [hc1v]; simp [hc]) (by simp; omega)
          (by rw [hv1, Wire.beNat_append_byte, hv])
        refine ⟨s'', ?_⟩
        rw [hbody, hs'', hvs, hrest]
        simp

theorem decode_spec {S : Type} (inst : Source S U8) (view : S → List U8)
    (hlaw : Lawful inst view) (ipv6 : Bool) (s : S) :
    ∃ s', fictionet_engine_ip.routes.decode inst ipv6 s = ok (decoded ipv6 (view s), s') := by
  unfold fictionet_engine_ip.routes.decode
  have hw : (if ipv6 then (16#u32 : U32) else 4#u32).val = if ipv6 then 16 else 4 := by
    cases ipv6 <;> rfl
  obtain ⟨s', h⟩ :=
    decode_loop_spec inst view hlaw ipv6 _ hw _ s [] 0#u128 0#u32 rfl rfl (by simp) rfl
  refine ⟨s', ?_⟩
  cases ipv6 <;> simpa using h

