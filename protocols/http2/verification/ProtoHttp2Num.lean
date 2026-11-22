import FictionetProtoHttp2Pz
import CodecMeaning.Equality
import PzBe

/-! # Scalars by their numbers

Canonical scalars of a number (`u8`, `u16`, `u32`, `u64`, `uz`), and what the
translated shifts, masks, conversions and checked operations of the frame
reader give on them. The reader's proofs keep every field of a parser as a
number and rebuild the translated value with these. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

namespace ProtoHttp2

/-- The `u8` of a number, modulo 2^8. -/
def u8 (n : Nat) : U8 := UScalar.mk (BitVec.ofNat UScalarTy.U8.numBits n)
/-- The `u16` of a number, modulo 2^16. -/
def u16 (n : Nat) : U16 := UScalar.mk (BitVec.ofNat UScalarTy.U16.numBits n)
/-- The `u32` of a number, modulo 2^32. -/
def u32 (n : Nat) : U32 := UScalar.mk (BitVec.ofNat UScalarTy.U32.numBits n)
/-- The `u64` of a number, modulo 2^64. -/
def u64 (n : Nat) : U64 := UScalar.mk (BitVec.ofNat UScalarTy.U64.numBits n)
/-- The `usize` of a number, modulo the platform's size. -/
def uz (n : Nat) : Usize := UScalar.mk (BitVec.ofNat UScalarTy.Usize.numBits n)

theorem u8_val (n : Nat) : (u8 n).val = n % 2 ^ 8 := BitVec.toNat_ofNat _ _
theorem u16_val (n : Nat) : (u16 n).val = n % 2 ^ 16 := BitVec.toNat_ofNat _ _
theorem u32_val (n : Nat) : (u32 n).val = n % 2 ^ 32 := BitVec.toNat_ofNat _ _
theorem u64_val (n : Nat) : (u64 n).val = n % 2 ^ 64 := BitVec.toNat_ofNat _ _
theorem uz_val (n : Nat) : (uz n).val = n % 2 ^ System.Platform.numBits := BitVec.toNat_ofNat _ _

theorem usize_max_eq : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]

theorem usize_big : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h]
  decide

theorem uz_val_of (n : Nat) (h : n ≤ Usize.max) : (uz n).val = n := by
  rw [uz_val, Nat.mod_eq_of_lt]
  have := usize_max_eq
  have hp : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  omega

theorem uz_val_lt (n : Nat) (h : n < 2 ^ 32) : (uz n).val = n := by
  rw [uz_val, Nat.mod_eq_of_lt (lt_of_lt_of_le h usize_big)]

theorem u8_eq (x : U8) : x = u8 x.val := by
  apply UScalar.eq_of_val_eq; rw [u8_val, Nat.mod_eq_of_lt (by have := x.hBounds; simpa using this)]
theorem u32_eq (x : U32) : x = u32 x.val := by
  apply UScalar.eq_of_val_eq; rw [u32_val, Nat.mod_eq_of_lt (by have := x.hBounds; simpa using this)]
theorem u64_eq (x : U64) : x = u64 x.val := by
  apply UScalar.eq_of_val_eq; rw [u64_val, Nat.mod_eq_of_lt (by have := x.hBounds; simpa using this)]
theorem uz_eq (x : Usize) : x = uz x.val := by
  apply UScalar.eq_of_val_eq
  rw [uz_val, Nat.mod_eq_of_lt]
  have := x.hBounds
  simpa [UScalar.size, Usize.numBits] using this

theorem u8_lt (b : U8) : b.val < 256 := by have := b.hBounds; simpa using this
theorem u32_lt (b : U32) : b.val < 2 ^ 32 := by have := b.hBounds; simpa using this
theorem u64_lt (b : U64) : b.val < 2 ^ 64 := by have := b.hBounds; simpa using this

theorem u8_inj {m n : Nat} (h : m % 2 ^ 8 = n % 2 ^ 8) : u8 m = u8 n := by
  apply UScalar.eq_of_val_eq; rw [u8_val, u8_val, h]
theorem u32_inj {m n : Nat} (h : m % 2 ^ 32 = n % 2 ^ 32) : u32 m = u32 n := by
  apply UScalar.eq_of_val_eq; rw [u32_val, u32_val, h]
theorem u64_inj {m n : Nat} (h : m % 2 ^ 64 = n % 2 ^ 64) : u64 m = u64 n := by
  apply UScalar.eq_of_val_eq; rw [u64_val, u64_val, h]
theorem uz_inj {m n : Nat} (h : m % 2 ^ System.Platform.numBits = n % 2 ^ System.Platform.numBits) :
    uz m = uz n := by
  apply UScalar.eq_of_val_eq; rw [uz_val, uz_val, h]

/-! ## Bits -/

/-- A number shifted up `k` bits, or-ed with one below `2^k`, is their sum. -/
theorem or_low (a b k : Nat) (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb]

theorem mul_mod_or (a b k m : Nat) (hb : b < 2 ^ k) (hk : k ≤ m) :
    a * 2 ^ k % 2 ^ m ||| b = (a * 2 ^ k + b) % 2 ^ m := by
  have hm : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← Nat.pow_add]; congr 1; omega
  have : a * 2 ^ k % 2 ^ m = (a % 2 ^ (m - k)) * 2 ^ k := by
    rw [hm, Nat.mul_comm (2 ^ k), Nat.mul_mod_mul_right]
  rw [this, or_low _ _ _ hb, hm]
  rw [Nat.mul_comm (2 ^ k) (2 ^ (m - k))]
  have h1 : (a * 2 ^ k + b) % (2 ^ (m - k) * 2 ^ k) = (a * 2 ^ k + b) % 2 ^ k +
      2 ^ k * ((a * 2 ^ k + b) / 2 ^ k % 2 ^ (m - k)) := by
    rw [Nat.mul_comm (2 ^ (m - k)) (2 ^ k)]; exact Nat.mod_mul
  rw [h1]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos _
  have h2 : (a * 2 ^ k + b) % 2 ^ k = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have h3 : (a * 2 ^ k + b) / 2 ^ k = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb, Nat.zero_add]
  rw [h2, h3]
  ring

theorem and_mask (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

theorem shl_ok {ty : UScalarTy} (x : UScalar ty) (k : I32) (h0 : 0 ≤ k.val)
    (h1 : k.toNat < ty.numBits) : x <<< k = ok ⟨x.bv <<< k.toNat⟩ := by
  show UScalar.shiftLeft_IScalar x k = _
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
  have h0' : k.val ≥ 0 := h0
  simp only [h0', h1, ↓reduceIte]
  rfl

theorem shl_val {ty : UScalarTy} (x : UScalar ty) (n : Nat) :
    (⟨x.bv <<< n⟩ : UScalar ty).val = x.val * 2 ^ n % 2 ^ ty.numBits := by
  show (x.bv <<< n).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl

theorem shr_ok {ty : UScalarTy} (x : UScalar ty) (k : I32) (h0 : 0 ≤ k.val)
    (h1 : k.toNat < ty.numBits) : x >>> k = ok ⟨x.bv >>> k.toNat⟩ := by
  show UScalar.shiftRight_IScalar x k = _
  unfold UScalar.shiftRight_IScalar UScalar.shiftRight
  have h0' : k.val ≥ 0 := h0
  simp only [h0', h1, ↓reduceIte]
  rfl

theorem shr_val {ty : UScalarTy} (x : UScalar ty) (n : Nat) :
    (⟨x.bv >>> n⟩ : UScalar ty).val = x.val / 2 ^ n := by
  show (x.bv >>> n).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- `(x << 8) | b` for a `u32`: `x * 256 + b`, modulo 2^32. -/
theorem shl8_or_u32 (x : U32) (b : U8) :
    x <<< 8#i32 = ok ⟨x.bv <<< 8⟩ ∧
      ((⟨x.bv <<< 8⟩ : U32) ||| core.convert.num.FromU32U8.from b) =
        u32 (x.val * 256 + b.val) := by
  refine ⟨shl_ok x 8#i32 (by decide) (by decide), ?_⟩
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or, shl_val, core.convert.num.FromU32U8.from_val_eq, u32_val]
  have := mul_mod_or x.val b.val 8 32 (u8_lt b) (by decide)
  simpa using this

theorem shl8_or_u64 (x : U64) (b : U8) :
    x <<< 8#i32 = ok ⟨x.bv <<< 8⟩ ∧
      ((⟨x.bv <<< 8⟩ : U64) ||| core.convert.num.FromU64U8.from b) =
        u64 (x.val * 256 + b.val) := by
  refine ⟨shl_ok x 8#i32 (by decide) (by decide), ?_⟩
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or, shl_val, core.convert.num.FromU64U8.from_val_eq, u64_val]
  have := mul_mod_or x.val b.val 8 64 (u8_lt b) (by decide)
  simpa using this

/-- The low 31 bits of a `u32`. -/
theorem mask31 (x : U32) : x &&& http2.MAX_WINDOW = u32 (x.val % 2 ^ 31) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, u32_val]
  have hm : http2.MAX_WINDOW.val = 2 ^ 31 - 1 := by simp [http2.MAX_WINDOW]
  rw [hm, and_mask]
  have := u32_lt x
  omega

/-! ## Checked and saturating operations -/

theorem checked_add_some (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    Usize.checked_add x y = some (uz (x.val + y.val)) := by
  have hc := Usize.checked_add_bv_spec x y
  cases hca : Usize.checked_add x y with
  | none => rw [hca] at hc; simp at hc; omega
  | some z =>
    rw [hca] at hc
    obtain ⟨-, hz, -⟩ := hc
    rw [uz_eq z, hz]

theorem checked_add_none (x y : Usize) (h : Usize.max < x.val + y.val) :
    Usize.checked_add x y = none := by
  have hc := Usize.checked_add_bv_spec x y
  cases hca : Usize.checked_add x y with
  | none => rfl
  | some z => rw [hca] at hc; simp at hc; omega

theorem checked_sub_some (x y : Usize) (h : y.val ≤ x.val) :
    Usize.checked_sub x y = some (uz (x.val - y.val)) := by
  have hc := Usize.checked_sub_bv_spec x y
  cases hca : Usize.checked_sub x y with
  | none => rw [hca] at hc; simp at hc; omega
  | some z =>
    rw [hca] at hc
    obtain ⟨-, hz, -⟩ := hc
    rw [uz_eq z, hz]

theorem checked_sub_none (x y : Usize) (h : x.val < y.val) :
    Usize.checked_sub x y = none := by
  have hc := Usize.checked_sub_bv_spec x y
  cases hca : Usize.checked_sub x y with
  | none => rfl
  | some z => rw [hca] at hc; simp at hc; omega

theorem u8_sat_add (x : U8) (h : x.val < 255) :
    core.num.U8.saturating_add x 1#u8 = u8 (x.val + 1) := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U8.saturating_add_val_eq, u8_val, UScalar.max_UScalarTy_U8_eq, U8.max_eq]
  have : (1#u8 : U8).val = 1 := rfl
  rw [this]
  omega

end ProtoHttp2
