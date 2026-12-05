import FictionetProtoHttp2Pz
import CodecMeaning.Equality
import CodecMeaning.Checksum
import PzBe
import Library

/-! # Pure constants, arithmetic, and leaf effect lemmas for HTTP/2

Canonical scalars (`u8`, `u16`, `u32`, `u64`, `uz`), bit/shift/checked
arithmetic helpers, and pure per-function effect lemmas for leaf constants and
parsers (`PREFACE`, `Preface::parse`, `defined_flags`, `setting_fault`,
`Setting::validate`, `Setting::parse`, `State::eq`, `Fed::found`, `Span::of`,
`SettingList::new`, `Dependency::bytes`, `PutArray::new`, `PutBytes::new`).
No RFC specifications are imported here. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-! ## Canonical scalars -/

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

theorem max_big : 2 ^ 32 - 1 ≤ Usize.max := by
  have := usize_big; rw [usize_max_eq]; omega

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

theorem u64_zero : u64 0 = 0#u64 := rfl
theorem u8_zero : u8 0 = 0#u8 := rfl

/-! ## Bits, shifts, casts, and checked operations -/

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

theorem not_u8 (d : Nat) (hd : d < 256) : ~~~ (u8 d) = u8 (255 - d) := by
  apply UScalar.eq_of_val_eq
  rw [u8_val]
  show (~~~ (BitVec.ofNat 8 d)).toNat = _
  rw [BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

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

theorem u8_sat (sr : Nat) (h : sr < 256) :
    core.num.U8.saturating_add (u8 sr) 1#u8 = u8 (min 255 (sr + 1)) := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U8.saturating_add_val_eq, u8_val, u8_val, UScalar.max_UScalarTy_U8_eq, U8.max_eq]
  have : (1#u8 : U8).val = 1 := rfl
  have h2 : sr % 2 ^ 8 = sr := Nat.mod_eq_of_lt (by omega)
  rw [this, h2]
  omega

theorem u8_eq_lit (n k : Nat) (hn : n < 256) (_hk : k < 256) (x : U8) (hx : x.val = k) :
    u8 n = x ↔ n = k := by
  constructor
  · intro h; have := congrArg UScalar.val h
    rw [u8_val, show n % 2 ^ 8 = n from Nat.mod_eq_of_lt (by omega), hx] at this; exact this
  · intro h; apply UScalar.eq_of_val_eq
    rw [u8_val, show n % 2 ^ 8 = n from Nat.mod_eq_of_lt (by omega), hx, h]

theorem cast_u32_of_u64 (x : U64) : UScalar.cast .U32 x = u32 x.val := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, u32_val]; rfl
theorem cast_u8_of_u64 (x : U64) : UScalar.cast .U8 x = u8 x.val := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, u8_val]; rfl
theorem cast_u16_of_u64 (x : U64) : UScalar.cast .U16 x = u16 x.val := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, u16_val]; rfl
theorem cast_uz_of_u32 (x : U32) : UScalar.cast .Usize x = uz x.val := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, uz_val]; rfl

theorem lit_uz {n : Nat} (x : Usize) (hx : x.val = n) (hn : n < 2 ^ 32) : x = uz n := by
  apply UScalar.eq_of_val_eq; rw [hx, uz_val_lt _ hn]

theorem uz_add (a b : Nat) (hab : a + b < 2 ^ 32) : uz a + uz b = ok (uz (a + b)) := by
  have := Usize.add_spec (x := uz a) (y := uz b) (by
    rw [uz_val_lt _ (by omega), uz_val_lt _ (by omega), usize_max_eq]; have := usize_big; omega)
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec this
  rw [hz, lit_uz z (by rw [hzv, uz_val_lt _ (by omega), uz_val_lt _ (by omega)]) hab]

theorem uz_sub (a b : Nat) (h : b ≤ a) (ha : a ≤ Usize.max) : uz a - uz b = ok (uz (a - b)) := by
  have hb : b ≤ Usize.max := le_trans h ha
  obtain ⟨z, hz, hzv, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := uz a) (y := uz b)
    (by rw [uz_val_of _ ha, uz_val_of _ hb]; exact h))
  rw [hz, uz_eq z, hzv, uz_val_of _ ha, uz_val_of _ hb]

theorem uz_div6 (a : Nat) (ha : a ≤ Usize.max) : uz a / 6#usize = ok (uz (a / 6)) := by
  have h6 : (6#usize : Usize).val = 6 := by simp
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec (uz a) (y := 6#usize) (by rw [h6]; decide)
  rw [hz, uz_eq z, hzv, uz_val_of _ ha, h6]

theorem u64_shr32 (x : U64) : x >>> 32#i32 = ok (u64 (x.val / 2 ^ 32)) := by
  rw [shr_ok x 32#i32 (by decide) (by decide)]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [shr_val, u64_val, Nat.mod_eq_of_lt]
  · rfl
  · have := u64_lt x
    exact lt_of_le_of_lt (Nat.div_le_self _ _) this

theorem uz_eq_iff (a b : Nat) (ha : a ≤ Usize.max) (hb : b ≤ Usize.max) :
    uz a = uz b ↔ a = b := by
  constructor
  · intro h; have := congrArg UScalar.val h; rwa [uz_val_of _ ha, uz_val_of _ hb] at this
  · intro h; rw [h]

theorem uz_zero_iff (a : Nat) (ha : a ≤ Usize.max) : uz a = 0#usize ↔ a = 0 := by
  rw [show (0#usize : Usize) = uz 0 from rfl, uz_eq_iff _ _ ha (by simp)]

theorem uz_add1 (a : Nat) (h : a + 1 ≤ Usize.max) :
    Usize.checked_add (uz a) 1#usize = some (uz (a + 1)) := by
  have h1z : (1#usize : Usize).val = 1 := by simp
  rw [checked_add_some _ _ (by rw [uz_val_of _ (by omega), h1z]; exact h), uz_val_of _ (by omega),
    h1z]

theorem uz_add1_none (a : Nat) (ha : a ≤ Usize.max) (h : Usize.max < a + 1) :
    Usize.checked_add (uz a) 1#usize = none := by
  have h1z : (1#usize : Usize).val = 1 := by simp
  rw [checked_add_none _ _ (by rw [uz_val_of _ ha, h1z]; exact h)]

theorem uz_sub1 (a : Nat) (ha : a ≤ Usize.max) (h : a ≠ 0) :
    Usize.checked_sub (uz a) 1#usize = some (uz (a - 1)) := by
  have h1z : (1#usize : Usize).val = 1 := by simp
  rw [checked_sub_some _ _ (by rw [uz_val_of _ ha, h1z]; omega), uz_val_of _ ha, h1z]

theorem uz_sub1_none (a : Nat) (ha : a ≤ Usize.max) (h : a = 0) :
    Usize.checked_sub (uz a) 1#usize = none := by
  have h1z : (1#usize : Usize).val = 1 := by simp
  rw [checked_sub_none _ _ (by rw [uz_val_of _ ha, h1z]; omega)]

theorem from_u8_uz (b : U8) : core.convert.num.FromUsizeU8.from b = uz b.val := by
  apply UScalar.eq_of_val_eq
  rw [core.convert.num.FromUsizeU8.from_val_eq, uz_val_lt _ (by have := u8_lt b; omega)]

theorem sat_add_val (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.saturating_add a b).val = a.val + b.val := by
  rw [Library.usize_sat_add_val]; omega

theorem ok_or_some {T E : Type} (x : T) (e : E) :
    core.option.Option.ok_or (some x) e = ok (.Ok x) := rfl
theorem ok_or_none {T E : Type} (e : E) :
    core.option.Option.ok_or (none : Option T) e = ok (.Err e) := rfl
theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) =
      ok (.Continue x) := rfl
theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl
theorem residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem spec_of_eq {α : Type} {m : Result α} {v : α} (h : m = ok v) : m ⦃ x => x = v ⦄ := by
  rw [h]; simp [WP.spec_ok]

theorem lift_eq {α : Type} (x : α) : lift x = ok x := rfl

/-- Bit `i` of a number. -/
def bitN (n i : Nat) : Bool := n / 2 ^ i % 2 = 1

theorem and_bit (x : U8) (i : Nat) (hi : i < 8) :
    (x &&& u8 (2 ^ i) = 0#u8) ↔ ¬ bitN x.val i := by
  constructor
  · intro h hb
    have := congrArg UScalar.val h
    rw [UScalar.val_and, u8_val, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)] at this
    simp only [bitN, decide_eq_true_eq] at hb
    have ht : (x.val &&& 2 ^ i).testBit i = true := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
      simp [hb]
    rw [this] at ht
    simp at ht
  · intro hb
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, u8_val, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)]
    show _ = 0
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj
      simp only [decide_true, Bool.and_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [bitN, decide_eq_true_eq] at hb
      simp [hb]
    · simp [hj]

theorem bne_bit (x : U8) (i : Nat) (hi : i < 8) :
    (x &&& u8 (2 ^ i) != 0#u8) = bitN x.val i := by
  have := and_bit x i hi
  by_cases h : x &&& u8 (2 ^ i) = 0#u8
  · have hb : bitN x.val i = false := by simpa [h] using this
    simp [h, hb]
  · have hb : bitN x.val i = true := by simpa [h] using this
    simp [h, hb]

theorem bne8 (x : U8) : (x &&& 8#u8 != 0#u8) = bitN x.val 3 := bne_bit x 3 (by decide)
theorem bne1 (x : U8) : (x &&& 1#u8 != 0#u8) = bitN x.val 0 := bne_bit x 0 (by decide)
theorem bne32 (x : U8) : (x &&& 32#u8 != 0#u8) = bitN x.val 5 := bne_bit x 5 (by decide)

theorem land_bit (n i : Nat) : (n &&& 2 ^ i = 0) ↔ ¬ bitN n i := by
  constructor
  · intro h hb
    simp only [bitN, decide_eq_true_eq] at hb
    have ht : (n &&& 2 ^ i).testBit i = true := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
      simp [hb]
    rw [h] at ht
    simp at ht
  · intro hb
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj
      simp only [decide_true, Bool.and_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [bitN, decide_eq_true_eq] at hb
      simp [hb]
    · simp [hj]

theorem land32 (n : Nat) : (n &&& 32 = 0) ↔ ¬ bitN n 5 := land_bit n 5
theorem land8 (n : Nat) : (n &&& 8 = 0) ↔ ¬ bitN n 3 := land_bit n 3
theorem bit0_eq (n : Nat) : bitN n 0 = decide (n % 2 = 1) := by simp [bitN]

theorem bne_u32 (x : U32) : (x != 0#u32) = !decide (x.val = 0) := by
  by_cases h : x.val = 0
  · have : x = 0#u32 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp [this]
  · have : x ≠ 0#u32 := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem eq_u32_dec (x : U32) (n : Nat) (y : U32) (hy : y.val = n) :
    decide (x = y) = decide (x.val = n) := by
  rw [← hy]
  by_cases h : x = y
  · simp [h]
  · have : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

/-! ## Translated constants -/

theorem max_window_val : http2.MAX_WINDOW.val = 2147483647 := by
  simp [http2.MAX_WINDOW]

theorem default_frame_size_val : http2.DEFAULT_FRAME_SIZE.val = 16384 := by
  simp [http2.DEFAULT_FRAME_SIZE]

theorem max_frame_size_val : http2.MAX_FRAME_SIZE.val = 16777215 := by
  simp [http2.MAX_FRAME_SIZE]

theorem max_frame_cast_u32 : UScalar.cast .U32 http2.MAX_FRAME_SIZE = u32 16777215 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, max_frame_size_val, u32_val]
  decide

theorem max_frame_cast : (UScalar.cast .U32 http2.MAX_FRAME_SIZE).val = 16777215 := by
  rw [max_frame_cast_u32, u32_val]
  decide

theorem header_len_val : http2.HEADER_LEN.val = 9 := by
  simp [http2.HEADER_LEN]

theorem header_len_u8 : UScalar.cast .U8 http2.HEADER_LEN = u8 9 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, header_len_val, u8_val]
  decide

theorem nine_eq : http2.HEADER_LEN = uz 9 :=
  lit_uz _ header_len_val (by decide)

/-- The low 31 bits of a `u32`. -/
theorem mask31 (x : U32) : x &&& http2.MAX_WINDOW = u32 (x.val % 2 ^ 31) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, u32_val, max_window_val]
  have hm : (2147483647 : Nat) = 2 ^ 31 - 1 := by decide
  rw [hm, and_mask]
  have := u32_lt x
  omega

theorem low31 (x : U64) : u32 x.val &&& http2.MAX_WINDOW = u32 (x.val % 2 ^ 31) := by
  rw [mask31, u32_val]
  congr 1
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem low31' (n : Nat) : u32 n &&& http2.MAX_WINDOW = u32 (n % 2 ^ 31) := by
  rw [mask31, u32_val]
  congr 1
  exact Nat.mod_mod_of_dvd _ (by decide)

/-! ## Splitting and leaf helpers -/

theorem split_short (N : Usize) (s : Slice U8) (h : s.val.length < N.val) :
    fictionet_pz.split N s = ok none := by
  simp only [Pz.split_eq, Slice.length, h, ↓reduceDIte]

theorem split_long (N : Usize) (s : Slice U8) (h : N.val ≤ s.val.length) :
    ∃ a : Std.Array U8 N, fictionet_pz.split N s = ok (some (a, s.drop N)) ∧
      a.val = s.val.take N.val := by
  have hn : ¬ s.length < N.val := by simp only [Slice.length]; omega
  exact ⟨Pz.headOf N s hn, by simp only [Pz.split_eq, hn, ↓reduceDIte], Pz.headOf_val N s hn⟩

/-- The 24 bytes of `PREFACE`. -/
def prefaceBytes : List U8 :=
  [80#u8, 82#u8, 73#u8, 32#u8, 42#u8, 32#u8, 72#u8, 84#u8, 84#u8, 80#u8,
   47#u8, 50#u8, 46#u8, 48#u8, 13#u8, 10#u8, 13#u8, 10#u8, 83#u8, 77#u8,
   13#u8, 10#u8, 13#u8, 10#u8]

theorem preface_val : http2.PREFACE.val = prefaceBytes := by
  unfold http2.PREFACE prefaceBytes
  rfl

/-- Pure effect of `Preface::parse`. -/
theorem preface_parse_effect (s : Slice U8) :
    ∃ r, http2.Preface.parse s = ok r ∧
      match r with
      | .Ok (p, after) => s.val.take 24 = http2.PREFACE.val ∧
          p.magic.val = http2.PREFACE.val ∧ after.val = s.val.drop 24
      | .Err .Cut => s.val.length < 24
      | .Err .Preface => 24 ≤ s.val.length ∧ s.val.take 24 ≠ http2.PREFACE.val
      | .Err _ => False := by
  unfold http2.Preface.parse
  by_cases h : s.val.length < 24
  · refine ⟨.Err .Cut, by simp [split_short 24#usize s h], h⟩
  · have hl : 24 ≤ s.val.length := by omega
    obtain ⟨a, hsplit, ha⟩ := split_long 24#usize s hl
    have hm : (http2.Preface.ofBytes a).magic.val = s.val.take 24 := by
      have := http2.Preface.read_write a
      simp only [http2.Preface.bytes] at this
      rw [this, ha]
      rfl
    by_cases he : s.val.take 24 = http2.PREFACE.val
    · exists .Ok (http2.Preface.ofBytes a, s.drop 24#usize)
      refine ⟨?_, he, ?_, ?_⟩
      · simp [hsplit, http2.Preface.pz_read_eq, CodecMeaning.byte_array_eq_value, hm, he]
      · rw [hm, he]
      · simp [Slice.drop]
    · refine ⟨.Err .Preface, ?_, hl, he⟩
      simp [hsplit, http2.Preface.pz_read_eq, CodecMeaning.byte_array_eq_value, hm, he]

/-- The flags each frame type defines, as `defined_flags` gives them. -/
def definedN (k : Nat) : Nat :=
  if k = 0 then 9 else if k = 1 then 45 else if k = 4 ∨ k = 6 then 1 else if k = 5 then 12
  else if k = 9 then 4 else if k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 8 then 0 else 255

theorem defined_flags_eq (k : U8) : http2.defined_flags k = ok (u8 (definedN k.val)) := by
  unfold http2.defined_flags definedN
  split <;> simp_all [UScalar.eq_equiv, CodecMeaning.uscalar_mk_val] <;> rfl

/-- The refusal `setting_fault` gives a setting, by its numbers. -/
def faultOf (i v : Nat) : Option http2.Error :=
  if i = 2 ∧ 1 < v then some .Setting
  else if i = 4 ∧ 2147483647 < v then some .SettingWindow
  else if i = 5 ∧ (v < 16384 ∨ 16777215 < v) then some .Setting
  else none

theorem faultOf_cases (i v : Nat) :
    faultOf i v = none ∨ faultOf i v = some .Setting ∨ faultOf i v = some .SettingWindow := by
  unfold faultOf
  split
  · right; left; rfl
  · split
    · right; right; rfl
    · split
      · right; left; rfl
      · left; rfl

theorem setting_fault_eq (id : U16) (v : U32) :
    http2.setting_fault id v = ok (faultOf id.val v.val) := by
  have c1 : (UScalar.cast .U32 http2.DEFAULT_FRAME_SIZE).val = 16384 := by
    rw [UScalar.cast_val_eq, default_frame_size_val]; decide
  have c2 : (UScalar.cast .U32 http2.MAX_FRAME_SIZE).val = 16777215 := max_frame_cast
  have hmw := max_window_val
  unfold http2.setting_fault faultOf
  split <;> simp_all [UScalar.eq_equiv, CodecMeaning.uscalar_mk_val, lift] <;> split_ifs <;> simp_all
  all_goals omega

theorem setting_validate_eq (a : Std.Array U8 2#usize) (c : Std.Array U8 4#usize) :
    http2.Setting.validate (http2.Setting.mk a c) = ok
      (match faultOf (core.num.U16.from_be_bytes a).val (core.num.U32.from_be_bytes c).val with
       | none => .Ok ()
       | some e => .Err e) := by
  unfold http2.Setting.validate http2.setting_refusal
  simp only [Pz.u16_get, Pz.u32_get, bind_ok, setting_fault_eq]
  cases faultOf (core.num.U16.from_be_bytes a).val (core.num.U32.from_be_bytes c).val <;>
    simp [core.option.Option.is_none]

/-- Outcome when `Setting::parse` accepts a 6-byte setting entry. -/
structure SettingParseOk (s : Slice U8) (id val : Nat)
    (r : core.result.Result (http2.Setting × Slice U8) http2.Error) where
  st : http2.Setting
  after : Slice U8
  eq : r = .Ok (st, after)
  idEq : (core.num.U16.from_be_bytes st.id).val = id
  valEq : (core.num.U32.from_be_bytes st.value).val = val
  afterEq : after.val = s.val.drop 6

/-- Pure effect of `Setting::parse`. -/
theorem setting_parse_effect (s : Slice U8) :
    ∃ r, http2.Setting.parse s = ok r ∧
      if s.val.length < 6 then r = .Err .Cut
      else
        let id := Wire.beNat (s.val.take 2)
        let val := Wire.beNat ((s.val.drop 2).take 4)
        match faultOf id val with
        | none => Nonempty (SettingParseOk s id val r)
        | some e => r = .Err e := by
  unfold http2.Setting.parse
  by_cases h : s.val.length < 6
  · exact ⟨.Err .Cut, by simp [split_short 6#usize s h], by simp [h]⟩
  · have hl : 6 ≤ s.val.length := by omega
    obtain ⟨a, hsplit, hv⟩ := split_long 6#usize s hl
    have hv' : s.val.take 6 = a.val := by rw [hv]; rfl
    obtain ⟨l, hlv⟩ : ∃ l, a.val = l := ⟨_, rfl⟩
    have ha : l.length = 6 := by rw [← hlv]; simp
    match l, hlv, ha with
    | [b0, b1, b2, b3, b4, b5], hlv, _ =>
      have hst : http2.Setting.ofBytes a =
          http2.Setting.mk (Std.Array.make 2#usize [b0, b1]) (Std.Array.make 4#usize [b2, b3, b4, b5]) := by
        simp [http2.Setting.ofBytes, hlv]
      have hid : (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b0, b1])).val =
          b0.val * 256 + b1.val := Pz.be16_val b0 b1
      have hval : (core.num.U32.from_be_bytes (Std.Array.make 4#usize [b2, b3, b4, b5])).val =
          ((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val := Pz.be32_val b2 b3 b4 b5
      have ht2 : s.val.take 2 = [b0, b1] := by
        have := congrArg (List.take 2) hv'
        rw [List.take_take, min_eq_left (by decide), hlv] at this
        simpa using this
      have hd2 : (s.val.drop 2).take 4 = [b2, b3, b4, b5] := by
        have := congrArg (List.drop 2) hv'
        rw [List.drop_take, hlv] at this
        simpa using this
      have hbe2 : Wire.beNat (s.val.take 2) = b0.val * 256 + b1.val := by
        rw [ht2]; simp [Wire.beNat]
      have hbe4 : Wire.beNat ((s.val.drop 2).take 4) =
          ((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val := by
        rw [hd2]; simp [Wire.beNat]
      have hvalid := setting_validate_eq (Std.Array.make 2#usize [b0, b1])
        (Std.Array.make 4#usize [b2, b3, b4, b5])
      rw [hid, hval, ← hst] at hvalid
      have hrun : ∀ r, http2.Setting.validate (http2.Setting.ofBytes a) = ok r →
          (do
            let setting ← http2.Setting.pz_read a
            let r ← http2.Setting.validate setting
            match r with
            | core.result.Result.Ok _ => ok (core.result.Result.Ok (setting, s.drop 6#usize))
            | core.result.Result.Err e => ok (core.result.Result.Err e)) =
          ok (match r with
            | .Ok _ => core.result.Result.Ok (http2.Setting.ofBytes a, s.drop 6#usize)
            | .Err e => .Err e) := by
        intro r hr
        rw [http2.Setting.pz_read_eq, bind_ok, hr, bind_ok]
        cases r <;> rfl
      cases hf : faultOf (b0.val * 256 + b1.val)
          (((b2.val * 256 + b3.val) * 256 + b4.val) * 256 + b5.val) with
      | none =>
        rw [hf] at hvalid
        refine ⟨.Ok (http2.Setting.ofBytes a, s.drop 6#usize), ?_, ?_⟩
        · simp only [hsplit, bind_ok]; exact hrun _ hvalid
        · simp only [h, ↓reduceIte, hbe2, hbe4, hf]
          exact ⟨{ st := http2.Setting.ofBytes a, after := s.drop 6#usize, eq := rfl,
                   idEq := by rw [hst, hid], valEq := by rw [hst, hval],
                   afterEq := by simp [Slice.drop] }⟩
      | some e =>
        rw [hf] at hvalid
        refine ⟨.Err e, ?_, ?_⟩
        · simp only [hsplit, bind_ok]; exact hrun _ hvalid
        · simp only [h, ↓reduceIte, hbe2, hbe4, hf]
    | [], _, h | [_], _, h | [_, _], _, h | [_, _, _], _, h | [_, _, _, _], _, h
    | [_, _, _, _, _], _, h | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, h => simp at h

/-- Whether two parser states are the same, as `State::eq` decides it. -/
def stEq : http2.State → http2.State → Bool
  | .Header, .Header | .Fields, .Fields | .Body, .Body | .Padding, .Padding | .Given, .Given => true
  | _, _ => false

theorem state_eq (a b : http2.State) :
    http2.State.Insts.CoreCmpPartialEqState.eq a b = ok (stEq a b) := by
  cases a <;> cases b <;>
    simp [http2.State.Insts.CoreCmpPartialEqState.eq, http2.State.read_discriminant, stEq]

/-- What `Fed::found` gives. -/
def fedFound {T : Type} : fictionet_codec.parse.Fed T → T
  | .More v => v
  | .Last v => v

theorem found_eq {T : Type} (fed : fictionet_codec.parse.Fed T) :
    fictionet_codec.parse.Fed.found fed = ok (fedFound fed) := by
  cases fed <;> rfl

theorem settingList_new_eq (sp : fictionet_codec.parse.Span) (n : Usize) :
    http2.SettingList.new sp n = ok (http2.SettingList.mk sp n) := rfl

/-- Whether a span lies inside the octets `b`. -/
def Inside (s : fictionet_codec.parse.Span) (b : List U8) : Prop :=
  s.start.val ≤ s.end.val ∧ s.end.val ≤ b.length

instance (s : fictionet_codec.parse.Span) (b : List U8) : Decidable (Inside s b) := by
  unfold Inside; infer_instance

/-- The octets of `b` a span names. -/
def bytesOf (s : fictionet_codec.parse.Span) (b : List U8) : List U8 :=
  (b.drop s.start.val).take (s.end.val - s.start.val)

theorem span_of_eq (s : fictionet_codec.parse.Span) (st : Slice U8) :
    ∃ o, fictionet_codec.parse.Span.of s st = ok o ∧
      match o with
      | some v => Inside s st.val ∧ v.val = bytesOf s st.val
      | none => ¬ Inside s st.val := by
  unfold fictionet_codec.parse.Span.of
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases h : s.start ≤ s.end ∧ s.end ≤ Slice.length st
  · simp only [h, and_self, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := h
      constructor <;> scalar_tac
    · simp [List.slice, bytesOf]
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rintro ⟨h1, h2⟩
    apply h
    constructor <;> scalar_tac

theorem bytesOf_length (s : fictionet_codec.parse.Span) (b : List U8) (h : Inside s b) :
    (bytesOf s b).length = s.end.val - s.start.val := by
  unfold bytesOf
  obtain ⟨h1, h2⟩ := h
  simp
  omega

theorem dep_bytes_eq (d : http2.Dependency) :
    http2.Dependency.bytes d = d.node.val ++ [d.weight] := by
  unfold http2.Dependency.bytes
  rfl

theorem putArray_new_eq {N : Usize} (a : Std.Array U8 N) :
    fictionet_codec.emit.PutArray.new a = ok (fictionet_codec.emit.PutArray.mk a 0#usize) := rfl

theorem putBytes_new_eq (s : Slice U8) :
    fictionet_codec.emit.PutBytes.new s = ok (fictionet_codec.emit.PutBytes.mk s) := rfl

end ProtoHttp2
