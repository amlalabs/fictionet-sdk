module

public import CodecMeaning.Pull
public import Library
public import CodecMeaning.Effect.Add
public import CodecMeaning.Effect.ByteIn
public import CodecMeaning.Effect.FoldTo16
public import CodecMeaning.Effect.InternetValue
public import CodecMeaning.Effect.LeWord
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.Swapped
import all FictionetCodec.Groups.checksum_Internet_new

@[expose] public section

/-! # Internet checksum folding, word helpers, and slice reads -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-! ## The helpers -/

theorem land_65535 (n : Nat) : n &&& 65535 = n % 65536 :=
  Nat.and_two_pow_sub_one_eq_mod n 16

/-! ## Folding -/

/-- Two numbers fold to the same 16-bit sum when they agree modulo 65535
and are zero together. -/
theorem foldCarries_congr {a b : Nat} (hm : a % 65535 = b % 65535) (hz : a = 0 ↔ b = 0) :
    foldCarries a = foldCarries b := by
  rw [foldCarries_eq, foldCarries_eq]
  by_cases ha : a = 0
  · simp [ha, hz.mp ha]
  · have hb : b ≠ 0 := fun h => ha (hz.mpr h)
    simp only [ha, hb, ↓reduceIte]
    omega

theorem foldCarries_mod {a b : Nat} (h : foldCarries a = foldCarries b) :
    a % 65535 = b % 65535 ∧ (a = 0 ↔ b = 0) := by
  rw [foldCarries_eq, foldCarries_eq] at h
  split at h <;> split at h <;> omega

theorem rotl64_val (x : U64) :
    (core.num.U64.rotate_left x 32#u32).val = (x.val * 4294967296 + x.val / 4294967296) % 18446744073709551616 := by
  simp only [core.num.U64.rotate_left, UScalar.rotate_left, UScalar.val]
  rw [BitVec.toNat_rotateLeft_eq_add]
  simp

theorem rotl32_val (x : U32) :
    (core.num.U32.rotate_left x 16#u32).val = (x.val * 65536 + x.val / 65536) % 4294967296 := by
  simp only [core.num.U32.rotate_left, UScalar.rotate_left, UScalar.val]
  rw [BitVec.toNat_rotateLeft_eq_add]
  simp

theorem rotl16_val (x : U16) :
    (core.num.U16.rotate_left x 8#u32).val = (x.val * 256 + x.val / 256) % 65536 := by
  simp only [core.num.U16.rotate_left, UScalar.rotate_left, UScalar.val]
  rw [BitVec.toNat_rotateLeft_eq_add]
  simp

/-- A number below `m * m` plus itself with its two base-`m` digits
swapped, modulo `m * m`, divided by `m`: the digits' sum with the carry out
of the low digit added back. -/
theorem fold_halves (m x : Nat) (hm : 0 < m) (hx : x < m * m) :
    ((x + (x * m + x / m) % (m * m)) % (m * m)) / m =
      if x % m + x / m < m then x % m + x / m else x % m + x / m - (m - 1) := by
  have hd : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  have hlo : x % m < m := Nat.mod_lt _ hm
  have hhi : x / m < m := Nat.div_lt_of_lt_mul hx
  generalize x / m = hi at hd hhi
  generalize x % m = lo at hd hlo
  subst hd
  have hrot : ((m * hi + lo) * m + hi) % (m * m) = lo * m + hi := by
    rw [show (m * hi + lo) * m + hi = (lo * m + hi) + hi * (m * m) by ring, Nat.add_mul_mod_self_right]
    apply Nat.mod_eq_of_lt
    nlinarith
  rw [hrot, show m * hi + lo + (lo * m + hi) = (lo + hi) * m + (lo + hi) by ring]
  split
  · rename_i hs
    rw [Nat.mod_eq_of_lt (by nlinarith), Nat.add_comm, Nat.add_mul_div_right _ _ hm,
      Nat.div_eq_of_lt (by omega)]
    omega
  · rename_i hs
    have hsum : (lo + hi) * m + (lo + hi) = (lo + hi - m + 1) * m + (lo + hi - m) + 1 * (m * m) := by
      have : lo + hi = (lo + hi - m) + m := by omega
      conv_lhs => rw [this]
      ring_nf
    have hsmall : lo + hi - m + 1 < m := by omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith),
      Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega)]
    omega

theorem fold32_arith (x : Nat) (hx : x < 18446744073709551616) :
    let h := ((x + (x * 4294967296 + x / 4294967296)) %
      18446744073709551616) / 4294967296
    h < 4294967296 ∧ foldCarries h = foldCarries x := by
  intro h
  have e := fold_halves 4294967296 x (by norm_num) (by norm_num; omega)
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.add_mod_mod] at e
  have hh : h = if x % 4294967296 + x / 4294967296 < 4294967296 then
      x % 4294967296 + x / 4294967296 else x % 4294967296 + x / 4294967296 - 4294967295 := e
  have hd := Nat.div_add_mod x 4294967296
  refine ⟨by split at hh <;> omega, foldCarries_congr ?_ ?_⟩ <;> split at hh <;> omega

theorem fold16_arith (x : Nat) (hx : x < 4294967296) :
    let h := ((x + (x * 65536 + x / 65536)) % 4294967296) / 65536
    h < 65536 ∧ foldCarries h = foldCarries x := by
  intro h
  have e := fold_halves 65536 x (by norm_num) (by norm_num; omega)
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.add_mod_mod] at e
  have hh : h = if x % 65536 + x / 65536 < 65536 then
      x % 65536 + x / 65536 else x % 65536 + x / 65536 - 65535 := e
  have hd := Nat.div_add_mod x 65536
  refine ⟨by split at hh <;> omega, foldCarries_congr ?_ ?_⟩ <;> split at hh <;> omega

/-- `fold_to_16` folds every carry above 16 bits back in. -/
theorem fold_to_16_spec (x : U64) :
    checksum.fold_to_16 x ⦃ y => y.val = foldCarries x.val ⦄ := by
  have hx : x.val < 18446744073709551616 := by scalar_tac
  obtain ⟨h32, f32⟩ := fold32_arith x.val hx
  obtain ⟨i2, _, hi2v, hbv2⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec
      (x := core.num.U64.wrapping_add x (core.num.U64.rotate_left x 32#u32))
      (y := 32#i32) (by scalar_tac) (by scalar_tac))
  have hi2_eq :
      (UScalar.mk
        ((core.num.U64.wrapping_add x (core.num.U64.rotate_left x 32#u32)).bv >>> 32) : U64) = i2 :=
    (UScalar.eq_equiv_bv_eq _ _).mpr hbv2.symm
  have hhalf : CodecEffect.foldTo32 x = UScalar.cast .U32 i2 := by
    unfold CodecEffect.foldTo32
    rw [hi2_eq]
  have hu : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  have hu32 : UScalar.size UScalarTy.U32 = 4294967296 := by scalar_tac
  rw [core.num.U64.wrapping_add_val_eq, rotl64_val, hu, Nat.shiftRight_eq_div_pow] at hi2v
  norm_num at hi2v
  have hc : (UScalar.cast UScalarTy.U32 i2).val = i2.val := by
    rw [UScalar.cast_val_eq]; norm_num; omega
  obtain ⟨h16, f16⟩ := fold16_arith i2.val (by omega)
  obtain ⟨i5, _, hi5v, hbv5⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec
      (x := core.num.U32.wrapping_add (UScalar.cast .U32 i2)
        (core.num.U32.rotate_left (UScalar.cast .U32 i2) 16#u32))
      (y := 16#i32) (by scalar_tac) (by scalar_tac))
  have hi5_eq :
      (UScalar.mk
        ((core.num.U32.wrapping_add (UScalar.cast .U32 i2)
          (core.num.U32.rotate_left (UScalar.cast .U32 i2) 16#u32)).bv >>> 16) : U32) = i5 :=
    (UScalar.eq_equiv_bv_eq _ _).mpr hbv5.symm
  rw [core.num.U32.wrapping_add_val_eq, rotl32_val, hu32, Nat.shiftRight_eq_div_pow, hc] at hi5v
  norm_num at hi5v
  rw [CodecEffect.fold_to_16_eq, WP.spec_ok]
  unfold CodecEffect.foldTo16Value
  rw [hhalf, hi5_eq, UScalar.cast_val_eq]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega), hi5v, ← foldCarries_of_lt h16, f16, hi2v, f32]


theorem swap_fold (v : Nat) (hv : v < 65536) :
    (v * 256 + v / 256) % 65536 = foldCarries (256 * v) := by
  rw [foldCarries_eq]
  have hd := Nat.div_add_mod v 256
  have hl : v % 256 < 256 := Nat.mod_lt _ (by norm_num)
  generalize v / 256 = h at hd
  generalize v % 256 = l at hd hl
  subst hd
  have lhs : ((256 * h + l) * 256 + h) % 65536 = 256 * l + h := by
    rw [show (256 * h + l) * 256 + h = (256 * l + h) + h * 65536 by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [lhs]
  split
  · omega
  · have e : 256 * (256 * h + l) - 1 = (256 * l + h - 1) + h * 65535 := by omega
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `swapped` gives the sum of the same words with their bytes swapped. -/
theorem swapped_spec (v : U16) :
    checksum.swapped v = ok (core.num.U16.rotate_left v 8#u32) ∧
      (core.num.U16.rotate_left v 8#u32).val = foldCarries (256 * v.val) := by
  refine ⟨CodecEffect.swapped_eq v, ?_⟩
  rw [rotl16_val, swap_fold _ (by scalar_tac)]

/-- Folding twice folds once. -/
theorem foldCarries_idem (n : Nat) : foldCarries (foldCarries n) = foldCarries n :=
  foldCarries_of_lt (foldCarries_lt n)

/-- A folded summand folds in the sum as the summand does. -/
theorem foldCarries_add_fold (a b : Nat) : foldCarries (a + foldCarries b) = foldCarries (a + b) := by
  rw [Nat.add_comm, foldCarries_add_left, Nat.add_comm]

theorem foldCarries_add_congr {a a2 b b2 : Nat} (ha : foldCarries a = foldCarries a2)
    (hb : foldCarries b = foldCarries b2) : foldCarries (a + b) = foldCarries (a2 + b2) := by
  rw [← foldCarries_add_left, ha, foldCarries_add_left, Nat.add_comm, ← foldCarries_add_left, hb,
    foldCarries_add_left, Nat.add_comm]

theorem foldCarries_mul256 {a b : Nat} (h : foldCarries a = foldCarries b) :
    foldCarries (256 * a) = foldCarries (256 * b) := by
  obtain ⟨hm, hz⟩ := foldCarries_mod h
  exact foldCarries_congr (by omega) (by omega)

/-- The sum of the little-endian 16-bit words of `l`: each pair of bytes a
word with the first byte low, a last odd byte a word by itself. -/
def leSum : Bytes → Nat
  | [] => 0
  | [a] => a.val
  | a :: b :: l => a.val + 256 * b.val + leSum l

theorem leSum_mod : ∀ l : Bytes, (256 * leSum l) % 65535 = (words16 l).sum % 65535 ∧
    (leSum l = 0 ↔ (words16 l).sum = 0)
  | [] => by simp [leSum, words16]
  | [a] => by simp only [leSum, words16, List.sum_cons, List.sum_nil]; omega
  | a :: b :: l => by
    obtain ⟨h1, h2⟩ := leSum_mod l
    simp only [leSum, words16, List.sum_cons]
    omega

/-- Little-endian words sum to the big-endian sum with its bytes swapped. -/
theorem leSum_be (l : Bytes) : foldCarries (256 * leSum l) = foldCarries (words16 l).sum := by
  obtain ⟨h1, h2⟩ := leSum_mod l
  exact foldCarries_congr h1 (by omega)

theorem leSum_append : ∀ (a b : Bytes), a.length % 2 = 0 → leSum (a ++ b) = leSum a + leSum b
  | [], _, _ => by simp [leSum]
  | [_], _, h => by simp at h
  | x :: y :: l, b, h => by
    simp only [List.cons_append, leSum]
    rw [leSum_append l b (by simp only [List.length_cons] at h; omega)]
    omega

/-- Eight bytes read as one little-endian 64-bit number fold as their four
little-endian 16-bit words do. -/
theorem leNat_eight (l : Bytes) (h : l.length = 8) :
    foldCarries (leNat l) = foldCarries (leSum l) := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp only [leNat, leSum]
    exact foldCarries_congr (by omega) (by omega)

theorem leNat_eight_lt (l : Bytes) (h : l.length = 8) : leNat l < 18446744073709551616 := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp only [leNat]
    have := b0.hBounds; have := b1.hBounds; have := b2.hBounds; have := b3.hBounds
    have := b4.hBounds; have := b5.hBounds; have := b6.hBounds; have := b7.hBounds
    scalar_tac



/-- `add` is one's-complement addition: the sum with its carry added back. -/
theorem add_spec (a w : U16) :
    checksum.add a w ⦃ r => r.val = foldCarries (a.val + w.val) ⦄ := by
  have hm : UScalar.max UScalarTy.U16 = 65535 := by scalar_tac
  have hs : UScalar.size UScalarTy.U16 = 65536 := by simp; scalar_tac
  have hmax : U16.max = 65535 := by scalar_tac
  have ha : a.val < 65536 := by scalar_tac
  have hw : w.val < 65536 := by scalar_tac
  have hspec := core.num.U16.overflowing_add_eq a w
  dsimp only at hspec
  cases hadd : core.num.U16.overflowing_add a w with
  | mk total flag =>
    rw [hadd] at hspec
    dsimp only at hspec
    split_ifs at hspec with hc
    · obtain ⟨ht, rfl⟩ := hspec
      obtain ⟨r, hr, hrv⟩ := ok_of_spec
        (U16.add_spec (x := total) (y := 1#u16) (by simp only [UScalar.ofNatCore_val_eq]; omega))
      simp only [UScalar.ofNatCore_val_eq] at hrv
      have hok := CodecEffect.add_of_run (.carry hadd hr)
      rw [hok, WP.spec_ok, hrv, foldCarries_eq]
      split <;> omega
    · obtain ⟨ht, rfl⟩ := hspec
      have hok := CodecEffect.add_of_run (.noCarry hadd)
      rw [hok, WP.spec_ok, foldCarries_eq]
      split <;> omega

/-! ## Numbers from bytes -/

/-- The number whose base-256 digits are the bit vectors, least significant
first. -/
def leBits : List (BitVec 8) → Nat
  | [] => 0
  | x :: l => x.toNat + 256 * leBits l

theorem fromLEBytes_toNat : ∀ (l : List (BitVec 8)),
    (BitVec.fromLEBytes l).toNat = leBits l
  | [] => by simp [BitVec.fromLEBytes, leBits]
  | x :: l => by
    have ih := fromLEBytes_toNat l
    have hlt := (BitVec.fromLEBytes l).isLt
    have hx := x.isLt
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, leBits, List.length_cons]
    have h1 : 2 ^ 8 ≤ 2 ^ (8 * (l.length + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : 2 ^ (8 * l.length) ≤ 2 ^ (8 * (l.length + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 2 ^ 8 := by
      rw [← pow_add]; ring_nf
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hx h1), Nat.mod_eq_of_lt (lt_of_lt_of_le hlt h0),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [h2]; exact Nat.mul_lt_mul_of_pos_right hlt (by norm_num)),
      Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, ih]
    ring

theorem leBits_map (l : List U8) : leBits (l.map U8.bv) = leNat l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leBits, leNat, ih]; rfl

theorem fromBEBytes_toNat (l : List U8) :
    (BitVec.fromBEBytes (l.map U8.bv)).toNat = beNat l := by
  rw [BitVec.fromBEBytes, BitVec.toNat_cast, ← List.map_reverse, fromLEBytes_toNat, leBits_map,
    leNat_eq_beNat_reverse, List.reverse_reverse]

/-- A 16-bit number read big-endian from two bytes. -/
theorem u16_from_be_bytes (a : Array U8 2#usize) :
    (core.num.U16.from_be_bytes a).val = beNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U16.from_be_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromBEBytes_toNat]

/-- A 32-bit number read big-endian from four bytes. -/
theorem u32_from_be_bytes (a : Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = beNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U32.from_be_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromBEBytes_toNat]

/-- A 64-bit number read big-endian from eight bytes. -/
theorem u64_from_be_bytes (a : Array U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = beNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U64.from_be_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromBEBytes_toNat]

/-- A 128-bit number read big-endian from sixteen bytes. -/
theorem u128_from_be_bytes (a : Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).val = beNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U128.from_be_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromBEBytes_toNat]

/-- A word's bytes are its four network-order digits. -/
theorem u32_to_be_bytes (x : U32) :
    (core.num.U32.to_be_bytes x).val = beBytes 4 x.val := by
  have number : beNat (core.num.U32.to_be_bytes x).val = x.val := by
    have digits := core.num.U32.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 32) (by decide)]
    rfl
  have bytes := beBytes_beNat (core.num.U32.to_be_bytes x).val
  have size : (core.num.U32.to_be_bytes x).val.length = 4 := by simp
  rw [size, number] at bytes
  exact bytes.symm

/-- An IPv6-sized number's bytes are its sixteen network-order digits. -/
theorem u128_to_be_bytes (x : U128) :
    (core.num.U128.to_be_bytes x).val = beBytes 16 x.val := by
  have number : beNat (core.num.U128.to_be_bytes x).val = x.val := by
    have digits := core.num.U128.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 128) (by decide)]
    rfl
  have bytes := beBytes_beNat (core.num.U128.to_be_bytes x).val
  have size : (core.num.U128.to_be_bytes x).val.length = 16 := by simp
  rw [size, number] at bytes
  exact bytes.symm

/-! ## Lists of words -/

theorem foldCarries_sum_congr {α : Type} (f g : α → Nat) :
    ∀ (cs : List α), (∀ c ∈ cs, foldCarries (f c) = foldCarries (g c)) →
      foldCarries (cs.map f).sum = foldCarries (cs.map g).sum
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact foldCarries_add_congr (h c (by simp))
      (foldCarries_sum_congr f g cs (fun x hx => h x (by simp [hx])))

theorem sum_div_mod {α : Type} (f : α → Nat) (m : Nat) :
    ∀ (cs : List α), (cs.map f).sum = (cs.map fun c => f c % m).sum + m * (cs.map fun c => f c / m).sum
  | [] => by simp
  | c :: cs => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_div_mod f m cs]
    have := Nat.mod_add_div (f c) m
    rw [Nat.mul_add]
    omega

theorem sum_le_of_lt {α : Type} (f : α → Nat) (m : Nat) :
    ∀ (cs : List α), (∀ c ∈ cs, f c < m) → (cs.map f).sum ≤ cs.length * (m - 1)
  | [], _ => by simp
  | c :: cs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h c (by simp)
    have h2 := sum_le_of_lt f m cs (fun x hx => h x (by simp [hx]))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem leSum_flatten : ∀ (cs : List Bytes), (∀ c ∈ cs, c.length % 2 = 0) →
    leSum cs.flatten = (cs.map leSum).sum
  | [], _ => by simp [leSum]
  | c :: cs, h => by
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    rw [leSum_append _ _ (h c (by simp)), leSum_flatten cs (fun x hx => h x (by simp [hx]))]

theorem flatten_even : ∀ (cs : List Bytes), (∀ c ∈ cs, c.length % 2 = 0) →
    cs.flatten.length % 2 = 0
  | [], _ => by simp
  | c :: cs, h => by
    simp only [List.flatten_cons, List.length_append]
    have h1 := h c (by simp)
    have h2 := flatten_even cs (fun x hx => h x (by simp [hx]))
    omega

/-- The bytes of `l` before an odd last byte: all of them when there is
an even number. -/
def evenPart (l : Bytes) : Bytes := l.take (l.length - l.length % 2)

theorem evenPart_append (a b : Bytes) (ha : a.length % 2 = 0) :
    evenPart (a ++ b) = a ++ evenPart b := by
  unfold evenPart
  rw [List.length_append, List.take_append]
  have hge : a.length ≤ a.length + b.length - (a.length + b.length) % 2 := by omega
  rw [List.take_of_length_le hge]
  congr 2
  omega

theorem evenPart_short (b : Bytes) (h : b.length < 2) : evenPart b = [] := by
  unfold evenPart
  rw [show b.length - b.length % 2 = 0 by omega, List.take_zero]

theorem evenPart_even (a : Bytes) (h : a.length % 2 = 0) : evenPart a = a := by
  have e := evenPart_append a [] h
  rw [evenPart_short [] (by simp), List.append_nil] at e
  exact e

theorem u64_from_le_bytes (a : Array U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U64.from_le_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromLEBytes_toNat, leBits_map]

theorem u16_from_le_bytes (a : Array U8 2#usize) :
    (core.num.U16.from_le_bytes a).val = leNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U16.from_le_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromLEBytes_toNat, leBits_map]

/-- `le_word` reads eight bytes as one little-endian 64-bit number. -/
theorem le_word_spec (word : Slice U8) (h : word.val.length = 8) :
    checksum.le_word word ⦃ x => x.val = leNat word.val ⦄ := by
  have hfl : word.length = (8#usize : Usize).val := by simpa [Slice.length] using h
  have htry : ∃ arr : Array U8 8#usize,
      core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 word = ok (.Ok arr) ∧
      arr.val = word.val := by
    simp only [core.array.TryFromArrayCopySlice.try_from, hfl, ↓reduceDIte]
    exact ⟨_, rfl, by simp⟩
  obtain ⟨arr, htr, hval⟩ := htry
  have hok := CodecEffect.le_word_of_run (.ok htr)
  rw [hok, WP.spec_ok, u64_from_le_bytes, hval]

/-! ## The functions -/

/-- `new` starts with no words and no pending byte. -/
theorem new_spec : checksum.Internet.new = ok { sum := 0#u16, odd := none } := by rfl

/-- What a state's `value` complements: the sum, with a pending high byte
added as a word whose low byte is zero. -/
def pendingSum (s : checksum.Internet) : Nat :=
  match s.odd with
  | none => s.sum.val
  | some h => foldCarries (s.sum.val + h.val * 256)

/-- `value` is the 16-bit complement of the sum with the pending byte padded. -/
theorem value_spec (s : checksum.Internet) :
    checksum.Internet.value s ⦃ v => v.val = 65535 - pendingSum s ⦄ := by
  have hnot : ∀ x : U16, (~~~x).val = 65535 - x.val := by
    intro x
    show (~~~x.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  cases hodd : s.odd with
  | none =>
    have hok := CodecEffect.internet_value_of_run (.even hodd)
    rw [hok, WP.spec_ok, pendingSum, hodd, hnot]
  | some h =>
    obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec
      (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from h) 8#i32 (by decide) (by decide))
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (add_spec s.sum i1)
    have hra := CodecEffect.add_to_run hi2
    have hok := CodecEffect.internet_value_of_run (.odd hodd hi1 hra)
    have hh : h.val < 256 := by scalar_tac
    have hs : U16.size = 65536 := by scalar_tac
    have h8 : (2 : Nat) ^ (8#i32 : I32).toNat = 256 := by decide
    rw [hok, WP.spec_ok, pendingSum, hodd, hnot, hi2v, hi1v,
      core.convert.num.FromU16U8.from_val_eq, Nat.shiftLeft_eq, h8, hs,
      Nat.mod_eq_of_lt (by omega)]

/-- `span_at` gives the `count` bytes from `i`, when there are that many. -/
theorem span_at_spec (bytes : Slice U8) (i count : Usize) :
    checksum.span_at bytes i count ⦃ o => match o with
      | none => bytes.val.length < i.val + count.val
      | some p => i.val + count.val ≤ bytes.val.length ∧
          p.val = (bytes.val.drop i.val).take count.val ⦄ := by
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  have hspec := Usize.checked_add_bv_spec i count
  cases hadd : Usize.checked_add i count with
  | none =>
    rw [hadd] at hspec
    have hok := CodecEffect.span_at_of_run (.overflow (bytes := bytes) hadd)
    rw [hok, WP.spec_ok]
    scalar_tac
  | some e =>
    rw [hadd] at hspec
    by_cases hr : i.val + count.val ≤ bytes.val.length
    · have hcond : i ≤ e ∧ e.val ≤ bytes.length := by scalar_tac
      have he : e.val - i.val = count.val := by omega
      have hget : ∃ p : Slice U8,
          core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
            bytes { start := i, «end» := e } = ok (some p) ∧
          p.val = (bytes.val.drop i.val).take count.val := by
        simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
          hcond, and_self, ↓reduceIte]
        exact ⟨_, rfl, by simp [List.slice, he]⟩
      obtain ⟨p, hget, hp⟩ := hget
      have hok := CodecEffect.span_at_of_run (.get hadd hget)
      rw [hok, WP.spec_ok]
      exact ⟨hr, hp⟩
    · have hcond : ¬ (i ≤ e ∧ e.val ≤ bytes.length) := by scalar_tac
      have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
          bytes { start := i, «end» := e } = ok none := by
        simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
          hcond, ↓reduceIte]
      have hok := CodecEffect.span_at_of_run (.get hadd hget)
      rw [hok, WP.spec_ok]
      omega

/-- `byte_in` gives the byte at `i` of a span that long. -/
theorem byte_in_spec (span : Slice U8) (i : Usize) (h : i.val < span.val.length) :
    checksum.byte_in span i = ok span.val[i.val] := by
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) span i =
      ok (some span.val[i.val]) := by
    rw [get_usize, List.getElem?_eq_getElem h]
  exact CodecEffect.byte_in_of_run (.hit hget)

end CodecMeaning
