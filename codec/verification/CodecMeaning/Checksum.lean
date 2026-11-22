module

public import CodecMeaning.Pull
public import Library

@[expose] public section

/-! # `checksum::Internet`: the Internet checksum of RFC 1071

`Internet` takes bytes one at a time (`byte`) or a run at a time (`run`), in
any cuts, and `value` gives the Internet checksum of every byte it took:
the 16-bit one's complement of the one's-complement sum of their big-endian
16-bit words, an odd last byte padded with a zero low byte
(`Wire.internetChecksum`).

The state holds the one's-complement sum of the whole words so far (`sum`,
every carry folded back in) and the high byte of a word still waiting for
its low byte (`odd`). `run` and `internet` share one kernel, `sum_le`: eight
bytes at a time as one little-endian 64-bit word, the words added wrapping
at 2^64 and their high halves added apart, which gives the exact sum of the
low and high halves (`wrap_sub`); or, as aarch64 takes it, four bytes at a
time widened into a 64-bit sum (`sum_le_widened_spec`). Little-endian words
sum to the big-endian sum with its two bytes swapped (RFC 1071 section
2(B), `leSum_be`), and 2^16 and 2^32 are each 1 more than a multiple of
2^16 - 1, so the halves fold as the 16-bit words do. `total_blocks` runs
the kernel on blocks of 2^30 bytes, so no sum overflows for any length.
Runs shorter than 128 bytes take `sum_short` instead: Linux's chains of adds
with carry over 64, 40, 32, 16 and 8 bytes (`add_carry_spec`, `block_spec`). -/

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
  unfold checksum.fold_to_16
  have hx : x.val < 18446744073709551616 := by scalar_tac
  obtain ⟨h32, f32⟩ := fold32_arith x.val hx
  simp only [lift, bind_ok]
  step*
  have hu : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  have hu32 : UScalar.size UScalarTy.U32 = 4294967296 := by scalar_tac
  rw [core.num.U64.wrapping_add_val_eq, rotl64_val, hu, Nat.shiftRight_eq_div_pow] at i2_post
  norm_num at i2_post
  have hc : (UScalar.cast UScalarTy.U32 i2).val = i2.val := by
    rw [UScalar.cast_val_eq]; norm_num; omega
  obtain ⟨h16, f16⟩ := fold16_arith i2.val (by omega)
  rw [core.num.U32.wrapping_add_val_eq, rotl32_val, hu32, Nat.shiftRight_eq_div_pow, hc] at i5_post
  norm_num at i5_post
  rw [UScalar.cast_val_eq]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega), i5_post, ← foldCarries_of_lt h16, f16, i2_post, f32]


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
  refine ⟨rfl, ?_⟩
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
  unfold checksum.add
  step
  have hm : UScalar.max UScalarTy.U16 = 65535 := by scalar_tac
  have hs : U16.size = 65536 := by scalar_tac
  have ha : a.val < 65536 := by scalar_tac
  have hw : w.val < 65536 := by scalar_tac
  split_ifs at total_post with hc
  · obtain ⟨ht, rfl⟩ := total_post
    simp only [↓reduceIte]
    step*
    rw [foldCarries_eq]
    split <;> omega
  · obtain ⟨ht, rfl⟩ := total_post
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    rw [foldCarries_eq]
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
  unfold checksum.le_word
  step as ⟨r, hr⟩
  rcases r with a | e
  · simp only [WP.spec_ok]
    rw [u64_from_le_bytes, hr.1]
  · exfalso
    apply hr
    scalar_tac

/-! ## The functions -/

/-- `new` starts with no words and no pending byte. -/
theorem new_spec : checksum.Internet.new = ok { sum := 0#u16, odd := none } := rfl

/-- What a state's `value` complements: the sum, with a pending high byte
added as a word whose low byte is zero. -/
def pendingSum (s : checksum.Internet) : Nat :=
  match s.odd with
  | none => s.sum.val
  | some h => foldCarries (s.sum.val + h.val * 256)

/-- `value` is the 16-bit complement of the sum with the pending byte padded. -/
theorem value_spec (s : checksum.Internet) :
    checksum.Internet.value s ⦃ v => v.val = 65535 - pendingSum s ⦄ := by
  unfold checksum.Internet.value pendingSum
  have hnot : ∀ x : U16, (~~~x).val = 65535 - x.val := by
    intro x
    show (~~~x.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  cases s.odd with
  | none => simp only [WP.spec_ok, hnot]
  | some h =>
    simp only [lift, bind_ok]
    step
    step with add_spec
    have hh : h.val < 256 := by scalar_tac
    have hs : U16.size = 65536 := by scalar_tac
    rw [hnot, i2_post, i1_post, core.convert.num.FromU16U8.from_val_eq, Nat.shiftLeft_eq, hs,
      Nat.mod_eq_of_lt (by omega)]

/-- `span_at` gives the `count` bytes from `i`, when there are that many. -/
theorem span_at_spec (bytes : Slice U8) (i count : Usize) :
    checksum.span_at bytes i count ⦃ o => match o with
      | none => bytes.val.length < i.val + count.val
      | some p => i.val + count.val ≤ bytes.val.length ∧
          p.val = (bytes.val.drop i.val).take count.val ⦄ := by
  unfold checksum.span_at
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  step
  rcases o with _ | e
  · simp only [WP.spec_ok] at o_post ⊢
    scalar_tac
  · simp only at o_post ⊢
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    by_cases hr : i.val + count.val ≤ bytes.val.length
    · have hcond : i ≤ e ∧ e.val ≤ bytes.length := by scalar_tac
      have he : e.val - i.val = count.val := by omega
      simp only [hcond, and_self, ↓reduceIte, WP.spec_ok]
      exact ⟨hr, by simp [List.slice, he]⟩
    · have hcond : ¬ (i ≤ e ∧ e.val ≤ bytes.length) := by scalar_tac
      simp only [hcond, ↓reduceIte, WP.spec_ok]
      omega

/-- `byte_in` gives the byte at `i` of a span that long. -/
theorem byte_in_spec (span : Slice U8) (i : Usize) (h : i.val < span.val.length) :
    checksum.byte_in span i = ok span.val[i.val] := by
  unfold checksum.byte_in
  rw [get_usize, List.getElem?_eq_getElem h]
  simp only [bind_ok]

/-! ## Words eight bytes at a time -/

theorem toChunksExact_parts {α : Type} (n : Nat) (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).1.flatten ++ (List.toChunksExact n hn l).2 = l ∧
      (∀ c ∈ (List.toChunksExact n hn l).1, c.length = n) ∧
      (List.toChunksExact n hn l).2.length < n := by
  induction hk : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    unfold List.toChunksExact
    by_cases hl : l.length < n
    · simp [hl]
    · simp only [hl, ↓reduceDIte]
      obtain ⟨h1, h2, h3⟩ := ih (l.drop n).length (by simp; omega) (l.drop n) rfl
      refine ⟨?_, ?_, h3⟩
      · rw [List.flatten_cons, List.append_assoc, h1, List.take_append_drop]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp; omega
        · exact h2 c hc
theorem chunks_exact_spec (s : Slice U8) (n : Usize) (hn : n.val > 0) :
    core.slice.Slice.chunks_exact s n ⦃ c =>
      (c.chunks.map Slice.val).flatten ++ c.remainder.val = s.val ∧
        (∀ x ∈ c.chunks, x.val.length = n.val) ∧ c.remainder.val.length < n.val ⦄ := by
  unfold core.slice.Slice.chunks_exact
  simp only [hn, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  obtain ⟨h1, h2, h3⟩ := toChunksExact_parts n.val hn s.val
  have hmap : ((List.toChunksExact n.val hn s.val).1.attach.map
      (fun x => match x with
        | ⟨c, hc⟩ => Slice.from c (by
            have := List.toChunksExact_chunk_length hn s.val c hc
            scalar_tac))).map Slice.val =
      (List.toChunksExact n.val hn s.val).1 := by
    rw [List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val (List.toChunksExact _ hn s.val).1]
    apply List.map_congr_left
    intro x _
    simp
  refine ⟨by rw [hmap, h1], ?_, h3⟩
  intro x hx
  obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hx
  simp only [Slice.from_val]
  rw [h2 c hc]

theorem sum_le_loop0_spec (cs : List (Slice U8)) (rem : Slice U8) (full high : U64)
    (h8 : ∀ x ∈ cs, x.val.length = 8)
    (hb : high.val + cs.length * 4294967295 < 18446744073709551616) :
    checksum.sum_le_halves_loop0 { chunks := cs, remainder := rem } full high ⦃ p =>
      p.1.remainder = rem ∧
        p.2.1.val = (full.val + (cs.map fun c => leNat c.val).sum) % 18446744073709551616 ∧
        p.2.2.val = high.val + (cs.map fun c => leNat c.val / 4294967296).sum ⦄ := by
  induction cs generalizing full high with
  | nil =>
    rw [checksum.sum_le_halves_loop0]
    have : full.val < 18446744073709551616 := by scalar_tac
    simp [core.slice.iter.IteratorChunksExact.next, Nat.mod_eq_of_lt this]
  | cons c cs ih =>
    rw [checksum.sum_le_halves_loop0]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hc : c.val.length = 8 := h8 c (by simp)
    have hv := leNat_eight_lt c.val hc
    step with le_word_spec c hc as ⟨v, hv1⟩
    simp only [lift, bind_ok]
    step as ⟨i, hi, _⟩
    have hu : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
    have hiv : i.val = leNat c.val / 4294967296 := by
      rw [hi, hv1, Nat.shiftRight_eq_div_pow]
    have hilt : i.val ≤ 4294967295 := by omega
    simp only [List.length_cons] at hb
    apply WP.spec_mono (ih (core.num.U64.wrapping_add full v) (core.num.U64.wrapping_add high i)
      (fun x hx => h8 x (by simp [hx])) (by
        rw [core.num.U64.wrapping_add_val_eq, hu, Nat.mod_eq_of_lt (by omega)]; omega))
    rintro ⟨w, f, g⟩ ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, core.num.U64.wrapping_add_val_eq, hu, hv1]
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.mod_add_mod]
      congr 1
      ring
    · rw [h3, core.num.U64.wrapping_add_val_eq, hu, Nat.mod_eq_of_lt (by omega), hiv]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- `byte_in` gives the byte at `i` of a span that long. -/
theorem byte_in_step (span : Slice U8) (i : Usize) (h : i.val < span.val.length) :
    checksum.byte_in span i ⦃ b => b = span.val[i.val] ⦄ := by
  rw [byte_in_spec span i h]
  simp

theorem sum_le_loop1_spec (ps : List (Slice U8)) (rem : Slice U8) (sum : U64)
    (h2 : ∀ x ∈ ps, x.val.length = 2)
    (hb : sum.val + ps.length * 65535 < 18446744073709551616) :
    checksum.sum_le_halves_loop1 { chunks := ps, remainder := rem } sum ⦃ s =>
      s.val = sum.val + (ps.map fun p => leSum p.val).sum ⦄ := by
  induction ps generalizing sum with
  | nil =>
    rw [checksum.sum_le_halves_loop1]
    simp [core.slice.iter.IteratorChunksExact.next]
  | cons p ps ih =>
    rw [checksum.sum_le_halves_loop1]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hp : p.val.length = 2 := h2 p (by simp)
    step with byte_in_step p 0#usize (by simp [hp]) as ⟨b0, hb0⟩
    step with byte_in_step p 1#usize (by simp [hp]) as ⟨b1, hb1⟩
    subst hb0 hb1
    simp only [bind_ok, lift]
    have hw : (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]])).val =
        leSum p.val := by
      rw [u16_from_le_bytes]
      obtain ⟨a, b, hab⟩ : ∃ a b, p.val = [a, b] := by
        match p.val, hp with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      simp only [Array.make, hab, List.getElem_cons_zero, List.getElem_cons_succ, leSum, Array.from_val, leNat]
      ring
    have hwlt : leSum p.val ≤ 65535 := by
      rw [← hw]; scalar_tac
    have hf := core.convert.num.FromU64U16.from_val_eq
      (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]]))
    simp only [List.length_cons] at hb
    step as ⟨s1, hs1⟩
    apply WP.spec_mono (ih s1 (fun x hx => h2 x (by simp [hx])) (by rw [hs1, hf, hw]; omega))
    intro s hs
    rw [hs, hs1, hf, hw]
    simp only [List.map_cons, List.sum_cons]
    ring


theorem wrap_sub (S L H : Nat) (hS : S = L + 4294967296 * H) (hL : L < 18446744073709551616) :
    (S % 18446744073709551616 + (18446744073709551616 - H * 4294967296 % 18446744073709551616)) %
      18446744073709551616 = L := by
  have ha := Nat.div_add_mod (H * 4294967296) 18446744073709551616
  have hr := Nat.mod_lt (H * 4294967296) (show 0 < 18446744073709551616 by norm_num)
  generalize H * 4294967296 % 18446744073709551616 = r at ha hr
  generalize H * 4294967296 / 18446744073709551616 = q at ha
  have hS' : S = L + r + 18446744073709551616 * q := by omega
  subst hS'
  rw [show L + r + 18446744073709551616 * q = (L + r) + q * 18446744073709551616 by ring,
    Nat.add_mul_mod_self_right]
  by_cases hc : L + r < 18446744073709551616
  · rw [Nat.mod_eq_of_lt hc,
      show L + r + (18446744073709551616 - r) = L + 1 * 18446744073709551616 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL]
  · rw [Nat.mod_eq_sub_mod (by omega : 18446744073709551616 ≤ L + r),
      Nat.mod_eq_of_lt (by omega : L + r - 18446744073709551616 < 18446744073709551616),
      show L + r - 18446744073709551616 + (18446744073709551616 - r) = L by omega,
      Nat.mod_eq_of_lt hL]

theorem flatten_length (cs : List (Slice U8)) (n : Nat) (h : ∀ x ∈ cs, x.val.length = n) :
    (cs.map Slice.val).flatten.length = cs.length * n := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [h c (by simp), ih (fun x hx => h x (by simp [hx]))]
    ring

/-- `sum_le` adds the little-endian 16-bit words of up to 2^30 bytes,
an odd last byte left out, into a number that folds as their sum does. -/
theorem sum_le_halves_spec (bytes : Slice U8) (h : bytes.val.length ≤ 1073741824) :
    checksum.sum_le_halves bytes ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ∧
        s.val < 2305843009213693952 ⦄ := by
  unfold checksum.sum_le_halves
  obtain ⟨words, hw, hflat, h8, hrem⟩ := ok_of_spec (chunks_exact_spec bytes 8#usize (by simp))
  rcases words with ⟨cs, rem⟩
  simp only at hflat h8 hrem
  rw [hw, bind_ok]
  have hlen := flatten_length cs 8 (by simpa using h8)
  have hlen2 : (cs.map Slice.val).flatten.length + rem.val.length = bytes.val.length := by
    rw [← List.length_append, hflat]
  have hn : cs.length ≤ 134217728 := by omega
  -- the sums over the words
  have hlt : ∀ c ∈ cs, leNat c.val < 18446744073709551616 :=
    fun c hc => leNat_eight_lt c.val (by simpa using h8 c hc)
  have hS := sum_div_mod (fun c : Slice U8 => leNat c.val) 4294967296 cs
  have hL := sum_le_of_lt (fun c : Slice U8 => leNat c.val % 4294967296) 4294967296 cs
    (fun c _ => Nat.mod_lt _ (by norm_num))
  have hH := sum_le_of_lt (fun c : Slice U8 => leNat c.val / 4294967296) 4294967296 cs
    (fun c hc => by have := hlt c hc; omega)
  step with sum_le_loop0_spec cs rem 0#u64 0#u64 (fun x hx => by simpa using h8 x hx)
    (by simp; omega) as ⟨w1, full, high, hr, hfull, hhigh⟩
  rw [hS] at hfull
  -- the facts about the folded sum, before the sums are named
  have hfold : foldCarries (cs.map fun c => leNat c.val).sum =
      foldCarries ((cs.map Slice.val).flatten |> leSum) := by
    rw [leSum_flatten _ (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; rw [h8 c hc]; rfl), List.map_map]
    exact foldCarries_sum_congr _ _ cs (fun c hc => leNat_eight c.val (by simpa using h8 c hc))
  rw [hS] at hfold
  generalize (cs.map fun c => leNat c.val % 4294967296).sum = L at hS hL hfull hfold
  generalize (cs.map fun c => leNat c.val / 4294967296).sum = H at hS hH hfull hhigh hfold
  have hu : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  step as ⟨i, hi, _⟩
  simp only [lift, bind_ok]
  have hi1 : (core.num.U64.wrapping_sub full i).val = L := by
    have hsz : U64.size = 18446744073709551616 := by scalar_tac
    rw [core.num.U64.wrapping_sub_val_eq, hu, hfull, hi, hhigh, hsz, Nat.shiftLeft_eq]
    simp only [Nat.zero_add, Nat.reducePow]
    exact wrap_sub _ L H rfl (by omega)
  step as ⟨sum, hsum⟩
  simp only [core.slice.iter.ChunksExact.getRemainder, bind_ok, hr]
  obtain ⟨pw, hpw, hpflat, hp2, hprem⟩ := ok_of_spec (chunks_exact_spec rem 2#usize (by simp))
  rcases pw with ⟨ps, r2⟩
  simp only at hpflat hp2 hprem
  rw [hpw, bind_ok]
  have hplen := flatten_length ps 2 (by simpa using hp2)
  have hplen2 : (ps.map Slice.val).flatten.length + r2.val.length = rem.val.length := by
    rw [← List.length_append, hpflat]
  have hpn : ps.length ≤ 3 := by simp at hrem; omega
  rw [hi1] at hsum
  apply WP.spec_mono (sum_le_loop1_spec ps r2 sum (fun x hx => by simpa using hp2 x hx)
    (by omega))
  intro s hs
  have hP := sum_le_of_lt (fun p : Slice U8 => leSum p.val) 65536 ps (fun p hp => by
    obtain ⟨a, b, hab⟩ : ∃ a b, p.val = [a, b] := by
      match p.val, (by simpa using hp2 p hp : p.val.length = 2) with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hab]; simp only [leSum]; scalar_tac)
  refine ⟨?_, by omega⟩
  have heven : ∀ x ∈ ps.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := hp2 c hc
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  have heven8 : ∀ x ∈ cs.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := h8 c hc
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  have hsplit : evenPart bytes.val = (cs.map Slice.val).flatten ++ (ps.map Slice.val).flatten := by
    rw [← hflat, ← hpflat, evenPart_append _ _ (flatten_even _ heven8),
      evenPart_append _ _ (flatten_even _ heven), evenPart_short _ (by simpa using hprem),
      List.append_nil]
  rw [hsplit, leSum_append _ _ (flatten_even _ heven8), leSum_flatten _ heven, List.map_map,
    hs, hsum, hhigh, Nat.zero_add]
  have hcomp : (ps.map (leSum ∘ Slice.val)).sum = (ps.map fun p => leSum p.val).sum := rfl
  rw [hcomp]
  generalize (ps.map fun p => leSum p.val).sum = P
  rw [show L + H + P = (L + P) + H by ring, ← foldCarries_carry32,
    show L + P + H * 4294967296 = (L + 4294967296 * H) + P by ring]
  exact foldCarries_add_congr hfold rfl


/-! ## Words four bytes at a time (aarch64) -/

theorem u32_from_le_bytes (a : Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = leNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U32.from_le_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromLEBytes_toNat, leBits_map]

/-- `le_quad` reads four bytes as one little-endian number. -/
theorem le_quad_spec (quad : Slice U8) (h : quad.val.length = 4) :
    checksum.le_quad quad ⦃ x => x.val = leNat quad.val ⦄ := by
  unfold checksum.le_quad
  step as ⟨r, hr⟩
  rcases r with a | e
  · simp only [lift, bind_ok, WP.spec_ok]
    rw [core.convert.num.FromU64U32.from_val_eq, u32_from_le_bytes, hr.1]
  · exfalso
    apply hr
    scalar_tac

/-- Four bytes read as one little-endian number fold as their two
little-endian 16-bit words do. -/
theorem leNat_four (l : Bytes) (h : l.length = 4) :
    foldCarries (leNat l) = foldCarries (leSum l) := by
  match l, h with
  | [b0, b1, b2, b3], _ =>
    simp only [leNat, leSum]
    exact foldCarries_congr (by omega) (by omega)


theorem sum_le_widened_loop1_spec (ps : List (Slice U8)) (rem : Slice U8) (sum : U64)
    (h2 : ∀ x ∈ ps, x.val.length = 2)
    (hb : sum.val + ps.length * 65535 < 18446744073709551616) :
    checksum.sum_le_widened_loop1 { chunks := ps, remainder := rem } sum ⦃ s =>
      s.val = sum.val + (ps.map fun p => leSum p.val).sum ⦄ := by
  induction ps generalizing sum with
  | nil =>
    rw [checksum.sum_le_widened_loop1]
    simp [core.slice.iter.IteratorChunksExact.next]
  | cons p ps ih =>
    rw [checksum.sum_le_widened_loop1]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hp : p.val.length = 2 := h2 p (by simp)
    step with byte_in_step p 0#usize (by simp [hp]) as ⟨b0, hb0⟩
    step with byte_in_step p 1#usize (by simp [hp]) as ⟨b1, hb1⟩
    subst hb0 hb1
    simp only [bind_ok, lift]
    have hw : (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]])).val =
        leSum p.val := by
      rw [u16_from_le_bytes]
      obtain ⟨a, b, hab⟩ : ∃ a b, p.val = [a, b] := by
        match p.val, hp with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      simp only [Array.make, hab, List.getElem_cons_zero, List.getElem_cons_succ, leSum, Array.from_val, leNat]
      ring
    have hwlt : leSum p.val ≤ 65535 := by
      rw [← hw]; scalar_tac
    have hf := core.convert.num.FromU64U16.from_val_eq
      (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]]))
    simp only [List.length_cons] at hb
    step as ⟨s1, hs1⟩
    apply WP.spec_mono (ih s1 (fun x hx => h2 x (by simp [hx])) (by rw [hs1, hf, hw]; omega))
    intro s hs
    rw [hs, hs1, hf, hw]
    simp only [List.map_cons, List.sum_cons]
    ring



theorem leNat_four_lt (l : Bytes) (h : l.length = 4) : leNat l < 4294967296 := by
  match l, h with
  | [b0, b1, b2, b3], _ =>
    simp only [leNat]
    have := b0.hBounds; have := b1.hBounds; have := b2.hBounds; have := b3.hBounds
    scalar_tac

/-- `sum_le_widened`'s word loop: each four bytes added as one number. -/
theorem sum_le_widened_loop0_spec (qs : List (Slice U8)) (rem : Slice U8) (sum : U64)
    (h4 : ∀ x ∈ qs, x.val.length = 4)
    (hb : sum.val + qs.length * 4294967295 < 18446744073709551616) :
    checksum.sum_le_widened_loop0 { chunks := qs, remainder := rem } sum ⦃ p =>
      p.1.remainder = rem ∧ p.2.val = sum.val + (qs.map fun q => leNat q.val).sum ⦄ := by
  induction qs generalizing sum with
  | nil =>
    rw [checksum.sum_le_widened_loop0]
    simp [core.slice.iter.IteratorChunksExact.next]
  | cons q qs ih =>
    rw [checksum.sum_le_widened_loop0]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hq : q.val.length = 4 := h4 q (by simp)
    have hv := leNat_four_lt q.val hq
    step with le_quad_spec q hq as ⟨v, hv1⟩
    simp only [lift, bind_ok]
    have hu : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
    simp only [List.length_cons] at hb
    have hw : (core.num.U64.wrapping_add sum v).val = sum.val + leNat q.val := by
      rw [core.num.U64.wrapping_add_val_eq, hu, hv1, Nat.mod_eq_of_lt (by omega)]
    apply WP.spec_mono (ih (core.num.U64.wrapping_add sum v) (fun x hx => h4 x (by simp [hx]))
      (by rw [hw]; omega))
    rintro ⟨w, s⟩ ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, hw]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- `sum_le_widened` adds the little-endian 16-bit words of up to 2^30
bytes, an odd last byte left out, into a number that folds as their sum
does. -/
theorem sum_le_widened_spec (bytes : Slice U8) (h : bytes.val.length ≤ 1073741824) :
    checksum.sum_le_widened bytes ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ∧
        s.val < 2305843009213693952 ⦄ := by
  unfold checksum.sum_le_widened
  obtain ⟨quads, hw, hflat, h4, hrem⟩ := ok_of_spec (chunks_exact_spec bytes 4#usize (by simp))
  rcases quads with ⟨qs, rem⟩
  simp only at hflat h4 hrem
  rw [hw, bind_ok]
  have hlen := flatten_length qs 4 (by simpa using h4)
  have hlen2 : (qs.map Slice.val).flatten.length + rem.val.length = bytes.val.length := by
    rw [← List.length_append, hflat]
  have hn : qs.length ≤ 268435456 := by omega
  have hQ := sum_le_of_lt (fun q : Slice U8 => leNat q.val) 4294967296 qs
    (fun q hq => leNat_four_lt q.val (by simpa using h4 q hq))
  have hfold : foldCarries (qs.map fun q => leNat q.val).sum =
      foldCarries (leSum (qs.map Slice.val).flatten) := by
    have heven4 : ∀ x ∈ qs.map Slice.val, x.length % 2 = 0 := fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have := h4 c hc
      simp only [UScalar.ofNatCore_val_eq] at this
      omega
    rw [leSum_flatten _ heven4, List.map_map]
    exact foldCarries_sum_congr _ _ qs (fun q hq => leNat_four q.val (by simpa using h4 q hq))
  step with sum_le_widened_loop0_spec qs rem 0#u64 (fun x hx => by simpa using h4 x hx)
    (by simp; omega) as ⟨w1, sum, hr, hsum⟩
  simp only [core.slice.iter.ChunksExact.getRemainder, bind_ok, hr]
  obtain ⟨pw, hpw, hpflat, hp2, hprem⟩ := ok_of_spec (chunks_exact_spec rem 2#usize (by simp))
  rcases pw with ⟨ps, r2⟩
  simp only at hpflat hp2 hprem
  rw [hpw, bind_ok]
  have hplen := flatten_length ps 2 (by simpa using hp2)
  have hplen2 : (ps.map Slice.val).flatten.length + r2.val.length = rem.val.length := by
    rw [← List.length_append, hpflat]
  have hpn : ps.length ≤ 1 := by simp at hrem; omega
  generalize hS : (qs.map fun q => leNat q.val).sum = S at hQ hfold hsum
  simp only [Nat.zero_add] at hsum
  apply WP.spec_mono (sum_le_widened_loop1_spec ps r2 sum (fun x hx => by simpa using hp2 x hx)
    (by omega))
  intro s hs
  have hP := sum_le_of_lt (fun p : Slice U8 => leSum p.val) 65536 ps (fun p hp => by
    obtain ⟨a, b, hab⟩ : ∃ a b, p.val = [a, b] := by
      match p.val, (by simpa using hp2 p hp : p.val.length = 2) with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hab]; simp only [leSum]; scalar_tac)
  refine ⟨?_, by omega⟩
  have heven : ∀ x ∈ ps.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := hp2 c hc
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  have heven4 : ∀ x ∈ qs.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := h4 c hc
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  have hsplit : evenPart bytes.val = (qs.map Slice.val).flatten ++ (ps.map Slice.val).flatten := by
    rw [← hflat, ← hpflat, evenPart_append _ _ (flatten_even _ heven4),
      evenPart_append _ _ (flatten_even _ heven), evenPart_short _ (by simpa using hprem),
      List.append_nil]
  rw [hsplit, leSum_append _ _ (flatten_even _ heven4), leSum_flatten _ heven, List.map_map,
    hs, hsum]
  have hcomp : (ps.map (leSum ∘ Slice.val)).sum = (ps.map fun p => leSum p.val).sum := rfl
  rw [hcomp]
  exact foldCarries_add_congr hfold rfl

/-- `sum_le` takes the loop of the architecture it is compiled for, and
both loops meet the same specification: `sum_le_halves_spec` and
`sum_le_widened_spec`. -/
theorem sum_le_spec (bytes : Slice U8) (h : bytes.val.length ≤ 1073741824) :
    checksum.sum_le bytes ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ∧
        s.val < 2305843009213693952 ⦄ := by
  unfold checksum.sum_le
  exact sum_le_halves_spec bytes h

/-! ## Any number of bytes -/

/-- `total_le`'s loop over whole blocks: each block's folded sum added to
the total. -/
theorem total_blocks_loop_spec (bs : List (Slice U8)) (rem : Slice U8) (total : U64)
    (hb : ∀ x ∈ bs, x.val.length = 1073741824)
    (hlt : total.val + bs.length * 65535 < 18446744073709551616) :
    checksum.total_blocks_loop { chunks := bs, remainder := rem } total ⦃ t =>
      foldCarries t.val = foldCarries (total.val + (bs.map fun b => leSum b.val).sum) ∧
        t.val ≤ total.val + bs.length * 65535 ⦄ := by
  induction bs generalizing total with
  | nil =>
    rw [checksum.total_blocks_loop]
    simp [core.slice.iter.IteratorChunksExact.next]
  | cons b bs ih =>
    rw [checksum.total_blocks_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hl : b.val.length = 1073741824 := hb b (by simp)
    step with sum_le_spec b (by omega) as ⟨s, hs, _⟩
    step with fold_to_16_spec as ⟨f, hf⟩
    simp only [lift, bind_ok]
    have hc := core.convert.num.FromU64U16.from_val_eq f
    have hflt : f.val ≤ 65535 := by scalar_tac
    simp only [List.length_cons] at hlt
    step as ⟨t1, ht1⟩
    apply WP.spec_mono (ih t1 (fun x hx => hb x (by simp [hx])) (by rw [ht1, hc]; omega))
    rintro t ⟨h1, h2⟩
    refine ⟨?_, by rw [ht1, hc] at h2; simp only [List.length_cons]; omega⟩
    rw [h1, ht1, hc, hf, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    refine foldCarries_add_congr (foldCarries_add_congr rfl ?_) rfl
    rw [foldCarries_of_lt (foldCarries_lt _), hs, evenPart_even _ (by omega)]

/-- `total_blocks` adds the little-endian 16-bit words of any number of bytes,
an odd last byte left out, into a number below 2^62 that folds as their
sum does. -/
theorem total_blocks_spec (bytes : Slice U8) :
    checksum.total_blocks bytes ⦃ t =>
      foldCarries t.val = foldCarries (leSum (evenPart bytes.val)) ∧
        t.val < 4611686018427387904 ⦄ := by
  unfold checksum.total_blocks
  have hblock : checksum.BLOCK_BYTES.val = 1073741824 := by
    unfold checksum.BLOCK_BYTES; rfl
  obtain ⟨blocks, hw, hflat, hb, hrem⟩ := ok_of_spec
    (chunks_exact_spec bytes checksum.BLOCK_BYTES (by rw [hblock]; norm_num))
  rcases blocks with ⟨bs, rem⟩
  simp only at hflat hb hrem
  rw [hblock] at hb hrem
  rw [hw, bind_ok]
  simp only [core.slice.iter.ChunksExact.getRemainder, bind_ok]
  have hlen := flatten_length bs 1073741824 hb
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have hmax2 : Usize.max < 18446744073709551616 := by
    rw [Usize.max_def]
    cases System.Platform.numBits_eq <;> simp [Usize.numBits, *]
  have hlen2 : (bs.map Slice.val).flatten.length + rem.val.length = bytes.val.length := by
    rw [← List.length_append, hflat]
  have hn : bs.length < 17179869184 := by omega
  step with sum_le_spec rem (by omega) as ⟨s, hs, hslt⟩
  apply WP.spec_mono (total_blocks_loop_spec bs rem s hb (by omega))
  rintro t ⟨h1, h2⟩
  refine ⟨?_, by omega⟩
  have heven : ∀ x ∈ bs.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; rw [hb c hc]
  rw [h1, ← hflat, evenPart_append _ _ (flatten_even _ heven),
    leSum_append _ _ (flatten_even _ heven), leSum_flatten _ heven, List.map_map,
    Nat.add_comm (List.map (leSum ∘ Slice.val) bs).sum]
  exact foldCarries_add_congr hs rfl

/-- A carry out of the low 64 bits weighs one too. -/
theorem foldCarries_carry64 (a x : Nat) :
    foldCarries (a + x * 18446744073709551616) = foldCarries (a + x) := by
  rw [show x * 18446744073709551616 = (x * 4294967296) * 4294967296 by ring,
    foldCarries_carry32, foldCarries_carry32]

/-- `add_wide` is one's-complement addition of 64-bit words: the sum with
its carry added back, which folds to what the plain sum folds to. -/
theorem add_wide_spec (a w : U64) :
    checksum.add_wide a w ⦃ r => foldCarries r.val = foldCarries (a.val + w.val) ⦄ := by
  unfold checksum.add_wide
  step
  have hm : UScalar.max UScalarTy.U64 = 18446744073709551615 := by scalar_tac
  have hs : U64.size = 18446744073709551616 := by scalar_tac
  split_ifs at total_post with hc
  · obtain ⟨ht, rfl⟩ := total_post
    simp only [↓reduceIte]
    step*
    rw [r_post, show a.val + w.val = (total.val + 1) + (1 : Nat) * 18446744073709551616 - 1 by
      omega]
    rw [show (total.val + 1) + (1 : Nat) * 18446744073709551616 - 1 =
      total.val + 1 * 18446744073709551616 by omega, foldCarries_carry64]
  · obtain ⟨ht, rfl⟩ := total_post
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    rw [ht]

/-! ## Short runs -/

/-- The bytes up to `a + n` are those up to `a` and the `n` after them. -/
theorem leSum_take_add (l : Bytes) (a n : Nat) (ha : a % 2 = 0) (hn : n % 2 = 0)
    (h : a + n ≤ l.length) :
    leSum (l.take (a + n)) = leSum (l.take a) + leSum ((l.drop a).take n) := by
  rw [List.take_add, leSum_append _ _ (by simp; omega)]

/-- `le_word_at` reads the eight bytes from `at` as one little-endian number. -/
theorem le_word_at_spec (span : Slice U8) (pos : Usize) (h : pos.val + 8 ≤ span.val.length) :
    checksum.le_word_at span pos ⦃ x => x.val = leNat ((span.val.drop pos.val).take 8) ⦄ := by
  unfold checksum.le_word_at
  obtain ⟨o, ho, hpost⟩ := ok_of_spec (span_at_spec span pos 8#usize)
  rw [ho, bind_ok]
  have h8 : (8#usize : Usize).val = 8 := by simp
  rcases o with _ | word
  · simp only at hpost
    rw [h8] at hpost
    omega
  · simp only at hpost ⊢
    obtain ⟨_, hword⟩ := hpost
    rw [h8] at hword
    have hwl : word.val.length = 8 := by rw [hword]; simp; omega
    apply WP.spec_mono (le_word_spec word hwl)
    intro x hx
    rw [hx, hword]

/-- A carry as the number it adds. -/
def carryNat (c : Bool) : Nat := if c then 1 else 0

/-- `add_carry` is one step of a chain of adds with carry: the sum and the
carry out weigh what the two words and the carry in do. A carry out comes
with a sum below all ones, so a step whose carry is set never starts from
all ones, and the carry added back at the end never wraps. -/
theorem add_carry_spec (a w : U64) (c : Bool)
    (hc : c = true → a.val < 18446744073709551615) :
    checksum.add_carry a w c ⦃ p =>
      (p.2 = true → p.1.val < 18446744073709551615) ∧
        p.1.val + carryNat p.2 * 18446744073709551616 = a.val + carryNat c + w.val ⦄ := by
  unfold checksum.add_carry
  have hm : UScalar.max UScalarTy.U64 = 18446744073709551615 := by scalar_tac
  have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  have ha : a.val ≤ 18446744073709551615 := by scalar_tac
  have hw : w.val ≤ 18446744073709551615 := by scalar_tac
  have hs2 : U64.size = 18446744073709551616 := by scalar_tac
  have h0 : (0#u64 : U64).val = 0 := by simp
  have h1 : (1#u64 : U64).val = 1 := by simp
  step
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    step
    split_ifs at first_post total_post <;>
      (obtain ⟨e1, rfl⟩ := first_post; obtain ⟨e2, rfl⟩ := total_post) <;>
      simp only [carryNat, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true] <;>
      scalar_tac
  · simp only [↓reduceIte, bind_ok]
    step
    split_ifs at first_post total_post <;>
      (obtain ⟨e1, rfl⟩ := first_post; obtain ⟨e2, rfl⟩ := total_post) <;>
      simp only [carryNat, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true] <;>
      scalar_tac

/-- `with_carry` adds the carry back; with a carry the sum is below all
ones, so it does not wrap. -/
theorem with_carry_spec (s : U64) (c : Bool)
    (hc : c = true → s.val < 18446744073709551615) :
    checksum.with_carry s c ⦃ r => r.val = s.val + carryNat c ⦄ := by
  unfold checksum.with_carry
  have hsz : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  have hv : s.val < 18446744073709551616 := by scalar_tac
  have h0 : (0#u64 : U64).val = 0 := by simp
  have h1 : (1#u64 : U64).val = 1 := by simp
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok, carryNat]
    rw [core.num.U64.wrapping_add_val_eq, h0, hsz, Nat.mod_eq_of_lt (by omega)]
  · simp only [↓reduceIte, bind_ok, WP.spec_ok, carryNat]
    have h := hc rfl
    rw [core.num.U64.wrapping_add_val_eq, h1, hsz, Nat.mod_eq_of_lt (by omega)]

/-- A carry out of the low 64 bits weighs one, so a step of the chain folds
as its sum and carry do. -/
theorem chain_fold {s c s' c' w : Nat} (h : s' + c' * 18446744073709551616 = s + c + w) :
    foldCarries (s' + c') = foldCarries ((s + c) + w) := by
  rw [← foldCarries_carry64, h]

/-- One more word of a chain: a sum and carry that fold as `acc` and the
bytes of `span` before `j`, after the word at `j`, fold as `acc` and the
bytes before `j + 8`. -/
theorem chain_word (span : Bytes) (j : Nat) (acc x y v : Nat) (hj : j % 2 = 0)
    (hfit : j + 8 ≤ span.length) (hv : v = leNat ((span.drop j).take 8))
    (hy : foldCarries y = foldCarries (x + v))
    (hx : foldCarries x = foldCarries (acc + leSum (span.take j))) :
    foldCarries y = foldCarries (acc + leSum (span.take (j + 8))) := by
  rw [hy, leSum_take_add _ _ _ hj (by norm_num) hfit, ← Nat.add_assoc]
  exact foldCarries_add_congr hx (by rw [hv]; exact leNat_eight _ (by simp; omega))

/-- `add_words`'s loop: one word at a time into the chain, the carry kept
between words. -/
theorem add_words_loop_spec (span : Slice U8) (count : Usize) (acc : Nat) (total : U64)
    (carry : Bool) (word : Usize) (hc : 8 * count.val ≤ span.val.length)
    (hw : word.val ≤ count.val) (hcarry : carry = true → total.val < 18446744073709551615)
    (hs : foldCarries (total.val + carryNat carry) =
      foldCarries (acc + leSum (span.val.take (8 * word.val)))) :
    checksum.add_words_loop span count total carry word ⦃ p =>
      (p.2 = true → p.1.val < 18446744073709551615) ∧
        foldCarries (p.1.val + carryNat p.2) =
          foldCarries (acc + leSum (span.val.take (8 * count.val))) ⦄ := by
  induction hk : count.val - word.val using Nat.strong_induction_on
    generalizing total carry word with
  | _ k ih =>
    rw [checksum.add_words_loop]
    have hlen : span.val.length ≤ Usize.max := by scalar_tac
    by_cases hlt : word < count
    · simp only [hlt, ↓reduceIte]
      have hlt' : word.val < count.val := by scalar_tac
      step as ⟨i, hi⟩
      step with le_word_at_spec span i (by omega) as ⟨v, hv⟩
      step with add_carry_spec total v carry hcarry as ⟨t1, c1, hc1, heq⟩
      step as ⟨w1, hw1⟩
      apply ih (count.val - w1.val) (by omega) t1 c1 w1 (by omega) hc1 _ rfl
      rw [hw1, show 8 * (word.val + 1) = 8 * word.val + 8 by ring]
      exact chain_word span.val (8 * word.val) acc _ _ v.val (by omega) (by omega)
        (by rw [hv, hi]) (chain_fold heq) hs
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : word.val = count.val := by scalar_tac
      rw [← he]
      exact ⟨hcarry, hs⟩

/-- `add_words` adds the first `count` 8-byte words of `span` to `sum` in
one chain, folding as the sum and those bytes do. -/
theorem add_words_spec (sum : U64) (span : Slice U8) (count : Usize)
    (hc : 8 * count.val ≤ span.val.length) :
    checksum.add_words sum span count ⦃ r =>
      foldCarries r.val = foldCarries (sum.val + leSum (span.val.take (8 * count.val))) ⦄ := by
  unfold checksum.add_words
  step with add_words_loop_spec span count sum.val sum false 0#usize hc (by simp) (by simp)
    (by simp [carryNat, leSum]) as ⟨t, c, hc1, hs1⟩
  apply WP.spec_mono (with_carry_spec t c hc1)
  intro r hr
  rw [hr]
  exact hs1

/-- One block of `sum_short`: when the `n` bytes from `pos` are there, their
`n / 8` words go into the sum and the position moves past them. -/
theorem block_spec (bytes : Slice U8) (sum : U64) (pos n k : Usize) (hn : n.val = 8 * k.val)
    (hpos : pos.val ≤ bytes.val.length) (hpe : pos.val % 2 = 0)
    (hs : foldCarries sum.val = foldCarries (leSum (bytes.val.take pos.val)))
    (o : Option (Slice U8))
    (ho : match o with
      | none => bytes.val.length < pos.val + n.val
      | some p => pos.val + n.val ≤ bytes.val.length ∧
          p.val = (bytes.val.drop pos.val).take n.val) :
    (match o with
      | none => ok (sum, pos)
      | some span => do
        let s ← checksum.add_words sum span k
        let a ← pos + n
        ok (s, a)) ⦃ p =>
      p.2.val ≤ bytes.val.length ∧ p.2.val % 2 = 0 ∧
        foldCarries p.1.val = foldCarries (leSum (bytes.val.take p.2.val)) ∧
        ((p.2.val = pos.val ∧ bytes.val.length < pos.val + n.val) ∨
          p.2.val = pos.val + n.val) ⦄ := by
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  rcases o with _ | span
  · simp only [WP.spec_ok] at ho ⊢
    refine ⟨hpos, hpe, hs, ?_⟩
    simp_all
  · simp only at ho ⊢
    obtain ⟨hfit, hspan⟩ := ho
    have hsl : span.val.length = n.val := by rw [hspan]; simp; omega
    step with add_words_spec sum span k (by omega) as ⟨s, hs1⟩
    step as ⟨a, ha⟩
    refine ⟨by omega, by omega, ?_, Or.inr ha⟩
    rw [ha, hs1, leSum_take_add _ _ _ hpe (by omega) hfit, ← hspan, ← hn,
      List.take_of_length_le (by omega)]
    exact foldCarries_add_congr hs rfl

/-- `le_pair` reads two bytes as one little-endian number. -/
theorem le_pair_spec (pair : Slice U8) (h : pair.val.length = 2) :
    checksum.le_pair pair ⦃ x => x.val = leSum pair.val ∧ x.val < 65536 ⦄ := by
  unfold checksum.le_pair
  step with byte_in_step pair 0#usize (by simp [h]) as ⟨b0, hb0⟩
  step with byte_in_step pair 1#usize (by simp [h]) as ⟨b1, hb1⟩
  subst hb0 hb1
  simp only [lift, bind_ok, WP.spec_ok]
  rw [core.convert.num.FromU64U16.from_val_eq]
  have hw : (core.num.U16.from_le_bytes (Array.make 2#usize [pair.val[0], pair.val[1]])).val =
      leSum pair.val := by
    rw [u16_from_le_bytes]
    obtain ⟨a, b, hab⟩ : ∃ a b, pair.val = [a, b] := by
      match pair.val, h with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    simp only [Array.make, hab, List.getElem_cons_zero, List.getElem_cons_succ, leSum,
      Array.from_val, leNat]
    ring
  refine ⟨hw, ?_⟩
  scalar_tac

/-- `sum_tail` adds to `sum`, which folds as the bytes before `pos`, the
little-endian 16-bit words of the fewer than 8 bytes from `pos`, an odd
last byte left out: 4 and then 2 bytes. -/
theorem sum_tail_spec (bytes : Slice U8) (s4 : U64) (a4 : Usize)
    (ha4 : a4.val ≤ bytes.val.length) (ha4e : a4.val % 2 = 0)
    (hs4 : foldCarries s4.val = foldCarries (leSum (bytes.val.take a4.val)))
    (h8 : bytes.val.length < a4.val + 8) :
    checksum.sum_tail bytes s4 a4 ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ⦄ := by
  unfold checksum.sum_tail
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  have h4 : (4#usize : Usize).val = 4 := by simp
  have h2 : (2#usize : Usize).val = 2 := by simp
  obtain ⟨o4, ho4, hpost4⟩ := ok_of_spec (span_at_spec bytes a4 4#usize)
  rw [ho4, bind_ok]
  rcases o4 with _ | quad
  · simp only at hpost4
    rw [h4] at hpost4
    simp only
    obtain ⟨o5, ho5, hpost5⟩ := ok_of_spec (span_at_spec bytes a4 2#usize)
    rw [ho5, bind_ok]
    rcases o5 with _ | pair
    · simp only [WP.spec_ok] at hpost5 ⊢
      rw [h2] at hpost5
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val by omega]
      exact hs4
    · simp only at hpost5 ⊢
      obtain ⟨hfit, hpair⟩ := hpost5
      rw [h2] at hfit hpair
      have hpl : pair.val.length = 2 := by rw [hpair]; simp; omega
      step with le_pair_spec pair hpl as ⟨x, hx, _⟩
      apply WP.spec_mono (add_wide_spec s4 x)
      intro r hr
      rw [hr, hx]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val + 2 by omega,
        leSum_take_add _ _ _ ha4e (by norm_num) hfit, ← hpair]
      exact foldCarries_add_congr hs4 rfl
  · simp only at hpost4
    obtain ⟨hfit4, hquad⟩ := hpost4
    rw [h4] at hfit4 hquad
    have hql : quad.val.length = 4 := by rw [hquad]; simp; omega
    simp only
    step with le_quad_spec quad hql as ⟨q, hq⟩
    step as ⟨i, hi⟩
    have hqlt : q.val < 4294967296 := by rw [hq]; exact leNat_four_lt _ hql
    have hquad4 : foldCarries (leSum (bytes.val.take (a4.val + 4))) =
        foldCarries (leSum (bytes.val.take a4.val) + q.val) := by
      rw [leSum_take_add _ _ _ ha4e (by norm_num) hfit4, ← hquad, hq]
      exact foldCarries_add_congr rfl (leNat_four _ hql).symm
    obtain ⟨o5, ho5, hpost5⟩ := ok_of_spec (span_at_spec bytes i 2#usize)
    rw [ho5, bind_ok]
    rcases o5 with _ | pair
    · simp only [bind_ok] at hpost5 ⊢
      rw [h2] at hpost5
      apply WP.spec_mono (add_wide_spec s4 q)
      intro r hr
      rw [hr]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val + 4 by omega, hquad4]
      exact foldCarries_add_congr hs4 rfl
    · simp only at hpost5 ⊢
      obtain ⟨hfit, hpair⟩ := hpost5
      rw [h2] at hfit hpair
      have hpl : pair.val.length = 2 := by rw [hpair]; simp; omega
      step with le_pair_spec pair hpl as ⟨x, hx, hxlt⟩
      step as ⟨t, ht⟩
      apply WP.spec_mono (add_wide_spec s4 t)
      intro r hr
      rw [hr, ht, hx]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = i.val + 2 by omega,
        leSum_take_add _ _ _ (by omega) (by norm_num) hfit, ← hpair, hi]
      calc foldCarries (s4.val + (q.val + leSum pair.val))
          = foldCarries ((s4.val + q.val) + leSum pair.val) := by rw [Nat.add_assoc]
        _ = foldCarries ((leSum (bytes.val.take a4.val) + q.val) + leSum pair.val) :=
          foldCarries_add_congr (foldCarries_add_congr hs4 rfl) rfl
        _ = foldCarries (leSum (bytes.val.take (a4.val + 4)) + leSum pair.val) :=
          foldCarries_add_congr hquad4.symm rfl

/-- `sum_rest` adds to `sum`, which folds as the bytes before `pos`, the
little-endian 16-bit words of the fewer than 64 bytes from `pos`, an odd
last byte left out: blocks of 32, 16 and 8 bytes, each one chain of adds
with carry, then 4 and 2 bytes. -/
theorem sum_rest_spec (bytes : Slice U8) (s1 : U64) (a1 : Usize)
    (ha1 : a1.val ≤ bytes.val.length) (ha1e : a1.val % 2 = 0)
    (hs1 : foldCarries s1.val = foldCarries (leSum (bytes.val.take a1.val)))
    (hrest : bytes.val.length < a1.val + 64) :
    checksum.sum_rest bytes s1 a1 ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ⦄ := by
  unfold checksum.sum_rest
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨o1, ho1, hpost1⟩ := ok_of_spec (span_at_spec bytes a1 32#usize)
  rw [ho1, bind_ok]
  step with block_spec bytes s1 a1 32#usize 4#usize (by simp) ha1 ha1e hs1 o1 hpost1
    as ⟨s2, a2, ha2, ha2e, hs2, hb2⟩
  obtain ⟨o2, ho2, hpost2⟩ := ok_of_spec (span_at_spec bytes a2 16#usize)
  rw [ho2, bind_ok]
  step with block_spec bytes s2 a2 16#usize 2#usize (by simp) ha2 ha2e hs2 o2 hpost2
    as ⟨s3, a3, ha3, ha3e, hs3, hb3⟩
  obtain ⟨o3, ho3, hpost3⟩ := ok_of_spec (span_at_spec bytes a3 8#usize)
  rw [ho3, bind_ok]
  step with block_spec bytes s3 a3 8#usize 1#usize (by simp) ha3 ha3e hs3 o3 hpost3
    as ⟨s4, a4, ha4, ha4e, hs4, hb4⟩
  have h8 : bytes.val.length < a4.val + 8 := by omega
  exact sum_tail_spec bytes s4 a4 ha4 ha4e hs4 h8

/-- `sum_short` adds the little-endian 16-bit words of a run shorter than
128 bytes, an odd last byte left out, into a number that folds as their sum
does: 64 bytes in one chain of adds with carry when they are there, then
fewer than 8 by `sum_tail` and more by `sum_rest`; or else 40 and a run of
exactly 40 done there, then the rest by `sum_rest`. -/
theorem sum_short_spec (bytes : Slice U8) (hshort : bytes.val.length < 128) :
    checksum.sum_short bytes ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ⦄ := by
  unfold checksum.sum_short
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  have h64 : (64#usize : Usize).val = 64 := by simp
  obtain ⟨o64, ho64, hpost64⟩ := ok_of_spec (span_at_spec bytes 0#usize 64#usize)
  rw [ho64, bind_ok]
  rcases o64 with _ | span64
  · simp only at hpost64
    rw [h64] at hpost64
    simp only
    obtain ⟨o, ho, hpost⟩ := ok_of_spec (span_at_spec bytes 0#usize 40#usize)
    rw [ho, bind_ok]
    have h40 : (40#usize : Usize).val = 40 := by simp
    have h0 : (0#usize : Usize).val = 0 := by simp
    rcases o with _ | span
    · simp only at hpost
      rw [h40, h0] at hpost
      exact sum_rest_spec bytes 0#u64 0#usize (by simp) (by simp) (by simp [leSum]) (by simp; omega)
    · simp only at hpost ⊢
      obtain ⟨hfit, hspan⟩ := hpost
      rw [h40, h0] at hfit hspan
      have hsl : span.val.length = 40 := by rw [hspan]; simp; omega
      step with add_words_spec 0#u64 span 5#usize (by simp [hsl]) as ⟨s, hs⟩
      have hs40 : foldCarries s.val = foldCarries (leSum (bytes.val.take 40)) := by
        rw [hs, Nat.zero_add, show 8 * 5 = 40 by rfl, List.take_of_length_le (by omega), hspan,
          List.drop_zero]
      by_cases he : Slice.len bytes = 40#usize
      · simp only [he, ↓reduceIte, WP.spec_ok]
        have hl : bytes.val.length = 40 := by
          have := congrArg (fun x : Usize => x.val) he
          simpa using this
        rw [evenPart_even _ (by omega), hs40, List.take_of_length_le (by omega)]
      · simp only [he, ↓reduceIte]
        have hl : bytes.val.length ≠ 40 := by
          intro hl
          apply he
          scalar_tac
        exact sum_rest_spec bytes s 40#usize (by simp; omega) (by simp)
          (by rw [h40]; exact hs40) (by simp; omega)
  · simp only at hpost64 ⊢
    obtain ⟨hfit, hspan⟩ := hpost64
    rw [h64] at hfit hspan
    have hsl : span64.val.length = 64 := by rw [hspan]; simp; omega
    step with add_words_spec 0#u64 span64 8#usize (by simp [hsl]) as ⟨s, hs⟩
    have hs64 : foldCarries s.val = foldCarries (leSum (bytes.val.take (64#usize : Usize).val)) := by
      rw [h64, hs, Nat.zero_add, show 8 * 8 = 64 by rfl, List.take_of_length_le (by omega), hspan]
      simp
    by_cases ht : Slice.len bytes < 72#usize
    · simp only [ht, ↓reduceIte]
      exact sum_tail_spec bytes s 64#usize (by simp; omega) (by simp) hs64
        (by simp; scalar_tac)
    · simp only [ht, ↓reduceIte]
      exact sum_rest_spec bytes s 64#usize (by simp; omega) (by simp) hs64 (by simp; omega)

/-- A way `total_le` may sum `bytes`: in blocks always, and by `sum_short`
when they are below `SHORT_BYTES`. -/
def RunFits (bytes : Slice U8) : checksum.Run → Prop
  | .Short => bytes.val.length < 128
  | .Blocks => True

/-- A way that fits a run fits every run no longer. -/
theorem RunFits.of_le {a b : Slice U8} (hab : a.val.length ≤ b.val.length) :
    ∀ {how : checksum.Run}, RunFits b how → RunFits a how
  | .Short, h => by simp only [RunFits] at h ⊢; omega
  | .Blocks, _ => trivial

/-- `total_le` adds the little-endian 16-bit words of any number of bytes,
an odd last byte left out, into a number that folds as their sum does:
short runs by `sum_short`, any run by blocks. -/
theorem total_le_spec (bytes : Slice U8) (how : checksum.Run) (fits : RunFits bytes how) :
    checksum.total_le bytes how ⦃ t =>
      foldCarries t.val = foldCarries (leSum (evenPart bytes.val)) ⦄ := by
  unfold checksum.total_le
  cases how with
  | Short => exact sum_short_spec bytes fits
  | Blocks =>
    apply WP.spec_mono (total_blocks_spec bytes)
    intro t ht
    exact ht.1

/-- `byte` keeps a byte with nothing pending as the high byte of the next
word, and adds a word made with the pending high byte to the sum. -/
theorem byte_spec (s : checksum.Internet) (b : U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b ⦃ t =>
      match s.odd with
      | none => t = { s with odd := some b }
      | some h => t.odd = none ∧ t.sum.val = foldCarries (s.sum.val + (h.val * 256 + b.val)) ⦄ := by
  unfold checksum.Internet.Insts.Fictionet_codecParseBytewise.byte
  rcases s with ⟨sum, odd⟩
  cases odd with
  | none => simp [core.option.Option.take]
  | some h =>
    simp only [core.option.Option.take, lift, bind_ok]
    step with add_spec
    rw [t_post, u16_from_be_bytes]
    simp [Array.make, beNat]

/-! ## Byte at a time -/

/-- The translated `Bytewise` instance. -/
abbrev internetBytes := checksum.Internet.Insts.Fictionet_codecParseBytewise

/-- The state after one byte. -/
noncomputable abbrev ibyte : checksum.Internet → U8 → checksum.Internet := byteMeaning internetBytes

theorem byte_ok (s : checksum.Internet) (b : U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b = ok (ibyte s b) := by
  obtain ⟨t, ht, _⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [ht, he]

theorem ibyte_none (s : checksum.Internet) (b : U8) (h : s.odd = none) :
    ibyte s b = { s with odd := some b } := by
  obtain ⟨t, ht, hp⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [he]
  rw [h] at hp
  exact hp

theorem ibyte_some (s : checksum.Internet) (b h : U8) (hs : s.odd = some h) :
    (ibyte s b).odd = none ∧
      (ibyte s b).sum.val = foldCarries (s.sum.val + (h.val * 256 + b.val)) := by
  obtain ⟨t, ht, hp⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [he]
  rw [hs] at hp
  exact hp

theorem internet_ext {s t : checksum.Internet} (h1 : s.sum.val = t.sum.val) (h2 : s.odd = t.odd) :
    s = t := by
  rcases s with ⟨a, o⟩
  rcases t with ⟨b, p⟩
  simp only at h1 h2
  subst h2
  have : a = b := UScalar.eq_of_val_eq h1
  subst this
  rfl

/-- Whole words a byte at a time, from a state with nothing pending: the sum
grows by the words, and nothing is pending after. -/
theorem foldl_words : ∀ (l : List U8) (s : checksum.Internet), s.odd = none →
    l.length % 2 = 0 →
    (l.foldl ibyte s).odd = none ∧
      (l.foldl ibyte s).sum.val = foldCarries (s.sum.val + (words16 l).sum)
  | [], s, hs, _ => by
    have : s.sum.val < 65536 := by scalar_tac
    simp [hs, words16, foldCarries_of_lt this]
  | [_], _, _, h => by simp at h
  | a :: b :: l, s, hs, h => by
    have h1 := ibyte_none s a hs
    have h2 := ibyte_some (ibyte s a) b a (by rw [h1])
    rw [h1] at h2
    obtain ⟨ho, hv⟩ := foldl_words l (ibyte (ibyte s a) b) (by rw [h1]; exact h2.1)
      (by simp only [List.length_cons] at h; omega)
    simp only [List.foldl_cons]
    refine ⟨ho, ?_⟩
    rw [hv, h1, h2.2, foldCarries_add_left]
    simp only [words16, List.sum_cons]
    congr 1
    omega

/-! ## Run at a time -/

/-- The big-endian sum of bytes from the little-endian total of
`total_le`: folded, then its two bytes swapped. -/
theorem fold_swap (t : Nat) (l : Bytes) (ht : foldCarries t = foldCarries (leSum l))
    (v : U16) (hv : v.val = foldCarries t) :
    (core.num.U16.rotate_left v 8#u32).val = foldCarries (words16 l).sum := by
  rw [(swapped_spec v).2, hv, ← leSum_be]
  exact foldCarries_mul256 ((foldCarries_of_lt (foldCarries_lt t)).trans ht)

/-- A list of odd length is its even part and its last byte. -/
theorem evenPart_last (l : Bytes) (h : l.length % 2 = 1) :
    l = evenPart l ++ [l[l.length - 1]'(by omega)] := by
  unfold evenPart
  rw [show l.length - l.length % 2 = l.length - 1 by omega]
  conv_lhs => rw [← List.take_append_drop (l.length - 1) l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- What `run` does once a pending byte is paired: the little-endian sum of
the rest's whole words, folded and swapped and added to the sum, then an
odd last byte kept pending. It takes every byte from `i` as `byte` would,
provided nothing is pending or no byte is left. -/
theorem run_tail (s1 : checksum.Internet) (bytes : Slice U8) (i : Usize) (how : checksum.Run)
    (fits : RunFits bytes how)
    (hi : i.val ≤ bytes.val.length) (hs : s1.odd = none ∨ bytes.val.length ≤ i.val) :
    (do
      let rest ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start := i }
      let i ← checksum.total_le rest how
      let i1 ← checksum.fold_to_16 i
      let i2 ← checksum.swapped i1
      let i3 ← checksum.add s1.sum i2
      let i4 := Slice.len rest
      let i5 := Slice.len rest
      let i6 ← i5 % 2#usize
      let i7 ← i4 - i6
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) rest i7
      let self2 ←
        match o with
        | none => ok { s1 with sum := i3 }
        | some byte =>
          checksum.Internet.Insts.Fictionet_codecParseBytewise.byte { s1 with sum := i3 } byte
      let i8 := Slice.len bytes
      ok (i8, self2)) ⦃ p =>
        p.1.val = bytes.val.length ∧ p.2 = (bytes.val.drop i.val).foldl ibyte s1 ⦄ := by
  have hindex : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start := i } =
      ok (bytes.drop i) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · rfl
    · rename_i hn
      exact absurd (by simpa using hi) hn
  have hdrop : (bytes.drop i).val = bytes.val.drop i.val := by simp [Slice.drop]
  have hfits : RunFits (bytes.drop i) how :=
    RunFits.of_le (by rw [hdrop]; simp) fits
  simp only [hindex, bind_ok]
  generalize hL : bytes.drop i = rest at *
  step with total_le_spec rest how hfits as ⟨t, ht⟩
  step with fold_to_16_spec as ⟨f, hf⟩
  rw [(swapped_spec f).1, bind_ok]
  have hrot := fold_swap t.val (evenPart rest.val) ht f hf
  step with add_spec as ⟨a, ha⟩
  have hlen : rest.val.length ≤ Usize.max := by scalar_tac
  step as ⟨m, hm⟩
  step as ⟨e, he⟩
  rw [get_usize]
  have h16 : s1.sum.val < 65536 := by scalar_tac
  rcases Nat.mod_two_eq_zero_or_one rest.val.length with heven | hodd
  · rw [List.getElem?_eq_none (by simp at hm he ⊢; omega), bind_ok]
    simp only [bind_ok, WP.spec_ok, Slice.len, ← hdrop]
    refine ⟨by simp, ?_⟩
    rw [evenPart_even _ heven] at hrot
    rcases hs with hs | hs
    · obtain ⟨ho, hv⟩ := foldl_words rest.val s1 hs heven
      apply internet_ext
      · simp only [hv, ha, hrot, foldCarries_add_fold]
      · rw [ho, hs]
    · have hnil : rest.val = [] := by rw [hdrop]; exact List.drop_eq_nil_of_le hs
      rw [hnil] at hrot ⊢
      apply internet_ext
      · simp only [words16, List.sum_nil, foldCarries_of_lt (show 0 < 65536 by norm_num)] at hrot
        simp only [List.foldl_nil]
        rw [ha, hrot, Nat.add_zero, foldCarries_of_lt h16]
      · rfl
  · have hlast : e.val < rest.val.length := by simp at hm he; omega
    rw [List.getElem?_eq_getElem hlast, bind_ok]
    have hs1 : s1.odd = none := by
      rcases hs with hs | hs
      · exact hs
      · exfalso
        have : rest.val = [] := by rw [hdrop]; exact List.drop_eq_nil_of_le hs
        rw [this] at hodd; simp at hodd
    have hev := evenPart_last rest.val hodd
    have hevl : (evenPart rest.val).length % 2 = 0 := by
      unfold evenPart; simp; omega
    obtain ⟨ho, hv⟩ := foldl_words (evenPart rest.val) s1 hs1 hevl
    have hmid : (evenPart rest.val).foldl ibyte s1 = { s1 with sum := a } := by
      apply internet_ext
      · simp only [hv, ha, hrot, foldCarries_add_fold]
      · rw [ho, hs1]
    have he' : e.val = rest.val.length - 1 := by simp at hm he; omega
    simp only [byte_ok, bind_ok, WP.spec_ok, Slice.len]
    refine ⟨by simp, ?_⟩
    rw [← hdrop]
    conv_rhs => rw [hev]
    rw [List.foldl_append, hmid]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 2

/-- `take`, its whole words summed either way that fits the run, takes
every byte it is given, and leaves the state that `byte` leaves taking
them one at a time. -/
theorem take_spec (s : checksum.Internet) (r : Slice U8) (how : checksum.Run)
    (fits : RunFits r how) :
    checksum.Internet.take s r how ⦃ p =>
      p.1.val = r.val.length ∧ p.2 = r.val.foldl ibyte s ⦄ := by
  unfold checksum.Internet.take
  rcases hs : s.odd with _ | h
  · simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      bind_ok]
    apply WP.spec_mono (run_tail s r 0#usize how fits (by simp) (Or.inl hs))
    rintro ⟨n, t⟩ ⟨hn, ht⟩
    exact ⟨hn, by rw [ht]; rfl⟩
  · simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    rw [get_usize, bind_ok]
    rcases hr : r.val with _ | ⟨x, rest⟩
    · have h0 : (0#usize).val = 0 := by simp
      simp only [h0, List.getElem?_nil, bind_ok]
      apply WP.spec_mono (run_tail s r 0#usize how fits (by simp) (Or.inr (by simp [hr])))
      rintro ⟨n, t⟩ ⟨hn, ht⟩
      exact ⟨by rw [hn, hr], by rw [ht, hr]; rfl⟩
    · have h0 : (0#usize).val = 0 := by simp
      simp only [h0, List.getElem?_cons_zero]
      rw [byte_ok, bind_ok, bind_ok]
      apply WP.spec_mono (run_tail (ibyte s x) r 1#usize how fits (by simp [hr])
        (Or.inl (ibyte_some s x h hs).1))
      rintro ⟨n, t⟩ ⟨hn, ht⟩
      exact ⟨by rw [hn, hr], by rw [ht, hr]; rfl⟩

/-- `run` takes every byte it is given, and leaves the state that `byte`
leaves taking them one at a time: a run below `SHORT_BYTES` by `sum_short`,
a longer one in blocks. -/
theorem run_spec (s : checksum.Internet) (r : Slice U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.run s r ⦃ p =>
      p.1.val = r.val.length ∧ p.2 = r.val.foldl ibyte s ⦄ := by
  unfold checksum.Internet.Insts.Fictionet_codecParseBytewise.run
  by_cases hshort : Slice.len r < checksum.SHORT_BYTES
  · simp only [hshort, ↓reduceIte]
    exact take_spec s r .Short (by
      simp only [RunFits]
      simp [checksum.SHORT_BYTES] at hshort
      scalar_tac)
  · simp only [hshort, ↓reduceIte]
    unfold checksum.Internet.take_long
    exact take_spec s r .Blocks trivial

/-- `Default::default` is `new`. -/
theorem default_spec :
    checksum.Internet.Insts.CoreDefaultDefault.default = ok { sum := 0#u16, odd := none } := rfl

/-- The checksum is never full: it takes every byte. -/
theorem full_spec (s : checksum.Internet) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.full s = ok false := rfl

theorem full_eq_false (s : checksum.Internet) : fullMeaning internetBytes s = false :=
  fullMeaning_of_eq _ _ _ (full_spec s)

theorem internet_feed (s : checksum.Internet) (l : List U8) :
    feed (fullMeaning internetBytes) ibyte s l = (l.foldl ibyte s, []) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [feed, full_eq_false, Bool.false_eq_true, ↓reduceIte, ih, List.foldl_cons]

/-! ## Byte and run agree -/

/-- `Internet`'s three transitions agree: it is never full, `byte` is total,
and `run` takes every byte and leaves the state `byte` leaves. So the driver
gives the same state whatever cuts the input comes in (`pull_refines`). -/
theorem internet_lawful : Lawful internetBytes (fullMeaning internetBytes) ibyte where
  full_eq s := by rw [full_eq_false]; rfl
  byte_eq s b := byte_ok s b
  run_eq s r _ := by
    obtain ⟨⟨n, t⟩, hrun, hn, ht⟩ := ok_of_spec (run_spec s r)
    refine ⟨n, t, hrun, by simp only at hn; omega, ?_⟩
    simp only at hn ht
    rw [hn, List.take_length, internet_feed, ht]

/-! ## What the state holds -/

/-- The state holds the bytes `l` taken so far: `sum` is the one's-complement
sum of their whole words, and `odd` is the last byte while its word waits
for a low byte. -/
def Holds (t : checksum.Internet) (l : Bytes) : Prop :=
  match t.odd with
  | none => l.length % 2 = 0 ∧ t.sum.val = onesSum l
  | some h => ∃ front, l = front ++ [h] ∧ front.length % 2 = 0 ∧ t.sum.val = onesSum front

theorem holds_new : Holds { sum := 0#u16, odd := none } [] := by
  simp [Holds, onesSum, words16, foldCarries_of_lt]

theorem holds_byte (t : checksum.Internet) (l : Bytes) (b : U8) (h : Holds t l) :
    Holds (ibyte t b) (l ++ [b]) := by
  unfold Holds at h
  rcases ht : t.odd with _ | x
  · rw [ht] at h
    obtain ⟨he, hs⟩ := h
    unfold Holds
    rw [ibyte_none t b ht]
    exact ⟨l, rfl, he, hs⟩
  · rw [ht] at h
    obtain ⟨front, rfl, he, hs⟩ := h
    obtain ⟨ho, hv⟩ := ibyte_some t b x ht
    unfold Holds
    rw [ho]
    refine ⟨by simp; omega, ?_⟩
    rw [hv, hs, onesSum, onesSum, foldCarries_add_left, List.append_assoc,
      List.singleton_append, words16_sum_append _ _ he]
    simp [words16]

theorem holds_foldl (m : List U8) : ∀ (t : checksum.Internet) (l : Bytes), Holds t l →
    Holds (m.foldl ibyte t) (l ++ m) := by
  induction m with
  | nil => intro t l h; simpa using h
  | cons b m ih =>
    intro t l h
    rw [List.foldl_cons, show l ++ b :: m = (l ++ [b]) ++ m by simp]
    exact ih _ _ (holds_byte t l b h)

/-- `value` of a state holding `l` is the Internet checksum of `l`. -/
theorem value_holds (t : checksum.Internet) (l : Bytes) (h : Holds t l) :
    checksum.Internet.value t ⦃ v => v.val = internetChecksum l ⦄ := by
  apply WP.spec_mono (value_spec t)
  intro v hv
  rw [hv, internetChecksum]
  congr 1
  unfold Holds at h
  unfold pendingSum
  rcases ht : t.odd with _ | x
  · rw [ht] at h
    exact h.2
  · rw [ht] at h
    obtain ⟨front, rfl, he, hs⟩ := h
    simp only
    rw [hs, onesSum, onesSum, foldCarries_add_left, words16_sum_append _ _ he]
    simp [words16]

/-- `of_total` holds its total with every carry folded back in, and no
pending byte. -/
theorem of_total_spec (t : U64) :
    checksum.Internet.of_total t ⦃ s => s.odd = none ∧ s.sum.val = foldCarries t.val ⦄ := by
  unfold checksum.Internet.of_total
  apply WP.spec_bind (fold_to_16_spec t)
  intro y hy
  simp only [WP.spec_ok, true_and]
  exact hy

/-- The state `of_total` makes holds any even run of bytes whose words
fold as the total does. -/
theorem holds_of_total (t : U64) (l : Bytes) (he : l.length % 2 = 0)
    (h : foldCarries t.val = foldCarries (words16 l).sum) :
    checksum.Internet.of_total t ⦃ s => Holds s l ⦄ := by
  apply WP.spec_mono (of_total_spec t)
  rintro s ⟨ho, hs⟩
  unfold Holds
  rw [ho]
  exact ⟨he, by rw [hs, h]; rfl⟩

/-! ## The Internet checksum -/

/-- From `Internet::new()`, after taking any bytes, `value` is their Internet
checksum (RFC 1071). By `internet_lawful`, the bytes may come in any cuts,
each a byte or a run. -/
theorem internet_checksum (l : Bytes) :
    (do
      let s ← checksum.Internet.new
      checksum.Internet.value (feed (fullMeaning internetBytes) ibyte s l).1) ⦃ v =>
        v.val = internetChecksum l ⦄ := by
  rw [new_spec, bind_ok, internet_feed]
  exact value_holds _ _ (by simpa using holds_foldl l _ [] holds_new)

/-- `step` takes every byte an ordered source holds, as `byte` would one at
a time, and leaves the source empty. -/
theorem step_spec {I : Type} (src : fictionet_core.Source I U8) (held : I → List U8)
    (valid : I → Prop) (hI : Fifo src held valid) (s : checksum.Internet)
    (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ tick s1 i1, checksum.Internet.Insts.Fictionet_coreSMU8.step src s now i =
      ok (tick, s1, i1) ∧ valid i1 ∧ held i1 = [] ∧ s1 = (held i).foldl ibyte s := by
  obtain ⟨tick, s1, i1, hpull, hv, hf⟩ :=
    pull_refines internetBytes src (fullMeaning internetBytes) ibyte held valid
      internet_lawful hI s now i hi
  rw [internet_feed] at hf
  exact ⟨tick, s1, i1, hpull, hv, (Prod.mk.inj hf).2.symm, (Prod.mk.inj hf).1.symm⟩

/-- Constructing a piece and stepping the checksum consumes its whole buffer.
The state is the same byte fold used for arbitrary chunk boundaries. -/
theorem step_buffer {B : Type} (view : B → Slice U8)
    (asRef : core.convert.AsRef B (Slice U8))
    (hv : ∀ b, asRef.as_ref b = ok (view b)) (s : checksum.Internet)
    (now : fictionet_core.Time) (b : B) :
    ∃ p tick rest,
      fictionet_core.piece.Piece.new asRef b = ok p ∧
      checksum.Internet.Insts.Fictionet_coreSMU8.step
        (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8 asRef) s now p =
        ok (tick, (view b).val.foldl ibyte s, rest) := by
  let p : fictionet_core.piece.Piece B := ⟨b, 0#usize, Slice.len (view b)⟩
  have hp : pieceValid view p := by simp [pieceValid, p]
  obtain ⟨tick, next, rest, hs, _, _, he⟩ := step_spec
    (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8 asRef)
    (pieceHeld view) (pieceValid view) (piece_fifo view asRef hv) s now p hp
  have held : pieceHeld view p = (view b).val := by simp [pieceHeld, p, List.slice]
  rw [held] at he
  subst next
  exact ⟨p, tick, rest, piece_new asRef b (view b) (hv b), hs⟩

/-- From `Internet::new()`, one `step` over any ordered source, then `value`:
the Internet checksum of the bytes the source held. -/
theorem step_checksum {I : Type} (src : fictionet_core.Source I U8) (held : I → List U8)
    (valid : I → Prop) (hI : Fifo src held valid) (now : fictionet_core.Time) (i : I)
    (hi : valid i) :
    (do
      let s ← checksum.Internet.new
      let (_, s1, _) ← checksum.Internet.Insts.Fictionet_coreSMU8.step src s now i
      checksum.Internet.value s1) ⦃ v => v.val = internetChecksum (held i) ⦄ := by
  obtain ⟨tick, s1, i1, hstep, _, _, hs1⟩ := step_spec src held valid hI _ now i hi
  rw [new_spec, bind_ok, hstep, bind_ok]
  subst hs1
  exact value_holds _ _ (by simpa using holds_foldl (held i) _ [] holds_new)

/-- One call into the checksum: `byte` with one byte, or `run` with a run of
bytes. -/
inductive Call where
  | byte (b : U8)
  | run (r : Slice U8)

/-- The bytes a call gives. -/
def Call.bytes : Call → Bytes
  | .byte b => [b]
  | .run r => r.val

/-- The translated call. -/
def Call.apply (s : checksum.Internet) : Call → Result checksum.Internet
  | .byte b => checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b
  | .run r => do
    let p ← checksum.Internet.Insts.Fictionet_codecParseBytewise.run s r
    ok p.2

/-- The translated calls, in order. -/
def applyCalls : checksum.Internet → List Call → Result checksum.Internet
  | s, [] => ok s
  | s, c :: cs => do
    let t ← c.apply s
    applyCalls t cs

theorem apply_calls (cs : List Call) : ∀ s : checksum.Internet,
    applyCalls s cs ⦃ t => t = (cs.flatMap Call.bytes).foldl ibyte s ⦄ := by
  induction cs with
  | nil => intro s; simp [applyCalls]
  | cons c cs ih =>
    intro s
    cases c with
    | byte b =>
      simp only [applyCalls, Call.apply, byte_ok, bind_ok, List.flatMap_cons, Call.bytes,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ih _
    | run r =>
      obtain ⟨⟨n, t⟩, hrun, _, ht⟩ := ok_of_spec (run_spec s r)
      simp only at ht
      simp only [applyCalls, Call.apply, hrun, bind_ok, List.flatMap_cons, Call.bytes,
        List.foldl_append]
      rw [← ht]
      exact ih t

/-- From `Internet::new()`, after any `byte` and `run` calls, `value` is the
Internet checksum (RFC 1071) of all the bytes given, in order. -/
theorem calls_checksum (cs : List Call) :
    (do
      let s ← checksum.Internet.new
      let t ← applyCalls s cs
      checksum.Internet.value t) ⦃ v => v.val = internetChecksum (cs.flatMap Call.bytes) ⦄ := by
  rw [new_spec, bind_ok]
  obtain ⟨t, ht, he⟩ := ok_of_spec (apply_calls cs { sum := 0#u16, odd := none })
  rw [ht, bind_ok, he]
  exact value_holds _ _ (by simpa using holds_foldl (cs.flatMap Call.bytes) _ [] holds_new)


/-- `complement` gives the Internet checksum of `bytes` from a number that
folds as the little-endian sum of their even part: an odd last byte
added, then folded, swapped and complemented. -/
theorem complement_spec (bytes : Slice U8) (t : U64)
    (ht : foldCarries t.val = foldCarries (leSum (evenPart bytes.val))) :
    checksum.complement bytes t ⦃ v => v.val = internetChecksum bytes.val ⦄ := by
  unfold checksum.complement
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  have hnot : ∀ x : U16, (~~~x).val = 65535 - x.val := by
    intro x
    show (~~~x.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  -- the little-endian total with an odd last byte added
  suffices key : ∀ t1 : U64, foldCarries t1.val = foldCarries (leSum bytes.val) →
      (do
        let i4 ← checksum.fold_to_16 t1
        let i5 ← checksum.swapped i4
        ok (~~~i5)) ⦃ v => v.val = internetChecksum bytes.val ⦄ by
    have hl2 : (Slice.len bytes).val = bytes.val.length := by simp
    rcases Nat.mod_two_eq_zero_or_one bytes.val.length with heven | hodd
    · have hb : ((Slice.len bytes).val % (2#usize : Usize).val == 0) = true := by
        simp [hl2, heven]
      simp only [hb, ↓reduceIte, bind_ok]
      rw [evenPart_even _ heven] at ht
      exact key t ht
    · have hb : ((Slice.len bytes).val % (2#usize : Usize).val == 0) = false := by
        simp [hl2, hodd]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      step as ⟨e, he⟩
      have hlast : e.val < bytes.val.length := by simp at he; omega
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      have hc := core.convert.num.FromU64U8.from_val_eq x
      have hb : x.val < 256 := by scalar_tac
      step with add_wide_spec as ⟨t1, ht1⟩
      apply key t1
      have he' : e.val = bytes.val.length - 1 := by simp at he; omega
      have hev := evenPart_last bytes.val hodd
      have hevl : (evenPart bytes.val).length % 2 = 0 := by
        unfold evenPart; simp; omega
      conv_rhs => rw [hev]
      rw [ht1, hc, leSum_append _ _ hevl]
      have hxl : (bytes.val[bytes.val.length - 1]'(by omega)).val = x.val := by
        simp only [hx, he']
      simp only [leSum, hxl]
      exact foldCarries_add_congr ht rfl
  intro t1 ht1
  step with fold_to_16_spec as ⟨f, hf⟩
  rw [(swapped_spec f).1, bind_ok, WP.spec_ok, hnot, fold_swap t1.val bytes.val ht1 f hf]
  rfl

/-- `internet` gives the Internet checksum (RFC 1071) of any bytes: the
16-bit one's complement of the one's-complement sum of their big-endian
16-bit words, an odd last byte padded with a zero low byte. -/
theorem internet_spec (bytes : Slice U8) :
    checksum.internet bytes ⦃ v => v.val = internetChecksum bytes.val ⦄ := by
  unfold checksum.internet
  by_cases hs : Slice.len bytes < checksum.SHORT_BYTES
  · simp only [hs, ↓reduceIte]
    step with sum_short_spec bytes (by simp [checksum.SHORT_BYTES] at hs; scalar_tac) as ⟨t, ht⟩
    exact complement_spec bytes t ht
  · simp only [hs, ↓reduceIte]
    unfold checksum.internet_long
    step with total_blocks_spec bytes as ⟨t, ht, _⟩
    exact complement_spec bytes t ht


#print axioms land_65535
#print axioms foldCarries_congr
#print axioms foldCarries_mod
#print axioms rotl64_val
#print axioms rotl32_val
#print axioms rotl16_val
#print axioms fold_halves
#print axioms fold32_arith
#print axioms fold16_arith
#print axioms fold_to_16_spec
#print axioms swap_fold
#print axioms swapped_spec
#print axioms foldCarries_idem
#print axioms foldCarries_add_fold
#print axioms foldCarries_add_congr
#print axioms foldCarries_mul256
#print axioms leSum_mod
#print axioms leSum_be
#print axioms leSum_append
#print axioms leNat_eight
#print axioms leNat_eight_lt
#print axioms add_spec
#print axioms fromLEBytes_toNat
#print axioms leBits_map
#print axioms fromBEBytes_toNat
#print axioms u16_from_be_bytes
#print axioms u32_from_be_bytes
#print axioms u64_from_be_bytes
#print axioms u128_from_be_bytes
#print axioms u32_to_be_bytes
#print axioms u128_to_be_bytes
#print axioms foldCarries_sum_congr
#print axioms sum_div_mod
#print axioms sum_le_of_lt
#print axioms leSum_flatten
#print axioms flatten_even
#print axioms evenPart_append
#print axioms evenPart_short
#print axioms evenPart_even
#print axioms u64_from_le_bytes
#print axioms u16_from_le_bytes
#print axioms le_word_spec
#print axioms new_spec
#print axioms value_spec
#print axioms span_at_spec
#print axioms byte_in_spec
#print axioms toChunksExact_parts
#print axioms chunks_exact_spec
#print axioms sum_le_loop0_spec
#print axioms byte_in_step
#print axioms sum_le_loop1_spec
#print axioms wrap_sub
#print axioms flatten_length
#print axioms sum_le_halves_spec
#print axioms u32_from_le_bytes
#print axioms le_quad_spec
#print axioms leNat_four
#print axioms sum_le_widened_loop1_spec
#print axioms leNat_four_lt
#print axioms sum_le_widened_loop0_spec
#print axioms sum_le_widened_spec
#print axioms sum_le_spec
#print axioms total_blocks_loop_spec
#print axioms total_blocks_spec
#print axioms foldCarries_carry64
#print axioms add_wide_spec
#print axioms leSum_take_add
#print axioms le_word_at_spec
#print axioms carryNat
#print axioms add_carry_spec
#print axioms with_carry_spec
#print axioms chain_fold
#print axioms chain_word
#print axioms add_words_loop_spec
#print axioms add_words_spec
#print axioms block_spec
#print axioms le_pair_spec
#print axioms sum_rest_spec
#print axioms sum_short_spec
#print axioms total_le_spec
#print axioms byte_spec
#print axioms byte_ok
#print axioms ibyte_none
#print axioms ibyte_some
#print axioms internet_ext
#print axioms foldl_words
#print axioms fold_swap
#print axioms evenPart_last
#print axioms run_tail
#print axioms take_spec
#print axioms run_spec
#print axioms default_spec
#print axioms full_spec
#print axioms full_eq_false
#print axioms internet_feed
#print axioms internet_lawful
#print axioms holds_new
#print axioms holds_byte
#print axioms holds_foldl
#print axioms value_holds
#print axioms internet_checksum
#print axioms step_spec
#print axioms step_buffer
#print axioms step_checksum
#print axioms apply_calls
#print axioms calls_checksum
#print axioms complement_spec
#print axioms internet_spec
#print axioms of_total_spec
#print axioms holds_of_total

end CodecMeaning
