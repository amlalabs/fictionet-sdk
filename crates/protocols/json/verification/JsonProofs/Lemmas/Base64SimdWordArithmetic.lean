module

public import JsonProofs.Lemmas.Base64SimdWords

@[expose] public section

namespace JsonProtoSpec.Base64.Simd

private theorem upper16 (word a b c d : Nat) (ha : a < 256) (hb : b < 256)
    (layout : word = a + b * 256 + c * 65536 + d * 16777216) :
    word / 65536 = c + d * 256 := by
  rw [layout]
  have h : a + b * 256 + c * 65536 + d * 16777216 =
      a + b * 256 + (c + d * 256) * 65536 := by omega
  rw [h, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt (by omega : a + b * 256 < 65536), Nat.zero_add]

private theorem upper8 (word a b c d : Nat) (ha : a < 256)
    (layout : word = a + b * 256 + c * 65536 + d * 16777216) :
    word / 256 = b + c * 256 + d * 65536 := by
  rw [layout]
  have h : a + b * 256 + c * 65536 + d * 16777216 =
      a + (b + c * 256 + d * 65536) * 256 := by omega
  rw [h, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem upper24 (word a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (layout : word = a + b * 256 + c * 65536 + d * 16777216) : word / 16777216 = d := by
  rw [layout, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt (by omega : a + b * 256 + c * 65536 < 16777216), Nat.zero_add]

private theorem packed_bytes (word : BitVec 32) (a b c d : Nat)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256)
    (layout : word.toNat = a + b * 256 + c * 65536 + d * 16777216) :
    (word.toLEBytes[0]!).toNat = a ∧ (word.toLEBytes[1]!).toNat = b ∧
    (word.toLEBytes[2]!).toNat = c ∧ (word.toLEBytes[3]!).toNat = d := by
  simp only [word_byte_toNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  change word.toNat % 256 = a ∧ word.toNat / 256 % 256 = b ∧
    word.toNat / 65536 % 256 = c ∧ word.toNat / 16777216 % 256 = d
  rw [upper8 _ _ _ _ _ ha layout, upper16 _ _ _ _ _ ha hb layout, upper24 _ _ _ _ _ ha hb hc layout]
  have lower : word.toNat % 256 = a := by
    rw [layout]
    omega
  constructor
  · exact lower
  · omega

private theorem third_mask_shift (word : Nat) :
    (((word <<< 10) % 2 ^ 32) >>> 16) % 2 ^ 6 = word / 64 % 64 := by
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change word * 1024 % (65536 * 65536) / 65536 % 64 = _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 65536)]
  change word * 1024 / (64 * 1024) % 64 = _
  rw [Nat.mul_div_mul_right _ _ (by decide)]

private theorem fourth_mask_shift (word : Nat) :
    (((word <<< 24) % 2 ^ 32) >>> 24) % 2 ^ 6 = word % 64 := by
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change word * 16777216 % (16777216 * 256) / 16777216 % 64 = _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256)]
  simp

/-- The SIMD encoder extracts the scalar sextets from one packed group.
The fourth input byte belongs to the next group and its value is immaterial. -/
theorem encodeWord_toNat (word : BitVec 32) (a b c padding : Nat)
    (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (layout : word.toNat = c + b * 256 + a * 65536 + padding * 16777216) :
    (encodeWord word).toNat =
      a / 4 + (a % 4 * 16 + b / 16) * 256 +
      (b % 16 * 4 + c / 64) * 65536 + (c % 64) * 16777216 := by
  have first : (((word >>> 18) &&& 0x3f#32)).toNat = a / 4 := by
    change (word.toNat >>> 18) &&& ((2 ^ 6 - 1) <<< 0) = _
    rw [mask_at]
    simp only [Nat.shiftLeft_zero, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    change word.toNat / (65536 * 4) % 64 = _
    rw [← Nat.div_div_eq_div_mul, upper16 _ _ _ _ _ hc hb layout]
    omega
  have second : (((word >>> 4) &&& 0x3f00#32)).toNat = (a % 4 * 16 + b / 16) <<< 8 := by
    change (word.toNat >>> 4) &&& ((2 ^ 6 - 1) <<< 8) = _
    rw [mask_at]
    apply congrArg (· <<< 8)
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    change word.toNat / (256 * 16) % 64 = _
    rw [← Nat.div_div_eq_div_mul, upper8 _ _ _ _ _ hc layout]
    omega
  have third : (((word <<< 10) &&& 0x003f0000#32)).toNat = (b % 16 * 4 + c / 64) <<< 16 := by
    change ((word.toNat <<< 10) % 2 ^ 32) &&& ((2 ^ 6 - 1) <<< 16) = _
    rw [mask_at, third_mask_shift]
    apply congrArg (· <<< 16)
    rw [← Nat.mod_mul_right_div_self word.toNat 64 64, layout]
    change (c + b * 256 + a * 65536 + padding * 16777216) % 4096 / 64 = _
    have offset : c + b * 256 + a * 65536 + padding * 16777216 =
        c + b * 256 + (a * 16 + padding * 4096) * 4096 := by omega
    rw [offset, Nat.add_mul_mod_self_right]
    omega
  have fourth : (((word <<< 24) &&& 0x3f000000#32)).toNat = (c % 64) <<< 24 := by
    change ((word.toNat <<< 24) % 2 ^ 32) &&& ((2 ^ 6 - 1) <<< 24) = _
    rw [mask_at, fourth_mask_shift]
    apply congrArg (· <<< 24)
    rw [layout]
    have offset : c + b * 256 + a * 65536 + padding * 16777216 =
        c + (b * 4 + a * 1024 + padding * 262144) * 64 := by omega
    rw [offset, Nat.add_mul_mod_self_right]
  simp only [encodeWord, BitVec.toNat_or, first, second, third, fourth]
  rw [← Nat.or_assoc, join_fields _ _ _ (by omega : a / 4 < 2 ^ 8)]
  rw [join_fields _ _ _ (by omega : a / 4 + (a % 4 * 16 + b / 16) * 2 ^ 8 < 2 ^ 16)]
  rw [join_fields _ _ _ (by omega : a / 4 + (a % 4 * 16 + b / 16) * 2 ^ 8 +
    (b % 16 * 4 + c / 64) * 2 ^ 16 < 2 ^ 24)]
  simp only [Nat.reducePow]

/-- Each byte of an encoded word carries the corresponding RFC sextet. -/
theorem encodeWord_bytes (word : BitVec 32) (a b c padding : Nat)
    (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (layout : word.toNat = c + b * 256 + a * 65536 + padding * 16777216) :
    ((encodeWord word).toLEBytes[0]!).toNat = a / 4 ∧
    ((encodeWord word).toLEBytes[1]!).toNat = a % 4 * 16 + b / 16 ∧
    ((encodeWord word).toLEBytes[2]!).toNat = b % 16 * 4 + c / 64 ∧
    ((encodeWord word).toLEBytes[3]!).toNat = c % 64 := by
  apply packed_bytes _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  exact encodeWord_toNat word a b c padding ha hb hc layout

private theorem decodeFirst (word : BitVec 32) (p q r s : Nat) (hp : p < 64)
    (layout : word.toNat = p + q * 256 + r * 65536 + s * 16777216) :
    (((word &&& 0x3f#32) <<< 18)).toNat = p <<< 18 := by
  change ((word.toNat &&& ((2 ^ 6 - 1) <<< 0)) <<< 18) % 2 ^ 32 = _
  rw [mask_at]
  simp only [Nat.shiftLeft_zero, Nat.shiftRight_zero]
  have low : word.toNat % 2 ^ 6 = p := by
    rw [layout]
    have offset : p + q * 256 + r * 65536 + s * 16777216 =
        p + (q * 4 + r * 1024 + s * 262144) * 2 ^ 6 := by omega
    rw [offset, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (show p < 2 ^ 6 from hp)
  rw [low]
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  omega

private theorem decodeSecond (word : BitVec 32) (p q r s : Nat) (hp : p < 64) (hq : q < 64)
    (layout : word.toNat = p + q * 256 + r * 65536 + s * 16777216) :
    (((word &&& 0x3f00#32) <<< 4)).toNat = q <<< 12 := by
  change ((word.toNat &&& ((2 ^ 6 - 1) <<< 8)) <<< 4) % 2 ^ 32 = _
  rw [mask_at, ← Nat.shiftLeft_add ((word.toNat >>> 8) % 2 ^ 6) 8 4]
  have lane : (word.toNat >>> 8) % 2 ^ 6 = q := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow, upper8 _ _ _ _ _ (by omega) layout]
    omega
  rw [lane]
  simp only [Nat.reduceAdd]
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  omega

private theorem decodeThird (word : BitVec 32) (p q r s : Nat)
    (hp : p < 64) (hq : q < 64) (hr : r < 64)
    (layout : word.toNat = p + q * 256 + r * 65536 + s * 16777216) :
    (((word >>> 10) &&& 0x0fc0#32)).toNat = r <<< 6 := by
  change (word.toNat >>> 10) &&& ((2 ^ 6 - 1) <<< 6) = _
  have field : ((word.toNat >>> 10) >>> 6) % 2 ^ 6 = r := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.reducePow, Nat.reduceMul,
      upper16 _ _ _ _ _ (by omega) (by omega) layout]
    omega
  rw [mask_at, field]

/-- The decoder's shift fields form the same packed payload as the scalar sextets. -/
theorem decodeWord_toNat (word : BitVec 32) (p q r s : Nat)
    (hp : p < 64) (hq : q < 64) (hr : r < 64) (hs : s < 64)
    (layout : word.toNat = p + q * 256 + r * 65536 + s * 16777216) :
    (decodeWord word).toNat = p * 262144 + q * 4096 + r * 64 + s := by
  have first := decodeFirst word p q r s hp layout
  have second := decodeSecond word p q r s hp hq layout
  have third := decodeThird word p q r s hp hq hr layout
  have fourth : (word >>> 24).toNat = s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact upper24 _ _ _ _ _ (by omega) (by omega) (by omega) layout
  have regroup :
      ((p <<< 18 ||| q <<< 12) ||| (r <<< 6 ||| s)) =
        (s ||| r <<< 6) ||| ((q ||| p <<< 6) <<< 12) := by
    rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add p 6 12,
      Nat.or_comm (q <<< 12) (p <<< (6 + 12)), Nat.or_comm s (r <<< 6)]
    exact Nat.or_comm _ _
  simp only [decodeWord, BitVec.toNat_or, first, second, third, fourth, regroup]
  rw [join_fields s r 6 hs, join_fields q p 6 hq]
  rw [join_fields _ _ _ (by omega : s + r * 2 ^ 6 < 2 ^ 12)]
  omega

/-- The decoder's payload bytes are emitted in reverse word-lane order. -/
theorem decodeWord_bytes (word : BitVec 32) (p q r s : Nat)
    (hp : p < 64) (hq : q < 64) (hr : r < 64) (hs : s < 64)
    (layout : word.toNat = p + q * 256 + r * 65536 + s * 16777216) :
    ((decodeWord word).toLEBytes[2]!).toNat = p * 4 + q / 16 ∧
    ((decodeWord word).toLEBytes[1]!).toNat = q % 16 * 16 + r / 4 ∧
    ((decodeWord word).toLEBytes[0]!).toNat = r % 4 * 64 + s := by
  have packed : (decodeWord word).toNat =
      r % 4 * 64 + s + (q % 16 * 16 + r / 4) * 256 + (p * 4 + q / 16) * 65536 + 0 * 16777216 := by
    rw [decodeWord_toNat word p q r s hp hq hr hs layout]
    omega
  obtain ⟨b0, b1, b2, _⟩ :=
    packed_bytes _ _ _ _ _ (by omega) (by omega) (by omega) (by decide) packed
  exact ⟨b2, b1, b0⟩

end JsonProtoSpec.Base64.Simd
