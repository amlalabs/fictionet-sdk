module

public import SimdSpec.Words
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace JsonProtoSpec.Base64.Simd

open SimdSpec

/-- Fields that occupy disjoint bit ranges add without a carry. -/
theorem join_fields (low high shift : Nat) (fits : low < 2 ^ shift) :
    low ||| (high <<< shift) = low + high * 2 ^ shift := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt fits, Nat.shiftLeft_eq, Nat.add_comm]

private theorem fromLEBytes_toNat (bytes : List (BitVec 8)) :
    (BitVec.fromLEBytes bytes).toNat = bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0 := by
  induction bytes with
  | nil => simp [BitVec.fromLEBytes]
  | cons byte rest ih =>
    let tail := BitVec.fromLEBytes rest
    have width : 8 * (byte :: rest).length = 8 * rest.length + 8 := by simp; omega
    have modulus : 2 ^ (8 * (byte :: rest).length) = 2 ^ (8 * rest.length) * 256 := by
      rw [width, Nat.pow_add]
    have ht : tail.toNat < 2 ^ (8 * rest.length) := tail.isLt
    have ht' : tail.toNat < 2 ^ (8 * (byte :: rest).length) := by rw [modulus]; omega
    have hb : byte.toNat < 2 ^ (8 * (byte :: rest).length) := by
      exact lt_of_lt_of_le byte.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hw : tail.toNat * 256 < 2 ^ (8 * (byte :: rest).length) := by rw [modulus]; omega
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      Nat.mod_eq_of_lt hb, List.foldr_cons]
    change byte.toNat ||| (((tail.toNat % 2 ^ (8 * (byte :: rest).length)) <<< 8) %
      2 ^ (8 * (byte :: rest).length)) = _
    rw [Nat.mod_eq_of_lt ht']
    rw [show (tail.toNat <<< 8) % 2 ^ (8 * (byte :: rest).length) = tail.toNat <<< 8 by
      apply Nat.mod_eq_of_lt
      simpa only [Nat.shiftLeft_eq] using hw]
    rw [join_fields _ _ _ byte.isLt]
    rw [show tail.toNat = _ from ih]
    omega

/-- A vector word is the little-endian packing of its four lanes. -/
theorem word_toNat {n : Nat} (value : Lanes n) (j : Nat) :
    (Lanes.word value j).toNat =
      (value.getD (4 * j) 0).toNat +
      (value.getD (4 * j + 1) 0).toNat * 256 +
      (value.getD (4 * j + 2) 0).toNat * 65536 +
      (value.getD (4 * j + 3) 0).toNat * 16777216 := by
  simp only [Lanes.word, BitVec.toNat_cast, fromLEBytes_toNat, List.foldr_cons, List.foldr_nil]
  omega

/-- Taking a little-endian byte is shifting down and keeping eight bits. -/
theorem word_byte_eq (word : BitVec 32) (i : Nat) :
    word.toLEBytes[i]! = (word >>> (8 * i)).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  have byteBit := BitVec.testBit_getElem!_toLEBytes word i bit hb
  change (word.toLEBytes[i]!).getLsbD bit = _ at byteBit
  rw [byteBit,
    BitVec.getElem!_eq_testBit_toNat, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [decide_eq_true hb, Bool.true_and, BitVec.testBit_toNat]

/-- The natural number carried by one little-endian byte. -/
theorem word_byte_toNat (word : BitVec 32) (i : Nat) :
    (word.toLEBytes[i]!).toNat = word.toNat / 2 ^ (8 * i) % 256 := by
  rw [word_byte_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- An in-bounds defaulted lookup agrees with direct lane lookup. -/
theorem getD_lane {n : Nat} (value : Lanes n) (i : Nat) (hi : i < n) (fallback : BitVec 8) :
    value.getD i fallback = value[i] := by
  rw [Vector.getD, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getD_getElem?,
    dite_eq_left hi]

/-- The bytes of a vector word are its four consecutive lanes. -/
theorem word_byte {n : Nat} (value : Lanes n) (group i : Nat) (hi : i < 4)
    (room : 4 * group + i < n) :
    (Lanes.word value group).toLEBytes[i]! = value[4 * group + i] := by
  rw [← getD_lane value (4 * group + i) room 0]
  apply BitVec.eq_of_toNat_eq
  rw [word_byte_toNat, word_toNat]
  have b0 := (value.getD (4 * group) 0).isLt
  have b1 := (value.getD (4 * group + 1) 0).isLt
  have b2 := (value.getD (4 * group + 2) 0).isLt
  have b3 := (value.getD (4 * group + 3) 0).isLt
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases positions with rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    omega
  all_goals omega

/-- AND distributes over selecting a byte from a word. -/
theorem word_byte_and (left right : BitVec 32) (i : Nat) :
    (left &&& right).toLEBytes[i]! = left.toLEBytes[i]! &&& right.toLEBytes[i]! := by
  simp only [word_byte_eq, BitVec.ushiftRight_and_distrib, BitVec.setWidth_and]

/-- OR distributes over selecting a byte from a word. -/
theorem word_byte_or (left right : BitVec 32) (i : Nat) :
    (left ||| right).toLEBytes[i]! = left.toLEBytes[i]! ||| right.toLEBytes[i]! := by
  simp only [word_byte_eq, BitVec.ushiftRight_or_distrib, BitVec.setWidth_or]

/-- An aligned field mask keeps the selected low bits of the shifted value. -/
theorem mask_at (word width shift : Nat) :
    word &&& ((2 ^ width - 1) <<< shift) = ((word >>> shift) % 2 ^ width) <<< shift := by
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases below : bit < shift
  · simp [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.not_le_of_lt below]
  · have available : shift ≤ bit := by omega
    simp [Nat.testBit_and, Nat.testBit_shiftLeft, available, Nat.testBit_shiftRight, Bool.and_comm]

/-- The four masked shift fields of the SIMD encoder, in output order. -/
def encodeWord (word : BitVec 32) : BitVec 32 :=
  let first := (word >>> 18) &&& 0x3f#32
  let second := (word >>> 4) &&& 0x3f00#32
  let third := (word <<< 10) &&& 0x003f0000#32
  let fourth := (word <<< 24) &&& 0x3f000000#32
  (first ||| second) ||| (third ||| fourth)

/-- The SIMD decoder combines four valid sextets in little-endian lanes. -/
def decodeWord (word : BitVec 32) : BitVec 32 :=
  let first := (word &&& 0x3f#32) <<< 18
  let second := (word &&& 0x3f00#32) <<< 4
  let third := (word >>> 10) &&& 0x0fc0#32
  let fourth := word >>> 24
  (first ||| second) ||| (third ||| fourth)


end JsonProtoSpec.Base64.Simd
