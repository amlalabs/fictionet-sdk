module

public import SimdSpec.Mask
public import SimdSpec.Words

@[expose] public section

/-!
Value semantics for the instruction forms used by the SIMD wrappers. Each entry
transcribes the relevant operation from the vendor's instruction documentation.
The theorems compare the transcriptions with the lane definitions.

* [Intel SDM Vol. 2B, M–U](https://www.intel.com/content/dam/www/public/us/en/documents/manuals/64-ia-32-architectures-software-developer-vol-2b-manual.pdf)
* [Arm Instruction Set Reference Guide](https://documentation-service.arm.com/static/6245c734b059dc5ff9a8bdab)
-/

namespace SimdSpec.Published

/-- The PAND or AND applied to both hardware shuffle indices. -/
def lowNibbles (index : Lanes 16) : Lanes 16 :=
  Lanes.and index (Lanes.splat 16 15#8)

/-- Intel SDM Vol. 2B p. 4-413, PSHUFB, 128-bit operation. An index's top bit
selects zero, otherwise its low nibble selects a byte from the table. -/
def pshufb (table control : Lanes 16) : Lanes 16 :=
  Vector.ofFn fun i =>
    if control[i].getLsbD 7 then 0#8
    else table.getD (control[i].extractLsb' 0 4).toNat 0#8

/-- Pack a prefix of the source's most significant lane bits. -/
def copyHighBits (bytes : Lanes 16) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    copyHighBits bytes k + if (bytes.getD k 0).getLsbD 7 then 2 ^ k else 0

/-- Intel SDM Vol. 2B p. 4-338, PMOVMSKB, 128-bit source and 32-bit destination.
Copy the high bit of source byte `i` to destination bit `i`, leaving bits
16 through 31 zero. -/
def pmovmskb (bytes : Lanes 16) : BitVec 32 :=
  BitVec.ofNat 32 (copyHighBits bytes 16)

/-- Intel SDM Vol. 2B pp. 4-398–4-401, POR, 128-bit operation.
Each destination bit is the logical OR of the two source bits. -/
def por (left right : BitVec 128) : BitVec 128 :=
  left ||| right

/-- Lane zero occupies the least significant eight bits. -/
def registerLanes (value : BitVec 128) : Lanes 16 :=
  Vector.ofFn fun i => value.extractLsb' (8 * i.val) 8

theorem por_or (left right : BitVec 128) :
    registerLanes (por left right) = Lanes.or (registerLanes left) (registerLanes right) := by
  ext i hi
  simp [registerLanes, por, Lanes.or, BitVec.extractLsb'_or]

/-- Intel SDM Vol. 2B pp. 4-436–4-443, PSLLD, 128-bit operation.
The low 64 bits of the count operand select a logical left shift in each
dword. Counts above 31 clear the destination. -/
def pslld (bytes : Lanes 16) (count : BitVec 64) : Lanes 16 :=
  Lanes.mapWords bytes fun word => if 31 < count.toNat then 0#32 else word <<< count.toNat

/-- Intel SDM Vol. 2B pp. 4-460–4-466, PSRLD, 128-bit operation.
The low 64 bits of the count operand select a logical right shift in each
dword. Counts above 31 clear the destination. -/
def psrld (bytes : Lanes 16) (count : BitVec 64) : Lanes 16 :=
  Lanes.mapWords bytes fun word => if 31 < count.toNat then 0#32 else word >>> count.toNat

/-- PSLLD with the wrapper's zero-extended count agrees with the lane
shift, including counts at least 32. -/
theorem pslld_shl32 (bytes : Lanes 16) (count : BitVec 32) :
    pslld bytes (count.setWidth 64) = Lanes.shl32 bytes count.toNat := by
  simp only [pslld, Lanes.shl32, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  congr 1
  funext word
  by_cases beyond : 31 < count.toNat
  · have outside : 32 ≤ count.toNat := by omega
    rw [ite_eq_left beyond, BitVec.shiftLeft_eq_zero outside]
  · rw [ite_eq_right beyond]

/-- PSRLD with the wrapper's zero-extended count agrees with the lane
shift, including counts at least 32. -/
theorem psrld_shr32 (bytes : Lanes 16) (count : BitVec 32) :
    psrld bytes (count.setWidth 64) = Lanes.shr32 bytes count.toNat := by
  simp only [psrld, Lanes.shr32, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  congr 1
  funext word
  by_cases beyond : 31 < count.toNat
  · have outside : 32 ≤ count.toNat := by omega
    rw [ite_eq_left beyond, BitVec.ushiftRight_eq_zero outside]
  · rw [ite_eq_right beyond]

/-- Arm Instruction Set Reference Guide D6.225, TBL, single-register table and 16-byte result.
An unsigned out-of-range index selects zero. -/
def tbl (table index : Lanes 16) : Lanes 16 :=
  Vector.ofFn fun i =>
    if index[i].toNat < 16 then table.getD index[i].toNat 0#8 else 0#8

/-- Arm Instruction Set Reference Guide D6.273, USHR, immediate shift of unsigned byte elements. -/
def ushr (bytes : Lanes n) (amount : Nat) : Lanes n :=
  Vector.ofFn fun i => bytes[i] >>> amount

/-- Arm Instruction Set Reference Guide D6.271, USHL, unsigned byte elements with signed byte counts.
Negative counts shift right. Nonnegative counts shift left. -/
def ushl (bytes shifts : Lanes n) : Lanes n :=
  Vector.ofFn fun i =>
    let count := shifts[i].toInt
    if count < 0 then bytes[i] >>> (-count).toNat
    else bytes[i] <<< count.toNat

/-- The natural-number sum before ADDV narrows its result. -/
def byteSum (read : Nat → BitVec 8) : Nat → Nat
  | 0 => 0
  | k + 1 => byteSum read k + (read k).toNat

/-- Arm Instruction Set Reference Guide D6.6, ADDV, eight byte elements. Sum the elements and keep
the low byte of the sum. -/
def addv (bytes : Lanes 8) : BitVec 8 :=
  BitVec.ofNat 8 (byteSum (fun i => bytes.getD i 0) 8)

/-- Eight consecutive lanes from the low or high register half. -/
def half (bytes : Lanes 16) (offset : Nat) : Lanes 8 :=
  Vector.ofFn fun i => bytes.getD (offset + i.val) 0

/-- Extract lane high bits and position them within each register half. -/
def weightedTopBits (bytes : Lanes 16) : Lanes 16 :=
  ushl (ushr bytes 7) (Vector.ofFn fun i => BitVec.ofNat 8 (i.val % 8))

/-- The Arm mask body shifts each high bit to its position in its half,
reduces each half to a byte and joins the two bytes in lane order. -/
def armMask (bytes : Lanes 16) : Nat :=
  let packed := weightedTopBits bytes
  (addv (half packed 0)).toNat ||| ((addv (half packed 8)).toNat <<< 8)

private theorem noZeroingBit (byte : BitVec 8) :
    (byte &&& 15#8).getLsbD 7 = false := by
  revert byte
  decide

private theorem extractMaskedNibble (byte : BitVec 8) :
    ((byte &&& 15#8).extractLsb' 0 4).toNat = (byte &&& 15#8).toNat := by
  revert byte
  decide

private theorem maskedIndexInRange (byte : BitVec 8) :
    (byte &&& 15#8).toNat < 16 := by
  revert byte
  decide

/-- Masking the indices before PSHUFB gives the abstract shuffle. -/
theorem pshufb_shuffle (table index : Lanes 16) :
    pshufb table (lowNibbles index) = Lanes.shuffle table index := by
  apply Vector.ext
  intro i hi
  have block : i / 16 = 0 := Nat.div_eq_of_lt hi
  simp only [pshufb, lowNibbles, Lanes.and, Lanes.splat, Lanes.shuffle, Fin.getElem_fin,
    Vector.getElem_ofFn, Vector.getElem_replicate, block, Nat.zero_mul,
    Nat.zero_add, noZeroingBit, extractMaskedNibble, Bool.false_eq_true, ite_false]

/-- Masking the indices before TBL gives the abstract shuffle. -/
theorem tbl_shuffle (table index : Lanes 16) :
    tbl table (lowNibbles index) = Lanes.shuffle table index := by
  apply Vector.ext
  intro i hi
  have block : i / 16 = 0 := Nat.div_eq_of_lt hi
  simp only [tbl, lowNibbles, Lanes.and, Lanes.splat, Lanes.shuffle, Fin.getElem_fin,
    Vector.getElem_ofFn, Vector.getElem_replicate, block, Nat.zero_mul, Nat.zero_add,
    ite_eq_left (maskedIndexInRange (index[i]))]

private theorem highBit (byte : BitVec 8) :
    (if byte.getLsbD 7 then 1 else 0) = (byte >>> 7).toNat := by
  revert byte
  decide

private theorem copyHighBits_eq (bytes : Lanes 16) (k : Nat) :
    copyHighBits bytes k = Lanes.maskPrefix bytes k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copyHighBits, Lanes.maskPrefix, ih, ← highBit]
    cases (bytes.getD k 0).getLsbD 7 <;> simp

/-- The zero-extended PMOVMSKB result is the abstract lane mask. -/
theorem pmovmskb_mask (bytes : Lanes 16) :
    (pmovmskb bytes).toNat = Lanes.mask bytes := by
  rw [pmovmskb, BitVec.toNat_ofNat, copyHighBits_eq, Lanes.mask]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (Lanes.maskPrefix_lt_pow bytes 16) (by decide)

private theorem weighted_lane (bytes : Lanes 16) (i : Nat) (hi : i < 16) :
    (weightedTopBits bytes)[i].toNat = (bytes[i] >>> 7).toNat * 2 ^ (i % 8) := by
  have small : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have countNat : (BitVec.ofNat 8 (i % 8)).toNat = i % 8 :=
    Nat.mod_eq_of_lt (by omega)
  have countInt : (BitVec.ofNat 8 (i % 8)).toInt = (i % 8 : Nat) := by
    rw [BitVec.toInt_eq_toNat_of_lt, countNat]
    rw [countNat]
    omega
  have inputBound : bytes[i].toNat < 256 := bytes[i].isLt
  have topBound : (bytes[i] >>> 7).toNat ≤ 1 := by
    simp [BitVec.toNat_ushiftRight]
    omega
  have powerBound : 2 ^ (i % 8) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  have nonnegative : ¬ ((i % 8 : Nat) : Int) < 0 := by omega
  simp only [weightedTopBits, ushl, ushr, Vector.getElem_ofFn, Fin.getElem_fin,
    countInt, ite_eq_right nonnegative, Int.toNat_natCast, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  have := Nat.mul_le_mul_right (2 ^ (i % 8)) topBound
  omega

private theorem getD_inside (bytes : Lanes n) (i : Nat) (hi : i < n) :
    bytes.getD i 0 = bytes[i] := by
  rw [Vector.getD, _root_.Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
    Vector.getD_getElem?, dite_eq_left hi]

private theorem low_half_lane (bytes : Lanes 16) (i : Nat) (hi : i < 8) :
    ((half (weightedTopBits bytes) 0).getD i 0).toNat =
      (bytes.getD i 0 >>> 7).toNat * 2 ^ i := by
  rw [getD_inside _ i hi]
  simp only [half, Vector.getElem_ofFn, Nat.zero_add]
  have inside : i < 16 := by omega
  rw [getD_inside _ i inside, getD_inside _ i inside,
    weighted_lane bytes i inside, Nat.mod_eq_of_lt hi]

private theorem high_half_lane (bytes : Lanes 16) (i : Nat) (hi : i < 8) :
    ((half (weightedTopBits bytes) 8).getD i 0).toNat =
      (bytes.getD (8 + i) 0 >>> 7).toNat * 2 ^ i := by
  rw [getD_inside _ i hi]
  simp only [half, Vector.getElem_ofFn]
  have inside : 8 + i < 16 := by omega
  rw [getD_inside _ _ inside, getD_inside _ _ inside,
    weighted_lane bytes (8 + i) inside]
  have index : (8 + i) % 8 = i := by omega
  rw [index]

private theorem low_half_sum (bytes : Lanes 16) (k : Nat) (hk : k ≤ 8) :
    byteSum (fun i => (half (weightedTopBits bytes) 0).getD i 0) k =
      Lanes.maskPrefix bytes k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [byteSum, Lanes.maskPrefix, ih (by omega), low_half_lane bytes k (by omega)]

private theorem high_half_sum (bytes : Lanes 16) (k : Nat) (hk : k ≤ 8) :
    Lanes.maskPrefix bytes (8 + k) = Lanes.maskPrefix bytes 8 +
      byteSum (fun i => (half (weightedTopBits bytes) 8).getD i 0) k * 2 ^ 8 := by
  induction k with
  | zero => simp [byteSum]
  | succ k ih =>
    rw [show 8 + (k + 1) = (8 + k) + 1 from rfl, Lanes.maskPrefix, ih (by omega),
      byteSum, high_half_lane bytes k (by omega), Nat.pow_add, Nat.add_mul]
    ac_rfl

private theorem join_sums (low high full : Nat) (lowBound : low < 2 ^ 8)
    (sum : full = low + high * 2 ^ 8) (fullBound : full < 2 ^ 16) :
    low % 2 ^ 8 ||| ((high % 2 ^ 8) <<< 8) = full := by
  have highBound : high < 2 ^ 8 := by omega
  rw [Nat.mod_eq_of_lt lowBound, Nat.mod_eq_of_lt highBound, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt lowBound, Nat.shiftLeft_eq, sum, Nat.add_comm]

private theorem addv_toNat (bytes : Lanes 8) :
    (addv bytes).toNat = byteSum (fun i => bytes.getD i 0) 8 % 2 ^ 8 := by
  rw [addv, BitVec.toNat_ofNat]

/-- USHR, USHL and the two ADDV reductions compute the abstract lane mask.
The byte reductions preserve every bit because the sums are below 256. -/
theorem armMask_mask (bytes : Lanes 16) : armMask bytes = Lanes.mask bytes := by
  have lowEq : byteSum (fun i => (half (weightedTopBits bytes) 0).getD i 0) 8 =
      Lanes.maskPrefix bytes 8 := low_half_sum bytes 8 (by decide)
  have highEq : Lanes.maskPrefix bytes 16 = Lanes.maskPrefix bytes 8 +
      byteSum (fun i => (half (weightedTopBits bytes) 8).getD i 0) 8 * 2 ^ 8 :=
    high_half_sum bytes 8 (by decide)
  have unfolded : armMask bytes =
      (addv (half (weightedTopBits bytes) 0)).toNat |||
        ((addv (half (weightedTopBits bytes) 8)).toNat <<< 8) := rfl
  rw [unfolded, addv_toNat, addv_toNat, Lanes.mask]
  generalize byteSum (fun i => (half (weightedTopBits bytes) 0).getD i 0) 8 = low at lowEq ⊢
  generalize byteSum (fun i => (half (weightedTopBits bytes) 8).getD i 0) 8 = high at highEq ⊢
  have lowBound : low < 2 ^ 8 := by
    rw [lowEq]
    exact Lanes.maskPrefix_lt_pow bytes 8
  have sum : Lanes.maskPrefix bytes 16 = low + high * 2 ^ 8 := by
    rw [highEq, lowEq]
  exact join_sums low high _ lowBound sum (Lanes.maskPrefix_lt_pow bytes 16)

end SimdSpec.Published
