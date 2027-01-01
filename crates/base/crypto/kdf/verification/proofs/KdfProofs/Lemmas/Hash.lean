import KdfProofs.Top.Obligations
import Entropy

/-! # Shared helpers for the hash proofs

Word conversions between Aeneas's `U32`/`U64`/`U128` scalars and the spec's
`UInt32`/`UInt64`, block splitting (`chunks`), and big-endian byte helpers
shared by the SHA-256, SHA-384, and SHA-512 proofs.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs.Hash

open CryptoSpec
open EntropyProofs (uint32Of uint32Of_wrapping_add uint32Of_xor uint32Of_eq_ofNat)

/-! ## 32-bit word helpers -/

theorem uint32Of_and (x y : U32) : uint32Of (x &&& y) = uint32Of x &&& uint32Of y := rfl
theorem uint32Of_or (x y : U32) : uint32Of (x ||| y) = uint32Of x ||| uint32Of y := rfl
theorem uint32Of_not (x : U32) : uint32Of (~~~ x) = ~~~ uint32Of x := rfl

/-- `U32::rotate_right` by 1 to 31 is `CryptoSpec.Sha256.rotr`. -/
theorem uint32Of_rotate_right (x r : U32) (h0 : 0 < r.val) (h : r.val < 32) :
    uint32Of (core.num.U32.rotate_right x r) = Sha256.rotr (uint32Of x) (uint32Of r) := by
  apply UInt32.toBitVec_inj.mp
  simp only [uint32Of, Sha256.rotr, core.num.U32.rotate_right, UScalar.rotate_right,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_sub]
  rw [BitVec.rotateRight_def]
  have hr : r.bv.toNat = r.val := rfl
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  show (x.bv >>> _ ||| x.bv <<< _) = _
  simp only [UScalarTy.U32_numBits_eq, BitVec.toNat_umod, BitVec.toNat_sub, hr]
  congr 2
  simp
  omega

/-- Logical right shift on `U32` matches `UInt32` right shift. -/
theorem uint32Of_shr (x r : U32) (k : Nat) (hk : k < 32) (hv : r.val = x.val >>> k) :
    uint32Of r = uint32Of x >>> UInt32.ofNat k := by
  apply UInt32.toNat_inj.mp
  rw [EntropyProofs.toNat_uint32Of, hv, UInt32.toNat_shiftRight, EntropyProofs.toNat_uint32Of]
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    rw [UInt32.toNat_ofNat']
    omega
  rw [hk32]

/-! ## 64-bit word helpers -/

/-- A Rust `u64` as the `UInt64` the crypto spec computes with. -/
def uint64Of (x : U64) : UInt64 := UInt64.ofBitVec x.bv

theorem toNat_uint64Of (x : U64) : (uint64Of x).toNat = x.val := rfl

theorem uint64Of_eq_ofNat (x : U64) : uint64Of x = UInt64.ofNat x.val := by
  apply UInt64.toNat_inj.mp
  rw [toNat_uint64Of, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)]

theorem uint64Of_wrapping_add (x y : U64) :
    uint64Of (core.num.U64.wrapping_add x y) = uint64Of x + uint64Of y := rfl

theorem uint64Of_xor (x y : U64) : uint64Of (x ^^^ y) = uint64Of x ^^^ uint64Of y := rfl
theorem uint64Of_and (x y : U64) : uint64Of (x &&& y) = uint64Of x &&& uint64Of y := rfl
theorem uint64Of_or (x y : U64) : uint64Of (x ||| y) = uint64Of x ||| uint64Of y := rfl
theorem uint64Of_not (x : U64) : uint64Of (~~~ x) = ~~~ uint64Of x := rfl

/-- `u64::from` on a `u8` is the zero-extending cast `as u64`. -/
theorem from_u8_u64 (x : U8) : core.convert.num.FromU64U8.from x = UScalar.cast .U64 x := rfl

/-- `U64::rotate_right` by 1 to 63 is `CryptoSpec.Sha512.rotr`. -/
theorem uint64Of_rotate_right (x : U64) (r : U32) (h0 : 0 < r.val) (h : r.val < 64) :
    uint64Of (core.num.U64.rotate_right x r) = Sha512.rotr (uint64Of x) (UInt64.ofNat r.val) := by
  apply UInt64.toBitVec_inj.mp
  simp only [uint64Of, Sha512.rotr, core.num.U64.rotate_right, UScalar.rotate_right,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub]
  rw [BitVec.rotateRight_def]
  have hr : (UInt64.ofNat r.val).toBitVec.toNat = r.val := by
    change (UInt64.ofNat r.val).toNat = r.val
    rw [UInt64.toNat_ofNat']
    omega
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  show (x.bv >>> _ ||| x.bv <<< _) = _
  simp only [UScalarTy.U64_numBits_eq, BitVec.toNat_umod, BitVec.toNat_sub, hr]
  congr 2
  simp
  omega

/-- Logical right shift on `U64` matches `UInt64` right shift. -/
theorem uint64Of_shr (x r : U64) (k : Nat) (hk : k < 64) (hv : r.val = x.val >>> k) :
    uint64Of r = uint64Of x >>> UInt64.ofNat k := by
  apply UInt64.toNat_inj.mp
  rw [toNat_uint64Of, hv, UInt64.toNat_shiftRight, toNat_uint64Of]
  have hk64 : (UInt64.ofNat k).toNat % 64 = k := by
    rw [UInt64.toNat_ofNat']
    omega
  rw [hk64]

/-! ## Word loading and big-endian bytes -/

theorem word32_val (b0 b1 b2 b3 : U8) :
    (b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val) < 2 ^ 32 ∧
      UInt32.ofNat (b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val) =
        word32 [b0, b1, b2, b3] := by
  have h0 := Wire.val_lt b0
  have h1 := Wire.val_lt b1
  have h2 := Wire.val_lt b2
  have h3 := Wire.val_lt b3
  refine ⟨by omega, ?_⟩
  have hb : Wire.beNat [b0, b1, b2, b3] =
      b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val := by
    simp only [Wire.beNat, List.foldl_cons, List.foldl_nil]
    omega
  rw [show word32 [b0, b1, b2, b3] = (Wire.beNat [b0, b1, b2, b3]).toUInt32 from rfl, hb]

theorem word64_val (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    let hi := b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val
    let lo := b4.val * 16777216 + b5.val * 65536 + b6.val * 256 + b7.val
    hi * 4294967296 + lo < 2 ^ 64 ∧
      UInt64.ofNat (hi * 4294967296 + lo) = word64 [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := Wire.val_lt b0; have h1 := Wire.val_lt b1
  have h2 := Wire.val_lt b2; have h3 := Wire.val_lt b3
  have h4 := Wire.val_lt b4; have h5 := Wire.val_lt b5
  have h6 := Wire.val_lt b6; have h7 := Wire.val_lt b7
  refine ⟨by omega, ?_⟩
  have hb : Wire.beNat [b0, b1, b2, b3, b4, b5, b6, b7] =
      (b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val) * 4294967296 +
      (b4.val * 16777216 + b5.val * 65536 + b6.val * 256 + b7.val) := by
    simp only [Wire.beNat, List.foldl_cons, List.foldl_nil]
    omega
  rw [show word64 [b0, b1, b2, b3, b4, b5, b6, b7] =
    (Wire.beNat [b0, b1, b2, b3, b4, b5, b6, b7]).toUInt64 from rfl, hb]

theorem take_eight_drop (l : List U8) (k : Nat) (h : k + 7 < l.length) :
    (l.drop k).take 8 =
      [l[k]'(by omega), l[k + 1]'(by omega), l[k + 2]'(by omega), l[k + 3]'(by omega),
       l[k + 4]'(by omega), l[k + 5]'(by omega), l[k + 6]'(by omega), l[k + 7]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    have hi : i < 8 := by omega
    rw [List.getElem_take, List.getElem_drop]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl

theorem arr_getD {α : Type} [Inhabited α] (a : _root_.Array α) (i : Nat) (d : α) (h : d = default) :
    a.toList.getD i default = a.getD i d := by
  subst h
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem take_succ_set {α β : Type} (l : List α) (f : α → β) (t : Nat) (x : α) (ht : t < l.length) :
    ((l.set t x).take (t + 1)).map f = (l.take t).map f ++ [f x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using ht)]
  simp [List.take_set_of_le (Nat.le_refl t)]

theorem getElem_of_take_map {α β : Type} [Inhabited β] (l : List α) (f : α → β) (t j : Nat)
    (L : List β) (h : (l.take t).map f = L) (hj : j < t) (hl : t ≤ l.length) :
    f (l[j]'(by omega)) = L.getD j default := by
  rw [← h, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem beBytes_getElem (w n i : Nat) (h : i < w) :
    (Wire.beBytes w n)[i]'(by simp [h]) = Wire.byte (n / 256 ^ (w - 1 - i)) := by
  have := Wire.beBytes_getElem? w n i h
  rw [List.getElem?_eq_getElem (by simp [h])] at this
  exact Option.some.inj this

theorem beBytes_mod (w n : Nat) : Wire.beBytes w (n % 256 ^ w) = Wire.beBytes w n := by
  have e := fun (x : Nat) => Wire.beBytes_beNat (Wire.beBytes w x)
  simp only [Wire.length_beBytes, Wire.beNat_beBytes] at e
  rw [← e n, ← e (n % 256 ^ w), Nat.mod_mod]

theorem shiftRight_eq_div (x k : Nat) : x >>> k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k

theorem wordsOut32_succ (i : Nat) (l : List UInt32) :
    wordsOut32 (i + 1) l = wordsOut32 i l ++ Wire.beBytes 4 (l.getD i 0).toNat := by
  simp [wordsOut32, List.range_succ]

theorem wordsOut64_succ (i : Nat) (l : List UInt64) :
    wordsOut64 (i + 1) l = wordsOut64 i l ++ Wire.beBytes 8 (l.getD i 0).toNat := by
  simp [wordsOut64, List.range_succ]

theorem cast_shift32 (x : U32) (k : Nat) (y : U32) (hy : y.val = x.val >>> (8 * k)) :
    UScalar.cast .U8 y = Wire.byte (x.val / 256 ^ k) := by
  rw [cast_u8_of, hy, shiftRight_eq_div, Nat.pow_mul]

theorem cast_shift64 (x : U64) (k : Nat) (y : U64) (hy : y.val = x.val >>> (8 * k)) :
    UScalar.cast .U8 y = Wire.byte (x.val / 256 ^ k) := by
  rw [cast_u8_of, hy, shiftRight_eq_div, Nat.pow_mul]

theorem byte_80 : Wire.byte 0x80 = 128#u8 := by decide

/-! ## Generic block splitting and padding -/

theorem chunks_fuel {n : Nat} (hn : 0 < n) :
    ∀ (fuel : Nat) (l : Wire.Bytes), l.length ≤ fuel → chunks n fuel l = chunks n l.length l := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro l hl
  match fuel, l with
  | f, [] => cases f <;> simp [chunks]
  | 0, _ :: _ => simp at hl
  | f + 1, x :: xs =>
    simp only [chunks, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    congr 1
    have hd : ((x :: xs).drop n).length ≤ xs.length := by simp; omega
    rw [ih f (by omega) _ (by simp at hl; omega), ih xs.length (by simp at hl; omega) _ hd]

theorem chunks_block {n : Nat} (hn : 0 < n) (a b : Wire.Bytes) (ha : a.length = n) :
    chunks n (a ++ b).length (a ++ b) = a :: chunks n b.length b := by
  obtain ⟨c, hc⟩ : ∃ c, (a ++ b).length = c + 1 := ⟨(a ++ b).length - 1, by simp; omega⟩
  have hne : (a ++ b).isEmpty = false := by
    cases a with
    | nil => simp at ha; omega
    | cons _ _ => simp
  rw [hc]
  simp only [chunks, hne, Bool.false_eq_true, ↓reduceIte, List.take_left' ha, List.drop_left' ha]
  rw [chunks_fuel hn _ _ (by simp at hc; omega)]

theorem chunks_append_full {n : Nat} (hn : 0 < n) :
    ∀ (k : Nat) (a b : Wire.Bytes), a.length = n * k →
      chunks n (a ++ b).length (a ++ b) = chunks n a.length a ++ chunks n b.length b := by
  intro k
  induction k with
  | zero => intro a b ha; simp at ha; subst ha; simp [chunks_nil]
  | succ k ih =>
    intro a b ha
    rw [Nat.mul_succ] at ha
    have h1 : (a.take n).length = n := by simp; omega
    have h2 : (a.drop n).length = n * k := by simp; omega
    have ea : a = a.take n ++ a.drop n := (List.take_append_drop n a).symm
    calc chunks n (a ++ b).length (a ++ b)
        = chunks n (a.take n ++ (a.drop n ++ b)).length (a.take n ++ (a.drop n ++ b)) := by
          rw [← List.append_assoc, ← ea]
      _ = a.take n :: chunks n (a.drop n ++ b).length (a.drop n ++ b) := chunks_block hn _ _ h1
      _ = a.take n :: (chunks n (a.drop n).length (a.drop n) ++ chunks n b.length b) := by
          rw [ih _ _ h2]
      _ = chunks n a.length a ++ chunks n b.length b := by
          have := chunks_block hn (a.take n) (a.drop n) h1
          rw [← ea] at this
          rw [this]; rfl

theorem chunks_mdPad_gen (B L : Nat) (hB : 0 < B) (m : Wire.Bytes) :
    let full := B * (m.length / B)
    let p := mdPad B L m
    let tail := m.drop full ++ [128#u8] ++
      List.replicate ((2 * B - L - 1 - m.length % B) % B) 0#u8 ++ Wire.beBytes L (8 * m.length)
    chunks B p.length p =
      chunks B (m.take full).length (m.take full) ++ chunks B tail.length tail := by
  intro full p tail
  have hp : p = m.take full ++ tail := by
    simp only [p, tail, mdPad, byte_80, zeros_eq, List.append_assoc]
    rw [← List.append_assoc (m.take _), List.take_append_drop]
  have hle : full ≤ m.length := Nat.mul_div_le m.length B
  rw [hp, chunks_append_full hB (m.length / B) _ _ (by simp [full]; omega)]

theorem chunks_tail_one_gen (B L : Nat) (hB : L < B) (r : Wire.Bytes) (n : Nat)
    (hr : r.length < B - L) :
    let tail := r ++ [128#u8] ++ List.replicate ((2 * B - L - 1 - r.length) % B) 0#u8 ++
      Wire.beBytes L n
    chunks B tail.length tail =
      [r ++ [128#u8] ++ List.replicate (B - L - 1 - r.length) 0#u8 ++ Wire.beBytes L n] := by
  intro tail
  have hmod : (2 * B - L - 1 - r.length) % B = B - L - 1 - r.length := by
    rw [show 2 * B - L - 1 - r.length = B + (B - L - 1 - r.length) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have htail : tail = r ++ [128#u8] ++ List.replicate (B - L - 1 - r.length) 0#u8 ++
      Wire.beBytes L n := by simp [tail, hmod]
  rw [htail]
  have := chunks_block (n := B) (by omega)
    (r ++ [128#u8] ++ List.replicate (B - L - 1 - r.length) 0#u8 ++ Wire.beBytes L n) []
    (by simp; omega)
  simpa [chunks_nil] using this

theorem chunks_tail_two_gen (B L : Nat) (hB : L < B) (r : Wire.Bytes) (n : Nat)
    (hr : B - L ≤ r.length) (hr' : r.length < B) :
    let tail := r ++ [128#u8] ++ List.replicate ((2 * B - L - 1 - r.length) % B) 0#u8 ++
      Wire.beBytes L n
    chunks B tail.length tail =
      [r ++ [128#u8] ++ List.replicate (B - 1 - r.length) 0#u8,
       List.replicate (B - L) 0#u8 ++ Wire.beBytes L n] := by
  intro tail
  have hmod : (2 * B - L - 1 - r.length) % B = (B - 1 - r.length) + (B - L) := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have htail : tail = (r ++ [128#u8] ++ List.replicate (B - 1 - r.length) 0#u8) ++
      (List.replicate (B - L) 0#u8 ++ Wire.beBytes L n) := by
    simp only [tail, hmod, ← List.replicate_append_replicate, List.append_assoc]
  rw [htail, chunks_block (by omega) _ _ (by simp; omega)]
  have := chunks_block (n := B) (by omega) (List.replicate (B - L) 0#u8 ++ Wire.beBytes L n) []
    (by simp; omega)
  simpa [chunks_nil] using this

end CryptoProofs.Hash
