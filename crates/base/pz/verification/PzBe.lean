module

public import PzProofs

@[expose] public section

/-! # Big-endian bytes, proved once per width

The Aeneas library proves only the little-endian round trip. These say
what Rust's `from_be_bytes` and `to_be_bytes` mean: the value is the
octets concatenated, most significant first, and the two invert each other. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result

namespace Pz


/-- Octets, least significant first, as a number. -/
def leNat : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

/-- What the library's `fromLEBytes` means, as a number. No `bv_decide`:
it would add a native-code axiom. -/
theorem fromLE_toNat (l : List (BitVec 8)) : (BitVec.fromLEBytes l).toNat = leNat l := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leNat]
  | cons b l ih =>
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hl : leNat l < 2 ^ (8 * l.length) := by rw [← ih]; exact BitVec.isLt _
    have hW : 8 * (b :: l).length = 8 * l.length + 8 := by simp; ring
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, ih, leNat]
    rw [hW]
    have h1 : b.toNat % 2 ^ (8 * l.length + 8) = b.toNat :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : leNat l % 2 ^ (8 * l.length + 8) = leNat l :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hl (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h3 : leNat l <<< 8 % 2 ^ (8 * l.length + 8) = leNat l <<< 8 := by
      apply Nat.mod_eq_of_lt
      rw [Nat.shiftLeft_eq, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hl (by norm_num)
    rw [h1, h2, h3, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    ring

/-- What `u16::from_be_bytes([a, b])` gives: `a` is the high octet. -/
theorem be16_val (a b : U8) :
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [a, b])).val = a.val * 256 + b.val := by
  unfold core.num.U16.from_be_bytes
  simp only [UScalar.val, BitVec.fromBEBytes]
  rw [BitVec.toNat_cast, BitVec.toNat_cast]
  simp only [Std.Array.make, Std.Array.from_val, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]
  rw [fromLE_toNat]
  simp [leNat]; ring

theorem be32_val (a b c d : U8) :
    (core.num.U32.from_be_bytes (Std.Array.make 4#usize [a, b, c, d])).val =
      ((a.val * 256 + b.val) * 256 + c.val) * 256 + d.val := by
  unfold core.num.U32.from_be_bytes
  simp only [UScalar.val, BitVec.fromBEBytes]
  rw [BitVec.toNat_cast, BitVec.toNat_cast]
  simp only [Std.Array.make, Std.Array.from_val, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]
  rw [fromLE_toNat]
  simp [leNat]; ring

theorem be64_val (a b c d e f g h : U8) :
    (core.num.U64.from_be_bytes (Std.Array.make 8#usize [a, b, c, d, e, f, g, h])).val =
      ((((((a.val * 256 + b.val) * 256 + c.val) * 256 + d.val) * 256 + e.val) * 256 + f.val) * 256
        + g.val) * 256 + h.val := by
  unfold core.num.U64.from_be_bytes
  simp only [UScalar.val, BitVec.fromBEBytes]
  rw [BitVec.toNat_cast, BitVec.toNat_cast]
  simp only [Std.Array.make, Std.Array.from_val, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]
  rw [fromLE_toNat]
  simp [leNat]; ring

/-- Reading back what `to_be_bytes` wrote gives the number. -/
theorem be16_from_to (x : Std.U16) : core.num.U16.from_be_bytes (core.num.U16.to_be_bytes x) = x := by
  rw [UScalar.eq_equiv_bv_eq]
  unfold core.num.U16.from_be_bytes
  simp only [BitVec.fromBEBytes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.toNat_cast]
  have hv : (core.num.U16.to_be_bytes x).val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp only [core.num.U16.to_be_bytes, Std.Array.from_val, UScalarTy.U8_numBits_eq]
  rw [hv]
  simp only [List.map_map, BitVec.toBEBytes]
  have hm : ∀ l : List (BitVec 8), List.map U8.bv (List.map (@UScalar.mk UScalarTy.U8) l) = l := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, ih]
  rw [hm, List.reverse_reverse]
  rw [BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

theorem be32_from_to (x : Std.U32) : core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x := by
  rw [UScalar.eq_equiv_bv_eq]
  unfold core.num.U32.from_be_bytes
  simp only [BitVec.fromBEBytes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.toNat_cast]
  have hv : (core.num.U32.to_be_bytes x).val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp only [core.num.U32.to_be_bytes, Std.Array.from_val, UScalarTy.U8_numBits_eq]
  rw [hv]
  simp only [List.map_map, BitVec.toBEBytes]
  have hm : ∀ l : List (BitVec 8), List.map U8.bv (List.map (@UScalar.mk UScalarTy.U8) l) = l := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, ih]
  rw [hm, List.reverse_reverse]
  rw [BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

theorem be64_from_to (x : Std.U64) : core.num.U64.from_be_bytes (core.num.U64.to_be_bytes x) = x := by
  rw [UScalar.eq_equiv_bv_eq]
  unfold core.num.U64.from_be_bytes
  simp only [BitVec.fromBEBytes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.toNat_cast]
  have hv : (core.num.U64.to_be_bytes x).val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp only [core.num.U64.to_be_bytes, Std.Array.from_val, UScalarTy.U8_numBits_eq]
  rw [hv]
  simp only [List.map_map, BitVec.toBEBytes]
  have hm : ∀ l : List (BitVec 8), List.map U8.bv (List.map (@UScalar.mk UScalarTy.U8) l) = l := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, ih]
  rw [hm, List.reverse_reverse]
  rw [BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

end Pz
