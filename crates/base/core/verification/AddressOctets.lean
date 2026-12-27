module

public import FictionetCore

@[expose] public section

/-! # An address's octets and the number they spell

`fictionet_core::Address` holds an address as the octets an IP header
carries (`V4 : Array U8 4`, `V6 : Array U8 16`). Code that does arithmetic
on an address reads the number those octets spell big-endian
(`u32::from_be_bytes`, `u128::from_be_bytes`), and `Address::v4` and
`Address::v6` build an address from such a number (`to_be_bytes`). These
are the facts the proofs about addresses need: the number determines the
octets, building from a number reads that number back, and the number read
from octets builds the same octets.
-/

open Aeneas Aeneas.Std Result

namespace AddressOctets

/-- Two lists of octets of one length whose little-endian bit vectors have
the same bits are the same list. -/
theorem fromLEBytes_inj {l1 l2 : List Byte} (hl : l1.length = l2.length)
    (h : ∀ j, (BitVec.fromLEBytes l1).toNat.testBit j = (BitVec.fromLEBytes l2).toNat.testBit j) :
    l1 = l2 := by
  apply List.ext_getElem hl
  intro i h1 h2
  rw [Byte.eq_iff]
  intro k hk
  have e := h (8 * i + k)
  rw [← BitVec.getElem!_eq_testBit_toNat, ← BitVec.getElem!_eq_testBit_toNat,
    BitVec.fromLEBytes_getElem!, BitVec.fromLEBytes_getElem!] at e
  have e1 : (8 * i + k) / 8 = i := by omega
  have e2 : (8 * i + k) % 8 = k := by omega
  rw [e1, e2] at e
  rw [List.Inhabited_getElem_eq_getElem! l1 i h1, List.Inhabited_getElem_eq_getElem! l2 i h2]
  exact e

/-- The same for big-endian, read as the number the octets spell. -/
theorem fromBEBytes_inj {l1 l2 : List Byte} (hl : l1.length = l2.length)
    (h : (BitVec.fromBEBytes l1).toNat = (BitVec.fromBEBytes l2).toNat) : l1 = l2 := by
  have hr : l1.reverse = l2.reverse := by
    apply fromLEBytes_inj (by simp only [List.length_reverse, hl])
    intro j
    have := congrArg (fun n => Nat.testBit n j) h
    simp only [BitVec.fromBEBytes, BitVec.toNat_cast] at this
    exact this
  have := congrArg List.reverse hr
  simp only [List.reverse_reverse] at this
  exact this

/-- Octets of one length are equal when the numbers they spell are. -/
theorem bytes_eq {n : Usize} (a b : Std.Array U8 n)
    (h : (BitVec.fromBEBytes (a.val.map U8.bv)).toNat = (BitVec.fromBEBytes (b.val.map U8.bv)).toNat) :
    a = b := by
  apply (Std.Array.eq_iff a b).mpr
  have hm := fromBEBytes_inj (by simp only [List.length_map, Std.Array.property]) h
  exact List.map_injective_iff.mpr (fun x y hxy => (UScalar.eq_equiv_bv_eq x y).mpr hxy) hm

/-- `u32::from_be_bytes` is one to one. -/
theorem u32_from_be_bytes_inj (a b : Std.Array U8 4#usize)
    (h : core.num.U32.from_be_bytes a = core.num.U32.from_be_bytes b) : a = b := by
  apply bytes_eq
  have := congrArg (fun x : U32 => x.bv.toNat) h
  unfold core.num.U32.from_be_bytes at this
  exact this

/-- `u128::from_be_bytes` is one to one. -/
theorem u128_from_be_bytes_inj (a b : Std.Array U8 16#usize)
    (h : core.num.U128.from_be_bytes a = core.num.U128.from_be_bytes b) : a = b := by
  apply bytes_eq
  have := congrArg (fun x : U128 => x.bv.toNat) h
  unfold core.num.U128.from_be_bytes at this
  exact this

/-- The number a list of octets spells little-endian depends only on the
list. -/
theorem le_toNat {l1 l2 : List Byte} (h : l1 = l2) :
    (BitVec.fromLEBytes l1).toNat = (BitVec.fromLEBytes l2).toNat := by
  subst h; rfl

/-- The number a list of octets spells big-endian depends only on the list. -/
theorem be_toNat {l1 l2 : List Byte} (h : l1 = l2) :
    (BitVec.fromBEBytes l1).toNat = (BitVec.fromBEBytes l2).toNat := by
  subst h; rfl

/-- `fromBEBytes` reads back the number `toBEBytes` wrote, as numbers. -/
theorem fromBEBytes_toBEBytes_toNat {w : Nat} (b : BitVec w) :
    (BitVec.fromBEBytes b.toBEBytes).toNat = b.toNat := by
  have hbe : (BitVec.fromBEBytes b.toBEBytes).toNat =
      (BitVec.fromLEBytes b.toBEBytes.reverse).toNat := rfl
  have hrev : b.toBEBytes.reverse = b.toLEBytes := by
    simp only [BitVec.toBEBytes, List.reverse_reverse]
  rw [hbe, le_toNat hrev]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← BitVec.getElem!_eq_testBit_toNat, ← BitVec.getElem!_eq_testBit_toNat,
    BitVec.fromLEBytes_getElem!,
    BitVec.toLEBytes_getElem!_testBit b (j / 8) (j % 8) (Nat.mod_lt j (by decide)),
    Nat.div_add_mod]

/-- The octets `to_be_bytes` gives, as bit vectors, are `toBEBytes`'s. -/
theorem map_bv_mk (l : List Byte) : List.map U8.bv (List.map (@UScalar.mk UScalarTy.U8) l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons]
    rw [ih]

/-- `u32::from_be_bytes` reads back the number `to_be_bytes` wrote. -/
theorem u32_from_to (x : U32) : core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  apply BitVec.eq_of_toNat_eq
  have hv : (core.num.U32.to_be_bytes x).val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
    unfold core.num.U32.to_be_bytes
    exact Std.Array.from_val _ _
  have hf : (core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x)).bv.toNat =
      (BitVec.fromBEBytes ((core.num.U32.to_be_bytes x).val.map U8.bv)).toNat := rfl
  rw [hf, be_toNat (l2 := x.bv.toBEBytes) (by rw [hv]; exact map_bv_mk _)]
  exact fromBEBytes_toBEBytes_toNat _

/-- `u128::from_be_bytes` reads back the number `to_be_bytes` wrote. -/
theorem u128_from_to (x : U128) :
    core.num.U128.from_be_bytes (core.num.U128.to_be_bytes x) = x := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  apply BitVec.eq_of_toNat_eq
  have hv : (core.num.U128.to_be_bytes x).val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
    unfold core.num.U128.to_be_bytes
    exact Std.Array.from_val _ _
  have hf : (core.num.U128.from_be_bytes (core.num.U128.to_be_bytes x)).bv.toNat =
      (BitVec.fromBEBytes ((core.num.U128.to_be_bytes x).val.map U8.bv)).toNat := rfl
  rw [hf, be_toNat (l2 := x.bv.toBEBytes) (by rw [hv]; exact map_bv_mk _)]
  exact fromBEBytes_toBEBytes_toNat _

/-- `u32::to_be_bytes` writes back the octets `from_be_bytes` read. -/
theorem u32_to_from (a : Std.Array U8 4#usize) : core.num.U32.to_be_bytes (core.num.U32.from_be_bytes a) = a :=
  u32_from_be_bytes_inj _ _ (u32_from_to _)

/-- `u128::to_be_bytes` writes back the octets `from_be_bytes` read. -/
theorem u128_to_from (a : Std.Array U8 16#usize) : core.num.U128.to_be_bytes (core.num.U128.from_be_bytes a) = a :=
  u128_from_be_bytes_inj _ _ (u128_from_to _)

end AddressOctets
