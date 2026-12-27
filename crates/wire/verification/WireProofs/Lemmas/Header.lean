module

public import FictionetCore
public import FictionetNetwork
public import NetworkSpec
public import WirePrelude
public import AddressOctets

@[expose] public section

/-! # Header conversions and big-endian byte lemmas

Pure conversions between Aeneas `U8` / `Address` values and `NetworkSpec`
bytes and addresses, plus big-endian natural arithmetic helpers used by
`WireProofs.Effect.Header.Destination`.
-/

open Aeneas Aeneas.Std
open fictionet_core

namespace NetHeader

/-- The translation's octets as the spec's. -/
def specBytes (l : List U8) : NetworkSpec.Bytes := l.map (fun b => UInt8.ofBitVec b.bv)

/-- The translation's address as the spec's: the number its octets spell. -/
def specAddress : fictionet_core.addresses.Address → NetworkSpec.Address
  | .V4 v => .v4 (core.num.U32.from_be_bytes v).val
  | .V6 v => .v6 (core.num.U128.from_be_bytes v).val

theorem specByte_toNat (b : U8) : (UInt8.ofBitVec b.bv).toNat = b.val := rfl

theorem length_specBytes (l : List U8) : (specBytes l).length = l.length := by
  simp [specBytes]

theorem byte_specBytes (l : List U8) (i : Nat) (h : i < l.length) :
    NetworkSpec.byte (specBytes l) i = l[i].val := by
  simp [NetworkSpec.byte, specBytes, List.getElem?_eq_getElem h]

theorem number_specBytes (l : List U8) (start count : Nat) :
    NetworkSpec.number (specBytes l) start count = Wire.beNat ((l.drop start).take count) := by
  simp only [NetworkSpec.number, specBytes, ← List.map_drop, ← List.map_take, List.foldl_map,
    Wire.beNat]
  rfl

/-- The byte at `start + k` extends the number read from `start`. -/
theorem beNat_take_succ (l : List U8) (start k : Nat) (h : start + k < l.length) :
    Wire.beNat ((l.drop start).take (k + 1)) =
      Wire.beNat ((l.drop start).take k) * 256 + l[start + k].val := by
  have hk : k < (l.drop start).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, Wire.beNat_append_byte]
  simp

theorem beNat_take_lt (l : List U8) (start k : Nat) :
    Wire.beNat ((l.drop start).take k) < 256 ^ k := by
  have h := Wire.beNat_lt ((l.drop start).take k)
  have hl : ((l.drop start).take k).length ≤ k := List.length_take_le _ _
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hl)

theorem ite_none {α : Type} {c : Prop} [Decidable c] (a : α) (h : ¬ c) :
    none = (if c then some a else none) := by simp [h]

theorem ite_some {α : Type} {c : Prop} [Decidable c] (a : α) (h : c) :
    (if c then some a else none) = some a := by simp [h]

/-- Two bytes from `start`, big-endian. -/
theorem beNat_two (l : List U8) (start : Nat) (h : start + 1 < l.length) :
    Wire.beNat ((l.drop start).take 2) = l[start].val * 256 + l[start + 1].val := by
  have h1 := beNat_take_succ l start 1 (by omega)
  have h0 := beNat_take_succ l start 0 (by omega)
  simp only [List.take_zero, Wire.beNat_nil, zero_mul, zero_add, Nat.add_zero] at h0
  rw [h1, h0]

end NetHeader
