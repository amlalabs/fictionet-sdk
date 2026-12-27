import FictionetProtoLinkPz
import PzBe
import LinkWire

/-! # Link's `fictionet-pz` structs against the spec's octet readers

The derives' theorems (`FictionetProtoLinkPz`, generated) say what each
struct's `read_from_prefix`, `pz_write` and `write_to_prefix` compute, in
terms of the struct's octets. This file joins those octets to the spec's
readers (`Link.byteAt`, `Link.be16At`, `Link.be32At`) and writers
(`Wire.beBytes`). -/

open Aeneas Aeneas.Std Result Wire

namespace LinkPz

/-- The number a big-endian 16-bit field holds. -/
abbrev num16 (x : fictionet_pz.byteorder.U16) : Std.U16 := core.num.U16.from_be_bytes x
/-- The number a big-endian 32-bit field holds. -/
abbrev num32 (x : fictionet_pz.byteorder.U32) : Std.U32 := core.num.U32.from_be_bytes x

theorem getElem!_val (l : Bytes) (i : Nat) :
    (l[i]!).val = Link.byteAt (l.map Link.ofWire) i := by
  rw [LinkWire.byteAt_map]
  simp only [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases l[i]? <;> rfl

/-- The 16-bit field at octet `i`: the spec's `be16At`. -/
theorem be16_at (l : Bytes) (i : Nat) :
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [l[i]!, l[i + 1]!])).val =
      Link.be16At (l.map Link.ofWire) i := by
  rw [Pz.be16_val, getElem!_val, getElem!_val]
  rfl

/-- The 32-bit field at octet `i`: the spec's `be32At`. -/
theorem be32_at (l : Bytes) (i : Nat) :
    (core.num.U32.from_be_bytes
      (Std.Array.make 4#usize [l[i]!, l[i + 1]!, l[i + 2]!, l[i + 3]!])).val =
      Link.be32At (l.map Link.ofWire) i := by
  rw [Pz.be32_val, getElem!_val, getElem!_val, getElem!_val, getElem!_val]
  rfl

/-- A 16-bit field's number is its octets read big-endian. -/
theorem num16_val (x : fictionet_pz.byteorder.U16) : (num16 x).val = beNat x.val := by
  have hl := x.property
  match h : x.val, hl with
  | [a, b], _ =>
    have hx : x = Std.Array.make 2#usize [a, b] := Std.Array.ext _ _ (by simp [h])
    rw [hx, num16, Pz.be16_val]
    simp [beNat]

/-- A 32-bit field's number is its octets read big-endian. -/
theorem num32_val (x : fictionet_pz.byteorder.U32) : (num32 x).val = beNat x.val := by
  have hl := x.property
  match h : x.val, hl with
  | [a, b, c, d], _ =>
    have hx : x = Std.Array.make 4#usize [a, b, c, d] := Std.Array.ext _ _ (by simp [h])
    rw [hx, num32, Pz.be32_val]
    simp [beNat]

/-- A 16-bit field's octets are `beBytes 2` of its number. -/
theorem bytes16 (x : fictionet_pz.byteorder.U16) : x.val = beBytes 2 (num16 x).val := by
  rw [num16_val]
  have := beBytes_beNat x.val
  have h2 : x.val.length = 2 := by simp
  rw [h2] at this
  exact this.symm

/-- A 32-bit field's octets are `beBytes 4` of its number. -/
theorem bytes32 (x : fictionet_pz.byteorder.U32) : x.val = beBytes 4 (num32 x).val := by
  rw [num32_val]
  have := beBytes_beNat x.val
  have h4 : x.val.length = 4 := by simp
  rw [h4] at this
  exact this.symm

/-- `to_be_bytes` writes `beBytes 2`. -/
theorem to_be16 (n : Std.U16) : (core.num.U16.to_be_bytes n).val = beBytes 2 n.val := by
  rw [bytes16, num16, Pz.be16_from_to]

/-- `to_be_bytes` writes `beBytes 4`. -/
theorem to_be32 (n : Std.U32) : (core.num.U32.to_be_bytes n).val = beBytes 4 n.val := by
  rw [bytes32, num32, Pz.be32_from_to]

@[simp] theorem num16_to (n : Std.U16) : num16 (core.num.U16.to_be_bytes n) = n :=
  Pz.be16_from_to n
@[simp] theorem num32_to (n : Std.U32) : num32 (core.num.U32.to_be_bytes n) = n :=
  Pz.be32_from_to n

/-- `read_from_prefix` on a slice: `Err` below `N` octets, else the struct
the first `N` give and the rest. -/
theorem readOf_eq {T : Type} (N : Usize) (f : Std.Array U8 N → T) (s : Slice U8) :
    Pz.readOf N f s = if h : s.val.length < N.val then .Err ()
      else .Ok (f (Pz.headOf N s (by simpa [Slice.length] using h)), s.drop N) := by
  unfold Pz.readOf
  by_cases h : s.val.length < N.val
  · simp [h]
  · simp [h]

/-- The octet at `i` as the spec's octet. -/
theorem ofWire_getElem! (l : Bytes) (i : Nat) : Link.ofWire l[i]! = (l.map Link.ofWire).getD i 0 := by
  simp only [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem drop_getElem! (l : Bytes) (k i : Nat) : (l.drop k)[i]! = l[k + i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem ofWire_getD (o : Option U8) : Link.ofWire (o.getD default) = (o.map Link.ofWire).getD 0 := by
  cases o <;> rfl

end LinkPz
