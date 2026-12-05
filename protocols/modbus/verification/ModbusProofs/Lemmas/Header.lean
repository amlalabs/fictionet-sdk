import FictionetProtoModbusPz
import PzBe
import CodecMeaning.Uint
import CodecMeaning.Emit

/-! # The MBAP header, and the 16-bit fields of every Modbus record

The Modbus records are `fictionet-pz` structs (`protocols/modbus/src/modbus.rs`).
The derive's theorems (`FictionetProtoModbusPz`, generated) say what `pz_read`,
`read_from_prefix` and `pz_write` compute. This file states what the records'
16-bit fields hold, as numbers and as octets, and what reading the MBAP header
from a slice gives. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire CodecMeaning

namespace ModbusHeader

/-- The number a big-endian 16-bit field holds: what `U16::get` gives. -/
abbrev word (x : fictionet_pz.byteorder.U16) : Std.U16 := core.num.U16.from_be_bytes x

/-- The big-endian 16-bit field at octet `k`, as its octets. -/
def arr2 (l : List U8) (k : Nat) : fictionet_pz.byteorder.U16 :=
  Std.Array.make 2#usize [l[k]!, l[k + 1]!]

/-- The big-endian 16-bit field at octet `k`, as a number. -/
def field16 (l : Bytes) (k : Nat) : U16 := uintOf .U16 (beNat ((l.drop k).take 2))

theorem beNat2 (l : Bytes) (k : Nat) : beNat ((l.drop k).take 2) ≤ 65535 := by
  have hn := beNat_lt ((l.drop k).take 2)
  have h2 : ((l.drop k).take 2).length ≤ 2 := by simp
  have : 256 ^ ((l.drop k).take 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by omega) h2
  omega

theorem field16_val (l : Bytes) (k : Nat) :
    (field16 l k).val = beNat ((l.drop k).take 2) := by
  have := beNat2 l k
  rw [field16, uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

/-- A 16-bit field's number is its two octets read big-endian. -/
theorem word_val (x : fictionet_pz.byteorder.U16) : (word x).val = beNat x.val := by
  have hl := x.property
  match h : x.val, hl with
  | [a, b], _ =>
    have hx : x = Std.Array.make 2#usize [a, b] := Std.Array.ext _ _ (by simp [h])
    rw [hx, Pz.be16_val]
    simp [beNat]

theorem arr2_val (l : List U8) (k : Nat) (h : k + 2 ≤ l.length) :
    (arr2 l k).val = (l.drop k).take 2 := by
  obtain ⟨xs, ys, rfl, hxs⟩ : ∃ xs ys, l = xs ++ ys ∧ xs.length = k :=
    ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, by simp; omega⟩
  match ys, h with
  | a :: b :: rest, _ => simp [arr2, hxs]
  | [], h => simp at h; omega
  | [_], h => simp at h; omega

/-- The field at octet `k` of a list long enough holds `field16`. -/
theorem word_arr2 (l : List U8) (k : Nat) (h : k + 2 ≤ l.length) :
    word (arr2 l k) = field16 l k :=
  UScalar.eq_of_val_eq (by rw [word_val, arr2_val l k h, field16_val])

theorem word_arr2_val (l : List U8) (k : Nat) (h : k + 2 ≤ l.length) :
    (word (arr2 l k)).val = beNat ((l.drop k).take 2) := by
  rw [word_arr2 l k h, field16_val]

/-- `U16::get`. -/
theorem get_eq (x : fictionet_pz.byteorder.U16) : fictionet_pz.byteorder.U16.get x = ok (word x) :=
  Pz.u16_get x

/-- A number's two big-endian octets are `beBytes 2` of it. -/
theorem to_be_bytes_val (x : Std.U16) : (core.num.U16.to_be_bytes x).val = beBytes 2 x.val := by
  have h := word_val (core.num.U16.to_be_bytes x)
  simp only [word, Pz.be16_from_to] at h
  rw [h]
  have := beBytes_beNat (core.num.U16.to_be_bytes x).val
  have h2 : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [h2] at this
  exact this.symm

/-- A 16-bit field's octets are `beBytes 2` of its number. -/
theorem field_bytes (x : fictionet_pz.byteorder.U16) : x.val = beBytes 2 (word x).val := by
  rw [word_val]
  have := beBytes_beNat x.val
  have h2 : x.val.length = 2 := by simp
  rw [h2] at this
  exact this.symm

/-- The header in the first 7 octets: three big-endian 16-bit fields and the unit. -/
def headerValue (l : List U8) : modbus.Header :=
  ⟨arr2 l 0, arr2 l 2, arr2 l 4, l[6]!⟩

theorem ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (7#usize).val) :
    modbus.Header.ofBytes (Pz.headOf 7#usize s h) = headerValue s.val := by
  simp [modbus.Header.ofBytes, headerValue, arr2, Pz.headOf_val]

/-- `read_from_prefix` on every slice: nothing below 7 octets, else the
header of the first 7 and the rest. -/
theorem header_read (s : Slice U8) :
    modbus.Header.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 7 then .Err () else .Ok (headerValue s.val, s.drop 7#usize)) := by
  rw [modbus.Header.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h7 : s.val.length < 7
  · have : s.length < (7#usize).val := by simpa [Slice.length] using h7
    simp [h7]
  · have h7' : ¬ s.length < (7#usize).val := by simpa [Slice.length] using h7
    simp only [h7', ↓reduceDIte, h7, ↓reduceIte, ofBytes_headOf]

/-- `Header::new`: the three numbers in network order, and the unit. -/
theorem new_eq (t p l : Std.U16) (u : U8) :
    modbus.Header.new t p l u = ok ⟨core.num.U16.to_be_bytes t, core.num.U16.to_be_bytes p,
      core.num.U16.to_be_bytes l, u⟩ := by
  simp [modbus.Header.new, Pz.u16_new]

/-- The octets `pz_write` gives for the header of three numbers and a unit. -/
theorem new_bytes (t p l : Std.U16) (u : U8) :
    modbus.Header.bytes ⟨core.num.U16.to_be_bytes t, core.num.U16.to_be_bytes p,
      core.num.U16.to_be_bytes l, u⟩ =
      beBytes 2 t.val ++ (beBytes 2 p.val ++ (beBytes 2 l.val ++ [u])) := by
  simp only [modbus.Header.bytes, to_be_bytes_val]

/-- A 16-bit field is two octets. -/
theorem two (x : fictionet_pz.byteorder.U16) : ∃ a b, x.val = [a, b] := by
  have hl := x.property
  match x.val, hl with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- The emitter `PutArray::new(a)` builds writes the octets of `a`. -/
theorem put_writes {N : Usize} (a : Std.Array U8 N) (W : Bytes) (h : a.val = W) :
    Writes (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit N) { bytes := a, «at» := 0#usize } W :=
  h ▸ putArray_writes a _ rfl

/-- `PutArray::new(a)`, returned in `Some`, writes the octets of `a`. -/
theorem put_some {N : Usize} (a : Std.Array U8 N) (W : Bytes) (h : a.val = W) :
    ∃ e, (do let pa ← fictionet_codec.emit.PutArray.new a; ok (some pa)) = ok (some e) ∧
      Writes (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit N) e W := by
  simp only [fictionet_codec.emit.PutArray.new, bind_ok]
  exact ⟨_, rfl, put_writes a W h⟩

#print axioms put_some
#print axioms put_writes
#print axioms word_val
#print axioms word_arr2
#print axioms to_be_bytes_val
#print axioms field_bytes
#print axioms header_read
#print axioms new_eq
#print axioms new_bytes

end ModbusHeader
