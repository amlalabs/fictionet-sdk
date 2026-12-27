import ModbusProofs.Effect.Header

/-! # The MBAP header, and the 16-bit fields of every Modbus record

Arithmetic and octet facts about big-endian 16-bit fields and the MBAP header,
built on `ModbusEffect`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire CodecMeaning

namespace ModbusHeader

/-- The number a big-endian 16-bit field holds: what `U16::get` gives. -/
abbrev word (x : fictionet_pz.byteorder.U16) : Std.U16 := ModbusEffect.word16 x

/-- The big-endian 16-bit field at octet `k`, as its octets. -/
abbrev arr2 (l : List U8) (k : Nat) : fictionet_pz.byteorder.U16 := ModbusEffect.arr2 l k

/-- The big-endian 16-bit field at octet `k`, as a number. -/
abbrev field16 (l : Bytes) (k : Nat) : U16 := ModbusEffect.field16 l k

theorem beNat2 (l : Bytes) (k : Nat) : beNat ((l.drop k).take 2) ≤ 65535 := by
  have hn := beNat_lt ((l.drop k).take 2)
  have h2 : ((l.drop k).take 2).length ≤ 2 := by simp
  have : 256 ^ ((l.drop k).take 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by omega) h2
  omega

theorem field16_val (l : Bytes) (k : Nat) :
    (field16 l k).val = beNat ((l.drop k).take 2) := by
  have := beNat2 l k
  rw [field16, ModbusEffect.field16, uintOf_val]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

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
  | a :: b :: rest, _ => simp [arr2, ModbusEffect.arr2, hxs]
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
  ModbusEffect.u16_get_eq x

/-- A number's two big-endian octets are `beBytes 2` of it. -/
theorem to_be_bytes_val (x : Std.U16) : (core.num.U16.to_be_bytes x).val = beBytes 2 x.val :=
  ModbusEffect.to_be_bytes_val x

/-- A 16-bit field's octets are `beBytes 2` of its number. -/
theorem field_bytes (x : fictionet_pz.byteorder.U16) : x.val = beBytes 2 (word x).val := by
  rw [word_val]
  have := beBytes_beNat x.val
  have h2 : x.val.length = 2 := by simp
  rw [h2] at this
  exact this.symm

/-- The header in the first 7 octets. -/
abbrev headerValue (l : List U8) : modbus.Header := ModbusEffect.headerValue l

/-- `read_from_prefix` on every slice: nothing below 7 octets, else the
header of the first 7 and the rest. -/
theorem header_read (s : Slice U8) :
    modbus.Header.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 7 then .Err () else .Ok (headerValue s.val, s.drop 7#usize)) :=
  ModbusEffect.header_read_effect s

/-- A 16-bit field is two octets. -/
theorem two (x : fictionet_pz.byteorder.U16) : ∃ a b, x.val = [a, b] := by
  have hl := x.property
  match x.val, hl with
  | [a, b], _ => exact ⟨a, b, rfl⟩

#print axioms word_val
#print axioms word_arr2
#print axioms to_be_bytes_val
#print axioms field_bytes
#print axioms header_read

end ModbusHeader
