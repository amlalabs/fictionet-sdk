import ModbusProofs.Lemmas.Header

/-! # A big-endian `u16` read straight from the slice

The FIFO and diagnostic requests read their first word with
`fictionet_pz::split::<2>` and `U16::get`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire CodecMeaning

namespace ModbusRecordRead

/-- `split::<2>` on a slice of at least two octets: its first two octets
as a 16-bit field, and the rest. -/
theorem split2_eq (s : Slice U8) (h : 2 ≤ s.val.length) :
    fictionet_pz.split 2#usize s = ok (some (ModbusHeader.arr2 s.val 0, s.drop 2#usize)) := by
  have hn : ¬ s.length < (2#usize).val := by simp [Slice.length]; omega
  have ha : Pz.headOf 2#usize s hn = ModbusHeader.arr2 s.val 0 := by
    apply Std.Array.ext
    rw [Pz.headOf_val, ModbusHeader.arr2_val s.val 0 (by omega)]
    simp
  rw [Pz.split_eq, dite_eq_right_of_eq_false (eq_false hn), ha]

/-- What `U16::get` gives for the field at octet 0: the number `field16`
gives. -/
theorem from_be_arr2 (l : List U8) (h : 2 ≤ l.length) :
    core.num.U16.from_be_bytes (ModbusHeader.arr2 l 0) = ModbusHeader.field16 l 0 :=
  ModbusHeader.word_arr2 l 0 (by omega)

#print axioms split2_eq
#print axioms from_be_arr2

end ModbusRecordRead
