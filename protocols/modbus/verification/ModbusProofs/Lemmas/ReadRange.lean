import ModbusProofs.Lemmas.RecordRead
import ModbusProofs.Lemmas.Header

/-! # The primary-table read range

`ReadRange` is a `fictionet-pz` struct (`protocols/modbus/src/modbus.rs`): the
starting address, then the quantity, both big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire

namespace ModbusReadRange

open ModbusHeader (word arr2)

/-- The range in the first 4 octets. -/
def rangeValue (l : List U8) : modbus.ReadRange := ⟨arr2 l 0, arr2 l 2⟩

theorem ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (4#usize).val) :
    modbus.ReadRange.ofBytes (Pz.headOf 4#usize s h) = rangeValue s.val := by
  simp [modbus.ReadRange.ofBytes, rangeValue, arr2, Pz.headOf_val]

/-- `read_from_prefix` on every slice: nothing below 4 octets, else the
range of the first 4 and the rest. -/
theorem range_read (s : Slice U8) :
    modbus.ReadRange.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 4 then .Err () else .Ok (rangeValue s.val, s.drop 4#usize)) := by
  rw [modbus.ReadRange.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h4 : s.val.length < 4
  · simp [h4]
  · have h4' : ¬ s.length < (4#usize).val := by simpa [Slice.length] using h4
    simp only [h4', ↓reduceDIte, h4, ↓reduceIte, ofBytes_headOf]

theorem start_val (l : List U8) (h : 4 ≤ l.length) :
    (word (rangeValue l).start).val = beNat ((l.drop 0).take 2) :=
  ModbusHeader.word_arr2_val l 0 (by omega)

theorem quantity_val (l : List U8) (h : 4 ≤ l.length) :
    (word (rangeValue l).quantity).val = beNat ((l.drop 2).take 2) :=
  ModbusHeader.word_arr2_val l 2 (by omega)

/-- The octets `pz_write` gives: the start, then the quantity, big-endian. -/
theorem range_bytes (v : modbus.ReadRange) :
    modbus.ReadRange.bytes v = beBytes 2 (word v.start).val ++ beBytes 2 (word v.quantity).val := by
  simp only [modbus.ReadRange.bytes, ← ModbusHeader.field_bytes]

#print axioms range_read
#print axioms start_val
#print axioms quantity_val
#print axioms range_bytes

end ModbusReadRange
