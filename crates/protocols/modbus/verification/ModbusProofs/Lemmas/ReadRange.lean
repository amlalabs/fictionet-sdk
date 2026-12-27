import ModbusProofs.Lemmas.RecordRead
import ModbusProofs.Effect.ReadRange

/-! # The primary-table read range

`ReadRange` is a `fictionet-pz` struct (`crates/protocols/modbus/src/modbus.rs`): the
starting address, then the quantity, both big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire

namespace ModbusReadRange

open ModbusHeader (word arr2)

/-- The range in the first 4 octets. -/
abbrev rangeValue (l : List U8) : modbus.ReadRange := ModbusEffect.rangeValue l

/-- `read_from_prefix` on every slice: nothing below 4 octets, else the
range of the first 4 and the rest. -/
theorem range_read (s : Slice U8) :
    modbus.ReadRange.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 4 then .Err () else .Ok (rangeValue s.val, s.drop 4#usize)) :=
  ModbusEffect.range_read_effect s

theorem start_val (l : List U8) (h : 4 ≤ l.length) :
    (word (rangeValue l).start).val = beNat ((l.drop 0).take 2) := by
  rw [ModbusEffect.rangeValue_start]
  exact ModbusHeader.word_arr2_val l 0 (by omega)

theorem quantity_val (l : List U8) (h : 4 ≤ l.length) :
    (word (rangeValue l).quantity).val = beNat ((l.drop 2).take 2) := by
  rw [ModbusEffect.rangeValue_quantity]
  exact ModbusHeader.word_arr2_val l 2 (by omega)

/-- The octets `pz_write` gives: the start, then the quantity, big-endian. -/
theorem range_bytes (v : modbus.ReadRange) :
    modbus.ReadRange.bytes v = beBytes 2 (word v.start).val ++ beBytes 2 (word v.quantity).val := by
  rw [ModbusEffect.range_bytes_effect, ← ModbusHeader.field_bytes, ← ModbusHeader.field_bytes]

#print axioms range_read
#print axioms start_val
#print axioms quantity_val
#print axioms range_bytes

end ModbusReadRange
