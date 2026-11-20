import CodecMeaning.Command
import ModbusHeader

/-! # The primary-table read range

`layout_record` proves from `layout!`'s field list (`protocols/modbus/src/modbus.rs`)
what the parser, `Layout::read` and the emitter do: the starting address, then the
quantity, both big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecInputProofs Wire CodecMeaning

namespace ModbusReadRange

def rangeValue (l : Bytes) : modbus.ReadRange :=
  ⟨ModbusHeader.field16 l 0, ModbusHeader.field16 l 2⟩

def rangeReads (l : Bytes) : Verdict modbus.ReadRange error.Flaw :=
  if 4 ≤ l.length then .last (rangeValue l) 4
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record range : modbus.ReadRange reads rangeReads {
  start: u16 be,
  quantity: u16 be,
}

theorem range_start : ∃ s, (RangeLayout).parser = ok s := by
  exact range_shape.new_total

theorem range_emitter (v : modbus.ReadRange) (bytes : Slice U8) :
    EmitsAs (RangeLayout).emitEmitInst ((RangeLayout).emitter v bytes)
      (.Ok (beBytes 2 v.start.val ++ beBytes 2 v.quantity.val)) :=
  range_emits v bytes

theorem range_clone (v : modbus.ReadRange) : modbus.ReadRange.Insts.CoreCloneClone.clone v = ok v := rfl
theorem seen_clone (v : Seen) : modbus.ReadRange.CODEC.Seen.Insts.CoreCloneClone.clone v = ok v := rfl
theorem range_assert_fields (v : modbus.ReadRange) :
    modbus.ReadRange.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl
theorem range_eq (v w : modbus.ReadRange) :
    ∃ r, modbus.ReadRange.Insts.CoreCmpPartialEqReadRange.eq v w = ok r ∧ (r = true ↔ v = w) := by
  obtain ⟨a, q⟩ := v
  obtain ⟨a', q'⟩ := w
  by_cases ha : a = a' <;>
    simp [modbus.ReadRange.Insts.CoreCmpPartialEqReadRange.eq, ha, modbus.ReadRange.mk.injEq]

#print axioms range_read_sound
#print axioms range_reads
#print axioms range_emitter

end ModbusReadRange
