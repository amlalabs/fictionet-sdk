import ModbusProofs.Effect.Header

/-! # Effect lemmas for `ReadRange` and `modbus.read_range`

Field-level specifications for `ReadRange::ofBytes`, `ReadRange::read_from_prefix`,
`ReadRange::bytes`, and `modbus.read_range`, without constructing native record
literals. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire

namespace ModbusEffect

/-- The range parsed from the first 4 octets of `l`. -/
def rangeValue (l : List U8) : modbus.ReadRange :=
  modbus.ReadRange.ofBytes (Std.Array.make 4#usize [l[0]!, l[1]!, l[2]!, l[3]!])

/-- A `ReadRange` constructed from big-endian start and quantity words via `ofBytes`. -/
def rangeOf (s q : U16) : modbus.ReadRange :=
  rangeValue ((core.num.U16.to_be_bytes s).val ++ (core.num.U16.to_be_bytes q).val)

theorem rangeValue_start (l : List U8) : (rangeValue l).start = arr2 l 0 := by
  simp [rangeValue, modbus.ReadRange.ofBytes, arr2]

theorem rangeValue_quantity (l : List U8) : (rangeValue l).quantity = arr2 l 2 := by
  simp [rangeValue, modbus.ReadRange.ofBytes, arr2]

theorem rangeOf_start (s q : U16) : (rangeOf s q).start = core.num.U16.to_be_bytes s := by
  rw [rangeOf, rangeValue_start]
  have hs := (core.num.U16.to_be_bytes s).property
  match h : (core.num.U16.to_be_bytes s).val, hs with
  | [a, b], _ =>
    apply Std.Array.ext
    simp [arr2, h]

theorem rangeOf_quantity (s q : U16) : (rangeOf s q).quantity = core.num.U16.to_be_bytes q := by
  rw [rangeOf, rangeValue_quantity]
  have hs := (core.num.U16.to_be_bytes s).property
  have hq := (core.num.U16.to_be_bytes q).property
  match h1 : (core.num.U16.to_be_bytes s).val, hs, h2 : (core.num.U16.to_be_bytes q).val, hq with
  | [a, b], _, [c, d], _ =>
    apply Std.Array.ext
    simp [arr2, h2]

theorem range_ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (4#usize).val) :
    modbus.ReadRange.ofBytes (Pz.headOf 4#usize s h) = rangeValue s.val := by
  simp [rangeValue, modbus.ReadRange.ofBytes, Pz.headOf_val]

theorem range_read_effect (s : Slice U8) :
    modbus.ReadRange.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 4 then .Err () else .Ok (rangeValue s.val, s.drop 4#usize)) := by
  rw [modbus.ReadRange.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h4 : s.val.length < 4
  · simp [h4]
  · have h4' : ¬ s.length < (4#usize).val := by simpa [Slice.length] using h4
    simp only [h4', ↓reduceDIte, h4, ↓reduceIte, range_ofBytes_headOf]

theorem range_bytes_effect (v : modbus.ReadRange) :
    modbus.ReadRange.bytes v = v.start.val ++ v.quantity.val := by
  simp only [modbus.ReadRange.bytes]

theorem read_range_effect (sl : Slice U8) :
    modbus.read_range sl = ok (if 4 ≤ sl.val.length then some (rangeValue sl.val) else none) := by
  unfold modbus.read_range
  rw [range_read_effect, bind_ok]
  by_cases h4 : 4 ≤ sl.val.length
  · simp [h4, show ¬ sl.val.length < 4 by omega]
  · simp [h4, show sl.val.length < 4 by omega]

end ModbusEffect
