import ModbusProofs.Lemmas.MaskWrite

/-! # One Read File Record sub-request

`FileReadSub` is a `fictionet-pz` struct (`protocols/modbus/src/modbus.rs`):
the reference type, then the file number, the record number and the record
length, each big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire

namespace ModbusFileLayout

open ModbusHeader (arr2)

/-- The sub-request in the first 7 octets. -/
def parsed (l : List U8) : modbus.FileReadSub := ⟨l[0]!, arr2 l 1, arr2 l 3, arr2 l 5⟩

theorem ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (7#usize).val) :
    modbus.FileReadSub.ofBytes (Pz.headOf 7#usize s h) = parsed s.val := by
  simp [modbus.FileReadSub.ofBytes, parsed, arr2, Pz.headOf_val]

/-- `read_from_prefix` on every slice: nothing below 7 octets, else the
sub-request of the first 7 and the rest. -/
theorem file_read_sub_read (s : Slice U8) :
    modbus.FileReadSub.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 7 then .Err () else .Ok (parsed s.val, s.drop 7#usize)) := by
  rw [modbus.FileReadSub.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h7 : s.val.length < 7
  · simp [h7]
  · have h7' : ¬ s.length < (7#usize).val := by simpa [Slice.length] using h7
    simp only [h7', ↓reduceDIte, h7, ↓reduceIte, ofBytes_headOf]

#print axioms file_read_sub_read

end ModbusFileLayout
