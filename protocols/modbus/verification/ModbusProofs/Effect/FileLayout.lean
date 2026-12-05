import ModbusProofs.Effect.Header

/-! # Effect lemmas for `FileReadSub`

Field-level specifications for `FileReadSub::ofBytes` and
`FileReadSub::read_from_prefix`, without constructing native record literals. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusEffect

/-- The sub-request parsed from the first 7 octets of `l`. -/
def fileSubParsed (l : List U8) : modbus.FileReadSub :=
  modbus.FileReadSub.ofBytes
    (Std.Array.make 7#usize [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!])

/-- Field view of a `FileReadSub`. -/
structure FileReadSubFields (sub : modbus.FileReadSub)
    (ref : U8) (file rec qty : fictionet_pz.byteorder.U16) : Prop where
  reference : sub.reference = ref
  file_eq : sub.file = file
  record_eq : sub.record = rec
  quantity_eq : sub.quantity = qty

theorem fileSubParsed_fields (l : List U8) :
    FileReadSubFields (fileSubParsed l) l[0]! (arr2 l 1) (arr2 l 3) (arr2 l 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fileSubParsed, modbus.FileReadSub.ofBytes, arr2]

theorem fileSub_ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (7#usize).val) :
    modbus.FileReadSub.ofBytes (Pz.headOf 7#usize s h) = fileSubParsed s.val := by
  simp [fileSubParsed, modbus.FileReadSub.ofBytes, Pz.headOf_val]

theorem file_read_sub_read_effect (s : Slice U8) :
    modbus.FileReadSub.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 7 then .Err () else .Ok (fileSubParsed s.val, s.drop 7#usize)) := by
  rw [modbus.FileReadSub.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h7 : s.val.length < 7
  · simp [h7]
  · have h7' : ¬ s.length < (7#usize).val := by simpa [Slice.length] using h7
    simp only [h7', ↓reduceDIte, h7, ↓reduceIte, fileSub_ofBytes_headOf]

end ModbusEffect
