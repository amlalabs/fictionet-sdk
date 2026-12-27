import ModbusProofs.Lemmas.MaskWrite
import ModbusProofs.Effect.FileLayout

/-! # One Read File Record sub-request

`FileReadSub` is a `fictionet-pz` struct (`crates/protocols/modbus/src/modbus.rs`):
the reference type, then the file number, the record number and the record
length, each big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire

namespace ModbusFileLayout

/-- The sub-request in the first 7 octets. -/
abbrev parsed (l : List U8) : modbus.FileReadSub := ModbusEffect.fileSubParsed l

/-- `read_from_prefix` on every slice: nothing below 7 octets, else the
sub-request of the first 7 and the rest. -/
theorem file_read_sub_read (s : Slice U8) :
    modbus.FileReadSub.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 7 then .Err () else .Ok (parsed s.val, s.drop 7#usize)) :=
  ModbusEffect.file_read_sub_read_effect s

#print axioms file_read_sub_read

end ModbusFileLayout
