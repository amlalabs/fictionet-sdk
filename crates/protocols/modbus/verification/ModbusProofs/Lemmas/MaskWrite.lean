import ModbusProofs.Lemmas.Read
import ModbusProofs.Effect.MaskWrite

/-! # Mask Write Register data

`MaskWrite` is a `fictionet-pz` struct (`crates/protocols/modbus/src/modbus.rs`): the
address, the AND mask and the OR mask, each big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusMaskWrite

open ModbusHeader (word arr2)

/-- The three words in the first 6 octets. -/
abbrev parsed (l : List U8) : modbus.MaskWrite := ModbusEffect.maskParsed l

/-- `read_from_prefix` on every slice: nothing below 6 octets, else the
three words of the first 6 and the rest. -/
theorem mask_write_read (s : Slice U8) :
    modbus.MaskWrite.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 6 then .Err () else .Ok (parsed s.val, s.drop 6#usize)) :=
  ModbusEffect.mask_write_read_effect s

#print axioms mask_write_read

def view : core.result.Result modbus.MaskWrite modbus.MaskWriteError →
    Except Modbus.RequestError Modbus.Request
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Ok v => .ok (.maskWriteRegister (word v.address).val (word v.and_mask).val (word v.or_mask).val)

theorem read_mask_write_reads (sl : Slice U8) :
    modbus.read_mask_write sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 6 then ok (.Err .LengthMismatch)
      else ok (.Ok (parsed sl.val)) :=
  ModbusEffect.read_mask_write_effect sl

theorem read_mask_write_spec (sl : Slice U8) :
    ∃ r, modbus.read_mask_write sl = ok r ∧
      view r = Modbus.decodeRequest (Wire.byte 22 :: sl.val) := by
  rw [read_mask_write_reads, ModbusReadSpec.decode_mask_write]
  by_cases hl : 252 < sl.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.maskWrite, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 6
    · refine ⟨.Err .LengthMismatch, by simp [hn], ?_⟩
      simp only [view, ModbusReadSpec.maskWrite, hl, ↓reduceIte]
      match sl.val, hn with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
        | [_, _, _, _, _], _ | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
    · refine ⟨.Ok (parsed sl.val), by simp [hn], ?_⟩
      match he : sl.val, hn with
      | [a1, a0, n1, n0, o1, o0], _ =>
        have hf := ModbusEffect.maskParsed_fields [a1, a0, n1, n0, o1, o0]
        simp only [view, ModbusReadSpec.maskWrite, ModbusReadSpec.maskFields,
          parsed, hf.address, hf.and_mask, hf.or_mask]
        simp [ModbusEffect.arr2, Pz.be16_val, Modbus.be16, beNat]
      | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h
        | [_, _, _, _, _], h | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp_all

theorem clone_spec (v : modbus.MaskWrite) : modbus.MaskWrite.Insts.CoreCloneClone.clone v = ok v := rfl
theorem assert_fields (v : modbus.MaskWrite) :
    modbus.MaskWrite.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl
theorem error_clone (e : modbus.MaskWriteError) :
    modbus.MaskWriteError.Insts.CoreCloneClone.clone e = ok e := rfl

#print axioms read_mask_write_reads
#print axioms read_mask_write_spec

end ModbusMaskWrite
