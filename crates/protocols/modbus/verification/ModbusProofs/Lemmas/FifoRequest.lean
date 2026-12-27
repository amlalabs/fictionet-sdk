import ModbusProofs.Lemmas.Read
import ModbusProofs.Effect.FifoRequest

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFifoRequest

def view : core.result.Result U16 modbus.FifoRequestError →
    Except Modbus.RequestError Modbus.Request
  | .Ok pointer => .ok (.readFifoQueue pointer.val)
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch

theorem read_fifo_request_reads (data : Slice U8) :
    modbus.read_fifo_request data =
      if 252 < data.val.length then ok (.Err .PduTooLong)
      else if data.val.length ≠ 2 then ok (.Err .LengthMismatch)
      else ok (.Ok (ModbusHeader.field16 data.val 0)) := by
  rw [ModbusEffect.read_fifo_request_effect]
  by_cases hl : 252 < data.val.length
  · simp [hl]
  · simp only [hl, ↓reduceIte]
    by_cases hn : data.val.length ≠ 2
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact congrArg (fun x => ok (core.result.Result.Ok x))
        (ModbusRecordRead.from_be_arr2 data.val (by omega))

theorem read_fifo_request_spec (data : Slice U8) :
    ∃ r, modbus.read_fifo_request data = ok r ∧
      view r = Modbus.decodeRequest (Wire.byte 24 :: data.val) := by
  rw [ModbusReadSpec.decode_fifo, read_fifo_request_reads]
  by_cases hl : 252 < data.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.fifo, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hn : data.val.length ≠ 2
    · refine ⟨.Err .LengthMismatch, by simp [hn], ?_⟩
      simp only [view, ModbusReadSpec.fifo, hl, ↓reduceIte]
      match data.val, hn with
      | [], _ | [_], _ | _ :: _ :: _ :: _, _ => simp [ModbusReadSpec.fifoFields]
    · have h2 : data.val.length = 2 := by omega
      obtain ⟨p1, p0, he⟩ : ∃ p1 p0, data.val = [p1, p0] := by
        match he : data.val, hn with
        | [p1, p0], _ => exact ⟨_, _, rfl⟩
        | [], h | [_], h | _ :: _ :: _ :: _, h => simp_all
      refine ⟨.Ok (ModbusHeader.field16 data.val 0), by simp [hn], ?_⟩
      simp [view, ModbusReadSpec.fifo, ModbusReadSpec.fifoFields,
        he, ModbusHeader.field16_val, Modbus.be16]

theorem error_clone (e : modbus.FifoRequestError) :
    modbus.FifoRequestError.Insts.CoreCloneClone.clone e = ok e := rfl

#print axioms read_fifo_request_reads
#print axioms read_fifo_request_spec

end ModbusFifoRequest
