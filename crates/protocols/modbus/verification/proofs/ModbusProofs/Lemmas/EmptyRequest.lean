import ModbusProofs.Lemmas.Read
import ModbusProofs.Effect.EmptyRequest

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire CodecMeaning

namespace ModbusEmptyRequest

def functionCode : modbus.EmptyRequest → Nat
  | .ReadExceptionStatus => 7
  | .GetCommEventCounter => 11
  | .GetCommEventLog => 12
  | .ReportServerId => 17

def view : core.result.Result modbus.EmptyRequest modbus.EmptyRequestError →
    Except Modbus.RequestError Modbus.Request
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Ok .ReadExceptionStatus => .ok .readExceptionStatus
  | .Ok .GetCommEventCounter => .ok .getCommEventCounter
  | .Ok .GetCommEventLog => .ok .getCommEventLog
  | .Ok .ReportServerId => .ok .reportServerId

theorem read_empty_request_reads (request : modbus.EmptyRequest) (data : Slice U8) :
    modbus.read_empty_request request data =
      if 252 < data.val.length then ok (.Err .PduTooLong)
      else if data.val = [] then ok (.Ok request)
      else ok (.Err .LengthMismatch) :=
  ModbusEffect.read_empty_request_effect request data

theorem read_empty_request_spec (request : modbus.EmptyRequest) (data : Slice U8) :
    ∃ r, modbus.read_empty_request request data = ok r ∧
      view r = Modbus.decodeRequest (Wire.byte (functionCode request) :: data.val) := by
  have hfc : functionCode request = 7 ∨ functionCode request = 11 ∨
      functionCode request = 12 ∨ functionCode request = 17 := by
    cases request <;> simp [functionCode]
  rw [ModbusReadSpec.decode_empty _ hfc, read_empty_request_reads]
  by_cases hl : 252 < data.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.empty, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hz : data.val = []
    · refine ⟨.Ok request, by simp [hz], ?_⟩
      cases request <;> simp [view, ModbusReadSpec.empty, ModbusReadSpec.emptyFields,
        ModbusReadSpec.emptyRequest, functionCode, hz]
    · refine ⟨.Err .LengthMismatch, by simp [hz], ?_⟩
      simp [view, ModbusReadSpec.empty, ModbusReadSpec.emptyFields, hl, hz]

theorem request_clone (r : modbus.EmptyRequest) :
    modbus.EmptyRequest.Insts.CoreCloneClone.clone r = ok r := rfl

theorem error_clone (e : modbus.EmptyRequestError) :
    modbus.EmptyRequestError.Insts.CoreCloneClone.clone e = ok e := rfl

#print axioms read_empty_request_reads
#print axioms read_empty_request_spec

end ModbusEmptyRequest
