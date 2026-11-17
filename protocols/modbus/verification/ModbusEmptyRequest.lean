import ModbusRead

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
      else ok (.Err .LengthMismatch) := by
  unfold modbus.read_empty_request
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    have h := Library.ok_of_spec (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    obtain ⟨n, hn, hv⟩ := h
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < data.val.length
  · have hn : Slice.len data > 252#usize := hl
    simp [hl, hn]
  · have hn : ¬Slice.len data > 252#usize := hl
    simp only [hl, hn, ↓reduceIte]
    by_cases hz : data.val = []
    · have hzero : Slice.len data = 0#usize := UScalar.eq_of_val_eq (by simp [hz])
      simp [hz, hzero]
    · have hnonzero : Slice.len data ≠ 0#usize := by
        intro h
        have hv := congrArg UScalar.val h
        have : data.val.length = 0 := by simpa using hv
        exact hz (List.length_eq_zero_iff.mp this)
      simp [hz, hnonzero]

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
