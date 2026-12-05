import ModbusProofs.Effect.Constants

/-! # Effect lemma for `modbus.read_empty_request` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusEffect

theorem read_empty_request_effect (request : modbus.EmptyRequest) (data : Slice U8) :
    modbus.read_empty_request request data =
      if 252 < data.val.length then ok (.Err .PduTooLong)
      else if data.val = [] then ok (.Ok request)
      else ok (.Err .LengthMismatch) := by
  unfold modbus.read_empty_request
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < data.val.length
  · have hn : Slice.len data > 252#usize := hl
    simp [hl, hn]
  · have hn : ¬ Slice.len data > 252#usize := hl
    simp only [hl, hn, ↓reduceIte]
    by_cases hz : data.val = [] <;> simp [hz]

end ModbusEffect
