import ModbusProofs.Lemmas.Read
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusMeiRequest

def codeView : modbus.DeviceIdCode → Modbus.ReadDevIdCode
  | .Basic => .basic
  | .Regular => .regular
  | .Extended => .extended
  | .Specific => .specific

def view (data : Slice U8) :
    core.result.Result modbus.MeiRequest modbus.MeiRequestError →
    Except Modbus.RequestError Modbus.Request
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .DevIdLengthMismatch => .error .devIdLengthMismatch
  | .Err .IllegalReadDevIdCode => .error .illegalReadDevIdCode
  | .Err .ReservedMeiType => .error .reservedMeiType
  | .Ok (.Canopen span) =>
      .ok (.canopenGeneralReference ((data.val.drop span.start.val).take
        (span.end.val - span.start.val)))
  | .Ok (.DeviceId code object_id) =>
      .ok (.readDeviceIdentification (codeView code) object_id.val)

theorem read_mei_request_spec (data : Slice U8) :
    ∃ r, modbus.read_mei_request data = ok r ∧
      view data r = Modbus.decodeRequest (Wire.byte 43 :: data.val) := by
  rw [ModbusReadSpec.decode_mei]
  unfold modbus.read_mei_request
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    have h := Library.ok_of_spec (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    obtain ⟨n, hn, hv⟩ := h
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < data.val.length
  · have hn : Slice.len data > 252#usize := hl
    simp [hn, hl, view, ModbusReadSpec.mei]
  · have hn : ¬Slice.len data > 252#usize := hl
    simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
    simp only [ModbusReadSpec.mei, hl, ↓reduceIte]
    cases he : data.val with
    | nil => simp [he, view, ModbusReadSpec.meiFields]
    | cons mei rest =>
      simp only [show (0#usize).val = 0 by rfl, List.getElem?_cons_zero]
      by_cases h13 : mei.val = 13
      · have hc : mei = 13#u8 := UScalar.eq_of_val_eq h13
        simp [hc, view, ModbusReadSpec.meiFields, he, List.take_length]
      · have hc : mei ≠ 13#u8 := by intro h; exact h13 (by simpa using congrArg UScalar.val h)
        simp only [hc, ↓reduceIte]
        by_cases h14 : mei.val = 14
        · have hc14 : mei = 14#u8 := UScalar.eq_of_val_eq h14
          simp only [hc14, ↓reduceIte]
          match rest with
          | [code, obj] =>
            simp [view, ModbusReadSpec.meiFields, he, hc14]
            by_cases h1 : code.val = 1
            · have hc : code = 1#u8 := UScalar.eq_of_val_eq h1
              refine ⟨.Ok (.DeviceId .Basic obj), ?_, ?_⟩
              · simp only [hc]
                rfl
              · simp [codeView, Modbus.ReadDevIdCode.ofNat?, h1]
            by_cases h2 : code.val = 2
            · have hc : code = 2#u8 := UScalar.eq_of_val_eq h2
              refine ⟨.Ok (.DeviceId .Regular obj), ?_, ?_⟩
              · simp only [hc]
                rfl
              · simp [codeView, Modbus.ReadDevIdCode.ofNat?, h2]
            by_cases h3 : code.val = 3
            · have hc : code = 3#u8 := UScalar.eq_of_val_eq h3
              refine ⟨.Ok (.DeviceId .Extended obj), ?_, ?_⟩
              · simp only [hc]
                rfl
              · simp [codeView, Modbus.ReadDevIdCode.ofNat?, h3]
            by_cases h4 : code.val = 4
            · have hc : code = 4#u8 := UScalar.eq_of_val_eq h4
              refine ⟨.Ok (.DeviceId .Specific obj), ?_, ?_⟩
              · simp only [hc]
                rfl
              · simp [codeView, Modbus.ReadDevIdCode.ofNat?, h4]
            have hc : code ≠ 1#u8 ∧ code ≠ 2#u8 ∧
                code ≠ 3#u8 ∧ code ≠ 4#u8 := by
              simp only [ne_eq]
              constructor
              · intro h; exact h1 (by simpa using congrArg UScalar.val h)
              constructor
              · intro h; exact h2 (by simpa using congrArg UScalar.val h)
              constructor
              · intro h; exact h3 (by simpa using congrArg UScalar.val h)
              · intro h; exact h4 (by simpa using congrArg UScalar.val h)
            refine ⟨.Err .IllegalReadDevIdCode, ?_, ?_⟩
            · split
              · exact False.elim (h1 rfl)
              · exact False.elim (h2 rfl)
              · exact False.elim (h3 rfl)
              · exact False.elim (h4 rfl)
              · rfl
            · simp [Modbus.ReadDevIdCode.ofNat?]
          | [] | [_] | _ :: _ :: _ :: _ =>
            simp [view, ModbusReadSpec.meiFields, he, hc14]
        · have hc14 : mei ≠ 14#u8 := by intro h; exact h14 (by simpa using congrArg UScalar.val h)
          simp [hc14, view, ModbusReadSpec.meiFields, he, h13, h14]

theorem request_clone (r : modbus.MeiRequest) :
    modbus.MeiRequest.Insts.CoreCloneClone.clone r = ok r := rfl

theorem error_clone (e : modbus.MeiRequestError) :
    modbus.MeiRequestError.Insts.CoreCloneClone.clone e = ok e := rfl

theorem code_clone (c : modbus.DeviceIdCode) :
    modbus.DeviceIdCode.Insts.CoreCloneClone.clone c = ok c := rfl

open Classical in
theorem code_eq (a b : modbus.DeviceIdCode) :
    modbus.DeviceIdCode.Insts.CoreCmpPartialEqDeviceIdCode.eq a b =
      ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [modbus.DeviceIdCode.Insts.CoreCmpPartialEqDeviceIdCode.eq,
      modbus.DeviceIdCode.read_discriminant]

#print axioms read_mei_request_spec
#print axioms code_eq

end ModbusMeiRequest
