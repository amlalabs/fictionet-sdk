import ModbusProofs.Lemmas.Read
import ModbusProofs.Effect.MeiRequest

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
  obtain ⟨r, hr, hout⟩ := ModbusEffect.read_mei_request_effect data
  refine ⟨r, hr, ?_⟩
  cases hout with
  | pduTooLong hl =>
    simp [view, ModbusReadSpec.mei, hl]
  | empty he =>
    simp [view, ModbusReadSpec.mei, ModbusReadSpec.meiFields, he]
  | canopen rest span he hl hspan =>
    rw [he] at hl
    simp [view, ModbusReadSpec.mei, ModbusReadSpec.meiFields, he,
      hspan.start_eq, hspan.end_eq]
    simp only [List.length_cons] at hl; omega
  | devIdBadLen rest he hl hlen =>
    rw [he] at hl
    match rest, hlen with
    | [], _ | [_], _ | _ :: _ :: _ :: _, _ =>
      simp [view, ModbusReadSpec.mei, ModbusReadSpec.meiFields, he]
      try (simp only [List.length_cons] at hl; omega)
  | devIdOk code obj dc he hl hcases =>
    rw [he] at hl
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [view, codeView, ModbusReadSpec.mei, ModbusReadSpec.meiFields,
        Modbus.ReadDevIdCode.ofNat?, he]
  | devIdBadCode code obj he hl h1 h2 h3 h4 =>
    rw [he] at hl
    simp only [view, ModbusReadSpec.mei, ModbusReadSpec.meiFields, he, hl, ↓reduceIte]
    unfold Modbus.ReadDevIdCode.ofNat?
    split <;> simp_all
  | reservedMei mei rest he hl h13 h14 =>
    rw [he] at hl
    simp [view, ModbusReadSpec.mei, ModbusReadSpec.meiFields, he, h13, h14]
    simp only [List.length_cons] at hl; omega

theorem request_clone (r : modbus.MeiRequest) :
    modbus.MeiRequest.Insts.CoreCloneClone.clone r = ok r := rfl

theorem error_clone (e : modbus.MeiRequestError) :
    modbus.MeiRequestError.Insts.CoreCloneClone.clone e = ok e := rfl

theorem code_clone (c : modbus.DeviceIdCode) :
    modbus.DeviceIdCode.Insts.CoreCloneClone.clone c = ok c := rfl

open Classical in
theorem code_eq (a b : modbus.DeviceIdCode) :
    modbus.DeviceIdCode.Insts.CoreCmpPartialEqDeviceIdCode.eq a b =
      ok (decide (a = b)) :=
  ModbusEffect.device_id_code_eq_effect a b

#print axioms read_mei_request_spec
#print axioms code_eq

end ModbusMeiRequest
