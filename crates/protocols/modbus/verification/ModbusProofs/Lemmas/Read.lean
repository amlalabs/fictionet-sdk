import ModbusProofs.Lemmas.ReadRange
import ModbusProofs.Lemmas.ReadSpec
import ModbusProofs.Effect.Read

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusRead

def functionCode : modbus.ReadFunction → Nat
  | .Coils => 1
  | .DiscreteInputs => 2
  | .HoldingRegisters => 3
  | .InputRegisters => 4

def view (function : modbus.ReadFunction) :
    core.result.Result modbus.ReadRange modbus.ReadError → Except Modbus.RequestError Modbus.Request
  | .Ok r => .ok (ModbusReadSpec.request (functionCode function) (ModbusHeader.word r.start).val (ModbusHeader.word r.quantity).val)
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .QuantityOutOfRange => .error .quantityOutOfRange
  | .Err .AddressOutOfRange => .error .addressOutOfRange

abbrev limit : modbus.ReadFunction → U16 := ModbusEffect.readLimit

theorem read_limit_spec (function : modbus.ReadFunction) :
    modbus.read_limit function = ok (limit function) :=
  ModbusEffect.read_limit_effect function

theorem validate_read_spec (function : modbus.ReadFunction) (range : modbus.ReadRange) :
    ∃ r, modbus.validate_read function range = ok r ∧
      view function r = ModbusReadSpec.fields (functionCode function) (ModbusHeader.word range.start).val (ModbusHeader.word range.quantity).val := by
  have hmv : (limit function).val = if functionCode function ≤ 2 then 2000 else 125 := by
    cases function <;> rfl
  rw [ModbusEffect.validate_read_effect]
  refine ⟨_, rfl, ?_⟩
  by_cases hz : (ModbusHeader.word range.quantity).val = 0
  · simp [view, ModbusReadSpec.fields, hz]
  · by_cases hq : (limit function).val < (ModbusHeader.word range.quantity).val
    · simp [view, ModbusReadSpec.fields, hz, ← hmv, hq]
    · by_cases hadd : 65536 < (ModbusHeader.word range.start).val + (ModbusHeader.word range.quantity).val
      · simp [view, ModbusReadSpec.fields, hz, ← hmv, hq, hadd]
      · simp [view, ModbusReadSpec.fields, hz, ← hmv, hq, hadd]

theorem read_request_reads (function : modbus.ReadFunction) (sl : Slice U8) :
    modbus.read_request function sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 4 then ok (.Err .LengthMismatch)
      else modbus.validate_read function (ModbusReadRange.rangeValue sl.val) :=
  ModbusEffect.read_request_effect function sl

private structure FourOctets (bs : Bytes) where
  a1 : U8
  a0 : U8
  q1 : U8
  q0 : U8
  eq : bs = [a1, a0, q1, q0]

private def splitFour (bs : Bytes) (h : ¬ bs.length ≠ 4) : FourOctets bs :=
  match hbs : bs with
  | [a1, a0, q1, q0] => { a1, a0, q1, q0, eq := rfl }
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      False.elim (h (by simp))

/-- All inputs, including malformed and oversized bodies, agree with the
request spec for each of the four primary-table read functions. -/
theorem read_request_spec (function : modbus.ReadFunction) (sl : Slice U8) :
    ∃ r, modbus.read_request function sl = ok r ∧
      view function r = Modbus.decodeRequest (Wire.byte (functionCode function) :: sl.val) := by
  have hfc : (Wire.byte (functionCode function)).val = functionCode function := by
    cases function <;> decide
  have hcodes : (Wire.byte (functionCode function)).val = 1 ∨
      (Wire.byte (functionCode function)).val = 2 ∨
      (Wire.byte (functionCode function)).val = 3 ∨
      (Wire.byte (functionCode function)).val = 4 := by
    rw [hfc]; cases function <;> simp [functionCode]
  rw [ModbusReadSpec.decode_read _ hcodes, hfc, read_request_reads]
  by_cases hl : 252 < sl.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.read, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 4
    · refine ⟨.Err .LengthMismatch, by simp [hn], ?_⟩
      simp only [view, ModbusReadSpec.read, hl, ↓reduceIte]
      match sl.val, hn with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
          rfl
    · simp only [hn, ↓reduceIte]
      obtain ⟨r, hr, hv⟩ := validate_read_spec function (ModbusReadRange.rangeValue sl.val)
      refine ⟨r, hr, ?_⟩
      rw [ModbusReadRange.start_val _ (by omega), ModbusReadRange.quantity_val _ (by omega)] at hv
      have f4 := splitFour sl.val hn
      simpa only [ModbusReadSpec.read, f4.eq, List.length_cons, List.length_nil,
        show ¬ (4 > 252) by omega, ↓reduceIte, List.drop, List.take] using hv

theorem function_clone (v : modbus.ReadFunction) :
    modbus.ReadFunction.Insts.CoreCloneClone.clone v = ok v := rfl
theorem error_clone (v : modbus.ReadError) :
    modbus.ReadError.Insts.CoreCloneClone.clone v = ok v := rfl

#print axioms validate_read_spec
#print axioms read_request_reads
#print axioms read_request_spec

end ModbusRead
