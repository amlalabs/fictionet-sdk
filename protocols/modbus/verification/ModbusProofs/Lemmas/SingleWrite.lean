import ModbusProofs.Lemmas.Read
import ModbusProofs.Effect.SingleWrite

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusSingleWrite

open ModbusHeader (word)

def view (_function : modbus.SingleWriteFunction) :
    core.result.Result modbus.SingleWriteRequest modbus.SingleWriteError →
      Except Modbus.RequestError Modbus.Request
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .IllegalCoilValue => .error .illegalCoilValue
  | .Ok (.Coil address on) => .ok (.writeSingleCoil address.val on)
  | .Ok (.Register address value) => .ok (.writeSingleRegister address.val value.val)

def functionCode : modbus.SingleWriteFunction → Nat
  | .Coil => 5
  | .Register => 6

abbrev decoded := ModbusEffect.singleWriteDecoded

theorem read_single_write_reads (function : modbus.SingleWriteFunction) (sl : Slice U8) :
    modbus.read_single_write function sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 4 then ok (.Err .LengthMismatch)
      else ok (decoded function (ModbusReadRange.rangeValue sl.val)) :=
  ModbusEffect.read_single_write_effect function sl

private structure SingleWriteOctets (bs : Bytes) where
  a1 : U8
  a0 : U8
  v1 : U8
  v0 : U8
  eq : bs = [a1, a0, v1, v0]

private def splitFour (bs : Bytes) (h : ¬ bs.length ≠ 4) : SingleWriteOctets bs :=
  match hbs : bs with
  | [a1, a0, v1, v0] => { a1, a0, v1, v0, eq := rfl }
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      False.elim (h (by simp))

theorem read_single_write_spec (function : modbus.SingleWriteFunction) (sl : Slice U8) :
    ∃ r, modbus.read_single_write function sl = ok r ∧
      view function r =
        Modbus.decodeRequest (Wire.byte (functionCode function) :: sl.val) := by
  have hfc : functionCode function = 5 ∨ functionCode function = 6 := by
    cases function <;> simp [functionCode]
  rw [ModbusReadSpec.decode_single _ hfc, read_single_write_reads]
  by_cases hl : 252 < sl.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.single, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 4
    · refine ⟨.Err .LengthMismatch, by simp [hn], ?_⟩
      simp only [view, ModbusReadSpec.single, hl, ↓reduceIte]
      match sl.val, hn with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
        simp [ModbusReadSpec.singleFields]
    · have f4 := splitFour sl.val hn
      have he := f4.eq
      simp only [he]
      have ha : (word (ModbusReadRange.rangeValue [f4.a1, f4.a0, f4.v1, f4.v0]).start).val =
          Modbus.be16 f4.a1 f4.a0 := by
        rw [ModbusReadRange.start_val _ (by simp)]
        rfl
      have hv : (word (ModbusReadRange.rangeValue [f4.a1, f4.a0, f4.v1, f4.v0]).quantity).val =
          Modbus.be16 f4.v1 f4.v0 := by
        rw [ModbusReadRange.quantity_val _ (by simp)]
        rfl
      cases function with
      | Register =>
        refine ⟨.Ok (.Register (word (ModbusReadRange.rangeValue [f4.a1, f4.a0, f4.v1, f4.v0]).start)
          (word (ModbusReadRange.rangeValue [f4.a1, f4.a0, f4.v1, f4.v0]).quantity)), ?_, ?_⟩
        · rfl
        · simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
            functionCode, ha, hv]
      | Coil =>
        let w := ModbusReadRange.rangeValue [f4.a1, f4.a0, f4.v1, f4.v0]
        have hff : (word w.quantity) = 65280#u16 ↔ Modbus.be16 f4.v1 f4.v0 = 65280 := by
          constructor
          · intro h; have hc := congrArg UScalar.val h; simpa [w, hv] using hc
          · intro h; apply UScalar.eq_of_val_eq; simpa [w, hv] using h
        have hz : (word w.quantity) = 0#u16 ↔ Modbus.be16 f4.v1 f4.v0 = 0 := by
          constructor
          · intro h; have hc := congrArg UScalar.val h; simpa [w, hv] using hc
          · intro h; apply UScalar.eq_of_val_eq; simpa [w, hv] using h
        by_cases hf : (word w.quantity) = 65280#u16
        · refine ⟨.Ok (.Coil (word w.start) true), by simp [decoded, ModbusEffect.singleWriteDecoded, w, hf], ?_⟩
          simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
            functionCode, w, ha, hff.mp hf]
        · by_cases hzero : (word w.quantity) = 0#u16
          · refine ⟨.Ok (.Coil (word w.start) false), by simp [decoded, ModbusEffect.singleWriteDecoded, w, hzero], ?_⟩
            simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
              functionCode, w, ha, hz.mp hzero]
          · refine ⟨.Err .IllegalCoilValue, by simp [decoded, ModbusEffect.singleWriteDecoded, w, hf, hzero], ?_⟩
            have hnff : Modbus.be16 f4.v1 f4.v0 ≠ 65280 := fun h => hf (hff.mpr h)
            have hnz : Modbus.be16 f4.v1 f4.v0 ≠ 0 := fun h => hzero (hz.mpr h)
            simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
              functionCode, hnff, hnz]

theorem function_clone (f : modbus.SingleWriteFunction) :
    modbus.SingleWriteFunction.Insts.CoreCloneClone.clone f = ok f := rfl

theorem request_clone (r : modbus.SingleWriteRequest) :
    modbus.SingleWriteRequest.Insts.CoreCloneClone.clone r = ok r := rfl

theorem error_clone (e : modbus.SingleWriteError) :
    modbus.SingleWriteError.Insts.CoreCloneClone.clone e = ok e := rfl

#print axioms read_single_write_reads
#print axioms read_single_write_spec

end ModbusSingleWrite
