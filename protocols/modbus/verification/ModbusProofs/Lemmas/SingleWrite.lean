import ModbusProofs.Lemmas.Read
import CodecMeaning.Pull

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

def decoded (function : modbus.SingleWriteFunction) (v : modbus.ReadRange) :
    core.result.Result modbus.SingleWriteRequest modbus.SingleWriteError :=
  match function with
  | .Coil =>
    if (word v.quantity) = 65280#u16 then .Ok (.Coil (word v.start) true)
    else if (word v.quantity) = 0#u16 then .Ok (.Coil (word v.start) false)
    else .Err .IllegalCoilValue
  | .Register => .Ok (.Register (word v.start) (word v.quantity))

theorem read_single_write_reads (function : modbus.SingleWriteFunction) (sl : Slice U8) :
    modbus.read_single_write function sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 4 then ok (.Err .LengthMismatch)
      else ok (decoded function (ModbusReadRange.rangeValue sl.val)) := by
  unfold modbus.read_single_write
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    have h := Library.ok_of_spec (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    obtain ⟨n, hn, hv⟩ := h
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hh : Slice.len sl > 252#usize := hl
    simp [hl, hh]
  · have hh : ¬Slice.len sl > 252#usize := hl
    simp only [hl, hh, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 4
    · have hh : Slice.len sl ≠ 4#usize := by intro h; exact hn (congrArg UScalar.val h)
      simp [hn, hh]
    · have h4 : sl.val.length = 4 := by omega
      have hh : Slice.len sl = 4#usize := UScalar.eq_of_val_eq h4
      have hcheck : (Slice.len sl != 4#usize) = false := by simp [hh]
      simp only [hn, hcheck, Bool.false_eq_true, ↓reduceIte]
      simp only [ModbusReadRange.range_read, show ¬ sl.val.length < 4 by omega, ↓reduceIte,
        bind_ok, ModbusHeader.get_eq]
      cases function <;> simp [decoded]
      split_ifs <;> rfl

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
    · have h4 : sl.val.length = 4 := by omega
      obtain ⟨a1, a0, v1, v0, he⟩ : ∃ a1 a0 v1 v0, sl.val = [a1, a0, v1, v0] := by
        match he : sl.val, hn with
        | [a1, a0, v1, v0], _ => exact ⟨_, _, _, _, rfl⟩
        | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h =>
          simp_all
      simp only [he]
      have ha : (word (ModbusReadRange.rangeValue [a1, a0, v1, v0]).start).val =
          Modbus.be16 a1 a0 := by
        simp [ModbusReadRange.rangeValue, ModbusHeader.arr2, Pz.be16_val, Modbus.be16, beNat]
      have hv : (word (ModbusReadRange.rangeValue [a1, a0, v1, v0]).quantity).val =
          Modbus.be16 v1 v0 := by
        simp [ModbusReadRange.rangeValue, ModbusHeader.arr2, Pz.be16_val, Modbus.be16, beNat]
      cases function with
      | Register =>
        refine ⟨.Ok (.Register (word (ModbusReadRange.rangeValue [a1, a0, v1, v0]).start)
          (word (ModbusReadRange.rangeValue [a1, a0, v1, v0]).quantity)), ?_, ?_⟩
        · rfl
        · simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
            functionCode, ha, hv]
      | Coil =>
        let w := ModbusReadRange.rangeValue [a1, a0, v1, v0]
        have hff : (word w.quantity) = 65280#u16 ↔ Modbus.be16 v1 v0 = 65280 := by
          constructor
          · intro h; have hc := congrArg UScalar.val h; simpa [w, hv] using hc
          · intro h; apply UScalar.eq_of_val_eq; simpa [w, hv] using h
        have hz : (word w.quantity) = 0#u16 ↔ Modbus.be16 v1 v0 = 0 := by
          constructor
          · intro h; have hc := congrArg UScalar.val h; simpa [w, hv] using hc
          · intro h; apply UScalar.eq_of_val_eq; simpa [w, hv] using h
        by_cases hf : (word w.quantity) = 65280#u16
        · refine ⟨.Ok (.Coil (word w.start) true), by simp [decoded, w, hf], ?_⟩
          simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
            functionCode, w, ha, hff.mp hf]
        · by_cases hzero : (word w.quantity) = 0#u16
          · refine ⟨.Ok (.Coil (word w.start) false), by simp [decoded, w, hzero], ?_⟩
            have hnff : Modbus.be16 v1 v0 ≠ 65280 := fun h => hf (hff.mpr h)
            simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
              functionCode, w, ha, hz.mp hzero]
          · refine ⟨.Err .IllegalCoilValue, by simp [decoded, w, hf, hzero], ?_⟩
            have hnff : Modbus.be16 v1 v0 ≠ 65280 := fun h => hf (hff.mpr h)
            have hnz : Modbus.be16 v1 v0 ≠ 0 := fun h => hzero (hz.mpr h)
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
#print axioms function_clone
#print axioms request_clone
#print axioms error_clone

end ModbusSingleWrite
