import ModbusProofs.Effect.Read

/-! # Effect lemmas for `modbus.read_code` and `modbus.encode_read` -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusEffect

abbrev ReadEmitter := emit.PutArray 5#usize

def readEmitter : emit.Emit ReadEmitter := emit.PutArray.Insts.Fictionet_codecEmitEmit 5#usize

def readCodeByte : modbus.ReadFunction → U8
  | .Coils => 1#u8
  | .DiscreteInputs => 2#u8
  | .HoldingRegisters => 3#u8
  | .InputRegisters => 4#u8

theorem read_code_effect (f : modbus.ReadFunction) :
    modbus.read_code f = ok (readCodeByte f) := by
  cases f <;> rfl

theorem encode_read_effect (f : modbus.ReadFunction) (range : modbus.ReadRange) :
    ∃ out, modbus.encode_read f range = ok out ∧ match out with
      | none => ∃ e, modbus.validate_read f range = ok (.Err e)
      | some e => modbus.validate_read f range = ok (.Ok range) ∧
          Writes readEmitter e (readCodeByte f :: (range.start.val ++ range.quantity.val)) := by
  unfold modbus.encode_read
  rw [validate_read_effect]
  by_cases hvalid :
      (word16 range.quantity).val = 0 ∨
      (readLimit f).val < (word16 range.quantity).val ∨
      65536 < (word16 range.start).val + (word16 range.quantity).val
  · rcases hvalid with hz | hlim | hadd
    · simp only [hz, ↓reduceIte, bind_ok]
      exact ⟨none, rfl, .QuantityOutOfRange, rfl⟩
    · by_cases hz : (word16 range.quantity).val = 0
      · simp only [hz, ↓reduceIte, bind_ok]
        exact ⟨none, rfl, .QuantityOutOfRange, rfl⟩
      · simp only [hz, hlim, ↓reduceIte, bind_ok]
        exact ⟨none, rfl, .QuantityOutOfRange, rfl⟩
    · by_cases hz : (word16 range.quantity).val = 0
      · simp only [hz, ↓reduceIte, bind_ok]
        exact ⟨none, rfl, .QuantityOutOfRange, rfl⟩
      · by_cases hlim : (readLimit f).val < (word16 range.quantity).val
        · simp only [hz, hlim, ↓reduceIte, bind_ok]
          exact ⟨none, rfl, .QuantityOutOfRange, rfl⟩
        · simp only [hz, hlim, hadd, ↓reduceIte, bind_ok]
          exact ⟨none, rfl, .AddressOutOfRange, rfl⟩
  · push Not at hvalid
    obtain ⟨hz, hlim, hadd⟩ := hvalid
    have hlim' : ¬ (readLimit f).val < (word16 range.quantity).val := by omega
    have hadd' : ¬ 65536 < (word16 range.start).val + (word16 range.quantity).val := by omega
    simp only [hz, hlim', hadd', ↓reduceIte, bind_ok, read_code_effect, modbus.ReadRange.pz_write_eq]
    have hst : ∃ s1 s0, range.start.val = [s1, s0] := by
      have hl := range.start.property
      match range.start.val, hl with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have hqt : ∃ q1 q0, range.quantity.val = [q1, q0] := by
      have hl := range.quantity.property
      match range.quantity.val, hl with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    obtain ⟨s1, s0, hs⟩ := hst
    obtain ⟨q1, q0, hq⟩ := hqt
    have hb : (modbus.ReadRange.toBytes range).val = [s1, s0, q1, q0] := by
      rw [modbus.ReadRange.toBytes_val, range_bytes_effect, hs, hq]
      rfl
    simp only [Pz.arr_index _ _ (by decide : (0#usize).val < (4#usize).val),
      Pz.arr_index _ _ (by decide : (1#usize).val < (4#usize).val),
      Pz.arr_index _ _ (by decide : (2#usize).val < (4#usize).val),
      Pz.arr_index _ _ (by decide : (3#usize).val < (4#usize).val), hb, bind_ok]
    have e0 : [s1, s0, q1, q0][(0#usize).val]! = s1 := rfl
    have e1 : [s1, s0, q1, q0][(1#usize).val]! = s0 := rfl
    have e2 : [s1, s0, q1, q0][(2#usize).val]! = q1 := rfl
    have e3 : [s1, s0, q1, q0][(3#usize).val]! = q0 := rfl
    simp only [e0, e1, e2, e3]
    obtain ⟨pa, hpa, hw⟩ := putArray_new_writes
      (Std.Array.make 5#usize [readCodeByte f, s1, s0, q1, q0])
      (readCodeByte f :: (range.start.val ++ range.quantity.val))
      (by simp [Std.Array.make, hs, hq])
    rw [hpa, bind_ok]
    exact ⟨some pa, rfl, trivial, hw⟩

end ModbusEffect
