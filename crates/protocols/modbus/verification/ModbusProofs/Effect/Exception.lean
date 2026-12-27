import ModbusProofs.Effect.Constants

/-! # Effect lemmas for `modbus.encode_exception` and `ExceptionPdu` equality -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusEffect

abbrev ExceptionEmitter := emit.PutArray 2#usize

def exceptionEmitter : emit.Emit ExceptionEmitter :=
  emit.PutArray.Insts.Fictionet_codecEmitEmit 2#usize

private theorem finish_exception {a : Std.Array U8 2#usize} {fc code : U8}
    (hv : 128 ≤ fc.val) (ha : a.val = [fc, code]) :
    ∃ out : Option ExceptionEmitter, (do let pa ← emit.PutArray.new a; ok (some pa)) = ok out ∧
      match out with
      | none => fc.val < 128
      | some e => 128 ≤ fc.val ∧ Writes exceptionEmitter e [fc, code] := by
  obtain ⟨pa, hpa, hw⟩ := putArray_some_writes a [fc, code] ha
  exact ⟨some pa, hpa, hv, hw⟩

theorem encode_exception_effect (fc code : U8) :
    ∃ out, modbus.encode_exception fc code = ok out ∧ match out with
      | none => fc.val < 128
      | some e => 128 ≤ fc.val ∧ Writes exceptionEmitter e [fc, code] := by
  unfold modbus.encode_exception
  by_cases hv : 128 ≤ fc.val
  · have hn : ¬ fc < 128#u8 := by scalar_tac
    simp only [hn, ↓reduceIte, modbus.ExceptionPdu.pz_write_eq, bind_ok]
    apply finish_exception hv
    rw [modbus.ExceptionPdu.toBytes_val]
    simp [modbus.ExceptionPdu.bytes]
  · have hn : fc < 128#u8 := by scalar_tac
    simp only [hn, ↓reduceIte]
    exact ⟨none, rfl, by omega⟩

theorem exception_pdu_eq_effect (v w : modbus.ExceptionPdu) :
    ∃ r, modbus.ExceptionPdu.Insts.CoreCmpPartialEqExceptionPdu.eq v w = ok r ∧
      (r = true ↔ v = w) := by
  obtain ⟨f, c⟩ := v
  obtain ⟨f', c'⟩ := w
  by_cases hf : f = f' <;>
    simp [modbus.ExceptionPdu.Insts.CoreCmpPartialEqExceptionPdu.eq, hf,
      modbus.ExceptionPdu.mk.injEq]

end ModbusEffect
