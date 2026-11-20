import ModbusAdu

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusException

abbrev ExceptionEmitter := emit.PutArray 2#usize
def emitter : emit.Emit ExceptionEmitter := emit.PutArray.Insts.Fictionet_codecEmitEmit 2#usize

theorem encode_exception_refines (fc code : U8) :
    ∃ out, modbus.encode_exception fc code = ok out ∧ match out with
      | none => fc.val < 128
      | some e => 128 ≤ fc.val ∧ Writes emitter e (Modbus.Interface.exceptionPdu fc.val code) := by
  unfold modbus.encode_exception
  by_cases hv : 128 ≤ fc.val
  · have hn : ¬ fc < 128#u8 := by scalar_tac
    simp only [hn, ↓reduceIte, modbus.ExceptionPdu.pz_write_eq, bind_ok]
    obtain ⟨pa, hpa⟩ : ∃ pa, emit.PutArray.new (modbus.ExceptionPdu.toBytes ⟨fc, code⟩) = ok pa :=
      ⟨⟨modbus.ExceptionPdu.toBytes ⟨fc, code⟩, 0#usize⟩, by simp [emit.PutArray.new]⟩
    simp only [hpa, bind_ok]
    refine ⟨some pa, rfl, hv, ?_⟩
    have hw := putArray_writes _ pa hpa
    simpa [emitter, Modbus.Interface.exceptionPdu, byte_val_self, modbus.ExceptionPdu.bytes]
      using hw
  · have hn : fc < 128#u8 := by scalar_tac
    simp only [hn, ↓reduceIte]
    exact ⟨none, rfl, by omega⟩

theorem encodeExceptionSound (fc code : U8) (e : ExceptionEmitter)
    (he : modbus.encode_exception fc code = ok (some e)) :
    128 ≤ fc.val ∧ fc.val < 256 ∧
      Writes emitter e (Modbus.Interface.exceptionPdu fc.val code) := by
  obtain ⟨out, ho, hr⟩ := encode_exception_refines fc code
  rw [he] at ho
  have hout : some e = out := by simpa only [ok.injEq] using ho
  subst out
  exact ⟨hr.1, val_lt fc, hr.2⟩

theorem encodeExceptionComplete (fc : Nat) (code : U8) (hmin : 128 ≤ fc) (hmax : fc < 256) :
    ∃ (f : U8) (e : ExceptionEmitter), f.val = fc ∧
      modbus.encode_exception f code = ok (some e) ∧
      Writes emitter e (Modbus.Interface.exceptionPdu fc code) := by
  let f := uintOf .U8 fc
  have hf : f.val = fc := by
    change (uintOf .U8 fc).val = fc
    rw [uintOf_val]
    exact Nat.mod_eq_of_lt hmax
  obtain ⟨out, ho, hr⟩ := encode_exception_refines f code
  cases out with
  | none => rw [hf] at hr; omega
  | some e => exact ⟨f, e, hf, ho, by simpa only [hf] using hr.2⟩

theorem clone_spec (v : modbus.ExceptionPdu) : modbus.ExceptionPdu.Insts.CoreCloneClone.clone v = ok v := rfl
theorem assert_fields_spec (v : modbus.ExceptionPdu) :
    modbus.ExceptionPdu.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl
theorem eq_spec (v w : modbus.ExceptionPdu) :
    ∃ r, modbus.ExceptionPdu.Insts.CoreCmpPartialEqExceptionPdu.eq v w = ok r ∧
      (r = true ↔ v = w) := by
  obtain ⟨f, c⟩ := v
  obtain ⟨f', c'⟩ := w
  by_cases hf : f = f' <;>
    simp [modbus.ExceptionPdu.Insts.CoreCmpPartialEqExceptionPdu.eq, hf,
      modbus.ExceptionPdu.mk.injEq]

#print axioms encode_exception_refines
#print axioms encodeExceptionSound
#print axioms encodeExceptionComplete
#print axioms eq_spec

end ModbusException
