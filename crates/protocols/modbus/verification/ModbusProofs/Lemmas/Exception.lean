import ModbusProofs.Lemmas.Adu
import ModbusProofs.Effect.Exception

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusException

abbrev ExceptionEmitter := ModbusEffect.ExceptionEmitter
def emitter : emit.Emit ExceptionEmitter := ModbusEffect.exceptionEmitter

/-- A function byte with its most significant bit set is its own exception
function code ([APP] 4.1, `exceptionFcByte`). -/
theorem exceptionFcByte_self (fc : U8) (h : 128 ≤ fc.val) : Modbus.exceptionFcByte fc = fc := by
  have : ¬ fc.val < 0x80 := by omega
  simp [Modbus.exceptionFcByte, this]

/-- The bytes an exception function code byte takes ([APP] 4.1): at least 128. -/
theorem exceptionFcByte_high (fcb : U8) : 128 ≤ (Modbus.exceptionFcByte fcb).val := by
  unfold Modbus.exceptionFcByte
  split
  · rename_i h
    rw [byte_val]
    omega
  · omega

/-- The translated encoder returns on every input. It refuses exactly the
bytes that are no exception function code, and otherwise writes the
exception PDU of [APP] 4.1: the exception function code, then the code. -/
theorem encode_exception_refines (fc code : U8) :
    ∃ out, modbus.encode_exception fc code = ok out ∧ match out with
      | none => fc.val < 128
      | some e => 128 ≤ fc.val ∧ Writes emitter e [Modbus.exceptionFcByte fc, code] := by
  obtain ⟨out, ho, heff⟩ := ModbusEffect.encode_exception_effect fc code
  refine ⟨out, ho, ?_⟩
  cases out with
  | none => exact heff
  | some e =>
    obtain ⟨hv, hw⟩ := heff
    rw [exceptionFcByte_self fc hv]
    exact ⟨hv, hw⟩

theorem encodeExceptionSound (fc code : U8) (e : ExceptionEmitter)
    (he : modbus.encode_exception fc code = ok (some e)) :
    128 ≤ fc.val ∧ Writes emitter e [Modbus.exceptionFcByte fc, code] := by
  obtain ⟨out, ho, hr⟩ := encode_exception_refines fc code
  rw [he] at ho
  have hout : some e = out := by simpa only [ok.injEq] using ho
  subst out
  exact hr

/-- For every request function byte, the encoder given its exception
function code writes the exception PDU of [APP] 4.1 that `ResponseAdu`
answers with. -/
theorem encodeExceptionComplete (fcb code : U8) :
    ∃ e, modbus.encode_exception (Modbus.exceptionFcByte fcb) code = ok (some e) ∧
      Writes emitter e [Modbus.exceptionFcByte fcb, code] := by
  obtain ⟨out, ho, hr⟩ := encode_exception_refines (Modbus.exceptionFcByte fcb) code
  have hh := exceptionFcByte_high fcb
  cases out with
  | none => simp only at hr; omega
  | some e =>
    refine ⟨e, ho, ?_⟩
    have h2 := hr.2
    rw [exceptionFcByte_self _ hh] at h2
    exact h2

theorem clone_spec (v : modbus.ExceptionPdu) : modbus.ExceptionPdu.Insts.CoreCloneClone.clone v = ok v := rfl
theorem assert_fields_spec (v : modbus.ExceptionPdu) :
    modbus.ExceptionPdu.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl
theorem eq_spec (v w : modbus.ExceptionPdu) :
    ∃ r, modbus.ExceptionPdu.Insts.CoreCmpPartialEqExceptionPdu.eq v w = ok r ∧
      (r = true ↔ v = w) :=
  ModbusEffect.exception_pdu_eq_effect v w

#print axioms encode_exception_refines
#print axioms encodeExceptionSound
#print axioms encodeExceptionComplete
#print axioms eq_spec

end ModbusException
