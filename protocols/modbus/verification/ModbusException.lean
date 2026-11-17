import ModbusAdu

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusException

local notation "EL" => modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw

abbrev ExceptionEmitter := parse.Seq (emit.PutUint parse.Be 1#usize) (emit.PutUint parse.Be 1#usize)
def emitter : emit.Emit ExceptionEmitter := (EL).emitEmitInst

theorem values_spec (v : modbus.ExceptionPdu) :
    modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.values v =
      ok (v.function, v.code, ()) := rfl

theorem layout_emitter (v : modbus.ExceptionPdu) (bytes : Slice U8) :
    EmitsAs (EL).emitEmitInst ((EL).emitter v bytes)
      (if 128 ≤ v.function.val then .Ok [v.function, v.code] else .Err .Tag) := by
  have hc := emits_cons _ id (from_same _) _ _ v.function _ bytes _ _
    (u8_emitter v.function bytes)
    (emits_last _ id (from_same _) _ v.code bytes _ (u8_emitter v.code bytes))
  simp only [mapRefusal, thenOutcome] at hc
  have hf : beBytes 1 v.function.val = [v.function] := by simp [beBytes, byte_val_self]
  have hcode : beBytes 1 v.code.val = [v.code] := by simp [beBytes, byte_val_self]
  change EmitsAs _ (modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.emitter v bytes) _
  unfold modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.emitter
  rw [values_spec, bind_ok]
  by_cases h : 128 ≤ v.function.val
  · simp [h]
    simpa only [hf, hcode, List.singleton_append] using hc
  · simp [h, EmitsAs]

theorem encode_exception_refines (fc code : U8) :
    ∃ out, modbus.encode_exception fc code = ok out ∧ match out with
      | none => fc.val < 128
      | some e => 128 ≤ fc.val ∧ Writes emitter e (Modbus.Interface.exceptionPdu fc.val code) := by
  unfold modbus.encode_exception
  simp only [lift, bind_ok]
  have h := layout_emitter ⟨fc, code⟩ (Array.to_slice (Std.Array.empty U8))
  by_cases hv : 128 ≤ fc.val
  · simp only [hv, ↓reduceIte] at h
    obtain ⟨e, he, hw⟩ := h
    have he' : modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.emitter ⟨fc, code⟩ (Array.to_slice (Std.Array.empty U8)) = ok (.Ok e) := he
    rw [he', bind_ok]
    exact ⟨some e, rfl, hv, by simpa only [emitter, Modbus.Interface.exceptionPdu, byte_val_self] using hw⟩
  · simp only [hv, ↓reduceIte] at h
    have he' : modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.emitter ⟨fc, code⟩ (Array.to_slice (Std.Array.empty U8)) = ok (.Err .Tag) := h
    rw [he', bind_ok]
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
theorem seen_clone_spec (v : modbus.ExceptionPdu.CODEC.Seen) :
    modbus.ExceptionPdu.CODEC.Seen.Insts.CoreCloneClone.clone v = ok v := rfl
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
theorem from_values_spec (f c : U8) :
    modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.from_values (f, c, ()) = ok ⟨f, c⟩ := rfl

#print axioms layout_emitter
#print axioms encode_exception_refines
#print axioms encodeExceptionSound
#print axioms encodeExceptionComplete
#print axioms eq_spec

end ModbusException
