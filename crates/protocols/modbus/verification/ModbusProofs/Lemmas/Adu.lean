import ModbusProofs.Lemmas.Frame
import ModbusProofs.Effect.EncodeAdu

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusAdu

abbrev AduEmitter := ModbusEffect.AduEmitter

def emitter : emit.Emit AduEmitter := ModbusEffect.aduEmitter

/-- Fields and bytes, with no encoding decisions in the projection. -/
def adu (t p : U16) (u : U8) (bytes : Bytes) : Modbus.Adu := ⟨t.val, p.val, u, bytes⟩

/-- The translated constructor returns on every input. It refuses exactly
unrepresentable ADUs; otherwise its emitter writes their specification bytes,
across any sequence of output rooms. -/
theorem encode_adu_refines (t p : U16) (u : U8) (sl : Slice U8) :
    ∃ out, modbus.encode_adu t p u sl = ok out ∧ match out with
      | none => ¬ (adu t p u sl.val).WellFormed
      | some e => (adu t p u sl.val).WellFormed ∧
          Writes emitter e (Modbus.encodeAdu (adu t p u sl.val)) := by
  obtain ⟨out, ho, heff⟩ := ModbusEffect.encode_adu_effect t p u sl
  refine ⟨out, ho, ?_⟩
  cases out with
  | none =>
    simp only [adu, Modbus.Adu.WellFormed, Modbus.maxPduLength]
    omega
  | some e =>
    obtain ⟨hmin, hmax, hw⟩ := heff
    refine ⟨?_, ?_⟩
    · simp only [adu, Modbus.Adu.WellFormed, Modbus.maxPduLength]
      have ht := t.hmax
      have hp := p.hmax
      scalar_tac
    · simpa only [emitter, adu, Modbus.encodeAdu, Modbus.u16, List.append_assoc,
        List.singleton_append] using hw

theorem encodeAduSound (t p : U16) (u : U8) (sl : Slice U8) (e : AduEmitter)
    (he : modbus.encode_adu t p u sl = ok (some e)) :
    ∃ wire, Writes emitter e wire ∧ Modbus.EncodesAdu (adu t p u sl.val) wire := by
  obtain ⟨out, ho, hr⟩ := encode_adu_refines t p u sl
  rw [he] at ho
  have hout : some e = out := by simpa only [ok.injEq] using ho
  subst out
  exact ⟨_, hr.2, hr.1, rfl⟩

theorem encodeAduComplete_inputs (t p : U16) (u : U8) (sl : Slice U8)
    (h : (adu t p u sl.val).WellFormed) :
    ∃ e, modbus.encode_adu t p u sl = ok (some e) := by
  obtain ⟨out, ho, hr⟩ := encode_adu_refines t p u sl
  cases out with
  | none => exact False.elim (hr h)
  | some e => exact ⟨e, ho⟩

/-- Witness of a native encoding for a well-formed specification ADU. -/
structure EncodedAduWitness (a : Modbus.Adu) where
  t : U16
  p : U16
  sl : Slice U8
  e : AduEmitter
  adu_eq : adu t p a.unitId sl.val = a
  run : modbus.encode_adu t p a.unitId sl = ok (some e)
  writes : Writes emitter e (Modbus.encodeAdu a)

/-- Every well-formed ADU in the specification has representable inputs
and gets an emitter for exactly its bytes. No spec-valid value is omitted. -/
theorem encodeAduComplete (a : Modbus.Adu) (ha : a.WellFormed) :
    Nonempty (EncodedAduWitness a) := by
  obtain ⟨ht, hp, hmin, hmax⟩ := ha
  let t := uintOf .U16 a.transactionId
  let p := uintOf .U16 a.protocolId
  have htv : t.val = a.transactionId := by
    change (uintOf .U16 a.transactionId).val = a.transactionId
    rw [uintOf_val]
    exact Nat.mod_eq_of_lt ht
  have hpv : p.val = a.protocolId := by
    change (uintOf .U16 a.protocolId).val = a.protocolId
    rw [uintOf_val]
    exact Nat.mod_eq_of_lt hp
  have hsize : a.pdu.length ≤ Usize.max := by
    simp only [Modbus.maxPduLength] at hmax
    scalar_tac
  let sl := Slice.from a.pdu hsize
  have hv : adu t p a.unitId sl.val = a := by
    cases a
    simp only [adu, sl, Slice.from_val, htv, hpv]
  have hvalid : (adu t p a.unitId sl.val).WellFormed := by
    rw [hv]
    exact ⟨ht, hp, hmin, hmax⟩
  obtain ⟨e, he⟩ := encodeAduComplete_inputs t p a.unitId sl hvalid
  obtain ⟨wire, hw, _, hb⟩ := encodeAduSound t p a.unitId sl e he
  exact ⟨{ t, p, sl, e, adu_eq := hv, run := he, writes := by rwa [hb, hv] at hw }⟩

theorem encodeAdu_wire (t p : U16) (u : U8) (sl : Slice U8) (e : AduEmitter)
    (he : modbus.encode_adu t p u sl = ok (some e)) (rest : Bytes) :
    ∃ wire, Writes emitter e wire ∧
      Modbus.decodeFrame (wire ++ rest) = .adu (adu t p u sl.val) rest := by
  obtain ⟨wire, hw, ha, hb⟩ := encodeAduSound t p u sl e he
  exact ⟨wire, hw, hb ▸ Modbus.decodeFrame_encodeAdu _ rest ha⟩

#print axioms encode_adu_refines
#print axioms encodeAduSound
#print axioms encodeAduComplete
#print axioms encodeAdu_wire

end ModbusAdu
