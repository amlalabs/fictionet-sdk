import ModbusProofs.Lemmas.MaskWrite
import ModbusProofs.Lemmas.MaskSpec

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusMaskEmit

open ModbusHeader (word)

abbrev MaskEmitter := ModbusEffect.MaskEmitter

def emitter : emit.Emit MaskEmitter := ModbusEffect.maskEmitter

def request (v : modbus.MaskWrite) : Modbus.Request :=
  ModbusMaskSpec.request (word v.address).val (word v.and_mask).val (word v.or_mask).val

def response (v : modbus.MaskWrite) : Modbus.Response :=
  ModbusMaskSpec.response (word v.address).val (word v.and_mask).val (word v.or_mask).val

/-- Construction returns for every native value and writes exactly its
seven wire bytes, across every sequence of output rooms. -/
theorem encode_mask_write_spec (v : modbus.MaskWrite) :
    ∃ e, modbus.encode_mask_write v = ok (some e) ∧
      Writes emitter e (Modbus.encodeRequest (request v)) := by
  obtain ⟨e, he, hw⟩ := ModbusEffect.encode_mask_write_effect v
  refine ⟨e, he, ?_⟩
  rw [ModbusHeader.field_bytes v.address, ModbusHeader.field_bytes v.and_mask,
    ModbusHeader.field_bytes v.or_mask] at hw
  simpa only [emitter, request, ModbusMaskSpec.canonical, show byte 22 = 22#u8 by decide,
    List.append_assoc] using hw

theorem encodeRequestSound (v : modbus.MaskWrite) (e : MaskEmitter)
    (he : modbus.encode_mask_write v = ok (some e)) :
    Writes emitter e (Modbus.encodeRequest (request v)) ∧
      Modbus.EncodesRequest (request v) (Modbus.encodeRequest (request v)) := by
  obtain ⟨out, hout, hw⟩ := encode_mask_write_spec v
  have h := he.symm.trans hout
  simp only [ok.injEq, Option.some.injEq] at h
  subst out
  have ha := (word v.address).hmax
  have hn := (word v.and_mask).hmax
  have ho := (word v.or_mask).hmax
  exact ⟨hw, ModbusMaskSpec.decoded _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac)⟩

theorem encodeRequestPadding (v : modbus.MaskWrite) :
    Modbus.RequestPaddingZero (Modbus.encodeRequest (request v)) := ModbusMaskSpec.padding _ _ _

/-- Witness of a native encoding for a Mask Write Register request. -/
structure EncodedMaskRequestWitness (a n o : Nat) where
  v : modbus.MaskWrite
  e : MaskEmitter
  request_eq : request v = ModbusMaskSpec.request a n o
  run : modbus.encode_mask_write v = ok (some e)
  writes : Writes emitter e (Modbus.encodeRequest (ModbusMaskSpec.request a n o))

theorem encodeRequestComplete (a n o : Nat)
    (h : ∃ b, Modbus.EncodesRequest (ModbusMaskSpec.request a n o) b) :
    Nonempty (EncodedMaskRequestWitness a n o) := by
  obtain ⟨ha, hn, ho⟩ := ModbusMaskSpec.request_bounds a n o h
  let v : modbus.MaskWrite := ModbusEffect.maskOf (uintOf .U16 a) (uintOf .U16 n) (uintOf .U16 o)
  have hf := ModbusEffect.maskOf_fields (uintOf .U16 a) (uintOf .U16 n) (uintOf .U16 o)
  have hv : request v = ModbusMaskSpec.request a n o := by
    simp only [request, v, hf.address, hf.and_mask, hf.or_mask, word, ModbusEffect.word16,
      Pz.be16_from_to, uintOf_val]
    rw [Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hn),
      Nat.mod_eq_of_lt (by simpa using ho)]
  obtain ⟨e, he, hw⟩ := encode_mask_write_spec v
  exact ⟨{ v, e, request_eq := hv, run := he, writes := by simpa only [hv] using hw }⟩

theorem encodeNormal (v : modbus.MaskWrite) (e : MaskEmitter)
    (he : modbus.encode_mask_write v = ok (some e)) :
    Writes emitter e (Modbus.encodeRequest (request v)) ∧
      Modbus.EncodesResponse (request v) (response v) (Modbus.encodeRequest (request v)) := by
  have hw := (encodeRequestSound v e he).1
  have ha := (word v.address).hmax
  have hn := (word v.and_mask).hmax
  have ho := (word v.or_mask).hmax
  exact ⟨hw, ModbusMaskSpec.normal_decoded _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac)⟩

theorem encodeNormalSound (v : modbus.MaskWrite) (e : MaskEmitter)
    (he : modbus.encode_mask_write v = ok (some e)) :
    Writes emitter e (Modbus.encodeRequest (request v)) ∧
      (∃ q, Modbus.EncodesResponse q (response v) (Modbus.encodeRequest (request v))) ∧
      ∀ q, (∃ b, Modbus.EncodesResponse q (response v) b) →
        Modbus.EncodesResponse q (response v) (Modbus.encodeRequest (request v)) := by
  have hw := (encodeRequestSound v e he).1
  have ha := (word v.address).hmax
  have hn := (word v.and_mask).hmax
  have ho := (word v.or_mask).hmax
  exact ⟨hw, ModbusMaskSpec.normal_sound _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac)⟩

/-- Witness of a native encoding for a Mask Write Register normal response. -/
structure EncodedMaskNormalWitness (a n o : Nat) where
  v : modbus.MaskWrite
  e : MaskEmitter
  response_eq : response v = ModbusMaskSpec.response a n o
  run : modbus.encode_mask_write v = ok (some e)
  writes : Writes emitter e (Modbus.encodeRequest (ModbusMaskSpec.request a n o))

theorem encodeNormalComplete (a n o : Nat)
    (h : ∃ q b, Modbus.EncodesResponse q (ModbusMaskSpec.response a n o) b) :
    Nonempty (EncodedMaskNormalWitness a n o) := by
  obtain ⟨q, b, hb⟩ := h
  obtain ⟨ha, hn, ho⟩ := ModbusMaskSpec.normal_bounds q a n o b hb
  let v : modbus.MaskWrite := ModbusEffect.maskOf (uintOf .U16 a) (uintOf .U16 n) (uintOf .U16 o)
  have hf := ModbusEffect.maskOf_fields (uintOf .U16 a) (uintOf .U16 n) (uintOf .U16 o)
  have fields : (word v.address).val = a ∧ (word v.and_mask).val = n ∧ (word v.or_mask).val = o := by
    simp only [v, hf.address, hf.and_mask, hf.or_mask, word, ModbusEffect.word16,
      Pz.be16_from_to, uintOf_val]
    exact ⟨Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hn),
      Nat.mod_eq_of_lt (by simpa using ho)⟩
  obtain ⟨e, he, hw⟩ := encode_mask_write_spec v
  exact ⟨{
    v, e
    response_eq := by simp only [response, fields.1, fields.2.1, fields.2.2]
    run := he
    writes := by simpa only [request, fields.1, fields.2.1, fields.2.2] using hw
  }⟩

#print axioms encode_mask_write_spec
#print axioms encodeRequestSound
#print axioms encodeRequestPadding
#print axioms encodeRequestComplete
#print axioms encodeNormal
#print axioms encodeNormalSound
#print axioms encodeNormalComplete

end ModbusMaskEmit
