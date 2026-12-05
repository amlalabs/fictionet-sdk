import ModbusProofs.Lemmas.MaskWrite
import ModbusProofs.Lemmas.MaskSpec

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusMaskEmit

open ModbusHeader (word)

abbrev MaskEmitter := emit.PutArray 7#usize

def emitter : emit.Emit MaskEmitter := emit.PutArray.Insts.Fictionet_codecEmitEmit 7#usize

def request (v : modbus.MaskWrite) : Modbus.Request :=
  ModbusMaskSpec.request (word v.address).val (word v.and_mask).val (word v.or_mask).val

def response (v : modbus.MaskWrite) : Modbus.Response :=
  ModbusMaskSpec.response (word v.address).val (word v.and_mask).val (word v.or_mask).val

/-- Construction returns for every native value and writes exactly its
seven wire bytes, across every sequence of output rooms. -/
theorem encode_mask_write_spec (v : modbus.MaskWrite) :
    ∃ e, modbus.encode_mask_write v = ok (some e) ∧
      Writes emitter e (Modbus.encodeRequest (request v)) := by
  unfold modbus.encode_mask_write
  rw [modbus.MaskWrite.pz_write_eq, bind_ok]
  obtain ⟨a1, a0, ha⟩ := ModbusHeader.two v.address
  obtain ⟨n1, n0, hn⟩ := ModbusHeader.two v.and_mask
  obtain ⟨o1, o0, ho⟩ := ModbusHeader.two v.or_mask
  have hb : (modbus.MaskWrite.toBytes v).val = [a1, a0, n1, n0, o1, o0] := by
    simp [modbus.MaskWrite.bytes, ha, hn, ho]
  simp only [Pz.arr_index _ _ (by decide : (0#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (1#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (2#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (3#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (4#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (5#usize).val < (6#usize).val), hb, bind_ok]
  apply ModbusHeader.put_some
  simp only [request, ModbusMaskSpec.canonical, ← ModbusHeader.field_bytes, ha, hn, ho]
  simp [Std.Array.make, show byte 22 = 22#u8 by decide]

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

theorem encodeRequestComplete (a n o : Nat)
    (h : ∃ b, Modbus.EncodesRequest (ModbusMaskSpec.request a n o) b) :
    ∃ (v : modbus.MaskWrite) (e : MaskEmitter),
      request v = ModbusMaskSpec.request a n o ∧
      modbus.encode_mask_write v = ok (some e) ∧
      Writes emitter e (Modbus.encodeRequest (ModbusMaskSpec.request a n o)) := by
  obtain ⟨ha, hn, ho⟩ := ModbusMaskSpec.request_bounds a n o h
  let v : modbus.MaskWrite := ⟨core.num.U16.to_be_bytes (uintOf .U16 a),
    core.num.U16.to_be_bytes (uintOf .U16 n), core.num.U16.to_be_bytes (uintOf .U16 o)⟩
  have hv : request v = ModbusMaskSpec.request a n o := by
    simp only [request, v, word, Pz.be16_from_to, uintOf_val]
    rw [Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hn),
      Nat.mod_eq_of_lt (by simpa using ho)]
  obtain ⟨e, he, hw⟩ := encode_mask_write_spec v
  exact ⟨v, e, hv, he, by simpa only [hv] using hw⟩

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

theorem encodeNormalComplete (a n o : Nat)
    (h : ∃ q b, Modbus.EncodesResponse q (ModbusMaskSpec.response a n o) b) :
    ∃ (v : modbus.MaskWrite) (e : MaskEmitter),
      response v = ModbusMaskSpec.response a n o ∧
      modbus.encode_mask_write v = ok (some e) ∧
      Writes emitter e (Modbus.encodeRequest (ModbusMaskSpec.request a n o)) := by
  obtain ⟨q, b, hb⟩ := h
  obtain ⟨ha, hn, ho⟩ := ModbusMaskSpec.normal_bounds q a n o b hb
  let v : modbus.MaskWrite := ⟨core.num.U16.to_be_bytes (uintOf .U16 a),
    core.num.U16.to_be_bytes (uintOf .U16 n), core.num.U16.to_be_bytes (uintOf .U16 o)⟩
  have fields : (word v.address).val = a ∧ (word v.and_mask).val = n ∧ (word v.or_mask).val = o := by
    simp only [v, word, Pz.be16_from_to, uintOf_val]
    exact ⟨Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hn),
      Nat.mod_eq_of_lt (by simpa using ho)⟩
  obtain ⟨e, he, hw⟩ := encode_mask_write_spec v
  exact ⟨v, e, by simp only [response, fields.1, fields.2.1, fields.2.2], he,
    by simpa only [request, fields.1, fields.2.1, fields.2.2] using hw⟩

#print axioms encode_mask_write_spec
#print axioms encodeRequestSound
#print axioms encodeRequestPadding
#print axioms encodeRequestComplete
#print axioms encodeNormal
#print axioms encodeNormalSound
#print axioms encodeNormalComplete

end ModbusMaskEmit
