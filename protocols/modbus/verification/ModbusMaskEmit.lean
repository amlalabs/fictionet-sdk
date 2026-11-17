import ModbusMaskWrite
import ModbusMaskSpec

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusMaskEmit

local notation "ML" => modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw

abbrev MaskEmitter := parse.Seq (emit.PutUint parse.Be 1#usize)
  (parse.Seq (emit.PutUint parse.Be 2#usize)
    (parse.Seq (emit.PutUint parse.Be 2#usize) (emit.PutUint parse.Be 2#usize)))

def emitter : emit.Emit MaskEmitter := parse.Seq.Insts.Fictionet_codecEmitEmit
  (emit.PutUint.Insts.Fictionet_codecEmitEmit 1#usize parse.Be.Insts.Fictionet_codecParseEndian)
  (ML).emitEmitInst

def request (v : modbus.MaskWrite) : Modbus.Request :=
  ModbusMaskSpec.request v.address.val v.and_mask.val v.or_mask.val

def response (v : modbus.MaskWrite) : Modbus.Response :=
  ModbusMaskSpec.response v.address.val v.and_mask.val v.or_mask.val

/-- Construction returns for every native value and writes exactly its
seven wire bytes, across every sequence of output rooms. -/
theorem encode_mask_write_spec (v : modbus.MaskWrite) :
    ∃ e, modbus.encode_mask_write v = ok (some e) ∧
      Writes emitter e (Modbus.encodeRequest (request v)) := by
  unfold modbus.encode_mask_write
  simp only [lift, bind_ok]
  obtain ⟨head, hh, hw⟩ := u8_emitter 22#u8 (Array.to_slice (Std.Array.empty U8))
  have hh' : U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.emitter
      22#u8 (Array.to_slice (Std.Array.empty U8)) = ok (.Ok head) := hh
  simp only [hh', bind_ok]
  obtain ⟨body, hb, bw⟩ := ModbusMaskWrite.layout_emitter v (Array.to_slice (Std.Array.empty U8))
  have hb' : modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.emitter
      v (Array.to_slice (Std.Array.empty U8)) = ok (.Ok body) := hb
  simp only [hb', bind_ok]
  obtain ⟨e, he⟩ : ∃ e, parse.Seq.new head body = ok e := ⟨_, seq_new head body⟩
  rw [he, bind_ok]
  refine ⟨e, rfl, ?_⟩
  have hs := seq_writes _ _ hw bw e he
  simpa only [emitter, request, ModbusMaskSpec.canonical,
    show beBytes 1 (22#u8).val = [byte 22] by decide, List.singleton_append,
    List.append_assoc] using hs

theorem encodeRequestSound (v : modbus.MaskWrite) (e : MaskEmitter)
    (he : modbus.encode_mask_write v = ok (some e)) :
    Writes emitter e (Modbus.encodeRequest (request v)) ∧
      Modbus.EncodesRequest (request v) (Modbus.encodeRequest (request v)) := by
  obtain ⟨out, hout, hw⟩ := encode_mask_write_spec v
  have h := he.symm.trans hout
  simp only [ok.injEq, Option.some.injEq] at h
  subst out
  have ha := v.address.hmax
  have hn := v.and_mask.hmax
  have ho := v.or_mask.hmax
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
  let v : modbus.MaskWrite := ⟨uintOf .U16 a, uintOf .U16 n, uintOf .U16 o⟩
  have hv : request v = ModbusMaskSpec.request a n o := by
    simp only [request, v, uintOf_val]
    rw [Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hn),
      Nat.mod_eq_of_lt (by simpa using ho)]
  obtain ⟨e, he, hw⟩ := encode_mask_write_spec v
  exact ⟨v, e, hv, he, by simpa only [hv] using hw⟩

theorem encodeNormal (v : modbus.MaskWrite) (e : MaskEmitter)
    (he : modbus.encode_mask_write v = ok (some e)) :
    Writes emitter e (Modbus.encodeRequest (request v)) ∧
      Modbus.EncodesResponse (request v) (response v) (Modbus.encodeRequest (request v)) := by
  have hw := (encodeRequestSound v e he).1
  have ha := v.address.hmax
  have hn := v.and_mask.hmax
  have ho := v.or_mask.hmax
  exact ⟨hw, ModbusMaskSpec.normal_decoded _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac)⟩

theorem encodeNormalSound (v : modbus.MaskWrite) (e : MaskEmitter)
    (he : modbus.encode_mask_write v = ok (some e)) :
    Writes emitter e (Modbus.encodeRequest (request v)) ∧
      (∃ q, Modbus.EncodesResponse q (response v) (Modbus.encodeRequest (request v))) ∧
      ∀ q, (∃ b, Modbus.EncodesResponse q (response v) b) →
        Modbus.EncodesResponse q (response v) (Modbus.encodeRequest (request v)) := by
  have hw := (encodeRequestSound v e he).1
  have ha := v.address.hmax
  have hn := v.and_mask.hmax
  have ho := v.or_mask.hmax
  exact ⟨hw, ModbusMaskSpec.normal_sound _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac)⟩

theorem encodeNormalComplete (a n o : Nat)
    (h : ∃ q b, Modbus.EncodesResponse q (ModbusMaskSpec.response a n o) b) :
    ∃ (v : modbus.MaskWrite) (e : MaskEmitter),
      response v = ModbusMaskSpec.response a n o ∧
      modbus.encode_mask_write v = ok (some e) ∧
      Writes emitter e (Modbus.encodeRequest (ModbusMaskSpec.request a n o)) := by
  obtain ⟨q, b, hb⟩ := h
  obtain ⟨ha, hn, ho⟩ := ModbusMaskSpec.normal_bounds q a n o b hb
  let v : modbus.MaskWrite := ⟨uintOf .U16 a, uintOf .U16 n, uintOf .U16 o⟩
  have fields : v.address.val = a ∧ v.and_mask.val = n ∧ v.or_mask.val = o := by
    simp only [v, uintOf_val]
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
