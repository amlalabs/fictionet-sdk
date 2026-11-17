import ModbusRead

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusReadEmit

local notation "RL" => modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw

abbrev ReadEmitter := parse.Seq (emit.PutUint parse.Be 1#usize)
  (parse.Seq (emit.PutUint parse.Be 2#usize) (emit.PutUint parse.Be 2#usize))
def emitter : emit.Emit ReadEmitter := parse.Seq.Insts.Fictionet_codecEmitEmit
  (emit.PutUint.Insts.Fictionet_codecEmitEmit 1#usize parse.Be.Insts.Fictionet_codecParseEndian)
  (RL).emitEmitInst

def request (f : modbus.ReadFunction) (r : modbus.ReadRange) : Modbus.Request :=
  ModbusReadSpec.request (ModbusRead.functionCode f) r.start.val r.quantity.val

theorem codes (f : modbus.ReadFunction) : ModbusRead.functionCode f = 1 ∨
    ModbusRead.functionCode f = 2 ∨ ModbusRead.functionCode f = 3 ∨ ModbusRead.functionCode f = 4 := by
  cases f <;> simp [ModbusRead.functionCode]

theorem read_code_spec (f : modbus.ReadFunction) :
    modbus.read_code f = ok (Wire.byte (ModbusRead.functionCode f)) := by
  cases f <;> rfl

/-- Every input returns. A successful emitter writes the canonical PDU
and an invalid request produces no emitter. -/
theorem encode_read_refines (f : modbus.ReadFunction) (range : modbus.ReadRange) :
    ∃ out, modbus.encode_read f range = ok out ∧ match out with
      | none => ¬∃ bytes, Modbus.EncodesRequest (request f range) bytes
      | some e => Writes emitter e (Modbus.encodeRequest (request f range)) ∧
          Modbus.EncodesRequest (request f range) (Modbus.encodeRequest (request f range)) := by
  unfold modbus.encode_read
  obtain ⟨r, hr, hv⟩ := ModbusRead.validate_read_spec f range
  rw [hr, bind_ok]
  cases r with
  | Err error =>
      refine ⟨none, rfl, ?_⟩
      intro h
      have hc := ModbusReadSpec.fields_complete _ _ _ (codes f) h
      rw [hc] at hv
      cases error <;> cases hv
  | Ok found =>
      have hfields : ModbusReadSpec.fields (ModbusRead.functionCode f) range.start.val range.quantity.val =
          .ok (request f found) := hv.symm
      have heq : request f found = request f range := ModbusReadSpec.fields_result hfields
      simp only [read_code_spec, lift, bind_ok]
      obtain ⟨head, hhead, hhw⟩ := u8_emitter (Wire.byte (ModbusRead.functionCode f))
        (Array.to_slice (Std.Array.empty U8))
      have hhead' : U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.emitter
          (Wire.byte (ModbusRead.functionCode f)) (Array.to_slice (Std.Array.empty U8)) = ok (.Ok head) := hhead
      simp only [hhead', bind_ok]
      obtain ⟨body, hbody, hbw⟩ := ModbusReadRange.range_emitter found (Array.to_slice (Std.Array.empty U8))
      have hbody' : modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.emitter
          found (Array.to_slice (Std.Array.empty U8)) = ok (.Ok body) := hbody
      simp only [hbody', bind_ok]
      obtain ⟨e, he⟩ : ∃ e, parse.Seq.new head body = ok e := ⟨⟨head, body, false, false, false⟩, rfl⟩
      simp only [he, bind_ok]
      refine ⟨some e, rfl, ?_, ?_⟩
      · have hw := seq_writes _ _ hhw hbw e he
        have hbyte : beBytes 1 (Wire.byte (ModbusRead.functionCode f)).val =
            [Wire.byte (ModbusRead.functionCode f)] := by simp [beBytes, byte_val_self]
        rw [hbyte] at hw
        have hwire := ModbusReadSpec.canonical (ModbusRead.functionCode f) found.start.val found.quantity.val (codes f)
        rw [←heq]
        simpa only [emitter, request, hwire, List.singleton_append] using hw
      · unfold Modbus.EncodesRequest request
        rw [ModbusReadSpec.decode_encoded _ _ _ (codes f)
          (by have := range.start.hmax; scalar_tac) (by have := range.quantity.hmax; scalar_tac)]
        rw [heq] at hfields
        exact hfields

theorem encodeRequestSound (f : modbus.ReadFunction) (range : modbus.ReadRange) (e : ReadEmitter)
    (he : modbus.encode_read f range = ok (some e)) :
    Writes emitter e (Modbus.encodeRequest (request f range)) ∧
      Modbus.EncodesRequest (request f range) (Modbus.encodeRequest (request f range)) := by
  obtain ⟨out, ho, hv⟩ := encode_read_refines f range
  rw [he] at ho
  have heq : some e = out := by simpa only [ok.injEq] using ho
  subst out
  exact hv

theorem encodeRequestComplete (f : modbus.ReadFunction) (range : modbus.ReadRange)
    (h : ∃ bytes, Modbus.EncodesRequest (request f range) bytes) :
    ∃ e, modbus.encode_read f range = ok (some e) := by
  obtain ⟨out, ho, hv⟩ := encode_read_refines f range
  cases out with
  | none => exact False.elim (hv h)
  | some e => exact ⟨e, ho⟩

theorem read_wire (f : modbus.ReadFunction) (range : modbus.ReadRange) (e : ReadEmitter)
    (he : modbus.encode_read f range = ok (some e)) :
    ∃ (body : Slice U8) (read : core.result.Result modbus.ReadRange modbus.ReadError),
      Writes emitter e (Wire.byte (ModbusRead.functionCode f) :: body.val) ∧
      modbus.read_request f body = ok read ∧ ModbusRead.view f read = .ok (request f range) := by
  have hs := encodeRequestSound f range e he
  let data := beBytes 2 range.start.val ++ beBytes 2 range.quantity.val
  have hsize : data.length ≤ Usize.max := by
    simp only [data, List.length_append, length_beBytes]
    scalar_tac
  let body := Slice.from data hsize
  have hwire : Modbus.encodeRequest (request f range) =
      Wire.byte (ModbusRead.functionCode f) :: data := ModbusReadSpec.canonical _ _ _ (codes f)
  obtain ⟨read, hr, hv⟩ := ModbusRead.read_request_spec f body
  refine ⟨body, read, ?_, hr, ?_⟩
  · change Writes emitter e (Wire.byte (ModbusRead.functionCode f) :: data)
    rw [←hwire]
    exact hs.1
  · change ModbusRead.view f read = Modbus.decodeRequest (Wire.byte (ModbusRead.functionCode f) :: data) at hv
    rw [←hwire] at hv
    exact hv.trans hs.2

/-- Every specification read request that has an encoding has native
fields and gets an emitter; the interface's natural numbers are covered. -/
theorem encodeRequestComplete_spec (fc a q : Nat) (hfc : fc = 1 ∨ fc = 2 ∨ fc = 3 ∨ fc = 4)
    (h : ∃ bytes, Modbus.EncodesRequest (ModbusReadSpec.request fc a q) bytes) :
    ∃ (f : modbus.ReadFunction) (range : modbus.ReadRange) (e : ReadEmitter),
      request f range = ModbusReadSpec.request fc a q ∧ modbus.encode_read f range = ok (some e) ∧
      Writes emitter e (Modbus.encodeRequest (ModbusReadSpec.request fc a q)) := by
  have hfields := ModbusReadSpec.fields_complete fc a q hfc h
  obtain ⟨ha, hq⟩ := ModbusReadSpec.fields_bounds hfields
  obtain ⟨f, hf⟩ : ∃ f, ModbusRead.functionCode f = fc := by
    rcases hfc with rfl | rfl | rfl | rfl
    · exact ⟨.Coils, rfl⟩
    · exact ⟨.DiscreteInputs, rfl⟩
    · exact ⟨.HoldingRegisters, rfl⟩
    · exact ⟨.InputRegisters, rfl⟩
  let range : modbus.ReadRange := ⟨uintOf .U16 a, uintOf .U16 q⟩
  have hr : request f range = ModbusReadSpec.request fc a q := by
    simp only [request, range, hf, uintOf_val]
    rw [Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hq)]
  obtain ⟨e, he⟩ := encodeRequestComplete f range (by simpa only [hr] using h)
  have hw := (encodeRequestSound f range e he).1
  exact ⟨f, range, e, hr, he, by simpa only [hr] using hw⟩

theorem encodeRequestPadding (f : modbus.ReadFunction) (range : modbus.ReadRange) :
    Modbus.RequestPaddingZero (Modbus.encodeRequest (request f range)) := by
  rw [show Modbus.encodeRequest (request f range) = Wire.byte (ModbusRead.functionCode f) ::
      (beBytes 2 range.start.val ++ beBytes 2 range.quantity.val) from
    ModbusReadSpec.canonical _ _ _ (codes f)]
  cases f <;> simp [Modbus.RequestPaddingZero, ModbusRead.functionCode, beBytes]

#print axioms read_code_spec
#print axioms encode_read_refines
#print axioms encodeRequestSound
#print axioms encodeRequestComplete
#print axioms encodeRequestComplete_spec
#print axioms encodeRequestPadding
#print axioms read_wire

end ModbusReadEmit
