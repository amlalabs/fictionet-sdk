import ModbusProofs.Lemmas.Read

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusReadEmit

open ModbusHeader (word)

abbrev ReadEmitter := emit.PutArray 5#usize
def emitter : emit.Emit ReadEmitter := emit.PutArray.Insts.Fictionet_codecEmitEmit 5#usize

def request (f : modbus.ReadFunction) (r : modbus.ReadRange) : Modbus.Request :=
  ModbusReadSpec.request (ModbusRead.functionCode f) (word r.start).val (word r.quantity).val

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
      have hfields : ModbusReadSpec.fields (ModbusRead.functionCode f) (word range.start).val (word range.quantity).val =
          .ok (request f found) := hv.symm
      have heq : request f found = request f range := ModbusReadSpec.fields_result hfields
      simp only [read_code_spec, modbus.ReadRange.pz_write_eq, bind_ok]
      obtain ⟨s1, s0, hs⟩ := ModbusHeader.two found.start
      obtain ⟨q1, q0, hq⟩ := ModbusHeader.two found.quantity
      have hb : (modbus.ReadRange.toBytes found).val = [s1, s0, q1, q0] := by
        simp [modbus.ReadRange.bytes, hs, hq]
      simp only [Pz.arr_index _ _ (by decide : (0#usize).val < (4#usize).val),
        Pz.arr_index _ _ (by decide : (1#usize).val < (4#usize).val),
        Pz.arr_index _ _ (by decide : (2#usize).val < (4#usize).val),
        Pz.arr_index _ _ (by decide : (3#usize).val < (4#usize).val), hb, bind_ok]
      simp only [emit.PutArray.new, bind_ok]
      refine ⟨some _, rfl, ?_, ?_⟩
      · rw [←heq]
        apply ModbusHeader.put_writes
        simp only [request, ModbusReadSpec.canonical _ _ _ (codes f), ← ModbusHeader.field_bytes,
          hs, hq]
        simp [Std.Array.make]
      · unfold Modbus.EncodesRequest request
        rw [ModbusReadSpec.decode_encoded _ _ _ (codes f)
          (by have := (word range.start).hmax; scalar_tac) (by have := (word range.quantity).hmax; scalar_tac)]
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
  let data := beBytes 2 (word range.start).val ++ beBytes 2 (word range.quantity).val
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
  let range : modbus.ReadRange :=
    ⟨core.num.U16.to_be_bytes (uintOf .U16 a), core.num.U16.to_be_bytes (uintOf .U16 q)⟩
  have hr : request f range = ModbusReadSpec.request fc a q := by
    simp only [request, range, hf, word, Pz.be16_from_to, uintOf_val]
    rw [Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hq)]
  obtain ⟨e, he⟩ := encodeRequestComplete f range (by simpa only [hr] using h)
  have hw := (encodeRequestSound f range e he).1
  exact ⟨f, range, e, hr, he, by simpa only [hr] using hw⟩

theorem encodeRequestPadding (f : modbus.ReadFunction) (range : modbus.ReadRange) :
    Modbus.RequestPaddingZero (Modbus.encodeRequest (request f range)) := by
  rw [show Modbus.encodeRequest (request f range) = Wire.byte (ModbusRead.functionCode f) ::
      (beBytes 2 (word range.start).val ++ beBytes 2 (word range.quantity).val) from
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
