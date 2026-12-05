import ModbusProofs.Lemmas.Read
import ModbusProofs.Effect.EncodeRead

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusReadEmit

open ModbusHeader (word)

abbrev ReadEmitter := ModbusEffect.ReadEmitter
def emitter : emit.Emit ReadEmitter := ModbusEffect.readEmitter

def request (f : modbus.ReadFunction) (r : modbus.ReadRange) : Modbus.Request :=
  ModbusReadSpec.request (ModbusRead.functionCode f) (word r.start).val (word r.quantity).val

theorem codes (f : modbus.ReadFunction) : ModbusRead.functionCode f = 1 ∨
    ModbusRead.functionCode f = 2 ∨ ModbusRead.functionCode f = 3 ∨ ModbusRead.functionCode f = 4 := by
  cases f <;> simp [ModbusRead.functionCode]

theorem readCodeByte_eq (f : modbus.ReadFunction) :
    ModbusEffect.readCodeByte f = Wire.byte (ModbusRead.functionCode f) := by
  cases f <;> rfl

theorem read_code_spec (f : modbus.ReadFunction) :
    modbus.read_code f = ok (Wire.byte (ModbusRead.functionCode f)) := by
  rw [ModbusEffect.read_code_effect, readCodeByte_eq]

/-- Every input returns. A successful emitter writes the canonical PDU
and an invalid request produces no emitter. -/
theorem encode_read_refines (f : modbus.ReadFunction) (range : modbus.ReadRange) :
    ∃ out, modbus.encode_read f range = ok out ∧ match out with
      | none => ¬ ∃ bytes, Modbus.EncodesRequest (request f range) bytes
      | some e => Writes emitter e (Modbus.encodeRequest (request f range)) ∧
          Modbus.EncodesRequest (request f range) (Modbus.encodeRequest (request f range)) := by
  obtain ⟨out, ho, heff⟩ := ModbusEffect.encode_read_effect f range
  refine ⟨out, ho, ?_⟩
  obtain ⟨r, hr, hv⟩ := ModbusRead.validate_read_spec f range
  cases out with
  | none =>
    obtain ⟨err, herr⟩ := heff
    intro h
    have hre : r = .Err err := by
      have h1 := hr.symm.trans herr
      simpa only [ok.injEq] using h1
    subst hre
    have hc := ModbusReadSpec.fields_complete _ _ _ (codes f) h
    rw [hc] at hv
    cases err <;> cases hv
  | some e =>
    obtain ⟨hok, hw⟩ := heff
    have hro : r = .Ok range := by
      have h1 := hr.symm.trans hok
      simpa only [ok.injEq] using h1
    subst hro
    have hfields : ModbusReadSpec.fields (ModbusRead.functionCode f)
        (word range.start).val (word range.quantity).val = .ok (request f range) := hv.symm
    refine ⟨?_, ?_⟩
    · rw [readCodeByte_eq, ModbusHeader.field_bytes range.start,
        ModbusHeader.field_bytes range.quantity] at hw
      simpa only [emitter, request, ModbusReadSpec.canonical _ _ _ (codes f)] using hw
    · unfold Modbus.EncodesRequest request
      rw [ModbusReadSpec.decode_encoded _ _ _ (codes f)
        (by have := (word range.start).hmax; scalar_tac)
        (by have := (word range.quantity).hmax; scalar_tac)]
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

/-- Witness that an emitted read request decodes back to the same request. -/
structure ReadWireWitness (f : modbus.ReadFunction) (range : modbus.ReadRange) (e : ReadEmitter) where
  body : Slice U8
  read : core.result.Result modbus.ReadRange modbus.ReadError
  writes : Writes emitter e (Wire.byte (ModbusRead.functionCode f) :: body.val)
  run : modbus.read_request f body = ok read
  decoded : ModbusRead.view f read = .ok (request f range)

theorem read_wire (f : modbus.ReadFunction) (range : modbus.ReadRange) (e : ReadEmitter)
    (he : modbus.encode_read f range = ok (some e)) :
    Nonempty (ReadWireWitness f range e) := by
  have hs := encodeRequestSound f range e he
  let data := beBytes 2 (word range.start).val ++ beBytes 2 (word range.quantity).val
  have hsize : data.length ≤ Usize.max := by
    simp only [data, List.length_append, length_beBytes]
    scalar_tac
  let body := Slice.from data hsize
  have hwire : Modbus.encodeRequest (request f range) =
      Wire.byte (ModbusRead.functionCode f) :: data := ModbusReadSpec.canonical _ _ _ (codes f)
  obtain ⟨read, hr, hv⟩ := ModbusRead.read_request_spec f body
  refine ⟨{ body, read, writes := ?_, run := hr, decoded := ?_ }⟩
  · change Writes emitter e (Wire.byte (ModbusRead.functionCode f) :: data)
    rw [← hwire]
    exact hs.1
  · change ModbusRead.view f read = Modbus.decodeRequest (Wire.byte (ModbusRead.functionCode f) :: data) at hv
    rw [← hwire] at hv
    exact hv.trans hs.2

/-- Witness of a native encoding for any encodable specification read request. -/
structure EncodedReadWitness (fc a q : Nat) where
  f : modbus.ReadFunction
  range : modbus.ReadRange
  e : ReadEmitter
  request_eq : request f range = ModbusReadSpec.request fc a q
  run : modbus.encode_read f range = ok (some e)
  writes : Writes emitter e (Modbus.encodeRequest (ModbusReadSpec.request fc a q))

/-- Every specification read request that has an encoding has native
fields and gets an emitter; the interface's natural numbers are covered. -/
theorem encodeRequestComplete_spec (fc a q : Nat) (hfc : fc = 1 ∨ fc = 2 ∨ fc = 3 ∨ fc = 4)
    (h : ∃ bytes, Modbus.EncodesRequest (ModbusReadSpec.request fc a q) bytes) :
    Nonempty (EncodedReadWitness fc a q) := by
  have hfields := ModbusReadSpec.fields_complete fc a q hfc h
  obtain ⟨ha, hq⟩ := ModbusReadSpec.fields_bounds hfields
  obtain ⟨f, hf⟩ : ∃ f, ModbusRead.functionCode f = fc := by
    rcases hfc with rfl | rfl | rfl | rfl
    · exact ⟨.Coils, rfl⟩
    · exact ⟨.DiscreteInputs, rfl⟩
    · exact ⟨.HoldingRegisters, rfl⟩
    · exact ⟨.InputRegisters, rfl⟩
  let range : modbus.ReadRange := ModbusEffect.rangeOf (uintOf .U16 a) (uintOf .U16 q)
  have hr : request f range = ModbusReadSpec.request fc a q := by
    simp only [request, range, ModbusEffect.rangeOf_start, ModbusEffect.rangeOf_quantity,
      hf, word, ModbusEffect.word16, Pz.be16_from_to, uintOf_val]
    rw [Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hq)]
  obtain ⟨e, he⟩ := encodeRequestComplete f range (by simpa only [hr] using h)
  have hw := (encodeRequestSound f range e he).1
  exact ⟨{ f, range, e, request_eq := hr, run := he, writes := by simpa only [hr] using hw }⟩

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
