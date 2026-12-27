import ModbusProofs.Lemmas.FileRead
import ModbusProofs.Lemmas.MultipleWrite

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFileRequest

/-- Numeric fields of the complete records in the returned input range.
The projection performs no protocol validation. -/
def view (data : Bytes) : core.result.Result parse.Span modbus.FileReadError →
    Except Modbus.RequestError Modbus.Request
  | .Ok span => .ok (.readFileRecord ((Modbus.parseReadSubs
      ((data.drop span.start.val).take (span.end.val - span.start.val))).getD []))
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .ByteCountOutOfRange => .error .byteCountOutOfRange
  | .Err .ResponseTooLong => .error .responseTooLong
  | .Err .AddressOutOfRange => .error .addressOutOfRange

theorem error_clone (e : modbus.FileReadError) :
    modbus.FileReadError.Insts.CoreCloneClone.clone e = ok e := by cases e <;> rfl

theorem read_file_request_spec (sl : Slice U8) :
    ∃ out, modbus.read_file_request sl = ok out ∧
      view sl.val out = Modbus.decodeRequest (byte 20 :: sl.val) := by
  rw [ModbusFileSpec.decode_file]
  obtain ⟨out, ho, hout⟩ := ModbusEffect.read_file_request_effect sl
  refine ⟨out, ho, ?_⟩
  cases hout with
  | pduTooLong hl =>
    simp [view, ModbusFileSpec.read, hl]
  | empty hs =>
    simp [view, ModbusFileSpec.read, hs]
  | byteCountTooSmall bc body hs hl hmin =>
    simp only [view, ModbusFileSpec.read, hl, ↓reduceIte]
    rw [hs]; simp [hmin]
  | byteCountTooLarge bc body hs hl hmin hmax =>
    simp only [view, ModbusFileSpec.read, hl, ↓reduceIte]
    rw [hs]; simp [hmin, hmax]
  | lengthMismatch bc body hs hl hmin hmax hlen =>
    simp only [view, ModbusFileSpec.read, hl, ↓reduceIte]
    have hbody : body.length + 1 ≠ 1 + bc.val := by rw [hs] at hlen; simpa using hlen
    rw [hs]; simp [hmin, hmax]
    intro heq; exact False.elim (hbody (by omega))
  | byteCountNotMultiple bc body hs hl hmin hmax hlen hdiv =>
    simp only [view, ModbusFileSpec.read, hl, ↓reduceIte]
    have hbl : body.length = bc.val := by rw [hs] at hlen; simp at hlen; omega
    have hdiv' : body.length % 7 ≠ 0 := by rw [hbl]; exact hdiv
    rw [hs]; simp [hmin, hmax, hdiv']
    omega
  | responseTooLong bc body subs hs hl hmin hmax hlen hdiv hparse hcost =>
    simp only [view, ModbusFileSpec.read, hl, ↓reduceIte]
    have hbl : body.length = bc.val := by rw [hs] at hlen; simp at hlen; omega
    have hdiv' : body.length % 7 = 0 := by rw [hbl]; exact hdiv
    have hlen' : body.length + 1 = 1 + bc.val := by omega
    rw [hs]; simp [hmin, hmax, hlen', hdiv', hparse, hcost]
  | addressOutOfRange bc body subs hs hl hmin hmax hlen hdiv hparse hcost haddr =>
    simp only [view, ModbusFileSpec.read, hl, ↓reduceIte]
    have hbl : body.length = bc.val := by rw [hs] at hlen; simp at hlen; omega
    have hdiv' : body.length % 7 = 0 := by rw [hbl]; exact hdiv
    have hlen' : body.length + 1 = 1 + bc.val := by omega
    rw [hs]; simp [hmin, hmax, hlen', hdiv', hparse, hcost, haddr]
  | valid bc body subs span hs hl hmin hmax hlen hdiv hparse hcost haddr hspan =>
    simp only [view, ModbusFileSpec.read, hl, ↓reduceIte, hspan.start_eq, hspan.end_eq]
    have hbl : body.length = bc.val := by rw [hs] at hlen; simp at hlen; omega
    have hdiv' : body.length % 7 = 0 := by rw [hbl]; exact hdiv
    have hlen' : body.length + 1 = 1 + bc.val := by omega
    have htake : body.take bc.val = body := by rw [← hbl]; exact List.take_length
    rw [hs]; simp [hmin, hmax, hlen', hdiv', hparse, hcost, haddr, htake]

#print axioms read_file_request_spec
#print axioms error_clone

end ModbusFileRequest
