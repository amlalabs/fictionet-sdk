import ModbusProofs.Lemmas.FileRequest
import ModbusProofs.Effect.FileWrite

/-! # Write File Record (21)

`read_file_write` proved against `Modbus.decodeRequest` for every input slice,
built on `ModbusEffect.read_file_write_effect`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFileWrite

/-- Function 21 with the fixed checks before the loop, in the order of
`decodeRequestFields` and `decodeRequest`. -/
def read (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else
  match data with
  | [] => .error .lengthMismatch
  | bc :: body =>
    if bc.val < 9 then .error .byteCountOutOfRange
    else if 251 < bc.val then .error .byteCountOutOfRange
    else if data.length ≠ 1 + bc.val then .error .lengthMismatch
    else match Modbus.parseWriteSubs body.length body with
      | none => .error .lengthMismatch
      | some subs =>
        if (Modbus.Request.writeFileRecord subs).staticAddressOk then
          .ok (.writeFileRecord subs)
        else .error .addressOutOfRange

private def fields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | bc :: rest =>
    if ¬ (0x09 ≤ bc.val ∧ bc.val ≤ 0xFB) then .error .byteCountOutOfRange
    else if rest.length ≠ bc.val then .error .lengthMismatch
    else match Modbus.parseWriteSubs rest.length rest with
      | none => .error .lengthMismatch
      | some subs => .ok (.writeFileRecord subs)
  | [] => .error .lengthMismatch

private def after : Except Modbus.RequestError Modbus.Request →
    Except Modbus.RequestError Modbus.Request
  | .error e => .error e
  | .ok q => if q.staticAddressOk then .ok q else .error .addressOutOfRange

theorem decode_write (data : Bytes) :
    Modbus.decodeRequest (byte 21 :: data) = read data := by
  have heq : Modbus.decodeRequest (byte 21 :: data) =
      after (if data.length + 1 > 253 then .error .pduTooLong else fields data) := rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [read, after, hl, show 253 < data.length + 1 by omega]
  simp only [read, hl, show ¬ 253 < data.length + 1 by omega, ↓reduceIte]
  cases data with
  | nil => rfl
  | cons bc body =>
    by_cases hmin : bc.val < 9
    · simp [fields, after, hmin, show ¬ 9 ≤ bc.val by omega]
    simp only [hmin, ↓reduceIte]
    by_cases hmax : 251 < bc.val
    · simp [fields, after, hmax, show ¬ bc.val ≤ 251 by omega]
    simp only [hmax, ↓reduceIte]
    have hrange : 9 ≤ bc.val ∧ bc.val ≤ 251 := by omega
    simp only [fields]
    by_cases hlen : body.length = bc.val
    · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, hrange, and_self,
        List.length_cons, show bc.val + 1 = 1 + bc.val by omega]
      cases Modbus.parseWriteSubs bc.val body with
      | none => rfl
      | some subs => simp only [after]
    · have hlen' : body.length + 1 ≠ 1 + bc.val := by omega
      simp [hlen, hlen', hrange, after]

/-- What a reader result means: the sub-requests in the returned span of
the data. -/
def view (data : Bytes) : core.result.Result parse.Span modbus.FileWriteError →
    Except Modbus.RequestError Modbus.Request
  | .Ok span => .ok (.writeFileRecord ((Modbus.parseWriteSubs (span.end.val - span.start.val)
      ((data.drop span.start.val).take (span.end.val - span.start.val))).getD []))
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .ByteCountOutOfRange => .error .byteCountOutOfRange
  | .Err .AddressOutOfRange => .error .addressOutOfRange

theorem read_file_write_spec (sl : Slice U8) :
    ∃ out, modbus.read_file_write sl = ok out ∧
      view sl.val out = Modbus.decodeRequest (byte 21 :: sl.val) := by
  rw [decode_write]
  obtain ⟨out, ho, hout⟩ := ModbusEffect.read_file_write_effect sl
  refine ⟨out, ho, ?_⟩
  cases hout with
  | pduTooLong hl =>
    simp [view, read, hl]
  | empty hs =>
    simp [view, read, hs]
  | byteCountTooSmall bc body hs hl hmin =>
    simp only [view, read, hl, ↓reduceIte]
    rw [hs]; simp [hmin]
  | byteCountTooLarge bc body hs hl hmin hmax =>
    simp only [view, read, hl, ↓reduceIte]
    rw [hs]; simp [hmin, hmax]
  | lengthMismatch bc body hs hl hmin hmax hlen =>
    simp only [view, read, hl, ↓reduceIte]
    have hbody : body.length + 1 ≠ 1 + bc.val := by rw [hs] at hlen; simpa using hlen
    rw [hs]; simp [hmin, hmax]
    intro heq; exact False.elim (hbody (by omega))
  | malformedSubs bc body hs hl hmin hmax hlen hparse =>
    simp only [view, read, hl, ↓reduceIte]
    have hlen' : body.length + 1 = 1 + bc.val := by rw [hs] at hlen; simpa using hlen
    rw [hs]; simp [hmin, hmax, hlen', hparse]
  | addressOutOfRange bc body subs hs hl hmin hmax hlen hparse haddr =>
    simp only [view, read, hl, ↓reduceIte]
    have hlen' : body.length + 1 = 1 + bc.val := by rw [hs] at hlen; simpa using hlen
    rw [hs]; simp [hmin, hmax, hlen', hparse, haddr]
  | valid bc body subs span hs hl hmin hmax hlen hparse haddr hspan =>
    simp only [view, read, hl, ↓reduceIte, hspan.start_eq, hspan.end_eq]
    have hbody : body.length = bc.val := by rw [hs] at hlen; simp at hlen; omega
    have hlen' : body.length + 1 = 1 + bc.val := by omega
    have htake : body.take bc.val = body := by rw [← hbody]; exact List.take_length
    rw [hs]
    simp only [List.drop_succ_cons, List.drop_zero, List.length_cons, Nat.add_sub_cancel_left,
      htake, hmin, hmax, hlen', ↓reduceIte, ne_eq, not_true_eq_false]
    simp [← hbody, hparse, haddr]

#print axioms decode_write
#print axioms read_file_write_spec

end ModbusFileWrite
