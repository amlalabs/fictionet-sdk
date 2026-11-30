import Modbus.Spec.ProtoSpec

section

/-! # Requests: the decoder accepts exactly the valid ones

`Request.Valid` states the field ranges of the [APP] 6 request tables and
the static address rules. Every valid request has an encoding the decoder
accepts back: `encodeRequest` decodes to it, with zero Write Multiple Coils
padding (`decodeRequest_encode`, `encodeRequest_padding`). Conversely every
request the decoder accepts is valid (`decodeRequest_valid`). So the
decoder neither refuses a request the tables allow nor accepts one they do
not ([APP] 4.1, 4.4, 5, 6). -/

namespace Modbus.RoundTrip

open Modbus
open scoped Modbus

/-! ## Bytes and fields -/

theorem u16_eq (n : Nat) : u16 n = [Wire.byte (n / 256), Wire.byte n] := by
  simp [u16, Wire.beBytes]

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (padding helper of the round-trip proofs).
-/
/-- The padding after `n` bits, to a whole number of bytes. -/
def pad (n : Nat) : Nat := 8 * ceil8 n - n

/-! ## Registers ([APP] 6.3) -/

theorem length_regsBytes (vs : List Nat) : (regsBytes vs).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [regsBytes, List.flatMap_cons, List.length_append, Wire.length_beBytes,
      List.length_cons] at ih ⊢
    omega

/-! ## File sub-requests ([APP] 6.14, 6.15) -/

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (bytes of read sub-requests, helper of the round-trip proofs).
-/
/-- The bytes of one Read File Record sub-request. -/
def readSubBytes (s : FileReadSub) : Bytes :=
  [s.refType] ++ u16 s.fileNumber ++ u16 s.recordNumber ++ u16 s.recordLength

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (bytes of write sub-requests, helper of the round-trip proofs).
-/
/-- The bytes of one Write File Record sub-request. -/
def writeSubBytes (s : FileWriteSub) : Bytes :=
  [s.refType] ++ u16 s.fileNumber ++ u16 s.recordNumber ++ u16 s.data.length ++ regsBytes s.data

@[simp] theorem readSubBytes_length (s : FileReadSub) : (readSubBytes s).length = 7 := by
  simp [readSubBytes, u16_eq]

@[simp] theorem writeSubBytes_length (s : FileWriteSub) :
    (writeSubBytes s).length = 7 + 2 * s.data.length := by
  simp only [writeSubBytes, u16_eq, List.length_append, List.length_cons, List.length_nil,
    length_regsBytes]

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (size of write sub-requests, helper of the round-trip proofs).
-/
/-- The size of one Write File Record sub-request ([APP] 6.15). -/
def writeSubSize (s : FileWriteSub) : Nat := 7 + 2 * s.data.length

/-! ## Every request the decoder accepts is valid -/

set_option maxRecDepth 100000
end Modbus.RoundTrip

end
