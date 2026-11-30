import Modbus.Spec.RoundTrip

section

/-! # Replies: every valid reply has an encoding the decoder accepts back

`WireReply q r` states the field ranges of the [APP] 6 response tables for a
normal reply `r` to the request `q`: the counts and echoes the request fixes,
16-bit register values, the byte counts that fit the 253-byte PDU of [APP]
4.1, and the Read Device Identification rules of [APP] 6.21 (`DevIdWire`).
For every valid request and every such reply, `encodeNormal` writes bytes
that `decodeResponse` reads back as that reply (`encodes_reply`). Every
exception code a server may give for a valid request likewise has its two
bytes read back (`encodes_exception`). -/

namespace Modbus.RoundTrip

open Modbus
open scoped Modbus

set_option maxRecDepth 100000

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (bytes of a file response group, helper of the round-trip proofs).
-/
/-- One group of a Read File Record response: file response length,
reference type 6, the registers ([APP] 6.14). -/
def groupBytes (g : List Nat) : Bytes :=
  [Wire.byte (1 + 2 * g.length), Wire.byte 6] ++ regsBytes g

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (bytes of identification objects, helper of the round-trip proofs).
-/
/-- One object of a Read Device Identification response: id, length,
value ([APP] 6.21). -/
def objectBytes (o : Nat × Bytes) : Bytes :=
  [Wire.byte o.1, Wire.byte o.2.length] ++ o.2

/- Modbus text (verbatim):
[APP] 6.10:
  What the Event Bytes Contain
  An event byte returned by the Get Communications Event Log function can be any one of four
  types. The type is defined by bit 7 (the high–order bit) in each byte. It may be further defined
  by bit 6. This is explained below.
          • Remote device MODBUS Receive Event
          The remote device stores this type of event byte when a query message is received. It
          is stored before the remote device processes the message. This event is defined by bit
          7 set to logic ‘1’. The other bits will be set to a logic ‘1’ if the corresponding condition
          is TRUE. The bit layout is:
          Bit      Contents
          0        Not Used
          1        Communication Error
          2        Not Used
          3        Not Used
          4        Character Overrun
-/
/-- The event byte of a Comm Event Log entry, the one `CommEvent.ofByte?`
reads ([APP] 6.10): a Receive Event has bit 7 set and its flags in bits 1,
4, 5 and 6; a Send Event has bit 6 set and its flags in bits 0-5; Entered
Listen Only Mode is 04 hex; Communications Restart is 00. -/
def _root_.Modbus.CommEvent.toByte : CommEvent → Byte
  | .receive c o l b =>
      Wire.byte (128 + (if c then 2 else 0) + (if o then 16 else 0) + (if l then 32 else 0) +
        (if b then 64 else 0))
  | .send r a b n w l =>
      Wire.byte (64 + (if r then 1 else 0) + (if a then 2 else 0) + (if b then 4 else 0) +
        (if n then 8 else 0) + (if w then 16 else 0) + (if l then 32 else 0))
  | .enteredListenOnly => Wire.byte 0x04
  | .restart => Wire.byte 0x00

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (sub-function code and data of a Diagnostics response, helper of the round-trip proofs).
-/
/-- The sub-function code and data of a Diagnostics normal response
([APP] 6.8.1). -/
def _root_.Modbus.DiagResponse.wire : DiagResponse → Nat × Bytes
  | .returnQueryData x => (0x00, x)
  | .restartCommunications cl => (0x01, if cl then [0xFF, 0x00] else zz)
  | .diagnosticRegister v => (0x02, u16 v)
  | .changeAsciiInputDelimiter c => (0x03, [c, 0x00])
  | .clearCountersAndDiagnosticRegister => (0x0A, zz)
  | .counter c v => (c.code, u16 v)
  | .clearOverrunCounterAndFlag => (0x14, zz)

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (canonical encoder of normal responses, for the round-trip proofs).
-/
/-- The PDU of a normal response ([APP] 6). -/
def encodeNormal : NormalResponse → Bytes
  | .readCoils bs => [Wire.byte 1, Wire.byte (ceil8 bs.length)] ++ packBits bs
  | .readDiscreteInputs bs => [Wire.byte 2, Wire.byte (ceil8 bs.length)] ++ packBits bs
  | .readHoldingRegisters vs => [Wire.byte 3, Wire.byte (2 * vs.length)] ++ regsBytes vs
  | .readInputRegisters vs => [Wire.byte 4, Wire.byte (2 * vs.length)] ++ regsBytes vs
  | .writeSingleCoil a on => encodeRequest (.writeSingleCoil a on)
  | .writeSingleRegister a v => encodeRequest (.writeSingleRegister a v)
  | .readExceptionStatus b => [Wire.byte 7, b]
  | .diagnostics r => [Wire.byte 8] ++ u16 r.wire.1 ++ r.wire.2
  | .getCommEventCounter busy n =>
      [Wire.byte 11] ++ (if busy then [0xFF, 0xFF] else zz) ++ u16 n
  | .getCommEventLog busy ec mc es =>
      [Wire.byte 12, Wire.byte (6 + es.length)] ++ (if busy then [0xFF, 0xFF] else zz) ++
        u16 ec ++ u16 mc ++ es.map CommEvent.toByte
  | .writeMultipleCoils a n => [Wire.byte 15] ++ u16 a ++ u16 n
  | .writeMultipleRegisters a n => [Wire.byte 16] ++ u16 a ++ u16 n
  | .reportServerId data => [Wire.byte 17, Wire.byte data.length] ++ data
  | .readFileRecord gs =>
      let body := gs.flatMap groupBytes
      [Wire.byte 20, Wire.byte body.length] ++ body
  | .writeFileRecord subs => encodeRequest (.writeFileRecord subs)
  | .maskWriteRegister a n o => encodeRequest (.maskWriteRegister a n o)
  | .readWriteMultipleRegisters vs => [Wire.byte 23, Wire.byte (2 * vs.length)] ++ regsBytes vs
  | .readFifoQueue vs => [Wire.byte 24] ++ u16 (2 + 2 * vs.length) ++ u16 vs.length ++ regsBytes vs
  | .canopenGeneralReference d => [Wire.byte 43, Wire.byte 13] ++ d
  | .readDeviceIdentification r =>
      [Wire.byte 43, Wire.byte 14, Wire.byte r.code.toNat, Wire.byte r.conformity,
        Wire.byte (if r.moreFollows then 0xFF else 0x00), Wire.byte r.nextObjectId,
        Wire.byte r.objects.length] ++ r.objects.flatMap objectBytes
  | .other fc d => Wire.byte fc :: d

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (wire fields of an identification response, for the round-trip proofs).
-/
/-- The decoder's checks of a Read Device Identification response, as facts
about the response ([APP] 6.21; `decodeNormal`). -/
structure DevIdWire (code : ReadDevIdCode) (obj : Nat) (dr : DevIdResponse) : Prop where
  codeEq : dr.code = code
  conformity : conformityOk dr.conformity = true
  next : dr.nextObjectId < 256
  last : dr.moreFollows = false → dr.nextObjectId = 0
  ids : ∀ o ∈ dr.objects, o.1 < 256
  size : devIdResponseSize dr.objects ≤ maxPduLength
  unreserved : ∀ o ∈ dr.objects, reservedObjectId o.1 = false
  individual : code = .specific →
    dr.moreFollows = false ∧ dr.objects.map Prod.fst = [obj] ∧ 0x80 ≤ dr.conformity
  level : ∀ o ∈ dr.objects, objCategory o.1 ≤ dr.conformity % 0x80 ∧
    (code = .specific ∨ objCategory o.1 ≤ code.level)
  stream : code ≠ .specific →
    dr.objects ≠ [] ∧ (dr.objects.map Prod.fst).Nodup ∧
    (dr.objects.head?.map Prod.fst = some obj ∨
      (2 < obj ∧ dr.objects.head?.map Prod.fst = some 0)) ∧
    (dr.moreFollows = false ∧ dr.objects.head?.map Prod.fst = some 0 →
      ∀ i ∈ [0, 1, 2], i ∈ dr.objects.map Prod.fst) ∧
    (dr.moreFollows = true →
      dr.nextObjectId ∉ dr.objects.map Prod.fst ∧ reservedObjectId dr.nextObjectId = false ∧
      objCategory dr.nextObjectId ≤ min code.level (dr.conformity % 0x80))
  ascii : ∀ o ∈ dr.objects, objectValueOk o = true

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (the Diagnostics replies to a request, for the round-trip proofs).
-/
/-- The Diagnostics normal reply to a sub-function request: the echo of
the request data, the 16-bit diagnostic register or counter, or nothing for
Force Listen Only Mode ([APP] 6.8.1). -/
def DiagReply : DiagRequest → DiagResponse → Prop
  | .returnQueryData x, .returnQueryData x' => x' = x
  | .restartCommunications cl, .restartCommunications cl' => cl' = cl
  | .returnDiagnosticRegister, .diagnosticRegister v => v < 65536
  | .changeAsciiInputDelimiter c, .changeAsciiInputDelimiter c' => c' = c
  | .clearCountersAndDiagnosticRegister, .clearCountersAndDiagnosticRegister => True
  | .counter c, .counter c' v => c' = c ∧ v < 65536
  | .clearOverrunCounterAndFlag, .clearOverrunCounterAndFlag => True
  | _, _ => False

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (a reply a server may send, for the round-trip proofs).
-/
/-- The facts a normal reply needs to have its canonical bytes as an
answer to the request ([APP] 4.1, 6). -/
def WireReply : Request → NormalResponse → Prop
  | .readExceptionStatus, .readExceptionStatus _ => True
  | .diagnostics d, .diagnostics r => DiagReply d r
  | .getCommEventCounter, .getCommEventCounter _ n => n < 65536
  | .getCommEventLog, .getCommEventLog _ ec mc es => ec < 65536 ∧ mc < 65536 ∧ es.length ≤ 64
  | .reportServerId, .reportServerId data =>
      data.length ≤ 251 ∧ (data.drop 1).any (fun b => b.val = 0x00 || b.val = 0xFF) = true
  | .readCoils _ n, .readCoils bs | .readDiscreteInputs _ n, .readDiscreteInputs bs => bs.length = n
  | .readHoldingRegisters _ n, .readHoldingRegisters vs
  | .readInputRegisters _ n, .readInputRegisters vs
  | .readWriteMultipleRegisters _ n _ _, .readWriteMultipleRegisters vs =>
      vs.length = n ∧ ∀ v ∈ vs, v < 65536
  | .writeSingleCoil a b, .writeSingleCoil a' b' => a = a' ∧ b = b'
  | .writeSingleRegister a v, .writeSingleRegister a' v' => a = a' ∧ v = v'
  | .writeMultipleCoils a vs, .writeMultipleCoils a' n => a = a' ∧ n = vs.length
  | .writeMultipleRegisters a vs, .writeMultipleRegisters a' n => a = a' ∧ n = vs.length
  | .maskWriteRegister a n o, .maskWriteRegister a' n' o' => a = a' ∧ n = n' ∧ o = o'
  | .readFileRecord subs, .readFileRecord gs =>
      List.Forall₂ (fun s g => g.length = s.recordLength ∧ ∀ v ∈ g, v < 65536) subs gs
  | .writeFileRecord subs, .writeFileRecord subs' => subs = subs'
  | .readFifoQueue _, .readFifoQueue vs => vs.length ≤ 31 ∧ ∀ v ∈ vs, v < 65536
  | .canopenGeneralReference _, .canopenGeneralReference d => d.length ≤ 251
  | .readDeviceIdentification code o, .readDeviceIdentification dr => DevIdWire code o dr
  | .other f _, .other f' d => f = f' ∧ d.length ≤ 252
  | _, _ => False

end Modbus.RoundTrip

end
