/-
# Modbus: specification from the Modbus Organization documents

Written from the documents alone, with no reference to any implementation.

Sources (cited as [APP] and [TCP] below):
* [APP] MODBUS Application Protocol Specification V1.1b3 (April 26, 2012):
  sections 4 (PDU, encoding, data and addressing model, transaction
  diagram), 5 (function code categories), 6.1-6.21 (every public function
  code), 7 (exception responses) and Annex A (reserved codes).
* [TCP] MODBUS Messaging on TCP/IP Implementation Guide V1.0b (October 24,
  2006): sections 3.1.2-3.1.3 (MBAP header), 4.2.1 (implementation rules),
  4.4.1 (client: transaction identifier, unit identifier, confirmation
  processing) and 4.4.2 (server: PDU checking, response building).

## How the spec is organised

1. `decodeRequest` is the request format. It is a total function from a PDU
   to either the decoded `Request` (every field) or the `RequestError` that
   names the first rule, in the order of the [APP] state diagrams, that the
   PDU breaks. A byte string is a valid request exactly when `decodeRequest`
   returns `.ok`.
2. `decodeResponse req` is the response format, relative to the request it
   answers (byte counts, echoes and sub-response counts depend on the
   request). It also decides exception responses.
3. `EncodesRequest` and `EncodesResponse` are what a sender may emit: any
   byte string that decodes to exactly the intended message. The only
   freedom left is where the documents leave one (padding bits of a Write
   Multiple Coils request, which "should" be zero: `RequestPaddingZero`).
4. `ServerStep` is the server: for a server state and a request PDU it
   relates the next state and the outcome (normal response, exception
   response with its code, or no response). It encodes the check order of
   [APP] figures 9 and 11-30 (function code, then data value, then data
   address, then execution, with the per-function exceptions), the meaning
   of every request against the [APP] 4.3 data model, the Diagnostics
   effects, Listen Only Mode, the event counter, the Read Device
   Identification stream and individual access rules, and the [TCP] busy
   and gateway exceptions.
5. `decodeFrame`, `encodeAdu`, `ServerAduStep` and `clientReceive` are the
   [TCP] MBAP layer: framing on the TCP byte stream, the server's response
   header rules, and the client's transaction matching and confirmation.

## Scope

Every public function code of [APP] section 5.1 (01, 02, 03, 04, 05, 06,
07, 08 with every sub-function of 6.8.1, 11, 12, 15, 16, 17, 20, 21, 22, 23,
24, 43/13 and 43/14), exception responses and every exception code of
[APP] section 7, the function code categories of section 5 and Annex A, and
the MBAP header with its client and server rules from [TCP]. The serial-line
only functions (07, 08, 11, 12, 17) are in scope: their PDUs travel over TCP
like the others, and a server that does not implement them answers
exception 01.

## Left out, with reasons

* Modbus over serial line (RTU and ASCII framing, CRC and LRC, slave address
  and broadcast behaviour, timing): defined in the separate "MODBUS over
  Serial Line" document, which is not one of the two sources.
* The content of MEI type 13 (CANopen General Reference, [APP] 6.20): [APP]
  Annex B states that its format is defined by CiA, outside both sources.
  Its PDU is decoded as opaque MEI data with the MEI type echoed.
* The formats and meanings of user-defined function codes (65-72, 100-110):
  [APP] section 5 leaves them to the user. They decode as opaque data.
* How the serial-line counters of Diagnostics sub-functions 0B-12 and the
  send/receive event bytes of the Comm Event Log evolve: they count serial
  line conditions (CRC errors, character overruns, broadcasts, NAKs) that
  [APP] defines only for the serial line. Their formats, the values returned,
  and every rule that clears them are stated.
* TCP connection management ([TCP] 4.2: connection pools, keep-alive,
  access control, port 502) and the [TCP] section 5 implementation
  guideline: these are local policy and sample code, not rules on messages.

## Points where the documents disagree or are silent

* [APP] 6.14 gives "0x07 to 0xF5" as the range of the Read File Record
  response data length and file response length, but its own worked example
  has a file response length of 0x05. The response rules here follow the
  definitions (file response length = 1 + 2N, data length = sum of
  sub-response sizes) and keep the 0xF5 upper bound.
* [APP] figure 25 (Write File Record) repeats the 0x07-0xF5 byte count check
  of figure 24, while the 6.15 table gives 0x09-0xFB. The table is used.
* [APP] 6.21's second multi-transaction example shows "Number Of Objects 03"
  beside a single object. The field's definition ("Number of identification
  Object returned in the response") is used.
* [APP] 6.10 defines the "Entered Listen Only Mode" event byte as 04 hex,
  and its worked example shows 20 hex for it. Both decode to that event.
* [APP] 6.14 says the expected response "must not exceed" 253 bytes but no
  diagram names the exception. Both 02 and 03 are allowed.
* [APP] 6.19 and Annex A reserve MEI types 0-12 and 15-255 but name no
  exception for them. As for a reserved Diagnostics sub-function ([APP]
  figure 18) they answer 01.
* Fixed one-byte requests (07, 11, 12, 17) list only exceptions 01 and 04;
  a PDU of the wrong length for them may get either.
* Requests with function code 0 or 128-255, and empty or over-long PDUs,
  have no response defined. The spec only forbids a normal response.
* [APP] 6.9 exempts "poll commands" from the event counter without defining
  them. The server model carries a device-defined `isPoll` predicate.
-/

namespace Modbus

/-! ## Bytes and big-endian fields ([APP] 4.2) -/

abbrev Byte := UInt8
abbrev Bytes := List Byte

/-- A 16-bit big-endian quantity: "the most significant byte is sent first"
([APP] 4.2, [TCP] 3.1.3). -/
def be16 (hi lo : Byte) : Nat := hi.toNat * 256 + lo.toNat

/-- The two bytes of a 16-bit value, most significant first ([APP] 4.2). -/
def u16 (n : Nat) : Bytes := [UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- The number of bytes that carry `n` packed bits: "N = Quantity / 8, if the
remainder is different of 0 N = N+1" ([APP] 6.1, 6.2, 6.11). -/
def ceil8 (n : Nat) : Nat := (n + 7) / 8

/-- "MODBUS PDU for serial line communication = 256 - Server address (1 byte)
- CRC (2 bytes) = 253 bytes" ([APP] 4.1). The limit holds on every network:
"TCP MODBUS ADU = 253 bytes + MBAP (7 bytes) = 260 bytes". -/
def maxPduLength : Nat := 253

/-- Bit `i` of a byte, LSB is bit 0. -/
def bitOf (b : Byte) (i : Nat) : Bool := b.toNat / 2 ^ i % 2 == 1

/-- The eight bits of a byte, LSB first: "The LSB of the first data byte
contains the output addressed in the query. The other coils follow toward
the high order end of this byte, and from low order to high order in
subsequent bytes" ([APP] 6.1). -/
def bitsOfByte (b : Byte) : List Bool := (List.range 8).map (bitOf b)

def unpackBits (bs : Bytes) : List Bool := bs.flatMap bitsOfByte

def bitsVal : List Bool → Nat
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * bitsVal r

def packBitsAux : Nat → List Bool → Bytes
  | 0, _ => []
  | _, [] => []
  | n + 1, b :: r =>
      let bs := b :: r
      UInt8.ofNat (bitsVal (bs.take 8)) :: packBitsAux n (bs.drop 8)

/-- Bits packed LSB first, the final byte "padded with zeros (toward the high
order end of the byte)" ([APP] 6.1). -/
def packBits (bs : List Bool) : Bytes := packBitsAux bs.length bs

/-- Registers "packed as two bytes per register ... the first byte contains
the high order bits and the second contains the low order bits"
([APP] 6.3). -/
def regsOf : Bytes → Option (List Nat)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest => (regsOf rest).map (be16 hi lo :: ·)

def regsBytes (vs : List Nat) : Bytes := vs.flatMap u16

/-- The padding bits after the first `n` bits of `bs` are all zero. -/
def paddingZero (bs : Bytes) (n : Nat) : Bool :=
  ((unpackBits bs).drop n).all (· == false)

/-! ## Function codes ([APP] 4.1, 5, Annex A) -/

/-- "Valid codes are in the range of 1 ... 255 decimal (the range 128 - 255 is
reserved and used for exception responses) ... Function code "0" is not
valid" ([APP] 4.1). A request carries 1-127. -/
def RequestFunctionCode (fc : Nat) : Prop := 1 ≤ fc ∧ fc ≤ 127

/-- "the exception function code = the request function code + 0x80"
([APP] 4.5, 7). -/
def exceptionFunctionCode (fc : Nat) : Nat := fc + 0x80

/-- The public function codes assigned in [APP] 5.1. -/
def assignedPublicCodes : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 17, 20, 21, 22, 23, 24, 43]

/-- "there are two ranges of user-defined function codes, i.e. 65 to 72 and
from 100 to 110 decimal" ([APP] 5). -/
def UserDefinedCode (fc : Nat) : Prop :=
  (65 ≤ fc ∧ fc ≤ 72) ∨ (100 ≤ fc ∧ fc ≤ 110)

/-- Function codes reserved for legacy products, all sub-codes reserved:
"9, 10, 13, 14, 41, 42, 90, 91, 125, 126 and 127" ([APP] Annex A). -/
def reservedCodes : List Nat := [9, 10, 13, 14, 41, 42, 90, 91, 125, 126, 127]

inductive FunctionCodeCategory where
  | publicAssigned
  | userDefined
  | reserved
  /-- "unassigned function codes reserved for future use" ([APP] 5). -/
  | publicUnassigned
  deriving DecidableEq, Repr

/-- The category of a request function code 1-127 ([APP] 5, figure 10). -/
def category (fc : Nat) : FunctionCodeCategory :=
  if fc ∈ assignedPublicCodes then .publicAssigned
  else if (65 ≤ fc ∧ fc ≤ 72) ∨ (100 ≤ fc ∧ fc ≤ 110) then .userDefined
  else if fc ∈ reservedCodes then .reserved
  else .publicUnassigned

/-- Functions marked "(Serial Line only)" in [APP] 6.7-6.10 and 6.13. -/
def serialLineOnlyCodes : List Nat := [7, 8, 11, 12, 17]

/-! ## Exception codes ([APP] 7, [TCP] 4.4.2.5) -/

inductive ExceptionCode where
  /-- 01 ILLEGAL FUNCTION -/
  | illegalFunction
  /-- 02 ILLEGAL DATA ADDRESS -/
  | illegalDataAddress
  /-- 03 ILLEGAL DATA VALUE -/
  | illegalDataValue
  /-- 04 SERVER DEVICE FAILURE -/
  | serverDeviceFailure
  /-- 05 ACKNOWLEDGE -/
  | acknowledge
  /-- 06 SERVER DEVICE BUSY -/
  | serverDeviceBusy
  /-- 08 MEMORY PARITY ERROR -/
  | memoryParityError
  /-- 0A GATEWAY PATH UNAVAILABLE -/
  | gatewayPathUnavailable
  /-- 0B GATEWAY TARGET DEVICE FAILED TO RESPOND -/
  | gatewayTargetDeviceFailedToRespond
  deriving DecidableEq, Repr

def ExceptionCode.toByte : ExceptionCode → Byte
  | .illegalFunction => 0x01
  | .illegalDataAddress => 0x02
  | .illegalDataValue => 0x03
  | .serverDeviceFailure => 0x04
  | .acknowledge => 0x05
  | .serverDeviceBusy => 0x06
  | .memoryParityError => 0x08
  | .gatewayPathUnavailable => 0x0A
  | .gatewayTargetDeviceFailedToRespond => 0x0B

/-- The exception codes of the [APP] section 7 table. A server sends only
these (`ServerStep` ranges over `ExceptionCode`). -/
def ExceptionCode.ofByte? (b : Byte) : Option ExceptionCode :=
  match b.toNat with
  | 0x01 => some .illegalFunction
  | 0x02 => some .illegalDataAddress
  | 0x03 => some .illegalDataValue
  | 0x04 => some .serverDeviceFailure
  | 0x05 => some .acknowledge
  | 0x06 => some .serverDeviceBusy
  | 0x08 => some .memoryParityError
  | 0x0A => some .gatewayPathUnavailable
  | 0x0B => some .gatewayTargetDeviceFailedToRespond
  | _ => none

/-- The exception codes each public function lists in its "Error" row
([APP] 6.1-6.21). -/
def functionExceptions (fc : Nat) : List ExceptionCode :=
  match fc with
  | 7 | 11 | 12 | 17 => [.illegalFunction, .serverDeviceFailure]
  | 8 => [.illegalFunction, .illegalDataValue, .serverDeviceFailure]
  | 20 | 21 =>
      [.illegalFunction, .illegalDataAddress, .illegalDataValue,
       .serverDeviceFailure, .memoryParityError]
  | _ =>
      [.illegalFunction, .illegalDataAddress, .illegalDataValue,
       .serverDeviceFailure]

/-! ## Diagnostics sub-functions ([APP] 6.8, 6.8.1) -/

/-- The counters returned by sub-functions 0B-12 ([APP] 6.8.1). -/
inductive DiagCounter where
  /-- 0B Return Bus Message Count -/
  | busMessage
  /-- 0C Return Bus Communication Error Count -/
  | busCommunicationError
  /-- 0D Return Bus Exception Error Count -/
  | busExceptionError
  /-- 0E Return Server Message Count -/
  | serverMessage
  /-- 0F Return Server No Response Count -/
  | serverNoResponse
  /-- 10 Return Server NAK Count -/
  | serverNak
  /-- 11 Return Server Busy Count -/
  | serverBusy
  /-- 12 Return Bus Character Overrun Count -/
  | busCharacterOverrun
  deriving DecidableEq, Repr

def DiagCounter.code : DiagCounter → Nat
  | .busMessage => 0x0B
  | .busCommunicationError => 0x0C
  | .busExceptionError => 0x0D
  | .serverMessage => 0x0E
  | .serverNoResponse => 0x0F
  | .serverNak => 0x10
  | .serverBusy => 0x11
  | .busCharacterOverrun => 0x12

/-- The defined sub-function codes. "05.. 09 RESERVED", "13 (19) RESERVED",
"21 ... 65535 RESERVED" ([APP] 6.8.1, Annex A "8/19; 8/21-65535"). -/
inductive DiagSub where
  | returnQueryData
  | restartCommunications
  | returnDiagnosticRegister
  | changeAsciiInputDelimiter
  | forceListenOnly
  | clearCountersAndDiagnosticRegister
  | counter (c : DiagCounter)
  | clearOverrunCounterAndFlag
  deriving DecidableEq, Repr

def DiagSub.code : DiagSub → Nat
  | .returnQueryData => 0x00
  | .restartCommunications => 0x01
  | .returnDiagnosticRegister => 0x02
  | .changeAsciiInputDelimiter => 0x03
  | .forceListenOnly => 0x04
  | .clearCountersAndDiagnosticRegister => 0x0A
  | .counter c => c.code
  | .clearOverrunCounterAndFlag => 0x14

def DiagSub.ofCode? (n : Nat) : Option DiagSub :=
  match n with
  | 0x00 => some .returnQueryData
  | 0x01 => some .restartCommunications
  | 0x02 => some .returnDiagnosticRegister
  | 0x03 => some .changeAsciiInputDelimiter
  | 0x04 => some .forceListenOnly
  | 0x0A => some .clearCountersAndDiagnosticRegister
  | 0x0B => some (.counter .busMessage)
  | 0x0C => some (.counter .busCommunicationError)
  | 0x0D => some (.counter .busExceptionError)
  | 0x0E => some (.counter .serverMessage)
  | 0x0F => some (.counter .serverNoResponse)
  | 0x10 => some (.counter .serverNak)
  | 0x11 => some (.counter .serverBusy)
  | 0x12 => some (.counter .busCharacterOverrun)
  | 0x14 => some .clearOverrunCounterAndFlag
  | _ => none

/-- A decoded Diagnostics request ([APP] 6.8.1, "Data Field (Request)"). -/
inductive DiagRequest where
  /-- 00: "Any" data, carried as "N x 2 Bytes" ([APP] 6.8). -/
  | returnQueryData (data : Bytes)
  /-- 01: data 00 00, or FF 00 which "causes the port's Communications Event
  Log to be cleared also". -/
  | restartCommunications (clearLog : Bool)
  /-- 02: data 00 00. -/
  | returnDiagnosticRegister
  /-- 03: data "CHAR 00". -/
  | changeAsciiInputDelimiter (char : Byte)
  /-- 04: data 00 00. -/
  | forceListenOnly
  /-- 0A: data 00 00. -/
  | clearCountersAndDiagnosticRegister
  /-- 0B-12: data 00 00. -/
  | counter (c : DiagCounter)
  /-- 14: data 00 00. -/
  | clearOverrunCounterAndFlag
  deriving DecidableEq, Repr

def DiagRequest.sub : DiagRequest → DiagSub
  | .returnQueryData _ => .returnQueryData
  | .restartCommunications _ => .restartCommunications
  | .returnDiagnosticRegister => .returnDiagnosticRegister
  | .changeAsciiInputDelimiter _ => .changeAsciiInputDelimiter
  | .forceListenOnly => .forceListenOnly
  | .clearCountersAndDiagnosticRegister => .clearCountersAndDiagnosticRegister
  | .counter c => .counter c
  | .clearOverrunCounterAndFlag => .clearOverrunCounterAndFlag

def zz : Bytes := [0x00, 0x00]

/-- The request data field each sub-function admits ([APP] 6.8.1). -/
def decodeDiagData (sub : DiagSub) (d : Bytes) : Option DiagRequest :=
  match sub with
  | .returnQueryData => if d.length % 2 = 0 then some (.returnQueryData d) else none
  | .restartCommunications =>
      if d = zz then some (.restartCommunications false)
      else if d = [0xFF, 0x00] then some (.restartCommunications true)
      else none
  | .returnDiagnosticRegister => if d = zz then some .returnDiagnosticRegister else none
  | .changeAsciiInputDelimiter =>
      match d with
      | [c, z] => if z = 0 then some (.changeAsciiInputDelimiter c) else none
      | _ => none
  | .forceListenOnly => if d = zz then some .forceListenOnly else none
  | .clearCountersAndDiagnosticRegister =>
      if d = zz then some .clearCountersAndDiagnosticRegister else none
  | .counter c => if d = zz then some (.counter c) else none
  | .clearOverrunCounterAndFlag => if d = zz then some .clearOverrunCounterAndFlag else none

def DiagRequest.data : DiagRequest → Bytes
  | .returnQueryData d => d
  | .restartCommunications cl => if cl then [0xFF, 0x00] else zz
  | .changeAsciiInputDelimiter c => [c, 0x00]
  | _ => zz

/-! ## Requests ([APP] 6) -/

/-- A Read File Record sub-request: "The reference type: 1 byte (must be
specified as 6) / The File number: 2 bytes / The starting record number
within the file: 2 bytes / The length of the record to be read: 2 bytes"
([APP] 6.14). The reference type is kept as sent: [APP] figure 24 checks it
with the addresses (exception 02). -/
structure FileReadSub where
  refType : Byte
  fileNumber : Nat
  recordNumber : Nat
  recordLength : Nat
  deriving DecidableEq, Repr

/-- A Write File Record sub-request: the same header "plus the data ... 2
bytes per register" ([APP] 6.15). The record length is `data.length`. -/
structure FileWriteSub where
  refType : Byte
  fileNumber : Nat
  recordNumber : Nat
  data : List Nat
  deriving DecidableEq, Repr

/-- Read Device ID code ([APP] 6.21): 01 basic, 02 regular, 03 extended
(stream access), 04 one specific object (individual access). -/
inductive ReadDevIdCode where
  | basic | regular | extended | specific
  deriving DecidableEq, Repr

def ReadDevIdCode.toNat : ReadDevIdCode → Nat
  | .basic => 1 | .regular => 2 | .extended => 3 | .specific => 4

def ReadDevIdCode.ofNat? : Nat → Option ReadDevIdCode
  | 1 => some .basic | 2 => some .regular | 3 => some .extended
  | 4 => some .specific | _ => none

/-- A decoded request PDU. Addresses are PDU addresses 0-65535 ([APP] 4.4);
16-bit values are 0-65535. -/
inductive Request where
  /-- 01 ([APP] 6.1). Quantity 1-2000. -/
  | readCoils (start qty : Nat)
  /-- 02 ([APP] 6.2). Quantity 1-2000. -/
  | readDiscreteInputs (start qty : Nat)
  /-- 03 ([APP] 6.3). Quantity 1-125. -/
  | readHoldingRegisters (start qty : Nat)
  /-- 04 ([APP] 6.4). Quantity 1-125. -/
  | readInputRegisters (start qty : Nat)
  /-- 05 ([APP] 6.5). FF 00 is ON, 00 00 is OFF. -/
  | writeSingleCoil (addr : Nat) (on : Bool)
  /-- 06 ([APP] 6.6). -/
  | writeSingleRegister (addr value : Nat)
  /-- 07 ([APP] 6.7). -/
  | readExceptionStatus
  /-- 08 ([APP] 6.8). -/
  | diagnostics (d : DiagRequest)
  /-- 11 ([APP] 6.9). -/
  | getCommEventCounter
  /-- 12 ([APP] 6.10). -/
  | getCommEventLog
  /-- 15 ([APP] 6.11). Quantity `values.length`, 1-1968. -/
  | writeMultipleCoils (start : Nat) (values : List Bool)
  /-- 16 ([APP] 6.12). Quantity `values.length`, 1-123. -/
  | writeMultipleRegisters (start : Nat) (values : List Nat)
  /-- 17 ([APP] 6.13). -/
  | reportServerId
  /-- 20 ([APP] 6.14). -/
  | readFileRecord (subs : List FileReadSub)
  /-- 21 ([APP] 6.15). -/
  | writeFileRecord (subs : List FileWriteSub)
  /-- 22 ([APP] 6.16). -/
  | maskWriteRegister (addr andMask orMask : Nat)
  /-- 23 ([APP] 6.17). Read quantity 1-125, write quantity 1-121. -/
  | readWriteMultipleRegisters (readStart readQty writeStart : Nat) (writeValues : List Nat)
  /-- 24 ([APP] 6.18). -/
  | readFifoQueue (pointer : Nat)
  /-- 43 / 13 ([APP] 6.20). Content defined by CiA (left out). -/
  | canopenGeneralReference (data : Bytes)
  /-- 43 / 14 ([APP] 6.21). -/
  | readDeviceIdentification (code : ReadDevIdCode) (objectId : Nat)
  /-- Any other function code 1-127: user-defined, reserved or unassigned
  ([APP] 5). Its data is opaque. -/
  | other (fc : Nat) (data : Bytes)
  deriving DecidableEq, Repr

def Request.functionCode : Request → Nat
  | .readCoils .. => 0x01
  | .readDiscreteInputs .. => 0x02
  | .readHoldingRegisters .. => 0x03
  | .readInputRegisters .. => 0x04
  | .writeSingleCoil .. => 0x05
  | .writeSingleRegister .. => 0x06
  | .readExceptionStatus => 0x07
  | .diagnostics _ => 0x08
  | .getCommEventCounter => 0x0B
  | .getCommEventLog => 0x0C
  | .writeMultipleCoils .. => 0x0F
  | .writeMultipleRegisters .. => 0x10
  | .reportServerId => 0x11
  | .readFileRecord _ => 0x14
  | .writeFileRecord _ => 0x15
  | .maskWriteRegister .. => 0x16
  | .readWriteMultipleRegisters .. => 0x17
  | .readFifoQueue _ => 0x18
  | .canopenGeneralReference _ => 0x2B
  | .readDeviceIdentification .. => 0x2B
  | .other fc _ => fc

/-- Why a request PDU is not a valid request. Each constructor names a rule;
`RequestError.Raises` gives the exception it calls for. -/
inductive RequestError where
  /-- No function code byte ([APP] 4.1). -/
  | empty
  /-- More than 253 bytes ([APP] 4.1). -/
  | pduTooLong
  /-- Function code 0 or 128-255 ([APP] 4.1). -/
  | invalidFunctionCode (fc : Nat)
  /-- The PDU's length is not the one its fields imply ([APP] 7, code 03:
  "the implied length is incorrect"). -/
  | lengthMismatch
  /-- A quantity outside its range ([APP] figures 11-14, 21, 22, 27). -/
  | quantityOutOfRange
  /-- Byte Count not equal to what the quantity implies ([APP] figures 21,
  22, 27). -/
  | byteCountMismatch
  /-- Read/Write File Record byte count outside 0x07-0xF5 / 0x09-0xFB, or not
  a whole number of sub-requests ([APP] 6.14, 6.15, figure 24). -/
  | byteCountOutOfRange
  /-- Write Single Coil value other than 0x0000 or 0xFF00 ([APP] 6.5,
  figure 15). -/
  | illegalCoilValue
  /-- Diagnostics sub-function in a reserved range ([APP] 6.8.1, figure 18,
  Annex A). -/
  | reservedSubfunction
  /-- Diagnostics data field not allowed for the sub-function ([APP] 6.8.1,
  figure 18 "Data Value == OK"). -/
  | illegalDiagnosticData (sub : DiagSub)
  /-- MEI type other than 13 and 14 ([APP] 6.19, Annex A). -/
  | reservedMeiType
  /-- Read Device ID code other than 01-04 ([APP] 6.21: "An exception code
  03 is sent back in the response if the Read device ID code is illegal"). -/
  | illegalReadDevIdCode
  /-- Read File Record whose expected response exceeds 253 bytes ([APP] 6.14:
  "must not exceed the allowable length of the MODBUS PDU : 253 bytes"). -/
  | responseTooLong
  deriving DecidableEq, Repr

private def readBitsReq (d : Bytes) (mk : Nat → Nat → Request) : Except RequestError Request :=
  match d with
  | [a1, a0, q1, q0] =>
      let q := be16 q1 q0
      if 1 ≤ q ∧ q ≤ 0x07D0 then .ok (mk (be16 a1 a0) q) else .error .quantityOutOfRange
  | _ => .error .lengthMismatch

private def readRegsReq (d : Bytes) (mk : Nat → Nat → Request) : Except RequestError Request :=
  match d with
  | [a1, a0, q1, q0] =>
      let q := be16 q1 q0
      if 1 ≤ q ∧ q ≤ 0x007D then .ok (mk (be16 a1 a0) q) else .error .quantityOutOfRange
  | _ => .error .lengthMismatch

def parseReadSubs : Bytes → Option (List FileReadSub)
  | r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest =>
      (parseReadSubs rest).map
        ({ refType := r, fileNumber := be16 f1 f0, recordNumber := be16 n1 n0,
           recordLength := be16 l1 l0 } :: ·)
  | [] => some []
  | _ => none

def parseWriteSubs : Nat → Bytes → Option (List FileWriteSub)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest =>
      let len := be16 l1 l0
      if rest.length < 2 * len then none
      else
        match regsOf (rest.take (2 * len)) with
        | none => none
        | some vs =>
            (parseWriteSubs fuel (rest.drop (2 * len))).map
              ({ refType := r, fileNumber := be16 f1 f0, recordNumber := be16 n1 n0,
                 data := vs } :: ·)
  | _ + 1, _ => none

/-- Size of the normal response a Read File Record request calls for: function
code, data length, then per sub-request the file response length, the
reference type and 2N bytes ([APP] 6.14). -/
def readFileResponseSize (subs : List FileReadSub) : Nat :=
  2 + (subs.map fun s => 2 + 2 * s.recordLength).sum

/-- The request format. Checks run in the order of the [APP] state diagrams
(data value checks; address checks need the server and are in
`AddressOk`). -/
def decodeRequest (pdu : Bytes) : Except RequestError Request :=
  match pdu with
  | [] => .error .empty
  | fcb :: d =>
    if pdu.length > maxPduLength then .error .pduTooLong else
    let fc := fcb.toNat
    if fc = 0 ∨ 0x80 ≤ fc then .error (.invalidFunctionCode fc) else
    match fc with
    | 0x01 => readBitsReq d .readCoils
    | 0x02 => readBitsReq d .readDiscreteInputs
    | 0x03 => readRegsReq d .readHoldingRegisters
    | 0x04 => readRegsReq d .readInputRegisters
    | 0x05 =>
        match d with
        | [a1, a0, v1, v0] =>
            let v := be16 v1 v0
            if v = 0xFF00 then .ok (.writeSingleCoil (be16 a1 a0) true)
            else if v = 0x0000 then .ok (.writeSingleCoil (be16 a1 a0) false)
            else .error .illegalCoilValue
        | _ => .error .lengthMismatch
    | 0x06 =>
        match d with
        | [a1, a0, v1, v0] => .ok (.writeSingleRegister (be16 a1 a0) (be16 v1 v0))
        | _ => .error .lengthMismatch
    | 0x07 => if d = [] then .ok .readExceptionStatus else .error .lengthMismatch
    | 0x08 =>
        match d with
        | s1 :: s0 :: data =>
            match DiagSub.ofCode? (be16 s1 s0) with
            | none => .error .reservedSubfunction
            | some sub =>
                match decodeDiagData sub data with
                | some r => .ok (.diagnostics r)
                | none => .error (.illegalDiagnosticData sub)
        | _ => .error .lengthMismatch
    | 0x0B => if d = [] then .ok .getCommEventCounter else .error .lengthMismatch
    | 0x0C => if d = [] then .ok .getCommEventLog else .error .lengthMismatch
    | 0x0F =>
        match d with
        | a1 :: a0 :: q1 :: q0 :: bc :: vals =>
            let q := be16 q1 q0
            if ¬ (1 ≤ q ∧ q ≤ 0x07B0) then .error .quantityOutOfRange
            else if bc.toNat ≠ ceil8 q then .error .byteCountMismatch
            else if vals.length ≠ bc.toNat then .error .lengthMismatch
            else .ok (.writeMultipleCoils (be16 a1 a0) ((unpackBits vals).take q))
        | _ => .error .lengthMismatch
    | 0x10 =>
        match d with
        | a1 :: a0 :: q1 :: q0 :: bc :: vals =>
            let q := be16 q1 q0
            if ¬ (1 ≤ q ∧ q ≤ 0x007B) then .error .quantityOutOfRange
            else if bc.toNat ≠ 2 * q then .error .byteCountMismatch
            else if vals.length ≠ bc.toNat then .error .lengthMismatch
            else match regsOf vals with
              | some vs => .ok (.writeMultipleRegisters (be16 a1 a0) vs)
              | none => .error .lengthMismatch
        | _ => .error .lengthMismatch
    | 0x11 => if d = [] then .ok .reportServerId else .error .lengthMismatch
    | 0x14 =>
        match d with
        | bc :: rest =>
            if ¬ (0x07 ≤ bc.toNat ∧ bc.toNat ≤ 0xF5) then .error .byteCountOutOfRange
            else if rest.length ≠ bc.toNat then .error .lengthMismatch
            else match parseReadSubs rest with
              | none => .error .byteCountOutOfRange
              | some subs =>
                  if readFileResponseSize subs > maxPduLength then .error .responseTooLong
                  else .ok (.readFileRecord subs)
        | [] => .error .lengthMismatch
    | 0x15 =>
        match d with
        | bc :: rest =>
            if ¬ (0x09 ≤ bc.toNat ∧ bc.toNat ≤ 0xFB) then .error .byteCountOutOfRange
            else if rest.length ≠ bc.toNat then .error .lengthMismatch
            else match parseWriteSubs rest.length rest with
              | none => .error .lengthMismatch
              | some subs => .ok (.writeFileRecord subs)
        | [] => .error .lengthMismatch
    | 0x16 =>
        match d with
        | [a1, a0, n1, n0, o1, o0] =>
            .ok (.maskWriteRegister (be16 a1 a0) (be16 n1 n0) (be16 o1 o0))
        | _ => .error .lengthMismatch
    | 0x17 =>
        match d with
        | r1 :: r0 :: rq1 :: rq0 :: w1 :: w0 :: wq1 :: wq0 :: bc :: vals =>
            let rq := be16 rq1 rq0
            let wq := be16 wq1 wq0
            if ¬ (1 ≤ rq ∧ rq ≤ 0x007D) then .error .quantityOutOfRange
            else if ¬ (1 ≤ wq ∧ wq ≤ 0x0079) then .error .quantityOutOfRange
            else if bc.toNat ≠ 2 * wq then .error .byteCountMismatch
            else if vals.length ≠ bc.toNat then .error .lengthMismatch
            else match regsOf vals with
              | some vs => .ok (.readWriteMultipleRegisters (be16 r1 r0) rq (be16 w1 w0) vs)
              | none => .error .lengthMismatch
        | _ => .error .lengthMismatch
    | 0x18 =>
        match d with
        | [p1, p0] => .ok (.readFifoQueue (be16 p1 p0))
        | _ => .error .lengthMismatch
    | 0x2B =>
        match d with
        | mei :: rest =>
            if mei.toNat = 0x0D then .ok (.canopenGeneralReference rest)
            else if mei.toNat = 0x0E then
              match rest with
              | [code, obj] =>
                  match ReadDevIdCode.ofNat? code.toNat with
                  | some c => .ok (.readDeviceIdentification c obj.toNat)
                  | none => .error .illegalReadDevIdCode
              | _ => .error .lengthMismatch
            else .error .reservedMeiType
        | [] => .error .lengthMismatch
    | _ => .ok (.other fc d)

/-- The canonical encoding of a request: the one byte string for each
request, with Write Multiple Coils padding bits zero. -/
def encodeRequest : Request → Bytes
  | .readCoils a q => [0x01] ++ u16 a ++ u16 q
  | .readDiscreteInputs a q => [0x02] ++ u16 a ++ u16 q
  | .readHoldingRegisters a q => [0x03] ++ u16 a ++ u16 q
  | .readInputRegisters a q => [0x04] ++ u16 a ++ u16 q
  | .writeSingleCoil a on => [0x05] ++ u16 a ++ (if on then [0xFF, 0x00] else zz)
  | .writeSingleRegister a v => [0x06] ++ u16 a ++ u16 v
  | .readExceptionStatus => [0x07]
  | .diagnostics d => [0x08] ++ u16 d.sub.code ++ d.data
  | .getCommEventCounter => [0x0B]
  | .getCommEventLog => [0x0C]
  | .writeMultipleCoils a vs =>
      [0x0F] ++ u16 a ++ u16 vs.length ++ [UInt8.ofNat (ceil8 vs.length)] ++ packBits vs
  | .writeMultipleRegisters a vs =>
      [0x10] ++ u16 a ++ u16 vs.length ++ [UInt8.ofNat (2 * vs.length)] ++ regsBytes vs
  | .reportServerId => [0x11]
  | .readFileRecord subs =>
      let body := subs.flatMap fun s =>
        [s.refType] ++ u16 s.fileNumber ++ u16 s.recordNumber ++ u16 s.recordLength
      [0x14, UInt8.ofNat body.length] ++ body
  | .writeFileRecord subs =>
      let body := subs.flatMap fun s =>
        [s.refType] ++ u16 s.fileNumber ++ u16 s.recordNumber ++ u16 s.data.length
          ++ regsBytes s.data
      [0x15, UInt8.ofNat body.length] ++ body
  | .maskWriteRegister a n o => [0x16] ++ u16 a ++ u16 n ++ u16 o
  | .readWriteMultipleRegisters rs rq ws vs =>
      [0x17] ++ u16 rs ++ u16 rq ++ u16 ws ++ u16 vs.length
        ++ [UInt8.ofNat (2 * vs.length)] ++ regsBytes vs
  | .readFifoQueue p => [0x18] ++ u16 p
  | .canopenGeneralReference d => [0x2B, 0x0D] ++ d
  | .readDeviceIdentification c o => [0x2B, 0x0E, UInt8.ofNat c.toNat, UInt8.ofNat o]
  | .other fc d => UInt8.ofNat fc :: d

/-- What a client may send for `req`: any PDU that decodes to exactly `req`.
The only freedom is the padding bits of Write Multiple Coils ([APP] 6.11). -/
def EncodesRequest (req : Request) (pdu : Bytes) : Prop :=
  decodeRequest pdu = .ok req

/-- [APP] 6.11: "Unused bits in the last data byte should be zero-filled"
(a SHOULD, so not part of `EncodesRequest`). -/
def RequestPaddingZero (pdu : Bytes) : Prop :=
  match pdu with
  | fc :: _ :: _ :: q1 :: q0 :: _ :: vals =>
      fc.toNat = 0x0F → paddingZero vals (be16 q1 q0) = true
  | _ => True

/-! ## Comm event log bytes ([APP] 6.10, "What the Event Bytes Contain") -/

inductive CommEvent where
  /-- Bit 7 = 1. Bits 1, 4, 5, 6: Communication Error, Character Overrun,
  Currently in Listen Only Mode, Broadcast Received. Bits 0, 2, 3 are "Not
  Used": a bit is "set to a logic '1' if the corresponding condition is
  TRUE", and an unused bit has no condition, so it is 0. -/
  | receive (commError charOverrun listenOnly broadcast : Bool)
  /-- Bit 7 = 0, bit 6 = 1. Bits 0-5: Read Exception Sent (codes 1-3), Server
  Abort Exception Sent (4), Server Busy Exception Sent (5-6), Server Program
  NAK Exception Sent (7), Write Timeout Error Occurred, Currently in Listen
  Only Mode. -/
  | send (readEx abortEx busyEx nakEx writeTimeout listenOnly : Bool)
  /-- "defined by a content of 04 hex"; the worked example of [APP] 6.10
  gives 20 hex for the same event ("Its content (20 hex) show that the
  remote device has most recently entered the Listen Only Mode"), so both
  bytes decode to it. -/
  | enteredListenOnly
  /-- "defined by a content of zero". -/
  | restart
  deriving DecidableEq, Repr

def CommEvent.ofByte? (b : Byte) : Option CommEvent :=
  if bitOf b 7 then
    if bitOf b 0 || bitOf b 2 || bitOf b 3 then none
    else some (.receive (bitOf b 1) (bitOf b 4) (bitOf b 5) (bitOf b 6))
  else if bitOf b 6 then
    some (.send (bitOf b 0) (bitOf b 1) (bitOf b 2) (bitOf b 3) (bitOf b 4) (bitOf b 5))
  else if b.toNat = 0x04 ∨ b.toNat = 0x20 then some .enteredListenOnly
  else if b.toNat = 0x00 then some .restart
  else none

/-! ## Responses ([APP] 6, 7) -/

/-- A decoded Diagnostics normal response ([APP] 6.8.1, "Data Field
(Response)"). Force Listen Only Mode has none: "No Response Returned". -/
inductive DiagResponse where
  | returnQueryData (data : Bytes)
  | restartCommunications (clearLog : Bool)
  | diagnosticRegister (value : Nat)
  | changeAsciiInputDelimiter (char : Byte)
  | clearCountersAndDiagnosticRegister
  | counter (c : DiagCounter) (value : Nat)
  | clearOverrunCounterAndFlag
  deriving DecidableEq, Repr

/-- A decoded Read Device Identification response ([APP] 6.21). -/
structure DevIdResponse where
  code : ReadDevIdCode
  /-- 0x01, 0x02, 0x03, 0x81, 0x82 or 0x83. -/
  conformity : Nat
  /-- More Follows: 0x00 is false, 0xFF is true. -/
  moreFollows : Bool
  nextObjectId : Nat
  /-- (Object Id, Object Value); the length byte is the value's length. -/
  objects : List (Nat × Bytes)
  deriving DecidableEq, Repr

inductive NormalResponse where
  /-- 01: the first `qty` bits, LSB first. -/
  | readCoils (bits : List Bool)
  | readDiscreteInputs (bits : List Bool)
  | readHoldingRegisters (values : List Nat)
  | readInputRegisters (values : List Nat)
  | writeSingleCoil (addr : Nat) (on : Bool)
  | writeSingleRegister (addr value : Nat)
  /-- 07: "The status of the lowest output reference is contained in the
  least significant bit of the byte". -/
  | readExceptionStatus (outputs : Byte)
  | diagnostics (d : DiagResponse)
  /-- 11: "The status word will be all ones (FF FF hex) if a
  previously-issued program command is still being processed ... Otherwise,
  the status word will be all zeros." -/
  | getCommEventCounter (busy : Bool) (eventCount : Nat)
  /-- 12: status, event count, message count, 0-64 events, "Byte 0 is the
  most recent event". -/
  | getCommEventLog (busy : Bool) (eventCount messageCount : Nat) (events : List CommEvent)
  | writeMultipleCoils (start qty : Nat)
  | writeMultipleRegisters (start qty : Nat)
  /-- 17: "Server ID (device specific), Run Indicator Status (0x00 = OFF,
  0xFF = ON), Additional Data". The Server ID length is device specific, so
  the wire gives only the whole field. -/
  | reportServerId (data : Bytes)
  /-- 20: one register list per sub-request. -/
  | readFileRecord (groups : List (List Nat))
  /-- 21: "The normal response is an echo of the request". -/
  | writeFileRecord (subs : List FileWriteSub)
  | maskWriteRegister (addr andMask orMask : Nat)
  | readWriteMultipleRegisters (values : List Nat)
  /-- 24: the queued data registers (count = `values.length`). -/
  | readFifoQueue (values : List Nat)
  | canopenGeneralReference (data : Bytes)
  | readDeviceIdentification (r : DevIdResponse)
  | other (fc : Nat) (data : Bytes)
  deriving DecidableEq, Repr

inductive Response where
  | normal (r : NormalResponse)
  /-- "exception-function_code = MODBUS function code + 0x80", then a one
  byte exception code ([APP] 4.1). The code is kept as sent: a client hands
  every exception response to the user application ([TCP] 4.4.1.3). -/
  | exception (fc : Nat) (code : Byte)
  deriving DecidableEq, Repr

inductive ResponseError where
  | pduTooLong
  /-- "If the function code is different from the one used in the request
  (=non expected function code) ... an error is signaled" ([TCP] 4.4.1.3). -/
  | unexpectedFunctionCode
  | lengthMismatch
  | byteCountMismatch
  /-- Bits after the requested quantity are not zero ([APP] 6.1, 6.2: "will
  be padded with zeros"). -/
  | paddingNotZero
  /-- A normal response field that must echo the request does not. -/
  | echoMismatch
  /-- Status word other than 0x0000 or 0xFFFF ([APP] 6.9, 6.10). -/
  | badStatusWord
  /-- An event byte of none of the four types ([APP] 6.10). -/
  | badEventByte
  /-- Report Server ID data with no Run Indicator Status byte 0x00 or 0xFF
  ([APP] 6.13). -/
  | noRunIndicator
  /-- Reference type other than 6 ([APP] 6.14). -/
  | badReferenceType
  /-- FIFO count above 31 ([APP] 6.18). -/
  | fifoCountTooLarge
  | badConformityLevel
  | badMoreFollows
  /-- "If MoreFollows = 00, must be set to 00" ([APP] 6.21). -/
  | nextObjectIdNotZero
  /-- Individual access: More Follows must be 00 and Number Of Objects 1,
  and the object is the requested one ([APP] 6.21). -/
  | badIndividualAccess
  /-- An object 0x00-0x06 whose value is not an ASCII string ([APP] 6.21). -/
  | notAscii
  /-- Force Listen Only Mode: "No Response Returned" ([APP] 6.8.1). -/
  | noNormalResponseDefined
  deriving DecidableEq, Repr

def statusBusy (s1 s0 : Byte) : Option Bool :=
  let s := be16 s1 s0
  if s = 0xFFFF then some true else if s = 0x0000 then some false else none

def parseFileResps : List FileReadSub → Bytes → Option (List (List Nat))
  | [], [] => some []
  | [], _ :: _ => none
  | s :: ss, frl :: rt :: rest =>
      let n := s.recordLength
      if frl.toNat = 1 + 2 * n ∧ rt.toNat = 6 ∧ 2 * n ≤ rest.length then
        match regsOf (rest.take (2 * n)) with
        | some vs => (parseFileResps ss (rest.drop (2 * n))).map (vs :: ·)
        | none => none
      else none
  | _ :: _, _ => none

def parseObjects : Nat → Bytes → Option (List (Nat × Bytes))
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, oid :: len :: rest =>
      if rest.length < len.toNat then none
      else (parseObjects n (rest.drop len.toNat)).map
        ((oid.toNat, rest.take len.toNat) :: ·)
  | _ + 1, _ => none

/-- Objects 0x00-0x06 are "ASCII String" ([APP] 6.21 object table). -/
def objectValueOk (o : Nat × Bytes) : Bool :=
  if o.1 ≤ 0x06 then o.2.all (·.toNat < 0x80) else true

def conformityOk (n : Nat) : Bool :=
  n = 0x01 || n = 0x02 || n = 0x03 || n = 0x81 || n = 0x82 || n = 0x83

def decodeDiagResponse (d : DiagRequest) (sub : Nat) (data : Bytes) :
    Except ResponseError NormalResponse :=
  if sub ≠ d.sub.code then .error .echoMismatch else
  match d with
  | .forceListenOnly => .error .noNormalResponseDefined
  | .returnDiagnosticRegister =>
      match data with
      | [h, l] => .ok (.diagnostics (.diagnosticRegister (be16 h l)))
      | _ => .error .lengthMismatch
  | .counter c =>
      match data with
      | [h, l] => .ok (.diagnostics (.counter c (be16 h l)))
      | _ => .error .lengthMismatch
  | .returnQueryData x =>
      if data = x then .ok (.diagnostics (.returnQueryData x)) else .error .echoMismatch
  | .restartCommunications cl =>
      if data = d.data then .ok (.diagnostics (.restartCommunications cl)) else .error .echoMismatch
  | .changeAsciiInputDelimiter c =>
      if data = d.data then .ok (.diagnostics (.changeAsciiInputDelimiter c)) else .error .echoMismatch
  | .clearCountersAndDiagnosticRegister =>
      if data = zz then .ok (.diagnostics .clearCountersAndDiagnosticRegister) else .error .echoMismatch
  | .clearOverrunCounterAndFlag =>
      if data = zz then .ok (.diagnostics .clearOverrunCounterAndFlag) else .error .echoMismatch

/-- The normal response format for each request (the function code byte has
already matched). -/
def decodeNormal (req : Request) (pdu : Bytes) (d : Bytes) : Except ResponseError NormalResponse :=
  match req with
  | .readCoils _ q | .readDiscreteInputs _ q =>
      match d with
      | bc :: vals =>
          if bc.toNat ≠ ceil8 q then .error .byteCountMismatch
          else if vals.length ≠ bc.toNat then .error .lengthMismatch
          else if paddingZero vals q = false then .error .paddingNotZero
          else
            let bits := (unpackBits vals).take q
            match req with
            | .readCoils .. => .ok (.readCoils bits)
            | _ => .ok (.readDiscreteInputs bits)
      | [] => .error .lengthMismatch
  | .readHoldingRegisters _ q | .readInputRegisters _ q =>
      match d with
      | bc :: vals =>
          if bc.toNat ≠ 2 * q then .error .byteCountMismatch
          else if vals.length ≠ bc.toNat then .error .lengthMismatch
          else match regsOf vals, req with
            | some vs, .readHoldingRegisters .. => .ok (.readHoldingRegisters vs)
            | some vs, _ => .ok (.readInputRegisters vs)
            | none, _ => .error .lengthMismatch
      | [] => .error .lengthMismatch
  -- "The normal response is an echo of the request" ([APP] 6.5, 6.6, 6.15, 6.16)
  | .writeSingleCoil a on =>
      if pdu = encodeRequest req then .ok (.writeSingleCoil a on) else .error .echoMismatch
  | .writeSingleRegister a v =>
      if pdu = encodeRequest req then .ok (.writeSingleRegister a v) else .error .echoMismatch
  | .writeFileRecord subs =>
      if pdu = encodeRequest req then .ok (.writeFileRecord subs) else .error .echoMismatch
  | .maskWriteRegister a n o =>
      if pdu = encodeRequest req then .ok (.maskWriteRegister a n o) else .error .echoMismatch
  | .readExceptionStatus =>
      match d with
      | [b] => .ok (.readExceptionStatus b)
      | _ => .error .lengthMismatch
  | .diagnostics dr =>
      match d with
      | s1 :: s0 :: data => decodeDiagResponse dr (be16 s1 s0) data
      | _ => .error .lengthMismatch
  | .getCommEventCounter =>
      match d with
      | [s1, s0, e1, e0] =>
          match statusBusy s1 s0 with
          | some b => .ok (.getCommEventCounter b (be16 e1 e0))
          | none => .error .badStatusWord
      | _ => .error .lengthMismatch
  | .getCommEventLog =>
      match d with
      | bc :: s1 :: s0 :: e1 :: e0 :: m1 :: m0 :: evs =>
          -- "N = Quantity of Events + 3 x 2 Bytes", events "0-64 bytes"
          if ¬ (6 ≤ bc.toNat ∧ bc.toNat ≤ 70) then .error .byteCountMismatch
          else if evs.length + 6 ≠ bc.toNat then .error .lengthMismatch
          else match statusBusy s1 s0 with
            | none => .error .badStatusWord
            | some b =>
                match evs.mapM CommEvent.ofByte? with
                | some es => .ok (.getCommEventLog b (be16 e1 e0) (be16 m1 m0) es)
                | none => .error .badEventByte
      | _ => .error .lengthMismatch
  | .writeMultipleCoils a vs =>
      match d with
      | [a1, a0, q1, q0] =>
          if be16 a1 a0 = a ∧ be16 q1 q0 = vs.length then .ok (.writeMultipleCoils a vs.length)
          else .error .echoMismatch
      | _ => .error .lengthMismatch
  | .writeMultipleRegisters a vs =>
      match d with
      | [a1, a0, q1, q0] =>
          if be16 a1 a0 = a ∧ be16 q1 q0 = vs.length then .ok (.writeMultipleRegisters a vs.length)
          else .error .echoMismatch
      | _ => .error .lengthMismatch
  | .reportServerId =>
      match d with
      | bc :: data =>
          if data.length ≠ bc.toNat then .error .lengthMismatch
          else if data.any (fun b => b.toNat = 0x00 || b.toNat = 0xFF) then .ok (.reportServerId data)
          else .error .noRunIndicator
      | [] => .error .lengthMismatch
  | .readFileRecord subs =>
      match d with
      | rdl :: rest =>
          if rest.length ≠ rdl.toNat then .error .lengthMismatch
          else if rdl.toNat > 0xF5 then .error .byteCountMismatch
          else match parseFileResps subs rest with
            | some gs => .ok (.readFileRecord gs)
            | none => .error .byteCountMismatch
      | [] => .error .lengthMismatch
  | .readWriteMultipleRegisters _ rq _ _ =>
      match d with
      | bc :: vals =>
          if bc.toNat ≠ 2 * rq then .error .byteCountMismatch
          else if vals.length ≠ bc.toNat then .error .lengthMismatch
          else match regsOf vals with
            | some vs => .ok (.readWriteMultipleRegisters vs)
            | none => .error .lengthMismatch
      | [] => .error .lengthMismatch
  | .readFifoQueue _ =>
      match d with
      | b1 :: b0 :: c1 :: c0 :: vals =>
          let cnt := be16 c1 c0
          if cnt > 31 then .error .fifoCountTooLarge
          else if be16 b1 b0 ≠ 2 + 2 * cnt then .error .byteCountMismatch
          else if vals.length ≠ 2 * cnt then .error .lengthMismatch
          else match regsOf vals with
            | some vs => .ok (.readFifoQueue vs)
            | none => .error .lengthMismatch
      | _ => .error .lengthMismatch
  | .canopenGeneralReference _ =>
      match d with
      | mei :: rest => if mei.toNat = 0x0D then .ok (.canopenGeneralReference rest) else .error .echoMismatch
      | [] => .error .lengthMismatch
  | .readDeviceIdentification code obj =>
      match d with
      | mei :: c :: conf :: more :: next :: num :: objs =>
          if mei.toNat ≠ 0x0E ∨ c.toNat ≠ code.toNat then .error .echoMismatch
          else if conformityOk conf.toNat = false then .error .badConformityLevel
          else if ¬ (more.toNat = 0x00 ∨ more.toNat = 0xFF) then .error .badMoreFollows
          else if more.toNat = 0x00 ∧ next.toNat ≠ 0 then .error .nextObjectIdNotZero
          else match parseObjects num.toNat objs with
            | none => .error .lengthMismatch
            | some os =>
                if code = .specific ∧ ¬ (more.toNat = 0 ∧ os.map Prod.fst = [obj]) then
                  .error .badIndividualAccess
                else if os.all objectValueOk = false then .error .notAscii
                else .ok (.readDeviceIdentification
                  { code := code, conformity := conf.toNat, moreFollows := more.toNat = 0xFF,
                    nextObjectId := next.toNat, objects := os })
      | _ => .error .lengthMismatch
  | .other fc _ => .ok (.other fc d)

/-- The response format relative to the request it answers. An exception
response is exactly two bytes: the request function code + 0x80 and the
exception code ([APP] 4.1, 7). -/
def decodeResponse (req : Request) (pdu : Bytes) : Except ResponseError Response :=
  match pdu with
  | [] => .error .lengthMismatch
  | fcb :: d =>
    if pdu.length > maxPduLength then .error .pduTooLong
    else if fcb.toNat = req.functionCode then (decodeNormal req pdu d).map .normal
    else if fcb.toNat = exceptionFunctionCode req.functionCode then
      match d with
      | [code] => .ok (.exception fcb.toNat code)
      | _ => .error .lengthMismatch
    else .error .unexpectedFunctionCode

/-- What a server may send in answer to `req`: any PDU that decodes to
exactly that response. -/
def EncodesResponse (req : Request) (rsp : Response) (pdu : Bytes) : Prop :=
  decodeResponse req pdu = .ok rsp

/-- [TCP] 4.4.1.3: a well-formed normal or exception response is a positive
confirmation; an unexpected function code or a bad format is a negative
one. -/
inductive Confirmation where
  | positive (r : Response)
  | negative (e : ResponseError)
  deriving DecidableEq, Repr

def confirm (req : Request) (pdu : Bytes) : Confirmation :=
  match decodeResponse req pdu with
  | .ok r => .positive r
  | .error e => .negative e

/-! ## The server data model ([APP] 4.3, 4.4) -/

/-- Conformity level ([APP] 6.21): level 1 basic, 2 regular, 3 extended;
`individual` when individual access is supported (0x81-0x83). -/
structure ConformityLevel where
  level : Nat
  individual : Bool

def ConformityLevel.toNat (c : ConformityLevel) : Nat :=
  c.level + (if c.individual then 0x80 else 0)

/-- The data a server holds. Each primary table maps a PDU address 0-65535 to
its item, or `none` where the device has no item ([APP] 4.3: "the protocol
allows individual selection of 65536 data items"; exception 02 "The data
address received in the query is not an allowable address"). Tables may
overlay one another ([APP] 4.3: "It is perfectly acceptable, and very
common, to regard all four tables as overlaying one another"), so a write to
one item may change items of other tables: no frame rule is stated for
writes. -/
structure DataModel where
  discreteInputs : Nat → Option Bool
  coils : Nat → Option Bool
  inputRegisters : Nat → Option Nat
  holdingRegisters : Nat → Option Nat
  /-- (file number, record number) to register ([APP] 6.14). -/
  fileRecords : Nat → Nat → Option Nat
  /-- FIFO pointer address to the queued data registers ([APP] 6.18). -/
  fifoQueues : Nat → Option (List Nat)
  /-- The eight Exception Status outputs ([APP] 6.7). -/
  exceptionStatus : Byte
  /-- The Report Server ID data field ([APP] 6.13). -/
  serverIdData : Bytes
  /-- Device identification objects by object id ([APP] 6.21). -/
  deviceObjects : Nat → Option Bytes
  conformity : ConformityLevel

/-- Invariants the documents put on the data. -/
structure DataModel.WellFormed (m : DataModel) : Prop where
  inputRegs : ∀ a v, m.inputRegisters a = some v → v < 65536
  holdingRegs : ∀ a v, m.holdingRegisters a = some v → v < 65536
  fileRegs : ∀ f r v, m.fileRecords f r = some v → v < 65536
  /-- "Each file contains 10000 records, addressed 0000 to 9999" and "File
  Number 0x0001 to 0xFFFF" ([APP] 6.14). -/
  fileRange : ∀ f r, (m.fileRecords f r).isSome → 1 ≤ f ∧ f ≤ 0xFFFF ∧ r ≤ 0x270F
  fifoRegs : ∀ p q, m.fifoQueues p = some q → ∀ v ∈ q, v < 65536
  /-- Server ID, then "Run Indicator Status 0x00 = OFF, 0xFF = ON", then
  additional data ([APP] 6.13). -/
  serverId : ∃ sid run add, (run = 0x00 ∨ run = 0xFF) ∧ m.serverIdData = sid ++ [run] ++ add
  /-- "Basic Device Identification. All objects of this category are
  mandatory : VendorName, Product code, and revision number" ([APP] 6.21). -/
  basicObjects : ∀ i, i ≤ 2 → (m.deviceObjects i).isSome
  objectIds : ∀ i, (m.deviceObjects i).isSome → i ≤ 0xFF
  ascii : ∀ i v, i ≤ 0x06 → m.deviceObjects i = some v → ∀ b ∈ v, b.toNat < 0x80
  conformityLevel : 1 ≤ m.conformity.level ∧ m.conformity.level ≤ 3

/-- Serial-line communication state used by functions 07, 08, 11 and 12. -/
structure CommState where
  /-- "Listen Only Mode" ([APP] 6.8.1 sub-function 04). -/
  listenOnly : Bool
  /-- "a previously-issued program command is still being processed"
  ([APP] 6.9). -/
  busy : Bool
  /-- The communication event counter ([APP] 6.9). -/
  eventCounter : Nat
  /-- The 16-bit diagnostic register ([APP] 6.8.1 sub-function 02). -/
  diagnosticRegister : Nat
  /-- Counters returned by sub-functions 0B-12. -/
  counters : DiagCounter → Nat
  /-- The event log, most recent first, at most 64 bytes ([APP] 6.10). -/
  eventLog : List CommEvent
  /-- The ASCII end of message delimiter ([APP] 6.8.1 sub-function 03). -/
  asciiDelimiter : Byte

/-- What a device implements. "Function code supported" in [APP] figures
11-30. -/
structure Capabilities where
  supportsFunction : Nat → Bool
  supportsDiag : DiagSub → Bool
  supportsMei : Nat → Bool
  /-- A gateway may answer 0A or 0B ([APP] 7). -/
  isGateway : Bool
  /-- The "poll commands" of [APP] 6.9 (not defined by the documents). -/
  isPoll : Request → Bool

structure Server where
  caps : Capabilities
  data : DataModel
  comm : CommState

/-- The items `start, start+1, ..., start+qty-1` of a table, if all exist. -/
def readRange {α : Type} (t : Nat → Option α) (start qty : Nat) : Option (List α) :=
  (List.range qty).mapM fun i => t (start + i)

/-- Every item of `start .. start+qty-1` exists. An address range ends at
65535 ([APP] 4.4: "In a MODBUS PDU each data is addressed from 0 to
65535"). This is "Starting Address == OK AND Starting Address + Quantity ==
OK" ([APP] figures 11-14, 21, 22, 27). -/
def RangeExists {α : Type} (t : Nat → Option α) (start qty : Nat) : Prop :=
  start + qty ≤ 65536 ∧ ∀ i, i < qty → (t (start + i)).isSome

/-- After a write, item `start + i` holds `vals[i]`. -/
def Written {α : Type} (t : Nat → Option α) (start : Nat) (vals : List α) : Prop :=
  ∀ i, i < vals.length → t (start + i) = vals[i]?

/-- The sub-request checks of [APP] figures 24 and 25: "Reference Type == OK
AND File Number == OK AND Record number == OK AND Starting Address +
Register length == OK", with exception 02. -/
def FileSubOk (m : DataModel) (refType : Byte) (file recNo len : Nat) : Prop :=
  refType.toNat = 6 ∧ 1 ≤ file ∧ file ≤ 0xFFFF ∧ recNo ≤ 0x270F ∧ recNo + len ≤ 10000 ∧
  ∀ i, i < len → (m.fileRecords file (recNo + i)).isSome

/-- The category of an object id ([APP] 6.21 table): 0x00-0x02 basic (1),
0x03-0x7F regular (2), 0x80-0xFF extended (3). -/
def objCategory (id : Nat) : Nat := if id ≤ 0x02 then 1 else if id ≤ 0x7F then 2 else 3

def ReadDevIdCode.level : ReadDevIdCode → Nat
  | .basic => 1 | .regular => 2 | .extended => 3 | .specific => 0

/-- Exception 02 checks ([APP] figures 11-30). -/
def AddressOk (m : DataModel) : Request → Prop
  | .readCoils a q => RangeExists m.coils a q
  | .readDiscreteInputs a q => RangeExists m.discreteInputs a q
  | .readHoldingRegisters a q => RangeExists m.holdingRegisters a q
  | .readInputRegisters a q => RangeExists m.inputRegisters a q
  | .writeSingleCoil a _ => (m.coils a).isSome
  | .writeSingleRegister a _ => (m.holdingRegisters a).isSome
  | .writeMultipleCoils a vs => RangeExists m.coils a vs.length
  | .writeMultipleRegisters a vs => RangeExists m.holdingRegisters a vs.length
  | .readFileRecord subs =>
      ∀ s ∈ subs, FileSubOk m s.refType s.fileNumber s.recordNumber s.recordLength
  | .writeFileRecord subs =>
      ∀ s ∈ subs, FileSubOk m s.refType s.fileNumber s.recordNumber s.data.length
  | .maskWriteRegister a _ _ => (m.holdingRegisters a).isSome
  | .readWriteMultipleRegisters rs rq ws vs =>
      RangeExists m.holdingRegisters rs rq ∧ RangeExists m.holdingRegisters ws vs.length
  | .readFifoQueue p => (m.fifoQueues p).isSome
  -- "if the Object Id doesn't match to any known object, the server returns an
  -- exception response with exception code = 02" (individual access only)
  | .readDeviceIdentification .specific o => (m.deviceObjects o).isSome
  | _ => True

/-- Exception 03 checks that need the server ([APP] 6.18 "If the queue count
exceeds 31, an exception response is returned with an error code of 03";
6.21 individual access on a device whose conformity level is stream access
only: the Read Device ID code is illegal for it). -/
def ValueOk (m : DataModel) : Request → Prop
  | .readFifoQueue p => ∀ q, m.fifoQueues p = some q → q.length ≤ 31
  | .readDeviceIdentification .specific _ => m.conformity.individual = true
  | _ => True

/-- A sub-function or MEI type the device does not support: "Function code
supported AND Subfunction code supported" ([APP] figure 18), exception 01. -/
def SubUnsupported (c : Capabilities) : Request → Prop
  | .diagnostics d => c.supportsDiag d.sub = false
  | .canopenGeneralReference _ => c.supportsMei 0x0D = false
  | .readDeviceIdentification .. => c.supportsMei 0x0E = false
  | _ => False

/-- The objects a stream access returns from, in increasing id order: the
objects of every category up to `eff` with id `start` or above ([APP]
6.21). -/
def streamObjects (m : DataModel) (eff start : Nat) : List (Nat × Bytes) :=
  (List.range 256).filterMap fun id =>
    if start ≤ id ∧ objCategory id ≤ eff then (m.deviceObjects id).map (id, ·) else none

/-- Read Device Identification, when the checks passed ([APP] 6.21). -/
def DevIdExecutes (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (r : DevIdResponse) : Prop :=
  match code with
  | .specific =>
      ∃ v, m.deviceObjects obj = some v ∧
        r = { code := .specific, conformity := m.conformity.toNat, moreFollows := false,
              nextObjectId := 0, objects := [(obj, v)] }
  | _ =>
      -- "If the server device is asked for a description level higher that its
      -- conformity level, It must respond in accordance with its actual
      -- conformity level."
      let eff := min code.level m.conformity.level
      -- "If the Object Id does not match any known object, the server responds
      -- as if object 0 were pointed out (restart at the beginning)."
      let known := objCategory obj ≤ eff ∧ (m.deviceObjects obj).isSome
      let start := if known then obj else 0
      let all := streamObjects m eff start
      -- The server picks how many objects fit ("several request/response
      -- transactions may be required"); More Follows and Next Object Id follow.
      ∃ k, k ≤ all.length ∧
        r = { code := code, conformity := m.conformity.toNat,
              moreFollows := decide (k < all.length),
              nextObjectId := if k < all.length then ((all[k]?).map Prod.fst).getD 0 else 0,
              objects := all.take k }

/-- Effects of Restart Communications Option ([APP] 6.8.1 sub-function 01):
the port leaves Listen Only Mode, "all of its communications event counters
are cleared"; FF 00 "causes the port's Communications Event Log to be cleared
also. Contents of 00 00 leave the log as it was prior to the restart." The
restart event byte ([APP] 6.10) may be stored, under either the "Continue on
Error" or the "Stop on Error" reading. -/
def RestartEffect (s s' : Server) (clearLog : Bool) : Prop :=
  s'.data = s.data ∧ s'.comm.listenOnly = false ∧ s'.comm.eventCounter = 0 ∧
  (∀ c, s'.comm.counters c = 0) ∧ s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
  (if clearLog then
     s'.comm.eventLog = [] ∨ s'.comm.eventLog = [.restart] ∨
     s'.comm.eventLog = (CommEvent.restart :: s.comm.eventLog.map fun _ => .restart).take 64
   else
     s'.comm.eventLog = s.comm.eventLog ∨
     s'.comm.eventLog = (CommEvent.restart :: s.comm.eventLog).take 64)

/-- The meaning of each request on success: the state after and the normal
response ([APP] 6). Reads leave the data unchanged; "The function reads the
queue contents, but does not clear them" ([APP] 6.18); Diagnostics "User
logic, like discrete and registers, is not accessed" ([APP] 6.8). -/
def Executes (s : Server) (req : Request) (s' : Server) (r : NormalResponse) : Prop :=
  let m := s.data
  match req with
  | .readCoils a q =>
      s'.data = m ∧ ∃ bs, readRange m.coils a q = some bs ∧ r = .readCoils bs
  | .readDiscreteInputs a q =>
      s'.data = m ∧ ∃ bs, readRange m.discreteInputs a q = some bs ∧ r = .readDiscreteInputs bs
  | .readHoldingRegisters a q =>
      s'.data = m ∧ ∃ vs, readRange m.holdingRegisters a q = some vs ∧ r = .readHoldingRegisters vs
  | .readInputRegisters a q =>
      s'.data = m ∧ ∃ vs, readRange m.inputRegisters a q = some vs ∧ r = .readInputRegisters vs
  -- "The normal response is an echo of the request, returned after the coil
  -- state has been written."
  | .writeSingleCoil a on => s'.data.coils a = some on ∧ r = .writeSingleCoil a on
  | .writeSingleRegister a v => s'.data.holdingRegisters a = some v ∧ r = .writeSingleRegister a v
  | .readExceptionStatus => s'.data = m ∧ r = .readExceptionStatus m.exceptionStatus
  | .diagnostics d =>
      s'.data = m ∧
      match d with
      | .returnQueryData x => r = .diagnostics (.returnQueryData x)
      | .restartCommunications cl =>
          RestartEffect s s' cl ∧ r = .diagnostics (.restartCommunications cl)
      | .returnDiagnosticRegister =>
          r = .diagnostics (.diagnosticRegister s.comm.diagnosticRegister)
      | .changeAsciiInputDelimiter c =>
          s'.comm.asciiDelimiter = c ∧ r = .diagnostics (.changeAsciiInputDelimiter c)
      | .forceListenOnly => False
      -- "The goal is to clear all counters and the diagnostic register"; the
      -- event counter is reset by this sub-function ([APP] 6.9).
      | .clearCountersAndDiagnosticRegister =>
          (∀ c, s'.comm.counters c = 0) ∧ s'.comm.diagnosticRegister = 0 ∧
          s'.comm.eventCounter = 0 ∧ r = .diagnostics .clearCountersAndDiagnosticRegister
      | .counter c => r = .diagnostics (.counter c (s.comm.counters c))
      | .clearOverrunCounterAndFlag =>
          s'.comm.counters .busCharacterOverrun = 0 ∧ r = .diagnostics .clearOverrunCounterAndFlag
  | .getCommEventCounter =>
      s'.data = m ∧ r = .getCommEventCounter s.comm.busy s.comm.eventCounter
  -- "The message counter ... is identical to that returned by the Diagnostic
  -- function (code 08), sub-function Return Bus Message Count".
  | .getCommEventLog =>
      s'.data = m ∧
      r = .getCommEventLog s.comm.busy s.comm.eventCounter (s.comm.counters .busMessage)
            s.comm.eventLog
  | .writeMultipleCoils a vs =>
      Written s'.data.coils a vs ∧ r = .writeMultipleCoils a vs.length
  | .writeMultipleRegisters a vs =>
      Written s'.data.holdingRegisters a vs ∧ r = .writeMultipleRegisters a vs.length
  | .reportServerId => s'.data = m ∧ r = .reportServerId m.serverIdData
  | .readFileRecord subs =>
      s'.data = m ∧ ∃ gs,
        subs.mapM (fun sb => readRange (m.fileRecords sb.fileNumber) sb.recordNumber sb.recordLength)
          = some gs ∧ r = .readFileRecord gs
  -- Each written record holds a value some sub-request wrote there.
  | .writeFileRecord subs =>
      (∀ sb ∈ subs, ∀ i, i < sb.data.length →
         ∃ sb' ∈ subs, ∃ j, sb'.fileNumber = sb.fileNumber ∧
           sb'.recordNumber + j = sb.recordNumber + i ∧
           s'.data.fileRecords sb.fileNumber (sb.recordNumber + i) = sb'.data[j]?) ∧
      r = .writeFileRecord subs
  -- "Result = (Current Contents AND And_Mask) OR (Or_Mask AND (NOT And_Mask))"
  | .maskWriteRegister a n o =>
      (∃ cur, m.holdingRegisters a = some cur ∧
        s'.data.holdingRegisters a = some ((cur &&& n) ||| (o &&& (0xFFFF - n)))) ∧
      r = .maskWriteRegister a n o
  -- "The write operation is performed before the read."
  | .readWriteMultipleRegisters rs rq ws vs =>
      Written s'.data.holdingRegisters ws vs ∧
      ∃ out, readRange s'.data.holdingRegisters rs rq = some out ∧
        r = .readWriteMultipleRegisters out
  | .readFifoQueue p =>
      s'.data = m ∧ ∃ q, m.fifoQueues p = some q ∧ r = .readFifoQueue q
  | .readDeviceIdentification code o =>
      s'.data = m ∧ ∃ dr, DevIdExecutes m code o dr ∧ r = .readDeviceIdentification dr
  -- Content defined outside the sources (CiA, user-defined, reserved).
  | .canopenGeneralReference _ => True
  | .other _ _ => True

/-- "The device's event counter is incremented once for each successful
message completion. It is not incremented for exception responses, poll
commands, or fetch event counter commands" ([APP] 6.9). Restart and Clear
Counters reset it instead. -/
def EventCounterRule (s : Server) (req : Request) (s' : Server) : Prop :=
  match req with
  | .getCommEventCounter => s'.comm.eventCounter = s.comm.eventCounter
  | .diagnostics (.restartCommunications _) => True
  | .diagnostics .clearCountersAndDiagnosticRegister => True
  | _ =>
      if s.caps.isPoll req then s'.comm.eventCounter = s.comm.eventCounter
      else s'.comm.eventCounter = (s.comm.eventCounter + 1) % 65536

/-- The outcome of a request. -/
inductive Outcome where
  | normal (r : NormalResponse)
  | exception (c : ExceptionCode)
  /-- No response is sent. -/
  | silent

/-- No action was taken: the data, the mode, the event counter ("not
incremented for exception responses") and the delimiter are unchanged. -/
def NoAction (s s' : Server) : Prop :=
  s'.data = s.data ∧ s'.comm.listenOnly = s.comm.listenOnly ∧
  s'.comm.eventCounter = s.comm.eventCounter ∧ s'.comm.asciiDelimiter = s.comm.asciiDelimiter

/-- The exception a decode error calls for. -/
def RaisesFor (c : Capabilities) (fc : Nat) : RequestError → ExceptionCode → Prop
  | .reservedSubfunction, x => x = .illegalFunction
  | .reservedMeiType, x => x = .illegalFunction
  -- figure 18: sub-function support is checked before the data value
  | .illegalDiagnosticData sub, x =>
      x = (if c.supportsDiag sub then .illegalDataValue else .illegalFunction)
  | .responseTooLong, x => x = .illegalDataAddress ∨ x = .illegalDataValue
  | .lengthMismatch, x =>
      if fc = 7 ∨ fc = 11 ∨ fc = 12 ∨ fc = 17 then x ∈ functionExceptions fc
      else x = .illegalDataValue
  | .empty, _ => False
  | .pduTooLong, _ => False
  | .invalidFunctionCode _, _ => False
  | _, x => x = .illegalDataValue

/-- Errors for which the documents define no response. -/
def RequestError.unanswered : RequestError → Bool
  | .empty | .pduTooLong | .invalidFunctionCode _ => true
  | _ => false

def Request.usesFileExceptions : Request → Bool
  | .readFileRecord _ | .writeFileRecord _ => true
  | _ => false

/-- Execution, after every check passed ([APP] figure 9 "Execute MB
function", "ExceptionCode = 4, 5, 6"; 08 for file access, [APP] 7). -/
def ExecStep (s : Server) (req : Request) (s' : Server) (out : Outcome) : Prop :=
  let failure :=
    (out = .exception .serverDeviceFailure ∧ s'.comm.eventCounter = s.comm.eventCounter ∧
       s'.comm.listenOnly = s.comm.listenOnly) ∨
    (req.usesFileExceptions = true ∧ out = .exception .memoryParityError ∧ NoAction s s')
  match req with
  -- user-defined, reserved, unassigned and CANopen requests: outside the
  -- sources, any outcome
  | .other _ _ => True
  | .canopenGeneralReference _ => True
  -- "Forces the addressed remote device to its Listen Only Mode ... No
  -- response is returned." The entered-listen-only event (04) is stored.
  | .diagnostics .forceListenOnly =>
      (out = .silent ∧ s'.data = s.data ∧ s'.comm.listenOnly = true ∧
        s'.comm.eventLog = (CommEvent.enteredListenOnly :: s.comm.eventLog).take 64) ∨ failure
  | _ =>
      (∃ r, out = .normal r ∧ Executes s req s' r ∧ EventCounterRule s req s' ∧
         s'.comm.listenOnly = s.comm.listenOnly ∧
         (match req with
          | .diagnostics (.changeAsciiInputDelimiter _) => True
          | _ => s'.comm.asciiDelimiter = s.comm.asciiDelimiter)) ∨ failure

/-- A decoded request, in the order of the [APP] state diagrams: sub-function
support (01), data address (02), data value (03), execution. -/
def RequestStep (s : Server) (req : Request) (s' : Server) (out : Outcome) : Prop :=
  (SubUnsupported s.caps req ∧ out = .exception .illegalFunction ∧ NoAction s s') ∨
  (¬ SubUnsupported s.caps req ∧ ¬ AddressOk s.data req ∧
     out = .exception .illegalDataAddress ∧ NoAction s s') ∨
  (¬ SubUnsupported s.caps req ∧ AddressOk s.data req ∧ ¬ ValueOk s.data req ∧
     out = .exception .illegalDataValue ∧ NoAction s s') ∨
  (¬ SubUnsupported s.caps req ∧ AddressOk s.data req ∧ ValueOk s.data req ∧
     ExecStep s req s' out)

/-- A request PDU outside Listen Only Mode ([APP] figure 9: "Validate function
code" first). -/
def RegularStep (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  match pdu with
  | [] => (∀ r, out ≠ .normal r) ∧ NoAction s s'
  | fcb :: _ =>
    let fc := fcb.toNat
    if fc = 0 ∨ 0x80 ≤ fc then (∀ r, out ≠ .normal r) ∧ NoAction s s'
    else if s.caps.supportsFunction fc = false then
      out = .exception .illegalFunction ∧ NoAction s s'
    else
      match decodeRequest pdu with
      | .error e =>
          NoAction s s' ∧
          (if e.unanswered then ∀ r, out ≠ .normal r
           else ∃ x, RaisesFor s.caps fc e x ∧ out = .exception x)
      | .ok req => RequestStep s req s' out

/-- Listen Only Mode: "any MODBUS messages addressed to it or broadcast are
monitored, but no actions will be taken and no responses will be sent. The
only function that will be processed after the mode is entered will be the
Restart Communications Option function" ([APP] 6.8.1), which, from Listen
Only Mode, returns no response either. -/
def ListenOnlyStep (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  out = .silent ∧
  match decodeRequest pdu with
  | .ok (.diagnostics (.restartCommunications cl)) =>
      if s.caps.supportsFunction 8 = true ∧ s.caps.supportsDiag .restartCommunications = true
      then RestartEffect s s' cl
      else NoAction s s'
  | _ => NoAction s s'

/-- The server. Besides the regular path, a server may answer any request
with 06 SERVER DEVICE BUSY when it has no transaction free ([TCP] 4.4.2.2:
"In case of no more transactions available, the server builds a MODBUS
exception response (Exception code 6 : Server Busy)"), and a gateway with 0A
or 0B ([APP] 7). The capabilities never change. -/
def ServerStep (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  s'.caps = s.caps ∧
  if s.comm.listenOnly = true then ListenOnlyStep s pdu s' out
  else
    (out = .exception .serverDeviceBusy ∧ NoAction s s') ∨
    (s.caps.isGateway = true ∧
       (out = .exception .gatewayPathUnavailable ∨
        out = .exception .gatewayTargetDeviceFailedToRespond) ∧ NoAction s s') ∨
    RegularStep s pdu s' out

/-- Invariants of the communication state: 16-bit counters and register,
"The event bytes field contains 0-64 bytes" ([APP] 6.10). -/
structure CommState.WellFormed (c : CommState) : Prop where
  eventCounter : c.eventCounter < 65536
  diagnosticRegister : c.diagnosticRegister < 65536
  counters : ∀ k, c.counters k < 65536
  eventLog : c.eventLog.length ≤ 64

/-! ## MODBUS on TCP/IP: the MBAP header ([TCP] 3.1.3) -/

/-- A MODBUS TCP/IP ADU: the MBAP header and the PDU ([TCP] 3.1.2). The
Length field is derived: "a byte count of the following fields, including
the Unit Identifier and data fields". -/
structure Adu where
  transactionId : Nat
  /-- "0 = MODBUS protocol". -/
  protocolId : Nat
  unitId : Byte
  pdu : Bytes
  deriving DecidableEq, Repr

/-- "The header is 7 bytes long"; "the different fields are encoded in
Big-endian" ([TCP] 3.1.3). -/
def mbapLength : Nat := 7

def encodeAdu (a : Adu) : Bytes :=
  u16 a.transactionId ++ u16 a.protocolId ++ u16 (a.pdu.length + 1) ++ [a.unitId] ++ a.pdu

/-- The Length field must count the Unit Identifier and a PDU of 1-253 bytes
([TCP] 3.1.3; [APP] 4.1 "TCP MODBUS ADU = 253 bytes + MBAP (7 bytes) = 260
bytes"). -/
inductive FrameError where
  | lengthTooSmall (len : Nat)
  | lengthTooLarge (len : Nat)
  deriving DecidableEq, Repr

inductive Frame where
  /-- The stream does not yet hold a whole ADU. -/
  | needMore
  | adu (a : Adu) (rest : Bytes)
  | error (e : FrameError)
  deriving DecidableEq, Repr

/-- Framing on the TCP byte stream: "additional length information is carried
in the MBAP header to allow the recipient to recognize message boundaries
even if the message has been split into multiple packets" ([TCP] 3.1.2). -/
def decodeFrame (bs : Bytes) : Frame :=
  match bs with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: rest =>
      let len := be16 l1 l0
      if len < 2 then .error (.lengthTooSmall len)
      else if len > maxPduLength + 1 then .error (.lengthTooLarge len)
      else if rest.length < len - 1 then .needMore
      else .adu { transactionId := be16 t1 t0, protocolId := be16 p1 p0, unitId := u,
                  pdu := rest.take (len - 1) } (rest.drop (len - 1))
  | _ => .needMore

/-- The response ADU for a request ADU and an outcome ([TCP] 4.4.2.5): Unit
Identifier "copied as it was given within the received MODBUS request",
Length "the size of the MODBUS PDU plus the Unit Identifier byte" (by
`encodeAdu`), Protocol Identifier 0x0000, and the request's Transaction
Identifier. -/
def ResponseAdu (req : Adu) (out : Outcome) (rsp : Option Adu) : Prop :=
  match out with
  | .silent => rsp = none
  | .exception c =>
      ∃ fcb rest, req.pdu = fcb :: rest ∧ fcb.toNat < 0x80 ∧
        rsp = some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId,
                     pdu := [fcb + 0x80, c.toByte] }
  | .normal r =>
      ∃ q b, decodeRequest req.pdu = .ok q ∧ EncodesResponse q (.normal r) b ∧
        rsp = some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId,
                     pdu := b }

/-- The server over TCP. "The Protocol Identifier field has to be checked :
If it is different from MODBUS protocol type, the indication is simply
discarded" ([TCP] 4.4.2.2). -/
def ServerAduStep (s : Server) (req : Adu) (s' : Server) (rsp : Option Adu) : Prop :=
  if req.protocolId ≠ 0 then rsp = none ∧ s' = s
  else ∃ out, ServerStep s req.pdu s' out ∧ ResponseAdu req out rsp

/-- "The MODBUS slave device addresses on serial line are assigned from 1 to
247 (decimal). Address 0 is used as broadcast address" ([TCP] 4.4.1.2). -/
def SerialSlaveAddress (u : Nat) : Prop := 1 ≤ u ∧ u ≤ 247

/-- A server directly on TCP/IP: "The value 0xFF has to be used ... Remark :
The value 0 is also accepted to communicate directly to a MODBUS/TCP device"
([TCP] 4.4.1.2). -/
def DirectUnitId (u : Byte) : Prop := u = 0xFF ∨ u = 0x00

/-- The client's outstanding requests on one connection: "at a time, on a TCP
connection, this identifier must be unique"; the number outstanding is at
most "NumberMaxOfClientTransaction", which "can take a value from 1 to 16"
([TCP] 4.4.1.2, 4.2.1 rule 4). -/
def ClientPendingOk (pending : List (Nat × Request)) (maxTransactions : Nat) : Prop :=
  (pending.map Prod.fst).Nodup ∧ 1 ≤ maxTransactions ∧ maxTransactions ≤ 16 ∧
  pending.length ≤ maxTransactions

inductive ClientReceive where
  /-- "If the Transaction Identifier doesn't refer to any MODBUS pending
  transaction, the response must be discarded." -/
  | discard
  /-- A response to the pending transaction `tid`. -/
  | confirmation (tid : Nat) (c : Confirmation)
  /-- The Protocol Identifier "must be 0x0000". -/
  | badProtocolId (tid : Nat)
  deriving DecidableEq, Repr

/-- The client on receiving a response ADU ([TCP] 4.4.1.3). The Unit
Identifier from a directly connected server "is not significant ... and must
be discarded", so it plays no part. -/
def clientReceive (pending : List (Nat × Request)) (a : Adu) : ClientReceive :=
  match pending.lookup a.transactionId with
  | none => .discard
  | some req =>
      if a.protocolId ≠ 0 then .badProtocolId a.transactionId
      else .confirmation a.transactionId (confirm req a.pdu)

/-- Offsets at which the pieces of a list of byte strings start and end. -/
def boundaries (xs : List Bytes) : List Nat := xs.scanl (fun acc x => acc + x.length) 0

/-- "A TCP frame must transport only one MODBUS ADU" ([TCP] 4.2.1 rule 6): the
segments a sender emits carry a sequence of whole ADUs, and every ADU
boundary is a segment boundary. -/
def OneAduPerSegment (segments : List Bytes) : Prop :=
  ∃ adus : List Adu, segments.flatten = (adus.map encodeAdu).flatten ∧
    ∀ b ∈ boundaries (adus.map encodeAdu), b ∈ boundaries segments

/-! ## The documents' worked examples, as checks on the definitions -/

set_option maxRecDepth 100000

-- [APP] 6.1: read coils 20-38
example : decodeRequest [0x01, 0x00, 0x13, 0x00, 0x13] = .ok (.readCoils 19 19) := by rfl
example : decodeResponse (.readCoils 19 19) [0x01, 0x03, 0xCD, 0x6B, 0x05] =
    .ok (.normal (.readCoils ((unpackBits [0xCD, 0x6B, 0x05]).take 19))) := by rfl
-- [APP] 6.3: read registers 108-110
example : decodeResponse (.readHoldingRegisters 107 3)
    [0x03, 0x06, 0x02, 0x2B, 0x00, 0x00, 0x00, 0x64] =
    .ok (.normal (.readHoldingRegisters [555, 0, 100])) := by rfl
-- [APP] 6.5: write coil 173 ON, echoed
example : decodeRequest [0x05, 0x00, 0xAC, 0xFF, 0x00] = .ok (.writeSingleCoil 172 true) := by rfl
example : decodeResponse (.writeSingleCoil 172 true) [0x05, 0x00, 0xAC, 0xFF, 0x00] =
    .ok (.normal (.writeSingleCoil 172 true)) := by rfl
example : decodeRequest [0x05, 0x00, 0xAC, 0x12, 0x34] = .error .illegalCoilValue := by rfl
-- [APP] 6.8.2: Return Query Data A5 37
example : decodeRequest [0x08, 0x00, 0x00, 0xA5, 0x37] =
    .ok (.diagnostics (.returnQueryData [0xA5, 0x37])) := by rfl
example : decodeRequest [0x08, 0x00, 0x13, 0x00, 0x00] = .error .reservedSubfunction := by rfl
-- [APP] 6.9 and 6.10
example : decodeResponse .getCommEventCounter [0x0B, 0xFF, 0xFF, 0x01, 0x08] =
    .ok (.normal (.getCommEventCounter true 264)) := by rfl
example : decodeResponse .getCommEventLog
    [0x0C, 0x08, 0x00, 0x00, 0x01, 0x08, 0x01, 0x21, 0x20, 0x00] =
    .ok (.normal (.getCommEventLog false 264 289
      [.enteredListenOnly, .restart])) := by rfl
-- [APP] 6.11: write 10 coils from coil 20
example : decodeRequest [0x0F, 0x00, 0x13, 0x00, 0x0A, 0x02, 0xCD, 0x01] =
    .ok (.writeMultipleCoils 19 ((unpackBits [0xCD, 0x01]).take 10)) := by rfl
-- [APP] 6.12
example : decodeRequest [0x10, 0x00, 0x01, 0x00, 0x02, 0x04, 0x00, 0x0A, 0x01, 0x02] =
    .ok (.writeMultipleRegisters 1 [10, 258]) := by rfl
-- [APP] 6.14: two groups
example : decodeResponse
    (.readFileRecord [⟨6, 4, 1, 2⟩, ⟨6, 3, 9, 2⟩])
    [0x14, 0x0C, 0x05, 0x06, 0x0D, 0xFE, 0x00, 0x20, 0x05, 0x06, 0x33, 0xCD, 0x00, 0x40] =
    .ok (.normal (.readFileRecord [[0x0DFE, 0x0020], [0x33CD, 0x0040]])) := by rfl
example : decodeRequest
    [0x14, 0x0E, 0x06, 0x00, 0x04, 0x00, 0x01, 0x00, 0x02,
     0x06, 0x00, 0x03, 0x00, 0x09, 0x00, 0x02] =
    .ok (.readFileRecord [⟨6, 4, 1, 2⟩, ⟨6, 3, 9, 2⟩]) := by rfl
-- [APP] 6.15
example : decodeRequest
    [0x15, 0x0D, 0x06, 0x00, 0x04, 0x00, 0x07, 0x00, 0x03, 0x06, 0xAF, 0x04, 0xBE, 0x10, 0x0D] =
    .ok (.writeFileRecord [⟨6, 4, 7, [0x06AF, 0x04BE, 0x100D]⟩]) := by rfl
-- [APP] 6.16
example : decodeRequest [0x16, 0x00, 0x04, 0x00, 0xF2, 0x00, 0x25] =
    .ok (.maskWriteRegister 4 0xF2 0x25) := by rfl
example : (0x12 &&& 0xF2) ||| (0x25 &&& (0xFFFF - 0xF2)) = 0x17 := by rfl
-- [APP] 6.17
example : decodeRequest
    [0x17, 0x00, 0x03, 0x00, 0x06, 0x00, 0x0E, 0x00, 0x03, 0x06, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF] =
    .ok (.readWriteMultipleRegisters 3 6 14 [0xFF, 0xFF, 0xFF]) := by rfl
-- [APP] 6.18
example : decodeResponse (.readFifoQueue 0x04DE)
    [0x18, 0x00, 0x06, 0x00, 0x02, 0x01, 0xB8, 0x12, 0x84] =
    .ok (.normal (.readFifoQueue [440, 4740])) := by rfl
-- [APP] 6.21: second transaction of the segmented example (with Number Of
-- Objects corrected to 1, see the header)
example : decodeResponse (.readDeviceIdentification .basic 2)
    [0x2B, 0x0E, 0x01, 0x01, 0x00, 0x00, 0x01, 0x02, 0x05, 0x56, 0x32, 0x2E, 0x31, 0x31] =
    .ok (.normal (.readDeviceIdentification
      { code := .basic, conformity := 1, moreFollows := false, nextObjectId := 0,
        objects := [(2, [0x56, 0x32, 0x2E, 0x31, 0x31])] })) := by rfl
-- [APP] 7: exception response to a read coils request
example : decodeResponse (.readCoils 0x04A1 1) [0x81, 0x02] = .ok (.exception 0x81 0x02) := by rfl
-- [TCP] 4.4.1.2 example header: transaction 0x1501, length 6, unit 0xFF
example : decodeFrame [0x15, 0x01, 0x00, 0x00, 0x00, 0x06, 0xFF, 0x03, 0x00, 0x04, 0x00, 0x01] =
    .adu { transactionId := 0x1501, protocolId := 0, unitId := 0xFF,
           pdu := [0x03, 0x00, 0x04, 0x00, 0x01] } [] := by rfl

end Modbus
