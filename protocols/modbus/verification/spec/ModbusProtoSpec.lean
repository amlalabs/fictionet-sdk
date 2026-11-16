/-
# Modbus: specification from the Modbus Organization documents

## MUST and MUST NOT coverage

The sources are Modbus Organization specifications, not RFCs. This table
includes their mandatory prose, field tables and state diagrams, including
requirements expressed without the word MUST. Names are in `Modbus`.
Stateful requirements remain here until a separate move; this addition
does not change their meaning or the scope described below.

| Source section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| APP 4.1 | PDU size at most 253; request function 1-127; exceptions set the high bit | `maxPduLength`, `RequestFunctionCode`, `decodeRequest`, `decodeResponse`, `exceptionFcByte` |
| APP 4.2 | Multi-byte fields are big endian; register width is 16 bits | `be16`, `u16`, `regsOf`, `DataModel.WellFormed` |
| APP 4.3-4.4 | Device data exists in mapped memory; zero-based addresses and contiguous ranges; device-specific overlays | `DataModel`, `DataModel.WellFormed`, `RangeExists`, `AddressOk`, `Confined` |
| APP 4.5 | Check function, values, addresses and execution; return the corresponding exception | `RegularStep`, `RequestStep`, `ExecStep`, `RaisesFor` |
| APP 5, Annex A | Public, user-defined and reserved function/subfunction/MEI ranges | `category`, `reservedCodes`, `DiagSub.ofCode?`, `decodeRequest` |
| APP 5.2 | Public assignment requires Modbus Organization action | `category` classifies assigned codes; administrative assignment is outside message processing |
| APP 6.1-6.2 | Read 1-2000 bits, low bit first, exact byte count and zero response padding | `decodeRequest`, `decodeNormal`, `packBits`, `paddingZero`, `Executes` |
| APP 6.3-6.4 | Read 1-125 registers; response byte count is twice the quantity | `decodeRequest`, `decodeNormal`, `Executes` |
| APP 6.5 | Single-coil value is FF00 or 0000; echo address/value after execution | `decodeRequest`, `decodeNormal`, `Executes` |
| APP 6.6 | Single-register request and response echo the 16-bit address/value | `decodeRequest`, `decodeNormal`, `Executes` |
| APP 6.7 | One-byte request; one-byte device-defined exception status | `decodeRequest`, `decodeNormal`, `Executes` |
| APP 6.8 | Diagnostics subfunction/data widths, supported codes, matching responses | `DiagSub.ofCode?`, `decodeDiagData`, `decodeDiagResponse` |
| APP 6.8.1, subfunction 00 | Echo query data | `decodeDiagResponse`, `Executes` |
| APP 6.8.1, subfunction 01 | Initialize/restart port and confidence tests; clear log for FF00; response precedes restart | `RestartComm`, `CommEffect`, `Executes`, `RestartLog`, `LogStep` |
| APP 6.8.1, subfunctions 02-03 | Return diagnostic register; set ASCII delimiter | `Executes`, `CommEffect` |
| APP 6.8.1, subfunction 04 | Listen only without response; only restart exits listen-only mode | `ListenOnlyStep`, `CommEffect`, `Executes` |
| APP 6.8.1, subfunctions 0A-12, 14 | Clear/read the specified counters/register; clear overrun flag | `CounterStep`, `CounterCleared`, `CommEffect`, `overrunClearedRegister`, `SerialObservationStep` |
| APP 6.9-6.10 | Busy status, event/message counts, latest-first event log and event-byte layout | `statusBusy`, `CommEvent.ofByte?`, `EventCounterRule`, `CounterStep`, `LogStep`, `decodeNormal` |
| APP 6.11 | Write 1-1968 coils; exact packed byte count; echo start and quantity | `decodeRequest`, `decodeNormal`, `Executes` |
| APP 6.12 | Write 1-123 registers; exact byte count; echo start and quantity | `decodeRequest`, `decodeNormal`, `Executes` |
| APP 6.13 | Server ID precedes run indicator 00/FF and additional device data | `decodeNormal`, `Executes` |
| APP 6.14 | File references are type 6; registers within each group are sequential | `FileSubOk`, `Request.staticAddressOk`, `AddressOk`, `Executes` |
| APP 6.14 | Combined request and expected response never exceed 253 bytes; response groups match request | `decodeRequest`, `readFileResponseSize`, `parseFileResps`, `decodeNormal` |
| APP 6.15 | File references are type 6; groups are sequential; combined write PDU never exceeds 253 bytes | `parseWriteSubs`, `Request.staticAddressOk`, `FileSubOk`, `decodeRequest` |
| APP 6.15 | Write response echoes the complete request after execution | `decodeNormal`, `Executes` |
| APP 6.16 | Mask-write formula and echo of register/address/masks | `decodeNormal`, `Executes` |
| APP 6.17 | Read 1-125 and write 1-121 registers; write before read; exact byte counts | `decodeRequest`, `decodeNormal`, `Executes` |
| APP 6.18 | FIFO count at most 31; two-byte count/length; nondestructive read; overflow gets 03 | `decodeNormal`, `ValueOk`, `Executes`, `ExecStep` |
| APP 6.19-6.20, Annex A-B | MEI type and data framing; type 13 belongs to CiA; reserved types are not public interfaces | `decodeRequest`, `decodeNormal`, `SubUnsupported`, `Executes` |
| APP 6.21 | Codes 01-04; mandatory basic objects; object ranges, lengths, ASCII and conformity level | `decodeRequest`, `objectValueOk`, `reservedObjectId`, `conformityOk`, `DataModel.WellFormed` |
| APP 6.21 | Multi-transaction stream begins at object zero, then uses previous Next Object Id | `DevIdContinuation`, `ClientStep`, `Client.rememberDeviceId`, `Client.receive` |
| APP 6.21 | Objects are indivisible and fit in a response; reply uses actual supported conformity | `devIdResponseSize`, `DevIdExecutes`, `decodeNormal` |
| APP 6.21 | Unknown stream object restarts at zero; unknown individual object gets 02 | `streamObjects`, `AddressOk`, `DevIdExecutes`, `ExecStep` |
| APP 6.21 | Individual access returns one object with More Follows zero; final Next Object Id is zero | `decodeNormal`, `DevIdExecutes` |
| APP 7 | Normal and exception replies, exception meanings, no response to communication faults | `ExceptionCode`, `functionExceptions`, `decodeResponse`, `ExecStep`, `RegularStep`, `SerialObservationStep` |
| TCP 3.1.2-3.1.3 | Seven-byte MBAP, protocol zero, length includes unit and PDU, preserve trailing stream bytes | `Adu.WellFormed`, `encodeAdu`, `decodeFrame` |
| TCP 3.1.3 | Server echoes transaction and unit identifiers | `ResponseAdu` |
| TCP 4.1 | Listen on 502 even if another service port is configured | `ListeningPortsOk` |
| TCP 4.1, 4.2.3 | When security mode is enabled, deny unauthorized/unconfigured peers | `ConnectionAuthorized`, `AcceptConnection` |
| TCP 4.2.1.1, rules 2, 4 | Accept peer closure; concurrent transactions use unique matching identifiers | `ConnectionClose`, `ClientConnectionLifetime`, `ClientPendingOk`, `ClientSend`, `clientReceive` |
| TCP 4.2.1.1, rules 5-6 | Separate client/server flows; one ADU per transmitted TCP segment | `SeparateFlows`, `OneAduPerSegment` |
| TCP 4.2.1.1 | Handle connection exhaustion; configure protected priority slots and per-peer maxima; admit marked peers within quota; evict oldest ordinary connection | `ConnectionPolicy.WellFormed`, `PoolsOk`, `AcceptConnection`, `OpenClientConnection` |
| TCP 4.2.1.2 | Client opens remote service port, local ports above 1024 and distinct; connection closes when communication ends | `TcpConnectionsOk`, `OpenClientConnection`, `ClientConnectionLifetime` |
| TCP 4.3.2 | Socket buffers stay below driver resources | `SocketBuffersOk` |
| TCP 4.3.3.1 | Configure class-consistent IPv4 address/mask and on-link nonzero gateway or local/loopback fallback | `IpConfigurationOk` |
| TCP 4.4.1.1-4.4.1.2 | Retain destination/context; unique outstanding transaction ID; bounded declared client capacity | `Client`, `Txn`, `ClientPendingOk`, `ClientSend`, `ClientStep` |
| TCP 4.4.1.2 | Direct unit FF (zero also accepted); gateway serial addresses 1-247 | `DirectUnitId`, `SerialSlaveAddress`, `UnitIdOk`, `ClientSend` |
| TCP 4.4.1.3 | Discard unmatched responses; parse matched responses; protocol zero; ignore direct unit; check function/format and confirm positively or negatively | `clientReceive`, `decodeResponse`, `confirm`, `ClientStep` |
| TCP 4.4.1.4 | Client timeout accounts for transport/device delay; optional retries obey configured bound | `ClientStep`, `Retry`, `GiveUp`; numeric timeout policy is external here |
| TCP 4.4.2.1 | Declare bounded simultaneous server transaction capacity | `Server`, `Server.WellFormed`, `TransactionInstantiated`, `TransactionReleased` |
| TCP 4.4.2.2 | Discard bad MBAP; busy gets 06; check function then service parameters | `ServerFrameStep`, `ServerAduStep`, `ServerStep`, `RegularStep` |
| TCP 4.4.2.3-4.4.2.4 | Backend services implement requested data access and effects | `Executes`, `Confined`, `LocalStep` |
| TCP 4.4.2.5 | Build MBAP from saved context, computed length and protocol zero; send on original connection and release context | `ResponseAdu`, `encodeAdu`, `SeparateFlows`, `TransactionReleased`; transport scheduling is external here |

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
   of every request against the [APP] 4.3 data model with a frame rule
   (only the written items and the items the device overlays on them
   change), the execution exceptions 04, 05, 06 and 08, the Diagnostics
   effects, Listen Only Mode, the event counter, the Diagnostics counters
   0B-12 and the Comm Event Log bytes for every message (`CounterStep`,
   `LogStep`), the Read Device Identification stream and individual access
   rules with segmentation, and the [TCP] busy and gateway exceptions.
   `LocalStep` is what the device's own logic may change between requests.
5. `decodeFrame`, `encodeAdu`, `ClientSend`, `ServerFrameStep`,
   `ServerAduStep`, `clientReceive` and `ClientStep` are the [TCP] MBAP
   layer: framing on the TCP byte stream (an MBAP error discards the
   indication), what a client's request ADU must carry, the server's
   response header rules, and the client as a state machine over its pending
   transactions ([TCP] 4.4.1 figures 11 and 12: user requests, responses,
   response timer expiry with retries, send errors, no transaction
   available, and the server closing the connection). `SeparateFlows` is the
   connection rule of [TCP] 4.2.1 rule 5.

## Scope

Every public function code of [APP] section 5.1 (01, 02, 03, 04, 05, 06,
07, 08 with every sub-function of 6.8.1, 11, 12, 15, 16, 17, 20, 21, 22, 23,
24, 43/13 and 43/14), exception responses and every exception code of
[APP] section 7, the function code categories of section 5 and Annex A, and
the MBAP header with its client and server rules from [TCP]. The serial-line
only functions (07, 08, 11, 12, 17) are in scope as application semantics
of serial devices, including serial targets reached through a TCP gateway.
This does not require a directly connected TCP device to implement them;
an unsupported function answers exception 01.

## Left out, with reasons

* Modbus over serial line (RTU and ASCII framing, CRC and LRC calculation,
  slave address decoding, successful broadcast processing, and timing):
  defined in the separate "MODBUS over Serial Line" document, which is
  not one of the two sources. Observed communication faults and messages
  for other devices still update the application counters and event log
  through `SerialObservationStep`, as required by [APP] 6.8.1, 6.10 and 7.
* The content of MEI type 13 (CANopen General Reference, [APP] 6.20): [APP]
  Annex B states that its format is defined by CiA, outside both sources.
  Its PDU is decoded as opaque MEI data with the MEI type echoed.
* The formats and meanings of user-defined function codes (65-72, 100-110):
  [APP] section 5 leaves them to the user. They decode as opaque data.
* The BSD socket API and the underlying TCP algorithms are not Modbus
  message formats. [TCP] 4.3.1 explicitly permits other stack interfaces;
  4.3.2 recommends Nagle, keep-alive, reuse-address and retransmission
  settings without mandating them. These recommendations do not restrict
  the accepted Modbus messages. The mandatory port, connection-pool,
  access-control, socket-resource and IP configuration rules of 4.1-4.3
  are included below, together with the obligations of 4.2.1's
  implementation rules. Keep-alive and TCP reset events of 4.2.2 are
  supplied by the underlying transport; the connection model allows
  closing after a transport error.
* The [TCP] section 5 implementation guideline: its objective is "to propose an
  example of a messaging service implementation", not a rule on messages.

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
* [APP] 6.14 limits the expected response to 253 bytes and its response
  data length to 0xF5 bytes, but no diagram names the exception for an
  oversized expected response. Both 02 and 03 are allowed.
* [APP] 6.19 and Annex A reserve MEI types 0-12 and 15-255 but name no
  exception for them. As for a reserved Diagnostics sub-function ([APP]
  figure 18) they answer 01.
* The exception rows for fixed one-byte requests describe their normal
  request formats. An incorrect implied length is exception 03 under
  [APP] section 7, including for these functions.
* [TCP] 4.4.2.2 requires exception 01 for an invalid function code.
  [APP] 4.1 describes the exception function code as the original byte
  with its most significant bit set. This also defines an exception
  response to an invalid request whose function byte already has that bit
  set.
* An empty PDU or one over 253 bytes cannot arrive over TCP: its MBAP Length
  would be 1 or above 254, an "Error on MBAP", and the indication is
  discarded ([TCP] figure 16, `ServerFrameStep`). Such a PDU gets no
  response.
* [APP] 6.8.1 sub-function 14 clears the overrun counter "and reset the
  error flag" without saying where the flag is kept. It is
  `CommState.overrunFlag`; a device may also show it as one bit of its
  device-defined diagnostic register (`Capabilities.overrunFlagBit`), which
  sub-function 14 then clears. A serial-port overrun observation sets the
  flag through `SerialObservationStep`; ordinary TCP requests do not.
  Whether Restart Communications, which
  initializes the port, also resets the flag is not said; both are allowed.
* Figure 11 of [TCP] joins "Confirmation error" and response timer expiry at
  one retry decision ("Retries number not reached" or "reached"), while
  [TCP] 4.4.1.3 says a bad response is "signaled to the user application
  using a Negative Confirmation". Below the retry limit a client may do
  either; at the limit it confirms negatively. Whether a retry reuses the
  Transaction Identifier is not said; both are allowed.
* [APP] figure 30 checks "Function code supported" (01) before the Read
  Device ID code (03), and an unsupported MEI type answers 01 like an
  unsupported Diagnostics sub-function (figure 18). So a malformed Read
  Device Identification request (illegal code, wrong length) gets 01 from a
  device that does not support MEI type 14 and 03 from one that does.
* [APP] 6.9 exempts "poll commands" from the event counter without defining
  them. The server model carries a device-defined `isPoll` predicate.
* Return Query Data accepts any data values within the "N x 2 Bytes"
  field specified by [APP] 6.8. The word "Any" in 6.8.1 does not change
  that field's width.
* [APP] 6.8.1 sub-function 0B counts messages "detected on the
  communications system", while [APP] 6.10 calls the same count the
  messages "processed" and says it "is identical". On TCP every message the
  Modbus server receives is detected, so it counts every message.
* Whether a monitored message in Listen Only Mode is "processed" (sub-function
  0E) is not said; both are allowed. Whether a clearing request (Restart
  Communications, Clear Counters) counts itself after clearing, and whether
  a counter read returns the count before or after the current message, are
  not said; both are allowed.
* The counters and the event count are two-byte fields ([APP] 6.8.1, 6.9).
  What happens past 65535 is not said: wrapping to 0 and staying at 65535
  are both allowed (`Bump16`).
* [APP] 6.8.1 says data 00 00 "leave the log as it was prior to the
  restart", while [APP] 6.10 says the restart event byte is stored, and in
  "Stop on Error" mode "the rest of the log is cleared to zeros". The data
  value that selects the mode is not given. Each of these logs is allowed.
  The normal response to Restart Communications "occurs before the restart
  is executed", so the send event may be stored before or after the restart.
* [APP] 6.9 does not say whether Get Comm Event Log is one of the "fetch
  event counter commands"; it may leave the event counter as it was or
  increment it.
* [APP] 6.8.1 sub-function 01 restarts and initializes the serial port; it
  does not say whether the ASCII delimiter returns to its default LF. Both
  are allowed. The power-up confidence tests it runs may set the diagnostic
  register, whose bits are device defined.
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
  /-- 00: any values in an "N x 2 Bytes" data field ([APP] 6.8, 6.8.1). -/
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
  | .returnQueryData =>
      if d.length % 2 = 0 then some (.returnQueryData d) else none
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

/-- The category of an object id ([APP] 6.21 table): 0x00-0x02 basic (1),
0x03-0x7F regular (2), 0x80-0xFF extended (3). -/
def objCategory (id : Nat) : Nat := if id ≤ 0x02 then 1 else if id ≤ 0x7F then 2 else 3

/-- The identification level a stream access asks for: "01: request to get
the basic device identification", 02 regular, 03 extended ([APP] 6.21). -/
def ReadDevIdCode.level : ReadDevIdCode → Nat
  | .basic => 1 | .regular => 2 | .extended => 3 | .specific => 0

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
  /-- A user-defined or legacy-reserved function code ([APP] 5).
  Its data is opaque; unassigned public codes are reserved for future use. -/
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

/-- Memory Parity Error is specific to file functions 20 and 21 with
reference type 6 ([APP] section 7). -/
def Request.usesFileExceptions : Request → Bool
  | .readFileRecord subs => subs.all (fun s => s.refType == 6)
  | .writeFileRecord subs => subs.all (fun s => s.refType == 6)
  | _ => false

/-- Why a request PDU is not a valid request. Each constructor names a rule;
`RequestError.Raises` gives the exception it calls for. -/
inductive RequestError where
  /-- No function code byte ([APP] 4.1). -/
  | empty
  /-- More than 253 bytes ([APP] 4.1). -/
  | pduTooLong
  /-- Function code 0 or 128-255 ([APP] 4.1). -/
  | invalidFunctionCode (fc : Nat)
  /-- An unassigned public function code is reserved for future use
  ([APP] 5), rather than available as a user-defined function. -/
  | unassignedFunctionCode
  /-- The PDU's length is not the one its fields imply ([APP] 7, code 03:
  "the implied length is incorrect"). -/
  | lengthMismatch
  /-- A quantity outside its range ([APP] figures 11-14, 21, 22, 27). -/
  | quantityOutOfRange
  /-- An address span exceeds 65535, or a file reference violates the
  reference type, file number or record bounds ([APP] 4.4, 6.14-6.15). -/
  | addressOutOfRange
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
  /-- A Read Device Identification request (MEI type 14) that is not exactly
  the Read Device ID code and the Object Id ([APP] 6.21 request table). -/
  | devIdLengthMismatch
  /-- Read File Record whose expected response exceeds its response data
  length limit or the PDU limit ([APP] 6.14). -/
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

/-- Byte layout and data-value checks from the [APP] section 6 diagrams.
Fixed address constraints follow in `decodeRequest`; device-map checks
belong to `AddressOk`. -/
private def decodeRequestFields (pdu : Bytes) : Except RequestError Request :=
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
                  if readFileResponseSize subs > 2 + 0xF5 then .error .responseTooLong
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
              | _ => .error .devIdLengthMismatch
            else .error .reservedMeiType
        | [] => .error .lengthMismatch
    | _ =>
        if category fc = .publicUnassigned then .error .unassignedFunctionCode
        else .ok (.other fc d)

/-- Address constraints that do not depend on the device's data map:
16-bit primary-table spans ([APP] 4.4) and file reference type 6, file
numbers 1-65535, and records 0-9999 ([APP] 6.14-6.15). -/
def Request.staticAddressOk : Request → Bool
  | .readCoils a q | .readDiscreteInputs a q |
    .readHoldingRegisters a q | .readInputRegisters a q => a + q ≤ 65536
  | .writeMultipleCoils a vs => a + vs.length ≤ 65536
  | .writeMultipleRegisters a vs => a + vs.length ≤ 65536
  | .readWriteMultipleRegisters rs rq ws vs => rs + rq ≤ 65536 && ws + vs.length ≤ 65536
  | .readFileRecord subs => subs.all fun s =>
      s.refType = 6 && 1 ≤ s.fileNumber && s.fileNumber ≤ 65535 &&
      s.recordNumber ≤ 9999 && s.recordNumber + s.recordLength ≤ 10000
  | .writeFileRecord subs => subs.all fun s =>
      s.refType = 6 && 1 ≤ s.fileNumber && s.fileNumber ≤ 65535 &&
      s.recordNumber ≤ 9999 && s.recordNumber + s.data.length ≤ 10000
  | _ => true

/-- The full device-independent request rules. Value and length checks
precede address checks in the function diagrams; whether the addressed
items exist on a particular device is checked by `AddressOk`
([APP] 4.4, 6.1-6.21, 7). -/
def decodeRequest (pdu : Bytes) : Except RequestError Request :=
  match decodeRequestFields pdu with
  | .error e => .error e
  | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange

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

/-- A stream begins at object zero and continues at the Next Object Id
from the preceding response ([APP] 6.21). The client retains that response
for the same target and access code; individual access has no continuation. -/
def DevIdContinuation (previous : Option DevIdResponse) (code : ReadDevIdCode)
    (objectId : Nat) : Prop :=
  code = .specific ∨
    match previous with
    | none => objectId = 0
    | some r => r.code = code ∧ r.moreFollows = true ∧ objectId = r.nextObjectId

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
  byte exception code defined in section 7 ([APP] 4.1). The client hands a
  well-formed exception response to the user application ([TCP] 4.4.1.3). -/
  | exception (fc : Nat) (code : Byte)
  deriving DecidableEq, Repr

inductive ResponseError where
  /-- A response is relative to a request with the wire format of
  [APP] sections 4.1 and 6, not an arbitrary unencodable constructor. -/
  | invalidRequest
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
  /-- Report Server ID data with no Server ID followed by a Run Indicator
  Status byte 0x00 or 0xFF ([APP] 6.13). -/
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
  and the object is the requested one ([APP] 6.21); the conformity level
  must be one with individual access (0x81-0x83), since a level of
  0x01-0x03 means "stream access only". -/
  | badIndividualAccess
  /-- A stream response starts at the requested object (or restarts at
  zero for an unknown object), returns distinct objects, and identifies a
  further object when more follows ([APP] 6.21). -/
  | badDeviceIdStream
  /-- An object of a category above the conformity level the response
  states, or above a stream request's level. "If the server device is
  asked for a description level higher that its conformity level, It must
  respond in accordance with its actual conformity level" ([APP] 6.21): a
  server answers at most at the level asked for and at most at its own. -/
  | objectAboveLevel
  /-- An object 0x00-0x06 whose value is not an ASCII string ([APP] 6.21). -/
  | notAscii
  /-- An object id of 0x07-0x7F, which the [APP] 6.21 object table marks
  "Reserved": not an object a device may define (`reservedObjectId`). -/
  | reservedObjectId
  /-- Force Listen Only Mode: "No Response Returned" ([APP] 6.8.1). -/
  | noNormalResponseDefined
  /-- An MBAP Protocol Identifier other than 0x0000 in a response ([TCP]
  4.4.1.3, "the Protocol Identifier that must be 0x0000"). Set by
  `clientReceive`, not by the PDU decoder. -/
  | badProtocolId
  /-- A gateway response identifies the same serial device as the request
  ([TCP] 4.4.1.3). -/
  | badUnitId
  /-- The exception code is one of the codes defined in [APP] section 7,
  as required by the exception PDU definition in [APP] 4.1. -/
  | badExceptionCode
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

/-- Object ids 0x07-0x7F: "0x07 ... 0x7F Reserved" in the [APP] 6.21 object
table. The defined ids are 0x00-0x06 (Basic and Regular) and the private
range "[0x80 - 0xFF]" (Extended). -/
def reservedObjectId (id : Nat) : Bool := decide (0x07 ≤ id ∧ id ≤ 0x7F)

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
          else if (data.drop 1).any (fun b => b.toNat = 0x00 || b.toNat = 0xFF) then
            .ok (.reportServerId data)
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
                if os.any (fun o => reservedObjectId o.1) then .error .reservedObjectId
                else if code = .specific ∧
                    ¬ (more.toNat = 0 ∧ os.map Prod.fst = [obj] ∧ 0x80 ≤ conf.toNat) then
                  .error .badIndividualAccess
                else if ¬ os.all (fun o => decide (objCategory o.1 ≤ conf.toNat % 0x80) &&
                    (code = .specific || decide (objCategory o.1 ≤ code.level))) then
                  .error .objectAboveLevel
                else if code ≠ .specific ∧
                    ¬ (os ≠ [] ∧ (os.map Prod.fst).Nodup ∧
                       (os.head?.map Prod.fst = some obj ∨
                         (2 < obj ∧ os.head?.map Prod.fst = some 0)) ∧
                       (more.toNat = 0 ∧ os.head?.map Prod.fst = some 0 →
                         [0, 1, 2].all (fun i => i ∈ os.map Prod.fst)) ∧
                       (more.toNat = 0xFF →
                         next.toNat ∉ os.map Prod.fst ∧
                         reservedObjectId next.toNat = false ∧
                         objCategory next.toNat ≤ min code.level (conf.toNat % 0x80))) then
                  .error .badDeviceIdStream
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
  let requestOk := match decodeRequest (encodeRequest req) with
    | .ok decoded => decoded == req
    | .error _ => false
  if !requestOk then .error .invalidRequest else
  match pdu with
  | [] => .error .lengthMismatch
  | fcb :: d =>
    if pdu.length > maxPduLength then .error .pduTooLong
    else if fcb.toNat = req.functionCode then (decodeNormal req pdu d).map .normal
    else if fcb.toNat = exceptionFunctionCode req.functionCode then
      match d with
      | [code] =>
          if (ExceptionCode.ofByte? code).isSome ∧
              (code ≠ 0x08 ∨ req.usesFileExceptions) then .ok (.exception fcb.toNat code)
          else .error .badExceptionCode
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
common, to regard all four tables as overlaying one another"); the device's
overlay is `Capabilities.overlay`, and a write changes only the written
items and the items overlaid on them (`Confined`). -/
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
  /-- A stable device-defined enumeration of identification objects.
  [APP] 6.21 specifies the first object and continuation, but does not
  require increasing numeric object identifiers. -/
  objectOrder : List Nat := List.range 256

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
  serverId : ∃ sid run add, sid ≠ [] ∧ (run = 0x00 ∨ run = 0xFF) ∧
    m.serverIdData = sid ++ [run] ++ add
  /-- Report Server ID has one unsegmented response ([APP] 6.13, 4.1). -/
  serverIdSize : 2 + m.serverIdData.length ≤ maxPduLength
  /-- "Basic Device Identification. All objects of this category are
  mandatory : VendorName, Product code, and revision number" ([APP] 6.21). -/
  basicObjects : ∀ i, i ≤ 2 → (m.deviceObjects i).isSome
  /-- Only defined ids: 0x00-0x06 and the private range 0x80-0xFF; "0x07 ...
  0x7F Reserved" ([APP] 6.21 object table). -/
  objectIds : ∀ i, (m.deviceObjects i).isSome → i ≤ 0xFF ∧ reservedObjectId i = false
  ascii : ∀ i v, i ≤ 0x06 → m.deviceObjects i = some v → ∀ b ∈ v, b.toNat < 0x80
  /-- "An object is indivisible, therefore any object must have a size
  consistent with the size of transaction response" ([APP] 6.21): one object
  fits a Read Device Identification response of at most 253 bytes, whose
  fixed fields (function code, MEI type, ReadDevId code, conformity level,
  More Follows, Next Object Id, Number Of Objects) and the object's id and
  length bytes take 9 bytes. -/
  objectSize : ∀ i v, m.deviceObjects i = some v → 9 + v.length ≤ maxPduLength
  conformityLevel : 1 ≤ m.conformity.level ∧ m.conformity.level ≤ 3
  objectLevel : ∀ i, (m.deviceObjects i).isSome → objCategory i ≤ m.conformity.level
  objectOrderDistinct : m.objectOrder.Nodup
  objectOrderComplete : ∀ i, (m.deviceObjects i).isSome → i ∈ m.objectOrder
  objectOrderStart : m.objectOrder.head? = some 0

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
  /-- The overrun "error flag" that sub-function 14 resets ([APP] 6.8.1). -/
  overrunFlag : Bool

/-- An item of the primary tables ([APP] 4.3), or one of the eight Exception
Status outputs, which are output references of the device ([APP] 6.7: "the
Exception Output references are known") and so may be coils of its
overlay. -/
inductive Item where
  | coil (a : Nat)
  | discreteInput (a : Nat)
  | inputRegister (a : Nat)
  | holdingRegister (a : Nat)
  | exceptionOutput (i : Nat)
  deriving DecidableEq, Repr

/-- What a device implements. "Function code supported" in [APP] figures
11-30. -/
structure Capabilities where
  supportsFunction : Nat → Bool
  supportsDiag : DiagSub → Bool
  supportsMei : Nat → Bool
  /-- The device's overlay of its tables ([APP] 4.3): `overlay i j` when
  writing item `i` may change item `j`. How `j` changes is device defined. -/
  overlay : Item → Item → Prop
  /-- A gateway may answer 0A or 0B ([APP] 7). -/
  isGateway : Bool
  /-- The "poll commands" of [APP] 6.9 (not defined by the documents). -/
  isPoll : Request → Bool
  /-- The bit of the device-defined diagnostic register ([APP] 6.8.1
  sub-function 02) that shows the overrun error flag, if the device keeps
  the flag there. -/
  overrunFlagBit : Option (Fin 16)
  /-- "The maximum number of simultaneous MODBUS requests the server can
  accept ... is called "NumberMaxOfSeverTransaction" and must be described
  as one of the MODBUS server features" ([TCP] 4.4.2.1). -/
  maxServerTransactions : Nat

/-- "It may have a value from 1 to 16 depending on the device capabilities"
([TCP] 4.4.2.1). -/
structure Capabilities.WellFormed (c : Capabilities) : Prop where
  maxServerTransactions : 1 ≤ c.maxServerTransactions ∧ c.maxServerTransactions ≤ 16

structure Server where
  caps : Capabilities
  data : DataModel
  comm : CommState
  /-- The MODBUS transactions held by other requests the server is serving
  at the same time ([TCP] 4.4.2.1: "The MODBUS server can accept to serve
  simultaneously several MODBUS requests"). Each holds one from its
  instantiation ([TCP] figure 16 "Instantiate a MB Transaction") to its
  response; see `TransactionInstantiated` and `TransactionReleased`. -/
  openTransactions : Nat
  /-- The function codes the server is at present "in the wrong state to
  process a request of this type, for example because it is unconfigured
  and is being asked to return register values" ([APP] 7, exception 01).
  Which states these are is device defined; the device's own logic changes
  it (`LocalStep`). -/
  wrongStateFor : Nat → Bool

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

/-- The objects a stream access returns, in the device's enumeration,
beginning at the requested object and restricted to the effective
identification category ([APP] 6.21). -/
def streamObjects (m : DataModel) (eff start : Nat) : List (Nat × Bytes) :=
  let objects := m.objectOrder.filterMap fun id =>
    if objCategory id ≤ eff then (m.deviceObjects id).map (id, ·) else none
  objects.dropWhile (fun o => o.1 != start)

/-- Size of a Read Device Identification normal response carrying `objs`:
function code, MEI type, ReadDevId code, conformity level, More Follows,
Next Object Id, Number Of Objects, then per object its id, length and value
([APP] 6.21). -/
def devIdResponseSize (objs : List (Nat × Bytes)) : Nat :=
  7 + (objs.map fun o => 2 + o.2.length).sum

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
      -- "In case of a response that does not fit into a single response,
      -- several transactions (request/response) must be done"; figure 30
      -- "Segmentation required -> NO -> More follows = 00". The server sends
      -- `k` objects: all of them when they fit, otherwise a non-empty prefix
      -- that fits (objects are indivisible). More Follows and Next Object Id
      -- follow.
      ∃ k, k ≤ all.length ∧ devIdResponseSize (all.take k) ≤ maxPduLength ∧
        (devIdResponseSize all ≤ maxPduLength → k = all.length) ∧
        (all ≠ [] → 1 ≤ k) ∧
        r ={ code := code, conformity := m.conformity.toNat,
              moreFollows := decide (k < all.length),
              nextObjectId := if k < all.length then ((all[k]?).map Prod.fst).getD 0 else 0,
              objects := all.take k }

/-- A two-byte counter after adding `d` ("incremented", [APP] 6.8.1, 6.9).
Past 65535 it may wrap or stay at 65535: the documents do not say. -/
def Bump16 (old d new : Nat) : Prop :=
  new = (old + d) % 65536 ∨ new = min (old + d) 65535

/-- "Each new byte flushes the oldest byte from the field"; "Byte 0 is the
most recent event"; "0-64 bytes" ([APP] 6.10). -/
def pushEvent (e : CommEvent) (log : List CommEvent) : List CommEvent :=
  (e :: log).take 64

/-- The Receive Event a server stores "when a query message is received ...
before the remote device processes the message" ([APP] 6.10). On TCP no
message is a broadcast (a directly connected server is addressed by its IP
address, [TCP] 4.4.1.2) and the serial-line conditions Communication Error
and Character Overrun do not occur, so only bit 5, "Currently in Listen Only
Mode", varies. -/
def receiveEvent (s : Server) : CommEvent :=
  .receive false false s.comm.listenOnly false

/-- Effects of Restart Communications Option on the mode, the event counter,
the delimiter and the busy status ([APP] 6.8.1 sub-function 01): the port
leaves Listen Only Mode ("This function is the only one that brings the port
out of Listen Only Mode"); "all of its communications event counters are
cleared" (the event counter is reset, [APP] 6.9, and may then count the
restart message itself); the port is initialized, so the delimiter stays or
returns to its default LF; a program command still being processed is not a
communications counter, so the busy status stays. The power-up confidence
tests may set the device-defined diagnostic register, which is left free.
The Diagnostics counters and the event log are in `CounterStep` and
`LogStep`. -/
def RestartComm (s s' : Server) : Prop :=
  s'.comm.listenOnly = false ∧
  (s'.comm.eventCounter = 0 ∨ s'.comm.eventCounter = 1) ∧
  (s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∨ s'.comm.asciiDelimiter = 0x0A) ∧
  s'.comm.busy = s.comm.busy ∧
  -- the port is initialized: whether that resets the overrun flag is not said
  (s'.comm.overrunFlag = s.comm.overrunFlag ∨ s'.comm.overrunFlag = false)

/-- The diagnostic register with bit `i` cleared. -/
def clearBit16 (r : Nat) (i : Fin 16) : Nat :=
  if r / 2 ^ i.val % 2 = 1 then r - 2 ^ i.val else r

/-- The diagnostic register after Clear Overrun Counter and Flag: the bit
that shows the flag, if the device keeps one, is cleared; the rest stays
([APP] 6.8.1 sub-function 14). -/
def overrunClearedRegister (c : Capabilities) (r : Nat) : Nat :=
  match c.overrunFlagBit with
  | none => r
  | some i => clearBit16 r i

/-- The items a request writes ([APP] 6.5, 6.6, 6.11, 6.12, 6.16, 6.17). -/
def Request.targets : Request → Item → Prop
  | .writeSingleCoil a _, i => i = .coil a
  | .writeSingleRegister a _, i => i = .holdingRegister a
  | .writeMultipleCoils a vs, i => ∃ k, k < vs.length ∧ i = .coil (a + k)
  | .writeMultipleRegisters a vs, i => ∃ k, k < vs.length ∧ i = .holdingRegister (a + k)
  | .maskWriteRegister a _ _, i => i = .holdingRegister a
  | .readWriteMultipleRegisters _ _ ws vs, i =>
      ∃ k, k < vs.length ∧ i = .holdingRegister (ws + k)
  | _, _ => False

/-- The file records a request writes ([APP] 6.15). -/
def Request.fileTargets : Request → Nat → Nat → Prop
  | .writeFileRecord subs, f, r =>
      ∃ sb ∈ subs, sb.fileNumber = f ∧ sb.recordNumber ≤ r ∧ r < sb.recordNumber + sb.data.length
  | _, _, _ => False

/-- The items a request may change: those it writes and those the device
overlays on them ([APP] 4.3). -/
def Reach (c : Capabilities) (req : Request) (j : Item) : Prop :=
  req.targets j ∨ ∃ t, req.targets t ∧ c.overlay t j

/-- The frame rule. The overlay of [APP] 4.3 is "between the four primary
tables" only; a request changes no item outside its reach, no file record it
does not write, and nothing else of the data: not the FIFO queues ("does not
clear them", [APP] 6.18), the Report Server ID data, the identification
objects or the conformity level (device properties, [APP] 6.13, 6.21). The
set of items that exist does not change. -/
def Confined (c : Capabilities) (req : Request) (m m' : DataModel) : Prop :=
  (∀ a, (m'.coils a).isSome = (m.coils a).isSome) ∧
  (∀ a, (m'.discreteInputs a).isSome = (m.discreteInputs a).isSome) ∧
  (∀ a, (m'.inputRegisters a).isSome = (m.inputRegisters a).isSome) ∧
  (∀ a, (m'.holdingRegisters a).isSome = (m.holdingRegisters a).isSome) ∧
  (∀ f r, (m'.fileRecords f r).isSome = (m.fileRecords f r).isSome) ∧
  (∀ a, ¬ Reach c req (.coil a) → m'.coils a = m.coils a) ∧
  (∀ a, ¬ Reach c req (.discreteInput a) → m'.discreteInputs a = m.discreteInputs a) ∧
  (∀ a, ¬ Reach c req (.inputRegister a) → m'.inputRegisters a = m.inputRegisters a) ∧
  (∀ a, ¬ Reach c req (.holdingRegister a) → m'.holdingRegisters a = m.holdingRegisters a) ∧
  (∀ i, i < 8 → ¬ Reach c req (.exceptionOutput i) →
     bitOf m'.exceptionStatus i = bitOf m.exceptionStatus i) ∧
  (∀ f r, ¬ req.fileTargets f r → m'.fileRecords f r = m.fileRecords f r) ∧
  m'.fifoQueues = m.fifoQueues ∧ m'.serverIdData = m.serverIdData ∧
  m'.deviceObjects = m.deviceObjects ∧ m'.conformity = m.conformity ∧
  m'.objectOrder = m.objectOrder

/-- The meaning of each request on success: the data after and the normal
response ([APP] 6). Reads leave the data unchanged; "The function reads the
queue contents, but does not clear them" ([APP] 6.18); Diagnostics "User
logic, like discrete and registers, is not accessed" ([APP] 6.8). Writes
are `Confined`. -/
def Executes (s : Server) (req : Request) (s' : Server) (r : NormalResponse) : Prop :=
  let m := s.data
  let framed := Confined s.caps req m s'.data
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
  | .writeSingleCoil a on =>
      s'.data.coils a = some on ∧ framed ∧ r = .writeSingleCoil a on
  | .writeSingleRegister a v =>
      s'.data.holdingRegisters a = some v ∧ framed ∧ r = .writeSingleRegister a v
  | .readExceptionStatus => s'.data = m ∧ r = .readExceptionStatus m.exceptionStatus
  | .diagnostics d =>
      s'.data = m ∧
      match d with
      | .returnQueryData x => r = .diagnostics (.returnQueryData x)
      | .restartCommunications cl => r = .diagnostics (.restartCommunications cl)
      | .returnDiagnosticRegister =>
          r = .diagnostics (.diagnosticRegister s.comm.diagnosticRegister)
      | .changeAsciiInputDelimiter c => r = .diagnostics (.changeAsciiInputDelimiter c)
      | .forceListenOnly => False
      | .clearCountersAndDiagnosticRegister => r = .diagnostics .clearCountersAndDiagnosticRegister
      -- The count "since its last restart, clear counters operation, or
      -- power-up", with or without the current message.
      | .counter c =>
          ∃ v, (v = s.comm.counters c ∨ v = s'.comm.counters c) ∧ r = .diagnostics (.counter c v)
      | .clearOverrunCounterAndFlag => r = .diagnostics .clearOverrunCounterAndFlag
  | .getCommEventCounter =>
      s'.data = m ∧ r = .getCommEventCounter s.comm.busy s.comm.eventCounter
  -- "The message counter ... is identical to that returned by the Diagnostic
  -- function (code 08), sub-function Return Bus Message Count". The log holds
  -- this request's own Receive Event, "stored before the remote device
  -- processes the message" ([APP] 6.10).
  | .getCommEventLog =>
      s'.data = m ∧ ∃ mc,
        (mc = s.comm.counters .busMessage ∨ mc = s'.comm.counters .busMessage) ∧
        r = .getCommEventLog s.comm.busy s.comm.eventCounter mc
              (pushEvent (receiveEvent s) s.comm.eventLog)
  | .writeMultipleCoils a vs =>
      Written s'.data.coils a vs ∧ framed ∧ r = .writeMultipleCoils a vs.length
  | .writeMultipleRegisters a vs =>
      Written s'.data.holdingRegisters a vs ∧ framed ∧ r = .writeMultipleRegisters a vs.length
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
      framed ∧ r = .writeFileRecord subs
  -- "Result = (Current Contents AND And_Mask) OR (Or_Mask AND (NOT And_Mask))"
  | .maskWriteRegister a n o =>
      (∃ cur, m.holdingRegisters a = some cur ∧
        s'.data.holdingRegisters a = some ((cur &&& n) ||| (o &&& (0xFFFF - n)))) ∧
      framed ∧ r = .maskWriteRegister a n o
  -- "The write operation is performed before the read."
  | .readWriteMultipleRegisters rs rq ws vs =>
      Written s'.data.holdingRegisters ws vs ∧ framed ∧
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
commands, or fetch event counter commands" ([APP] 6.9). Get Comm Event Log
may or may not be one of the "fetch event counter commands". -/
def EventCounterRule (s : Server) (req : Request) (s' : Server) : Prop :=
  let same := s'.comm.eventCounter = s.comm.eventCounter
  let bump := Bump16 s.comm.eventCounter 1 s'.comm.eventCounter
  match req with
  | .getCommEventCounter => same
  | .getCommEventLog => same ∨ bump
  | _ => if s.caps.isPoll req then same else bump

/-- The mode, busy status, diagnostic register, delimiter and event counter
after a request that executed without exception. Only Restart
Communications, Clear Counters and Diagnostic Register ("The goal is to
clear all counters and the diagnostic register"; the event counter "can be
reset" by it, [APP] 6.9), Change ASCII Input Delimiter and Force Listen
Only Mode change them beyond the event counter rule; Clear Overrun Counter
and Flag ("reset the error flag") resets the overrun flag and the register
bit that shows it. -/
def CommEffect (s : Server) (req : Request) (s' : Server) : Prop :=
  let keepFlag := s'.comm.overrunFlag = s.comm.overrunFlag
  let keepBusyReg :=
    s'.comm.busy = s.comm.busy ∧ s'.comm.diagnosticRegister = s.comm.diagnosticRegister
  match req with
  | .diagnostics (.restartCommunications _) => RestartComm s s'
  | .diagnostics .clearCountersAndDiagnosticRegister =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
      s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ s'.comm.diagnosticRegister = 0 ∧
      (s'.comm.eventCounter = 0 ∨ s'.comm.eventCounter = 1) ∧
      (if s.caps.overrunFlagBit.isSome then s'.comm.overrunFlag = false else keepFlag)
  | .diagnostics .clearOverrunCounterAndFlag =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
      s'.comm.diagnosticRegister = overrunClearedRegister s.caps s.comm.diagnosticRegister ∧
      s'.comm.overrunFlag = false ∧
      s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ EventCounterRule s req s'
  | .diagnostics (.changeAsciiInputDelimiter c) =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ keepBusyReg ∧ s'.comm.asciiDelimiter = c ∧
      keepFlag ∧ EventCounterRule s req s'
  | .diagnostics .forceListenOnly =>
      s'.comm.listenOnly = true ∧ keepBusyReg ∧ s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
      keepFlag ∧ EventCounterRule s req s'
  | _ =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ keepBusyReg ∧
      s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ keepFlag ∧ EventCounterRule s req s'

/-- The outcome of a request. -/
inductive Outcome where
  | normal (r : NormalResponse)
  | exception (c : ExceptionCode)
  /-- No response is sent. -/
  | silent

def Outcome.isSilent : Outcome → Bool
  | .silent => true
  | _ => false

def Outcome.isException : Outcome → Bool
  | .exception _ => true
  | _ => false

/-- The outcome is an exception response with one of `codes`. -/
def Outcome.exceptionIn (out : Outcome) (codes : List ExceptionCode) : Bool :=
  match out with
  | .exception c => decide (c ∈ codes)
  | _ => false

/-- No action was taken: the data, the mode, the busy status, the event
counter ("not incremented for exception responses"), the diagnostic register,
the delimiter and the overrun flag are unchanged. -/
def NoAction (s s' : Server) : Prop :=
  s'.data = s.data ∧ s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
  s'.comm.eventCounter = s.comm.eventCounter ∧
  s'.comm.diagnosticRegister = s.comm.diagnosticRegister ∧
  s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
  s'.comm.overrunFlag = s.comm.overrunFlag

/-- The exception a decode error calls for. -/
def RaisesFor (c : Capabilities) (_fc : Nat) : RequestError → ExceptionCode → Prop
  | .addressOutOfRange, x => x = .illegalDataAddress
  | .unassignedFunctionCode, x => x = .illegalFunction
  | .reservedSubfunction, x => x = .illegalFunction
  | .reservedMeiType, x => x = .illegalFunction
  -- figure 18: sub-function support is checked before the data value
  | .illegalDiagnosticData sub, x =>
      x = (if c.supportsDiag sub then .illegalDataValue else .illegalFunction)
  -- figure 30: "Function code supported" (here MEI type 14, as in figure 18
  -- for a sub-function) is checked before the Read Device ID code
  | .illegalReadDevIdCode, x =>
      x = (if c.supportsMei 0x0E then .illegalDataValue else .illegalFunction)
  | .devIdLengthMismatch, x =>
      x = (if c.supportsMei 0x0E then .illegalDataValue else .illegalFunction)
  | .responseTooLong, x => x = .illegalDataAddress ∨ x = .illegalDataValue
  | .lengthMismatch, x => x = .illegalDataValue
  | .empty, _ => False
  | .pduTooLong, _ => False
  | .invalidFunctionCode _, _ => False
  | _, x => x = .illegalDataValue

/-- Errors that get no response: an empty or over-long PDU fails the MBAP
check and is discarded ([TCP] figure 16). An invalid function code is
handled in `RegularStep` before decoding. -/
def RequestError.unanswered : RequestError → Bool
  | .empty | .pduTooLong | .invalidFunctionCode _ => true
  | _ => false

/-- Execution, after every check passed ([APP] figure 9 "Execute MB
function", "ExceptionCode = 4, 5, 6"; 08 for function codes 20 and 21,
[APP] 7). -/
def ExecStep (s : Server) (req : Request) (s' : Server) (out : Outcome) : Prop :=
  -- a partly done Clear Overrun Counter and Flag may have reset the flag
  let keep := s'.comm.listenOnly = s.comm.listenOnly ∧
    s'.comm.eventCounter = s.comm.eventCounter ∧ s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
    (s'.comm.overrunFlag = s.comm.overrunFlag ∨
     (req = .diagnostics .clearOverrunCounterAndFlag ∧ s'.comm.overrunFlag = false))
  let failure :=
    -- 04 "An unrecoverable error occurred while the server was attempting to
    -- perform the requested action": the action may be partly done, and the
    -- device-defined diagnostic register may record the error.
    (out = .exception .serverDeviceFailure ∧ Confined s.caps req s.data s'.data ∧ keep ∧
       s'.comm.busy = s.comm.busy) ∨
    -- 05 "The server has accepted the request and is processing it, but a
    -- long duration of time will be required to do so": the action may be
    -- under way, and a command is now being processed ([APP] 6.9 busy).
    (out = .exception .acknowledge ∧ Confined s.caps req s.data s'.data ∧ keep ∧
       s'.comm.busy = true ∧ s'.comm.diagnosticRegister = s.comm.diagnosticRegister) ∨
    -- 06 "The server is engaged in processing a long-duration program command"
    (out = .exception .serverDeviceBusy ∧ s.comm.busy = true ∧ NoAction s s') ∨
    -- 08 "the extended file area failed to pass a consistency check"
    (req.usesFileExceptions = true ∧ out = .exception .memoryParityError ∧
       Confined s.caps req s.data s'.data ∧ keep ∧ s'.comm.busy = s.comm.busy)
  match req with
  -- User-defined, legacy-reserved and CANopen request content is outside
  -- the sources. The response envelope and exception scope still apply.
  | .other _ _ | .canopenGeneralReference _ =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
      s'.comm.overrunFlag = s.comm.overrunFlag ∧
      (match out with
       | .normal r =>
           (∃ pdu, EncodesResponse req (.normal r) pdu) ∧ EventCounterRule s req s'
       | .exception .memoryParityError => False
       | .exception .gatewayPathUnavailable | .exception .gatewayTargetDeviceFailedToRespond =>
           s.caps.isGateway = true ∧ s'.comm.eventCounter = s.comm.eventCounter
       | _ => s'.comm.eventCounter = s.comm.eventCounter)
  | _ =>
      (∃ r, out = .normal r ∧ Executes s req s' r ∧ CommEffect s req s' ∧
         ∃ pdu, EncodesResponse req (.normal r) pdu) ∨
      -- "Forces the addressed remote device to its Listen Only Mode ... No
      -- response is returned."
      (req = .diagnostics .forceListenOnly ∧ out = .silent ∧ s'.data = s.data ∧
         CommEffect s req s') ∨
      failure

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
code" first; [TCP] 4.4.2.2: "The function code is first controlled : in case
of invalidity a MODBUS exception response is built (Exception code 1 :
Invalid function)"). Function code 0 or 128-255 is invalid ([APP] 4.1)
and gets 01. A
supported function code also gets 01 while the server is in the wrong state
for it ([APP] 7: "It could also indicate that the server is in the wrong
state to process a request of this type"). An empty or over-long PDU cannot
pass the MBAP check ([TCP] figure 16) and gets no response. -/
def RegularStep (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  match pdu with
  | [] => out = .silent ∧ NoAction s s'
  | fcb :: _ =>
    let fc := fcb.toNat
    if pdu.length > maxPduLength then out = .silent ∧ NoAction s s'
    else if fc = 0 then out = .exception .illegalFunction ∧ NoAction s s'
    else if 0x80 ≤ fc then out = .exception .illegalFunction ∧ NoAction s s'
    else if s.caps.supportsFunction fc = false ∨ s.wrongStateFor fc = true then
      out = .exception .illegalFunction ∧ NoAction s s'
    else
      match decodeRequest pdu with
      | .error e =>
          NoAction s s' ∧
          (if e.unanswered then out = .silent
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
  | .ok (.diagnostics (.restartCommunications _)) =>
      if s.caps.supportsFunction 8 = true ∧ s.caps.supportsDiag .restartCommunications = true
      then s'.data = s.data ∧ RestartComm s s'
      else NoAction s s'
  | _ => NoAction s s'

/-! ### Diagnostics counters and the Comm Event Log, for every message -/

/-- The PDU was a Restart Communications Option that took effect: it was
answered normally, or it brought the port out of Listen Only Mode
([APP] 6.8.1 sub-function 01). -/
def Restarted (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) (cl : Bool) : Prop :=
  decodeRequest pdu = .ok (.diagnostics (.restartCommunications cl)) ∧
  (out = .normal (.diagnostics (.restartCommunications cl)) ∨
   (s.comm.listenOnly = true ∧ s'.comm.listenOnly = false))

/-- The message entered Listen Only Mode ([APP] 6.8.1 sub-function 04). -/
def Entered (s s' : Server) : Prop :=
  s.comm.listenOnly = false ∧ s'.comm.listenOnly = true

/-- The counters of sub-functions 0B-12 were cleared: by a restart ("all of
its communications event counters are cleared") or by Clear Counters and
Diagnostic Register ("clear all counters"); the character overrun counter
also by Clear Overrun Counter and Flag ([APP] 6.8.1). -/
def CounterCleared (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) (c : DiagCounter) :
    Prop :=
  (∃ cl, Restarted s pdu out s' cl) ∨
  (decodeRequest pdu = .ok (.diagnostics .clearCountersAndDiagnosticRegister) ∧
     out = .normal (.diagnostics .clearCountersAndDiagnosticRegister)) ∨
  (c = .busCharacterOverrun ∧
     decodeRequest pdu = .ok (.diagnostics .clearOverrunCounterAndFlag) ∧
     out = .normal (.diagnostics .clearOverrunCounterAndFlag))

/-- What one message adds to each counter ([APP] 6.8.1):
* 0B "messages that the remote device has detected": every message;
* 0C "CRC errors", 12 character overruns: serial-line conditions that do not
  occur on TCP, where the PDU arrives whole;
* 0D "MODBUS exception responses returned";
* 0E "messages ... that the remote device has processed": every answered
  message, Force Listen Only Mode and a restart out of Listen Only Mode;
  whether other unanswered messages count is not said;
* 0F messages "for which it has returned no response";
* 10 "Negative Acknowledge (NAK) exception" responses: code 07 is not in
  the [APP] 7 table, and a server sends only those codes;
* 11 "Server Device Busy exception" responses. -/
def CountDelta (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) :
    DiagCounter → Nat → Prop
  | .busMessage, d => d = 1
  | .busCommunicationError, d => d = 0
  | .busExceptionError, d => d = if out.isException then 1 else 0
  | .serverMessage, d =>
      if out.isSilent then
        ((Entered s s' ∨ ∃ cl, Restarted s pdu out s' cl) → d = 1) ∧ (d = 0 ∨ d = 1)
      else d = 1
  | .serverNoResponse, d => d = if out.isSilent then 1 else 0
  | .serverNak, d => d = 0
  | .serverBusy, d => d = if out.exceptionIn [.serverDeviceBusy] then 1 else 0
  | .busCharacterOverrun, d => d = 0

/-- Each counter after a message: incremented by its delta, or, when the
message cleared it, zero or the message's own delta. -/
def CounterStep (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) : Prop :=
  ∀ c, ∃ d, CountDelta s pdu out s' c d ∧
    ((CounterCleared s pdu out s' c ∧ (s'.comm.counters c = 0 ∨ s'.comm.counters c = d)) ∨
     (¬ CounterCleared s pdu out s' c ∧ Bump16 (s.comm.counters c) d (s'.comm.counters c)))

/-- The Send Event a server stores "when it finishes processing a request
message ... if the remote device returned a normal or exception response, or
no response" ([APP] 6.10): bit 0 for exception codes 1-3, bit 1 for 4, bit 2
for 5-6, bit 3 for 7 (never sent), bit 4 "Write Timeout Error Occurred" (a
device condition the documents do not define further), bit 5 the Listen Only
Mode at the moment the byte is stored (before or after the message changed
the mode). -/
def SendEventOk (s s' : Server) (out : Outcome) (e : CommEvent) : Prop :=
  ∃ writeTimeout lo, (lo = s.comm.listenOnly ∨ lo = s'.comm.listenOnly) ∧
    e = .send (out.exceptionIn [.illegalFunction, .illegalDataAddress, .illegalDataValue])
              (out.exceptionIn [.serverDeviceFailure])
              (out.exceptionIn [.acknowledge, .serverDeviceBusy])
              false writeTimeout lo

/-- The log after a restart event ([APP] 6.8.1 sub-function 01, [APP] 6.10):
with data FF 00 the log is cleared, the restart byte stored or not; with
00 00 the log is left as it was or the restart byte is added ("Continue on
Error"); in "Stop on Error" mode "the byte is added to the log and the rest
of the log is cleared to zeros". -/
def RestartLog (clearLog : Bool) (log log' : List CommEvent) : Prop :=
  let zeros := pushEvent .restart (log.map fun _ => CommEvent.restart)
  if clearLog then log' = [] ∨ log' = [.restart] ∨ log' = zeros
  else log' = log ∨ log' = pushEvent .restart log ∨ log' = zeros

/-- The event log after a message ([APP] 6.10): the Receive Event, then the
Entered Listen Only Mode or restart event when the message caused one, then
the Send Event. For a restart the normal response "occurs before the restart
is executed", so the Send Event may come before the restart. -/
def LogStep (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) : Prop :=
  let log1 := pushEvent (receiveEvent s) s.comm.eventLog
  ∃ snd, SendEventOk s s' out snd ∧
    ((∃ cl, Restarted s pdu out s' cl ∧
        (RestartLog cl (pushEvent snd log1) s'.comm.eventLog ∨
         ∃ l2, RestartLog cl log1 l2 ∧ s'.comm.eventLog = pushEvent snd l2)) ∨
     ((¬ ∃ cl, Restarted s pdu out s' cl) ∧ Entered s s' ∧
        s'.comm.eventLog = pushEvent snd (pushEvent .enteredListenOnly log1)) ∨
     ((¬ ∃ cl, Restarted s pdu out s' cl) ∧ ¬ Entered s s' ∧
        s'.comm.eventLog = pushEvent snd log1))

/-- Invariants of the communication state: 16-bit counters and register,
"The event bytes field contains 0-64 bytes" ([APP] 6.8.1, 6.9, 6.10). -/
structure CommState.WellFormed (c : CommState) : Prop where
  eventCounter : c.eventCounter < 65536
  diagnosticRegister : c.diagnosticRegister < 65536
  counters : ∀ k, c.counters k < 65536
  eventLog : c.eventLog.length ≤ 64

/-- The data and communication invariants hold at every server boundary
([APP] 4.3, 6.8-6.21). Occupied transactions cannot exceed the advertised
capacity ([TCP] 4.4.2.1-4.4.2.2). -/
def Server.WellFormed (s : Server) : Prop :=
  s.caps.WellFormed ∧ s.data.WellFormed ∧ s.comm.WellFormed ∧
  s.openTransactions ≤ s.caps.maxServerTransactions ∧
  -- The optional diagnostic bit actually represents the flag ([APP] 6.8.1).
  match s.caps.overrunFlagBit with
  | none => True
  | some i => s.comm.diagnosticRegister / 2 ^ i.val % 2 =
      (if s.comm.overrunFlag then 1 else 0)

/-- At power-up the counters are cleared and the ASCII delimiter defaults
to LF ([APP] 6.8.1 sub-functions 03 and 0A, 6.9). A new server has no
instantiated TCP transactions ([TCP] 4.4.2.1-4.4.2.2). Other initial device
properties remain subject to their ordinary invariants. -/
def ServerInitial (s : Server) : Prop :=
  s.WellFormed ∧ s.openTransactions = 0 ∧ s.comm.eventCounter = 0 ∧
  (∀ counter, s.comm.counters counter = 0) ∧ s.comm.asciiDelimiter = 0x0A

/-- No transaction is available: the other requests the server is serving
hold all `NumberMaxOfSeverTransaction` of them ([TCP] 4.4.2.1, figure 16
"[No Transaction available]"). -/
abbrev NoTransactionFree (s : Server) : Prop :=
  s.caps.maxServerTransactions ≤ s.openTransactions

/-- The server, for one request from its indication to its response. After
the MBAP check (so only for a PDU of 1-253 bytes) the server instantiates a
transaction ([TCP] figure 16). When none is free it answers 06 SERVER DEVICE
BUSY and does nothing else ([TCP] 4.4.2.2: "In case of no more transactions
available, the server builds a MODBUS exception response (Exception code 6 :
Server Busy)"). Otherwise the request holds a transaction for the length of
the step and releases it, and a gateway may answer 0A or 0B ([APP] 7) in
place of the regular path. The other 06 case, a long-duration program
command in progress, is in `ExecStep`. Every message updates the counters
and the event log. The capabilities, the transactions held by other
requests and the wrong-state function codes do not change. -/
def ServerStep (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  s'.caps = s.caps ∧ s'.openTransactions = s.openTransactions ∧
  s'.wrongStateFor = s.wrongStateFor ∧
  CounterStep s pdu out s' ∧ LogStep s pdu out s' ∧
  if s.comm.listenOnly = true then ListenOnlyStep s pdu s' out
  else if pdu ≠ [] ∧ pdu.length ≤ maxPduLength ∧ NoTransactionFree s then
    out = .exception .serverDeviceBusy ∧ NoAction s s'
  else
    (pdu ≠ [] ∧ pdu.length ≤ maxPduLength ∧ s.caps.isGateway = true ∧
       (out = .exception .gatewayPathUnavailable ∨
        out = .exception .gatewayTargetDeviceFailedToRespond) ∧ NoAction s s') ∨
    RegularStep s pdu s' out

/-- Another request's indication passed the MBAP check and instantiated a
transaction while a free one was left ([TCP] figure 16 "[Transaction
available]"); it holds it until its response. Nothing else changes. -/
def TransactionInstantiated (s s' : Server) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  s.openTransactions < s.caps.maxServerTransactions ∧
  s' = { s with openTransactions := s.openTransactions + 1 }

/-- A request served at the same time sent its response and released its
transaction. Nothing else changes. -/
def TransactionReleased (s s' : Server) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  0 < s.openTransactions ∧ s' = { s with openTransactions := s.openTransactions - 1 }

/-- What the device's own logic may change between requests: the values of
its data (inputs follow the process, and its program may write any item and
the Run Indicator Status of [APP] 6.13), the busy status as program commands
complete ([APP] 6.9), the device-defined diagnostic register ([APP]
6.8.1 sub-function 02), and the function codes it is in the wrong state for
([APP] 7 exception 01, for example as it becomes configured). The items that exist, the identification objects,
the conformity level, the capabilities, the mode, the event counter, the
Diagnostics counters, the event log, the delimiter and the overrun flag
change only with requests or serial-port observations. -/
def LocalStep (s s' : Server) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  s'.caps = s.caps ∧
  (∀ a, (s'.data.coils a).isSome = (s.data.coils a).isSome) ∧
  (∀ a, (s'.data.discreteInputs a).isSome = (s.data.discreteInputs a).isSome) ∧
  (∀ a, (s'.data.inputRegisters a).isSome = (s.data.inputRegisters a).isSome) ∧
  (∀ a, (s'.data.holdingRegisters a).isSome = (s.data.holdingRegisters a).isSome) ∧
  (∀ f r, (s'.data.fileRecords f r).isSome = (s.data.fileRecords f r).isSome) ∧
  s'.data.deviceObjects = s.data.deviceObjects ∧ s'.data.conformity = s.data.conformity ∧
  s'.data.objectOrder = s.data.objectOrder ∧
  s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.eventCounter = s.comm.eventCounter ∧
  s'.comm.counters = s.comm.counters ∧ s'.comm.eventLog = s.comm.eventLog ∧
  s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ s'.comm.overrunFlag = s.comm.overrunFlag ∧
  s'.openTransactions = s.openTransactions

/-- Facts observed by a serial port, supplied by its framing layer.
`addressed` means unicast to this device; broadcast is separate. CRC
errors are distinguished because counter 0C specifically counts CRC
errors, while the event log records communication errors generally
([APP] 6.8.1, 6.10, 7). `processingFinished` records whether handling of
the received message completed, without executing its requested action;
the documents do not define whether fault handling counts as processing. -/
structure SerialObservation where
  addressed : Bool
  broadcast : Bool
  crcError : Bool
  otherCommunicationError : Bool
  characterOverrun : Bool
  processingFinished : Bool
  deriving DecidableEq, Repr

/-- The diagnostic counters count detected messages, CRC errors,
processed addressed or broadcast messages, unanswered addressed
messages, and addressed messages lost to overrun ([APP] 6.8.1).
No exception response is sent for a communication fault ([APP] 7). -/
def SerialObservation.counterDelta (o : SerialObservation) : DiagCounter → Nat
  | .busMessage => 1
  | .busCommunicationError => if o.crcError then 1 else 0
  | .serverMessage => if o.processingFinished && (o.addressed || o.broadcast) then 1 else 0
  | .serverNoResponse => if o.addressed then 1 else 0
  | .busCharacterOverrun => if o.addressed && o.characterOverrun then 1 else 0
  | _ => 0

/-- A serial-port fault, or a message addressed to another device, does
not execute a request or return a response ([APP] 7). It still updates
the counters and Receive Event ([APP] 6.8.1, 6.10). A Send Event with no
exception flags is stored if message handling finished; such events also
describe processing that returned no response. The overrun flag and its
mapped diagnostic bit are set on overrun, with other diagnostic bits
unchanged. Device-defined changes to those bits use `LocalStep`.

This transition consumes observed facts, not serial bytes. Correctly
received addressed requests use `ServerStep`; successful broadcast
processing and the framing algorithms belong to the separate serial-line
specification. A broadcast is not also an addressed unicast. -/
def SerialObservationStep (s : Server) (o : SerialObservation) (s' : Server)
    (out : Outcome) : Prop :=
  let communicationError := o.crcError || o.otherCommunicationError
  let received := CommEvent.receive communicationError o.characterOverrun
    s.comm.listenOnly o.broadcast
  let log := pushEvent received s.comm.eventLog
  let register :=
    if o.characterOverrun then
      match s.caps.overrunFlagBit with
      | none => s.comm.diagnosticRegister
      | some bit => s.comm.diagnosticRegister ||| 2 ^ bit.val
    else s.comm.diagnosticRegister
  s.WellFormed ∧ s'.WellFormed ∧ out = .silent ∧
  ¬ (o.addressed = true ∧ o.broadcast = true) ∧
  (communicationError = true ∨ o.characterOverrun = true ∨
    (o.addressed = false ∧ o.broadcast = false)) ∧
  (o.processingFinished = true → o.addressed = true ∨ o.broadcast = true) ∧
  s'.caps = s.caps ∧ s'.data = s.data ∧ s'.wrongStateFor = s.wrongStateFor ∧
  s'.openTransactions = s.openTransactions ∧
  s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
  s'.comm.eventCounter = s.comm.eventCounter ∧
  s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
  s'.comm.overrunFlag = (s.comm.overrunFlag || o.characterOverrun) ∧
  s'.comm.diagnosticRegister = register ∧
  (∀ counter, Bump16 (s.comm.counters counter) (o.counterDelta counter)
    (s'.comm.counters counter)) ∧
  s'.comm.eventLog =
    (if o.processingFinished then
       pushEvent (.send false false false false false s.comm.listenOnly) log
     else log)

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

/-- An ADU representable without truncating its fields ([TCP] 3.1.3,
[APP] 4.1). The protocol identifier is checked separately. -/
def Adu.WellFormed (a : Adu) : Prop :=
  a.transactionId < 65536 ∧ a.protocolId < 65536 ∧
  1 ≤ a.pdu.length ∧ a.pdu.length ≤ maxPduLength

/-- The finite MBAP and PDU bounds are decidable ([TCP] 3.1.3, [APP] 4.1). -/
instance (a : Adu) : Decidable a.WellFormed := by
  unfold Adu.WellFormed
  infer_instance

/-- The encoder emits exactly the big-endian MBAP header and PDU, with
the derived length and no truncated fields ([TCP] 3.1.3). -/
def EncodesAdu (a : Adu) (wire : Bytes) : Prop :=
  a.WellFormed ∧ wire = encodeAdu a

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
Identifier. The exception function code sets the request byte's most
significant bit ([APP] 4.1, 7), including for an invalid request code. -/
def exceptionFcByte (fcb : Byte) : Byte :=
  if fcb.toNat < 0x80 then fcb + 0x80 else fcb

/-- The response echoes the request's transaction and unit identifiers,
uses protocol zero, and carries the normal or exception PDU
([TCP] 4.4.2.5, [APP] 4.1). -/
def ResponseAdu (req : Adu) (out : Outcome) (rsp : Option Adu) : Prop :=
  req.WellFormed ∧
  match out with
  | .silent => rsp = none
  | .exception c =>
      ∃ fcb rest, req.pdu = fcb :: rest ∧
        rsp = some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId,
                     pdu := [exceptionFcByte fcb, c.toByte] }
  | .normal r =>
      ∃ q b, decodeRequest req.pdu = .ok q ∧ EncodesResponse q (.normal r) b ∧
        rsp = some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId,
                     pdu := b }

/-- The server over TCP. "The Protocol Identifier field has to be checked :
If it is different from MODBUS protocol type, the indication is simply
discarded" ([TCP] 4.4.2.2). A gateway discards the non-significant Unit
Identifier 0xFF instead of routing it to a serial device ([TCP] 4.4.1.2). -/
def ServerAduStep (s : Server) (req : Adu) (s' : Server) (rsp : Option Adu) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  if ¬ req.WellFormed ∨ req.protocolId ≠ 0 ∨
      (s.caps.isGateway = true ∧ req.unitId = 0xFF) then rsp = none ∧ s' = s
  else ∃ out, ServerStep s req.pdu s' out ∧ ResponseAdu req out rsp

/-- The server on what `decodeFrame` finds at the head of its receive
stream. [TCP] figure 16: "Parse the MBAP header -> [Error on MBAP] -> MB
Indication discarded": an MBAP Length outside 2-254 gets no response, no
transaction is instantiated, and the server is unchanged. A whole ADU goes
to `ServerAduStep`; an incomplete one waits for more bytes. -/
def ServerFrameStep (s : Server) (f : Frame) (s' : Server) (rsp : Option Adu) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  match f with
  | .error _ => rsp = none ∧ s' = s
  | .needMore => rsp = none ∧ s' = s
  | .adu a _ => ServerAduStep s a s' rsp

/-- "The MODBUS slave device addresses on serial line are assigned from 1 to
247 (decimal). Address 0 is used as broadcast address" ([TCP] 4.4.1.2). -/
def SerialSlaveAddress (u : Nat) : Prop := 1 ≤ u ∧ u ≤ 247

/-- A server directly on TCP/IP: "The value 0xFF has to be used ... Remark :
The value 0 is also accepted to communicate directly to a MODBUS/TCP device"
([TCP] 4.4.1.2). -/
def DirectUnitId (u : Byte) : Prop := u = 0xFF ∨ u = 0x00

/-- The server a client addresses: one directly on TCP/IP, or the serial
line slave with address `slave` behind a bridge or gateway ([TCP] 4.4.1.2). -/
inductive UnitTarget where
  | direct
  | gateway (slave : Nat)
  deriving DecidableEq, Repr

/-- The Unit Identifier for a target: 0xFF (or 0) for a direct server; the
"MODBUS slave address of the remote device", 1-247, or the broadcast
address 0, behind a gateway ([TCP] 4.4.1.2). -/
def UnitIdOk : UnitTarget → Byte → Prop
  | .direct, u => DirectUnitId u
  | .gateway sl, u => (SerialSlaveAddress sl ∨ sl = 0) ∧ u.toNat = sl

/-- A transaction the client has sent and not yet confirmed: "The
instantiation of a MODBUS transaction that enables the Client to memorize
all required information in order to bind later the response to the request
and to send the confirmation to the user application" ([TCP] 4.4.1.2). It
holds the Transaction Identifier, the request, its target and the number of
retries sent so far (figure 11). -/
structure Txn where
  tid : Nat
  req : Request
  target : UnitTarget
  retries : Nat
  /-- User operation owning a segmented identification stream. Independent
  operations may read the same device concurrently ([TCP] 4.4.1.2). -/
  operation : Nat := 0
  deriving DecidableEq, Repr

/-- The client's outstanding requests on one connection: "at a time, on a TCP
connection, this identifier must be unique"; the number outstanding is at
most "NumberMaxOfClientTransaction", which "can take a value from 1 to 16"
([TCP] 4.4.1.2, 4.2.1 rule 4). -/
def ClientPendingOk (pending : List Txn) (maxTransactions : Nat) : Prop :=
  (pending.map Txn.tid).Nodup ∧ 1 ≤ maxTransactions ∧ maxTransactions ≤ 16 ∧
  pending.length ≤ maxTransactions ∧
  ∀ t ∈ pending, t.tid < 65536 ∧ EncodesRequest t.req (encodeRequest t.req)

/-- What a client sends for `req` to `target`, with `pending` the
transactions outstanding on the connection: the bytes `encodeAdu a`, whose
Length is "a byte count of the following fields, including the Unit
Identifier and data fields", with Protocol Identifier "0 = MODBUS protocol"
(both "Initialized by the client", [TCP] 3.1.3), a PDU that encodes `req`, a
16-bit Transaction Identifier that is unique among the pending ones ("at a
time, on a TCP connection, this identifier must be unique"), and the Unit
Identifier for the target ([TCP] 4.4.1.2). The new transaction is then
pending, within NumberMaxOfClientTransaction ([TCP] 4.2.1). -/
def ClientSend (pending : List Txn) (maxTransactions : Nat) (target : UnitTarget)
    (req : Request) (a : Adu) (previous : Option DevIdResponse := none)
    (operation : Nat := 0) : Prop :=
  a.protocolId = 0 ∧ a.transactionId < 65536 ∧
  a.transactionId ∉ pending.map Txn.tid ∧
  EncodesRequest req a.pdu ∧ UnitIdOk target a.unitId ∧
  ClientPendingOk (⟨a.transactionId, req, target, 0, operation⟩ :: pending) maxTransactions ∧
  match req with
  | .readDeviceIdentification code obj =>
      DevIdContinuation previous code obj ∧
      (code ≠ .specific → ∀ t ∈ pending, t.operation = operation → t.target = target →
        ∀ other, t.req ≠ .readDeviceIdentification code other)
  | _ => True

inductive ClientReceive where
  /-- "If the Transaction Identifier doesn't refer to any MODBUS pending
  transaction, the response must be discarded." -/
  | discard
  /-- A response to the pending transaction `t`: "the response must be
  parsed in order to send a MODBUS Confirmation to the User Application
  (positive or negative confirmation)". -/
  | confirmation (t : Txn) (c : Confirmation)
  deriving DecidableEq, Repr

/-- The client on receiving a response ADU ([TCP] 4.4.1.3). "After the
verification of the Protocol Identifier that must be 0x0000": any other
value is a response of incorrect format, a negative confirmation. The Unit
Identifier from a directly connected server "is not significant ... and must
be discarded", so it plays no part. -/
def clientReceive (pending : List Txn) (a : Adu) : ClientReceive :=
  match pending.find? (fun t => t.tid = a.transactionId) with
  | none => .discard
  | some t =>
      if a.protocolId ≠ 0 then .confirmation t (.negative .badProtocolId)
      else if ¬ a.WellFormed then .confirmation t (.negative .lengthMismatch)
      else match t.target with
        | .direct => .confirmation t (confirm t.req a.pdu)
        | .gateway slave =>
            if a.unitId.toNat ≠ slave then .confirmation t (.negative .badUnitId)
            else .confirmation t (confirm t.req a.pdu)

/-- Progress of one user operation's identification stream. The response
supplies the next request's identifier; accumulated identifiers prevent
repeating objects or finishing before mandatory objects have arrived
([APP] 6.21). -/
structure DeviceIdStream where
  operation : Nat
  target : UnitTarget
  previous : DevIdResponse
  receivedIds : List Nat
  deriving DecidableEq, Repr

/-- The client on one connection ([TCP] 4.4.1, figure 11). The parameters
NumberMaxOfClientTransaction ([TCP] 4.2.1) and the "Retries number" of
figure 11 are the client's own; `connected` is whether its TCP connection
to the server is open. -/
structure Client where
  maxTransactions : Nat
  maxRetries : Nat
  pending : List Txn
  connected : Bool
  /-- Separate user operations retain separate progress, including when
  they query the same device with the same access code. -/
  deviceIdStreams : List DeviceIdStream := []
  deriving DecidableEq, Repr

/-- The retained continuation belongs to this target and access code;
unrelated responses cannot authorize a continuation ([APP] 6.21). -/
def Client.deviceIdStream (c : Client) (operation : Nat) (target : UnitTarget)
    (req : Request) : Option DeviceIdStream :=
  match req with
  | .readDeviceIdentification code _ =>
      c.deviceIdStreams.find? fun p =>
        p.operation = operation && p.target = target && p.previous.code = code
  | _ => none

/-- The preceding response of this logical stream supplies its next
object identifier ([APP] 6.21). -/
def Client.previousDeviceId (c : Client) (operation : Nat) (target : UnitTarget)
    (req : Request) : Option DevIdResponse :=
  (c.deviceIdStream operation target req).map DeviceIdStream.previous

/-- An unknown requested object causes the server to restart at zero
([APP] 6.21); such a response starts a new accumulation. Otherwise the
objects continue the same operation's previous pages. -/
def Client.deviceIdReceived (c : Client) (t : Txn) (r : DevIdResponse) : List Nat :=
  let previous :=
    if r.objects.head?.map Prod.fst = some 0 then []
    else ((c.deviceIdStream t.operation t.target t.req).map DeviceIdStream.receivedIds).getD []
  previous ++ r.objects.map Prod.fst

/-- Parse a response in its stream context as well as its transaction
context. A complete stream includes every mandatory basic object; its
continuation names an object not already returned ([APP] 6.21). -/
def Client.receive (c : Client) (a : Adu) : ClientReceive :=
  match clientReceive c.pending a with
  | .confirmation t (.positive (.normal (.readDeviceIdentification r))) =>
      let ids := c.deviceIdReceived t r
      if r.code ≠ .specific ∧
          ¬ (ids.Nodup ∧
             (if r.moreFollows then r.nextObjectId ∉ ids
              else [0, 1, 2].all (fun i => i ∈ ids))) then
        .confirmation t (.negative .badDeviceIdStream)
      else .confirmation t (.positive (.normal (.readDeviceIdentification r)))
  | result => result

/-- Only a successful stream response changes the continuation. Completion
removes it, so the next stream begins at object zero ([APP] 6.21). -/
def Client.rememberDeviceId (c : Client) (t : Txn) (r : Response) :
    List DeviceIdStream :=
  match r with
  | .normal (.readDeviceIdentification dr) =>
      if dr.code = .specific then c.deviceIdStreams
      else
        let rest := c.deviceIdStreams.filter fun p =>
          !(p.operation = t.operation && p.target = t.target && p.previous.code = dr.code)
        if dr.moreFollows then
          ⟨t.operation, t.target, dr, c.deviceIdReceived t dr⟩ :: rest
        else rest
  | _ => c.deviceIdStreams

/-- Client state respects its transaction bounds and retains only one
incomplete stream per target and access code ([TCP] 4.4.1.2, [APP] 6.21). -/
def Client.WellFormed (c : Client) : Prop :=
  ClientPendingOk c.pending c.maxTransactions ∧
  (c.deviceIdStreams.map fun p => (p.operation, p.target, p.previous.code)).Nodup ∧
  ∀ p ∈ c.deviceIdStreams, p.previous.code ≠ .specific ∧ p.previous.moreFollows = true ∧
    p.receivedIds.Nodup ∧ 0 ∈ p.receivedIds ∧ p.previous.nextObjectId ∉ p.receivedIds

/-- A new client has no transactions or fabricated stream history. Later
history is populated only by validated responses in `ClientStep`
([TCP] 4.4.1.2, [APP] 6.21). -/
def ClientInitial (c : Client) : Prop :=
  c.WellFormed ∧ c.pending = [] ∧ c.deviceIdStreams = [] ∧ c.connected = false

/-- "A MODBUS client can receive three events" ([TCP] 4.4.1.1), the error
the TCP management gives back on a send, and the server's close request
([TCP] 4.2.1 rule 2). -/
inductive ClientEvent where
  /-- "A new demand from the user application to send a request". -/
  | demand (target : UnitTarget) (req : Request) (operation : Nat := 0)
  /-- "A response from the TCP management": a response ADU. -/
  | response (a : Adu)
  /-- "The expiration of a Time out due to a non-response" for the
  transaction `tid` (figure 11 "Waiting_response_timer_expires"). -/
  | timerExpired (tid : Nat)
  /-- "The lower layer ( TCP management module) can give back an error due
  to a TCP connection error, or some other errors" (figure 11 "[Send Not
  OK]") for the transaction `tid`. -/
  | sendFailed (tid : Nat)
  /-- The server closes the connection ([TCP] 4.2.1 rule 2). -/
  | closeRequest
  deriving DecidableEq, Repr

/-- Why a transaction is confirmed negatively. -/
inductive NegativeReason where
  /-- Figure 12: "[No Transaction available]" leads to "Send a negative
  confirmation to the user application". -/
  | noTransactionAvailable
  /-- Figure 11: "[Send Not OK]". -/
  | sendError
  /-- Figure 11: the response timer expired and "[Retries number reached]". -/
  | timeout
  /-- [TCP] 4.4.1.3: "non expected function code" or "the format of the
  response is incorrect". -/
  | badResponse (e : ResponseError)
  deriving DecidableEq, Repr

inductive ClientAction where
  /-- Send the request ADU `encodeAdu a` to the TCP management. -/
  | send (a : Adu)
  /-- A positive confirmation of transaction `tid` to the user application:
  a normal or an exception response ([TCP] 4.4.1.3). -/
  | positive (tid : Nat) (r : Response)
  /-- A negative confirmation of `req` to the user application, with the
  transaction it had, if one was instantiated. -/
  | negative (req : Request) (tid : Option Nat) (why : NegativeReason)
  /-- Close the TCP connection. -/
  | closeConnection
  deriving DecidableEq, Repr

/-- The transactions other than `t`. -/
def Client.without (c : Client) (t : Txn) : List Txn := c.pending.filter (fun u => u.tid ≠ t.tid)

/-- The transaction ends with a negative confirmation and is no longer
pending, so a later response with its Transaction Identifier is discarded
([TCP] 4.4.1.3). -/
def GiveUp (c : Client) (t : Txn) (why : NegativeReason) (c' : Client)
    (acts : List ClientAction) : Prop :=
  c'.pending = c.without t ∧ c'.connected = c.connected ∧
  acts = [.negative t.req (some t.tid) why]

/-- Figure 11: "[Retries number not reached]" leads to "Send MODBUS request"
again. The retry is an ADU a client may send for the same request and
target; whether it keeps the Transaction Identifier is not said, so any one
unique among the other pending transactions is allowed. The connection is
reopened if it was closed ("The connection can be reopened when required",
[TCP] 4.2.1 rule 2). -/
def Retry (c : Client) (t : Txn) (c' : Client) (acts : List ClientAction) : Prop :=
  t.retries < c.maxRetries ∧
  ∃ a, ClientSend (c.without t) c.maxTransactions t.target t.req a
      (c.previousDeviceId t.operation t.target t.req) t.operation ∧
    c'.pending = ⟨a.transactionId, t.req, t.target, t.retries + 1, t.operation⟩ :: c.without t ∧
    c'.connected = true ∧ acts = [.send a]

/-- The client's steps ([TCP] 4.4.1, figures 11 and 12, 4.2.1 rule 2). Its
parameters never change.
* A demand: if a transaction is available (fewer than
  NumberMaxOfClientTransaction pending), the request is sent and becomes
  pending, reopening the connection if needed; otherwise the user
  application gets a negative confirmation and nothing is sent.
* A response: discarded when its Transaction Identifier is not pending;
  otherwise a positive confirmation ends the transaction, and a negative one
  ends it or, below the retry limit, leads to a retry (see the header).
* Timer expiry: a retry below the retry limit, a negative confirmation at
  it.
* A send error: a negative confirmation.
* A close request from the server: "the MODBUS client must be capable of
  accepting a close request from the server and closing the connection"
  ([TCP] 4.2.1 rule 2). The pending transactions stay; their timers decide
  them. -/
def ClientStep (c : Client) (ev : ClientEvent) (c' : Client) (acts : List ClientAction) : Prop :=
  c.WellFormed ∧ c'.WellFormed ∧
  c'.maxTransactions = c.maxTransactions ∧ c'.maxRetries = c.maxRetries ∧
  c'.deviceIdStreams = (match ev with
    | .response a => match c.receive a with
      | .confirmation t (.positive r) => c.rememberDeviceId t r
      | _ => c.deviceIdStreams
    | _ => c.deviceIdStreams) ∧
  let same := c'.pending = c.pending ∧ c'.connected = c.connected
  match ev with
  | .demand target req operation =>
      (c.pending.length < c.maxTransactions ∧
         ∃ a, ClientSend c.pending c.maxTransactions target req a
             (c.previousDeviceId operation target req) operation ∧
           c'.pending = ⟨a.transactionId, req, target, 0, operation⟩ :: c.pending ∧
           c'.connected = true ∧ acts = [.send a]) ∨
      (c.maxTransactions ≤ c.pending.length ∧ same ∧
         acts = [.negative req none .noTransactionAvailable])
  | .response a =>
      match c.receive a with
      | .discard => same ∧ acts = []
      | .confirmation t (.positive r) =>
          c'.pending = c.without t ∧ c'.connected = c.connected ∧ acts = [.positive t.tid r]
      | .confirmation t (.negative e) => GiveUp c t (.badResponse e) c' acts ∨ Retry c t c' acts
  | .timerExpired tid =>
      match c.pending.find? (fun t => t.tid = tid) with
      | none => same ∧ acts = []
      | some t => Retry c t c' acts ∨ (c.maxRetries ≤ t.retries ∧ GiveUp c t .timeout c' acts)
  | .sendFailed tid =>
      match c.pending.find? (fun t => t.tid = tid) with
      | none => same ∧ acts = []
      | some t => GiveUp c t .sendError c' acts
  | .closeRequest => c'.pending = c.pending ∧ c'.connected = false ∧ acts = [.closeConnection]

/-- The role an entity has on one TCP connection. -/
inductive FlowRole where
  | client
  | server
  deriving DecidableEq, Repr

inductive AduKind where
  | request
  | response
  deriving DecidableEq, Repr

/-- [TCP] 4.2.1 rule 5: "In case of a bi-directional communication between
two remote MODBUS entities ( each of them is client and server), it is
necessary to open separate connections for the client data flow and for the
server data flow." Each connection of an entity has one role. On a
connection where it is the client it sends only requests and handles what it
receives as responses (`ClientStep`); where it is the server it sends only
responses and handles what it receives as indications (`ServerFrameStep`). -/
def FlowAllows : FlowRole → (sent : Bool) → AduKind → Prop
  | .client, true, k => k = .request
  | .client, false, k => k = .response
  | .server, true, k => k = .response
  | .server, false, k => k = .request

/-- An entity's connections, each with its one role, and the ADUs it sends
(`true`) and receives (`false`) on them. -/
def SeparateFlows {Conn : Type} (roles : List (Conn × FlowRole))
    (traffic : List (Conn × Bool × AduKind)) : Prop :=
  (roles.map Prod.fst).Nodup ∧
  ∀ conn sent k, (conn, sent, k) ∈ traffic →
    ∃ r, (conn, r) ∈ roles ∧ FlowAllows r sent k

/-- Offsets at which the pieces of a list of byte strings start and end. -/
def boundaries (xs : List Bytes) : List Nat := xs.scanl (fun acc x => acc + x.length) 0

/-- "A TCP frame must transport only one MODBUS ADU" ([TCP] 4.2.1 rule 6): the
segments a sender emits carry a sequence of whole ADUs, and every ADU
boundary is a segment boundary. -/
def OneAduPerSegment (segments : List Bytes) : Prop :=
  ∃ adus : List Adu, (∀ a ∈ adus, a.WellFormed) ∧
    segments.flatten = (adus.map encodeAdu).flatten ∧
    ∀ b ∈ boundaries (adus.map encodeAdu), b ∈ boundaries segments

/-! ## TCP connection and configuration obligations ([TCP] 4.1-4.3) -/

/-- Port 502 remains available even when an application selects another
port; it is the default listening port ([TCP] 4.1, 4.2.1.2). -/
def ListeningPortsOk (selectedPort : Nat) (ports : List Nat) : Prop :=
  selectedPort ∈ ports ∧ 502 ∈ ports ∧ ∀ p ∈ ports, 1 ≤ p ∧ p < 65536

/-- The default Modbus server port ([TCP] 3.1.3, 4.1). -/
def defaultServerPort : Nat := 502

/-- A connection's endpoints, role and pool-management facts. `openedAt`
orders connections by establishment time; `unused` means no communication
currently needs the connection ([TCP] 4.2.1). -/
structure TcpConnection where
  id : Nat
  peer : UInt32
  localPort : Nat
  remotePort : Nat
  role : FlowRole
  openedAt : Nat
  unused : Bool
  deriving DecidableEq, Repr

/-- Client source ports are above 1024 and distinct for each client
connection; server connections use a listening port ([TCP] 4.2.1.2).
Application-specific remote ports are allowed by [TCP] 4.1. -/
def TcpConnectionsOk (ports : List Nat) (connections : List TcpConnection) : Prop :=
  ListeningPortsOk defaultServerPort ports ∧
  (connections.map TcpConnection.id).Nodup ∧
  ((connections.filter fun c => c.role = .client).map TcpConnection.localPort).Nodup ∧
  ∀ c ∈ connections, c.localPort < 65536 ∧ 1 ≤ c.remotePort ∧ c.remotePort < 65536 ∧
    match c.role with
    | .client => 1024 < c.localPort
    | .server => c.localPort ∈ ports

/-- In security mode an unconfigured peer is forbidden, as is an explicit
denial; disabling this optional mode permits connections ([TCP] 4.2.3).
The policy is fixed configuration, not a choice made for each request. -/
def ConnectionAuthorized (securityMode : Bool) (policy : UInt32 → Option Bool)
    (peer : UInt32) : Prop :=
  securityMode = false ∨ policy peer = some true

/-- Access control is a decision from the configured mode and peer entry
([TCP] 4.2.3). -/
instance (mode : Bool) (policy : UInt32 → Option Bool) (peer : UInt32) :
    Decidable (ConnectionAuthorized mode policy peer) := by
  unfold ConnectionAuthorized
  infer_instance

/-- The two automatic-management pools and the configured per-peer limit
for marked devices ([TCP] 4.2.1.1). Priority connections are never closed
on local initiative; remote close requests remain valid. -/
structure ConnectionPolicy where
  securityMode : Bool
  permission : UInt32 → Option Bool
  marked : UInt32 → Bool
  priorityCapacity : Nat
  ordinaryCapacity : Nat
  priorityPeerLimit : UInt32 → Nat
  /-- Each reserved slot is assigned a peer address ([TCP] 4.2.1.1). -/
  prioritySlots : List UInt32
  clientCapacity : Nat

/-- Reserved quotas fit in the priority pool, so another marked peer
cannot exhaust a peer's reservation ([TCP] 4.2.1.1). -/
def ConnectionPolicy.WellFormed (p : ConnectionPolicy) : Prop :=
  p.prioritySlots.length ≤ p.priorityCapacity ∧
  ∀ peer, (p.marked peer = true ↔ peer ∈ p.prioritySlots) ∧
    p.priorityPeerLimit peer = p.prioritySlots.count peer

/-- Count only server connections belonging to the selected pool
([TCP] 4.2.1.1). Client connections have separate resource limits. -/
def poolConnections (p : ConnectionPolicy) (priority : Bool)
    (cs : List TcpConnection) : List TcpConnection :=
  cs.filter fun c => c.role = .server && p.marked c.peer = priority

/-- Both pool limits and every configured marked-peer limit hold
([TCP] 4.2.1.1). -/
def PoolsOk (p : ConnectionPolicy) (cs : List TcpConnection) : Prop :=
  p.WellFormed ∧
  (cs.filter fun c => c.role = .client).length ≤ p.clientCapacity ∧
  (poolConnections p true cs).length ≤ p.priorityCapacity ∧
  (poolConnections p false cs).length ≤ p.ordinaryCapacity ∧
  ∀ peer, p.marked peer = true →
    ((poolConnections p true cs).filter fun c => c.peer = peer).length ≤ p.priorityPeerLimit peer

/-- Only an unmarked connection can be closed locally. Remote termination
must be accepted for either pool ([TCP] 4.2.1.1 and rule 2). -/
def ConnectionClose (p : ConnectionPolicy) (remoteInitiated : Bool)
    (cs : List TcpConnection) (victim : TcpConnection) (cs' : List TcpConnection) : Prop :=
  PoolsOk p cs ∧ PoolsOk p cs' ∧ (cs.map TcpConnection.id).Nodup ∧
  victim ∈ cs ∧ (remoteInitiated = true ∨ victim.role = .client ∨
    p.marked victim.peer = false) ∧
  cs' = cs.filter (fun c => c.id ≠ victim.id)

/-- New server connections obey access control and pool limits. An
authorized marked peer is admitted when its configured quota has room.
An unmarked peer displaces the oldest ordinary connection when that pool
is full ([TCP] 4.2.1.1). Zero capacity or a full marked quota refuses the
new connection; no priority connection is evicted. -/
def AcceptConnection (p : ConnectionPolicy) (ports : List Nat)
    (cs : List TcpConnection) (incoming : TcpConnection)
    (cs' : List TcpConnection) (accepted : Bool) : Prop :=
  TcpConnectionsOk ports cs ∧ PoolsOk p cs ∧
  TcpConnectionsOk ports cs' ∧ PoolsOk p cs' ∧
  incoming.role = .server ∧ incoming.localPort ∈ ports ∧
  1 ≤ incoming.remotePort ∧ incoming.remotePort < 65536 ∧
  incoming.id ∉ cs.map TcpConnection.id ∧
  (∀ c ∈ cs, c.openedAt ≤ incoming.openedAt) ∧
  if ¬ ConnectionAuthorized p.securityMode p.permission incoming.peer then
    accepted = false ∧ cs' = cs
  else if p.marked incoming.peer then
    if (poolConnections p true cs).length < p.priorityCapacity ∧
       ((poolConnections p true cs).filter fun c => c.peer = incoming.peer).length <
         p.priorityPeerLimit incoming.peer then
      accepted = true ∧ cs' = cs ++ [incoming]
    else accepted = false ∧ cs' = cs
  else if (poolConnections p false cs).length < p.ordinaryCapacity then
    accepted = true ∧ cs' = cs ++ [incoming]
  else if p.ordinaryCapacity = 0 then accepted = false ∧ cs' = cs
  else accepted = true ∧ ∃ oldest ∈ poolConnections p false cs,
    (∀ c ∈ poolConnections p false cs, oldest.openedAt ≤ c.openedAt) ∧
    cs' = (cs.filter fun c => c.id ≠ oldest.id) ++ [incoming]

/-- Automatic client connection establishment enforces its resource limit.
At capacity it may refuse or reclaim an unused client connection; closing
the oldest unused connection is recommended, not the only policy
([TCP] 4.2.1.1). `established` is the transport's success or failure
result (figure 7). Active communication is preserved under 4.2.1.2. -/
def OpenClientConnection (p : ConnectionPolicy) (ports : List Nat)
    (cs : List TcpConnection) (incoming : TcpConnection)
    (cs' : List TcpConnection) (opened : Bool) (established : Bool := true) : Prop :=
  TcpConnectionsOk ports cs ∧ PoolsOk p cs ∧
  TcpConnectionsOk ports cs' ∧ PoolsOk p cs' ∧
  incoming.role = .client ∧ 1024 < incoming.localPort ∧ incoming.localPort < 65536 ∧
  1 ≤ incoming.remotePort ∧ incoming.remotePort < 65536 ∧
  incoming.id ∉ cs.map TcpConnection.id ∧
  (∀ c ∈ cs, c.openedAt ≤ incoming.openedAt) ∧
  let clients := cs.filter fun c => c.role = .client
  let idle := clients.filter TcpConnection.unused
  if established = false then opened = false ∧ cs' = cs
  else if clients.length < p.clientCapacity then opened = true ∧ cs' = cs ++ [incoming]
  else (opened = false ∧ cs' = cs) ∨
    (opened = true ∧ ∃ unused ∈ idle,
      cs' = (cs.filter fun c => c.id ≠ unused.id) ++ [incoming])

/-- The recommended oldest-unused client reclamation policy
([TCP] 4.2.1.1, figure 7); it is not a mandatory part of admission. -/
def OldestUnusedClient (cs : List TcpConnection) (victim : TcpConnection) : Prop :=
  victim ∈ cs ∧ victim.role = .client ∧ victim.unused = true ∧
  ∀ c ∈ cs, c.role = .client → c.unused = true → victim.openedAt ≤ c.openedAt

/-- When communications finish, the client initiates closing; while they
continue, its connection remains open unless the remote closes it
or the transport reports an error ([TCP] 4.2.1.2, rule 2 and 4.2.2). -/
def ClientConnectionLifetime (communicationsFinished remoteClosed locallyClosed : Bool)
    (transportError : Bool := false) : Prop :=
  (communicationsFinished = true → locallyClosed = true) ∧
  (remoteClosed = true → locallyClosed = true) ∧
  (communicationsFinished = false → remoteClosed = false → transportError = false →
    locallyClosed = false)

/-- IPv4 endpoint configuration required by [TCP] 4.3.3.1. The subnet mask
retains the address class's network bits. A configured gateway is on the
same subnet; no-gateway configurations use loopback or the local address,
never zero. The remaining subnet bits are not prescribed by this source. -/
def IpConfigurationOk (localAddress mask : UInt32)
    (gateway : UInt32) : Prop :=
  let first := localAddress.toNat / 2 ^ 24
  let classMask : UInt32 :=
    if first < 128 then 0xFF000000 else if first < 192 then 0xFFFF0000 else 0xFFFFFF00
  first < 224 ∧ (mask &&& classMask) = classMask ∧ gateway ≠ 0 ∧
  (gateway = 0x7F000001 ∨ (gateway &&& mask) = (localAddress &&& mask))

/-- Socket high-water marks stay below internal driver resources so the
TCP window closes before those resources are exhausted ([TCP] 4.3.2).
The standard gives no fixed sizes. -/
def SocketBuffersOk (receiveBuffer sendBuffer driverResources : Nat) : Prop :=
  0 < receiveBuffer ∧ 0 < sendBuffer ∧
  receiveBuffer < driverResources ∧ sendBuffer < driverResources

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
-- Public codes awaiting assignment are not user-defined functions.
example : decodeRequest [0x13] = .error .unassignedFunctionCode := by rfl
-- [APP] 6.8.2: Return Query Data A5 37
example : decodeRequest [0x08, 0x00, 0x00, 0xA5, 0x37] =
    .ok (.diagnostics (.returnQueryData [0xA5, 0x37])) := by rfl
example : decodeRequest [0x08, 0x00, 0x13, 0x00, 0x00] = .error .reservedSubfunction := by rfl
-- [APP] 6.8: query data occupies a whole number of two-byte fields
example : decodeRequest [0x08, 0x00, 0x00, 0xA5] =
    .error (.illegalDiagnosticData .returnQueryData) := by rfl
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
-- [APP] 6.21: a basic (01) stream response may not carry an extended object
example : decodeResponse (.readDeviceIdentification .basic 0)
    [0x2B, 0x0E, 0x01, 0x83, 0x00, 0x00, 0x01, 0x80, 0x01, 0x41] =
    .error .objectAboveLevel := by rfl
-- [APP] 6.21: individual access from a "stream access only" device
example : decodeResponse (.readDeviceIdentification .specific 0)
    [0x2B, 0x0E, 0x04, 0x01, 0x00, 0x00, 0x01, 0x00, 0x01, 0x41] =
    .error .badIndividualAccess := by rfl
-- [APP] 6.21: object id 0x07 is reserved
example : decodeResponse (.readDeviceIdentification .regular 7)
    [0x2B, 0x0E, 0x02, 0x02, 0x00, 0x00, 0x01, 0x07, 0x01, 0x41] =
    .error .reservedObjectId := by rfl
example : decodeRequest [0x2B, 0x0E, 0x05, 0x00] = .error .illegalReadDevIdCode := by rfl
example : decodeRequest [0x2B, 0x0E, 0x01] = .error .devIdLengthMismatch := by rfl
-- [TCP] 4.4.2.2: function code 0 is answered 80 01
example : exceptionFcByte 0x00 = 0x80 := by rfl
example : exceptionFcByte 0x03 = 0x83 := by rfl
-- [TCP] figure 16: an MBAP Length of 1 is an MBAP error
example : decodeFrame [0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0xFF] = .error (.lengthTooSmall 1) := by
  rfl
-- [APP] 7: exception response to a read coils request
example : decodeResponse (.readCoils 0x04A1 1) [0x81, 0x02] = .ok (.exception 0x81 0x02) := by rfl
-- Exception PDUs use the codes defined by the protocol.
example : decodeResponse (.readCoils 0 1) [0x81, 0x00] = .error .badExceptionCode := by rfl
example : decodeResponse (.readCoils 0 1) [0x81, 0x08] = .error .badExceptionCode := by rfl
-- Report Server ID includes the Server ID before the Run Indicator Status.
example : decodeResponse .reportServerId [0x11, 0x01, 0x00] = .error .noRunIndicator := by rfl
-- An individual extended object cannot claim basic conformity.
example : decodeResponse (.readDeviceIdentification .specific 0x80)
    [0x2B, 0x0E, 0x04, 0x81, 0x00, 0x00, 0x01, 0x80, 0x01, 0x41] =
    .error .objectAboveLevel := by rfl
-- A complete stream starting at zero includes all mandatory basic objects.
example : decodeResponse (.readDeviceIdentification .basic 0)
    [0x2B, 0x0E, 0x01, 0x01, 0x00, 0x00, 0x01, 0x00, 0x01, 0x41] =
    .error .badDeviceIdStream := by rfl
-- Object identifiers need not be in increasing numeric order.
example : decodeResponse (.readDeviceIdentification .basic 0)
    [0x2B, 0x0E, 0x01, 0x01, 0x00, 0x00, 0x03, 0x00, 0x00, 0x02, 0x00, 0x01, 0x00] =
    .ok (.normal (.readDeviceIdentification
      { code := .basic, conformity := 1, moreFollows := false, nextObjectId := 0,
        objects := [(0, []), (2, []), (1, [])] })) := by rfl
-- [TCP] 4.4.1.2 example header: transaction 0x1501, length 6, unit 0xFF
example : decodeFrame [0x15, 0x01, 0x00, 0x00, 0x00, 0x06, 0xFF, 0x03, 0x00, 0x04, 0x00, 0x01] =
    .adu { transactionId := 0x1501, protocolId := 0, unitId := 0xFF,
           pdu := [0x03, 0x00, 0x04, 0x00, 0x01] } [] := by rfl

-- [TCP] 4.4.1.3: gateway replies identify the requested serial device.
example : clientReceive [⟨1, .readCoils 0 1, .gateway 7, 0, 0⟩]
    { transactionId := 1, protocolId := 0, unitId := 8, pdu := [1, 1, 1] } =
    .confirmation ⟨1, .readCoils 0 1, .gateway 7, 0, 0⟩ (.negative .badUnitId) := by rfl
-- A directly connected server's Unit Identifier is discarded.
example : clientReceive [⟨1, .readCoils 0 1, .direct, 0, 0⟩]
    { transactionId := 1, protocolId := 0, unitId := 8, pdu := [1, 1, 1] } =
    .confirmation ⟨1, .readCoils 0 1, .direct, 0, 0⟩
      (.positive (.normal (.readCoils [true]))) := by rfl
-- [APP] 6.1: a zero-quantity request cannot authorize a response.
example : decodeResponse (.readCoils 0 0) [1, 0] = .error .invalidRequest := by rfl
-- [APP] 6.14: a response data field larger than 0xF5 cannot be requested.
example : decodeRequest [0x14, 7, 6, 0, 1, 0, 0, 0, 122] =
    .error .responseTooLong := by rfl
-- [APP] 4.4 and 6.14: fixed address bounds do not depend on a server map.
example : decodeRequest [1, 0xFF, 0xFF, 0, 2] = .error .addressOutOfRange := by rfl
example : decodeRequest [0x14, 7, 5, 0, 1, 0, 0, 0, 1] =
    .error .addressOutOfRange := by rfl
-- [APP] 4.1: setting the exception bit preserves an already-set bit.
example : exceptionFcByte 0x83 = 0x83 := by rfl
-- [TCP] 4.2.3: an unconfigured peer is denied in security mode.
example : ¬ ConnectionAuthorized true (fun _ => none) 1 := by
  simp [ConnectionAuthorized]
-- [TCP] 4.1: an additional service port does not replace port 502.
example : ¬ ListeningPortsOk 1502 [1502] := by
  simp [ListeningPortsOk]

-- [APP] 6.21: repeating an object from an earlier page is not a continuation.
example :
    let client : Client :=
      { maxTransactions := 2, maxRetries := 1, connected := true,
        pending := [⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩],
        deviceIdStreams :=
          [⟨0, .direct,
            { code := .basic, conformity := 1, moreFollows := true,
              nextObjectId := 1, objects := [(0, []), (2, [])] }, [0, 2]⟩] }
    client.receive
      { transactionId := 2, protocolId := 0, unitId := 0xFF,
        pdu := [0x2B, 0x0E, 1, 1, 0, 0, 2, 1, 0, 2, 0] } =
      .confirmation ⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩
        (.negative .badDeviceIdStream) := by rfl

-- [APP] 6.21: the last page completes the same stream in its device order.
example :
    let client : Client :=
      { maxTransactions := 2, maxRetries := 1, connected := true,
        pending := [⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩],
        deviceIdStreams :=
          [⟨0, .direct,
            { code := .basic, conformity := 1, moreFollows := true,
              nextObjectId := 1, objects := [(0, []), (2, [])] }, [0, 2]⟩] }
    client.receive
      { transactionId := 2, protocolId := 0, unitId := 0xFF,
        pdu := [0x2B, 0x0E, 1, 1, 0, 0, 1, 1, 0] } =
      .confirmation ⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩
        (.positive (.normal (.readDeviceIdentification
          { code := .basic, conformity := 1, moreFollows := false,
            nextObjectId := 0, objects := [(1, [])] }))) := by rfl

/-! ## Remaining source examples and nearby rejection checks

APP 6.13 leaves the response's device data unspecified; only its request
is a concrete vector. APP 6.19-6.20 and Annex B delegate CANopen contents
to CiA and supply no concrete PDU. TCP 5 is an illustrative implementation
guideline, outside this spec's stated scope.
-/

-- APP 4.2: register value 1234 is sent as 12 followed by 34.
example : u16 0x1234 = [0x12, 0x34] ∧ be16 0x12 0x34 = 0x1234 := by decide
-- APP 6.2: discrete inputs 197-218, including the two zero padding bits.
example : decodeRequest [0x02, 0x00, 0xC4, 0x00, 0x16] =
    .ok (.readDiscreteInputs 196 22) := by rfl
example : decodeResponse (.readDiscreteInputs 196 22) [0x02, 0x03, 0xAC, 0xDB, 0x35] =
    .ok (.normal (.readDiscreteInputs
      [false, false, true, true, false, true, false, true,
       true, true, false, true, true, false, true, true,
       true, false, true, false, true, true])) := by rfl
-- APP 6.3-6.4: request half of the holding-register example and input register 9.
example : decodeRequest [0x03, 0x00, 0x6B, 0x00, 0x03] =
    .ok (.readHoldingRegisters 107 3) := by rfl
example : decodeRequest [0x04, 0x00, 0x08, 0x00, 0x01] =
    .ok (.readInputRegisters 8 1) := by rfl
example : decodeResponse (.readInputRegisters 8 1) [0x04, 0x02, 0x00, 0x0A] =
    .ok (.normal (.readInputRegisters [10])) := by rfl
-- APP 6.6: register 2 is written to 0003 and echoed.
example : decodeRequest [0x06, 0x00, 0x01, 0x00, 0x03] =
    .ok (.writeSingleRegister 1 3) := by rfl
example : decodeResponse (.writeSingleRegister 1 3) [0x06, 0x00, 0x01, 0x00, 0x03] =
    .ok (.normal (.writeSingleRegister 1 3)) := by rfl
-- APP 6.7-6.10: serial application examples, including the diagnostic echo.
example : decodeRequest [0x07] = .ok .readExceptionStatus := by rfl
example : decodeResponse .readExceptionStatus [0x07, 0x6D] =
    .ok (.normal (.readExceptionStatus 0x6D)) := by rfl
example : decodeResponse (.diagnostics (.returnQueryData [0xA5, 0x37]))
    [0x08, 0x00, 0x00, 0xA5, 0x37] =
    .ok (.normal (.diagnostics (.returnQueryData [0xA5, 0x37]))) := by rfl
example : decodeRequest [0x0B] = .ok .getCommEventCounter := by rfl
example : decodeRequest [0x0C] = .ok .getCommEventLog := by rfl
-- APP 6.11-6.12: write responses echo the address and quantity.
example : decodeResponse (.writeMultipleCoils 19 ((unpackBits [0xCD, 0x01]).take 10))
    [0x0F, 0x00, 0x13, 0x00, 0x0A] =
    .ok (.normal (.writeMultipleCoils 19 10)) := by rfl
example : decodeResponse (.writeMultipleRegisters 1 [10, 258]) [0x10, 0, 1, 0, 2] =
    .ok (.normal (.writeMultipleRegisters 1 2)) := by rfl
example : decodeRequest [0x11] = .ok .reportServerId := by rfl
-- APP 6.15-6.16: complete file-write and mask-write echoes.
example : decodeResponse (.writeFileRecord [⟨6, 4, 7, [0x06AF, 0x04BE, 0x100D]⟩])
    [0x15, 0x0D, 0x06, 0x00, 0x04, 0x00, 0x07, 0x00, 0x03,
     0x06, 0xAF, 0x04, 0xBE, 0x10, 0x0D] =
    .ok (.normal (.writeFileRecord [⟨6, 4, 7, [0x06AF, 0x04BE, 0x100D]⟩])) := by rfl
example : decodeResponse (.maskWriteRegister 4 0xF2 0x25)
    [0x16, 0x00, 0x04, 0x00, 0xF2, 0x00, 0x25] =
    .ok (.normal (.maskWriteRegister 4 0xF2 0x25)) := by rfl
-- APP 6.17-6.18: the combined read/write response and FIFO request.
example : decodeResponse (.readWriteMultipleRegisters 3 6 14 [0xFF, 0xFF, 0xFF])
    [0x17, 0x0C, 0x00, 0xFE, 0x0A, 0xCD, 0x00, 0x01, 0x00, 0x03,
     0x00, 0x0D, 0x00, 0xFF] =
    .ok (.normal (.readWriteMultipleRegisters [254, 2765, 1, 3, 13, 255])) := by rfl
example : decodeRequest [0x18, 0x04, 0xDE] = .ok (.readFifoQueue 0x04DE) := by rfl

-- APP 6.21: the printed text values, without typographical quotation marks.
private def exampleCompany : Bytes := "Company identification".toUTF8.data.toList
private def exampleProduct : Bytes := "Product code XX".toUTF8.data.toList
private def exampleLongProduct : Bytes := "Product code XXXXXXXXXXXXXXXX".toUTF8.data.toList
private def exampleRevision : Bytes := "V2.11".toUTF8.data.toList

-- The single-response table prints length 0D for a 15-byte product string.
example : exampleProduct.length = 15 := by rfl
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0, 0, 3, 0, 0x16] ++ exampleCompany ++
      [1, 0x0D] ++ exampleProduct ++ [2, 5] ++ exampleRevision) =
    .error .lengthMismatch := by rfl
-- The same example with the product length matching its actual text.
example : decodeRequest [0x2B, 0x0E, 1, 0] =
    .ok (.readDeviceIdentification .basic 0) := by rfl
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0, 0, 3, 0, 0x16] ++ exampleCompany ++
      [1, 15] ++ exampleProduct ++ [2, 5] ++ exampleRevision) =
    .ok (.normal (.readDeviceIdentification
      ⟨.basic, 1, false, 0, [(0, exampleCompany), (1, exampleProduct), (2, exampleRevision)]⟩)) := by rfl
-- The first segmented response prints three objects but contains only two.
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0xFF, 2, 3, 0, 0x16] ++ exampleCompany ++
      [1, 0x1C] ++ exampleLongProduct) = .error .lengthMismatch := by rfl
-- The printed long product also has 29 bytes, rather than the stated 1C.
example : exampleLongProduct.length = 29 := by rfl
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0xFF, 2, 2, 0, 0x16] ++ exampleCompany ++
      [1, 0x1C] ++ exampleLongProduct) = .error .lengthMismatch := by rfl
-- With both lengths and object count matching, continuation is 2.
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0xFF, 2, 2, 0, 0x16] ++ exampleCompany ++
      [1, 29] ++ exampleLongProduct) =
    .ok (.normal (.readDeviceIdentification
      ⟨.basic, 1, true, 2, [(0, exampleCompany), (1, exampleLongProduct)]⟩)) := by rfl
-- The printed second response also says three objects but contains only one.
example : decodeRequest [0x2B, 0x0E, 1, 2] =
    .ok (.readDeviceIdentification .basic 2) := by rfl
example : decodeResponse (.readDeviceIdentification .basic 2)
    ([0x2B, 0x0E, 1, 1, 0, 0, 3, 2, 5] ++ exampleRevision) =
    .error .lengthMismatch := by rfl
example : DevIdContinuation
    (some ⟨.basic, 1, true, 2, [(0, exampleCompany), (1, exampleLongProduct)]⟩)
    .basic 2 := by right; exact ⟨rfl, rfl, rfl⟩
-- APP 7: request half of the exception example.
example : decodeRequest [1, 4, 0xA1, 0, 1] = .ok (.readCoils 0x04A1 1) := by rfl
-- TCP 4.4.1.2: the PDU within the published transaction 1501 example.
example : decodeRequest [3, 0, 4, 0, 1] = .ok (.readHoldingRegisters 4 1) := by rfl

-- Reject mutations of the examples: zero quantity, bad padding, wrong echo,
-- file reference type, malformed MBAP, unmatched transaction and bad protocol.
example : decodeRequest [1, 0, 0x13, 0, 0] = .error .quantityOutOfRange := by rfl
example : decodeResponse (.readDiscreteInputs 196 22) [2, 3, 0xAC, 0xDB, 0xF5] =
    .error .paddingNotZero := by rfl
example : decodeResponse (.writeSingleRegister 1 3) [6, 0, 1, 0, 4] =
    .error .echoMismatch := by rfl
example : decodeFrame [0, 1, 0, 0, 0, 0xFF, 0xFF] =
    .error (.lengthTooLarge 255) := by rfl
example : clientReceive []
    ⟨0x1501, 0, 0xFF, [3, 2, 0, 1]⟩ = .discard := by rfl
example : clientReceive [⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩]
    ⟨0x1501, 1, 0xFF, [3, 2, 0, 1]⟩ =
    .confirmation ⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩
      (.negative .badProtocolId) := by rfl

-- TCP figures 11-12: a named protocol-level demand/confirmation trace.
private def exampleClientIdle : Client :=
  { maxTransactions := 1, maxRetries := 0, connected := true, pending := [], deviceIdStreams := [] }
private def exampleClientWaiting : Client :=
  { exampleClientIdle with pending := [⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩] }
private def exampleRequestAdu : Adu := ⟨0x1501, 0, 0xFF, [3, 0, 4, 0, 1]⟩
private def exampleResponseAdu : Adu := ⟨0x1501, 0, 0xFF, [3, 2, 0, 42]⟩

private theorem exampleClientsValid :
    exampleClientIdle.WellFormed ∧ exampleClientWaiting.WellFormed := by
  have encoded : EncodesRequest (.readHoldingRegisters 4 1)
      (encodeRequest (.readHoldingRegisters 4 1)) := rfl
  simp [Client.WellFormed, ClientPendingOk, exampleClientIdle, exampleClientWaiting, encoded]

example :
    ClientStep exampleClientIdle (.demand .direct (.readHoldingRegisters 4 1))
      exampleClientWaiting [.send exampleRequestAdu] ∧
    ClientStep exampleClientWaiting (.response exampleResponseAdu)
      exampleClientIdle [.positive 0x1501 (.normal (.readHoldingRegisters [42]))] := by
  constructor
  · refine ⟨exampleClientsValid.1, exampleClientsValid.2, rfl, rfl, rfl,
      Or.inl ⟨by decide, exampleRequestAdu, ?_, rfl, rfl, rfl⟩⟩
    refine ⟨rfl, by decide, by decide, rfl, Or.inl rfl, ?_, trivial⟩
    have encoded : EncodesRequest (.readHoldingRegisters 4 1)
        (encodeRequest (.readHoldingRegisters 4 1)) := rfl
    simp [ClientPendingOk, exampleRequestAdu, exampleClientIdle, encoded]
  · exact ⟨exampleClientsValid.2, exampleClientsValid.1, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- A named bad trace confirms a different value than the received register.
private def exampleBadClientActions : List ClientAction :=
  [.positive 0x1501 (.normal (.readHoldingRegisters [43]))]

example : ¬ ClientStep exampleClientWaiting (.response exampleResponseAdu)
    exampleClientIdle exampleBadClientActions := by
  intro h
  have wrong := h.2.2.2.2.2.2.2
  exact (by decide : exampleBadClientActions ≠
    [.positive 0x1501 (.normal (.readHoldingRegisters [42]))]) wrong

end Modbus
