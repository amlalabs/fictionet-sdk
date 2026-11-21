import WirePrelude

/-
# Modbus: specification from the Modbus Organization documents

## MUST and MUST NOT coverage

The sources are Modbus Organization specifications, not RFCs. This table
includes their mandatory prose, field tables and state diagrams, including
requirements expressed without the word MUST. Names are in `Modbus`.
Stateful requirements name definitions in `ModbusApplication`.
Wire definitions and codecs remain in this protocol package.

| Source section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| APP 4.1 | PDU size at most 253; request function 1-127; exceptions set the high bit | `maxPduLength`, `RequestFunctionCode`, `decodeRequest`, `decodeResponse`, `exceptionFcByte` |
| APP 4.2 | Multi-byte fields are big endian; register width is 16 bits | `be16`, `u16`, `regsOf`, `DataModel.WellFormed` |
| APP 4.3-4.4 | Device data exists in mapped memory; zero-based addresses and contiguous ranges; device-specific overlays | `DataModel`, `DataModel.WellFormed`, `RangeExists`, `AddressOk`, `Confined` |
| APP 4.5 | Check function, values, addresses and execution; return the corresponding exception | `RegularStep`, `RequestStep`, `ExecStep`, `RaisesFor` |
| APP 5, Annex A | Public, user-defined and reserved function/subfunction/MEI ranges; reserved and unassigned codes are not requests | `category`, `reservedCodes`, `DiagSub.ofCode?`, `decodeRequest` |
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
| APP 6.21 | Codes 01-04; basic objects mandatory for a device with the Read Device Identification interface; object ranges, lengths, ASCII and conformity level | `decodeRequest`, `objectValueOk`, `reservedObjectId`, `conformityOk`, `DataModel.WellFormed`, `Server.WellFormed` |
| APP 6.21 | Multi-transaction stream begins at object zero, then uses previous Next Object Id | `DevIdContinuation`, `ClientStep`, `Client.rememberDeviceId`, `Client.receive` |
| APP 6.21 | Objects are indivisible and fit in a response; reply uses actual supported conformity | `devIdResponseSize`, `DevIdExecutes`, `decodeNormal` |
| APP 6.21 | Unknown stream object restarts at zero; unknown individual object gets 02 | `streamObjects`, `AddressOk`, `DevIdExecutes`, `ExecStep` |
| APP 6.21 | Individual access returns one object with More Follows zero; final Next Object Id is zero | `decodeNormal`, `DevIdExecutes` |
| APP 7, 4.1 | Normal and exception replies; exception codes of the table, each function's Error row, and the specialized codes 05, 06, 08, 0A, 0B; no response to communication faults | `ExceptionCode`, `functionExceptions`, `exceptionAllowed`, `Request.raises`, `decodeResponse`, `RaisesFor`, `ExecStep`, `RegularStep`, `ServerStep.raises`, `SerialObservationStep` |
| APP 7, code 06 | The client should retransmit later (SHOULD) | `RetransmitsAfterBusy` |
| TCP 3.1.2-3.1.3 | Seven-byte MBAP, protocol zero, length includes unit and PDU, preserve trailing stream bytes | `Adu.WellFormed`, `encodeAdu`, `decodeFrame` |
| TCP 3.1.3 | Server echoes transaction and unit identifiers | `ResponseAdu` |
| TCP 4.1 | Listen on 502 even if another service port is configured | `ListeningPortsOk` |
| TCP 4.1, 4.2.3 | When security mode is enabled, deny unauthorized/unconfigured peers | `ConnectionAuthorized`, `AcceptConnection` |
| TCP 4.2.1.1, rules 2, 4 | Accept peer closure; concurrent transactions use unique matching identifiers | `ConnectionClose`, `ClientConnectionLifetime`, `ClientPendingOk`, `ClientSend`, `clientReceive` |
| TCP 4.2.1.1, rules 1-3 | Recommended: automatic management by default, connections kept open, a minimum of client connections per server | `AutomaticManagementByDefault`, `ClientConnectionLifetime`, `ClientConnectionsMinimal` |
| TCP 4.2.2.3 | Advised: new source ports after a client reboot | `RebootSourcePortsFresh` |
| TCP 4.2.1.1, rules 5-6 | Separate client/server flows; one ADU per transmitted TCP segment | `SeparateFlows`, `OneAduPerSegment` |
| TCP 4.2.1.1 | Handle connection exhaustion; configure protected priority slots and per-peer maxima; admit marked peers within quota; evict oldest ordinary connection | `ConnectionPolicy.WellFormed`, `PoolsOk`, `AcceptConnection`, `OpenClientConnection` |
| TCP 4.2.1.2 | Client opens remote service port, local ports above 1024 and distinct; connection closes when communication ends | `TcpConnectionsOk`, `OpenClientConnection`, `ClientConnectionLifetime` |
| TCP 4.3.2 | Socket buffers stay below driver resources; TCP-NODELAY, SO-REUSEADDR and KEEPALIVE recommended | `SocketBuffersOk`, `SocketOptionsRecommended` |
| TCP 4.3.3.1 | Configure class-consistent IPv4 address/mask and on-link nonzero gateway or local/loopback fallback | `IpConfigurationOk` |
| TCP 4.4.1.1-4.4.1.2 | Retain destination/context; unique outstanding transaction ID; bounded declared client capacity | `Client`, `Txn`, `ClientPendingOk`, `ClientSend`, `ClientStep` |
| TCP 4.4.1.2 | Direct unit FF (zero also accepted); gateway serial addresses 1-247 | `DirectUnitId`, `SerialSlaveAddress`, `UnitIdOk`, `ClientSend` |
| TCP 4.4.1.3 | Discard unmatched responses; parse matched responses; protocol zero; ignore direct unit; check function/format and confirm positively or negatively | `clientReceive`, `decodeResponse`, `confirm`, `ClientStep` |
| TCP 4.4.1.1, 4.4.1.4 | Client timeout accounts for transport/device delay; a timeout is retried within the configured bound or confirmed negatively | `ClientStep`, `Retry`, `GiveUp`; numeric timeout policy is external here |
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
6. At the end, a connection's received bytes as the ADUs at their head
   (`readStream`, [TCP] 3.1.2-3.1.3).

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
  message formats. [TCP] 4.3.1 explicitly permits other stack interfaces.
  4.3.2 recommends forcing TCP-NODELAY (which disables the "NAGLE
  algorithm"), SO-REUSEADDR and KEEPALIVE without mandating them; they are
  stated as recommendations (`SocketOptionsRecommended`) and do not
  restrict the accepted Modbus messages. The mandatory port, connection-pool,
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
* [APP] 7 gives 03 for a request whose "implied length is incorrect". The
  Error rows of the one-byte requests (Read Exception Status, Get Comm
  Event Counter, Get Comm Event Log, Report Server ID: [APP] 6.7, 6.9,
  6.10, 6.13) list only 01 and 04, and their diagrams have no value check.
  Such a request with data after its function code gets a code of its row
  (`RaisesFor`); which of the two is not said, so both are allowed.
* Each function's Error row lists its exception codes ([APP] 6.1-6.21).
  No row lists 06, 0A or 0B, which [TCP] 4.4.2.2 and [APP] 7 give to any
  request (no transaction available, a program command in progress, a
  gateway), and none lists 05, which [APP] 7 gives to programming
  commands. `exceptionAllowed` takes the row for the function's own codes
  and adds 06, 0A and 0B for every request. 05 is then left to user-defined
  functions, which have no row.
* [APP] 4.1 defines the exception code as a "MODBUS Exception Code Defined
  in table "MODBUS Exception Codes" (see section 7)". That table has no
  code 07, although [APP] 6.8.1 (Return Server NAK Count) and 6.10 (the
  Send Event bit "Server Program NAK Exception Sent (Exception Code 7)")
  name one. The table is used: a server never sends 07, and a client reads
  07 as a response of incorrect format.
* [APP] 5 says the reserved function codes are "not available for public
  use", and Annex A that they "shall not be part of this published
  Specification", but neither names an exception for them. Like an
  unassigned public code they answer 01.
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
* Figure 11 of [TCP] draws "Confirmation error" beside the retry decision
  of the response timer. [TCP] 4.4.1.3 says a bad response is "signaled to
  the user application using a Negative Confirmation", figure 13 (which
  describes the confirmation "more deeply than in Figure 11") leads
  "Incorrect Response" to "Send negative Confirmation", and 4.4.1.1 offers
  a retry only for "The expiration of a Time out due to a non-response".
  So a bad response is confirmed negatively and only a timeout is retried.
  Whether a retry reuses the Transaction Identifier is not said; both are
  allowed.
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (octet type).
-/
abbrev Byte := Wire.Byte
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (byte string type).
-/
abbrev Bytes := Wire.Bytes

scoped instance (n : Nat) : OfNat Byte n := ⟨Wire.byte n⟩

/- Modbus text (verbatim):
[APP] 4.2:
  4.2       Data Encoding
  •       MODBUS uses a ‘big-Endian’ representation for addresses and data items. This means
          that when a numerical quantity larger than a single byte is transmitted, the most significant
          byte is sent first. So for example
-/
/-- A 16-bit big-endian quantity: "the most significant byte is sent first"
([APP] 4.2, [TCP] 3.1.3). -/
abbrev be16 (hi lo : Byte) : Nat := Wire.beNat [hi, lo]

/- Modbus text (verbatim):
[APP] 4.2:
  4.2       Data Encoding
  •       MODBUS uses a ‘big-Endian’ representation for addresses and data items. This means
          that when a numerical quantity larger than a single byte is transmitted, the most significant
          byte is sent first. So for example
-/
/-- The two bytes of a 16-bit value, most significant first ([APP] 4.2). -/
abbrev u16 := Wire.beBytes 2

/- Modbus text (verbatim):
[APP] 6.1:
          *N = Quantity of Outputs / 8, if the remainder is different of 0 ⇒ N = N+1
  Error
            Function code                           1 Byte                     Function code + 0x80
            Exception code                          1 Byte                     01 or 02 or 03 or 04
[APP] 6.11:
       *N = Quantity of Outputs / 8, if the remainder is different of 0 ⇒ N = N+1
  Response PDU
           Function code              1 Byte            0x0F
           Starting Address           2 Bytes           0x0000 to 0xFFFF
           Quantity of Outputs        2 Bytes           0x0001 to 0x07B0
-/
/-- The number of bytes that carry `n` packed bits: "N = Quantity of Outputs /
8, if the remainder is different of 0" then "N = N+1" ([APP] 6.1, 6.11; 6.2
says "Quantity of Inputs"). -/
def ceil8 (n : Nat) : Nat := (n + 7) / 8

/- Modbus text (verbatim):
[APP] 4.1:
  The size of the MODBUS PDU is limited by the size constraint inherited from the first
  MODBUS implementation on Serial Line network (max. RS485 ADU = 256 bytes).
  Therefore:
  MODBUS PDU for serial line communication = 256 - Server address (1 byte) - CRC (2
  bytes) = 253 bytes.
[APP] 4.1:
  Consequently:
  RS232 / RS485 ADU = 253 bytes + Server address (1 byte) + CRC (2 bytes) = 256 bytes.
  TCP MODBUS ADU = 253 bytes + MBAP (7 bytes) = 260 bytes.
-/
/-- "MODBUS PDU for serial line communication = 256 - Server address (1 byte)
- CRC (2 bytes) = 253 bytes" ([APP] 4.1). The limit holds on every network:
"TCP MODBUS ADU = 253 bytes + MBAP (7 bytes) = 260 bytes". -/
def maxPduLength : Nat := 253

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (bit accessor).
-/
/-- Bit `i` of a byte, LSB is bit 0. -/
def bitOf (b : Byte) (i : Nat) : Bool := b.val / 2 ^ i % 2 == 1

/- Modbus text (verbatim):
[APP] 6:
     6     Function codes descriptions
     6.1     01 (0x01) Read Coils
     This function code is used to read from 1 to 2000 contiguous status of coils in a remote
     device. The Request PDU specifies the starting address, i.e. the address of the first coil
     specified, and the number of coils. In the PDU Coils are addressed starting at zero. Therefore
     coils numbered 1-16 are addressed as 0-15.
     The coils in the response message are packed as one coil per bit of the data field. Status is
     indicated as 1= ON and 0= OFF. The LSB of the first data byte contains the output addressed
     in the query. The other coils follow toward the high order end of this byte, and from low order
     to high order in subsequent bytes.
     If the returned output quantity is not a multiple of eight, the remaining bits in the final data
     byte will be padded with zeros (toward the high order end of the byte). The Byte Count field
     specifies the quantity of complete bytes of data.
-/
/-- The eight bits of a byte, LSB first: "The LSB of the first data byte
contains the output addressed in the query. The other coils follow toward
the high order end of this byte, and from low order to high order in
subsequent bytes" ([APP] 6.1). -/
def bitsOfByte (b : Byte) : List Bool := (List.range 8).map (bitOf b)

/- Modbus text (verbatim):
[APP] 6:
     6     Function codes descriptions
     6.1     01 (0x01) Read Coils
     This function code is used to read from 1 to 2000 contiguous status of coils in a remote
     device. The Request PDU specifies the starting address, i.e. the address of the first coil
     specified, and the number of coils. In the PDU Coils are addressed starting at zero. Therefore
     coils numbered 1-16 are addressed as 0-15.
     The coils in the response message are packed as one coil per bit of the data field. Status is
     indicated as 1= ON and 0= OFF. The LSB of the first data byte contains the output addressed
     in the query. The other coils follow toward the high order end of this byte, and from low order
     to high order in subsequent bytes.
     If the returned output quantity is not a multiple of eight, the remaining bits in the final data
     byte will be padded with zeros (toward the high order end of the byte). The Byte Count field
     specifies the quantity of complete bytes of data.
-/
def unpackBits (bs : Bytes) : List Bool := bs.flatMap bitsOfByte

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (bit list as a number).
-/
def bitsVal : List Bool → Nat
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * bitsVal r

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (bit packing helper of packBits).
-/
def packBitsAux : Nat → List Bool → Bytes
  | 0, _ => []
  | _, [] => []
  | n + 1, b :: r =>
      let bs := b :: r
      Wire.byte (bitsVal (bs.take 8)) :: packBitsAux n (bs.drop 8)

/- Modbus text (verbatim):
[APP] 6:
     6     Function codes descriptions
     6.1     01 (0x01) Read Coils
     This function code is used to read from 1 to 2000 contiguous status of coils in a remote
     device. The Request PDU specifies the starting address, i.e. the address of the first coil
     specified, and the number of coils. In the PDU Coils are addressed starting at zero. Therefore
     coils numbered 1-16 are addressed as 0-15.
     The coils in the response message are packed as one coil per bit of the data field. Status is
     indicated as 1= ON and 0= OFF. The LSB of the first data byte contains the output addressed
     in the query. The other coils follow toward the high order end of this byte, and from low order
     to high order in subsequent bytes.
     If the returned output quantity is not a multiple of eight, the remaining bits in the final data
     byte will be padded with zeros (toward the high order end of the byte). The Byte Count field
     specifies the quantity of complete bytes of data.
[APP] 6.2:
  input specified, and the number of inputs. In the PDU Discrete Inputs a re addressed starting
  at zero. Therefore Discrete inputs numbered 1-16 are addressed as 0-15.
  The discrete inputs in the response message are packed as one input per bit of the data field.
  Status is indicated as 1= ON; 0= OFF. The LSB of the first data byte contains the input
  addressed in the query. The other inputs follow toward the high order end of this byte, and
  from low order to high order in subsequent bytes.
  If the returned input quantity is not a multiple of eight, the remaining bits in the final d ata byte
  will be padded with zeros (toward the high order end of the byte). The Byte Count field
  specifies the quantity of complete bytes of data.
-/
/-- Bits packed LSB first, the final byte "padded with zeros (toward the high
order end of the byte)" ([APP] 6.1). -/
def packBits (bs : List Bool) : Bytes := packBitsAux bs.length bs

/- Modbus text (verbatim):
[APP] 6.3:
  6.3     03 (0x03) Read Holding Registers
  This function code is used to read the contents of a contiguous block of holding registers in a
  remote device. The Request PDU specifies the starting r egister address and the number of
  registers. In the PDU Registers are addressed starting at zero. Therefore registers numbered
  1-16 are addressed as 0-15.
  The register data in the response message are packed as two bytes per register, with the
  binary contents right justified within each byte. For each register, the first byte contains the
  high order bits and the second contains the low order bits.
[APP] 6.4:
  6.4     04 (0x04) Read Input Registers
  This function code is used to read from 1 to 125 contiguous input registers in a remote device.
  The Request PDU specifies the starting register address and the number of registers. In the
  PDU Registers are addressed starting at zero. Therefore input registers n umbered 1-16 are
  addressed as 0-15.
  The register data in the response message are packed as two bytes per register, with the
  binary contents right justified within each byte. For each register, the first byte contains the
  high order bits and the second contains the low order bits.
  Request
           Function code                           1 Byte                   0x04
           Starting Address                        2 Bytes                  0x0000 to 0xFFFF
           Quantity of Input Registers             2 Bytes                  0x0001 to 0x007D
[APP] 6.12:
  6.12    16 (0x10) Write Multiple registers
  This function code is used to write a block of contiguous registers (1 to 123 registers) in a
  remote device.
  The requested written values are specified in the request data field. Data is packed as two
  bytes per register.
  The normal response returns the function code, starting address, and quantity of registers
  written.
-/
/-- Registers "packed as two bytes per register ... the first byte contains
the high order bits and the second contains the low order bits"
([APP] 6.3). -/
def regsOf : Bytes → Option (List Nat)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest => (regsOf rest).map (be16 hi lo :: ·)

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (register list as bytes, helper of the encoders).
-/
def regsBytes (vs : List Nat) : Bytes := vs.flatMap u16

/- Modbus text (verbatim):
[APP] 6:
     6     Function codes descriptions
     6.1     01 (0x01) Read Coils
     This function code is used to read from 1 to 2000 contiguous status of coils in a remote
     device. The Request PDU specifies the starting address, i.e. the address of the first coil
     specified, and the number of coils. In the PDU Coils are addressed starting at zero. Therefore
     coils numbered 1-16 are addressed as 0-15.
     The coils in the response message are packed as one coil per bit of the data field. Status is
     indicated as 1= ON and 0= OFF. The LSB of the first data byte contains the output addressed
     in the query. The other coils follow toward the high order end of this byte, and from low order
     to high order in subsequent bytes.
     If the returned output quantity is not a multiple of eight, the remaining bits in the final data
     byte will be padded with zeros (toward the high order end of the byte). The Byte Count field
     specifies the quantity of complete bytes of data.
[APP] 6.2:
  input specified, and the number of inputs. In the PDU Discrete Inputs a re addressed starting
  at zero. Therefore Discrete inputs numbered 1-16 are addressed as 0-15.
  The discrete inputs in the response message are packed as one input per bit of the data field.
  Status is indicated as 1= ON; 0= OFF. The LSB of the first data byte contains the input
  addressed in the query. The other inputs follow toward the high order end of this byte, and
  from low order to high order in subsequent bytes.
  If the returned input quantity is not a multiple of eight, the remaining bits in the final d ata byte
  will be padded with zeros (toward the high order end of the byte). The Byte Count field
  specifies the quantity of complete bytes of data.
-/
/-- The padding bits after the first `n` bits of `bs` are all zero. -/
def paddingZero (bs : Bytes) (n : Nat) : Bool :=
  ((unpackBits bs).drop n).all (· == false)

/-! ## Function codes ([APP] 4.1, 5, Annex A) -/

/- Modbus text (verbatim):
[APP] 4.1:
  The MODBUS application data unit is built by the client that initiates a MODBUS transaction.
  The function indicates to the server what kind of action to perform. The MODBUS application
  protocol establishes the format of a request initiated by a client.
  The function code field of a MODBUS data unit is coded in one byte. Valid codes are in the
  range of 1 ... 255 decimal (the range 128 – 255 is reserved and used for exception
  responses). When a message is sent from a Client to a Server device the function code field
  tells the server what kind of action to perform. Function code "0" is not valid.
  Sub-function codes are added to some function codes to define multiple actions.
  The data field of messages sent from a client to server devices contains additional information
  that the server uses to take the action defined by the function code. This can include items
  like discrete and register addresses, the quantity of items to be handled, and the count of
  actual data bytes in the field.
  The data field may be nonexistent (of zero length) in certain kinds of requests, in this case the
  server does not require any additional information. The function code alone specifies the
  action.
  If no error occurs related to the MODBUS function requested in a properly received MODBUS
  ADU the data field of a response from a server to a client contains the data requested. If an
  error related to the MODBUS function requested occurs, the field contains an exception code
  that the server application can use to determine the next action to be taken.
  For example a client can read the ON / OFF states of a group of discrete outputs or inputs or
  it can read/write the data contents of a group of registers.
  When the server responds to the client, it uses the function code field to indicate either a
  normal (error-free) response or that some kind of error occurred (called an exception
  response). For a normal response, the server simply echoes to the request the original
  function code.
-/
/-- "Valid codes are in the range of 1 ... 255 decimal (the range 128 - 255 is
reserved and used for exception responses) ... Function code "0" is not
valid" ([APP] 4.1). A request carries 1-127. -/
def RequestFunctionCode (fc : Nat) : Prop := 1 ≤ fc ∧ fc ≤ 127

/- Modbus text (verbatim):
[APP] 4.5:
           ▪   A MODBUS Exception response ( see section 7 ):
               ▪ the objective is to provide to the client relevant information concerning the
                  error detected during the processing ;
               ▪ the exception function code = the request function code + 0x80 ;
               ▪ an exception code is provided to indicate the reason of the error.
-/
/-- "the exception function code = the request function code + 0x80"
([APP] 4.5, 7). -/
def exceptionFunctionCode (fc : Nat) : Nat := fc + 0x80

/- Modbus text (verbatim):
[APP] 5, Figure 10:
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes

                          110
                                 User Defined Function codes
                          100
                                    PUBLIC function codes
                            72
                                 User Defined Function codes
                            65

                                    PUBLIC function codes

                             1
                     Figure 10      MODBUS Function Code Categories
[APP] 5:
  Public Function Codes
     • Are well defined function codes ,
     • guaranteed to be unique,
     • validated by the MODBUS.org community,
     • publicly documented
     • have available conformance test,
     • includes both defined public assigned function codes as well as unassigned function
         codes reserved for future use.
  User-Defined Function Codes
     • there are two ranges of user-defined function codes, i.e. 65 to 72 and from 100 to 110
         decimal.
     • user can select and implement a function code that is not supported by the
         specification.
     • there is no guarantee that the use of the selected function code will be unique
     • if the user wants to re-position the functionality as a public function code, he must
         initiate an RFC to introduce the change into the public category and to have a new
         public function code assigned.
     • MODBUS Organization, Inc expressly reserves the right to develop the proposed RFC.
  Reserved Function Codes
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes
-/
/-- The public function codes assigned in [APP] 5.1. -/
def assignedPublicCodes : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 17, 20, 21, 22, 23, 24, 43]

/- Modbus text (verbatim):
[APP] 5:
  Public Function Codes
     • Are well defined function codes ,
     • guaranteed to be unique,
     • validated by the MODBUS.org community,
     • publicly documented
     • have available conformance test,
     • includes both defined public assigned function codes as well as unassigned function
         codes reserved for future use.
  User-Defined Function Codes
     • there are two ranges of user-defined function codes, i.e. 65 to 72 and from 100 to 110
         decimal.
     • user can select and implement a function code that is not supported by the
         specification.
     • there is no guarantee that the use of the selected function code will be unique
     • if the user wants to re-position the functionality as a public function code, he must
         initiate an RFC to introduce the change into the public category and to have a new
         public function code assigned.
     • MODBUS Organization, Inc expressly reserves the right to develop the proposed RFC.
  Reserved Function Codes
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes
-/
/-- "there are two ranges of user-defined function codes, i.e. 65 to 72 and
from 100 to 110 decimal" ([APP] 5). -/
def UserDefinedCode (fc : Nat) : Prop :=
  (65 ≤ fc ∧ fc ≤ 72) ∨ (100 ≤ fc ∧ fc ≤ 110)

/- Modbus text (verbatim):
[APP] Annex A:
  Annex A (Informative): MODBUS RESERVED FUNCTION CODES, SUBCODES
  AND MEI TYPES
  The following function codes and subcodes shall not be part of this published Specification
  and these function codes and subcodes are specifically reserved. The format is function
  code/subcode or just function code where all the subcodes (0-255) are reserved: 8/19; 8/21-
  65535, 9, 10, 13, 14, 41, 42, 90, 91, 125, 126 and 127.
-/
/-- Function codes reserved for legacy products, all sub-codes reserved:
"9, 10, 13, 14, 41, 42, 90, 91, 125, 126 and 127" ([APP] Annex A). -/
def reservedCodes : List Nat := [9, 10, 13, 14, 41, 42, 90, 91, 125, 126, 127]

/- Modbus text (verbatim):
[APP] 5:
  Public Function Codes
     • Are well defined function codes ,
     • guaranteed to be unique,
     • validated by the MODBUS.org community,
     • publicly documented
     • have available conformance test,
     • includes both defined public assigned function codes as well as unassigned function
         codes reserved for future use.
  User-Defined Function Codes
     • there are two ranges of user-defined function codes, i.e. 65 to 72 and from 100 to 110
         decimal.
     • user can select and implement a function code that is not supported by the
         specification.
     • there is no guarantee that the use of the selected function code will be unique
     • if the user wants to re-position the functionality as a public function code, he must
         initiate an RFC to introduce the change into the public category and to have a new
         public function code assigned.
     • MODBUS Organization, Inc expressly reserves the right to develop the proposed RFC.
  Reserved Function Codes
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes
-/
inductive FunctionCodeCategory where
  | publicAssigned
  | userDefined
  | reserved
  /-- "unassigned function codes reserved for future use" ([APP] 5). -/
  | publicUnassigned
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[APP] 5, Figure 10:
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes

                          110
                                 User Defined Function codes
                          100
                                    PUBLIC function codes
                            72
                                 User Defined Function codes
                            65

                                    PUBLIC function codes

                             1
                     Figure 10      MODBUS Function Code Categories
[APP] 5:
  Public Function Codes
     • Are well defined function codes ,
     • guaranteed to be unique,
     • validated by the MODBUS.org community,
     • publicly documented
     • have available conformance test,
     • includes both defined public assigned function codes as well as unassigned function
         codes reserved for future use.
  User-Defined Function Codes
     • there are two ranges of user-defined function codes, i.e. 65 to 72 and from 100 to 110
         decimal.
     • user can select and implement a function code that is not supported by the
         specification.
     • there is no guarantee that the use of the selected function code will be unique
     • if the user wants to re-position the functionality as a public function code, he must
         initiate an RFC to introduce the change into the public category and to have a new
         public function code assigned.
     • MODBUS Organization, Inc expressly reserves the right to develop the proposed RFC.
  Reserved Function Codes
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes
-/
/-- The category of a request function code 1-127 ([APP] 5, figure 10). -/
def category (fc : Nat) : FunctionCodeCategory :=
  if fc ∈ assignedPublicCodes then .publicAssigned
  else if (65 ≤ fc ∧ fc ≤ 72) ∨ (100 ≤ fc ∧ fc ≤ 110) then .userDefined
  else if fc ∈ reservedCodes then .reserved
  else .publicUnassigned

/- Modbus text (verbatim):
[APP] 6.7:
  6.7     07 (0x07) Read Exception Status (Serial Line only)
  This function code is used to read the contents of eight Exception Status outputs in a remote
  device.
  The function provides a simple method for accessing this information, because the Exception
  Output references are known (no output reference is needed in the function).
  The normal response contains the status of the eight Exception Status outputs. The outputs
  are packed into one data byte, with one bit per output. The statu s of the lowest output
  reference is contained in the least significant bit of the byte.
  The contents of the eight Exception Status outputs are device specific.
  Request
           Function code                            1 Byte                   0x07
[APP] 6.8:
  6.8   08 (0x08) Diagnostics (Serial Line only)
  MODBUS function code 08 provides a series of tests for checking the communication system
  between a client device and a server, or for checking various internal error conditions within a
  server.
  The function uses a two–byte sub-function code field in the query to define the type of test to
  be performed. The server echoes both the function code and sub -function code in a normal
  response. Some of the diagnostics cause data to be returned from the remote device in the
  data field of a normal response.
  In general, issuing a diagnostic function to a remote device does not affect the running of the
  user program in the remote device. User logic, like discrete and registers, is not accessed by
  the diagnostics. Certain functions can optionally reset error counters in the remote device.
  A server device can, however, be forced into ‘Listen Only Mode’ in which it will monitor the
  messages on the communications system but not respond to them. This can affect the
  outcome of your application program if it depends upon any fu rther exchange of data with the
  remote device. Generally, the mode is forced to remove a malfunctioning remote device from
  the communications system.
[APP] 6.9:
  6.9     11 (0x0B) Get Comm Event Counter (Serial Line only)
  This function code is used to get a status word and an event count from the remote device's
  communication event counter.
  By fetching the current count before and after a series of messages, a client can determine
  whether the messages were handled normally by the remote device.
  The device’s event counter is incremented once for each successful message completion. It is
  not incremented for exception responses, poll commands, or fetch event counter commands.
  The event counter can be reset by means of the Diagnostics function (code 08), with a sub -
  function of Restart Communications Option (code 00 01) or Clear Counters and Diagnostic
  Register (code 00 0A).
  The normal response contains a two–byte status word, and a two–byte event count. The
  status word will be all ones (FF FF hex) if a previously–issued program command is still being
  processed by the remote device (a busy condition exists). Otherwise, the status word will be
  all zeros.
  Request
           Function code                         1 Byte              0x0B
[APP] 6.10:
  6.10   12 (0x0C) Get Comm Event Log (Serial Line only)
  This function code is used to get a status word, event count, message count, and a field of
  event bytes from the remote device.
  The status word and event counts are identical to that returned by the Get Communications
  Event Counter function (11, 0B hex).
  The message counter contains the quantity of messages processed by the remote device
  since its last restart, clear counters operation, or power –up. This count is identical to that
  returned by the Diagnostic function (code 08), sub-function Return Bus Message Count (code
  11, 0B hex).
  The event bytes field contains 0-64 bytes, with each byte corresponding to the status of one
  MODBUS send or receive operation for the remote device. The rem ote device enters the
  events into the field in chronological order. Byte 0 is the most recent event. Each new byte
  flushes the oldest byte from the field.
[APP] 6.13:
  6.13    17 (0x11) Report Server ID (Serial Line only)
  This function code is used to read the description of the type, the current status, and other
  information specific to a remote device.
  The format of a normal response is shown in the following example. The data contents are
  specific to each type of device.
  Request
           Function code                             1 Byte                 0x11
  Response
           Function code                             1 Byte                 0x11
           Byte Count                                1 Byte
           Server ID                                    device
                                                       specific
           Run Indicator Status                      1 Byte                 0x00 = OFF, 0xFF = ON
           Additional Data
  Error
           Error code                                1 Byte                 0x91
           Exception code                            1 Byte                 01 or 04
-/
/-- Functions marked "(Serial Line only)" in [APP] 6.7-6.10 and 6.13. -/
def serialLineOnlyCodes : List Nat := [7, 8, 11, 12, 17]

/-! ## Exception codes ([APP] 7, [TCP] 4.4.2.5) -/

/- Modbus text (verbatim):
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
[APP] 7:
                                             on the server device.
  0A     GATEWAY PATH UNAVAILABLE            Specialized use in conjunction with gateways,
                                             indicates that the gateway was unable to allocate
                                             an internal communication path from the input port
                                             to the output port for processing the request.
                                             Usually means that the gateway is misconfigured
                                             or overloaded.
  0B     GATEWAY     TARGET         DEVICE   Specialized use in conjunction with gateways,
         FAILED TO RESPOND                   indicates that no response was obtained from the
                                             target device. Usually means that the device is not
                                             present on the network.
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (byte of an exception code, accessor).
-/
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

/- Modbus text (verbatim):
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
[APP] 7:
                                             on the server device.
  0A     GATEWAY PATH UNAVAILABLE            Specialized use in conjunction with gateways,
                                             indicates that the gateway was unable to allocate
                                             an internal communication path from the input port
                                             to the output port for processing the request.
                                             Usually means that the gateway is misconfigured
                                             or overloaded.
  0B     GATEWAY     TARGET         DEVICE   Specialized use in conjunction with gateways,
         FAILED TO RESPOND                   indicates that no response was obtained from the
                                             target device. Usually means that the device is not
                                             present on the network.
-/
/-- The exception codes of the [APP] section 7 table. A server sends only
these (`ServerStep` ranges over `ExceptionCode`). -/
def ExceptionCode.ofByte? (b : Byte) : Option ExceptionCode :=
  match b.val with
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

/- Modbus text (verbatim):
[APP] 6.1:
          *N = Quantity of Outputs / 8, if the remainder is different of 0 ⇒ N = N+1
  Error
            Function code                           1 Byte                     Function code + 0x80
            Exception code                          1 Byte                     01 or 02 or 03 or 04
[APP] 6.2:
  Response
          Function code                    1 Byte           0x02
          Byte count                       1 Byte           N*
          Input Status                     N* x 1 Byte
          *N = Quantity of Inputs / 8 if the remainder is different of 0 ⇒ N = N+1
  Error
          Error code                       1 Byte         0x82
          Exception code                   1 Byte         01 or 02 or 03 or 04
[APP] 6.3:
  Response
           Function code               1 Byte            0x03
           Byte count                  1 Byte            2 x N*
           Register value              N* x 2 Bytes
          *N = Quantity of Registers
  Error
           Error code                  1 Byte            0x83
           Exception code              1 Byte            01 or 02 or 03 or 04
[APP] 6.4:
  Error
           Error code                              1 Byte                   0x84
           Exception code                          1 Byte                   01 or 02 or 03 or 04
[APP] 6.5:
  Error
          Error code                 1 Byte           0x85
          Exception code             1 Byte           01 or 02 or 03 or 04
[APP] 6.6:
  Error
           Error code                             1 Byte                   0x86
           Exception code                         1 Byte                   01 or 02 or 03 or 04
[APP] 6.11:
  Error
           Error code                 1 Byte            0x8F
           Exception code             1 Byte            01 or 02 or 03 or 04
[APP] 6.12:
  Error
           Error code                             1 Byte                 0x90
           Exception code                         1 Byte                 01 or 02 or 03 or 04
[APP] 6.14:
          Sub-Req. x, Record Number          2 Bytes         0x0000 to 0x270F
          Sub-Req. x, Record Length          2 Bytes         N
          Sub-Req. x+1, ...
  Response
          Function code                      1 Byte          0x14
          Resp. data Length                  1 Byte          0x07 to 0xF5
          Sub-Req. x, File Resp. length      1 Byte          0x07 to 0xF5
          Sub-Req. x, Reference Type         1 Byte          6
          Sub-Req. x, Record Data           N x 2 Bytes
          Sub-Req. x+1, ...
  Error
          Error code                         1 Byte          0x94
          Exception code                     1 Byte          01 or 02 or 03 or 04 or
                                                             08
[APP] 6.15:
  Error
          Error code                        1 Byte        0x95
          Exception code                    1 Byte        01 or 02 or 03 or 04 or 08
[APP] 6.16:
  Error
          Error code                           1 Byte                 0x96
          Exception code                       1 Byte                 01 or 02 or 03 or 04
[APP] 6.17:
  Error
           Error code                   1 Byte          0x97
           Exception code               1 Byte          01 or 02 or 03 or 04
[APP] 6.18:
  Response
           Function code              1 Byte           0x18
           Byte Count                 2 Bytes
           FIFO Count                 2 Bytes          ≤ 31
           FIFO Value Register        N* x 2 Bytes
          *N = FIFO Count
  Error
           Error code                 1 Byte          0x98
           Exception code             1 Byte          01 or 02 or 03 or 04
[APP] 6.19:
  Error
           Function code               1 Byte       0xAB :
                                                    Fc 0x2B + 0x80
           Exception code              1 Byte       01 or 02 or 03 or 04
[APP] 6.21:
          Exception code              1 Byte        01 or 02 or 03 or 04
-/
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

/- Modbus text (verbatim):
[APP] 6.1:
          *N = Quantity of Outputs / 8, if the remainder is different of 0 ⇒ N = N+1
  Error
            Function code                           1 Byte                     Function code + 0x80
            Exception code                          1 Byte                     01 or 02 or 03 or 04
[APP] 6.2:
  Response
          Function code                    1 Byte           0x02
          Byte count                       1 Byte           N*
          Input Status                     N* x 1 Byte
          *N = Quantity of Inputs / 8 if the remainder is different of 0 ⇒ N = N+1
  Error
          Error code                       1 Byte         0x82
          Exception code                   1 Byte         01 or 02 or 03 or 04
[APP] 6.3:
  Response
           Function code               1 Byte            0x03
           Byte count                  1 Byte            2 x N*
           Register value              N* x 2 Bytes
          *N = Quantity of Registers
  Error
           Error code                  1 Byte            0x83
           Exception code              1 Byte            01 or 02 or 03 or 04
[APP] 6.4:
  Error
           Error code                              1 Byte                   0x84
           Exception code                          1 Byte                   01 or 02 or 03 or 04
[APP] 6.5:
  Error
          Error code                 1 Byte           0x85
          Exception code             1 Byte           01 or 02 or 03 or 04
[APP] 6.6:
  Error
           Error code                             1 Byte                   0x86
           Exception code                         1 Byte                   01 or 02 or 03 or 04
[APP] 6.11:
  Error
           Error code                 1 Byte            0x8F
           Exception code             1 Byte            01 or 02 or 03 or 04
[APP] 6.12:
  Error
           Error code                             1 Byte                 0x90
           Exception code                         1 Byte                 01 or 02 or 03 or 04
[APP] 6.14:
          Sub-Req. x, Record Number          2 Bytes         0x0000 to 0x270F
          Sub-Req. x, Record Length          2 Bytes         N
          Sub-Req. x+1, ...
  Response
          Function code                      1 Byte          0x14
          Resp. data Length                  1 Byte          0x07 to 0xF5
          Sub-Req. x, File Resp. length      1 Byte          0x07 to 0xF5
          Sub-Req. x, Reference Type         1 Byte          6
          Sub-Req. x, Record Data           N x 2 Bytes
          Sub-Req. x+1, ...
  Error
          Error code                         1 Byte          0x94
          Exception code                     1 Byte          01 or 02 or 03 or 04 or
                                                             08
[APP] 6.15:
  Error
          Error code                        1 Byte        0x95
          Exception code                    1 Byte        01 or 02 or 03 or 04 or 08
[APP] 6.16:
  Error
          Error code                           1 Byte                 0x96
          Exception code                       1 Byte                 01 or 02 or 03 or 04
[APP] 6.17:
  Error
           Error code                   1 Byte          0x97
           Exception code               1 Byte          01 or 02 or 03 or 04
[APP] 6.18:
  Response
           Function code              1 Byte           0x18
           Byte Count                 2 Bytes
           FIFO Count                 2 Bytes          ≤ 31
           FIFO Value Register        N* x 2 Bytes
          *N = FIFO Count
  Error
           Error code                 1 Byte          0x98
           Exception code             1 Byte          01 or 02 or 03 or 04
[APP] 6.19:
  Error
           Function code               1 Byte       0xAB :
                                                    Fc 0x2B + 0x80
           Exception code              1 Byte       01 or 02 or 03 or 04
[APP] 6.21:
          Exception code              1 Byte        01 or 02 or 03 or 04
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
[APP] 7:
                                             on the server device.
  0A     GATEWAY PATH UNAVAILABLE            Specialized use in conjunction with gateways,
                                             indicates that the gateway was unable to allocate
                                             an internal communication path from the input port
                                             to the output port for processing the request.
                                             Usually means that the gateway is misconfigured
                                             or overloaded.
  0B     GATEWAY     TARGET         DEVICE   Specialized use in conjunction with gateways,
         FAILED TO RESPOND                   indicates that no response was obtained from the
                                             target device. Usually means that the device is not
                                             present on the network.
[TCP] 4.4.2.2:
       In case of no more transactions available, the server builds a MODBUS exception
       response (Exception code 6 : Server Busy).
-/
/-- The exception codes a server may give for a request with function code
`fc`; `fileReference` says the request is a file function whose every
reference type is 6.
* The function's "Error" row ([APP] 6.1-6.21, `functionExceptions`). A
  user-defined function has no row ([APP] 5).
* 06 for any request: "In case of no more transactions available, the
  server builds a MODBUS exception response (Exception code 6 : Server
  Busy)" ([TCP] 4.4.2.2), and while the server "is engaged in processing a
  long-duration program command" ([APP] 7).
* 0A and 0B for any request: "Specialized use in conjunction with
  gateways" ([APP] 7), and a client cannot tell that no gateway is on the
  path.
* 08 only with "function codes 20 and 21 and reference type 6" ([APP] 7).
* 05, "Specialized use in conjunction with programming commands"
  ([APP] 7): no Error row of [APP] 6 lists it, so only a user-defined
  function can be such a command. -/
def exceptionAllowed (fc : Nat) (fileReference : Bool) (x : ExceptionCode) : Bool :=
  match x with
  | .serverDeviceBusy | .gatewayPathUnavailable | .gatewayTargetDeviceFailedToRespond => true
  | .memoryParityError => fileReference
  | x => category fc != .publicAssigned || decide (x ∈ functionExceptions fc)

/-! ## Diagnostics sub-functions ([APP] 6.8, 6.8.1) -/

/- Modbus text (verbatim):
[APP] 6.8.1:
  Sub-function code         Name
  Hex        Dec
  00         00             Return Query Data
  01         01             Restart Communications Option
  02         02             Return Diagnostic Register
  03         03             Change ASCII Input Delimiter
  04         04             Force Listen Only Mode
             05.. 09        RESERVED
  0A         10             Clear Counters and Diagnostic Register
  0B         11             Return Bus Message Count
  0C         12             Return Bus Communication Error Count
  0D         13             Return Bus Exception Error Count
  0E         14             Return Server Message Count
  0F         15             Return Server No Response Count
  10         16             Return Server NAK Count
  11         17             Return Server Busy Count
  12         18             Return Bus Character Overrun Count
  13         19             RESERVED
  14         20             Clear Overrun Counter and Flag
  N.A.       21 ... 65535   RESERVED
[APP] 6.8.1:
  11 (0B Hex) Return Bus Message Count
  The response data field returns the quantity of messages that the remote device has detected
  on the communications system since its last restart, clear counters operation, or power –up.
         Sub-function          Data Field (Request)      Data Field (Response)
         00 0B                 00 00                     Total Message Count
[APP] 6.10:
  6.10   12 (0x0C) Get Comm Event Log (Serial Line only)
  This function code is used to get a status word, event count, message count, and a field of
  event bytes from the remote device.
  The status word and event counts are identical to that returned by the Get Communications
  Event Counter function (11, 0B hex).
  The message counter contains the quantity of messages processed by the remote device
  since its last restart, clear counters operation, or power –up. This count is identical to that
  returned by the Diagnostic function (code 08), sub-function Return Bus Message Count (code
  11, 0B hex).
  The event bytes field contains 0-64 bytes, with each byte corresponding to the status of one
  MODBUS send or receive operation for the remote device. The rem ote device enters the
  events into the field in chronological order. Byte 0 is the most recent event. Each new byte
  flushes the oldest byte from the field.
[APP] 6.8.1:
  12 (0C Hex) Return Bus Communication Error Count
  The response data field returns the quantity of CRC errors encountered by the remote device
  since its last restart, clear counters operation, or power –up.
          Sub-function             Data Field (Request)    Data Field (Response)
          00 0C                    00 00                   CRC Error Count
[APP] 6.8.1:
  13 (0D Hex) Return Bus Exception Error Count
  The response data field returns the quantity of MODBUS exception responses returned by the
  remote device since its last restart, clear counters operation, or power–up.
  Exception responses are described and listed in section 7 .
         Sub-function            Data Field (Request)     Data Field (Response)
         00 0D                   00 00                    Exception Error Count
  14 (0E Hex) Return Server Message Count
  The response data field returns the quantity of messages addressed to the remote device, or
  broadcast, that the remote device has processed since its last restart, clear counters
  operation, or power–up.
         Sub-function            Data Field (Request)     Data Field (Response)
         00 0E                   00 00                    Server Message Count
[APP] 6.8.1:
  15 (0F Hex) Return Server No Response Count
[APP] 6.8.1:
  16 (10 Hex) Return Server NAK Count
  The response data field returns the quantity of messages addressed to the remote device for
  which it returned a Negative Acknowledge (NAK) exception response, since its last restart,
  clear counters operation, or power–up. Exception responses are described and listed in
  section 7 .
         Sub-function          Data Field (Request)    Data Field (Response)
         00 10                 00 00                   Server NAK Count
[APP] 6.8.1:
  17 (11 Hex) Return Server Busy Count
  The response data field returns the quantity of messages addressed to the remote device for
  which it returned a Server Device Busy exception response, since its last restart, clear
  counters operation, or power–up.
         Sub-function          Data Field (Request)    Data Field (Response)
         00 11                 00 00                   Server Device Busy Count
[APP] 6.8.1:
  18 (12 Hex) Return Bus Character Overrun Count
  The response data field returns the quantity of messages addressed to the remote device that
  it could not handle due to a character overrun condition, since it s last restart, clear counters
  operation, or power–up. A character overrun is caused by data characters arriving at the port
  faster than they can be stored, or by the loss of a character due to a hardware malfunction.
          Sub-function          Data Field (Request)      Data Field (Response)
          00 12                 00 00                     Server Character Overrun Count
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (sub-function code of a counter, accessor).
-/
def DiagCounter.code : DiagCounter → Nat
  | .busMessage => 0x0B
  | .busCommunicationError => 0x0C
  | .busExceptionError => 0x0D
  | .serverMessage => 0x0E
  | .serverNoResponse => 0x0F
  | .serverNak => 0x10
  | .serverBusy => 0x11
  | .busCharacterOverrun => 0x12

/- Modbus text (verbatim):
[APP] 6.8.1:
  Sub-function code         Name
  Hex        Dec
  00         00             Return Query Data
  01         01             Restart Communications Option
  02         02             Return Diagnostic Register
  03         03             Change ASCII Input Delimiter
  04         04             Force Listen Only Mode
             05.. 09        RESERVED
  0A         10             Clear Counters and Diagnostic Register
  0B         11             Return Bus Message Count
  0C         12             Return Bus Communication Error Count
  0D         13             Return Bus Exception Error Count
  0E         14             Return Server Message Count
  0F         15             Return Server No Response Count
  10         16             Return Server NAK Count
  11         17             Return Server Busy Count
  12         18             Return Bus Character Overrun Count
  13         19             RESERVED
  14         20             Clear Overrun Counter and Flag
  N.A.       21 ... 65535   RESERVED
[APP] Annex A:
  Annex A (Informative): MODBUS RESERVED FUNCTION CODES, SUBCODES
  AND MEI TYPES
  The following function codes and subcodes shall not be part of this published Specification
  and these function codes and subcodes are specifically reserved. The format is function
  code/subcode or just function code where all the subcodes (0-255) are reserved: 8/19; 8/21-
  65535, 9, 10, 13, 14, 41, 42, 90, 91, 125, 126 and 127.
-/
/-- The defined sub-function codes. "05.. 09 RESERVED", "13 19 RESERVED",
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (sub-function code, accessor).
-/
def DiagSub.code : DiagSub → Nat
  | .returnQueryData => 0x00
  | .restartCommunications => 0x01
  | .returnDiagnosticRegister => 0x02
  | .changeAsciiInputDelimiter => 0x03
  | .forceListenOnly => 0x04
  | .clearCountersAndDiagnosticRegister => 0x0A
  | .counter c => c.code
  | .clearOverrunCounterAndFlag => 0x14

/- Modbus text (verbatim):
[APP] 6.8.1:
  6.8.1    Sub-function codes supported by the serial line devices
  Here the list of sub-function codes supported by the serial line devices. Each sub -function
  code is then listed with an example of the data field contents that would apply for that
  diagnostic.
-/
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

/- Modbus text (verbatim):
[APP] 6.8.1:
  6.8.1    Sub-function codes supported by the serial line devices
  Here the list of sub-function codes supported by the serial line devices. Each sub -function
  code is then listed with an example of the data field contents that would apply for that
  diagnostic.
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (sub-function of a decoded Diagnostics request, accessor).
-/
def DiagRequest.sub : DiagRequest → DiagSub
  | .returnQueryData _ => .returnQueryData
  | .restartCommunications _ => .restartCommunications
  | .returnDiagnosticRegister => .returnDiagnosticRegister
  | .changeAsciiInputDelimiter _ => .changeAsciiInputDelimiter
  | .forceListenOnly => .forceListenOnly
  | .clearCountersAndDiagnosticRegister => .clearCountersAndDiagnosticRegister
  | .counter c => .counter c
  | .clearOverrunCounterAndFlag => .clearOverrunCounterAndFlag

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (the two bytes 00 00, a constant).
-/
def zz : Bytes := [0x00, 0x00]

/- Modbus text (verbatim):
[APP] 6.8.1:
  6.8.1    Sub-function codes supported by the serial line devices
  Here the list of sub-function codes supported by the serial line devices. Each sub -function
  code is then listed with an example of the data field contents that would apply for that
  diagnostic.
[APP] 6.8.1:
  00 Return Query Data
  The data passed in the request data field is to be returned (looped back) in the response. The
  entire response message should be identical to the request.
          Sub-function        Data Field (Request)        Data Field (Response)
          00 00               Any                         Echo Request Data
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (request data of a decoded Diagnostics request, accessor).
-/
def DiagRequest.data : DiagRequest → Bytes
  | .returnQueryData d => d
  | .restartCommunications cl => if cl then [0xFF, 0x00] else zz
  | .changeAsciiInputDelimiter c => [c, 0x00]
  | _ => zz

/-! ## Requests ([APP] 6) -/

/- Modbus text (verbatim):
[APP] 6.14:
  6.14   20 (0x14) Read File Record
  This function code is used to perform a file record read. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of
  registers.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can read multiple groups of references. The groups can be separating (non -
  contiguous), but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes:
       The reference type: 1 byte (must be specified as 6)
       The File number: 2 bytes
       The starting record number within the file: 2 bytes
       The length of the record to be read: 2 bytes.
[APP] 6.15:
  6.15   21 (0x15) Write File Record
  This function code is used to perform a file record write. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of the
  number of 16-bit words.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can write multiple groups of references. The groups can be separate, i.e. n on–
  contiguous, but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes plus the data:
           The reference type: 1 byte (must be specified as 6)
           The file number: 2 bytes
           The starting record number within the file: 2 bytes
           The length of the record to be written: 2 bytes
           The data to be written: 2 bytes per register.
-/
/-- A Read File Record sub-request: "The reference type: 1 byte (must be
specified as 6)", "The File number: 2 bytes", "The starting record number
within the file: 2 bytes", "The length of the record to be read: 2 bytes"
([APP] 6.14). The reference type is kept as sent: [APP] figure 24 checks it
with the addresses (exception 02). -/
structure FileReadSub where
  refType : Byte
  fileNumber : Nat
  recordNumber : Nat
  recordLength : Nat
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[APP] 6.15:
  6.15   21 (0x15) Write File Record
  This function code is used to perform a file record write. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of the
  number of 16-bit words.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can write multiple groups of references. The groups can be separate, i.e. n on–
  contiguous, but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes plus the data:
           The reference type: 1 byte (must be specified as 6)
           The file number: 2 bytes
           The starting record number within the file: 2 bytes
           The length of the record to be written: 2 bytes
           The data to be written: 2 bytes per register.
[APP] 6.14:
  6.14   20 (0x14) Read File Record
  This function code is used to perform a file record read. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of
  registers.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can read multiple groups of references. The groups can be separating (non -
  contiguous), but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes:
       The reference type: 1 byte (must be specified as 6)
       The File number: 2 bytes
       The starting record number within the file: 2 bytes
       The length of the record to be read: 2 bytes.
-/
/-- A Write File Record sub-request: the same header "plus the data ... 2
bytes per register" ([APP] 6.15). The record length is `data.length`. -/
structure FileWriteSub where
  refType : Byte
  fileNumber : Nat
  recordNumber : Nat
  data : List Nat
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[APP] 6.21:
  Request
           Function code                 1 Byte        0x2B
           MEI Type*                     1 Byte        0x0E
           Read Device ID code           1 Byte       01 / 02 / 03 / 04
           Object Id                     1 Byte       0x00 to 0xFF
  * MEI = MODBUS Encapsulated Interface
  Response
           Function code             1 Byte           0x2B
           MEI Type                  1 byte           0x0E
           Read Device ID code       1 Byte          01 / 02 / 03 / 04
           Conformity level          1 Byte           0x01 or 0x02 or 0x03 or
                                                      0x81 or 0x82 or 0x83
           More Follows              1 Byte           00 / FF
           Next Object Id            1 Byte           Object ID number
           Number of objects         1 Byte
           List Of
                   Object ID          1 Byte
                   Object length     1 Byte
                   Object Value      Object length   Depending on the object ID
[APP] 6.21:
      Request parameters description :
      A MODBUS Encapsulated Interface assigned number 14 identifies the Read identification
      request.
      The parameter " Read Device ID code " allows to define four access types :
              01: request to get the basic device identification (stream access)
              02: request to get the regular device identification (str eam access)
              03: request to get the extended device identification (stream access)
              04: request to get one specific identification object (individual access)
      An exception code 03 is sent back in the response if the Read device ID code is illegal.
      In case of a response that does not fit into a single response, several transactions
      (request/response ) must be done. The Object Id byte gives the identification of the first
      object to obtain. For the first transaction, the client must set the Object Id to 0 to obtain
      the beginning of the device identification data. For the following transactions, the client
      must set the Object Id to the value returned by the server in its previous response.
      Remark : An object is indivisible, therefore any object must ha ve a size consistent with
      the size of transaction response.
-/
/-- Read Device ID code ([APP] 6.21): 01 basic, 02 regular, 03 extended
(stream access), 04 one specific object (individual access). -/
inductive ReadDevIdCode where
  | basic | regular | extended | specific
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (byte value of a Read Device ID code, accessor).
-/
def ReadDevIdCode.toNat : ReadDevIdCode → Nat
  | .basic => 1 | .regular => 2 | .extended => 3 | .specific => 4

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (Read Device ID code of a byte, accessor).
-/
def ReadDevIdCode.ofNat? : Nat → Option ReadDevIdCode
  | 1 => some .basic | 2 => some .regular | 3 => some .extended
  | 4 => some .specific | _ => none

/- Modbus text (verbatim):
[APP] 6.21:
  6.21    43 / 14 (0x2B / 0x0E) Read Device Identification
  This function code allows reading the identification and additional information relative to the
  physical and functional description of a remote device, only.
  The Read Device Identification interface is modeled as an address space composed of a set
  of addressable data elements. The data elements are called objects and an object Id identifies
  them.
  The interface consists of 3 categories of objects :
      ▪ Basic Device Identification. All objects of this category are mandatory : VendorName,
         Product code, and revision number.
      ▪ Regular Device Identification. In addition to Basic data objects, the device provides
         additional and optional identification and description data objects. All of the objects of
         this category are defined in the standard but their implementation is optional .
      ▪ Extended Device Identification. In addition to regular data objects, the device provides
         additional and optional identification and description private data about the physical
         device itself. All of these data are device dependent.
-/
/-- The category of an object id ([APP] 6.21 table): 0x00-0x02 basic (1),
0x03-0x7F regular (2), 0x80-0xFF extended (3). -/
def objCategory (id : Nat) : Nat := if id ≤ 0x02 then 1 else if id ≤ 0x7F then 2 else 3

/- Modbus text (verbatim):
[APP] 6.21:
      Request parameters description :
      A MODBUS Encapsulated Interface assigned number 14 identifies the Read identification
      request.
      The parameter " Read Device ID code " allows to define four access types :
              01: request to get the basic device identification (stream access)
              02: request to get the regular device identification (str eam access)
              03: request to get the extended device identification (stream access)
              04: request to get one specific identification object (individual access)
      An exception code 03 is sent back in the response if the Read device ID code is illegal.
      In case of a response that does not fit into a single response, several transactions
      (request/response ) must be done. The Object Id byte gives the identification of the first
      object to obtain. For the first transaction, the client must set the Object Id to 0 to obtain
      the beginning of the device identification data. For the following transactions, the client
      must set the Object Id to the value returned by the server in its previous response.
      Remark : An object is indivisible, therefore any object must ha ve a size consistent with
      the size of transaction response.
-/
/-- The identification level a stream access asks for: "01: request to get
the basic device identification", 02 regular, 03 extended ([APP] 6.21). -/
def ReadDevIdCode.level : ReadDevIdCode → Nat
  | .basic => 1 | .regular => 2 | .extended => 3 | .specific => 0

/- Modbus text (verbatim):
[APP] 5:
  Public Function Codes
     • Are well defined function codes ,
     • guaranteed to be unique,
     • validated by the MODBUS.org community,
     • publicly documented
     • have available conformance test,
     • includes both defined public assigned function codes as well as unassigned function
         codes reserved for future use.
  User-Defined Function Codes
     • there are two ranges of user-defined function codes, i.e. 65 to 72 and from 100 to 110
         decimal.
     • user can select and implement a function code that is not supported by the
         specification.
     • there is no guarantee that the use of the selected function code will be unique
     • if the user wants to re-position the functionality as a public function code, he must
         initiate an RFC to introduce the change into the public category and to have a new
         public function code assigned.
     • MODBUS Organization, Inc expressly reserves the right to develop the proposed RFC.
  Reserved Function Codes
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes
-/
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
  /-- A user-defined function code, 65-72 or 100-110 ([APP] 5). Its data is
  opaque. Unassigned public codes are reserved for future use, and the
  reserved codes of [APP] Annex A are "not available for public use"; neither
  is a request. -/
  | other (fc : Nat) (data : Bytes)
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (function code of a request, accessor).
-/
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

/- Modbus text (verbatim):
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
-/
/-- Memory Parity Error is specific to file functions 20 and 21 with
reference type 6 ([APP] section 7). -/
def Request.usesFileExceptions : Request → Bool
  | .readFileRecord subs => subs.all (fun s => s.refType == 6)
  | .writeFileRecord subs => subs.all (fun s => s.refType == 6)
  | _ => false

/- Modbus text (verbatim):
[APP] 6.1:
          *N = Quantity of Outputs / 8, if the remainder is different of 0 ⇒ N = N+1
  Error
            Function code                           1 Byte                     Function code + 0x80
            Exception code                          1 Byte                     01 or 02 or 03 or 04
[APP] 6.2:
  Response
          Function code                    1 Byte           0x02
          Byte count                       1 Byte           N*
          Input Status                     N* x 1 Byte
          *N = Quantity of Inputs / 8 if the remainder is different of 0 ⇒ N = N+1
  Error
          Error code                       1 Byte         0x82
          Exception code                   1 Byte         01 or 02 or 03 or 04
[APP] 6.3:
  Response
           Function code               1 Byte            0x03
           Byte count                  1 Byte            2 x N*
           Register value              N* x 2 Bytes
          *N = Quantity of Registers
  Error
           Error code                  1 Byte            0x83
           Exception code              1 Byte            01 or 02 or 03 or 04
[APP] 6.4:
  Error
           Error code                              1 Byte                   0x84
           Exception code                          1 Byte                   01 or 02 or 03 or 04
[APP] 6.5:
  Error
          Error code                 1 Byte           0x85
          Exception code             1 Byte           01 or 02 or 03 or 04
[APP] 6.6:
  Error
           Error code                             1 Byte                   0x86
           Exception code                         1 Byte                   01 or 02 or 03 or 04
[APP] 6.11:
  Error
           Error code                 1 Byte            0x8F
           Exception code             1 Byte            01 or 02 or 03 or 04
[APP] 6.12:
  Error
           Error code                             1 Byte                 0x90
           Exception code                         1 Byte                 01 or 02 or 03 or 04
[APP] 6.14:
          Sub-Req. x, Record Number          2 Bytes         0x0000 to 0x270F
          Sub-Req. x, Record Length          2 Bytes         N
          Sub-Req. x+1, ...
  Response
          Function code                      1 Byte          0x14
          Resp. data Length                  1 Byte          0x07 to 0xF5
          Sub-Req. x, File Resp. length      1 Byte          0x07 to 0xF5
          Sub-Req. x, Reference Type         1 Byte          6
          Sub-Req. x, Record Data           N x 2 Bytes
          Sub-Req. x+1, ...
  Error
          Error code                         1 Byte          0x94
          Exception code                     1 Byte          01 or 02 or 03 or 04 or
                                                             08
[APP] 6.15:
  Error
          Error code                        1 Byte        0x95
          Exception code                    1 Byte        01 or 02 or 03 or 04 or 08
[APP] 6.16:
  Error
          Error code                           1 Byte                 0x96
          Exception code                       1 Byte                 01 or 02 or 03 or 04
[APP] 6.17:
  Error
           Error code                   1 Byte          0x97
           Exception code               1 Byte          01 or 02 or 03 or 04
[APP] 6.18:
  Response
           Function code              1 Byte           0x18
           Byte Count                 2 Bytes
           FIFO Count                 2 Bytes          ≤ 31
           FIFO Value Register        N* x 2 Bytes
          *N = FIFO Count
  Error
           Error code                 1 Byte          0x98
           Exception code             1 Byte          01 or 02 or 03 or 04
[APP] 6.19:
  Error
           Function code               1 Byte       0xAB :
                                                    Fc 0x2B + 0x80
           Exception code              1 Byte       01 or 02 or 03 or 04
[APP] 6.21:
          Exception code              1 Byte        01 or 02 or 03 or 04
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
[APP] 7:
                                             on the server device.
  0A     GATEWAY PATH UNAVAILABLE            Specialized use in conjunction with gateways,
                                             indicates that the gateway was unable to allocate
                                             an internal communication path from the input port
                                             to the output port for processing the request.
                                             Usually means that the gateway is misconfigured
                                             or overloaded.
  0B     GATEWAY     TARGET         DEVICE   Specialized use in conjunction with gateways,
         FAILED TO RESPOND                   indicates that no response was obtained from the
                                             target device. Usually means that the device is not
                                             present on the network.
[TCP] 4.4.2.2:
       In case of no more transactions available, the server builds a MODBUS exception
       response (Exception code 6 : Server Busy).
-/
/-- The exception codes a server may give in answer to `req`
(`exceptionAllowed`). -/
def Request.raises (req : Request) (x : ExceptionCode) : Bool :=
  exceptionAllowed req.functionCode req.usesFileExceptions x

/- Modbus text (verbatim):
[APP] 5:
  Public Function Codes
     • Are well defined function codes ,
     • guaranteed to be unique,
     • validated by the MODBUS.org community,
     • publicly documented
     • have available conformance test,
     • includes both defined public assigned function codes as well as unassigned function
         codes reserved for future use.
  User-Defined Function Codes
     • there are two ranges of user-defined function codes, i.e. 65 to 72 and from 100 to 110
         decimal.
     • user can select and implement a function code that is not supported by the
         specification.
     • there is no guarantee that the use of the selected function code will be unique
     • if the user wants to re-position the functionality as a public function code, he must
         initiate an RFC to introduce the change into the public category and to have a new
         public function code assigned.
     • MODBUS Organization, Inc expressly reserves the right to develop the proposed RFC.
  Reserved Function Codes
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes
[APP] Annex A:
  Annex A (Informative): MODBUS RESERVED FUNCTION CODES, SUBCODES
  AND MEI TYPES
  The following function codes and subcodes shall not be part of this published Specification
  and these function codes and subcodes are specifically reserved. The format is function
  code/subcode or just function code where all the subcodes (0-255) are reserved: 8/19; 8/21-
  65535, 9, 10, 13, 14, 41, 42, 90, 91, 125, 126 and 127.
[APP] 6.19:
  Function Code 43 and its MEI Type 14 for Device Identification is one of two Encapsulated
  Interface Transport currently available in this Specification. The following function codes and
  MEI Types shall not be part of this published Specificati on and these function codes and MEI
  Types are specifically reserved: 43/0-12 and 43/15-255.
[APP] Annex A:
  The following function codes and MEI Types shall not be part of this published Specification
  and these function codes and MEI Types are specifically reserved: 43/0 -12 and 43/15-255.
  In this Specification, a User Defined Function code having the same or similar result as the
  Encapsulated Interface Transport is not supported.
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
[APP] 6.8.2:
                                                                          YES
                            ExceptionCode = 01
                                                     NO
                                                                 Data Value == OK
[APP] 6.21:
      Request parameters description :
      A MODBUS Encapsulated Interface assigned number 14 identifies the Read identification
      request.
      The parameter " Read Device ID code " allows to define four access types :
              01: request to get the basic device identification (stream access)
              02: request to get the regular device identification (str eam access)
              03: request to get the extended device identification (stream access)
              04: request to get one specific identification object (individual access)
      An exception code 03 is sent back in the response if the Read device ID code is illegal.
      In case of a response that does not fit into a single response, several transactions
      (request/response ) must be done. The Object Id byte gives the identification of the first
      object to obtain. For the first transaction, the client must set the Object Id to 0 to obtain
      the beginning of the device identification data. For the following transactions, the client
      must set the Object Id to the value returned by the server in its previous response.
      Remark : An object is indivisible, therefore any object must ha ve a size consistent with
      the size of transaction response.
-/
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
  /-- A reserved function code: "Function Codes currently used by some
  companies for legacy products and that are not available for public use"
  ([APP] 5); "9, 10, 13, 14, 41, 42, 90, 91, 125, 126 and 127 ... shall not
  be part of this published Specification" ([APP] Annex A). -/
  | reservedFunctionCode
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

/- Modbus text (verbatim):
[APP] 6.1:
     Request
               Function code                1 Byte          0x01
               Starting Address             2 Bytes         0x0000 to 0xFFFF
               Quantity of coils            2 Bytes         1 to 2000 (0x7D0)
[APP] 6.2:
  Request
          Function code                    1 Byte           0x02
          Starting Address                 2 Bytes          0x0000 to 0xFFFF
          Quantity of Inputs               2 Bytes          1 to 2000 (0x7D0)
-/
def readBitsReq (d : Bytes) (mk : Nat → Nat → Request) : Except RequestError Request :=
  match d with
  | [a1, a0, q1, q0] =>
      let q := be16 q1 q0
      if 1 ≤ q ∧ q ≤ 0x07D0 then .ok (mk (be16 a1 a0) q) else .error .quantityOutOfRange
  | _ => .error .lengthMismatch

/- Modbus text (verbatim):
[APP] 6.3:
  Request
           Function code               1 Byte            0x03
           Starting Address            2 Bytes           0x0000 to 0xFFFF
           Quantity of Registers       2 Bytes           1 to 125 (0x7D)
-/
def readRegsReq (d : Bytes) (mk : Nat → Nat → Request) : Except RequestError Request :=
  match d with
  | [a1, a0, q1, q0] =>
      let q := be16 q1 q0
      if 1 ≤ q ∧ q ≤ 0x007D then .ok (mk (be16 a1 a0) q) else .error .quantityOutOfRange
  | _ => .error .lengthMismatch

/- Modbus text (verbatim):
[APP] 6.14:
  6.14   20 (0x14) Read File Record
  This function code is used to perform a file record read. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of
  registers.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can read multiple groups of references. The groups can be separating (non -
  contiguous), but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes:
       The reference type: 1 byte (must be specified as 6)
       The File number: 2 bytes
       The starting record number within the file: 2 bytes
       The length of the record to be read: 2 bytes.
[APP] 6.15:
  6.15   21 (0x15) Write File Record
  This function code is used to perform a file record write. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of the
  number of 16-bit words.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can write multiple groups of references. The groups can be separate, i.e. n on–
  contiguous, but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes plus the data:
           The reference type: 1 byte (must be specified as 6)
           The file number: 2 bytes
           The starting record number within the file: 2 bytes
           The length of the record to be written: 2 bytes
           The data to be written: 2 bytes per register.
-/
def parseReadSubs : Bytes → Option (List FileReadSub)
  | r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest =>
      (parseReadSubs rest).map
        ({ refType := r, fileNumber := be16 f1 f0, recordNumber := be16 n1 n0,
           recordLength := be16 l1 l0 } :: ·)
  | [] => some []
  | _ => none

/- Modbus text (verbatim):
[APP] 6.14:
  6.14   20 (0x14) Read File Record
  This function code is used to perform a file record read. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of
  registers.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can read multiple groups of references. The groups can be separating (non -
  contiguous), but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes:
       The reference type: 1 byte (must be specified as 6)
       The File number: 2 bytes
       The starting record number within the file: 2 bytes
       The length of the record to be read: 2 bytes.
[APP] 6.15:
  6.15   21 (0x15) Write File Record
  This function code is used to perform a file record write. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of the
  number of 16-bit words.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can write multiple groups of references. The groups can be separate, i.e. n on–
  contiguous, but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes plus the data:
           The reference type: 1 byte (must be specified as 6)
           The file number: 2 bytes
           The starting record number within the file: 2 bytes
           The length of the record to be written: 2 bytes
           The data to be written: 2 bytes per register.
-/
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

/- Modbus text (verbatim):
[APP] 6.14:
  The quantity of registers to be read, combined with all other fields in the expected response,
  must not exceed the allowable length of the MODBUS PDU : 253 bytes.
  The normal response is a series of ‘sub-responses’, one for each ‘sub-request’. The byte
  count field is the total combined count of bytes in all ‘sub -responses’. In addition, each ‘sub-
  response’ contains a field that shows its own byte count.
  Request
          Function code                         1 Byte               0x14
          Byte Count                            1 Byte               0x07 to 0xF5 bytes
          Sub-Req. x, Reference Type            1 Byte               06
          Sub-Req. x, File Number               2 Bytes              0x0001 to 0xFFFF
[APP] 6.15:
  The quantity of registers to be written, combined with all other fields in the request, must not
  exceed the allowable length of the MODBUS PDU : 253bytes.
  The normal response is an echo of the request.
  Request
          Function code                               1 Byte               0x15
          Request data length                         1 Byte               0x09 to 0xFB
          Sub-Req. x, Reference Type                  1 Byte               06
          Sub-Req. x, File Number                     2 Bytes              0x0001 to 0xFFFF
          Sub-Req. x, Record Number                   2 Bytes              0x0000 to 0x270F
-/
/-- Size of the normal response a Read File Record request calls for: function
code, data length, then per sub-request the file response length, the
reference type and 2N bytes ([APP] 6.14). -/
def readFileResponseSize (subs : List FileReadSub) : Nat :=
  2 + (subs.map fun s => 2 + 2 * s.recordLength).sum

/- Modbus text (verbatim):
[APP] 4.5, Figure 9:
                                               Wait for a MB
                                               indication                           [Receive MB indication]

                                                                       Validate function
                                                                       code

                                                               [invalid]
                                      ExeptionCode = 1

                                                                                     [valid]

                                                                              Validate data
                                                                              Address

                                      ExceptionCode = 2        [invalid]

                                                                                    [valid]

                                                                             Validate data
                                                                             value

                                                                 [invalid]
                                      ExceptionCode = 3

                                                                                      [valid]

                                                                              Execute MB
                                                                              function

                                    ExceptionCode = 4, 5, 6       [invalid]

                                                                                     [valid]
                   Send Modbus
                    Exception
                                                                           Send Modbus
                     Response
                                                                           Response

                         Figure 9   MODBUS Transaction state diagram
[APP] 4.1:
  The MODBUS application data unit is built by the client that initiates a MODBUS transaction.
  The function indicates to the server what kind of action to perform. The MODBUS application
  protocol establishes the format of a request initiated by a client.
  The function code field of a MODBUS data unit is coded in one byte. Valid codes are in the
  range of 1 ... 255 decimal (the range 128 – 255 is reserved and used for exception
  responses). When a message is sent from a Client to a Server device the function code field
  tells the server what kind of action to perform. Function code "0" is not valid.
  Sub-function codes are added to some function codes to define multiple actions.
  The data field of messages sent from a client to server devices contains additional information
  that the server uses to take the action defined by the function code. This can include items
  like discrete and register addresses, the quantity of items to be handled, and the count of
  actual data bytes in the field.
  The data field may be nonexistent (of zero length) in certain kinds of requests, in this case the
  server does not require any additional information. The function code alone specifies the
  action.
  If no error occurs related to the MODBUS function requested in a properly received MODBUS
  ADU the data field of a response from a server to a client contains the data requested. If an
  error related to the MODBUS function requested occurs, the field contains an exception code
  that the server application can use to determine the next action to be taken.
  For example a client can read the ON / OFF states of a group of discrete outputs or inputs or
  it can read/write the data contents of a group of registers.
  When the server responds to the client, it uses the function code field to indicate either a
  normal (error-free) response or that some kind of error occurred (called an exception
  response). For a normal response, the server simply echoes to the request the original
  function code.
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
-/
/-- Byte layout and data-value checks from the [APP] section 6 diagrams.
Fixed address constraints follow in `decodeRequest`; device-map checks
belong to `AddressOk`. -/
def decodeRequestFields (pdu : Bytes) : Except RequestError Request :=
  match pdu with
  | [] => .error .empty
  | fcb :: d =>
    if pdu.length > maxPduLength then .error .pduTooLong else
    let fc := fcb.val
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
            else if bc.val ≠ ceil8 q then .error .byteCountMismatch
            else if vals.length ≠ bc.val then .error .lengthMismatch
            else .ok (.writeMultipleCoils (be16 a1 a0) ((unpackBits vals).take q))
        | _ => .error .lengthMismatch
    | 0x10 =>
        match d with
        | a1 :: a0 :: q1 :: q0 :: bc :: vals =>
            let q := be16 q1 q0
            if ¬ (1 ≤ q ∧ q ≤ 0x007B) then .error .quantityOutOfRange
            else if bc.val ≠ 2 * q then .error .byteCountMismatch
            else if vals.length ≠ bc.val then .error .lengthMismatch
            else match regsOf vals with
              | some vs => .ok (.writeMultipleRegisters (be16 a1 a0) vs)
              | none => .error .lengthMismatch
        | _ => .error .lengthMismatch
    | 0x11 => if d = [] then .ok .reportServerId else .error .lengthMismatch
    | 0x14 =>
        match d with
        | bc :: rest =>
            if ¬ (0x07 ≤ bc.val ∧ bc.val ≤ 0xF5) then .error .byteCountOutOfRange
            else if rest.length ≠ bc.val then .error .lengthMismatch
            else match parseReadSubs rest with
              | none => .error .byteCountOutOfRange
              | some subs =>
                  if readFileResponseSize subs > 2 + 0xF5 then .error .responseTooLong
                  else .ok (.readFileRecord subs)
        | [] => .error .lengthMismatch
    | 0x15 =>
        match d with
        | bc :: rest =>
            if ¬ (0x09 ≤ bc.val ∧ bc.val ≤ 0xFB) then .error .byteCountOutOfRange
            else if rest.length ≠ bc.val then .error .lengthMismatch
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
            else if bc.val ≠ 2 * wq then .error .byteCountMismatch
            else if vals.length ≠ bc.val then .error .lengthMismatch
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
            if mei.val = 0x0D then .ok (.canopenGeneralReference rest)
            else if mei.val = 0x0E then
              match rest with
              | [code, obj] =>
                  match ReadDevIdCode.ofNat? code.val with
                  | some c => .ok (.readDeviceIdentification c obj.val)
                  | none => .error .illegalReadDevIdCode
              | _ => .error .devIdLengthMismatch
            else .error .reservedMeiType
        | [] => .error .lengthMismatch
    | _ =>
        if category fc = .publicUnassigned then .error .unassignedFunctionCode
        else if category fc = .reserved then .error .reservedFunctionCode
        else .ok (.other fc d)

/- Modbus text (verbatim):
[APP] 4.4:
  The MODBUS application protocol defines precisely PDU addressing rules.
                   In a MODBUS PDU each data is addressed from 0 to 65535.
  It also defines clearly a MODBUS data model composed of 4 blocks that comprises several
  elements numbered from 1 to n.
    In the MODBUS data Model each element within a data block is numbered from 1 to n.
  Afterwards the MODBUS data model has to be bound to the device application ( IEC -61131
  object, or other application model).
  The pre-mapping between the MODBUS data model and the device application is totally
  vendor device specific.
[APP] 6.14:
  6.14   20 (0x14) Read File Record
  This function code is used to perform a file record read. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of
  registers.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can read multiple groups of references. The groups can be separating (non -
  contiguous), but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes:
       The reference type: 1 byte (must be specified as 6)
       The File number: 2 bytes
       The starting record number within the file: 2 bytes
       The length of the record to be read: 2 bytes.
[APP] 6.15:
  6.15   21 (0x15) Write File Record
  This function code is used to perform a file record write. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of the
  number of 16-bit words.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can write multiple groups of references. The groups can be separate, i.e. n on–
  contiguous, but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes plus the data:
           The reference type: 1 byte (must be specified as 6)
           The file number: 2 bytes
           The starting record number within the file: 2 bytes
           The length of the record to be written: 2 bytes
           The data to be written: 2 bytes per register.
-/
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

/- Modbus text (verbatim):
[APP] 4.5, Figure 9:
                                               Wait for a MB
                                               indication                           [Receive MB indication]

                                                                       Validate function
                                                                       code

                                                               [invalid]
                                      ExeptionCode = 1

                                                                                     [valid]

                                                                              Validate data
                                                                              Address

                                      ExceptionCode = 2        [invalid]

                                                                                    [valid]

                                                                             Validate data
                                                                             value

                                                                 [invalid]
                                      ExceptionCode = 3

                                                                                      [valid]

                                                                              Execute MB
                                                                              function

                                    ExceptionCode = 4, 5, 6       [invalid]

                                                                                     [valid]
                   Send Modbus
                    Exception
                                                                           Send Modbus
                     Response
                                                                           Response

                         Figure 9   MODBUS Transaction state diagram
-/
/-- The full device-independent request rules. Value and length checks
precede address checks in the function diagrams; whether the addressed
items exist on a particular device is checked by `AddressOk`
([APP] 4.4, 6.1-6.21, 7). -/
def decodeRequest (pdu : Bytes) : Except RequestError Request :=
  match decodeRequestFields pdu with
  | .error e => .error e
  | .ok req => if req.staticAddressOk then .ok req else .error .addressOutOfRange

/- Modbus text (verbatim):
[APP] 4.2:
  4.2       Data Encoding
  •       MODBUS uses a ‘big-Endian’ representation for addresses and data items. This means
          that when a numerical quantity larger than a single byte is transmitted, the most significant
          byte is sent first. So for example
[APP] 6.11:
  Here is an example of a request to write a series of 10 coils starting at coil 20:
  The request data contents are two bytes: CD 01 hex (1100 1101 0000 0001 binary). The
  binary bits correspond to the outputs in the following way:
  Bit:            1   1   0    0   1    1    0    1   0   0    0    0    0    0   0   1
  Output:         27 26 25 24 23 22 21 20 –               –    –    –    –    –   29 28
  The first byte transmitted (CD hex) addresses outputs 27-20, with the least significant bit
  addressing the lowest output (20) in this set.
  The next byte transmitted (01 hex) addresses outputs 29 -28, with the least significant bit
  addressing the lowest output (28) in this set. Unuse d bits in the last data byte should be zero–
  filled.
-/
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
      [0x0F] ++ u16 a ++ u16 vs.length ++ [Wire.byte (ceil8 vs.length)] ++ packBits vs
  | .writeMultipleRegisters a vs =>
      [0x10] ++ u16 a ++ u16 vs.length ++ [Wire.byte (2 * vs.length)] ++ regsBytes vs
  | .reportServerId => [0x11]
  | .readFileRecord subs =>
      let body := subs.flatMap fun s =>
        [s.refType] ++ u16 s.fileNumber ++ u16 s.recordNumber ++ u16 s.recordLength
      [0x14, Wire.byte body.length] ++ body
  | .writeFileRecord subs =>
      let body := subs.flatMap fun s =>
        [s.refType] ++ u16 s.fileNumber ++ u16 s.recordNumber ++ u16 s.data.length
          ++ regsBytes s.data
      [0x15, Wire.byte body.length] ++ body
  | .maskWriteRegister a n o => [0x16] ++ u16 a ++ u16 n ++ u16 o
  | .readWriteMultipleRegisters rs rq ws vs =>
      [0x17] ++ u16 rs ++ u16 rq ++ u16 ws ++ u16 vs.length
        ++ [Wire.byte (2 * vs.length)] ++ regsBytes vs
  | .readFifoQueue p => [0x18] ++ u16 p
  | .canopenGeneralReference d => [0x2B, 0x0D] ++ d
  | .readDeviceIdentification c o => [0x2B, 0x0E, Wire.byte c.toNat, Wire.byte o]
  | .other fc d => Wire.byte fc :: d

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (name for decodeRequest accepting a PDU).
-/
/-- What a client may send for `req`: any PDU that decodes to exactly `req`.
The only freedom is the padding bits of Write Multiple Coils ([APP] 6.11). -/
def EncodesRequest (req : Request) (pdu : Bytes) : Prop :=
  decodeRequest pdu = .ok req

/- Modbus text (verbatim):
[APP] 6.1:
     Request
               Function code                1 Byte          0x01
               Starting Address             2 Bytes         0x0000 to 0xFFFF
               Quantity of coils            2 Bytes         1 to 2000 (0x7D0)
[APP] 6.2:
  Request
          Function code                    1 Byte           0x02
          Starting Address                 2 Bytes          0x0000 to 0xFFFF
          Quantity of Inputs               2 Bytes          1 to 2000 (0x7D0)
[APP] 6.3:
  Request
           Function code               1 Byte            0x03
           Starting Address            2 Bytes           0x0000 to 0xFFFF
           Quantity of Registers       2 Bytes           1 to 125 (0x7D)
[APP] 6.11:
  6.11    15 (0x0F) Write Multiple Coils
  This function code is used to force each coil in a sequence of coils to either ON or OFF in a
  remote device. The Request PDU specifies the coil references to be forced. Coils are
  addressed starting at zero. Therefore coil numbered 1 is addressed as 0.
  The requested ON/OFF states are specified by contents of the request data field. A logical ' 1'
  in a bit position of the field requests the corresponding output to be ON. A logical '0' requests
  it to be OFF.
  The normal response returns the function code, starting address, and quantity of coils forced.
  Request PDU
           Function code              1 Byte            0x0F
           Starting Address           2 Bytes           0x0000 to 0xFFFF
           Quantity of Outputs        2 Bytes           0x0001 to 0x07B0
           Byte Count                 1 Byte            N*
           Outputs Value              N* x 1 Byte
[APP] 6.11:
       *N = Quantity of Outputs / 8, if the remainder is different of 0 ⇒ N = N+1
  Response PDU
           Function code              1 Byte            0x0F
           Starting Address           2 Bytes           0x0000 to 0xFFFF
           Quantity of Outputs        2 Bytes           0x0001 to 0x07B0
[APP] 6.12:
  Request
            Function code                            1 Byte                0x10
            Starting Address                         2 Bytes               0x0000 to 0xFFFF
            Quantity of Registers                    2 Bytes               0x0001 to 0x007B
            Byte Count                               1 Byte                2 x N*
            Registers Value                          N* x 2 Bytes          value
       *N = Quantity of Registers
  Response
            Function code                            1 Byte                0x10
            Starting Address                         2 Bytes               0x0000 to 0xFFFF
            Quantity of Registers                    2 Bytes               1 to 123 (0x7B)
[APP] 6.14:
  The quantity of registers to be read, combined with all other fields in the expected response,
  must not exceed the allowable length of the MODBUS PDU : 253 bytes.
  The normal response is a series of ‘sub-responses’, one for each ‘sub-request’. The byte
  count field is the total combined count of bytes in all ‘sub -responses’. In addition, each ‘sub-
  response’ contains a field that shows its own byte count.
  Request
          Function code                         1 Byte               0x14
          Byte Count                            1 Byte               0x07 to 0xF5 bytes
          Sub-Req. x, Reference Type            1 Byte               06
          Sub-Req. x, File Number               2 Bytes              0x0001 to 0xFFFF
[APP] 6.15:
  The quantity of registers to be written, combined with all other fields in the request, must not
  exceed the allowable length of the MODBUS PDU : 253bytes.
  The normal response is an echo of the request.
  Request
          Function code                               1 Byte               0x15
          Request data length                         1 Byte               0x09 to 0xFB
          Sub-Req. x, Reference Type                  1 Byte               06
          Sub-Req. x, File Number                     2 Bytes              0x0001 to 0xFFFF
          Sub-Req. x, Record Number                   2 Bytes              0x0000 to 0x270F
[APP] 6.21:
  Request
           Function code                 1 Byte        0x2B
           MEI Type*                     1 Byte        0x0E
           Read Device ID code           1 Byte       01 / 02 / 03 / 04
           Object Id                     1 Byte       0x00 to 0xFF
  * MEI = MODBUS Encapsulated Interface
  Response
           Function code             1 Byte           0x2B
           MEI Type                  1 byte           0x0E
           Read Device ID code       1 Byte          01 / 02 / 03 / 04
           Conformity level          1 Byte           0x01 or 0x02 or 0x03 or
                                                      0x81 or 0x82 or 0x83
           More Follows              1 Byte           00 / FF
           Next Object Id            1 Byte           Object ID number
           Number of objects         1 Byte
           List Of
                   Object ID          1 Byte
                   Object length     1 Byte
                   Object Value      Object length   Depending on the object ID
[APP] 6.17:
  Request
           Function code                1 Byte          0x17
           Read Starting Address        2 Bytes         0x0000 to 0xFFFF
           Quantity to Read             2 Bytes         0x0001 to 0x007D
           Write Starting Address       2 Bytes         0x0000 to 0xFFFF
           Quantity to Write            2 Bytes         0x0001 to 0X0079
           Write Byte Count             1 Byte          2 x N*
           Write Registers Value       N*x 2 Bytes
          *N = Quantity to Write
[APP] 4.1:
  Consequently:
  RS232 / RS485 ADU = 253 bytes + Server address (1 byte) + CRC (2 bytes) = 256 bytes.
  TCP MODBUS ADU = 253 bytes + MBAP (7 bytes) = 260 bytes.
[APP] 5:
  Public Function Codes
     • Are well defined function codes ,
     • guaranteed to be unique,
     • validated by the MODBUS.org community,
     • publicly documented
     • have available conformance test,
     • includes both defined public assigned function codes as well as unassigned function
         codes reserved for future use.
  User-Defined Function Codes
     • there are two ranges of user-defined function codes, i.e. 65 to 72 and from 100 to 110
         decimal.
     • user can select and implement a function code that is not supported by the
         specification.
     • there is no guarantee that the use of the selected function code will be unique
     • if the user wants to re-position the functionality as a public function code, he must
         initiate an RFC to introduce the change into the public category and to have a new
         public function code assigned.
     • MODBUS Organization, Inc expressly reserves the right to develop the proposed RFC.
  Reserved Function Codes
         • Function Codes currently used by some companies for legacy products and that
              are not available for public use.
         • Informative Note: The reader is asked refer to Annex A (Informative) MODBUS
              RESERVED FUNCTION CODES, SUBCODES AND MEI TYPES.
                          127
                                    PUBLIC function codes
-/
/-- The field ranges of the [APP] 6 request tables, field by field: a
16-bit address, the quantity ranges of 6.1-6.4, 6.11, 6.12 and 6.17, 16-bit
register values, the byte count ranges of 6.14 and 6.15 with the 253-byte
PDU of 4.1 (which also bounds Return Query Data, the opaque CANopen data and
user-defined data), and a one-byte Object Id ([APP] 6.21). A user-defined
function code is 65-72 or 100-110 ([APP] 5). The one-byte requests (6.7,
6.9, 6.10, 6.13) have no fields. `decodeRequest_encode` and
`decodeRequest_valid` (`ModbusRoundTrip`) prove that the requests
`decodeRequest` accepts are exactly the valid ones. -/
def Request.FieldsValid : Request → Prop
  | .readCoils a n | .readDiscreteInputs a n => a < 65536 ∧ 1 ≤ n ∧ n ≤ 2000
  | .readHoldingRegisters a n | .readInputRegisters a n => a < 65536 ∧ 1 ≤ n ∧ n ≤ 125
  | .writeSingleCoil a _ => a < 65536
  | .writeSingleRegister a v => a < 65536 ∧ v < 65536
  | .readExceptionStatus | .getCommEventCounter | .getCommEventLog | .reportServerId => True
  | .diagnostics (.returnQueryData x) => x.length % 2 = 0 ∧ x.length ≤ 250
  | .diagnostics _ => True
  | .writeMultipleCoils a vs => a < 65536 ∧ 1 ≤ vs.length ∧ vs.length ≤ 1968
  | .writeMultipleRegisters a vs =>
      a < 65536 ∧ 1 ≤ vs.length ∧ vs.length ≤ 123 ∧ ∀ v ∈ vs, v < 65536
  | .readFileRecord subs =>
      7 ≤ 7 * subs.length ∧ 7 * subs.length ≤ 245 ∧
      2 + (subs.map (fun s => 2 + 2 * s.recordLength)).sum ≤ 247 ∧
      ∀ s ∈ subs, s.fileNumber < 65536 ∧ s.recordNumber < 65536 ∧ s.recordLength < 65536
  | .writeFileRecord subs =>
      let size := (subs.map (fun s => 7 + 2 * s.data.length)).sum
      9 ≤ size ∧ size ≤ 251 ∧
      ∀ s ∈ subs, s.fileNumber < 65536 ∧ s.recordNumber < 65536 ∧
        ∀ v ∈ s.data, v < 65536
  | .maskWriteRegister a n o => a < 65536 ∧ n < 65536 ∧ o < 65536
  | .readWriteMultipleRegisters a n w vs =>
      a < 65536 ∧ 1 ≤ n ∧ n ≤ 125 ∧ w < 65536 ∧
      1 ≤ vs.length ∧ vs.length ≤ 121 ∧ ∀ v ∈ vs, v < 65536
  | .readFifoQueue a => a < 65536
  | .readDeviceIdentification _ o => o < 256
  | .canopenGeneralReference d => d.length ≤ 251
  | .other fc d => ((65 ≤ fc ∧ fc ≤ 72) ∨ (100 ≤ fc ∧ fc ≤ 110)) ∧ d.length ≤ 252

/- Modbus text (verbatim):
[APP] 4.1:
  The MODBUS application data unit is built by the client that initiates a MODBUS transaction.
  The function indicates to the server what kind of action to perform. The MODBUS application
  protocol establishes the format of a request initiated by a client.
  The function code field of a MODBUS data unit is coded in one byte. Valid codes are in the
  range of 1 ... 255 decimal (the range 128 – 255 is reserved and used for exception
  responses). When a message is sent from a Client to a Server device the function code field
  tells the server what kind of action to perform. Function code "0" is not valid.
  Sub-function codes are added to some function codes to define multiple actions.
  The data field of messages sent from a client to server devices contains additional information
  that the server uses to take the action defined by the function code. This can include items
  like discrete and register addresses, the quantity of items to be handled, and the count of
  actual data bytes in the field.
  The data field may be nonexistent (of zero length) in certain kinds of requests, in this case the
  server does not require any additional information. The function code alone specifies the
  action.
  If no error occurs related to the MODBUS function requested in a properly received MODBUS
  ADU the data field of a response from a server to a client contains the data requested. If an
  error related to the MODBUS function requested occurs, the field contains an exception code
  that the server application can use to determine the next action to be taken.
  For example a client can read the ON / OFF states of a group of discrete outputs or inputs or
  it can read/write the data contents of a group of registers.
  When the server responds to the client, it uses the function code field to indicate either a
  normal (error-free) response or that some kind of error occurred (called an exception
  response). For a normal response, the server simply echoes to the request the original
  function code.
-/
/-- A valid request: the field ranges of the request tables and the static
address rules ([APP] 4.1, 4.4, 5, 6). -/
def Request.Valid (q : Request) : Prop := q.FieldsValid ∧ q.staticAddressOk = true

/- Modbus text (verbatim):
[APP] 6.11:
  Here is an example of a request to write a series of 10 coils starting at coil 20:
  The request data contents are two bytes: CD 01 hex (1100 1101 0000 0001 binary). The
  binary bits correspond to the outputs in the following way:
  Bit:            1   1   0    0   1    1    0    1   0   0    0    0    0    0   0   1
  Output:         27 26 25 24 23 22 21 20 –               –    –    –    –    –   29 28
  The first byte transmitted (CD hex) addresses outputs 27-20, with the least significant bit
  addressing the lowest output (20) in this set.
  The next byte transmitted (01 hex) addresses outputs 29 -28, with the least significant bit
  addressing the lowest output (28) in this set. Unuse d bits in the last data byte should be zero–
  filled.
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
/-- [APP] 6.11: "Unused bits in the last data byte should be zero-filled"
(a SHOULD, so not part of `EncodesRequest`). -/
def RequestPaddingZero (pdu : Bytes) : Prop :=
  match pdu with
  | fc :: _ :: _ :: q1 :: q0 :: _ :: vals =>
      fc.val = 0x0F → paddingZero vals (be16 q1 q0) = true
  | _ => True

/-! ## Comm event log bytes ([APP] 6.10, "What the Event Bytes Contain") -/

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
[APP] 6.10:
         5         Currently in Listen Only Mode
         6         Broadcast Received
         7         1
         • Remote device MODBUS Send Event
         The remote device stores this type of event byte when it finishes processing a request
         message. It is stored if the remote device returned a normal or exception response, or
         no response. This event is defined by bit 7 set to a logic ‘0’, with bit 6 set to a ‘1’. The
         other bits will be set to a logic ‘1’ if the corresponding condition is TRUE. The bit
         layout is:
         Bit       Contents
         0         Read Exception Sent (Exception Codes 1-3)
         1         Server Abort Exception Sent (Exception Code 4)
         2         Server Busy Exception Sent (Exception Codes 5-6)
         3         Server Program NAK Exception Sent (Exception Code 7)
         4         Write Timeout Error Occurred
         5         Currently in Listen Only Mode
         6         1
         7         0
         • Remote device Entered Listen Only Mode
         The remote device stores this type of event byte when it enters the Listen Only Mode.
         The event is defined by a content of 04 hex.
[APP] 6.10:
  In this example, the status word is 00 00 hex, indicating that the remote device is not
  processing a program function. The event count shows that 264 (01 08 hex) events have been
  counted by the remote device. The message count shows that 289 (01 21 hex) messages
  have been processed.
  The most recent communications event is shown in the Event 0 byte. Its content (20 hex)
  show that the remote device has most recently entered the Listen Only Mode.
  The previous event is shown in the Event 1 byte. Its contents (00 hex) show that the remote
  device received a Communications Restart.
[APP] 6.10:
         • Remote device Initiated Communication Restart
         The remote device stores this type of event byte when its communications port is
         restarted. The remote device can be restarted by the Diagnostics function (code 08),
         with sub-function Restart Communications Option (code 00 01).
         That function also places the remote device into a ‘Continue on Error’ or ‘Stop on
         Error’ mode. If the remote device is placed into ‘Continue on Error’ mode, the event
         byte is added to the existing event log. If the remote device is placed into ‘Stop on
         Error’ mode, the byte is added to the log and the rest of the log is cleared to zeros.
         The event is defined by a content of zero.
-/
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

/- Modbus text (verbatim):
[APP] 6.10:
         5         Currently in Listen Only Mode
         6         Broadcast Received
         7         1
         • Remote device MODBUS Send Event
         The remote device stores this type of event byte when it finishes processing a request
         message. It is stored if the remote device returned a normal or exception response, or
         no response. This event is defined by bit 7 set to a logic ‘0’, with bit 6 set to a ‘1’. The
         other bits will be set to a logic ‘1’ if the corresponding condition is TRUE. The bit
         layout is:
         Bit       Contents
         0         Read Exception Sent (Exception Codes 1-3)
         1         Server Abort Exception Sent (Exception Code 4)
         2         Server Busy Exception Sent (Exception Codes 5-6)
         3         Server Program NAK Exception Sent (Exception Code 7)
         4         Write Timeout Error Occurred
         5         Currently in Listen Only Mode
         6         1
         7         0
         • Remote device Entered Listen Only Mode
         The remote device stores this type of event byte when it enters the Listen Only Mode.
         The event is defined by a content of 04 hex.
-/
def CommEvent.ofByte? (b : Byte) : Option CommEvent :=
  if bitOf b 7 then
    if bitOf b 0 || bitOf b 2 || bitOf b 3 then none
    else some (.receive (bitOf b 1) (bitOf b 4) (bitOf b 5) (bitOf b 6))
  else if bitOf b 6 then
    some (.send (bitOf b 0) (bitOf b 1) (bitOf b 2) (bitOf b 3) (bitOf b 4) (bitOf b 5))
  else if b.val = 0x04 ∨ b.val = 0x20 then some .enteredListenOnly
  else if b.val = 0x00 then some .restart
  else none

/-! ## Responses ([APP] 6, 7) -/

/- Modbus text (verbatim):
[APP] 6.8.1:
  04 Force Listen Only Mode
  Forces the addressed remote device to its Listen Only Mode for M ODBUS communications.
  This isolates it from the other devices on the network, allowing them to continue
  communicating without interruption from the addressed remote device. No response is
  returned.
  When the remote device enters its Listen Only Mode, all ac tive communication controls are
  turned off. The Ready watchdog timer is allowed to expire, locking the controls off. While the
  device is in this mode, any MODBUS messages addressed to it or broadcast are monitored,
  but no actions will be taken and no responses will be sent.
  The only function that will be processed after the mode is entered will be the Restart
  Communications Option function (function code 8, sub -function 1).
         Sub-function           Data Field (Request)     Data Field (Response)
         00 04                  00 00                    No Response Returned
-/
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

/- Modbus text (verbatim):
[APP] 6.21:
  Request
           Function code                 1 Byte        0x2B
           MEI Type*                     1 Byte        0x0E
           Read Device ID code           1 Byte       01 / 02 / 03 / 04
           Object Id                     1 Byte       0x00 to 0xFF
  * MEI = MODBUS Encapsulated Interface
  Response
           Function code             1 Byte           0x2B
           MEI Type                  1 byte           0x0E
           Read Device ID code       1 Byte          01 / 02 / 03 / 04
           Conformity level          1 Byte           0x01 or 0x02 or 0x03 or
                                                      0x81 or 0x82 or 0x83
           More Follows              1 Byte           00 / FF
           Next Object Id            1 Byte           Object ID number
           Number of objects         1 Byte
           List Of
                   Object ID          1 Byte
                   Object length     1 Byte
                   Object Value      Object length   Depending on the object ID
-/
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

/- Modbus text (verbatim):
[APP] 6.7:
  6.7     07 (0x07) Read Exception Status (Serial Line only)
  This function code is used to read the contents of eight Exception Status outputs in a remote
  device.
  The function provides a simple method for accessing this information, because the Exception
  Output references are known (no output reference is needed in the function).
  The normal response contains the status of the eight Exception Status outputs. The outputs
  are packed into one data byte, with one bit per output. The statu s of the lowest output
  reference is contained in the least significant bit of the byte.
  The contents of the eight Exception Status outputs are device specific.
  Request
           Function code                            1 Byte                   0x07
[APP] 6.9:
  6.9     11 (0x0B) Get Comm Event Counter (Serial Line only)
  This function code is used to get a status word and an event count from the remote device's
  communication event counter.
  By fetching the current count before and after a series of messages, a client can determine
  whether the messages were handled normally by the remote device.
  The device’s event counter is incremented once for each successful message completion. It is
  not incremented for exception responses, poll commands, or fetch event counter commands.
  The event counter can be reset by means of the Diagnostics function (code 08), with a sub -
  function of Restart Communications Option (code 00 01) or Clear Counters and Diagnostic
  Register (code 00 0A).
  The normal response contains a two–byte status word, and a two–byte event count. The
  status word will be all ones (FF FF hex) if a previously–issued program command is still being
  processed by the remote device (a busy condition exists). Otherwise, the status word will be
  all zeros.
  Request
           Function code                         1 Byte              0x0B
[APP] 6.10:
  6.10   12 (0x0C) Get Comm Event Log (Serial Line only)
  This function code is used to get a status word, event count, message count, and a field of
  event bytes from the remote device.
  The status word and event counts are identical to that returned by the Get Communications
  Event Counter function (11, 0B hex).
  The message counter contains the quantity of messages processed by the remote device
  since its last restart, clear counters operation, or power –up. This count is identical to that
  returned by the Diagnostic function (code 08), sub-function Return Bus Message Count (code
  11, 0B hex).
  The event bytes field contains 0-64 bytes, with each byte corresponding to the status of one
  MODBUS send or receive operation for the remote device. The rem ote device enters the
  events into the field in chronological order. Byte 0 is the most recent event. Each new byte
  flushes the oldest byte from the field.
[APP] 4.4:
  The MODBUS application protocol defines precisely PDU addressing rules.
                   In a MODBUS PDU each data is addressed from 0 to 65535.
  It also defines clearly a MODBUS data model composed of 4 blocks that comprises several
  elements numbered from 1 to n.
    In the MODBUS data Model each element within a data block is numbered from 1 to n.
  Afterwards the MODBUS data model has to be bound to the device application ( IEC -61131
  object, or other application model).
  The pre-mapping between the MODBUS data model and the device application is totally
  vendor device specific.
[APP] 6.13:
  6.13    17 (0x11) Report Server ID (Serial Line only)
  This function code is used to read the description of the type, the current status, and other
  information specific to a remote device.
  The format of a normal response is shown in the following example. The data contents are
  specific to each type of device.
  Request
           Function code                             1 Byte                 0x11
  Response
           Function code                             1 Byte                 0x11
           Byte Count                                1 Byte
           Server ID                                    device
                                                       specific
           Run Indicator Status                      1 Byte                 0x00 = OFF, 0xFF = ON
           Additional Data
  Error
           Error code                                1 Byte                 0x91
           Exception code                            1 Byte                 01 or 04
[APP] 6.5:
  The normal response is an echo of the request, returned after the coil state has been written.
  Request
          Function code                           1 Byte                     0x05
          Output Address                          2 Bytes                    0x0000 to 0xFFFF
          Output Value                            2 Bytes                    0x0000 or 0xFF00
[APP] 6.6:
  6.6     06 (0x06) Write Single Register
  This function code is used to write a single holding register in a remote device.
  The Request PDU specifies the address of the register to be written. Registers are addressed
  starting at zero. Therefore register numbered 1 is addressed as 0.
  The normal response is an echo of the request, returned after the register contents have been
  written.
[APP] 6.15:
  The quantity of registers to be written, combined with all other fields in the request, must not
  exceed the allowable length of the MODBUS PDU : 253bytes.
  The normal response is an echo of the request.
  Request
          Function code                               1 Byte               0x15
          Request data length                         1 Byte               0x09 to 0xFB
          Sub-Req. x, Reference Type                  1 Byte               06
          Sub-Req. x, File Number                     2 Bytes              0x0001 to 0xFFFF
          Sub-Req. x, Record Number                   2 Bytes              0x0000 to 0x270F
[APP] 6.16:
  The normal response is an echo of the request. The response is returned after the register
  has been written.
  Request
          Function code                           1 Byte              0x16
          Reference Address                       2 Bytes             0x0000 to 0xFFFF
          And_Mask                                2 Bytes             0x0000 to 0xFFFF
          Or_Mask                                 2 Bytes             0x0000 to 0xFFFF
-/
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
  /-- 17: the response table rows Server ID "device specific", "Run Indicator
  Status 1 Byte 0x00 = OFF, 0xFF = ON" and Additional Data. The Server ID length is device specific, so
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

/- Modbus text (verbatim):
[APP] 4.1:
  The mb_excep_rsp_pdu is defined as:
        mb_excep_rsp_pdu = {exception-function_code, request_data},   where
              exception-function_code = [1 byte] MODBUS function code + 0x80
              exception_code = [1 byte] MODBUS Exception Code Defined in table
                                      "MODBUS Exception Codes" (see section 7 ).
[APP] 4.5:
           ▪   A MODBUS Exception response ( see section 7 ):
               ▪ the objective is to provide to the client relevant information concerning the
                  error detected during the processing ;
               ▪ the exception function code = the request function code + 0x80 ;
               ▪ an exception code is provided to indicate the reason of the error.
-/
inductive Response where
  | normal (r : NormalResponse)
  /-- "exception-function_code = [1 byte] MODBUS function code + 0x80", then a one
  byte "MODBUS Exception Code Defined in table "MODBUS Exception Codes" (see
  section 7)" ([APP] 4.1). The client hands a well-formed exception response
  to the user application ([TCP] 4.4.1.3). -/
  | exception (fc : Nat) (code : Byte)
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[TCP] 4.4.1.3:
       • MODBUS Response PDU
           The function code must be verified and the MODBUS response format analyzed
           according to the MODBUS Application Protocol:
            • if the function code is the same as the one used in the request, and if the
               response format is correct, then the MODBUS response is given to the user
               application as a Positive Confirmation.
            • If the function code is a MODBUS exception code (Function code + 80H), the
               MODBUS exception response is given to the user application as a Positive
               Confirmation.
            • If the function code is different from the one used in the request (=non
               expected function code), or if the format of the response is incorrect, then an
               error is signaled to the user application using a Negative Confirmation.
[APP] 6:
     6     Function codes descriptions
     6.1     01 (0x01) Read Coils
     This function code is used to read from 1 to 2000 contiguous status of coils in a remote
     device. The Request PDU specifies the starting address, i.e. the address of the first coil
     specified, and the number of coils. In the PDU Coils are addressed starting at zero. Therefore
     coils numbered 1-16 are addressed as 0-15.
     The coils in the response message are packed as one coil per bit of the data field. Status is
     indicated as 1= ON and 0= OFF. The LSB of the first data byte contains the output addressed
     in the query. The other coils follow toward the high order end of this byte, and from low order
     to high order in subsequent bytes.
     If the returned output quantity is not a multiple of eight, the remaining bits in the final data
     byte will be padded with zeros (toward the high order end of the byte). The Byte Count field
     specifies the quantity of complete bytes of data.
[APP] 6.2:
  input specified, and the number of inputs. In the PDU Discrete Inputs a re addressed starting
  at zero. Therefore Discrete inputs numbered 1-16 are addressed as 0-15.
  The discrete inputs in the response message are packed as one input per bit of the data field.
  Status is indicated as 1= ON; 0= OFF. The LSB of the first data byte contains the input
  addressed in the query. The other inputs follow toward the high order end of this byte, and
  from low order to high order in subsequent bytes.
  If the returned input quantity is not a multiple of eight, the remaining bits in the final d ata byte
  will be padded with zeros (toward the high order end of the byte). The Byte Count field
  specifies the quantity of complete bytes of data.
[APP] 6.21:
      Response parameter description :
      Function code :     Function code 43 (decimal) 0x2B (hex)
      MEI Type            14 (0x0E) MEI Type assigned number for Device Identification
                          Interface
      ReadDevId code :    Same as request ReadDevId code : 01, 02, 03 or 04
      Conformity Level    Identification conformity level of the device and type of supported
                          access
                          0x01: basic identification (stream access only)
                          0x02: regular identification (stream access only)
                          0x03: extended identification (stream access only)
                          0x81: basic identification (stream access and individual access)
                          0x82: regular identification (stream access and individual access)
                          0x83: extended identification(stream access and individual
                          access)
      More Follows        In case of ReadDevId codes 01, 02 or 03 (stream access),
                          If the identification data doesn't fit into a single response, several
                          request/response transactions may be required.
                          0x00 : no more Object are available
                          0xFF : other identification Object are available and further
                          MODBUS transactions are required
                          In case of ReadDevId code 04 (individual access),
                          this field must be set to 00.
      Next Object Id      If "MoreFollows = FF", identification of the next Object to be
                          asked                                                               for.
                          If "MoreFollows = 00", must be set to 00 (useless)
      Number Of Objects   Number of identification Object returned in the response
                          (for an individual access, Number Of Objects = 1)
      Object0.Id          Identification of the first Object returned in the P DU (stream
                          access) or the requested Object (individual access)
[APP] 6.21:
      If the Object Id does not match any known object, the server responds as if object 0 were
      pointed out (restart at the beginning).
      In case of an individual access: ReadDevId code 04, the Object Id in the request gives
      the identification of the object to obtain, and if the Object Id doesn't match to any known
      object, the server returns an exception response with exception code = 02 (Illegal data
      address).
      If the server device is asked for a description level ( readDevice Code )higher that its
      conformity level , It must respond in accordance with its actual conformity level.
-/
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
  /-- Next Object Id: "must be set to 00 (useless)" when More Follows is
  00 ([APP] 6.21). -/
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
  asked for a description level ( readDevice Code )higher that its conformity level , It must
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
  /-- The exception code is not one the [APP] section 7 table defines, as
  the exception PDU of [APP] 4.1 requires, or not one a server may give for
  this request (`Request.raises`). -/
  | badExceptionCode
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[APP] 6.9:
  6.9     11 (0x0B) Get Comm Event Counter (Serial Line only)
  This function code is used to get a status word and an event count from the remote device's
  communication event counter.
  By fetching the current count before and after a series of messages, a client can determine
  whether the messages were handled normally by the remote device.
  The device’s event counter is incremented once for each successful message completion. It is
  not incremented for exception responses, poll commands, or fetch event counter commands.
  The event counter can be reset by means of the Diagnostics function (code 08), with a sub -
  function of Restart Communications Option (code 00 01) or Clear Counters and Diagnostic
  Register (code 00 0A).
  The normal response contains a two–byte status word, and a two–byte event count. The
  status word will be all ones (FF FF hex) if a previously–issued program command is still being
  processed by the remote device (a busy condition exists). Otherwise, the status word will be
  all zeros.
  Request
           Function code                         1 Byte              0x0B
-/
def statusBusy (s1 s0 : Byte) : Option Bool :=
  let s := be16 s1 s0
  if s = 0xFFFF then some true else if s = 0x0000 then some false else none

/- Modbus text (verbatim):
[APP] 6.14:
          Sub-Req. x, Record Number          2 Bytes         0x0000 to 0x270F
          Sub-Req. x, Record Length          2 Bytes         N
          Sub-Req. x+1, ...
  Response
          Function code                      1 Byte          0x14
          Resp. data Length                  1 Byte          0x07 to 0xF5
          Sub-Req. x, File Resp. length      1 Byte          0x07 to 0xF5
          Sub-Req. x, Reference Type         1 Byte          6
          Sub-Req. x, Record Data           N x 2 Bytes
          Sub-Req. x+1, ...
  Error
          Error code                         1 Byte          0x94
          Exception code                     1 Byte          01 or 02 or 03 or 04 or
                                                             08
-/
def parseFileResps : List FileReadSub → Bytes → Option (List (List Nat))
  | [], [] => some []
  | [], _ :: _ => none
  | s :: ss, frl :: rt :: rest =>
      let n := s.recordLength
      if frl.val = 1 + 2 * n ∧ rt.val = 6 ∧ 2 * n ≤ rest.length then
        match regsOf (rest.take (2 * n)) with
        | some vs => (parseFileResps ss (rest.drop (2 * n))).map (vs :: ·)
        | none => none
      else none
  | _ :: _, _ => none

/- Modbus text (verbatim):
[APP] 6.21:
      Request parameters description :
      A MODBUS Encapsulated Interface assigned number 14 identifies the Read identification
      request.
      The parameter " Read Device ID code " allows to define four access types :
              01: request to get the basic device identification (stream access)
              02: request to get the regular device identification (str eam access)
              03: request to get the extended device identification (stream access)
              04: request to get one specific identification object (individual access)
      An exception code 03 is sent back in the response if the Read device ID code is illegal.
      In case of a response that does not fit into a single response, several transactions
      (request/response ) must be done. The Object Id byte gives the identification of the first
      object to obtain. For the first transaction, the client must set the Object Id to 0 to obtain
      the beginning of the device identification data. For the following transactions, the client
      must set the Object Id to the value returned by the server in its previous response.
      Remark : An object is indivisible, therefore any object must ha ve a size consistent with
      the size of transaction response.
-/
def parseObjects : Nat → Bytes → Option (List (Nat × Bytes))
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, oid :: len :: rest =>
      if rest.length < len.val then none
      else (parseObjects n (rest.drop len.val)).map
        ((oid.val, rest.take len.val) :: ·)
  | _ + 1, _ => none

/- Modbus text (verbatim):
[APP] 6.21:
         Object        Object Name / Description                 Type               M/O      category
           Id
          0x00     VendorName                               ASCII String     Mandatory        Basic
          0x01     ProductCode                              ASCII String     Mandatory
          0x02     MajorMinorRevision                       ASCII String     Mandatory
          0x03     VendorUrl                                ASCII String      Optional       Regular
          0x04     ProductName                              ASCII String      Optional
          0x05     ModelName                                ASCII String      Optional
          0x06     UserApplicationName                      ASCII String      Optional
          0x07     Reserved                                                   Optional
           …
          0x7F
          0x80     Private objects may be optionally            device            Optional   Extended
           …       defined.                                   dependant
          0xFF     The range [0x80 – 0xFF] is Product
                   dependant.
-/
/-- Objects 0x00-0x06 are "ASCII String" ([APP] 6.21 object table). -/
def objectValueOk (o : Nat × Bytes) : Bool :=
  if o.1 ≤ 0x06 then o.2.all (·.val < 0x80) else true

/- Modbus text (verbatim):
[APP] 6.21:
         Object        Object Name / Description                 Type               M/O      category
           Id
          0x00     VendorName                               ASCII String     Mandatory        Basic
          0x01     ProductCode                              ASCII String     Mandatory
          0x02     MajorMinorRevision                       ASCII String     Mandatory
          0x03     VendorUrl                                ASCII String      Optional       Regular
          0x04     ProductName                              ASCII String      Optional
          0x05     ModelName                                ASCII String      Optional
          0x06     UserApplicationName                      ASCII String      Optional
          0x07     Reserved                                                   Optional
           …
          0x7F
          0x80     Private objects may be optionally            device            Optional   Extended
           …       defined.                                   dependant
          0xFF     The range [0x80 – 0xFF] is Product
                   dependant.
-/
/-- Object ids 0x07-0x7F: the [APP] 6.21 object table has "0x07 Reserved"
through 0x7F. The defined ids are 0x00-0x06 (Basic and Regular) and the private
range "[0x80 - 0xFF]" (Extended). -/
def reservedObjectId (id : Nat) : Bool := decide (0x07 ≤ id ∧ id ≤ 0x7F)

/- Modbus text (verbatim):
[APP] 6.21:
      Response parameter description :
      Function code :     Function code 43 (decimal) 0x2B (hex)
      MEI Type            14 (0x0E) MEI Type assigned number for Device Identification
                          Interface
      ReadDevId code :    Same as request ReadDevId code : 01, 02, 03 or 04
      Conformity Level    Identification conformity level of the device and type of supported
                          access
                          0x01: basic identification (stream access only)
                          0x02: regular identification (stream access only)
                          0x03: extended identification (stream access only)
                          0x81: basic identification (stream access and individual access)
                          0x82: regular identification (stream access and individual access)
                          0x83: extended identification(stream access and individual
                          access)
      More Follows        In case of ReadDevId codes 01, 02 or 03 (stream access),
                          If the identification data doesn't fit into a single response, several
                          request/response transactions may be required.
                          0x00 : no more Object are available
                          0xFF : other identification Object are available and further
                          MODBUS transactions are required
                          In case of ReadDevId code 04 (individual access),
                          this field must be set to 00.
      Next Object Id      If "MoreFollows = FF", identification of the next Object to be
                          asked                                                               for.
                          If "MoreFollows = 00", must be set to 00 (useless)
      Number Of Objects   Number of identification Object returned in the response
                          (for an individual access, Number Of Objects = 1)
      Object0.Id          Identification of the first Object returned in the P DU (stream
                          access) or the requested Object (individual access)
-/
def conformityOk (n : Nat) : Bool :=
  n = 0x01 || n = 0x02 || n = 0x03 || n = 0x81 || n = 0x82 || n = 0x83

/- Modbus text (verbatim):
[APP] 6.8.1:
  6.8.1    Sub-function codes supported by the serial line devices
  Here the list of sub-function codes supported by the serial line devices. Each sub -function
  code is then listed with an example of the data field contents that would apply for that
  diagnostic.
-/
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

/- Modbus text (verbatim):
[APP] 6.5:
  The normal response is an echo of the request, returned after the coil state has been written.
  Request
          Function code                           1 Byte                     0x05
          Output Address                          2 Bytes                    0x0000 to 0xFFFF
          Output Value                            2 Bytes                    0x0000 or 0xFF00
[APP] 6.6:
  6.6     06 (0x06) Write Single Register
  This function code is used to write a single holding register in a remote device.
  The Request PDU specifies the address of the register to be written. Registers are addressed
  starting at zero. Therefore register numbered 1 is addressed as 0.
  The normal response is an echo of the request, returned after the register contents have been
  written.
[APP] 6.15:
  The quantity of registers to be written, combined with all other fields in the request, must not
  exceed the allowable length of the MODBUS PDU : 253bytes.
  The normal response is an echo of the request.
  Request
          Function code                               1 Byte               0x15
          Request data length                         1 Byte               0x09 to 0xFB
          Sub-Req. x, Reference Type                  1 Byte               06
          Sub-Req. x, File Number                     2 Bytes              0x0001 to 0xFFFF
          Sub-Req. x, Record Number                   2 Bytes              0x0000 to 0x270F
[APP] 6.16:
  The normal response is an echo of the request. The response is returned after the register
  has been written.
  Request
          Function code                           1 Byte              0x16
          Reference Address                       2 Bytes             0x0000 to 0xFFFF
          And_Mask                                2 Bytes             0x0000 to 0xFFFF
          Or_Mask                                 2 Bytes             0x0000 to 0xFFFF
[APP] 6.10:
  Response
           Function code                1 Byte           0x0C
           Byte Count                   1 Byte           N*
           Status                       2 Bytes          0x0000 to 0xFFFF
           Event Count                  2 Bytes          0x0000 to 0xFFFF
           Message Count                2 Bytes          0x0000 to 0xFFFF
           Events                      (N-6) x 1 Byte
  *N = Quantity of Events + 3 x 2 Bytes, (Length of Status, Event Count and Message Count)
-/
/-- The normal response format for each request (the function code byte has
already matched). -/
def decodeNormal (req : Request) (pdu : Bytes) (d : Bytes) : Except ResponseError NormalResponse :=
  match req with
  | .readCoils _ q | .readDiscreteInputs _ q =>
      match d with
      | bc :: vals =>
          if bc.val ≠ ceil8 q then .error .byteCountMismatch
          else if vals.length ≠ bc.val then .error .lengthMismatch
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
          if bc.val ≠ 2 * q then .error .byteCountMismatch
          else if vals.length ≠ bc.val then .error .lengthMismatch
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
          if ¬ (6 ≤ bc.val ∧ bc.val ≤ 70) then .error .byteCountMismatch
          else if evs.length + 6 ≠ bc.val then .error .lengthMismatch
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
          if data.length ≠ bc.val then .error .lengthMismatch
          else if (data.drop 1).any (fun b => b.val = 0x00 || b.val = 0xFF) then
            .ok (.reportServerId data)
          else .error .noRunIndicator
      | [] => .error .lengthMismatch
  | .readFileRecord subs =>
      match d with
      | rdl :: rest =>
          if rest.length ≠ rdl.val then .error .lengthMismatch
          else if rdl.val > 0xF5 then .error .byteCountMismatch
          else match parseFileResps subs rest with
            | some gs => .ok (.readFileRecord gs)
            | none => .error .byteCountMismatch
      | [] => .error .lengthMismatch
  | .readWriteMultipleRegisters _ rq _ _ =>
      match d with
      | bc :: vals =>
          if bc.val ≠ 2 * rq then .error .byteCountMismatch
          else if vals.length ≠ bc.val then .error .lengthMismatch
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
      | mei :: rest => if mei.val = 0x0D then .ok (.canopenGeneralReference rest) else .error .echoMismatch
      | [] => .error .lengthMismatch
  | .readDeviceIdentification code obj =>
      match d with
      | mei :: c :: conf :: more :: next :: num :: objs =>
          if mei.val ≠ 0x0E ∨ c.val ≠ code.toNat then .error .echoMismatch
          else if conformityOk conf.val = false then .error .badConformityLevel
          else if ¬ (more.val = 0x00 ∨ more.val = 0xFF) then .error .badMoreFollows
          else if more.val = 0x00 ∧ next.val ≠ 0 then .error .nextObjectIdNotZero
          else match parseObjects num.val objs with
            | none => .error .lengthMismatch
            | some os =>
                if os.any (fun o => reservedObjectId o.1) then .error .reservedObjectId
                else if code = .specific ∧
                    ¬ (more.val = 0 ∧ os.map Prod.fst = [obj] ∧ 0x80 ≤ conf.val) then
                  .error .badIndividualAccess
                else if ¬ os.all (fun o => decide (objCategory o.1 ≤ conf.val % 0x80) &&
                    (code = .specific || decide (objCategory o.1 ≤ code.level))) then
                  .error .objectAboveLevel
                else if code ≠ .specific ∧
                    ¬ (os ≠ [] ∧ (os.map Prod.fst).Nodup ∧
                       (os.head?.map Prod.fst = some obj ∨
                         (2 < obj ∧ os.head?.map Prod.fst = some 0)) ∧
                       (more.val = 0 ∧ os.head?.map Prod.fst = some 0 →
                         [0, 1, 2].all (fun i => i ∈ os.map Prod.fst)) ∧
                       (more.val = 0xFF →
                         next.val ∉ os.map Prod.fst ∧
                         reservedObjectId next.val = false ∧
                         objCategory next.val ≤ min code.level (conf.val % 0x80))) then
                  .error .badDeviceIdStream
                else if os.all objectValueOk = false then .error .notAscii
                else .ok (.readDeviceIdentification
                  { code := code, conformity := conf.val, moreFollows := more.val = 0xFF,
                    nextObjectId := next.val, objects := os })
      | _ => .error .lengthMismatch
  | .other fc _ => .ok (.other fc d)

/- Modbus text (verbatim):
[TCP] 4.4.1.3:
       • MODBUS Response PDU
           The function code must be verified and the MODBUS response format analyzed
           according to the MODBUS Application Protocol:
            • if the function code is the same as the one used in the request, and if the
               response format is correct, then the MODBUS response is given to the user
               application as a Positive Confirmation.
            • If the function code is a MODBUS exception code (Function code + 80H), the
               MODBUS exception response is given to the user application as a Positive
               Confirmation.
            • If the function code is different from the one used in the request (=non
               expected function code), or if the format of the response is incorrect, then an
               error is signaled to the user application using a Negative Confirmation.
[APP] 4.1:
  The mb_excep_rsp_pdu is defined as:
        mb_excep_rsp_pdu = {exception-function_code, request_data},   where
              exception-function_code = [1 byte] MODBUS function code + 0x80
              exception_code = [1 byte] MODBUS Exception Code Defined in table
                                      "MODBUS Exception Codes" (see section 7 ).
-/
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
    else if fcb.val = req.functionCode then (decodeNormal req pdu d).map .normal
    else if fcb.val = exceptionFunctionCode req.functionCode then
      -- [TCP] 4.4.1.3: "If the function code is a MODBUS exception code
      -- (Function code + 80H), the MODBUS exception response is given to the
      -- user application as a Positive Confirmation", and "if the format of
      -- the response is incorrect, then an error is signaled ... using a
      -- Negative Confirmation". The format is [APP] 4.1's: one byte, a
      -- "MODBUS Exception Code Defined in table "MODBUS Exception Codes"",
      -- and one a server may give for this request.
      match d with
      | [code] =>
          match ExceptionCode.ofByte? code with
          | some x =>
              if req.raises x then .ok (.exception fcb.val code) else .error .badExceptionCode
          | none => .error .badExceptionCode
      | _ => .error .lengthMismatch
    else .error .unexpectedFunctionCode

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (name for decodeResponse accepting a PDU).
-/
/-- What a server may send in answer to `req`: any PDU that decodes to
exactly that response. -/
def EncodesResponse (req : Request) (rsp : Response) (pdu : Bytes) : Prop :=
  decodeResponse req pdu = .ok rsp

/- Modbus text (verbatim):
[TCP] 4.4.1.3:
       Parsing the response consists in verifying the MBAP Header and the MODBUS PDU
       response:
       • MBAP Header
           After the verification of the Protocol Identifier that must be 0x0000, the length gives
           the size of the MODBUS response.
           If the response comes from a MODBUS server device directly connected to the
           TCP/IP network, the TCP connection identification is sufficient to unambiguously
           identify the remote server. Therefore, the Unit Identifier carried in the MBAP
           header is not significant (value 0xFF) and must be discarded.
           If the remote server is connected on a Serial Line sub-network and the response
           comes from a bridge, a router or a gateway, then the Unit Identifier (value != 0xFF)
           identifies the remote MODBUS server which has originally sent the response.
-/
/-- [TCP] 4.4.1.3: a well-formed normal or exception response is a positive
confirmation; an unexpected function code or a bad format is a negative
one. -/
inductive Confirmation where
  | positive (r : Response)
  | negative (e : ResponseError)
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (the confirmation decodeResponse gives, accessor).
-/
def confirm (req : Request) (pdu : Bytes) : Confirmation :=
  match decodeResponse req pdu with
  | .ok r => .positive r
  | .error e => .negative e

/-! ## The server data model ([APP] 4.3, 4.4) -/

/- Modbus text (verbatim):
[APP] 6.21:
      Response parameter description :
      Function code :     Function code 43 (decimal) 0x2B (hex)
      MEI Type            14 (0x0E) MEI Type assigned number for Device Identification
                          Interface
      ReadDevId code :    Same as request ReadDevId code : 01, 02, 03 or 04
      Conformity Level    Identification conformity level of the device and type of supported
                          access
                          0x01: basic identification (stream access only)
                          0x02: regular identification (stream access only)
                          0x03: extended identification (stream access only)
                          0x81: basic identification (stream access and individual access)
                          0x82: regular identification (stream access and individual access)
                          0x83: extended identification(stream access and individual
                          access)
      More Follows        In case of ReadDevId codes 01, 02 or 03 (stream access),
                          If the identification data doesn't fit into a single response, several
                          request/response transactions may be required.
                          0x00 : no more Object are available
                          0xFF : other identification Object are available and further
                          MODBUS transactions are required
                          In case of ReadDevId code 04 (individual access),
                          this field must be set to 00.
      Next Object Id      If "MoreFollows = FF", identification of the next Object to be
                          asked                                                               for.
                          If "MoreFollows = 00", must be set to 00 (useless)
      Number Of Objects   Number of identification Object returned in the response
                          (for an individual access, Number Of Objects = 1)
      Object0.Id          Identification of the first Object returned in the P DU (stream
                          access) or the requested Object (individual access)
-/
/-- Conformity level ([APP] 6.21): level 1 basic, 2 regular, 3 extended;
`individual` when individual access is supported (0x81-0x83). -/
structure ConformityLevel where
  level : Nat
  individual : Bool

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (byte of a conformity level, accessor).
-/
def ConformityLevel.toNat (c : ConformityLevel) : Nat :=
  c.level + (if c.individual then 0x80 else 0)

/-! ## MODBUS on TCP/IP: the MBAP header ([TCP] 3.1.3) -/

/- Modbus text (verbatim):
[TCP] 3.1.3:
     •     Length - The length field is a byte count of the following fields, including the Unit
           Identifier and data fields.
[TCP] 3.1.3:
   Protocol Identifier      2 Bytes     0 = MODBUS protocol       Initialized by the   Recopied by the
                                                                  client               server from the
                                                                                       received
                                                                                       request
-/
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

/- Modbus text (verbatim):
[TCP] 3.1.3:
          The header is 7 bytes long:
[TCP] 3.1.3:
        Remark : the different fields are encoded in Big-endian.
-/
/-- "The header is 7 bytes long"; "the different fields are encoded in
Big-endian" ([TCP] 3.1.3). -/
def mbapLength : Nat := 7

/- Modbus text (verbatim):
[TCP] 3.1.3:
     •     Length - The length field is a byte count of the following fields, including the Unit
           Identifier and data fields.
-/
def encodeAdu (a : Adu) : Bytes :=
  u16 a.transactionId ++ u16 a.protocolId ++ u16 (a.pdu.length + 1) ++ [a.unitId] ++ a.pdu

/- Modbus text (verbatim):
[APP] 4.1:
  Consequently:
  RS232 / RS485 ADU = 253 bytes + Server address (1 byte) + CRC (2 bytes) = 256 bytes.
  TCP MODBUS ADU = 253 bytes + MBAP (7 bytes) = 260 bytes.
-/
/-- An ADU representable without truncating its fields ([TCP] 3.1.3,
[APP] 4.1). The protocol identifier is checked separately. -/
def Adu.WellFormed (a : Adu) : Prop :=
  a.transactionId < 65536 ∧ a.protocolId < 65536 ∧
  1 ≤ a.pdu.length ∧ a.pdu.length ≤ maxPduLength

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (decidability instance of the definition above it).
-/
/-- The finite MBAP and PDU bounds are decidable ([TCP] 3.1.3, [APP] 4.1). -/
instance (a : Adu) : Decidable a.WellFormed := by
  unfold Adu.WellFormed
  infer_instance

/- Modbus text (verbatim):
[TCP] 3.1.3:
     •     Length - The length field is a byte count of the following fields, including the Unit
           Identifier and data fields.
-/
/-- The encoder emits exactly the big-endian MBAP header and PDU, with
the derived length and no truncated fields ([TCP] 3.1.3). -/
def EncodesAdu (a : Adu) (wire : Bytes) : Prop :=
  a.WellFormed ∧ wire = encodeAdu a

/- Modbus text (verbatim):
[APP] 4.1:
  Consequently:
  RS232 / RS485 ADU = 253 bytes + Server address (1 byte) + CRC (2 bytes) = 256 bytes.
  TCP MODBUS ADU = 253 bytes + MBAP (7 bytes) = 260 bytes.
-/
/-- The Length field must count the Unit Identifier and a PDU of 1-253 bytes
([TCP] 3.1.3; [APP] 4.1 "TCP MODBUS ADU = 253 bytes + MBAP (7 bytes) = 260
bytes"). -/
inductive FrameError where
  | lengthTooSmall (len : Nat)
  | lengthTooLarge (len : Nat)
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
             • The instantiation of a MODBUS transaction that enables the Client to memorize all
                 required information in order to bind later the response to the request and to send
                 the confirmation to the user application.
             • The encoding of the MODBUS request (PDU + MPAB header). The user application
                 that initiates the demand has to provide all required information which enables the
                 Client to encode the request. The MODBUS PDU is encoded according to the
                 MODBUS Application Protocol Specification [1]. (MB function code, associated
                 parameters and application data ). All fields of the MBAP header are filled. Then,
                 the MODBUS request ADU is built prefixing the PDU with the MBAP header
[TCP] 4.4.2.2, Figure 16:
                                          Parse the
                                          MBAP header

             MB Indication    [Error on MBAP ]            [MBAP OK]
             discarded

                                                                   Instantiate a
                                                                   MB Transaction

                                          [No Transaction available]             [Transaction available]

                                                                                     Parse The MB
                                                                                     PDU

                                                                       [Error on MB PDU]
                                                 MB Transaction
                                                 refused
                                                                                                 [OK]

                                                                                       MB Transaction
                                                                                       accepted

                      Figure 16: MODBUS PDU Checking activity diagram
-/
inductive Frame where
  /-- The stream does not yet hold a whole ADU. -/
  | needMore
  | adu (a : Adu) (rest : Bytes)
  | error (e : FrameError)
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (a length check that reads only a prefix, cost helper).
-/
/-- Inspect only the requested prefix. The second projection counts list
cells inspected, including the terminal test. In particular this never
measures the unconsumed suffix of a coalesced TCP read. -/
def scanPrefix : Nat → Bytes → Bool × Nat
  | 0, _ => (true, 1)
  | _ + 1, [] => (false, 1)
  | n + 1, _ :: bs =>
      let result := scanPrefix n bs
      (result.1, result.2 + 1)

@[simp] theorem scanPrefix_short (n : Nat) (bs : Bytes) :
    (scanPrefix n bs).1 = false ↔ bs.length < n := by
  induction n generalizing bs with
  | zero => simp [scanPrefix]
  | succ n ih => cases bs <;> simp [scanPrefix, ih]

theorem scanPrefix_work (n : Nat) (bs : Bytes) :
    (scanPrefix n bs).2 ≤ n + 1 := by
  induction n generalizing bs with
  | zero => simp [scanPrefix]
  | succ n ih =>
      cases bs with
      | nil => simp [scanPrefix]
      | cons b bs => simpa only [scanPrefix, Nat.add_le_add_iff_right] using ih bs

/- Modbus text (verbatim):
[TCP] 3.1.2:
          This header provides some differences compared to the MODBUS RTU application data
          unit used on serial line:
                   • The MODBUS ‘slave address’ field usually used on MODBUS Serial Line is
                       replaced by a single byte ‘Unit Identifier’ within the MBAP Header. The
                       ‘Unit Identifier’ is used to communicate via devices such as bridges,
                       routers and gateways that use a single IP address to support multiple
                       independent MODBUS end units.
                   • All MODBUS requests and responses are designed in such a way that the
                       recipient can verify that a message is finished. For function codes where
                       the MODBUS PDU has a fixed length, the function code alone is sufficient.
                       For function codes carrying a variable amount of data in the request or
                       response, the data field includes a byte count.
                   • When MODBUS is carried over TCP, additional length information is
                       carried in the MBAP header to allow the recipient to recognize message
                       boundaries even if the message has been split into multiple packets for
                       transmission. The existence of explicit and implicit length rules, and use of
                       a CRC-32 error check code (on Ethernet) results in an infinitesimal chance
                       of undetected corruption to a request or response message.
-/
/-- Framing on the TCP byte stream: "additional length information is carried
in the MBAP header to allow the recipient to recognize message boundaries
even if the message has been split into multiple packets" ([TCP] 3.1.2). -/
def decodeFrame (bs : Bytes) : Frame :=
  match bs with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: rest =>
      let len := be16 l1 l0
      if len < 2 then .error (.lengthTooSmall len)
      else if len > maxPduLength + 1 then .error (.lengthTooLarge len)
      else if (scanPrefix (len - 1) rest).1 = false then .needMore
      else .adu { transactionId := be16 t1 t0, protocolId := be16 p1 p0, unitId := u,
                  pdu := rest.take (len - 1) } (rest.drop (len - 1))
  | _ => .needMore

/- Modbus text (verbatim):
[TCP] 4.4.2.5:
       The MODBUS response PDU must be prefixed with the MBAP header which is built
       using data memorized in the transaction context.
           • Unit Identifier
             The Unit Identifier is copied as it was given within the received MODBUS request
             and memorized in the transaction context.
[TCP] 4.4.2.5:
             • Length
               The server calculates the size of the MODBUS PDU plus the Unit Identifier byte.
               This value is set in the "Length" field.
             • Protocol Identifier
               The Protocol Identifier field is set to 0x0000 (MODBUS protocol), as it was given
               within the received MODBUS request.
             • Transaction Identifier
               This field is set to the "Transaction Identifier" value that was associated with the
               original request and memorized in the transaction context.
-/
/-- The response ADU for a request ADU and an outcome ([TCP] 4.4.2.5): Unit
Identifier "copied as it was given within the received MODBUS request",
Length "the size of the MODBUS PDU plus the Unit Identifier byte" (by
`encodeAdu`), Protocol Identifier 0x0000, and the request's Transaction
Identifier. The exception function code sets the request byte's most
significant bit ([APP] 4.1, 7), including for an invalid request code. -/
def exceptionFcByte (fcb : Byte) : Byte :=
  if fcb.val < 0x80 then Wire.byte (fcb.val + 0x80) else fcb

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
             This field is used for routing purpose when addressing a device on a MODBUS+
             or MODBUS serial line sub-network. In that case, the “Unit Identifier” carries the
             MODBUS slave address of the remote device:
                If the MODBUS server is connected to a MODBUS+ or MODBUS Serial Line
                sub-network and addressed through a bridge or a gateway, the MODBUS Unit
                identifier is necessary to identify the slave device connected on the sub-
                network behind the bridge or the gateway. The destination IP address
                identifies the bridge itself and the bridge uses the MODBUS Unit identifier to
                forward the request to the right slave device.
                The MODBUS slave device addresses on serial line are assigned from 1 to
                247 (decimal). Address 0 is used as broadcast address.
             On TCP/IP, the MODBUS server is addressed using its IP address; therefore, the
             MODBUS Unit Identifier is useless. The value 0xFF has to be used.
               When addressing a MODBUS server connected directly to a TCP/IP network,
               it’s recommended not using a significant MODBUS slave address in the “Unit
               Identifier” field. In the event of a re-allocation of the IP addresses within an
               automated system and if a IP address previously assigned to a MODBUS
               server is then assigned to a gateway, using a significant slave address may
               cause trouble because of a bad routing by the gateway. Using a non-
               significant slave address, the gateway will simply discard the MODBUS PDU
               with no trouble. 0xFF is recommended for the “Unit Identifier" as non-
               significant value.
               Remark : The value 0 is also accepted to communicate directly to a
               MODBUS/TCP device.
-/
/-- "The MODBUS slave device addresses on serial line are assigned from 1 to
247 (decimal). Address 0 is used as broadcast address" ([TCP] 4.4.1.2). -/
def SerialSlaveAddress (u : Nat) : Prop := 1 ≤ u ∧ u ≤ 247

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
             This field is used for routing purpose when addressing a device on a MODBUS+
             or MODBUS serial line sub-network. In that case, the “Unit Identifier” carries the
             MODBUS slave address of the remote device:
                If the MODBUS server is connected to a MODBUS+ or MODBUS Serial Line
                sub-network and addressed through a bridge or a gateway, the MODBUS Unit
                identifier is necessary to identify the slave device connected on the sub-
                network behind the bridge or the gateway. The destination IP address
                identifies the bridge itself and the bridge uses the MODBUS Unit identifier to
                forward the request to the right slave device.
                The MODBUS slave device addresses on serial line are assigned from 1 to
                247 (decimal). Address 0 is used as broadcast address.
             On TCP/IP, the MODBUS server is addressed using its IP address; therefore, the
             MODBUS Unit Identifier is useless. The value 0xFF has to be used.
               When addressing a MODBUS server connected directly to a TCP/IP network,
               it’s recommended not using a significant MODBUS slave address in the “Unit
               Identifier” field. In the event of a re-allocation of the IP addresses within an
               automated system and if a IP address previously assigned to a MODBUS
               server is then assigned to a gateway, using a significant slave address may
               cause trouble because of a bad routing by the gateway. Using a non-
               significant slave address, the gateway will simply discard the MODBUS PDU
               with no trouble. 0xFF is recommended for the “Unit Identifier" as non-
               significant value.
               Remark : The value 0 is also accepted to communicate directly to a
               MODBUS/TCP device.
-/
/-- A server directly on TCP/IP: "The value 0xFF has to be used ... Remark :
The value 0 is also accepted to communicate directly to a MODBUS/TCP device"
([TCP] 4.4.1.2). -/
def DirectUnitId (u : Byte) : Prop := u = 0xFF ∨ u = 0x00

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
             This field is used for routing purpose when addressing a device on a MODBUS+
             or MODBUS serial line sub-network. In that case, the “Unit Identifier” carries the
             MODBUS slave address of the remote device:
                If the MODBUS server is connected to a MODBUS+ or MODBUS Serial Line
                sub-network and addressed through a bridge or a gateway, the MODBUS Unit
                identifier is necessary to identify the slave device connected on the sub-
                network behind the bridge or the gateway. The destination IP address
                identifies the bridge itself and the bridge uses the MODBUS Unit identifier to
                forward the request to the right slave device.
                The MODBUS slave device addresses on serial line are assigned from 1 to
                247 (decimal). Address 0 is used as broadcast address.
             On TCP/IP, the MODBUS server is addressed using its IP address; therefore, the
             MODBUS Unit Identifier is useless. The value 0xFF has to be used.
               When addressing a MODBUS server connected directly to a TCP/IP network,
               it’s recommended not using a significant MODBUS slave address in the “Unit
               Identifier” field. In the event of a re-allocation of the IP addresses within an
               automated system and if a IP address previously assigned to a MODBUS
               server is then assigned to a gateway, using a significant slave address may
               cause trouble because of a bad routing by the gateway. Using a non-
               significant slave address, the gateway will simply discard the MODBUS PDU
               with no trouble. 0xFF is recommended for the “Unit Identifier" as non-
               significant value.
               Remark : The value 0 is also accepted to communicate directly to a
               MODBUS/TCP device.
-/
/-- The server a client addresses: one directly on TCP/IP, or the serial
line slave with address `slave` behind a bridge or gateway ([TCP] 4.4.1.2). -/
inductive UnitTarget where
  | direct
  | gateway (slave : Nat)
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
             This field is used for routing purpose when addressing a device on a MODBUS+
             or MODBUS serial line sub-network. In that case, the “Unit Identifier” carries the
             MODBUS slave address of the remote device:
                If the MODBUS server is connected to a MODBUS+ or MODBUS Serial Line
                sub-network and addressed through a bridge or a gateway, the MODBUS Unit
                identifier is necessary to identify the slave device connected on the sub-
                network behind the bridge or the gateway. The destination IP address
                identifies the bridge itself and the bridge uses the MODBUS Unit identifier to
                forward the request to the right slave device.
                The MODBUS slave device addresses on serial line are assigned from 1 to
                247 (decimal). Address 0 is used as broadcast address.
             On TCP/IP, the MODBUS server is addressed using its IP address; therefore, the
             MODBUS Unit Identifier is useless. The value 0xFF has to be used.
               When addressing a MODBUS server connected directly to a TCP/IP network,
               it’s recommended not using a significant MODBUS slave address in the “Unit
               Identifier” field. In the event of a re-allocation of the IP addresses within an
               automated system and if a IP address previously assigned to a MODBUS
               server is then assigned to a gateway, using a significant slave address may
               cause trouble because of a bad routing by the gateway. Using a non-
               significant slave address, the gateway will simply discard the MODBUS PDU
               with no trouble. 0xFF is recommended for the “Unit Identifier" as non-
               significant value.
               Remark : The value 0 is also accepted to communicate directly to a
               MODBUS/TCP device.
-/
/-- The Unit Identifier for a target: 0xFF (or 0) for a direct server; the
"MODBUS slave address of the remote device", 1-247, or the broadcast
address 0, behind a gateway ([TCP] 4.4.1.2). -/
def UnitIdOk : UnitTarget → Byte → Prop
  | .direct, u => DirectUnitId u
  | .gateway sl, u => (SerialSlaveAddress sl ∨ sl = 0) ∧ u.val = sl

/- Modbus text (verbatim):
[APP] 6.21:
      Response parameter description :
      Function code :     Function code 43 (decimal) 0x2B (hex)
      MEI Type            14 (0x0E) MEI Type assigned number for Device Identification
                          Interface
      ReadDevId code :    Same as request ReadDevId code : 01, 02, 03 or 04
      Conformity Level    Identification conformity level of the device and type of supported
                          access
                          0x01: basic identification (stream access only)
                          0x02: regular identification (stream access only)
                          0x03: extended identification (stream access only)
                          0x81: basic identification (stream access and individual access)
                          0x82: regular identification (stream access and individual access)
                          0x83: extended identification(stream access and individual
                          access)
      More Follows        In case of ReadDevId codes 01, 02 or 03 (stream access),
                          If the identification data doesn't fit into a single response, several
                          request/response transactions may be required.
                          0x00 : no more Object are available
                          0xFF : other identification Object are available and further
                          MODBUS transactions are required
                          In case of ReadDevId code 04 (individual access),
                          this field must be set to 00.
      Next Object Id      If "MoreFollows = FF", identification of the next Object to be
                          asked                                                               for.
                          If "MoreFollows = 00", must be set to 00 (useless)
      Number Of Objects   Number of identification Object returned in the response
                          (for an individual access, Number Of Objects = 1)
      Object0.Id          Identification of the first Object returned in the P DU (stream
                          access) or the requested Object (individual access)
-/
/-- Size of a Read Device Identification normal response carrying `objs`:
function code, MEI type, ReadDevId code, conformity level, More Follows,
Next Object Id, Number Of Objects, then per object its id, length and value
([APP] 6.21). -/
def devIdResponseSize (objs : List (Nat × Bytes)) : Nat :=
  7 + (objs.map fun o => 2 + o.2.length).sum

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
-- [APP] 4.1: an exception PDU carries a code of the [APP] 7 table. Codes 00,
-- 07 and 0C are not in it.
example : decodeResponse (.readCoils 0 1) [0x81, 0x00] = .error .badExceptionCode := by rfl
example : decodeResponse (.readCoils 0 1) [0x81, 0x07] = .error .badExceptionCode := by rfl
example : decodeResponse (.readCoils 0 1) [0x81, 0x0C] = .error .badExceptionCode := by rfl
-- [APP] 7: 08 goes with functions 20 and 21 and reference type 6; 05 goes
-- with programming commands, which no Error row of [APP] 6 lists.
example : decodeResponse (.readCoils 0 1) [0x81, 0x08] = .error .badExceptionCode := by rfl
example : decodeResponse (.readCoils 0 1) [0x81, 0x05] = .error .badExceptionCode := by rfl
example : decodeResponse (.readFileRecord [⟨6, 4, 1, 2⟩]) [0x94, 0x08] =
    .ok (.exception 0x94 0x08) := by rfl
example : decodeResponse (.other 65 []) [0xC1, 0x05] = .ok (.exception 0xC1 0x05) := by rfl
-- [APP] 6.7: the Error row of Read Exception Status lists 01 and 04 only.
example : decodeResponse .readExceptionStatus [0x87, 0x03] = .error .badExceptionCode := by rfl
example : decodeResponse .readExceptionStatus [0x87, 0x04] = .ok (.exception 0x87 0x04) := by rfl
-- [TCP] 4.4.2.2 and [APP] 7: busy and the gateway codes answer any request.
example : decodeResponse (.readCoils 0 1) [0x81, 0x06] = .ok (.exception 0x81 0x06) := by rfl
example : decodeResponse .readExceptionStatus [0x87, 0x0B] = .ok (.exception 0x87 0x0B) := by rfl
-- [APP] 5, Annex A: a reserved function code is not a request.
example : decodeRequest [0x5A, 0x00] = .error .reservedFunctionCode := by rfl
example : decodeRequest [0x41, 0x00] = .ok (.other 65 [0x00]) := by rfl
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
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example data of [APP] 6.21).
-/
private def exampleCompany : Bytes := "Company identification".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example data of [APP] 6.21).
-/
private def exampleProduct : Bytes := "Product code XX".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example data of [APP] 6.21).
-/
private def exampleLongProduct : Bytes := "Product code XXXXXXXXXXXXXXXX".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example data of [APP] 6.21).
-/
private def exampleRevision : Bytes := "V2.11".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)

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


/-! ## A connection's received bytes ([TCP] 3.1.2-3.1.3)

The MBAP Length is the only message boundary on the TCP byte stream:
"additional length information is carried in the MBAP header to allow the
recipient to recognize message boundaries even if the message has been split
into multiple packets for transmission" ([TCP] 3.1.2). `readStream` reads a
connection's received bytes as the complete ADUs at their head, in stream
order, by repeated `decodeFrame`, and says how the bytes end. -/

/-- The bytes of a well-formed ADU read back as that ADU, leaving what
follows it in the stream ([TCP] 3.1.2-3.1.3). -/
theorem decodeFrame_encodeAdu (a : Adu) (rest : Bytes) (h : a.WellFormed) :
    decodeFrame (encodeAdu a ++ rest) = .adu a rest := by
  obtain ⟨ht, hp, h1, h2⟩ := h
  have hu : ∀ n, n < 65536 → ∃ x y, u16 n = [x, y] ∧ be16 x y = n := by
    intro n hn
    refine ⟨Wire.byte (n / 256), Wire.byte (n / 256 ^ 0), rfl, ?_⟩
    show Wire.beNat (Wire.beBytes 2 n) = n
    rw [Wire.beNat_beBytes]; exact Nat.mod_eq_of_lt (by simpa using hn)
  obtain ⟨t1, t0, et, bt⟩ := hu _ ht
  obtain ⟨p1, p0, ep, bp⟩ := hu _ hp
  obtain ⟨l1, l0, el, bl⟩ := hu (a.pdu.length + 1) (by unfold maxPduLength at h2; omega)
  unfold encodeAdu
  rw [et, ep, el]
  unfold maxPduLength at h2
  simp only [List.cons_append, List.nil_append, decodeFrame, scanPrefix_short, bl, bt, bp,
    maxPduLength, List.length_append, Nat.add_sub_cancel, List.take_left', List.drop_left']
  have hn1 : ¬ a.pdu.length + 1 < 2 := by omega
  have hn2 : ¬ a.pdu.length + 1 > 253 + 1 := by omega
  have hn3 : ¬ a.pdu.length + rest.length < a.pdu.length := by omega
  simp only [hn1, hn2, hn3, ite_false]

/-- Conversely, every ADU the stream reader returns is well formed and is
exactly the bytes it consumed ([TCP] 3.1.2-3.1.3). -/
theorem decodeFrame_adu {bs rest : Bytes} {a : Adu} (h : decodeFrame bs = .adu a rest) :
    a.WellFormed ∧ bs = encodeAdu a ++ rest := by
  unfold decodeFrame at h
  simp only [scanPrefix_short] at h
  split at h
  · rename_i t1 t0 p1 p0 l1 l0 u tail
    by_cases hs : be16 l1 l0 < 2
    · simp only [hs, ite_true] at h; cases h
    by_cases hb : be16 l1 l0 > maxPduLength + 1
    · simp only [hs, hb, ite_true, ite_false] at h; cases h
    by_cases hm : tail.length < be16 l1 l0 - 1
    · simp only [hs, hb, hm, ite_true, ite_false] at h; cases h
    simp only [hs, hb, hm, ite_false, Frame.adu.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt : ∀ x y : Byte, be16 x y < 65536 := fun x y => by
      simpa using Wire.beNat_lt [x, y]
    have hback : ∀ x y : Byte, u16 (be16 x y) = [x, y] := fun x y =>
      Wire.beBytes_beNat [x, y]
    unfold maxPduLength at hb
    have hlen : (tail.take (be16 l1 l0 - 1)).length = be16 l1 l0 - 1 := by
      simp only [List.length_take]; omega
    refine ⟨⟨hlt t1 t0, hlt p1 p0, by simp only [hlen]; omega,
      by simp only [hlen, maxPduLength]; omega⟩, ?_⟩
    unfold encodeAdu
    simp only [hback, hlen]
    have : be16 l1 l0 - 1 + 1 = be16 l1 l0 := by omega
    rw [this, hback]
    simp
  · cases h

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (MBAP fields of a refused frame, record).
-/
/-- The MBAP header fields of a frame the stream reader refused
([TCP] 3.1.3). -/
structure Header where
  transactionId : Nat
  protocolId : Nat
  unitId : Byte
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (how a byte stream ends after its whole ADUs, record).
-/
/-- How a connection's received bytes end, after their complete ADUs. -/
inductive StreamEnd where
  /-- An incomplete ADU, kept until more bytes arrive. -/
  | needMore (rest : Bytes)
  /-- A Length field no ADU can have ([TCP] 3.1.3, [APP] 4.1), with the
  header that carried it. The Length field is the only message boundary
  on the stream ([TCP] 3.1.2), so no later byte of the connection can be
  framed. -/
  | error (e : FrameError) (header : Header)
  deriving DecidableEq, Repr

theorem decodeFrame_adu_shorter {bs rest : Bytes} {a : Adu} (h : decodeFrame bs = .adu a rest) :
    rest.length < bs.length := by
  obtain ⟨-, rfl⟩ := decodeFrame_adu h
  simp only [encodeAdu, List.length_append, List.length_cons, List.length_nil]
  omega

/- Modbus text (verbatim):
[TCP] 4.4.2.2, Figure 16:
                                          Parse the
                                          MBAP header

             MB Indication    [Error on MBAP ]            [MBAP OK]
             discarded

                                                                   Instantiate a
                                                                   MB Transaction

                                          [No Transaction available]             [Transaction available]

                                                                                     Parse The MB
                                                                                     PDU

                                                                       [Error on MB PDU]
                                                 MB Transaction
                                                 refused
                                                                                                 [OK]

                                                                                       MB Transaction
                                                                                       accepted

                      Figure 16: MODBUS PDU Checking activity diagram
-/
/-- The complete ADUs at the head of a connection's received bytes, in
stream order, and how the bytes end ([TCP] 3.1.2-3.1.3). -/
def readStream : Bytes → List Adu × StreamEnd
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail =>
    match h : decodeFrame (t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail) with
    | .adu a rest =>
      have := decodeFrame_adu_shorter h
      let r := readStream rest
      (a :: r.1, r.2)
    | .needMore => ([], .needMore (t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail))
    | .error e => ([], .error e ⟨be16 t1 t0, be16 p1 p0, u⟩)
  | bs => ([], .needMore bs)
termination_by bs => bs.length
decreasing_by simp only [List.length_cons] at *; omega

theorem readStream_of_adu {bs rest : Bytes} {a : Adu} (h : decodeFrame bs = .adu a rest) :
    readStream bs = (a :: (readStream rest).1, (readStream rest).2) := by
  match bs, h with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, h =>
    rw [readStream.eq_def]; dsimp only; split <;> simp_all
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h => simp [decodeFrame] at h

theorem readStream_of_needMore {bs : Bytes} (h : decodeFrame bs = .needMore) :
    readStream bs = ([], .needMore bs) := by
  match bs, h with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, h =>
    rw [readStream.eq_def]; dsimp only; split <;> simp_all
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
  | [_, _, _, _, _, _], _ => rw [readStream.eq_def]

theorem readStream_of_error {bs : Bytes} {e : FrameError} (h : decodeFrame bs = .error e) :
    ∃ t1 t0 p1 p0 l1 l0 u tail, bs = t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail ∧
      readStream bs = ([], .error e ⟨be16 t1 t0, be16 p1 p0, u⟩) := by
  match bs, h with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, h =>
    refine ⟨t1, t0, p1, p0, l1, l0, u, tail, rfl, ?_⟩
    rw [readStream.eq_def]; dsimp only; split <;> simp_all
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h => simp [decodeFrame] at h

/-- A whole ADU at the head stays one when more bytes arrive. -/
theorem decodeFrame_append_adu {bs rest : Bytes} {a : Adu} (h : decodeFrame bs = .adu a rest)
    (more : Bytes) : decodeFrame (bs ++ more) = .adu a (rest ++ more) := by
  obtain ⟨hw, rfl⟩ := decodeFrame_adu h
  rw [List.append_assoc]
  exact decodeFrame_encodeAdu a _ hw

/-- A refused header stays refused when more bytes arrive. -/
theorem decodeFrame_append_error {bs : Bytes} {e : FrameError} (h : decodeFrame bs = .error e)
    (more : Bytes) : decodeFrame (bs ++ more) = .error e := by
  match bs, h with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, h =>
    simp only [decodeFrame, scanPrefix_short, List.cons_append] at h ⊢
    by_cases hs : be16 l1 l0 < 2
    · simp only [hs, ite_true] at h ⊢; exact h
    by_cases hb : be16 l1 l0 > maxPduLength + 1
    · simp only [hs, hb, ite_true, ite_false] at h ⊢; exact h
    by_cases hm : tail.length < be16 l1 l0 - 1
    · simp only [hs, hb, hm, ite_true, ite_false] at h; cases h
    · simp only [hs, hb, hm, ite_false] at h; cases h
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h => simp [decodeFrame] at h

/-- Reading in pieces reads the same ADUs as reading at once: the bytes
kept after one read, with the bytes that arrive next, give exactly the
rest of the stream ([TCP] 3.1.2). No ADU is read twice, skipped or
reordered, however the stream is split into reads. -/
theorem readStream_append_needMore {bs rest : Bytes} {adus : List Adu}
    (h : readStream bs = (adus, .needMore rest)) (more : Bytes) :
    readStream (bs ++ more) =
      (adus ++ (readStream (rest ++ more)).1, (readStream (rest ++ more)).2) := by
  induction bs using (measure List.length).wf.induction generalizing adus with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu a r =>
    rw [readStream_of_adu hf] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [readStream_of_adu (decodeFrame_append_adu hf more),
      ih r (decodeFrame_adu_shorter hf) (Prod.ext rfl h2)]
    simp
  | .needMore =>
    rw [readStream_of_needMore hf] at h
    simp only [Prod.mk.injEq, StreamEnd.needMore.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | .error e =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    rw [he] at h; cases h

/-- After a refused header, more bytes change nothing ([TCP] 3.1.2). -/
theorem readStream_append_error {bs : Bytes} {adus : List Adu} {e : FrameError} {hd : Header}
    (h : readStream bs = (adus, .error e hd)) (more : Bytes) :
    readStream (bs ++ more) = (adus, .error e hd) := by
  induction bs using (measure List.length).wf.induction generalizing adus with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu a r =>
    rw [readStream_of_adu hf] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [readStream_of_adu (decodeFrame_append_adu hf more),
      ih r (decodeFrame_adu_shorter hf) (Prod.ext rfl h2)]
  | .needMore =>
    rw [readStream_of_needMore hf] at h; cases h
  | .error e' =>
    obtain ⟨t1, t0, p1, p0, l1, l0, u, tail, rfl, he⟩ := readStream_of_error hf
    obtain ⟨_, _, _, _, _, _, _, _, hb, he'⟩ :=
      readStream_of_error (decodeFrame_append_error hf more)
    rw [he] at h
    simp only [List.cons_append, List.cons.injEq] at hb
    obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, -⟩ := hb
    rw [he', ← h]

/-- Every ADU read is well formed, and the ADUs and the kept bytes are
exactly the bytes received ([TCP] 3.1.2-3.1.3). -/
theorem readStream_bytes {bs rest : Bytes} {adus : List Adu}
    (h : readStream bs = (adus, .needMore rest)) :
    (∀ a ∈ adus, a.WellFormed) ∧ bs = adus.flatMap encodeAdu ++ rest := by
  induction bs using (measure List.length).wf.induction generalizing adus with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu a r =>
    rw [readStream_of_adu hf] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨hw, hb⟩ := decodeFrame_adu hf
    obtain ⟨ihw, ihb⟩ := ih r (decodeFrame_adu_shorter hf) (Prod.ext rfl h2)
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw
      · exact ihw x hx
    · rw [hb]; simp only [List.flatMap_cons, List.append_assoc]; exact congrArg (encodeAdu a ++ ·) ihb
  | .needMore =>
    rw [readStream_of_needMore hf] at h
    simp only [Prod.mk.injEq, StreamEnd.needMore.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | .error e =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    rw [he] at h; cases h

/-- Every ADU read is well formed, however the bytes end. -/
theorem readStream_wellFormed {bs : Bytes} {a : Adu} (h : a ∈ (readStream bs).1) :
    a.WellFormed := by
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu b r =>
    rw [readStream_of_adu hf] at h
    rcases List.mem_cons.mp h with rfl | hx
    · exact (decodeFrame_adu hf).1
    · exact ih r (decodeFrame_adu_shorter hf) hx
  | .needMore => rw [readStream_of_needMore hf] at h; cases h
  | .error e =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    rw [he] at h; cases h

/-- The kept bytes hold no whole ADU: every ADU already buffered is read
([TCP] 3.1.2). -/
theorem readStream_needMore {bs rest : Bytes} (h : (readStream bs).2 = .needMore rest) :
    decodeFrame rest = .needMore := by
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu a r =>
    rw [readStream_of_adu hf] at h
    exact ih r (decodeFrame_adu_shorter hf) h
  | .needMore =>
    rw [readStream_of_needMore hf] at h
    cases h; exact hf
  | .error e =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    rw [he] at h; cases h

/-- A well-formed ADU's bytes are read as that ADU, then the rest. -/
theorem readStream_encodeAdu (a : Adu) (rest : Bytes) (h : a.WellFormed) :
    readStream (encodeAdu a ++ rest) = (a :: (readStream rest).1, (readStream rest).2) :=
  readStream_of_adu (decodeFrame_encodeAdu a rest h)

-- [TCP] 3.1.2: two ADUs packed into one read (the [TCP] 4.4.1.2 example
-- header, transactions 0x1501 and 0x1502) are both read, and the start of
-- a third waits for more bytes.
example : readStream [0x15, 0x01, 0x00, 0x00, 0x00, 0x06, 0xFF, 0x03, 0x00, 0x04, 0x00, 0x01,
    0x15, 0x02, 0x00, 0x00, 0x00, 0x06, 0xFF, 0x03, 0x00, 0x04, 0x00, 0x01, 0x15, 0x03] =
    ([⟨0x1501, 0, 0xFF, [0x03, 0x00, 0x04, 0x00, 0x01]⟩,
      ⟨0x1502, 0, 0xFF, [0x03, 0x00, 0x04, 0x00, 0x01]⟩], .needMore [0x15, 0x03]) := by
  show readStream (encodeAdu ⟨0x1501, 0, 0xFF, [0x03, 0x00, 0x04, 0x00, 0x01]⟩ ++
    (encodeAdu ⟨0x1502, 0, 0xFF, [0x03, 0x00, 0x04, 0x00, 0x01]⟩ ++ [0x15, 0x03])) = _
  rw [readStream_encodeAdu _ _ (by decide), readStream_encodeAdu _ _ (by decide),
    readStream_of_needMore (bs := [0x15, 0x03]) rfl]

-- [TCP] figure 16: an MBAP Length of 1 ends the stream with its header.
example : readStream [0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0xFF, 0x03] =
    ([], .error (.lengthTooSmall 1) ⟨1, 0, 0xFF⟩) := by
  obtain ⟨t1, t0, p1, p0, l1, l0, u, tail, hb, he⟩ :=
    readStream_of_error (bs := [0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0xFF, 0x03])
      (e := .lengthTooSmall 1) (by decide)
  simp only [List.cons.injEq] at hb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb
  rw [he]; rfl

end Modbus
