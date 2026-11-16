/- Modbus over TCP, client and server, as the two Modbus Organization
documents state it:

* [APP] MODBUS Application Protocol Specification V1.1b3 (April 26, 2012),
  sections 4.1, 4.2, 4.3, 4.4, 4.5, 6.1 to 6.6, 6.11, 6.12, 6.16, 6.17,
  6.19, 6.21 and 7.
  https://www.modbus.org/file/secure/modbusprotocolspecification.pdf
* [TCP] MODBUS Messaging on TCP/IP Implementation Guide V1.0b (October 24,
  2006), sections 3.1.2, 3.1.3, 4.2.1 and 4.4.
  https://www.modbus.org/file/secure/messagingimplementationguide.pdf

Neither is an IETF RFC, so there is no rfc-editor.org text. Every rule below
was checked against the text of these two PDFs.

What this file states:

* Bytes on the wire: big-endian fields [APP 4.2], the 7-byte MBAP header
  [TCP 3.1.3], request and response PDUs byte for byte for function codes
  1, 2, 3, 4, 5, 6, 15, 16, 22, 23 and 43/14 [APP 6.1-6.6, 6.11, 6.12,
  6.16, 6.17, 6.21], exception PDUs [APP 4.1, 7], and the response ADU a
  server builds [TCP 4.4.2.5].
* Read Device Identification, 43/14 [APP 6.21]: the device's objects
  (VendorName, ProductCode and MajorMinorRevision mandatory), its
  conformity level, stream access with More Follows and Next Object Id,
  individual access, and the exceptions 02 and 03 (`DeviceIdentity`,
  `DeviceIdAnswer`, `StreamReads`).
* Stream delimiting by the MBAP length [TCP 3.1.2], and the connection
  that joins the framing machine to the client or the server
  (`ConnTransition`): the machine sees a receive event only when the framing
  machine delivers its next frame, in stream order and exactly once, and
  the two close together. `conn_deliver_delimited` proves that every
  delivered PDU has exactly the length its header gives.
* The effect of processing on the holding registers [APP 4.3, 6.3, 6.6,
  6.12, 6.16, 6.17], including the mask write of function 22 and "the
  write operation is performed before the read" of function 23
  (`HoldingRegisterRule`). It binds whoever processes the request, the
  server itself or the user application [TCP 4.4.2.3 Figure 17], and is
  stated as `ProcessingObligation`. The transitions of the server carry no
  register data, so no transition carries this rule.
* Which exception a refused request gets. 01 always comes first
  [TCP 4.4.2.2; APP 4.5 Figure 9]. For the rest the APP document gives two
  orders: the generic Figure 9 validates the data address (02) before the
  data value (03), while the per-function Figures 11 to 16, 21, 22 and 27
  check the value (03) before the address (02). Both are in the document,
  so a request that fails the value check and carries a parsable address
  may be refused with 03 or with 02 (`Refuses`). Figure 26 (function 22)
  checks the address first, as Figure 9 does.
* The client [TCP 4.4.1]: a table of 1 to 16 pending transactions with
  unique transaction identifiers, the response timer with retries, discard
  of responses that match no transaction already sent, and positive and
  negative confirmations to the user application (Figures 11, 12 and 13).
* The server [TCP 4.4.2]: discard of indications whose protocol
  identifier is not Modbus (Figure 16), a table of 1 to 16 transactions, exception 06 when it is
  full, the service handed to the user application with the answers the
  figures allow (Figure 15, 17), and release of the transaction once the
  response is sent [TCP 4.4.2.5].
* Progress, over whole runs. `ServerLiveness` and `ClientLiveness` are the
  engine's own obligations: a built response is eventually handed to the
  TCP management [TCP 4.4.2.1 Figure 15 "Send response to TCP_Mgt";
  4.4.2.5], and a request waiting to be sent is eventually sent or its send
  fails [TCP 4.4.1.1 Figure 11 "Send MODBUS request To TCP management"].
  The only assumption about the environment is `ClockFair`: time passes, so
  ticks with ever later clock readings keep coming. The response timer
  [TCP 4.4.1.1] and the server deadline (below) are timers; a run with a
  stopped clock has no timers at all. From these,
  `server_answers_every_transaction` proves that every accepted server
  transaction is eventually
  released with its response sent (or the connection closed), and
  `client_ends_every_transaction` proves that every pending client
  transaction eventually leaves the table, each time with a confirmation
  for its demand (`client_leave_confirms`), retries included. Both hold of
  whole connections too (`server_connection_answers`,
  `client_connection_ends`), where byte and delivery steps interleave
  with the machine's own.

Allowed choices are relations, not schedules. The order in which a server
sends ready responses, the transaction identifiers a client picks, the
data a user application reads, and which of the allowed answers a user
application gives are all left open where the documents leave them open.

Left out, with the reason:

* Serial-line-only functions 7, 8, 11, 12 and 17 [APP 6.7-6.10, 6.13]:
  they are defined for serial line only. A server answers them 01.
* Functions 20, 21 and 24 [APP 6.14, 6.15, 6.18]. This is a scoping
  decision, not a rule of the documents: all three are public codes that
  work over TCP. 20 and 21 address file records and 24 a FIFO queue. They
  are rare in the clients and scanners this engine must serve, which read
  and write the four primary tables of APP 4.3 and identify devices with
  43/14. A server answers these codes 01, which APP 7 defines for exactly
  this case ("The function code received in the query is not an allowable
  action for the server"; TCP 4.4.2.2); a client never sends them.
* MEI type 13, CANopen General Reference [APP 6.20]: its PDUs are defined
  in a CiA document, not in APP. A server answers 43 with any MEI type but
  14 with 01: MEI types 0-12 and 15-255 are reserved ("shall not be part of
  this published Specification", APP 6.19), and 13 is outside this engine.
  The documents give no exception for an unknown MEI type; 01 is APP 7's
  "not an allowable action for the server".
* Gateways [TCP 3.1.3, 4.4.1.2]: forwarding by unit identifier and
  exceptions 0A and 0B belong to a gateway, which this engine is not.
* Exceptions 05 and 08 [APP 7]: 05 is for programming commands and 08 for
  functions 20 and 21, neither of which is here.
* TCP connection setup, connection pools, port 502, keep-alive and access
  control [TCP 4.2, 4.3]: the connection is already open when this engine
  runs, and it ends with the `close` event. TCP 4.2.1.1 lets either side
  close a connection at any time ("This connection will be closed if a
  termination arrived from the network or decided locally on the device"),
  so `close` is always allowed.

Choices the documents leave open, and how this file states them:

* A request function code of 128 or more [APP 4.1 reserves 128-255 for
  exception responses]. No response is defined for it. The server may
  answer 01 with the function byte unchanged, or discard it.
* An MBAP length of 0 cannot be delimited (the header promises fewer bytes
  than the header itself carries). The documents say nothing; the receiver
  closes the connection.
* A delimited frame with protocol identifier 0 whose PDU is empty (length
  1) or longer than the 253 bytes of APP 4.1 (length above 254). Figure 16
  of TCP 4.4.2.2 checks only the protocol identifier before instantiating a
  transaction, and the documents give no rule for these lengths. So a
  server may discard the frame, close the connection, or go on as Figure 16
  does: 06 when the table is full, else refuse the request with the
  exception `Refuses` gives (01 or 03, since every data field of an
  over-long PDU has the wrong size). An empty PDU has no function code to
  answer, so only discard and close apply to it (`ServerTransition`
  `lengthDiscard`, `lengthClose`, `busy`, `refuse`). A client reads such a
  response as one whose "format ... is incorrect" [TCP 4.4.1.3] and sends
  a negative confirmation (`confirm`).
* Which objects "match a known object" in a stream read of 43/14
  [APP 6.21]. This file reads it as the objects of the stream asked for
  (the categories up to the code asked for, capped at the device's
  conformity level, "It must respond in accordance with its actual
  conformity level"); any other Object Id restarts the stream at its first
  object. APP does not say how the objects of a stream are ordered; this
  file streams them by increasing Object Id, the order its examples use.
  A stream response carries as many whole objects as fit: the documents
  segment only when "the identification data doesn't fit into a single
  response".
* A 43/14 request with individual access (code 04) to a device whose
  conformity level allows stream access only. The documents give no rule;
  this file answers 03, the exception APP 6.21 gives when "the Read device
  ID code is illegal".
* A 43/14 request with an illegal Read Device ID code. The text gives 03;
  Figure 30 checks "Object Id OK" (02) before "Read deviceId Code OK" (03).
  Both are allowed (`Refuses`).
* The padding bits in the last byte of an FC15 request or an FC1/FC2
  response "should be zero-filled" [APP 6.11] and "will be padded with
  zeros" [APP 6.1, 6.2]. Senders here zero-fill; receivers ignore them.
* The server's deadline for its user application. The documents set no
  server timer. The engine is configured with one, and an application that
  has not answered by then is a server failure, answered 04 [APP 7: "An
  unrecoverable error occurred while the server was attempting to perform
  the requested action"; TCP 4.4.2.5]. This is what makes every accepted
  transaction end in a response, as Figure 15 requires.
-/

namespace Spec

/-! ## Bytes [APP 4.2] -/

/-- Every element is an octet. -/
def Octets (bytes : List Nat) : Prop := ∀ b ∈ bytes, b < 256

/-- [APP 4.2] "MODBUS uses a 'big-Endian' representation for addresses and
data items ... the most significant byte is sent first." -/
def be16 (v : Nat) : List Nat := [v / 256 % 256, v % 256]

/-- The 16-bit value of a high byte and a low byte [APP 4.2]. -/
def word (hi lo : Nat) : Nat := hi * 256 + lo

/-- Consecutive big-endian 16-bit values [APP 6.3, 6.4, 6.12: "two bytes per
register ... the first byte contains the high order bits"]. -/
def words : List Nat → List Nat
  | hi :: lo :: rest => word hi lo :: words rest
  | _ => []

/-- The value of up to eight bits, the first bit in the least significant
position [APP 6.1: "The LSB of the first data byte contains the output
addressed in the query"]. -/
def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsValue bs

/-- [APP 6.1, 6.2, 6.11] N = quantity / 8, plus one if the remainder is not 0. -/
def byteCount (quantity : Nat) : Nat := (quantity + 7) / 8

/-- Bits packed one per bit, LSB first, from low order to high order in
subsequent bytes, with the unused high bits of the last byte zero
[APP 6.1, 6.2, 6.11]. -/
def packBits (bits : List Bool) : List Nat :=
  (List.range (byteCount bits.length)).map fun i => bitsValue ((bits.drop (8 * i)).take 8)

/-- The first `quantity` bits of packed bytes [APP 6.1, 6.2, 6.11]; padding
bits are ignored. -/
def unpackBits (bytes : List Nat) (quantity : Nat) : List Bool :=
  (List.range quantity).map fun i => (bytes.getD (i / 8) 0).testBit (i % 8)

/-! ## MBAP header [TCP 3.1.3] -/

structure Header where
  transaction : Nat
  protocol : Nat
  length : Nat
  unit : Nat

/-- [TCP 3.1.3] Transaction identifier (2 bytes), protocol identifier
(2 bytes), length (2 bytes), unit identifier (1 byte); "The header is 7
bytes long"; "the different fields are encoded in Big-endian". -/
def Header.encode (h : Header) : List Nat :=
  be16 h.transaction ++ be16 h.protocol ++ be16 h.length ++ [h.unit]

def Header.decode : List Nat → Option Header
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: _ =>
      some ⟨word t1 t0, word p1 p0, word l1 l0, u⟩
  | _ => none

/-- Every field fits its width [TCP 3.1.3]. -/
def Header.Fits (h : Header) : Prop :=
  h.transaction < 65536 ∧ h.protocol < 65536 ∧ h.length < 65536 ∧ h.unit < 256

/-- [TCP 3.1.3] "Protocol Identifier ... 0 = MODBUS protocol". -/
def modbusProtocol : Nat := 0

/-- [APP 4.1] "MODBUS PDU for serial line communication = 256 - Server
address (1 byte) - CRC (2 bytes) = 253 bytes", and the TCP ADU is that PDU
plus the 7-byte MBAP: 260 bytes. -/
def maxPdu : Nat := 253

/-- "MBAP OK" in [TCP 4.4.2.2] Figure 16: "The Protocol Identifier field
has to be checked : If it is different from MODBUS protocol type, the
indication is simply discarded." This is the only MBAP check the figure
names. -/
def Header.Ok (h : Header) : Prop := h.protocol = modbusProtocol

instance (h : Header) : Decidable h.Ok := by
  unfold Header.Ok; infer_instance

/-- The length counts the unit identifier plus a PDU of 1 to 253 bytes
([TCP 3.1.3] "a byte count of the following fields, including the Unit
Identifier and data fields"; [APP 4.1] a PDU has a one-byte function code
and at most 253 bytes). The documents give no rule for a frame outside it;
the header lists the outcomes this file allows. -/
def Header.LengthOk (h : Header) : Prop := 2 ≤ h.length ∧ h.length ≤ maxPdu + 1

instance (h : Header) : Decidable h.LengthOk := by
  unfold Header.LengthOk; infer_instance

/-! ## Delimiting the byte stream [TCP 3.1.2] -/

/-- [TCP 3.1.2] "additional length information is carried in the MBAP header
to allow the recipient to recognize message boundaries even if the message
has been split into multiple packets". A frame is the 7-byte header and
`length - 1` more bytes, whatever the protocol identifier says: a frame
with an MBAP error is still delimited, so that it can be discarded
(Figure 16). The header bytes of a frame are its header's encoding; the
remaining PDU bytes follow. -/
inductive Framing : List Nat → Header → List Nat → List Nat → Prop where
  | complete (h : Header) (wire pdu rest : List Nat)
      (header : Header.decode wire = some h) (size : wire.length = 7)
      (delimited : 1 ≤ h.length) (body : pdu.length + 1 = h.length) :
      Framing (wire ++ pdu ++ rest) h pdu rest

/-- Some continuation of these bytes is a frame: a receiver must keep
reading. -/
def CanFrame (bytes : List Nat) : Prop :=
  ∃ continuation h pdu rest, Framing (bytes ++ continuation) h pdu rest

inductive ReceiveState where
  | collecting (bytes : List Nat)
  | frame (h : Header) (pdu rest : List Nat)
  | closed

inductive ReceiveEvent where
  | bytes (chunk : List Nat)
  | deliver
  | close

inductive ReceiveTransition : ReceiveState → ReceiveEvent → ReceiveState → Prop where
  | incomplete (held chunk) (octets : Octets chunk) (possible : CanFrame (held ++ chunk))
      (incomplete : ¬∃ h pdu rest, Framing (held ++ chunk) h pdu rest) :
      ReceiveTransition (.collecting held) (.bytes chunk) (.collecting (held ++ chunk))
  | complete (held chunk h pdu rest) (octets : Octets chunk)
      (framed : Framing (held ++ chunk) h pdu rest) :
      ReceiveTransition (.collecting held) (.bytes chunk) (.frame h pdu rest)
  /- An MBAP length of 0 cannot be delimited; the documents say nothing, and
  the receiver closes (see the header). -/
  | undelimitable (held chunk) (octets : Octets chunk) (impossible : ¬CanFrame (held ++ chunk)) :
      ReceiveTransition (.collecting held) (.bytes chunk) .closed
  | deliver (h pdu rest) : ReceiveTransition (.frame h pdu rest) .deliver (.collecting rest)
  | close (s) : ReceiveTransition s .close .closed

/-- A header and PDU as a delivered frame carries them: the length field is
"a byte count of the following fields, including the Unit Identifier and
data fields" [TCP 3.1.3], so the PDU is `length - 1` bytes. In a
connection (`ConnTransition`) the receive events of the client and the
server carry exactly the header and PDU of the frame the framing machine
delivers, and `conn_deliver_delimited` proves this of each of them. With
`Header.LengthOk` it bounds the PDU by 253 bytes [APP 4.1]. -/
def Delimited (h : Header) (pdu : List Nat) : Prop := pdu.length + 1 = h.length

def ReceiveState.isClosed : ReceiveState → Bool
  | .closed => true
  | _ => false

/-- A frame the receiver holds is delimited. -/
def ReceiveState.Delimits : ReceiveState → Prop
  | .frame h pdu _ => Delimited h pdu
  | _ => True

/-! ## Requests [APP 6.1-6.6, 6.11, 6.12, 6.16, 6.17, 6.21] -/

/-- A device identification object [APP 6.21]: "Object ID", "Object
length", "Object Value". The length is the value's length. -/
structure DevObject where
  id : Nat
  value : List Nat
  deriving DecidableEq

/-- [APP 6.21] "Read Device ID code": 01 basic, 02 regular, 03 extended
(stream access), 04 one specific object (individual access). -/
def isStreamCode (code : Nat) : Prop := code = 1 ∨ code = 2 ∨ code = 3

/-- The eleven requests in scope, decoded. In the PDU, data items are
addressed from 0 [APP 4.4: "In a MODBUS PDU each data is addressed from 0 to
65535"]. -/
inductive Request where
  /-- [APP 6.1] 01 Read Coils. -/
  | readCoils (address quantity : Nat)
  /-- [APP 6.2] 02 Read Discrete Inputs. -/
  | readDiscreteInputs (address quantity : Nat)
  /-- [APP 6.3] 03 Read Holding Registers. -/
  | readHoldingRegisters (address quantity : Nat)
  /-- [APP 6.4] 04 Read Input Registers. -/
  | readInputRegisters (address quantity : Nat)
  /-- [APP 6.5] 05 Write Single Coil: 0xFF00 is ON, 0x0000 is OFF. -/
  | writeSingleCoil (address : Nat) (on : Bool)
  /-- [APP 6.6] 06 Write Single Register. -/
  | writeSingleRegister (address value : Nat)
  /-- [APP 6.11] 15 Write Multiple Coils. -/
  | writeMultipleCoils (address : Nat) (values : List Bool)
  /-- [APP 6.12] 16 Write Multiple Registers. -/
  | writeMultipleRegisters (address : Nat) (values : List Nat)
  /-- [APP 6.16] 22 Mask Write Register: the holding register at `address`
  becomes `maskWrite current andMask orMask`. -/
  | maskWriteRegister (address andMask orMask : Nat)
  /-- [APP 6.17] 23 Read/Write Multiple registers: `values` are written from
  `writeAddress`, then `readQuantity` registers are read from `readAddress`;
  "The write operation is performed before the read." -/
  | readWriteMultipleRegisters (readAddress readQuantity writeAddress : Nat) (values : List Nat)
  /-- [APP 6.21] 43/14 Read Device Identification: Read Device ID code
  `code`, starting (stream) or requested (individual) Object Id
  `objectId`. -/
  | readDeviceId (code objectId : Nat)
  deriving DecidableEq

/-- [APP 6.16] "Result = (Current Contents AND And_Mask) OR (Or_Mask AND
(NOT And_Mask))", on 16-bit registers. The protocol carries only the
masks; `HoldingRegisterRule.maskWrite` applies it to the register. -/
def maskWrite (current andMask orMask : Nat) : Nat :=
  (current &&& andMask) ||| (orMask &&& (0xFFFF ^^^ andMask))

/-- The function code of each request [APP 5.1, 6]. -/
def Request.function : Request → Nat
  | .readCoils .. => 1
  | .readDiscreteInputs .. => 2
  | .readHoldingRegisters .. => 3
  | .readInputRegisters .. => 4
  | .writeSingleCoil .. => 5
  | .writeSingleRegister .. => 6
  | .writeMultipleCoils .. => 15
  | .writeMultipleRegisters .. => 16
  | .maskWriteRegister .. => 22
  | .readWriteMultipleRegisters .. => 23
  | .readDeviceId .. => 43

/-- [APP 6.19, 6.21] "MEI Type ... 0x0E": the MEI type of Read Device
Identification. -/
def meiDeviceId : Nat := 0x0E

/-- The field ranges of each request table:
[APP 6.1] Starting Address 0x0000 to 0xFFFF, Quantity of coils 1 to 2000;
[APP 6.2] Quantity of Inputs 1 to 2000;
[APP 6.3] Quantity of Registers 1 to 125;
[APP 6.4] Quantity of Input Registers 0x0001 to 0x007D;
[APP 6.5] Output Address 0x0000 to 0xFFFF;
[APP 6.6] Register Value 0x0000 to 0xFFFF;
[APP 6.11] Quantity of Outputs 0x0001 to 0x07B0;
[APP 6.12] Quantity of Registers 0x0001 to 0x007B;
[APP 6.16] Reference Address, And_Mask and Or_Mask 0x0000 to 0xFFFF;
[APP 6.17] Read Starting Address 0x0000 to 0xFFFF, Quantity to Read 0x0001
to 0x007D, Write Starting Address 0x0000 to 0xFFFF, Quantity to Write
0x0001 to 0x0079;
[APP 6.21] Read Device ID code 01 / 02 / 03 / 04, Object Id 0x00 to 0xFF.
A client must not send a request outside them. The sum of address and
quantity is not a field; checking it is the server's job (02). -/
def Request.WellFormed : Request → Prop
  | .readCoils a n | .readDiscreteInputs a n => a < 65536 ∧ 1 ≤ n ∧ n ≤ 2000
  | .readHoldingRegisters a n | .readInputRegisters a n => a < 65536 ∧ 1 ≤ n ∧ n ≤ 125
  | .writeSingleCoil a _ => a < 65536
  | .writeSingleRegister a v => a < 65536 ∧ v < 65536
  | .writeMultipleCoils a vs => a < 65536 ∧ 1 ≤ vs.length ∧ vs.length ≤ 1968
  | .writeMultipleRegisters a vs =>
      a < 65536 ∧ 1 ≤ vs.length ∧ vs.length ≤ 123 ∧ ∀ v ∈ vs, v < 65536
  | .maskWriteRegister a andMask orMask => a < 65536 ∧ andMask < 65536 ∧ orMask < 65536
  | .readWriteMultipleRegisters ra rn wa vs =>
      ra < 65536 ∧ 1 ≤ rn ∧ rn ≤ 0x7D ∧ wa < 65536 ∧ 1 ≤ vs.length ∧ vs.length ≤ 0x79 ∧
        ∀ v ∈ vs, v < 65536
  | .readDeviceId code oid => 1 ≤ code ∧ code ≤ 4 ∧ oid < 256

/-- [APP 6.5] "A value of FF 00 hex requests the output to be ON. A value of
00 00 requests it to be OFF." -/
def coilValue (on : Bool) : List Nat := if on then [0xFF, 0x00] else [0x00, 0x00]

/-- The request PDU, byte for byte. Each line cites its request table.
[APP 6.11] Byte Count N = byteCount quantity; [APP 6.12] Byte Count
2 x N; [APP 6.16] address, And_Mask, Or_Mask; [APP 6.17] read address,
quantity to read, write address, quantity to write, Write Byte Count 2 x N,
then the values; [APP 6.21] function, MEI Type 0x0E, Read Device ID code,
Object Id. -/
def Request.encode : Request → List Nat
  | .readCoils a n => [1] ++ be16 a ++ be16 n
  | .readDiscreteInputs a n => [2] ++ be16 a ++ be16 n
  | .readHoldingRegisters a n => [3] ++ be16 a ++ be16 n
  | .readInputRegisters a n => [4] ++ be16 a ++ be16 n
  | .writeSingleCoil a on => [5] ++ be16 a ++ coilValue on
  | .writeSingleRegister a v => [6] ++ be16 a ++ be16 v
  | .writeMultipleCoils a vs =>
      [15] ++ be16 a ++ be16 vs.length ++ [byteCount vs.length] ++ packBits vs
  | .writeMultipleRegisters a vs =>
      [16] ++ be16 a ++ be16 vs.length ++ [2 * vs.length] ++ vs.flatMap be16
  | .maskWriteRegister a andMask orMask => [22] ++ be16 a ++ be16 andMask ++ be16 orMask
  | .readWriteMultipleRegisters ra rn wa vs =>
      [23] ++ be16 ra ++ be16 rn ++ be16 wa ++ be16 vs.length ++ [2 * vs.length] ++
        vs.flatMap be16
  | .readDeviceId code oid => [43, meiDeviceId, code, oid]

/-! ## Exception codes [APP 7, TCP 4.4.2.5] -/

/-- The exception codes a server in scope can send [APP 7 table]. 05, 08,
0A and 0B are out of scope (see the header). -/
inductive ExceptionCode where
  /-- 01 ILLEGAL FUNCTION. -/
  | illegalFunction
  /-- 02 ILLEGAL DATA ADDRESS. -/
  | illegalDataAddress
  /-- 03 ILLEGAL DATA VALUE. -/
  | illegalDataValue
  /-- 04 SERVER DEVICE FAILURE. -/
  | serverDeviceFailure
  /-- 06 SERVER DEVICE BUSY [TCP 4.4.2.2: "no more transactions available"]. -/
  | serverDeviceBusy
  deriving DecidableEq

def ExceptionCode.code : ExceptionCode → Nat
  | .illegalFunction => 0x01
  | .illegalDataAddress => 0x02
  | .illegalDataValue => 0x03
  | .serverDeviceFailure => 0x04
  | .serverDeviceBusy => 0x06

/-- [APP 4.1] "exception-function_code = [1 byte] MODBUS function code +
0x80"; [APP 7] "the server sets the MSB of the function code to 1". Equal
to `f + 0x80` for every request code below 128. -/
def exceptionFunction (f : Nat) : Nat := f ||| 0x80

/-! ## Request checking [APP 4.5, 6, 7; TCP 4.4.2.2] -/

/-- The outcome of checking a request PDU. -/
inductive Check where
  | accept (q : Request)
  | refuse (code : ExceptionCode)

def supported (f : Nat) : Bool := f ∈ [1, 2, 3, 4, 5, 6, 15, 16, 22, 23, 43]

/-- APP Figures 11 to 14: "0x0001 ≤ Quantity ≤ limit" fails with 03; then
"Starting Address + Quantity == OK" fails with 02. The protocol part of the
address check is that the block ends within the 65536 PDU addresses
[APP 4.4]; the device part is the user application's (`AppAnswer`). A
data field of the wrong size is 03 [APP 7, 03: "the implied length is
incorrect"]. -/
def checkRead (limit : Nat) (make : Nat → Nat → Request) : List Nat → Check
  | [a1, a0, q1, q0] =>
      if ¬(1 ≤ word q1 q0 ∧ word q1 q0 ≤ limit) then .refuse .illegalDataValue
      else if 65536 < word a1 a0 + word q1 q0 then .refuse .illegalDataAddress
      else .accept (make (word a1 a0) (word q1 q0))
  | _ => .refuse .illegalDataValue

/-- The check a server applies to a request PDU with function code `f` and
data bytes `data`, in the order the per-function figures give (`Refuses`
adds the order of Figure 9).

* [TCP 4.4.2.2] "The function code is first controlled: in case of
  invalidity a MODBUS exception response is built (Exception code 1)".
  Function code 0 is not valid [APP 4.1].
* [APP Figure 15] FC5: "Output Value == 0x0000 OR 0xFF00" else 03; the
  output address is the device's (02 from the application).
* [APP Figure 16] FC6: "0x0000 ≤ Register Value ≤ 0xFFFF", always true of
  two bytes; the address is the device's.
* [APP Figure 21] FC15: "0x0001 ≤ Quantity of Outputs ≤ 0x07B0 AND Byte
  Count = N*" else 03, then the address, else 02.
* [APP Figure 22] FC16: "0x0001 ≤ Quantity of Registers ≤ 0x007B AND Byte
  Count == Quantity of Registers x 2" else 03, then the address, else 02.
* [APP Figure 26] FC22: "Reference Address == OK" else 02, the device's
  part (02 from the application); then "AND_Mask == OK AND OR_Mask == OK"
  else 03, always true of two bytes each.
* [APP Figure 27] FC23: "0x0001 ≤ Quantity of Read ≤ 0x007D AND 0x0001 ≤
  Quantity of Write ≤ 0x0079 AND Byte Count == Quantity of Write x 2" else
  03; then "Read Starting Address + Quantity of Read == OK AND Write
  Starting Address + Quantity of Write == OK" else 02.
* [APP 6.21, Figure 30] 43/14: "An exception code 03 is sent back in the
  response if the Read device ID code is illegal"; a request of the wrong
  size is 03 too [APP 7]. Whether the Object Id is known depends on the
  device (`DeviceIdAnswer`). 43 with another MEI type is 01 (see the
  header).
-/
def check (f : Nat) (data : List Nat) : Check :=
  if !supported f then .refuse .illegalFunction else
  match f, data with
  | 1, data => checkRead 2000 .readCoils data
  | 2, data => checkRead 2000 .readDiscreteInputs data
  | 3, data => checkRead 125 .readHoldingRegisters data
  | 4, data => checkRead 125 .readInputRegisters data
  | 5, [a1, a0, v1, v0] =>
      if word v1 v0 = 0xFF00 then .accept (.writeSingleCoil (word a1 a0) true)
      else if word v1 v0 = 0x0000 then .accept (.writeSingleCoil (word a1 a0) false)
      else .refuse .illegalDataValue
  | 6, [a1, a0, v1, v0] => .accept (.writeSingleRegister (word a1 a0) (word v1 v0))
  | 15, a1 :: a0 :: q1 :: q0 :: n :: values =>
      if ¬(1 ≤ word q1 q0 ∧ word q1 q0 ≤ 0x07B0 ∧ n = byteCount (word q1 q0) ∧
          values.length = n) then .refuse .illegalDataValue
      else if 65536 < word a1 a0 + word q1 q0 then .refuse .illegalDataAddress
      else .accept (.writeMultipleCoils (word a1 a0) (unpackBits values (word q1 q0)))
  | 16, a1 :: a0 :: q1 :: q0 :: n :: values =>
      if ¬(1 ≤ word q1 q0 ∧ word q1 q0 ≤ 0x007B ∧ n = 2 * word q1 q0 ∧
          values.length = n) then .refuse .illegalDataValue
      else if 65536 < word a1 a0 + word q1 q0 then .refuse .illegalDataAddress
      else .accept (.writeMultipleRegisters (word a1 a0) (words values))
  | 22, [a1, a0, m1, m0, o1, o0] =>
      .accept (.maskWriteRegister (word a1 a0) (word m1 m0) (word o1 o0))
  | 23, r1 :: r0 :: rq1 :: rq0 :: w1 :: w0 :: wq1 :: wq0 :: n :: values =>
      if ¬(1 ≤ word rq1 rq0 ∧ word rq1 rq0 ≤ 0x007D ∧ 1 ≤ word wq1 wq0 ∧
          word wq1 wq0 ≤ 0x0079 ∧ n = 2 * word wq1 wq0 ∧ values.length = n) then
        .refuse .illegalDataValue
      else if 65536 < word r1 r0 + word rq1 rq0 ∨ 65536 < word w1 w0 + word wq1 wq0 then
        .refuse .illegalDataAddress
      else .accept (.readWriteMultipleRegisters (word r1 r0) (word rq1 rq0) (word w1 w0)
        (words values))
  | 43, mei :: rest =>
      if mei ≠ meiDeviceId then .refuse .illegalFunction
      else match rest with
        | [code, oid] =>
          if 1 ≤ code ∧ code ≤ 4 then .accept (.readDeviceId code oid)
          else .refuse .illegalDataValue
        | _ => .refuse .illegalDataValue
  | _, _ => .refuse .illegalDataValue

/-- The request carries every fixed field of its function, so its data
address can be read: four data bytes for functions 1 to 6, six for 22, and
at least the fields before the byte count for 15, 16 and 23 [APP 6]. -/
def addressParses : Nat → List Nat → Bool
  | 1, [_, _, _, _] | 2, [_, _, _, _] | 3, [_, _, _, _] | 4, [_, _, _, _]
  | 5, [_, _, _, _] | 6, [_, _, _, _] => true
  | 15, _ :: _ :: _ :: _ :: _ :: _ | 16, _ :: _ :: _ :: _ :: _ :: _ => true
  | 22, [_, _, _, _, _, _] => true
  | 23, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => true
  | 43, [_, _, _] => true
  | _, _ => false

/-- The exceptions a server may refuse a request with.

* `ordered`: the order of the per-function figures (`check`).
* `addressFirst`: the order of [APP 4.5 Figure 9], "Validate data Address"
  ([invalid] → "ExceptionCode = 2") before "Validate data value" ([invalid]
  → "ExceptionCode = 3"). When the value check fails, a server following
  Figure 9 answers 02 if the address is invalid. Part of that validity is
  the device's own map [APP 4.3, 4.4: the mapping "is totally vendor device
  specific"], which this file leaves to the user application (`AppAnswer`
  allows 02 for any accepted request). So 02 is allowed for every request
  that fails the value check and carries a readable address. 01 has no
  alternative: the function code is checked first in both orders
  [TCP 4.4.2.2; Figure 9].

For 43/14 Figure 30 likewise checks "Object Id OK" (else 02) before "Read
deviceId Code OK" (else 03), while the text of APP 6.21 gives 03 for an
illegal code; a request with an illegal code may get either. -/
inductive Refuses : Nat → List Nat → ExceptionCode → Prop where
  | ordered (f data code) (checked : check f data = .refuse code) : Refuses f data code
  | addressFirst (f data) (isSupported : supported f = true)
      (value : check f data = .refuse .illegalDataValue) (parses : addressParses f data = true) :
      Refuses f data .illegalDataAddress

/-! ## Responses [APP 4.1, 6.1-6.6, 6.11, 6.12, 6.16, 6.17, 7] -/

/-- A response PDU, decoded. -/
inductive Reply where
  /-- [APP 6.1] Coil Status. -/
  | coils (values : List Bool)
  /-- [APP 6.2] Input Status. -/
  | discreteInputs (values : List Bool)
  /-- [APP 6.3] Register value. -/
  | holdingRegisters (values : List Nat)
  /-- [APP 6.4] Input Registers. -/
  | inputRegisters (values : List Nat)
  /-- [APP 6.5] "The normal response is an echo of the request". -/
  | wroteCoil (address : Nat) (on : Bool)
  /-- [APP 6.6] "The normal response is an echo of the request". -/
  | wroteRegister (address value : Nat)
  /-- [APP 6.11] "returns the function code, starting address, and quantity
  of coils forced". -/
  | wroteCoils (address quantity : Nat)
  /-- [APP 6.12] "returns the function code, starting address, and quantity
  of registers written". -/
  | wroteRegisters (address quantity : Nat)
  /-- [APP 6.16] "The normal response is an echo of the request". -/
  | maskedRegister (address andMask orMask : Nat)
  /-- [APP 6.17] "The normal response contains the data from the group of
  registers that were read." -/
  | readWriteRegisters (values : List Nat)
  /-- [APP 6.21] "Read Device ID code", "Conformity level", "More Follows",
  "Next Object Id", then the objects ("Number of objects" is their
  count). -/
  | deviceIdentification (code conformity moreFollows nextObject : Nat) (objects : List DevObject)
  /-- [APP 4.1, 7] An exception response to a request with function code
  `function`, carrying `code`. -/
  | exception (function code : Nat)
  deriving DecidableEq

def Reply.isException : Reply → Bool
  | .exception .. => true
  | _ => false

/-- The response PDU, byte for byte.
[APP 6.1, 6.2] Byte count N*, then the packed statuses;
[APP 6.3, 6.4] Byte count 2 x N*, then two bytes per register;
[APP 6.5, 6.6] function, address and value, echoed;
[APP 6.11, 6.12] function, starting address and quantity;
[APP 6.16] function, address and masks, echoed;
[APP 6.17] Byte Count 2 x N', then two bytes per register read;
[APP 6.21] function, MEI Type, Read Device ID code, Conformity level, More
Follows, Next Object Id, Number of objects, then for each object its id,
length and value;
[APP 4.1] exception: function code + 0x80, then the exception code. -/
def Reply.encode : Reply → List Nat
  | .coils vs => [1, byteCount vs.length] ++ packBits vs
  | .discreteInputs vs => [2, byteCount vs.length] ++ packBits vs
  | .holdingRegisters vs => [3, 2 * vs.length] ++ vs.flatMap be16
  | .inputRegisters vs => [4, 2 * vs.length] ++ vs.flatMap be16
  | .wroteCoil a on => [5] ++ be16 a ++ coilValue on
  | .wroteRegister a v => [6] ++ be16 a ++ be16 v
  | .wroteCoils a n => [15] ++ be16 a ++ be16 n
  | .wroteRegisters a n => [16] ++ be16 a ++ be16 n
  | .maskedRegister a andMask orMask => [22] ++ be16 a ++ be16 andMask ++ be16 orMask
  | .readWriteRegisters vs => [23, 2 * vs.length] ++ vs.flatMap be16
  | .deviceIdentification code conf more next objs =>
      [43, meiDeviceId, code, conf, more, next, objs.length] ++
        objs.flatMap fun o => o.id :: o.value.length :: o.value
  | .exception f code => [exceptionFunction f, code]

/-- [APP 6.21] Conformity level: "0x01 or 0x02 or 0x03 or 0x81 or 0x82 or
0x83". -/
def conformityLevels : List Nat := [0x01, 0x02, 0x03, 0x81, 0x82, 0x83]

/-- [APP 6.21] More Follows: "0x00 : no more Object are available", "0xFF
: other identification Object are available". -/
def moreFollowsFF : Nat := 0xFF

/-- `r` is a correct normal response to `q`: the function code is echoed
[APP 4.5: "the response function code = the request function code"], the
data has the request's quantity, registers are 16 bits, and writes are
echoed as their tables say. -/
def Reply.answers : Request → Reply → Bool
  | .readCoils _ n, .coils vs => vs.length == n
  | .readDiscreteInputs _ n, .discreteInputs vs => vs.length == n
  | .readHoldingRegisters _ n, .holdingRegisters vs => vs.length == n && vs.all (· < 65536)
  | .readInputRegisters _ n, .inputRegisters vs => vs.length == n && vs.all (· < 65536)
  | .writeSingleCoil a on, .wroteCoil a' on' => a == a' && on == on'
  | .writeSingleRegister a v, .wroteRegister a' v' => a == a' && v == v'
  | .writeMultipleCoils a vs, .wroteCoils a' n => a == a' && n == vs.length
  | .writeMultipleRegisters a vs, .wroteRegisters a' n => a == a' && n == vs.length
  | .maskWriteRegister a m o, .maskedRegister a' m' o' => a == a' && m == m' && o == o'
  | .readWriteMultipleRegisters _ n _ _, .readWriteRegisters vs =>
      vs.length == n && vs.all (· < 65536)
  /- [APP 6.21] "ReadDevId code : Same as request ReadDevId code"; the
  conformity level is one of the six; "If "MoreFollows = 00", [Next Object
  Id] must be set to 00"; in individual access More Follows "must be set to
  00", "Number Of Objects = 1", and the object is "the requested Object";
  every field is one byte. -/
  | .readDeviceId code oid, .deviceIdentification code' conf more next objs =>
      code == code' && conformityLevels.contains conf &&
        (more == 0 && next == 0 || more == moreFollowsFF && next < 256) &&
        objs.length < 256 &&
        objs.all (fun o => o.id < 256 && o.value.length < 256 && o.value.all (· < 256)) &&
        (code != 4 || (more == 0 && objs.map (·.id) == [oid]))
  | _, _ => false

/-- The objects of a 43/14 response: `n` times an Object Id, an Object
length and that many value bytes, and nothing after [APP 6.21]. -/
def decodeObjects : Nat → List Nat → Option (List DevObject)
  | 0, [] => some []
  | n + 1, id :: len :: rest =>
      if len ≤ rest.length then
        (decodeObjects n (rest.drop len)).map (⟨id, rest.take len⟩ :: ·)
      else none
  | _, _ => none

/-- The data of a normal response PDU (the bytes after the function code),
read as a response to `q` [APP 6.1-6.6, 6.11, 6.12, 6.16, 6.17]. -/
def decodeNormal : Request → List Nat → Option Reply
  | .readCoils _ n, count :: bytes =>
      if count = byteCount n ∧ bytes.length = count then some (.coils (unpackBits bytes n)) else none
  | .readDiscreteInputs _ n, count :: bytes =>
      if count = byteCount n ∧ bytes.length = count
      then some (.discreteInputs (unpackBits bytes n)) else none
  | .readHoldingRegisters _ n, count :: bytes =>
      if count = 2 * n ∧ bytes.length = count then some (.holdingRegisters (words bytes)) else none
  | .readInputRegisters _ n, count :: bytes =>
      if count = 2 * n ∧ bytes.length = count then some (.inputRegisters (words bytes)) else none
  | .writeSingleCoil .., [a1, a0, v1, v0] =>
      if word v1 v0 = 0xFF00 then some (.wroteCoil (word a1 a0) true)
      else if word v1 v0 = 0x0000 then some (.wroteCoil (word a1 a0) false) else none
  | .writeSingleRegister .., [a1, a0, v1, v0] => some (.wroteRegister (word a1 a0) (word v1 v0))
  | .writeMultipleCoils .., [a1, a0, q1, q0] => some (.wroteCoils (word a1 a0) (word q1 q0))
  | .writeMultipleRegisters .., [a1, a0, q1, q0] =>
      some (.wroteRegisters (word a1 a0) (word q1 q0))
  | .maskWriteRegister .., [a1, a0, m1, m0, o1, o0] =>
      some (.maskedRegister (word a1 a0) (word m1 m0) (word o1 o0))
  | .readWriteMultipleRegisters _ n _ _, count :: bytes =>
      if count = 2 * n ∧ bytes.length = count then some (.readWriteRegisters (words bytes))
      else none
  | .readDeviceId .., mei :: code :: conf :: more :: next :: n :: objects =>
      if mei = meiDeviceId then
        (decodeObjects n objects).map (.deviceIdentification code conf more next ·)
      else none
  | _, _ => none

/-- A response PDU read as a response to `q`: an exception PDU is exactly
the exception function code and one code byte [APP 4.1]. -/
def Reply.decodeFor (q : Request) : List Nat → Option Reply
  | f :: rest =>
      if f = exceptionFunction q.function then
        match rest with
        | [code] => some (.exception q.function code)
        | _ => none
      else if f = q.function then decodeNormal q rest
      else none
  | [] => none

/-! ## ADUs [TCP 3.1.2, 4.4.1.2, 4.4.2.5] -/

/-- An ADU: the MBAP header, then the PDU. The protocol identifier is 0 and
the length is "the size of the MODBUS PDU plus the Unit Identifier byte"
[TCP 4.4.2.5; 4.4.1.2: "All fields of the MBAP header are filled. Then,
the MODBUS request ADU is built prefixing the PDU with the MBAP header"]. -/
def adu (transaction unit : Nat) (pdu : List Nat) : List Nat :=
  Header.encode ⟨transaction, modbusProtocol, pdu.length + 1, unit⟩ ++ pdu

/-! ## Client [TCP 4.4.1] -/

/-- Why a negative confirmation was sent to the user application. -/
inductive Failure where
  /-- [TCP 4.4.1.2] Figure 12: "[No Transaction available]". -/
  | noTransaction
  /-- The demand cannot be encoded as a request: a field is outside its
  table's range ([APP 6] request tables), or the unit identifier is not one
  byte [TCP 3.1.3]. -/
  | invalidRequest
  /-- [TCP 4.4.1.1] Figure 11: "[Send Not OK]"; "The lower layer ... can give
  back an error due to a TCP connection error". -/
  | sendFailed
  /-- [TCP 4.4.1.1] Figure 11: "Waiting_response_timer_expires" with
  "[Retries number reached]". -/
  | timeout
  /-- [TCP 4.4.1.3] Figure 13: "[Other_protocol]". -/
  | otherProtocol
  /-- [TCP 4.4.1.3] "If the function code is different from the one used in
  the request (=non expected function code)". -/
  | unexpectedFunction
  /-- [TCP 4.4.1.3] "or if the format of the response is incorrect". -/
  | incorrectResponse
  /-- The connection closed with the transaction pending [TCP 4.4.1.1: "a
  TCP connection error"; 4.2.1.1]. -/
  | connectionClosed

/-- A confirmation to the user application, for the demand it made
[TCP 4.4.1.1, 4.4.1.3]. A positive confirmation carries a normal or an
exception response [TCP 4.4.1.3: "the MODBUS exception response is given to
the user application as a Positive Confirmation"]. -/
inductive Confirmation where
  | positive (demand : Nat) (reply : Reply)
  | negative (demand : Nat) (reason : Failure)

def Confirmation.demand : Confirmation → Nat
  | .positive d _ | .negative d _ => d

/-- The client's configuration. -/
structure ClientConfig where
  /-- [TCP 4.4.1.2] "NumberMaxOfClientTransaction ... can take a value from
  1 to 16". -/
  limit : Nat
  /-- The response timer [TCP 4.4.1.4: "There is deliberately NO
  specification of required response time"; the integrator picks it]. -/
  timeout : Nat
  /-- [TCP 4.4.1.1] Figure 11: the retries number. -/
  retries : Nat
  limitRange : 1 ≤ limit ∧ limit ≤ 16

/-- A MODBUS client transaction [TCP 4.4.1.2: "The instantiation of a
MODBUS transaction that enables the Client to memorize all required
information in order to bind later the response to the request and to send
the confirmation to the user application"]. -/
structure Pending where
  demand : Nat
  transaction : Nat
  unit : Nat
  request : Request
  /-- On the wire, with the response timer running. -/
  sent : Bool
  /-- The request has been handed to the TCP management at least once
  ([TCP 4.4.1.3] binds a response only to a request "previously sent"). -/
  everSent : Bool
  deadline : Nat
  retriesLeft : Nat

def Pending.adu (p : Pending) : List Nat := Spec.adu p.transaction p.unit p.request.encode

structure ClientState where
  pending : List Pending
  confirmations : List Confirmation
  closed : Bool

inductive ClientEvent where
  /-- A demand from the user application [TCP 4.4.1.1]; the client picks
  `transaction`. -/
  | submit (demand unit transaction : Nat) (q : Request)
  /-- The TCP management took the request ADU `bytes` ("[Send OK]"). -/
  | transmit (transaction now : Nat) (bytes : List Nat)
  /-- The TCP management refused the send ("[Send Not OK]"). -/
  | sendFailed (transaction : Nat)
  /-- A delimited frame [TCP 4.4.1.3: "When a response frame is received on
  a TCP connection"]. In a connection it occurs only as the delivery of the
  framing machine's next frame (`ConnTransition.deliver`). -/
  | receive (h : Header) (pdu : List Nat)
  | tick (now : Nat)
  /-- The user application takes its next confirmation. -/
  | deliver (c : Confirmation)
  | close

/-- [TCP 4.4.1.3] Parse a response bound to pending transaction `p`:

* "After the verification of the Protocol Identifier that must be 0x0000,
  the length gives the size of the MODBUS response"; Figure 13 sends a
  negative confirmation for "[Other_protocol]".
* A PDU that is empty or longer than 253 bytes [APP 4.1] has no correct
  response format, so it is an incorrect response (see the header).
* The unit identifier is not checked. From a server directly on TCP/IP it
  "is not significant (value 0xFF) and must be discarded"; from a gateway it
  "identifies the remote MODBUS server which has originally sent the
  response". Neither case makes the response incorrect. The 3.1.3 rule that
  it "must be returned with the same value in the response" binds the
  server, not the client.
* "if the function code is the same as the one used in the request, and if
  the response format is correct" or "If the function code is a MODBUS
  exception code (Function code + 80H)": positive confirmation.
* "If the function code is different from the one used in the request
  (=non expected function code), or if the format of the response is
  incorrect, then an error is signaled to the user application using a
  Negative Confirmation." -/
def confirm (p : Pending) (h : Header) (pdu : List Nat) : Confirmation :=
  if h.protocol ≠ modbusProtocol then .negative p.demand .otherProtocol
  else if ¬h.LengthOk then
    .negative p.demand .incorrectResponse
  else match pdu with
    | f :: _ =>
      if f ≠ p.request.function ∧ f ≠ exceptionFunction p.request.function then
        .negative p.demand .unexpectedFunction
      else match Reply.decodeFor p.request pdu with
        | some r =>
          if r.isException || Reply.answers p.request r then .positive p.demand r
          else .negative p.demand .incorrectResponse
        | none => .negative p.demand .incorrectResponse
    | [] => .negative p.demand .incorrectResponse

/-- The response timer of a sent transaction has expired. -/
def Pending.expired (now : Nat) (p : Pending) : Bool := p.sent && decide (p.deadline ≤ now)

/-- [TCP 4.4.1.1] Figure 11, on "Waiting_response_timer_expires": "[Retries
number not reached]" sends the request again; "[Retries number reached]"
sends a negative confirmation and ends the transaction. -/
def Pending.onTimer (now : Nat) (p : Pending) : Option Pending :=
  if p.expired now then
    if 0 < p.retriesLeft then some { p with sent := false, retriesLeft := p.retriesLeft - 1 }
    else none
  else some p

/-- Figure 11 "[Send OK]" → "Set Waiting response timer". -/
def Pending.markSent (transaction deadline : Nat) (p : Pending) : Pending :=
  if p.transaction = transaction then { p with sent := true, everSent := true, deadline := deadline }
  else p

def timeoutConfirmations (now : Nat) (ps : List Pending) : List Confirmation :=
  (ps.filter fun p => p.expired now && p.retriesLeft == 0).map fun p =>
    .negative p.demand .timeout

inductive ClientTransition (c : ClientConfig) : ClientState → ClientEvent → ClientState → Prop where
  /-- [TCP 4.4.1.2] Instantiate and initialize a transaction. "at a time, on a
  TCP connection, this identifier must be unique". -/
  | submit (s demand unit transaction q) (live : s.closed = false)
      (room : s.pending.length < c.limit) (wellFormed : q.WellFormed) (unitByte : unit < 256)
      (transactionWidth : transaction < 65536)
      (unique : ∀ p ∈ s.pending, p.transaction ≠ transaction) :
      ClientTransition c s (.submit demand unit transaction q)
        { s with pending := s.pending ++ [⟨demand, transaction, unit, q, false, false, 0, c.retries⟩] }
  /-- [TCP 4.4.1.2] Figure 12: "[No Transaction available]" → "Send a
  negative confirmation to the user application". -/
  | full (s demand unit transaction q) (live : s.closed = false)
      (full : c.limit ≤ s.pending.length) :
      ClientTransition c s (.submit demand unit transaction q)
        { s with confirmations := s.confirmations ++ [.negative demand .noTransaction] }
  | invalid (s demand unit transaction q) (live : s.closed = false)
      (invalid : ¬q.WellFormed ∨ 256 ≤ unit) :
      ClientTransition c s (.submit demand unit transaction q)
        { s with confirmations := s.confirmations ++ [.negative demand .invalidRequest] }
  | submitClosed (s demand unit transaction q) (closed : s.closed = true) :
      ClientTransition c s (.submit demand unit transaction q)
        { s with confirmations := s.confirmations ++ [.negative demand .connectionClosed] }
  /-- [TCP 4.4.1.1] Figure 11: "Send MODBUS request To TCP management",
  "[Send OK]" → "Set Waiting response timer". -/
  | transmit (s p now) (live : s.closed = false) (member : p ∈ s.pending)
      (unsent : p.sent = false) :
      ClientTransition c s (.transmit p.transaction now p.adu)
        { s with pending := s.pending.map (Pending.markSent p.transaction (now + c.timeout)) }
  /-- [TCP 4.4.1.1] Figure 11: "[Send Not OK]" → "Send negative
  confirmation to user Application"; the transaction ends. -/
  | sendFail (s p) (member : p ∈ s.pending) (unsent : p.sent = false) :
      ClientTransition c s (.sendFailed p.transaction)
        { s with pending := s.pending.filter (·.transaction ≠ p.transaction),
                 confirmations := s.confirmations ++ [.negative p.demand .sendFailed] }
  /-- [TCP 4.4.1.3] "If the Transaction Identifier doesn't refer to any
  MODBUS pending transaction, the response must be discarded." A pending
  transaction whose request was never sent is not the "original request
  previously sent", so it binds no response either. -/
  | discard (s h pdu) (live : s.closed = false) (delimited : Delimited h pdu)
      (none : ∀ p ∈ s.pending, p.transaction = h.transaction → p.everSent = false) :
      ClientTransition c s (.receive h pdu) s
  /-- [TCP 4.4.1.3] "the Transaction Identifier carried in the MBAP header is
  used to associate the response with the original request previously sent
  on that TCP connection"; "If the Transaction Identifier refers to a MODBUS
  pending transaction, the response must be parsed in order to send a
  MODBUS Confirmation to the User Application (positive or negative
  confirmation)"; the transaction then ends. Only a transaction whose
  request was sent at least once can be answered; a response with the
  identifier of one not yet sent answers no request and is discarded
  (`discard`). This includes a transaction whose response timer expired and
  that waits to be sent again: a late response to the earlier send still
  answers it. -/
  | confirm (s h pdu p) (live : s.closed = false) (delimited : Delimited h pdu)
      (member : p ∈ s.pending) (wasSent : p.everSent = true)
      (bound : p.transaction = h.transaction) :
      ClientTransition c s (.receive h pdu)
        { s with pending := s.pending.filter (·.transaction ≠ p.transaction),
                 confirmations := s.confirmations ++ [confirm p h pdu] }
  /-- [TCP 4.4.1.1] Figure 11: the response timer. -/
  | tick (s now) :
      ClientTransition c s (.tick now)
        { s with pending := s.pending.filterMap (Pending.onTimer now),
                 confirmations := s.confirmations ++ timeoutConfirmations now s.pending }
  | deliver (s conf rest) (head : s.confirmations = conf :: rest) :
      ClientTransition c s (.deliver conf) { s with confirmations := rest }
  /-- [TCP 4.2.1.1] "the MODBUS client must be capable of accepting a close
  request from the server and closing the connection"; the connection may
  also be closed locally. Pending transactions can no longer complete. -/
  | close (s) :
      ClientTransition c s .close
        { pending := [], closed := true,
          confirmations := s.confirmations ++ s.pending.map fun p =>
            .negative p.demand .connectionClosed }

/-- The user application's obligation for a 43/14 stream read spread over
several transactions [APP 6.21]: "For the first transaction, the client
must set the Object Id to 0 to obtain the beginning of the device
identification data. For the following transactions, the client must set
the Object Id to the value returned by the server in its previous
response." `reads` lists, in order, the Object Id of each request of one
stream read with Read Device ID code `code` and the reply it got. Every
reply but the last says More Follows FF. The client engine sends what the
application demands, so this binds the application, not the engine. -/
def StreamReads (code : Nat) (reads : List (Nat × Reply)) : Prop :=
  (∀ first ∈ reads.head?, first.1 = 0) ∧
  ∀ pair ∈ reads.zip reads.tail,
    ∃ conf next objs, pair.1.2 = .deviceIdentification code conf moreFollowsFF next objs ∧
      pair.2.1 = next

/-! ## Server [TCP 4.4.2] -/

/-! ### Device identification [APP 6.21] -/

/-- [APP 6.21] The category of an object: 0x00-0x02 Basic, 0x03-0x7F
Regular (0x07-0x7F "Reserved"), 0x80-0xFF Extended. The category numbers
match the Read Device ID codes 01, 02 and 03 and the conformity levels. -/
def objectCategory (id : Nat) : Nat := if id ≤ 2 then 1 else if id < 0x80 then 2 else 3

/-- The bytes an object takes in a response: Object ID, Object length and
the value [APP 6.21]. -/
def DevObject.size (o : DevObject) : Nat := 2 + o.value.length

def objectsSize (objects : List DevObject) : Nat := (objects.map DevObject.size).sum

/-- The fixed part of a 43/14 response: Function code, MEI Type, Read Device
ID code, Conformity level, More Follows, Next Object Id, Number of objects
[APP 6.21]. -/
def deviceIdFixed : Nat := 7

/-- The identification of the device, part of the server's configuration.
`level` is 1, 2 or 3 (basic, regular, extended) and `individual` says
whether individual access is supported [APP 6.21 Conformity level]. -/
structure DeviceIdentity where
  level : Nat
  individual : Bool
  objects : List DevObject

/-- [APP 6.21]
* "Basic Device Identification. All objects of this category are
  mandatory : VendorName, Product code, and revision number" (0x00, 0x01,
  0x02);
* an object of a category above the conformity level is not served, so the
  device has none;
* objects are ASCII strings or device dependent bytes; an Object length is
  one byte;
* "An object is indivisible, therefore any object must have a size
  consistent with the size of transaction response": each object fits one
  response of at most 253 bytes [APP 4.1];
* objects are kept in increasing Object Id order (see the header). -/
def DeviceIdentity.WellFormed (d : DeviceIdentity) : Prop :=
  (d.level = 1 ∨ d.level = 2 ∨ d.level = 3) ∧
  d.objects.Pairwise (fun a b => a.id < b.id) ∧
  (∀ i, i ≤ 2 → ∃ o ∈ d.objects, o.id = i) ∧
  ∀ o ∈ d.objects, o.id < 256 ∧ objectCategory o.id ≤ d.level ∧ Octets o.value ∧
    deviceIdFixed + o.size ≤ maxPdu

/-- [APP 6.21] "0x01: basic identification (stream access only) ... 0x81:
basic identification (stream access and individual access)", and so on. -/
def DeviceIdentity.conformity (d : DeviceIdentity) : Nat :=
  d.level + if d.individual then 0x80 else 0

/-- The objects a stream read with code `code` returns, in order: "In
addition to Basic data objects, the device provides additional ...
objects", so each category includes the ones below it; "If the server
device is asked for a description level ( readDevice Code ) higher that its
conformity level, It must respond in accordance with its actual conformity
level" [APP 6.21]. -/
def DeviceIdentity.stream (d : DeviceIdentity) (code : Nat) : List DevObject :=
  d.objects.filter fun o => decide (objectCategory o.id ≤ min code d.level)

/-- [APP 6.21] "The Object Id byte gives the identification of the first
object to obtain"; "If the Object Id does not match any known object, the
server responds as if object 0 were pointed out (restart at the
beginning)." -/
def streamFrom (objects : List DevObject) (oid : Nat) : List DevObject :=
  if objects.any (·.id == oid) then objects.dropWhile (·.id != oid) else objects

/-- The answers [APP 6.21] allows to a 43/14 request with Read Device ID
code `code` and Object Id `oid`, for a device `d`:

* `last`: the rest of the stream fits; "MoreFollows = 00", and Next Object
  Id "must be set to 00".
* `segment`: "If the identification data doesn't fit into a single
  response, several request/response transactions may be required": as
  many whole objects as fit, then "0xFF : other identification Object are
  available", and Next Object Id is the "identification of the next Object
  to be asked for".
* `individual`: "In case of an individual access: ReadDevId code 04, the
  Object Id in the request gives the identification of the object to
  obtain"; More Follows 00, Number Of Objects 1.
* `unknownObject`: "if the Object Id doesn't match to any known object, the
  server returns an exception response with exception code = 02".
* `noIndividual`: individual access on a device that supports stream
  access only (see the header).

The Read Device ID code is echoed ("Same as request ReadDevId code") and
the conformity level is the device's. -/
inductive DeviceIdAnswer (d : DeviceIdentity) : Nat → Nat → Reply → Prop where
  | last (code oid : Nat) (sent : List DevObject) (stream : isStreamCode code)
      (whole : streamFrom (d.stream code) oid = sent)
      (fits : deviceIdFixed + objectsSize sent ≤ maxPdu) :
      DeviceIdAnswer d code oid (.deviceIdentification code d.conformity 0 0 sent)
  | segment (code oid : Nat) (sent : List DevObject) (next : DevObject) (rest : List DevObject)
      (stream : isStreamCode code) (split : streamFrom (d.stream code) oid = sent ++ next :: rest)
      (nonempty : sent ≠ []) (fits : deviceIdFixed + objectsSize sent ≤ maxPdu)
      (full : maxPdu < deviceIdFixed + objectsSize sent + next.size) :
      DeviceIdAnswer d code oid (.deviceIdentification code d.conformity moreFollowsFF next.id sent)
  | individual (oid : Nat) (o : DevObject) (supported : d.individual = true)
      (member : o ∈ d.objects) (named : o.id = oid) :
      DeviceIdAnswer d 4 oid (.deviceIdentification 4 d.conformity 0 0 [o])
  | unknownObject (oid : Nat) (supported : d.individual = true)
      (unknown : ∀ o ∈ d.objects, o.id ≠ oid) :
      DeviceIdAnswer d 4 oid (.exception 43 ExceptionCode.illegalDataAddress.code)
  | noIndividual (oid : Nat) (unsupported : d.individual = false) :
      DeviceIdAnswer d 4 oid (.exception 43 ExceptionCode.illegalDataValue.code)

/-! ### Holding registers [APP 4.3, 6.3, 6.6, 6.12, 6.16, 6.17] -/

/-- The holding register table, 16-bit words addressed from 0 [APP 4.3,
4.4]. -/
abbrev Registers := Nat → Nat

/-- `values` written from `address` on, the rest unchanged. -/
def writeRegisters (regs : Registers) (address : Nat) (values : List Nat) : Registers :=
  fun x => if address ≤ x ∧ x < address + values.length then values.getD (x - address) 0 else regs x

/-- `quantity` registers from `address`. -/
def readRegisters (regs : Registers) (address quantity : Nat) : List Nat :=
  (List.range quantity).map fun i => regs (address + i)

/-- The effect a normal response to a holding register request stands for,
from the table `before` to the table `after`:

* [APP 6.3] 03 reads "the contents of a contiguous block of holding
  registers";
* [APP 6.6] 06 writes "a single holding register";
* [APP 6.12] 16 writes "a block of contiguous registers";
* [APP 6.16] 22: "Result = (Current Contents AND And_Mask) OR (Or_Mask AND
  (NOT And_Mask))";
* [APP 6.17] 23: "The write operation is performed before the read", so the
  registers read are those of the table after the write.

[APP 4.3] lets the four tables overlay one another, so writes of coils may
change holding registers too; this rule constrains only the functions
above. -/
inductive HoldingRegisterRule : Registers → Request → Reply → Registers → Prop where
  | read (regs : Registers) (a n : Nat) :
      HoldingRegisterRule regs (.readHoldingRegisters a n)
        (.holdingRegisters (readRegisters regs a n)) regs
  | writeOne (regs : Registers) (a v : Nat) :
      HoldingRegisterRule regs (.writeSingleRegister a v) (.wroteRegister a v)
        (writeRegisters regs a [v])
  | writeMany (regs : Registers) (a : Nat) (vs : List Nat) :
      HoldingRegisterRule regs (.writeMultipleRegisters a vs) (.wroteRegisters a vs.length)
        (writeRegisters regs a vs)
  | maskWrite (regs : Registers) (a andMask orMask : Nat) :
      HoldingRegisterRule regs (.maskWriteRegister a andMask orMask)
        (.maskedRegister a andMask orMask)
        (writeRegisters regs a [maskWrite (regs a) andMask orMask])
  | readWrite (regs : Registers) (ra rn wa : Nat) (vs : List Nat) :
      HoldingRegisterRule regs (.readWriteMultipleRegisters ra rn wa vs)
        (.readWriteRegisters (readRegisters (writeRegisters regs wa vs) ra rn))
        (writeRegisters regs wa vs)

/-- The holding register functions. -/
def Request.holding : Request → Bool
  | .readHoldingRegisters .. | .writeSingleRegister .. | .writeMultipleRegisters ..
  | .maskWriteRegister .. | .readWriteMultipleRegisters .. => true
  | _ => false

/-- The obligation of whatever processes requests, the server itself
("Local Service processing") or the user application ("Send an invocation
to User Application through MB Backend interface") [TCP 4.4.2.3 Figure 17;
"The processing is done according to the MODBUS Application Protocol
Specification"]. `regs` reads its holding register table and `serve` is a
processing step that answers `q` with `r`. A normal response to a holding
register request has exactly the effect `HoldingRegisterRule` gives. The
server's transitions carry no register data; an engine that processes
requests itself must meet this as well as refine `ServerTransition`. -/
def ProcessingObligation {Processor : Type} (regs : Processor → Registers)
    (serve : Processor → Request → Reply → Processor → Prop) : Prop :=
  ∀ before q r after, serve before q r after → q.holding = true → r.isException = false →
    HoldingRegisterRule (regs before) q r (regs after)

/-- The server's configuration. -/
structure ServerConfig where
  /-- [TCP 4.4.2.1] "NumberMaxOfSeverTransaction ... It may have a value from
  1 to 16 depending on the device capabilities." -/
  limit : Nat
  /-- How long the user application has to answer (see the header). -/
  timeout : Nat
  limitRange : 1 ≤ limit ∧ limit ≤ 16
  /-- The objects 43/14 reads [APP 6.21]. -/
  identity : DeviceIdentity
  identityOk : identity.WellFormed

/-- Where an accepted transaction stands [TCP 4.4.2.1 Figure 15]. -/
inductive SlotPhase where
  /-- Accepted, not yet taken by the user application. -/
  | offered (q : Request)
  /-- Handed to the user application [TCP 4.4.2.3 "Send an invocation to
  User Application through MB Backend interface"]. -/
  | waiting (q : Request)
  /-- The response is built and waits to be sent. -/
  | answered (r : Reply)

/-- A MODBUS server transaction. [TCP 4.4.2.2] "it's initialized in order
to memorize ... The MODBUS Transaction ID (given in MBAP Header) • The Unit
Identifier (given in MBAP Header)". The TCP connection is the engine's
own. -/
structure Slot where
  key : Nat
  transaction : Nat
  unit : Nat
  function : Nat
  deadline : Nat
  phase : SlotPhase

/-- A response built without a transaction: the Server Busy exception
[TCP 4.4.2.2]. `key` names it, from the same counter as the slots. -/
structure Outgoing where
  key : Nat
  transaction : Nat
  unit : Nat
  reply : Reply

structure ServerState where
  slots : List Slot
  busy : List Outgoing
  nextKey : Nat
  closed : Bool

def Slot.adu? (slot : Slot) : Option (List Nat) :=
  match slot.phase with
  | .answered r => some (adu slot.transaction slot.unit r.encode)
  | _ => none

def Outgoing.adu (o : Outgoing) : List Nat := Spec.adu o.transaction o.unit o.reply.encode

/-- What the user application (or the server's own processing, TCP 4.4.2.3)
may answer to an accepted request, for a device with identification `d`.

For 43/14: an answer `DeviceIdAnswer` allows, 01 or 04 [APP 6.21 Error:
"Exception code ... 01 or 02 or 03 or 04"; 02 and 03 only as
`DeviceIdAnswer` gives them]. For every other request:

* a correct normal response [APP 4.5, 6];
* 01 when the device is in no state to serve it [APP 7, 01: "It could also
  indicate that the server is in the wrong state to process a request of
  this type, for example because it is unconfigured and is being asked to
  return register values"];
* 02 when the block is not all mapped in the device [APP Figures 11-16,
  21, 22, 26, 27: "Starting Address == OK AND Starting Address + Quantity
  == OK", "Reference Address == OK"; 4.3, 4.4: the mapping "is totally
  vendor device specific"; 7, 02: "the combination of reference number and
  transfer length is invalid"];
* 04 when the action failed [APP Figures 11-16, 21, 22, 26, 27:
  "ReadDiscreteOutputs == OK", "MaskWriteRegister == OK",
  "Read/WriteMultipleRegisters == OK" and the like, else
  "ExceptionCode = 04"].

What the answer does to the device's data (function 22's mask, function
23's write before read) is not visible here: `ProcessingObligation`
states it.

03 is not among them: by the time the application sees a request every 03
check has passed, and [APP 7, 03] "specifically does NOT mean that a data
item submitted for storage in a register has a value outside the
expectation of the application program". The error tables of every
function list "01 or 02 or 03 or 04" only. -/
def AppAnswer (d : DeviceIdentity) (q : Request) (r : Reply) : Prop :=
  match q with
  | .readDeviceId code oid =>
    DeviceIdAnswer d code oid r ∨
    r = .exception 43 ExceptionCode.illegalFunction.code ∨
    r = .exception 43 ExceptionCode.serverDeviceFailure.code
  | q =>
    Reply.answers q r = true ∨
    r = .exception q.function ExceptionCode.illegalFunction.code ∨
    r = .exception q.function ExceptionCode.illegalDataAddress.code ∨
    r = .exception q.function ExceptionCode.serverDeviceFailure.code

/-- [APP 7, 04; TCP 4.4.2.5] An application that has not answered by its
deadline is a server failure. -/
def expire (now : Nat) (slot : Slot) : Slot :=
  match slot.phase with
  | .answered _ => slot
  | _ =>
    if slot.deadline ≤ now then
      { slot with phase := .answered (.exception slot.function ExceptionCode.serverDeviceFailure.code) }
    else slot

inductive ServerEvent where
  /-- A delimited frame [TCP 4.4.2.1: "Reception of a MODBUS indication from
  TCP Mgt"]. In a connection it occurs only as the delivery of the framing
  machine's next frame (`ConnTransition.deliver`). -/
  | receive (now : Nat) (h : Header) (pdu : List Nat)
  /-- The user application takes a request. -/
  | offer (key : Nat)
  /-- The user application answers. -/
  | answer (key now : Nat) (r : Reply)
  /-- The ADU `bytes` goes to the TCP management [TCP 4.4.2.1 Figure 15
  "Send response to TCP_Mgt"]. -/
  | transmit (bytes : List Nat)
  | tick (now : Nat)
  | close

def Slot.waitingFor (key now : Nat) (slot : Slot) : Option Request :=
  match slot.phase with
  | .waiting q => if slot.key = key ∧ now < slot.deadline then some q else none
  | _ => none

def Slot.take (key : Nat) (slot : Slot) : Slot :=
  match slot.phase with
  | .offered q => if slot.key = key then { slot with phase := .waiting q } else slot
  | _ => slot

def Slot.answerWith (key now : Nat) (q : Request) (r : Reply) (slot : Slot) : Slot :=
  if slot.waitingFor key now = some q then { slot with phase := .answered r } else slot

inductive ServerTransition (c : ServerConfig) : ServerState → ServerEvent → ServerState → Prop where
  /-- [TCP 4.4.2.2] Figure 16 "[Error on MBAP]" → "MB Indication discarded";
  "If it is different from MODBUS protocol type, the indication is simply
  discarded." -/
  | discard (s now h pdu) (live : s.closed = false) (delimited : Delimited h pdu)
      (error : ¬h.Ok) :
      ServerTransition c s (.receive now h pdu) s
  /-- A Modbus frame with an empty or over-long PDU (`Header.LengthOk`
  fails): the documents give no rule, and the server may discard it (see
  the header). -/
  | lengthDiscard (s now h pdu) (live : s.closed = false) (delimited : Delimited h pdu)
      (ok : h.Ok) (bad : ¬h.LengthOk) :
      ServerTransition c s (.receive now h pdu) s
  /-- The same frame, answered by closing the connection [TCP 4.2.1.1: the
  connection may be "decided locally on the device"]. -/
  | lengthClose (s now h pdu) (live : s.closed = false) (delimited : Delimited h pdu)
      (ok : h.Ok) (bad : ¬h.LengthOk) :
      ServerTransition c s (.receive now h pdu) { s with slots := [], busy := [], closed := true }
  /-- A request function code of 128 or more has no defined response
  [APP 4.1]; the server may discard it (see the header). -/
  | discardUndefined (s now h f data) (live : s.closed = false)
      (delimited : Delimited h (f :: data)) (ok : h.Ok) (reserved : 128 ≤ f) :
      ServerTransition c s (.receive now h (f :: data)) s
  /-- [TCP 4.4.2.2] "In case of no more transactions available, the server
  builds a MODBUS exception response (Exception code 6 : Server Busy)."
  Figure 16 checks only the protocol identifier before this, so it applies
  whatever the length (see the header). -/
  | busy (s now h f data) (live : s.closed = false) (delimited : Delimited h (f :: data))
      (ok : h.Ok) (full : c.limit ≤ s.slots.length) :
      ServerTransition c s (.receive now h (f :: data))
        { s with busy := s.busy ++
            [⟨s.nextKey, h.transaction, h.unit, .exception f ExceptionCode.serverDeviceBusy.code⟩],
                 nextKey := s.nextKey + 1 }
  /-- [TCP 4.4.2.2] "If a MODBUS transaction is available ... Then the MODBUS
  PDU is parsed"; Figure 15 "[MB transaction refused]" → "Build a MODBUS
  Exception", with an exception code `Refuses` allows. This also applies
  to an over-long PDU (see the header). -/
  | refuse (s now h f data code) (live : s.closed = false) (delimited : Delimited h (f :: data))
      (ok : h.Ok) (room : s.slots.length < c.limit) (refused : Refuses f data code) :
      ServerTransition c s (.receive now h (f :: data))
        { s with slots := s.slots ++ [⟨s.nextKey, h.transaction, h.unit, f, now + c.timeout,
                   .answered (.exception f code.code)⟩],
                 nextKey := s.nextKey + 1 }
  /-- [TCP 4.4.2.2] Figure 16 "MB Transaction accepted". -/
  | accept (s now h f data q) (live : s.closed = false) (delimited : Delimited h (f :: data))
      (ok : h.Ok) (fits : h.LengthOk) (room : s.slots.length < c.limit)
      (accepted : check f data = .accept q) :
      ServerTransition c s (.receive now h (f :: data))
        { s with slots := s.slots ++ [⟨s.nextKey, h.transaction, h.unit, f, now + c.timeout,
                   .offered q⟩],
                 nextKey := s.nextKey + 1 }
  /-- [TCP 4.4.2.3] "Send an invocation to User Application". -/
  | offer (s key) (live : s.closed = false) :
      ServerTransition c s (.offer key) { s with slots := s.slots.map (Slot.take key) }
  /-- [TCP 4.4.2.3] "Response_from_user_App" → "Build Modbus Response" or
  "Build Modbus Exception Response". -/
  | answer (s key now r q) (live : s.closed = false)
      (pending : ∃ slot ∈ s.slots, slot.waitingFor key now = some q) (allowed : AppAnswer c.identity q r) :
      ServerTransition c s (.answer key now r)
        { s with slots := s.slots.map (Slot.answerWith key now q r) }
  /-- An answer for no waiting transaction (after its deadline, or never
  offered) is dropped: the transaction already has its response or does
  not exist. -/
  | answerStale (s key now r) (stale : ∀ slot ∈ s.slots, slot.waitingFor key now = none) :
      ServerTransition c s (.answer key now r) s
  /-- [TCP 4.4.2.5] "The MODBUS response PDU must be prefixed with the MBAP
  header which is built using data memorized in the transaction context
  ... When the response is sent, the transaction context must be free."
  Responses go out in any order: the transaction identifier pairs them
  [TCP 4.2.1.1 rule 4]. One ADU per send [TCP 4.2.1.1 rule 6]. -/
  | transmit (s slot bytes) (live : s.closed = false) (member : slot ∈ s.slots)
      (ready : slot.adu? = some bytes) :
      ServerTransition c s (.transmit bytes)
        { s with slots := s.slots.filter (·.key ≠ slot.key) }
  | transmitBusy (s before o after) (live : s.closed = false)
      (split : s.busy = before ++ o :: after) :
      ServerTransition c s (.transmit o.adu) { s with busy := before ++ after }
  | tick (s now) :
      ServerTransition c s (.tick now) { s with slots := s.slots.map (expire now) }
  /-- [TCP 4.2.1.1] Closed by the peer or locally. -/
  | close (s) :
      ServerTransition c s .close { s with slots := [], busy := [], closed := true }

/-! ## Connections [TCP 3.1.2, 4.2.1.1, 4.4.1.3, 4.4.2.1]

A connection is the framing machine and a client or a server on one TCP
connection. Bytes from the TCP management go to the framing machine. The
machine gets a receive event only when the framing machine delivers the
frame it holds, so each indication or response is the next frame of the
stream, delivered once, in order. The two close together: a close event
closes both, a stream that cannot be delimited closes the machine, and a
machine that closes on a frame (`ServerTransition.lengthClose`) closes the
framing. -/

/-- A client or a server, as a connection sees it. -/
structure Machine (S E : Type) where
  step : S → E → S → Prop
  /-- The receive event for a delivered frame, at clock reading `now`. -/
  receive : Nat → Header → List Nat → E
  close : E
  /-- The machine's own events: neither a receive nor a close. -/
  isLocal : E → Bool
  closed : S → Bool

inductive ConnEvent (E : Type) where
  /-- Bytes from the TCP management. -/
  | bytes (chunk : List Nat)
  /-- The framing machine hands its frame to the machine. -/
  | deliver (now : Nat)
  /-- One of the machine's own events. -/
  | own (e : E)
  | close

inductive ConnTransition {S E : Type} (m : Machine S E) :
    ReceiveState × S → ConnEvent E → ReceiveState × S → Prop where
  /-- [TCP 3.1.2] Bytes that complete no frame, or complete one. -/
  | bytes (held chunk : List Nat) (r : ReceiveState) (s : S)
      (framing : ReceiveTransition (.collecting held) (.bytes chunk) r) (stillOpen : r.isClosed = false) :
      ConnTransition m (.collecting held, s) (.bytes chunk) (r, s)
  /-- Bytes that cannot be delimited close the connection (see the header). -/
  | undelimitable (held chunk : List Nat) (s s' : S)
      (framing : ReceiveTransition (.collecting held) (.bytes chunk) .closed)
      (closes : m.step s m.close s') :
      ConnTransition m (.collecting held, s) (.bytes chunk) (.closed, s')
  /-- The held frame becomes the machine's receive event; the framing machine
  goes on with the bytes after it, unless the machine closed. -/
  | deliver (h : Header) (pdu rest : List Nat) (now : Nat) (s s' : S)
      (machine : m.step s (m.receive now h pdu) s') :
      ConnTransition m (.frame h pdu rest, s) (.deliver now)
        (if m.closed s' then .closed else .collecting rest, s')
  | own (r : ReceiveState) (s s' : S) (e : E) (isOwn : m.isLocal e = true)
      (machine : m.step s e s') :
      ConnTransition m (r, s) (.own e) (r, s')
  /-- [TCP 4.2.1.1] Closed by the peer or locally: both parts close. -/
  | close (r : ReceiveState) (s s' : S) (machine : m.step s m.close s') :
      ConnTransition m (r, s) .close (.closed, s')

def ClientEvent.isLocal : ClientEvent → Bool
  | .receive .. | .close => false
  | _ => true

def ServerEvent.isLocal : ServerEvent → Bool
  | .receive .. | .close => false
  | _ => true

def clientMachine (c : ClientConfig) : Machine ClientState ClientEvent where
  step := ClientTransition c
  receive _ h pdu := .receive h pdu
  close := .close
  isLocal := ClientEvent.isLocal
  closed s := s.closed

def serverMachine (c : ServerConfig) : Machine ServerState ServerEvent where
  step := ServerTransition c
  receive now h pdu := .receive now h pdu
  close := .close
  isLocal := ServerEvent.isLocal
  closed s := s.closed

/-- The state a connection starts in. -/
def connInit {S : Type} (s : S) : ReceiveState × S := (.collecting [], s)

/-! ## Refinement obligations for an engine written from this spec

An engine refines the whole connection: its framing and its client or
server together. -/

def ClientRefinement {Implementation : Type} (c : ClientConfig)
    (rep : Implementation → ReceiveState × ClientState)
    (step : Implementation → ConnEvent ClientEvent → Implementation → Prop) : Prop :=
  ∀ before event after, step before event after →
    ConnTransition (clientMachine c) (rep before) event (rep after)

def ServerRefinement {Implementation : Type} (c : ServerConfig)
    (rep : Implementation → ReceiveState × ServerState)
    (step : Implementation → ConnEvent ServerEvent → Implementation → Prop) : Prop :=
  ∀ before event after, step before event after →
    ConnTransition (serverMachine c) (rep before) event (rep after)

/-! ## Facts about the spec -/

theorem word_be16 (v : Nat) (h : v < 65536) : word (v / 256 % 256) (v % 256) = v := by
  unfold word; omega

/-- A header whose fields fit decodes back from its 7 bytes. -/
theorem decode_encode (h : Header) (fits : h.Fits) (rest : List Nat) :
    Header.decode (h.encode ++ rest) = some h := by
  obtain ⟨t, p, l, u⟩ := h
  obtain ⟨ht, hp, hl, _⟩ := fits
  simp only [Header.encode, be16, List.cons_append, List.nil_append, Header.decode,
    word_be16 t ht, word_be16 p hp, word_be16 l hl]

theorem encode_length (h : Header) : h.encode.length = 7 := by
  simp [Header.encode, be16]

/-- Every ADU this spec makes is a frame of its own header and PDU. -/
theorem adu_frames (transaction unit : Nat) (pdu rest : List Nat)
    (ht : transaction < 65536) (hu : unit < 256) (hl : pdu.length + 1 < 65536) :
    Framing (adu transaction unit pdu ++ rest)
      ⟨transaction, modbusProtocol, pdu.length + 1, unit⟩ pdu rest := by
  unfold adu
  exact Framing.complete _ _ pdu rest
    (by
      rw [show Header.encode ⟨transaction, modbusProtocol, pdu.length + 1, unit⟩ =
          Header.encode ⟨transaction, modbusProtocol, pdu.length + 1, unit⟩ ++ [] by simp]
      exact decode_encode _ ⟨ht, by simp [modbusProtocol], hl, hu⟩ [])
    (encode_length _) (by show 1 ≤ pdu.length + 1; omega) rfl

/-- [TCP 4.4.2.2] An unsupported function code is refused with 01 whatever
its data. -/
theorem check_unsupported (f : Nat) (data : List Nat) (h : supported f = false) :
    check f data = .refuse .illegalFunction := by
  simp [check, h]

/-- [APP Figure 22] A bad byte count is 03 even when the address range is
also bad. -/
theorem check_fc16_count_first (a1 a0 q1 q0 n : Nat) (values : List Nat)
    (badCount : values.length ≠ n) :
    check 16 (a1 :: a0 :: q1 :: q0 :: n :: values) = .refuse .illegalDataValue := by
  simp [check, supported, badCount]

/-- [APP Figure 21] The same for FC15. -/
theorem check_fc15_count_first (a1 a0 q1 q0 n : Nat) (values : List Nat)
    (badCount : values.length ≠ n) :
    check 15 (a1 :: a0 :: q1 :: q0 :: n :: values) = .refuse .illegalDataValue := by
  simp [check, supported, badCount]

/-- [APP Figure 15] FC5 with a value other than 0xFF00 or 0x0000 is 03. -/
theorem check_fc5_value (a1 a0 v1 v0 : Nat) (on : word v1 v0 ≠ 0xFF00) (off : word v1 v0 ≠ 0) :
    check 5 [a1, a0, v1, v0] = .refuse .illegalDataValue := by
  simp [check, supported, on, off]

def Slot.isAnswered (slot : Slot) : Prop :=
  match slot.phase with
  | .answered _ => True
  | _ => False

/-- Progress for the server: a tick at or after a transaction's deadline
leaves it with a response to send. -/
theorem expire_answers (now : Nat) (slot : Slot) (due : slot.deadline ≤ now) :
    (expire now slot).isAnswered := by
  unfold expire
  cases hp : slot.phase <;> simp [Slot.isAnswered, hp, due]

theorem server_tick_answers (c : ServerConfig) (s s' : ServerState) (now : Nat)
    (step : ServerTransition c s (.tick now) s') :
    ∀ slot ∈ s'.slots, slot.deadline ≤ now → slot.isAnswered := by
  cases step with
  | tick =>
    intro slot member due
    simp only [List.mem_map] at member
    obtain ⟨original, _, rfl⟩ := member
    have keep : (expire now original).deadline = original.deadline := by
      unfold expire; split <;> (try split) <;> rfl
    exact expire_answers now original (keep ▸ due)

/-- Progress for the client: a tick at or after a sent transaction's
deadline either puts it back to be sent again (a retry) or ends it. -/
theorem onTimer_due (now : Nat) (p : Pending) (sent : p.sent = true) (due : p.deadline ≤ now) :
    p.onTimer now = none ∨ ∃ q, p.onTimer now = some q ∧ q.sent = false ∧
      q.retriesLeft + 1 = p.retriesLeft := by
  unfold Pending.onTimer Pending.expired
  by_cases left : 0 < p.retriesLeft
  · right
    refine ⟨{ p with sent := false, retriesLeft := p.retriesLeft - 1 }, ?_, rfl, ?_⟩
    · simp [sent, due, left]
    · show p.retriesLeft - 1 + 1 = p.retriesLeft
      omega
  · left; simp [sent, due, left]

/-- A transaction with no retries left ends at the first tick at or after
its deadline, with a negative confirmation for its demand. -/
theorem timeout_confirms (now : Nat) (p : Pending) (ps : List Pending) (member : p ∈ ps)
    (sent : p.sent = true) (due : p.deadline ≤ now) (none : p.retriesLeft = 0) :
    Confirmation.negative p.demand .timeout ∈ timeoutConfirmations now ps := by
  unfold timeoutConfirmations
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨member, by simp [Pending.expired, sent, due, none]⟩, rfl⟩

/-- Every delimited frame carries a PDU of the length its header gives, so
the receive events that frames feed meet `Delimited` [TCP 3.1.2, 3.1.3]. -/
theorem framing_delimited {bytes : List Nat} {h : Header} {pdu rest : List Nat}
    (framed : Framing bytes h pdu rest) : Delimited h pdu := by
  cases framed with
  | complete _ _ _ _ _ _ _ body => exact body

/-- The framing machine holds only delimited frames. -/
theorem receive_delimits {r r' : ReceiveState} {e : ReceiveEvent}
    (step : ReceiveTransition r e r') : r'.Delimits := by
  cases step with
  | complete _ _ _ _ _ _ framed => exact framing_delimited framed
  | incomplete => trivial
  | undelimitable => trivial
  | deliver => trivial
  | close => trivial

theorem conn_delimits {S E : Type} {m : Machine S E} {x y : ReceiveState × S} {e : ConnEvent E}
    (step : ConnTransition m x e y) (inv : x.1.Delimits) : y.1.Delimits := by
  cases step with
  | bytes _ _ _ _ framing => exact receive_delimits framing
  | undelimitable => trivial
  | deliver => dsimp only; split <;> trivial
  | own => exact inv
  | close => trivial

/-- Every receive event a machine gets in a connection is the frame the
framing machine held, and that frame is delimited [TCP 3.1.2, 3.1.3]. -/
theorem conn_deliver_delimited {S E : Type} {m : Machine S E} {x y : ReceiveState × S} {now : Nat}
    (step : ConnTransition m x (.deliver now) y) (inv : x.1.Delimits) :
    ∃ h pdu rest, x.1 = .frame h pdu rest ∧ Delimited h pdu ∧ m.step x.2 (m.receive now h pdu) y.2 := by
  cases step with
  | deliver h pdu rest _ _ _ machine => exact ⟨h, pdu, rest, rfl, inv, machine⟩

/-- In a run of a connection from `connInit`, every frame held is
delimited. -/
theorem conn_run_delimits {S E : Type} (m : Machine S E) (st : Nat → ReceiveState × S)
    (ev : Nat → ConnEvent E) (run : ∀ i, ConnTransition m (st i) (ev i) (st (i + 1)))
    (start : (st 0).1 = .collecting []) : ∀ i, (st i).1.Delimits := by
  intro i
  induction i with
  | zero => rw [start]; trivial
  | succ i ih => exact conn_delimits (run i) ih

/-- A machine step, or no step (`none`): what a connection step does to
the machine. -/
def MachineStep {S E : Type} (m : Machine S E) (s : S) : Option E → S → Prop
  | none, s' => s' = s
  | some e, s' => m.step s e s'

/-- The machine event of a connection step from framing state `r` to `r'`. -/
def Machine.project {S E : Type} (m : Machine S E) (r r' : ReceiveState) : ConnEvent E → Option E
  | .bytes _ => if r'.isClosed then some m.close else none
  | .deliver now =>
    match r with
    | .frame h pdu _ => some (m.receive now h pdu)
    | _ => none
  | .own e => some e
  | .close => some m.close

/-- Every connection step is a machine step or leaves the machine as it
is. -/
theorem conn_project {S E : Type} {m : Machine S E} {x y : ReceiveState × S} {e : ConnEvent E}
    (step : ConnTransition m x e y) : MachineStep m x.2 (m.project x.1 y.1 e) y.2 := by
  cases step with
  | bytes _ _ _ _ _ stillOpen => simp [Machine.project, stillOpen, MachineStep]
  | undelimitable _ _ _ _ _ closes => exact closes
  | deliver _ _ _ _ _ _ machine => exact machine
  | own _ _ _ _ _ machine => exact machine
  | close _ _ _ machine => exact machine

/-- Both orders of the APP document are allowed: FC3 at address 0xFFFF
with a quantity of 200 fails the quantity check (Figure 13: 03) and the
address check (Figure 9: 02). -/
theorem refuses_both_orders :
    Refuses 3 [0xFF, 0xFF, 0, 200] .illegalDataValue ∧
      Refuses 3 [0xFF, 0xFF, 0, 200] .illegalDataAddress :=
  ⟨.ordered _ _ _ rfl, .addressFirst _ _ rfl rfl rfl⟩

/-- [APP 6.21] A basic stream read from object 0 is accepted. -/
theorem check_device_id : check 43 [0x0E, 1, 0] = .accept (.readDeviceId 1 0) := rfl

/-- [APP 6.21, Figure 30] An illegal Read Device ID code may get 03 (the
text) or 02 (the figure's order). -/
theorem refuses_device_id_code :
    Refuses 43 [0x0E, 5, 0] .illegalDataValue ∧ Refuses 43 [0x0E, 5, 0] .illegalDataAddress :=
  ⟨.ordered _ _ _ rfl, .addressFirst _ _ rfl rfl rfl⟩

/-- 43 with MEI type 13 (CANopen) is refused with 01 (see the header). -/
theorem check_canopen : check 43 [0x0D, 0, 0] = .refuse .illegalFunction := rfl

/-- [APP 6.17] Function 23 reads after it writes: a register in both
blocks reads back the value just written. -/
theorem readWrite_reads_written (regs : Registers) (wa : Nat) (vs : List Nat) (i : Nat)
    (inside : i < vs.length) : writeRegisters regs wa vs (wa + i) = vs.getD i 0 := by
  simp [writeRegisters, inside]

/-- [APP 6.21] Every well-formed device has a nonempty basic stream: the
three mandatory objects are in it. -/
theorem basic_stream_nonempty (d : DeviceIdentity) (ok : d.WellFormed) : d.stream 1 ≠ [] := by
  obtain ⟨level, _, mandatory, _⟩ := ok
  obtain ⟨o, member, named⟩ := mandatory 0 (Nat.zero_le _)
  intro empty
  have : o ∈ d.stream 1 := by
    unfold DeviceIdentity.stream
    refine List.mem_filter.mpr ⟨member, ?_⟩
    simp only [objectCategory, named, decide_eq_true_eq, Nat.zero_le, ite_true]
    omega
  rw [empty] at this
  exact nomatch this

/-! ## Runs and progress

A run is an infinite sequence of states and events, each step a
transition or a step that leaves the machine as it is (`none`: in a
connection, bytes that complete no frame). Progress is stated over runs of
the machine and then over runs of whole connections. Two kinds of premise
appear:

* `ClockFair` is about the environment: time passes, so for every clock
  reading a tick at or past it comes. Both machines have timers (the
  client's response timer [TCP 4.4.1.1 Figure 11], the server's deadline
  for its user application, see the header); a timer means nothing in a
  run whose clock stops.
* `ServerLiveness` and `ClientLiveness` are obligations of the engine
  itself, not assumptions about the network. Sending is the engine's own
  step: "Send response to TCP_Mgt" [TCP 4.4.2.1 Figure 15] and "Send MODBUS
  request To TCP management" [TCP 4.4.1.1 Figure 11]. An engine written
  from this spec must meet them as well as refine the transitions.

From these, every accepted server transaction is eventually released with
its response sent, and every client transaction eventually leaves the
table with a confirmation. The connection may close at any point
[TCP 4.2.1.1]; a close also ends every transaction, and the client then
confirms each one negatively. -/

/-! ### Server -/

def ServerRun (c : ServerConfig) (st : Nat → ServerState) (ev : Nat → Option ServerEvent) :
    Prop :=
  ∀ i, MachineStep (serverMachine c) (st i) (ev i) (st (i + 1))

/-- The state a server starts in. -/
def ServerState.init : ServerState := ⟨[], [], 0, false⟩

/-- Time passes [environment]. -/
def ServerClockFair (ev : Nat → Option ServerEvent) : Prop :=
  ∀ i T, ∃ j, i ≤ j ∧ ∃ now, T ≤ now ∧ ev j = some (.tick now)

/-- A transaction with key `k` is in the table. -/
def ServerState.holds (s : ServerState) (k : Nat) : Prop := ∃ slot ∈ s.slots, slot.key = k

def ServerState.ready (s : ServerState) (k : Nat) : Prop :=
  ∀ slot ∈ s.slots, slot.key = k → slot.isAnswered

/-- The engine's obligation [TCP 4.4.2.1 Figure 15 "Send response to
TCP_Mgt" → "Release the MODBUS server transaction"; 4.4.2.5 "When the
response is sent, the transaction context must be free"; 4.4.2.2 the
Server Busy response is built to be sent]:

* a transaction whose response stays built is eventually sent (and so
  released);
* a queued Server Busy response is eventually sent. -/
def ServerLiveness (st : Nat → ServerState) : Prop :=
  (∀ i k, (st i).holds k → (∀ j, i ≤ j → (st j).holds k → (st j).ready k) →
      ∃ j, i ≤ j ∧ ¬(st j).holds k) ∧
  (∀ i o, o ∈ (st i).busy → ∃ j, i ≤ j ∧ ∀ o' ∈ (st j).busy, o'.key ≠ o.key)

/-- Every key in the table was drawn from the counter. -/
def ServerState.keysBelow (s : ServerState) : Prop := ∀ slot ∈ s.slots, slot.key < s.nextKey

/-- A map over the slots that keeps each slot's key and deadline, and keeps
a built response built. -/
structure SlotMap (f : Slot → Slot) : Prop where
  key : ∀ x, (f x).key = x.key
  deadline : ∀ x, (f x).deadline = x.deadline
  answered : ∀ x, x.isAnswered → (f x).isAnswered

theorem slotMap_take (k : Nat) : SlotMap (Slot.take k) where
  key x := by unfold Slot.take; split <;> (try split) <;> rfl
  deadline x := by unfold Slot.take; split <;> (try split) <;> rfl
  answered x h := by
    unfold Slot.take; split
    · rename_i q hp; simp [Slot.isAnswered, hp] at h
    · exact h

theorem slotMap_answerWith (k now : Nat) (q : Request) (r : Reply) :
    SlotMap (Slot.answerWith k now q r) where
  key x := by unfold Slot.answerWith; split <;> rfl
  deadline x := by unfold Slot.answerWith; split <;> rfl
  answered x h := by
    unfold Slot.answerWith; split
    · simp [Slot.isAnswered]
    · exact h

theorem slotMap_expire (now : Nat) : SlotMap (expire now) where
  key x := by unfold expire; split <;> (try split) <;> rfl
  deadline x := by unfold expire; split <;> (try split) <;> rfl
  answered x h := by
    unfold expire; split
    · exact h
    · split
      · simp [Slot.isAnswered]
      · exact h

/-- After a step, every slot with key `k` comes from a slot with key `k`
before it, with the same deadline, and a built response stays built. A new
slot gets the counter's key, so a key below the counter is never reused. -/
def ServerState.origin (k : Nat) (s s' : ServerState) : Prop :=
  ∀ slot ∈ s'.slots, slot.key = k →
    ∃ x ∈ s.slots, x.key = k ∧ x.deadline = slot.deadline ∧ (x.isAnswered → slot.isAnswered)

theorem origin_map {f : Slot → Slot} (hf : SlotMap f) (k : Nat) (l : List Slot) :
    ∀ slot ∈ l.map f, slot.key = k →
      ∃ x ∈ l, x.key = k ∧ x.deadline = slot.deadline ∧ (x.isAnswered → slot.isAnswered) := by
  intro slot m hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
  exact ⟨x, hx, (hf.key x) ▸ hk, (hf.deadline x).symm, hf.answered x⟩

theorem origin_same (k : Nat) (l : List Slot) :
    ∀ slot ∈ l, slot.key = k →
      ∃ x ∈ l, x.key = k ∧ x.deadline = slot.deadline ∧ (x.isAnswered → slot.isAnswered) :=
  fun slot m hk => ⟨slot, m, hk, rfl, id⟩

theorem origin_append {k n : Nat} (fresh : k < n) (l : List Slot) (new : Slot) (key : new.key = n) :
    ∀ slot ∈ l ++ [new], slot.key = k →
      ∃ x ∈ l, x.key = k ∧ x.deadline = slot.deadline ∧ (x.isAnswered → slot.isAnswered) := by
  intro slot m hk
  rcases List.mem_append.mp m with m | m
  · exact origin_same k l slot m hk
  · have : slot = new := List.mem_singleton.mp m
    subst this; omega

theorem server_step_keys {c : ServerConfig} {s s' : ServerState} {e : ServerEvent}
    (step : ServerTransition c s e s') (inv : s.keysBelow) :
    s'.keysBelow ∧ s.nextKey ≤ s'.nextKey := by
  cases step with
  | discard => exact ⟨inv, Nat.le_refl _⟩
  | lengthDiscard => exact ⟨inv, Nat.le_refl _⟩
  | lengthClose => exact ⟨fun _ m => (nomatch m), Nat.le_refl _⟩
  | discardUndefined => exact ⟨inv, Nat.le_refl _⟩
  | busy => exact ⟨fun slot m => Nat.lt_succ_of_lt (inv slot m), Nat.le_succ _⟩
  | refuse =>
    refine ⟨fun slot m => ?_, Nat.le_succ _⟩
    rcases List.mem_append.mp m with m | m
    · exact Nat.lt_succ_of_lt (inv slot m)
    · rw [List.mem_singleton.mp m]; exact Nat.lt_succ_self _
  | accept =>
    refine ⟨fun slot m => ?_, Nat.le_succ _⟩
    rcases List.mem_append.mp m with m | m
    · exact Nat.lt_succ_of_lt (inv slot m)
    · rw [List.mem_singleton.mp m]; exact Nat.lt_succ_self _
  | offer key =>
    refine ⟨fun slot m => ?_, Nat.le_refl _⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
    rw [(slotMap_take key).key]; exact inv x hx
  | answer key now r q =>
    refine ⟨fun slot m => ?_, Nat.le_refl _⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
    rw [(slotMap_answerWith key now q r).key]; exact inv x hx
  | answerStale => exact ⟨inv, Nat.le_refl _⟩
  | transmit => exact ⟨fun slot m => inv slot (List.mem_filter.mp m).1, Nat.le_refl _⟩
  | transmitBusy => exact ⟨inv, Nat.le_refl _⟩
  | tick now =>
    refine ⟨fun slot m => ?_, Nat.le_refl _⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
    rw [(slotMap_expire now).key]; exact inv x hx
  | close => exact ⟨fun _ m => (nomatch m), Nat.le_refl _⟩

theorem server_step_origin {c : ServerConfig} {s s' : ServerState} {e : ServerEvent} {k : Nat}
    (step : ServerTransition c s e s') (fresh : k < s.nextKey) : ServerState.origin k s s' := by
  cases step with
  | discard => exact origin_same k _
  | lengthDiscard => exact origin_same k _
  | lengthClose => intro _ m; exact nomatch m
  | discardUndefined => exact origin_same k _
  | busy => exact origin_same k _
  | refuse => exact origin_append fresh _ _ rfl
  | accept => exact origin_append fresh _ _ rfl
  | offer key => exact origin_map (slotMap_take key) k _
  | answer key now r q => exact origin_map (slotMap_answerWith key now q r) k _
  | answerStale => exact origin_same k _
  | transmit =>
    intro slot m hk
    exact origin_same k _ slot (List.mem_filter.mp m).1 hk
  | transmitBusy => exact origin_same k _
  | tick now => exact origin_map (slotMap_expire now) k _
  | close => intro _ m; exact nomatch m

theorem server_mstep_keys {c : ServerConfig} {s s' : ServerState} {e : Option ServerEvent}
    (step : MachineStep (serverMachine c) s e s') (inv : s.keysBelow) :
    s'.keysBelow ∧ s.nextKey ≤ s'.nextKey := by
  cases e with
  | none =>
    have same : s' = s := step
    subst same; exact ⟨inv, Nat.le_refl _⟩
  | some e => exact server_step_keys step inv

theorem server_mstep_origin {c : ServerConfig} {s s' : ServerState} {e : Option ServerEvent}
    {k : Nat} (step : MachineStep (serverMachine c) s e s') (fresh : k < s.nextKey) :
    ServerState.origin k s s' := by
  cases e with
  | none =>
    have same : s' = s := step
    subst same; exact origin_same k _
  | some e => exact server_step_origin step fresh

/-- Induction from `i` upwards. -/
theorem le_ind {i : Nat} {motive : (j : Nat) → i ≤ j → Prop} (base : motive i (Nat.le_refl i))
    (succ : ∀ j (hj : i ≤ j), motive j hj → motive (j + 1) (Nat.le_succ_of_le hj)) :
    ∀ j (hj : i ≤ j), motive j hj := by
  intro j hj
  induction hj with
  | refl => exact base
  | step h ih => exact succ _ h ih

theorem exists_deadline_bound : ∀ l : List Slot, ∃ D, ∀ x ∈ l, x.deadline ≤ D
  | [] => ⟨0, fun _ m => nomatch m⟩
  | y :: l =>
    let ⟨D, hD⟩ := exists_deadline_bound l
    ⟨max y.deadline D, fun x m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hD x m) (Nat.le_max_right _ _)⟩

/-- Progress for the server [TCP 4.4.2.1 Figure 15; 4.4.2.5]: in a run with
a passing clock, by an engine that meets its sending obligation, every
transaction in the table is eventually released: its response sent, or
the connection closed. A transaction the user application never answers
gets 04 at its deadline (`expire`), and is then sent. -/
theorem server_answers_every_transaction (c : ServerConfig) (st : Nat → ServerState)
    (ev : Nat → Option ServerEvent) (run : ServerRun c st ev) (start : (st 0).keysBelow)
    (clock : ServerClockFair ev) (live : ServerLiveness st) (i k : Nat) (held : (st i).holds k) :
    ∃ j, i ≤ j ∧ ¬(st j).holds k := by
  have inv : ∀ j, (st j).keysBelow := by
    intro j
    induction j with
    | zero => exact start
    | succ j ih => exact (server_mstep_keys (run j) ih).1
  have mono : ∀ j, i ≤ j → (st i).nextKey ≤ (st j).nextKey := by
    intro j hj
    induction j, hj using le_ind with
    | base => exact Nat.le_refl _
    | succ j _ ih => exact Nat.le_trans ih (server_mstep_keys (run j) (inv j)).2
  obtain ⟨slot0, m0, hk0⟩ := held
  have fresh : ∀ j, i ≤ j → k < (st j).nextKey := fun j hj =>
    Nat.lt_of_lt_of_le (hk0 ▸ inv i slot0 m0) (mono j hj)
  obtain ⟨D, hD⟩ := exists_deadline_bound (st i).slots
  -- Every slot with key k keeps a deadline of at most D.
  have bounded : ∀ j, i ≤ j → ∀ slot ∈ (st j).slots, slot.key = k → slot.deadline ≤ D := by
    intro j hj
    induction j, hj using le_ind with
    | base => exact fun slot m _ => hD slot m
    | succ j hj ih =>
      intro slot m hk
      obtain ⟨x, hx, xk, xd, _⟩ := server_mstep_origin (run j) (fresh j hj) slot m hk
      exact xd ▸ ih x hx xk
  obtain ⟨j0, hj0, now, late, tickAt⟩ := clock i D
  have step0 : ServerTransition c (st j0) (.tick now) (st (j0 + 1)) := by
    have h := run j0
    rw [tickAt] at h
    exact h
  have readyAfter : (st (j0 + 1)).ready k := fun slot m hk =>
    server_tick_answers c _ _ now step0 slot m
      (Nat.le_trans (bounded (j0 + 1) (Nat.le_succ_of_le hj0) slot m hk) late)
  have stays : ∀ j, j0 + 1 ≤ j → (st j).ready k := by
    intro j hj
    induction j, hj using le_ind with
    | base => exact readyAfter
    | succ j hj ih =>
      intro slot m hk
      obtain ⟨x, hx, xk, _, xa⟩ :=
        server_mstep_origin (run j) (fresh j (by omega)) slot m hk
      exact xa (ih x hx xk)
  by_cases still : (st (j0 + 1)).holds k
  · obtain ⟨j, hj, gone⟩ := live.1 (j0 + 1) k still (fun j hj _ => stays j hj)
    exact ⟨j, by omega, gone⟩
  · exact ⟨j0 + 1, by omega, still⟩

/-! ### Client -/

def ClientRun (c : ClientConfig) (st : Nat → ClientState) (ev : Nat → Option ClientEvent) :
    Prop :=
  ∀ i, MachineStep (clientMachine c) (st i) (ev i) (st (i + 1))

/-- The state a client starts in. -/
def ClientState.init : ClientState := ⟨[], [], false⟩

/-- Time passes [environment]. -/
def ClientClockFair (ev : Nat → Option ClientEvent) : Prop :=
  ∀ i T, ∃ j, i ≤ j ∧ ∃ now, T ≤ now ∧ ev j = some (.tick now)

/-- `p` is the pending transaction with identifier `t`. -/
def ClientState.entry (s : ClientState) (t : Nat) (p : Pending) : Prop :=
  p ∈ s.pending ∧ p.transaction = t

/-- [TCP 4.4.1.2] "at a time, on a TCP connection, this identifier must be
unique". -/
def ClientState.uniqueIds (s : ClientState) : Prop := (s.pending.map Pending.transaction).Nodup

/-- The engine's obligation [TCP 4.4.1.1 Figure 11 "Send MODBUS request To
TCP management"]: a request waiting to be sent, first time or retry, is
eventually handed to the TCP management ("[Send OK]") or the send fails
("[Send Not OK]"). -/
def ClientLiveness (st : Nat → ClientState) : Prop :=
  ∀ i t p, (st i).entry t p → p.sent = false →
    ∃ j, i ≤ j ∧ ∀ p', (st j).entry t p' → p'.sent = true

/-- What is left of a transaction's life: two units per retry left, and one
more while it waits to be sent. -/
def Pending.measure (p : Pending) : Nat := 2 * p.retriesLeft + (if p.sent then 0 else 1)

theorem unique_of_nodup : ∀ {l : List Pending}, (l.map Pending.transaction).Nodup →
    ∀ {p q : Pending}, p ∈ l → q ∈ l → p.transaction = q.transaction → p = q
  | [], _, _, _, m, _, _ => nomatch m
  | a :: l, nd, p, q, hp, hq, e => by
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨notIn, nd⟩ := nd
    rcases List.mem_cons.mp hp with pa | pl
    · rcases List.mem_cons.mp hq with qa | ql
      · rw [pa, qa]
      · subst pa
        exact absurd (e ▸ List.mem_map_of_mem (f := Pending.transaction) ql) notIn
    · rcases List.mem_cons.mp hq with qa | ql
      · subst qa
        exact absurd (e.symm ▸ List.mem_map_of_mem (f := Pending.transaction) pl) notIn
      · exact unique_of_nodup nd pl ql e

theorem markSent_transaction (t d : Nat) (p : Pending) :
    (p.markSent t d).transaction = p.transaction := by
  unfold Pending.markSent; split <;> rfl

theorem onTimer_transaction {now : Nat} {p q : Pending} (h : p.onTimer now = some q) :
    q.transaction = p.transaction := by
  unfold Pending.onTimer at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem onTimer_cases {now : Nat} {p q : Pending} (h : p.onTimer now = some q) :
    (q = p ∧ p.expired now = false) ∨ q.measure < p.measure := by
  unfold Pending.onTimer at h
  split at h
  · rename_i hexp
    split at h
    · rename_i left
      cases h
      right
      have sent : p.sent = true := by
        simp only [Pending.expired, Bool.and_eq_true] at hexp; exact hexp.1
      simp only [Pending.measure, sent]
      simp
      omega
    · cases h
  · rename_i hexp
    cases h
    left
    exact ⟨rfl, by simpa using hexp⟩

theorem onTimer_none {now : Nat} {p : Pending} (h : p.onTimer now = none) :
    p.expired now = true ∧ p.retriesLeft = 0 := by
  unfold Pending.onTimer at h
  split at h
  · split at h
    · cases h
    · rename_i hexp left; exact ⟨hexp, by omega⟩
  · cases h

theorem filterMap_map_sublist {f : Pending → Option Pending}
    (hf : ∀ x y, f x = some y → y.transaction = x.transaction) :
    ∀ l : List Pending, ((l.filterMap f).map Pending.transaction).Sublist (l.map Pending.transaction)
  | [] => List.Sublist.slnil
  | x :: l => by
    rw [List.filterMap_cons]
    cases h : f x with
    | none => exact (filterMap_map_sublist hf l).cons _
    | some y =>
      rw [List.map_cons, List.map_cons, hf x y h]
      exact (filterMap_map_sublist hf l).cons_cons _

theorem client_step_ids {c : ClientConfig} {s s' : ClientState} {e : ClientEvent}
    (step : ClientTransition c s e s') (ids : s.uniqueIds) : s'.uniqueIds := by
  cases step with
  | submit demand unit transaction q _ _ _ _ _ unique =>
    show ((s.pending ++ _).map Pending.transaction).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨ids, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_singleton.mp hb]
    exact unique p hp
  | full => exact ids
  | invalid => exact ids
  | submitClosed => exact ids
  | transmit p now =>
    show ((s.pending.map (Pending.markSent p.transaction (now + c.timeout))).map
      Pending.transaction).Nodup
    rw [List.map_map]
    have : (Pending.transaction ∘ Pending.markSent p.transaction (now + c.timeout)) =
        Pending.transaction := funext fun x => markSent_transaction _ _ x
    rw [this]; exact ids
  | sendFail => exact ids.sublist ((List.filter_sublist).map _)
  | discard => exact ids
  | confirm => exact ids.sublist ((List.filter_sublist).map _)
  | tick now =>
    exact ids.sublist (filterMap_map_sublist (fun _ _ h => onTimer_transaction h) _)
  | deliver => exact ids
  | close => exact List.nodup_nil

theorem client_step_entry {c : ClientConfig} {s s' : ClientState} {e : ClientEvent}
    {t : Nat} {p p' : Pending} (step : ClientTransition c s e s') (ids : s.uniqueIds)
    (before : s.entry t p) (after : s'.entry t p') : p' = p ∨ p'.measure < p.measure := by
  have same : p' ∈ s.pending → p' = p := fun m =>
    unique_of_nodup ids m before.1 (after.2.trans before.2.symm)
  cases step with
  | submit demand unit transaction q _ _ _ _ _ unique =>
    rcases List.mem_append.mp after.1 with m | m
    · exact .inl (same m)
    · have hp' := List.mem_singleton.mp m
      have : p'.transaction = transaction := by rw [hp']
      exact absurd (before.2.trans (after.2.symm.trans this)) (unique p before.1)
  | full => exact .inl (same after.1)
  | invalid => exact .inl (same after.1)
  | submitClosed => exact .inl (same after.1)
  | transmit q now _ member unsent =>
    obtain ⟨x, hx, hxp⟩ := List.mem_map.mp after.1
    have xt : x.transaction = t := by
      rw [← markSent_transaction q.transaction (now + c.timeout) x, hxp]; exact after.2
    have xp : x = p := unique_of_nodup ids hx before.1 (xt.trans before.2.symm)
    subst xp
    unfold Pending.markSent at hxp
    split at hxp
    · rename_i hq
      have qx : q = x := unique_of_nodup ids member hx hq.symm
      subst qx
      subst hxp
      right
      simp [Pending.measure, unsent]
    · exact .inl hxp.symm
  | sendFail => exact .inl (same (List.mem_filter.mp after.1).1)
  | discard => exact .inl (same after.1)
  | confirm => exact .inl (same (List.mem_filter.mp after.1).1)
  | tick now =>
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.mp after.1
    have xp : x = p :=
      unique_of_nodup ids hx before.1 ((onTimer_transaction hxp).symm.trans
        (after.2.trans before.2.symm))
    subst xp
    rcases onTimer_cases hxp with ⟨h, _⟩ | h
    · exact .inl h
    · exact .inr h
  | deliver => exact .inl (same after.1)
  | close => exact nomatch after.1

theorem client_mstep_ids {c : ClientConfig} {s s' : ClientState} {e : Option ClientEvent}
    (step : MachineStep (clientMachine c) s e s') (ids : s.uniqueIds) : s'.uniqueIds := by
  cases e with
  | none =>
    have same : s' = s := step
    subst same; exact ids
  | some e => exact client_step_ids step ids

theorem client_mstep_entry {c : ClientConfig} {s s' : ClientState} {e : Option ClientEvent}
    {t : Nat} {p p' : Pending} (step : MachineStep (clientMachine c) s e s') (ids : s.uniqueIds)
    (before : s.entry t p) (after : s'.entry t p') : p' = p ∨ p'.measure < p.measure := by
  cases e with
  | none =>
    have same : s' = s := step
    subst same
    exact .inl (unique_of_nodup ids after.1 before.1 (after.2.trans before.2.symm))
  | some e => exact client_step_entry step ids before after

/-- A tick at or past the response timer of a sent transaction retries it
or ends it [TCP 4.4.1.1 Figure 11]. -/
theorem client_tick_entry {c : ClientConfig} {s s' : ClientState} {now t : Nat} {p p' : Pending}
    (step : ClientTransition c s (.tick now) s') (ids : s.uniqueIds) (before : s.entry t p)
    (after : s'.entry t p') (sent : p.sent = true) (due : p.deadline ≤ now) :
    p'.measure < p.measure := by
  cases step with
  | tick =>
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.mp after.1
    have xp : x = p :=
      unique_of_nodup ids hx before.1 ((onTimer_transaction hxp).symm.trans
        (after.2.trans before.2.symm))
    subst xp
    rcases onTimer_cases hxp with ⟨_, h⟩ | h
    · simp [Pending.expired, sent, due] at h
    · exact h

theorem confirm_demand (p : Pending) (h : Header) (pdu : List Nat) :
    (confirm p h pdu).demand = p.demand := by
  unfold confirm
  repeat' split
  all_goals rfl

/-- [TCP 4.4.1.1, 4.4.1.3] A transaction leaves the table only with a
confirmation for its demand: positive or negative on a response, negative
on a failed send, a timeout with no retries left, or a close. -/
theorem client_leave_confirms {c : ClientConfig} {s s' : ClientState} {e : ClientEvent}
    {t : Nat} {p : Pending} (step : ClientTransition c s e s') (ids : s.uniqueIds)
    (before : s.entry t p) (gone : ∀ p', ¬s'.entry t p') :
    ∃ extra, s'.confirmations = s.confirmations ++ extra ∧ ∃ conf ∈ extra, conf.demand = p.demand := by
  have kept : p ∈ s'.pending → False := fun m => gone p ⟨m, before.2⟩
  cases step with
  | submit => exact (kept (List.mem_append_left _ before.1)).elim
  | full => exact (kept before.1).elim
  | invalid => exact (kept before.1).elim
  | submitClosed => exact (kept before.1).elim
  | transmit q now =>
    exact (gone _ ⟨List.mem_map_of_mem before.1,
      (markSent_transaction _ _ p).trans before.2⟩).elim
  | sendFail q member =>
    by_cases hq : p.transaction = q.transaction
    · have : p = q := unique_of_nodup ids before.1 member hq
      subst this
      exact ⟨_, rfl, _, List.mem_singleton_self _, rfl⟩
    · exact (kept (List.mem_filter.mpr ⟨before.1, by simpa using hq⟩)).elim
  | discard => exact (kept before.1).elim
  | confirm h pdu q _ _ member =>
    by_cases hq : p.transaction = q.transaction
    · have : p = q := unique_of_nodup ids before.1 member hq
      subst this
      exact ⟨_, rfl, _, List.mem_singleton_self _, confirm_demand p h pdu⟩
    · exact (kept (List.mem_filter.mpr ⟨before.1, by simpa using hq⟩)).elim
  | tick now =>
    cases hp : p.onTimer now with
    | some q =>
      exact (gone q ⟨List.mem_filterMap.mpr ⟨p, before.1, hp⟩,
        (onTimer_transaction hp).trans before.2⟩).elim
    | none =>
      obtain ⟨hexp, none⟩ := onTimer_none hp
      simp only [Pending.expired, Bool.and_eq_true, decide_eq_true_eq] at hexp
      exact ⟨_, rfl, _, timeout_confirms now p s.pending before.1 hexp.1 hexp.2 none, rfl⟩
  | deliver => exact (kept before.1).elim
  | close =>
    exact ⟨_, rfl, _, List.mem_map_of_mem (f := fun p => Confirmation.negative p.demand
      .connectionClosed) before.1, rfl⟩

/-- Progress for the client [TCP 4.4.1.1 Figure 11; 4.4.1.3]: in a run with
a passing clock, by an engine that meets its sending obligation, every
pending transaction eventually leaves the table, after at most its retries
(and with a confirmation for its demand, `client_leave_confirms`). -/
theorem client_ends_every_transaction (c : ClientConfig) (st : Nat → ClientState)
    (ev : Nat → Option ClientEvent) (run : ClientRun c st ev) (start : (st 0).uniqueIds)
    (clock : ClientClockFair ev) (live : ClientLiveness st) (i t : Nat) (p : Pending)
    (held : (st i).entry t p) :
    ∃ j, i ≤ j ∧ ∀ p', ¬(st j).entry t p' := by
  have ids : ∀ j, (st j).uniqueIds := by
    intro j
    induction j with
    | zero => exact start
    | succ j ih => exact client_mstep_ids (run j) ih
  refine Classical.byContradiction fun never => ?_
  have always : ∀ j, i ≤ j → ∃ p', (st j).entry t p' := fun j hj =>
    Classical.byContradiction fun none => never ⟨j, hj, fun p' e => none ⟨p', e⟩⟩
  -- From an entry at j, the entry stays the same or its measure drops.
  have persist : ∀ j p, i ≤ j → (st j).entry t p → ∀ n,
      (∃ j', j ≤ j' ∧ ∃ p', (st j').entry t p' ∧ p'.measure < p.measure) ∨
        (st (j + n)).entry t p := by
    intro j p hj hp n
    induction n with
    | zero => exact .inr hp
    | succ n ih =>
      rcases ih with drop | same
      · exact .inl drop
      · obtain ⟨p', hp'⟩ := always (j + n + 1) (by omega)
        rcases client_mstep_entry (run (j + n)) (ids _) same hp' with rfl | lt
        · exact .inr hp'
        · exact .inl ⟨j + n + 1, by omega, p', hp', lt⟩
  have progress : ∀ j p, i ≤ j → (st j).entry t p →
      ∃ j', i ≤ j' ∧ ∃ p', (st j').entry t p' ∧ p'.measure < p.measure := by
    intro j p hj hp
    cases hs : p.sent with
    | false =>
      obtain ⟨j1, hj1, allSent⟩ := live j t p hp hs
      rcases persist j p hj hp (j1 - j) with ⟨j', hj', drop⟩ | same
      · exact ⟨j', by omega, drop⟩
      · rw [show j + (j1 - j) = j1 by omega] at same
        exact absurd (allSent p same) (by simp [hs])
    | true =>
      obtain ⟨j1, hj1, now, late, tickAt⟩ := clock j p.deadline
      rcases persist j p hj hp (j1 - j) with ⟨j', hj', drop⟩ | same
      · exact ⟨j', by omega, drop⟩
      · rw [show j + (j1 - j) = j1 by omega] at same
        obtain ⟨p', hp'⟩ := always (j1 + 1) (by omega)
        have step : ClientTransition c (st j1) (.tick now) (st (j1 + 1)) := by
          have h := run j1
          rw [tickAt] at h
          exact h
        exact ⟨j1 + 1, by omega, p', hp', client_tick_entry step (ids j1) same hp' hs late⟩
  have bottom : ∀ m j p, i ≤ j → (st j).entry t p → p.measure ≤ m → False := by
    intro m
    induction m with
    | zero =>
      intro j p hj hp hm
      obtain ⟨_, _, _, _, lt⟩ := progress j p hj hp
      omega
    | succ m ih =>
      intro j p hj hp hm
      obtain ⟨j', hj', p', hp', lt⟩ := progress j p hj hp
      exact ih j' p' hj' hp' (by omega)
  exact bottom p.measure i p (Nat.le_refl _) held (Nat.le_refl _)

/-! ### Whole connections -/

/-- Progress for a server connection: the framing machine and the server
together, with byte and delivery steps between the server's own. The
clock premise names ticks of the server; everything else is as in
`server_answers_every_transaction`. -/
theorem server_connection_answers (c : ServerConfig) (st : Nat → ReceiveState × ServerState)
    (ev : Nat → ConnEvent ServerEvent)
    (run : ∀ i, ConnTransition (serverMachine c) (st i) (ev i) (st (i + 1)))
    (start : (st 0).2.keysBelow)
    (clock : ∀ i T, ∃ j, i ≤ j ∧ ∃ now, T ≤ now ∧ ev j = .own (.tick now))
    (live : ServerLiveness fun i => (st i).2) (i k : Nat) (held : (st i).2.holds k) :
    ∃ j, i ≤ j ∧ ¬(st j).2.holds k :=
  server_answers_every_transaction c (fun i => (st i).2)
    (fun i => (serverMachine c).project (st i).1 (st (i + 1)).1 (ev i))
    (fun i => conn_project (run i)) start
    (fun i T => by
      obtain ⟨j, hj, now, late, tickAt⟩ := clock i T
      exact ⟨j, hj, now, late, by simp only [tickAt, Machine.project]⟩)
    live i k held

/-- Progress for a client connection, as `client_ends_every_transaction`. -/
theorem client_connection_ends (c : ClientConfig) (st : Nat → ReceiveState × ClientState)
    (ev : Nat → ConnEvent ClientEvent)
    (run : ∀ i, ConnTransition (clientMachine c) (st i) (ev i) (st (i + 1)))
    (start : (st 0).2.uniqueIds)
    (clock : ∀ i T, ∃ j, i ≤ j ∧ ∃ now, T ≤ now ∧ ev j = .own (.tick now))
    (live : ClientLiveness fun i => (st i).2) (i t : Nat) (p : Pending)
    (held : (st i).2.entry t p) :
    ∃ j, i ≤ j ∧ ∀ p', ¬(st j).2.entry t p' :=
  client_ends_every_transaction c (fun i => (st i).2)
    (fun i => (clientMachine c).project (st i).1 (st (i + 1)).1 (ev i))
    (fun i => conn_project (run i)) start
    (fun i T => by
      obtain ⟨j, hj, now, late, tickAt⟩ := clock i T
      exact ⟨j, hj, now, late, by simp only [tickAt, Machine.project]⟩)
    live i t p held

end Spec
