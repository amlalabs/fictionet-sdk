/- Modbus over TCP, client and server, as the two Modbus Organization
documents state it:

* [APP] MODBUS Application Protocol Specification V1.1b3 (April 26, 2012),
  sections 4.1, 4.2, 4.3, 4.4, 4.5, 6.1 to 6.6, 6.11, 6.12 and 7.
  https://www.modbus.org/file/secure/modbusprotocolspecification.pdf
* [TCP] MODBUS Messaging on TCP/IP Implementation Guide V1.0b (October 24,
  2006), sections 3.1.2, 3.1.3, 4.2.1 and 4.4.
  https://www.modbus.org/file/secure/messagingimplementationguide.pdf

Neither is an IETF RFC, so there is no rfc-editor.org text. Every rule below
was checked against the text of these two PDFs.

What this file states:

* Bytes on the wire: big-endian fields [APP 4.2], the 7-byte MBAP header
  [TCP 3.1.3], request and response PDUs byte for byte for function codes
  1, 2, 3, 4, 5, 6, 15 and 16 [APP 6.1-6.6, 6.11, 6.12], exception PDUs
  [APP 4.1, 7], and the response ADU a server builds [TCP 4.4.2.5].
* Stream delimiting by the MBAP length [TCP 3.1.2].
* Which exception a refused request gets, in the order of APP Figures 11 to
  16, 21 and 22: 01 first [TCP 4.4.2.2], then 03, then 02.
* The client [TCP 4.4.1]: a table of 1 to 16 pending transactions with
  unique transaction identifiers, the response timer with retries, discard
  of responses that match no pending transaction, and positive and negative
  confirmations to the user application (Figures 11, 12 and 13).
* The server [TCP 4.4.2]: discard of indications with an MBAP error
  (Figure 16), a table of 1 to 16 transactions, exception 06 when it is
  full, the service handed to the user application with the answers the
  figures allow (Figure 15, 17), and release of the transaction once the
  response is sent [TCP 4.4.2.5].
* Progress: a server tick at or after a transaction's deadline answers it,
  and a client tick at or after a transaction's deadline retries it or
  confirms it negatively. Both are proved below.

Allowed choices are relations, not schedules. The order in which a server
sends ready responses, the transaction identifiers a client picks, the
data a user application reads, and which of the allowed answers a user
application gives are all left open where the documents leave them open.

Left out, with the reason:

* Serial-line-only functions 7, 8, 11, 12 and 17 [APP 6.7-6.10, 6.13]:
  they are defined for serial line only. A server answers them 01.
* Functions 20 to 24 and 43 [APP 6.14-6.21]: the engine does not implement
  them; stock Modbus/TCP clients and PLC servers use the eight functions
  here. A server answers them 01 [TCP 4.4.2.2]; a client never sends them.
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

/-- "MBAP OK" in [TCP 4.4.2.2] Figure 16 and [TCP 4.4.1.3]: the protocol is
Modbus, and the length counts the unit identifier plus a PDU of 1 to 253
bytes ([TCP 3.1.3] "a byte count of the following fields, including the
Unit Identifier and data fields"; [APP 4.1] a PDU has a one-byte function
code and at most 253 bytes). -/
def Header.Ok (h : Header) : Prop :=
  h.protocol = modbusProtocol ∧ 2 ≤ h.length ∧ h.length ≤ maxPdu + 1

instance (h : Header) : Decidable h.Ok := by
  unfold Header.Ok; infer_instance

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

/-! ## Requests [APP 6.1-6.6, 6.11, 6.12] -/

/-- The eight requests in scope, decoded. In the PDU, data items are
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
  deriving DecidableEq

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

def Request.address : Request → Nat
  | .readCoils a _ | .readDiscreteInputs a _ | .readHoldingRegisters a _
  | .readInputRegisters a _ | .writeSingleCoil a _ | .writeSingleRegister a _
  | .writeMultipleCoils a _ | .writeMultipleRegisters a _ => a

def Request.quantity : Request → Nat
  | .readCoils _ n | .readDiscreteInputs _ n | .readHoldingRegisters _ n
  | .readInputRegisters _ n => n
  | .writeSingleCoil .. | .writeSingleRegister .. => 1
  | .writeMultipleCoils _ vs => vs.length
  | .writeMultipleRegisters _ vs => vs.length

/-- The field ranges of each request table:
[APP 6.1] Starting Address 0x0000 to 0xFFFF, Quantity of coils 1 to 2000;
[APP 6.2] Quantity of Inputs 1 to 2000;
[APP 6.3] Quantity of Registers 1 to 125;
[APP 6.4] Quantity of Input Registers 0x0001 to 0x007D;
[APP 6.5] Output Address 0x0000 to 0xFFFF;
[APP 6.6] Register Value 0x0000 to 0xFFFF;
[APP 6.11] Quantity of Outputs 0x0001 to 0x07B0;
[APP 6.12] Quantity of Registers 0x0001 to 0x007B.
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

/-- [APP 6.5] "A value of FF 00 hex requests the output to be ON. A value of
00 00 requests it to be OFF." -/
def coilValue (on : Bool) : List Nat := if on then [0xFF, 0x00] else [0x00, 0x00]

/-- The request PDU, byte for byte. Each line cites its request table.
[APP 6.11] Byte Count N = byteCount quantity; [APP 6.12] Byte Count
2 x N. -/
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

def supported (f : Nat) : Bool := f ∈ [1, 2, 3, 4, 5, 6, 15, 16]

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
data bytes `data`, in the order the figures give.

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
  | _, _ => .refuse .illegalDataValue

/-! ## Responses [APP 4.1, 6.1-6.6, 6.11, 6.12, 7] -/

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
  | .exception f code => [exceptionFunction f, code]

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
  | _, _ => false

/-- The data of a normal response PDU (the bytes after the function code),
read as a response to `q` [APP 6.1-6.6, 6.11, 6.12]. -/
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
  a TCP connection"]. -/
  | receive (h : Header) (pdu : List Nat)
  | tick (now : Nat)
  /-- The user application takes its next confirmation. -/
  | deliver (c : Confirmation)
  | close

/-- [TCP 4.4.1.3] Parse a response bound to pending transaction `p`:

* "After the verification of the Protocol Identifier that must be 0x0000,
  the length gives the size of the MODBUS response"; Figure 13 sends a
  negative confirmation for "[Other_protocol]".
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
  else if ¬(2 ≤ h.length ∧ h.length ≤ maxPdu + 1) then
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
  if p.transaction = transaction then { p with sent := true, deadline := deadline } else p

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
        { s with pending := s.pending ++ [⟨demand, transaction, unit, q, false, 0, c.retries⟩] }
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
  MODBUS pending transaction, the response must be discarded." -/
  | discard (s h pdu) (live : s.closed = false)
      (none : ∀ p ∈ s.pending, p.transaction ≠ h.transaction) :
      ClientTransition c s (.receive h pdu) s
  /-- [TCP 4.4.1.3] "If the Transaction Identifier refers to a MODBUS pending
  transaction, the response must be parsed in order to send a MODBUS
  Confirmation to the User Application (positive or negative
  confirmation)"; the transaction then ends. This holds for every pending
  transaction, including one whose response timer expired and that waits to
  be sent again: a late response to the earlier send still answers it. -/
  | confirm (s h pdu p) (live : s.closed = false) (member : p ∈ s.pending)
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

/-! ## Server [TCP 4.4.2] -/

/-- The server's configuration. -/
structure ServerConfig where
  /-- [TCP 4.4.2.1] "NumberMaxOfSeverTransaction ... It may have a value from
  1 to 16 depending on the device capabilities." -/
  limit : Nat
  /-- How long the user application has to answer (see the header). -/
  timeout : Nat
  limitRange : 1 ≤ limit ∧ limit ≤ 16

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
[TCP 4.4.2.2]. -/
structure Outgoing where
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

/-- What the user application may answer to an accepted request:

* a correct normal response [APP 4.5, 6];
* 01 when the device is in no state to serve it [APP 7, 01: "It could also
  indicate that the server is in the wrong state to process a request of
  this type, for example because it is unconfigured and is being asked to
  return register values"];
* 02 when the block is not all mapped in the device [APP Figures 11-16,
  21, 22: "Starting Address == OK AND Starting Address + Quantity == OK";
  4.3, 4.4: the mapping "is totally vendor device specific"; 7, 02: "the
  combination of reference number and transfer length is invalid"];
* 04 when the action failed [APP Figures 11-16, 21, 22: "ReadDiscreteOutputs
  == OK" and the like, else "ExceptionCode = 04"].

03 is not among them: by the time the application sees a request every 03
check has passed, and [APP 7, 03] "specifically does NOT mean that a data
item submitted for storage in a register has a value outside the
expectation of the application program". The error tables of every
function list "01 or 02 or 03 or 04" only. -/
def AppAnswer (q : Request) (r : Reply) : Prop :=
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
  TCP Mgt"]. -/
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
  | discard (s now h pdu) (live : s.closed = false) (error : ¬h.Ok) :
      ServerTransition c s (.receive now h pdu) s
  /-- A request function code of 128 or more has no defined response
  [APP 4.1]; the server may discard it (see the header). -/
  | discardUndefined (s now h f data) (live : s.closed = false) (ok : h.Ok)
      (reserved : 128 ≤ f) :
      ServerTransition c s (.receive now h (f :: data)) s
  /-- [TCP 4.4.2.2] "In case of no more transactions available, the server
  builds a MODBUS exception response (Exception code 6 : Server Busy)." -/
  | busy (s now h f data) (live : s.closed = false) (ok : h.Ok)
      (full : c.limit ≤ s.slots.length) :
      ServerTransition c s (.receive now h (f :: data))
        { s with busy := s.busy ++
            [⟨h.transaction, h.unit, .exception f ExceptionCode.serverDeviceBusy.code⟩] }
  /-- [TCP 4.4.2.2] "If a MODBUS transaction is available ... Then the MODBUS
  PDU is parsed"; Figure 15 "[MB transaction refused]" → "Build a MODBUS
  Exception". -/
  | refuse (s now h f data code) (live : s.closed = false) (ok : h.Ok)
      (room : s.slots.length < c.limit) (refused : check f data = .refuse code) :
      ServerTransition c s (.receive now h (f :: data))
        { s with slots := s.slots ++ [⟨s.nextKey, h.transaction, h.unit, f, now + c.timeout,
                   .answered (.exception f code.code)⟩],
                 nextKey := s.nextKey + 1 }
  /-- [TCP 4.4.2.2] Figure 16 "MB Transaction accepted". -/
  | accept (s now h f data q) (live : s.closed = false) (ok : h.Ok)
      (room : s.slots.length < c.limit) (accepted : check f data = .accept q) :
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
      (pending : ∃ slot ∈ s.slots, slot.waitingFor key now = some q) (allowed : AppAnswer q r) :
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

/-! ## Refinement obligations for an engine written from this spec -/

def ClientRefinement {Implementation : Type} (c : ClientConfig) (rep : Implementation → ClientState)
    (step : Implementation → ClientEvent → Implementation → Prop) : Prop :=
  ∀ before event after, step before event after →
    ClientTransition c (rep before) event (rep after)

def ServerRefinement {Implementation : Type} (c : ServerConfig) (rep : Implementation → ServerState)
    (step : Implementation → ServerEvent → Implementation → Prop) : Prop :=
  ∀ before event after, step before event after →
    ServerTransition c (rep before) event (rep after)

def FramingRefinement {Implementation : Type} (rep : Implementation → ReceiveState)
    (step : Implementation → ReceiveEvent → Implementation → Prop) : Prop :=
  ∀ before event after, step before event after → ReceiveTransition (rep before) event (rep after)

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

end Spec
