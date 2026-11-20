import ModbusEngineSpec.Application
import Admission.Ids

/-!
# Modbus TCP engine

[APP] Modbus Application Protocol V1.1b3, April 26, 2012.
https://www.modbus.org/file/secure/modbusprotocolspecification.pdf
[TCP] Modbus Messaging on TCP/IP Implementation Guide V1.0b, October 24, 2006.
https://www.modbus.org/file/secure/messagingimplementationguide.pdf

## MUST and MUST NOT coverage

These are Modbus Organization documents, not RFCs. The table includes
mandatory field tables and diagrams as well as MUST/MUST NOT prose.
Names are in `Spec`; wire predicates named `Modbus` belong to the imported
protocol specification. The connection rules of the layer below (access
control, the two pools, eviction, closing) are the predicate `Managed`,
stated with the protocol's `Modbus.AcceptConnection`,
`Modbus.OpenClientConnection`, `Modbus.ConnectionClose` and
`Modbus.ClientConnectionLifetime`.

| Source section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| APP 4.1-4.2, TCP 3.1.2-3.1.3 | Wire size, byte order, MBAP length/protocol, complete stream frames | `Modbus.decodeRequest`, `Modbus.decodeResponse`, `Modbus.decodeFrame`, `Modbus.encodeAdu`; protocol boundary below |
| APP 4.3-4.4 | Device-mapped data, address bounds, aliases and confined effects | `DataModel.WellFormed`, `AddressOk`, `Confined`, `Written`, `Executes` |
| APP 4.1, 4.5, 7; TCP 4.4.2.2 | An invalid function code gets 01; function support, then data value (03), then data address (02), then actual execution determine replies | `Indication.invalidFunction`, `Transition.invalidFunction`, `Supported`, `FunctionAllowed`, `SyntaxRefusal`, `Transition.unsupported`, `Transition.rejected`, `Transition.addressError`, `Transition.valueError`, `Transition.success`, `Transition.failure`; `Interface.RefusalRefines`, `Interface.IndicationAnswered` |
| APP 5, Annex A | Only assigned public or external user-defined services; no public override; reserved and unassigned codes get 01 | `Supported`, `Capabilities.extension`, `Executes`, `FailureEffect`, `SyntaxRefusal` |
| APP 6.1-6.4 | Read permitted quantities and exact mapped bit/register values | `Request.FieldsValid`, `AddressOk`, `Executes`, `ResponseMatches` |
| APP 6.5-6.6 | Write single coil/register then echo address and value | `Request.Valid`, `Written`, `Executes`, `ResponseMatches` |
| APP 6.7-6.10, 6.13 | Engine limit, not a rule of the documents: the functions marked "(Serial Line only)" are neither served nor sent; a request for one is an unsupported function and gets 01 [APP 7; TCP 4.4.2.2] | `FunctionAllowed`, `Transition.serialOnly`, `Transition.invalid`, `Supported` |
| APP 6.11-6.12 | Bounded multiple writes and echoed start/quantity | `Request.FieldsValid`, `Written`, `Executes`, `ResponseMatches` |
| APP 6.14-6.15 | Reference type 6, sequential file groups, bounded PDUs, matched read groups and complete write echo | `Request.FieldsValid`, `Request.staticAddressOk`, `FileAddressOk`, `Executes`, `ResponseMatches`; byte counts in `Modbus.decodeRequest` and `Modbus.decodeResponse` |
| APP 6.16 | Mask-write formula and mask/address echo | `Executes`, `ResponseMatches` |
| APP 6.17 | Bounded read/write quantities; write before read | `Request.FieldsValid`, `Written`, `Executes`, `ResponseMatches` |
| APP 6.18 | FIFO read nondestructive; at most 31 words or exception 03 | `ValueOk`, `Executes`, `ResponseMatches`, `Transition.valueError` |
| APP 6.19-6.20, Annex B | MEI framing from codec; CiA and private service semantics external | `Modbus.decodeRequest`, `Modbus.decodeResponse`, `Capabilities.extension`, `Executes` |
| APP 6.21 | Mandatory basic objects, supported conformity, whole objects that fit, actual data and access type | `DataModel.WellFormed`, `streamObjects`, `DevIdExecutes`, `ResponseMatches` |
| APP 6.21 | Stream starts at zero; subsequent requests use previous Next Object Id | `StreamSession`, `Transition.startStream`, `Transition.continueStream`, `acceptResponse` |
| APP 6.21 | A page repeats no object of its stream, continues at an object not yet returned, and a complete stream holds the mandatory objects | `StreamSession.after`, `PageOk`, `StreamOk`, `Transition.response`, `Transition.badResponse` |
| APP 6.21 | Unknown stream object restarts; unknown individual object gets 02; final/individual Next Object Id zero | `streamObjects`, `AddressOk`, `DevIdExecutes` |
| APP 4.1, 7; TCP 4.4.2.5 | Exceptions reflect actual service failure; 05 and 06 for programming commands, which only a user-defined function can be; 08 for the file functions; a client reads the codes of the table that a server may give for its request | `Transition.failure`, `Transition.memoryParity`, `Transition.programming`, `GoodResponse`, `Modbus.Request.raises` |
| TCP 3.1.3 | Response echoes transaction and unit identifiers, protocol zero | `responseOutput`, `Slot`, `Modbus.ResponseAdu` |
| TCP 4.1, 4.2.1.2 | Always listen on 502 alongside configured service port | `TransportRequirements.listens`, `TransportRequirements.defaultCorrect` |
| TCP 4.1, 4.2.3 | Optional security mode forbids unauthorized hosts | `TransportRequirements.policy`, `ManagedStep`, `Managed`; `Modbus.ConnectionAuthorized` |
| TCP 4.2.1.1, rule 2 | Accept peer close and retire affected transactions | `Transition.close`, `close`, `Closer`, `ManagedStep` |
| TCP 4.2.1.1, rule 4; 4.4.1.2 | Outstanding identifiers unique on each connection, independent across connections | `FreeTid`, `Matches`, `Transition.submit`, `Transition.retry` |
| TCP 4.2.1.1, rules 5-6 | Separate roles and one transmitted ADU per TCP PDU | `Connection.role`, `Open`, `TcpOutput`, `Interface.OutboundBytes`; `Modbus.SeparateFlows`, `Modbus.OneAduPerSegment` |
| TCP 4.2.1.1 | Handle resource exhaustion, protected priority pool, configured IP slots/per-peer maxima, admission and eviction of the oldest ordinary connection | `TransportRequirements.management`, `TransportRequirements.policy`, `TransportRequirements.policyOk`, `Connection.managed`, `RoomMade`, `ManagedStep`, `Managed`; `Modbus.AcceptConnection`, `Modbus.OpenClientConnection`, `Modbus.ConnectionClose` |
| TCP 4.2.1.1 | Reserve a configured engine connection row before reporting accepted opens | `TransportRequirements.connectionLimit`, `ConnectionRoom`, `Transition.opened`, `Capacity.connections_bounded` |
| TCP 4.2.1.2 | Client remote service port, distinct local ports above 1024, fresh handles; a connection stays open during its communications and the client closes it when they end | `Transition.opened`, `ManagedStep`, `Managed`; `Modbus.ClientConnectionLifetime` |
| TCP 4.3.2 | Socket buffers below driver resources | `TransportRequirements.flowControl` |
| TCP 4.1, 4.3.2; APP 7; TCP 4.4.2.5 | Stop consuming TCP input when output is full; admitted work holds the output place its reply, retry or continuation needs; retain every required reply | `Config.tcpLimit`, `held`, `TcpRoom`, `Interface.ReadRoom`, `Interface.Engine.FeedRoom`, `Interface.Engine.Read`, `Interface.RecvBuffer.Incomplete`, `Interface.Engine.Driver` |
| TCP 4.3.3.1 | Configure address, class-consistent subnet mask and nonzero on-link gateway or local/loopback fallback | `TransportRequirements.localAddress`, `TransportRequirements.subnetMask`, `TransportRequirements.defaultGateway`, `TransportRequirements.ip`; `Modbus.IpConfigurationOk` |
| TCP 4.4.1.1-4.4.1.2 | Destination/context retained; client capacity declared and bounded; reject demands when full | `Pending`, `requestOutput`, `Config.limits`, `Transition.full` |
| TCP 4.4.1.2 | Direct unit FF or zero; valid gateway serial unit | `UnitIdOk`, `Transition.submit` |
| TCP 4.4.1.3 | Unmatched responses discarded on the receiving connection | `Matches`, `Transition.unmatched` |
| TCP 4.4.1.3; APP 4.1 | Matched responses checked for protocol, function and format, the exception code included; normal and exception replies positive; direct unit discarded | `GoodResponse`, `ResponseMatches`, `UnitEchoed`, `Confirms`, `Transition.responseProtocol`, `Transition.response`, `Transition.badResponse`, `Transition.codecResponseError`, `acceptResponse` |
| TCP 4.4.1.4 | Timeout includes transport/device delay; retry timeout exceeds reasonable response time | `Config.reasonableResponseMs`, `Config.retryDelay`, `Transition.sendOk`, `expireOne`, `tick` |
| TCP 4.4.2.1-4.4.2.2 | Declared server capacity; full server answers 06 before service checks; bad protocol and bad MBAP discarded | `Config.limits`, `Transition.busyDecoded`, `Transition.busyRejected`, `Transition.busySerial`, `Transition.busyInvalid`, `Transition.wrongProtocol`, `Transition.unusableDiscard` |
| TCP 4.4.2.3-4.4.2.4 | Backend implements actual application service/data effects | `Invocation`, `Waiting`, `Executes`, `Transition.success`, `Transition.application` |
| TCP 4.4.2.5 | Reply on saved connection with saved unit/TID; context freed when sent | `Slot`, `responseOutput`, `Transition.queueResponse`, `drainTcp` |
| TCP 4.4 diagrams | Every queued service/response progresses when consumers progress | `Run`, `Progress`, `ConsumersFair`, `Conforms` |

## INTERFACE

`Transition` runs one client/server messaging module over several TCP connections.
Inputs are connection establishment/closure, decoded indications and responses,
application demands, backend completions, application data changes, millisecond
ticks, and queue drains. Retry, continuation, response scheduling and parameter
error processing are internal engine steps, represented as explicit inputs;
transaction identifiers are engine choices subject to `FreeTid`, not caller
permission to reuse a pending identifier. Outputs are FIFO queues of TCP ADUs, backend
invocations, and application confirmations. A server slot remains allocated until
its response is handed to TCP management. Different connections have separate
transaction identifier spaces and fixed client/server roles. Server resources and
application data are shared across the module's connections.

The semantic messages are imported from `ModbusProtoSpec`. File subrequests,
identification codes and responses, and unit targets use its full wire types.
The TCP request and response types retain their smaller constructor sets.
`Envelope` is the semantic projection of `Modbus.Adu`:
transaction identifier, protocol identifier, unit identifier, and decoded PDU.
`RequestError` is the TCP-relevant subset of `Modbus.RequestError`.
`ResponseError` abstracts `Modbus.ResponseError`; every codec rejection becomes
a negative confirmation after transaction matching. These are temporary local
message declarations, to be replaced by protocol-spec imports.

The protocol layer owns bytes, MBAP length, stream buffering, PDU size, padding,
function/MEI syntax, byte counts, ASCII encoding, and per-message validity. It
delivers admitted complete ADUs once, in stream order, including already buffered
ADUs without requiring another network arrival [TCP 3.1.2]. When output is full,
the driver stops reading and leaves the unconsumed suffix in TCP. It checks room
again after each ADU, including coalesced input [TCP 4.1, 4.3.2]. Admitted work
holds one output place: a server transaction until its reply is handed to TCP
management, a client transaction until it completes, an idle stream operation
until its next page is requested. New requests therefore cannot take the room
an admitted reply, retry or continuation needs [TCP 4.4.1.1, 4.4.2.5]. Server slot
exhaustion still requires exception 06 [APP 7; TCP 4.4.2.2]; TCP backpressure
delays admission rather than discarding a request or replacing its reply.
A `decoded` request has passed
`decodeRequest`; `Request.Valid` records its semantic domain, not an alternative
wire parser. Rejections retain the actual function and any complete address
operands parsed from the rejected request. They are observations of the codec,
never choices by the engine. A response is decoded against the matched request;
`ResponseMatches` additionally records the semantic correlation used below.
The codec encodes each output using `EncodesRequest`, `EncodesResponse`, and
`ResponseAdu`: protocol zero, echoed transaction and unit on server replies, and
the computed length. Outgoing FC15 requests additionally satisfy
`RequestPaddingZero`; outgoing FC1/FC2 responses have zero padding [APP 6.1,
6.2, 6.11]. No input supplies a verdict about successful execution.

TCP management is a separate lower-layer component, as explicitly permitted by
[TCP 4.2.1.1] explicit connection management. `TransportRequirements` states its
binding obligations. It supplies fresh connection handles, the remote identity,
ordered complete ADUs, send results, and close/error notifications. Handles are
never reused within a run; management assigns monotonically increasing local
handles so the engine retains only a high-water summary after closure
[TCP 4.2.1.1-2]. Each TCP output contains exactly one ADU; management
keeps separate client and server flows, sends on the named connection, and does
not coalesce multiple ADUs into one TCP PDU [TCP 4.2.1.1 rules 4-6]. Receiving
still handles splitting and coalescing by a peer. TCP retransmission, keepalive,
socket configuration and IP configuration belong to that component, not to a
Modbus response timer. Port and connection obligations are not waived by this
boundary. Access control, and under automatic management the two pools and
their eviction rule, are the predicate `Managed`.
The provider reserves an engine row before reporting `.opened`
(`ConnectionRoom`). Its configured `connectionLimit` bounds live rows;
configuration itself has no upper bound. An automatic eviction reports the
victim's close before the replacement open, releasing the old engine row
[TCP 4.2.1.1]. Transport flow control and connection refusal stay with TCP.

The backend supplies real application changes and completion/failure events
[TCP 4.4.2.3-4]. `Executes` binds both local and asynchronous processing to the
same data effects. Layout and overlay are device-specific [APP 4.3-4.4]. A
fixed overlay relation permits effects on aliased items, while `Confined` and
`Written` prevent unrelated changes or false write acknowledgements. External
device changes occur only through the explicit `application` input. A failed
execution can have partial effects, but only on its write targets and aliases;
the standards promise no rollback. Invalid requests never execute.

The Lean form of this section is `Spec.Interface` at the end of the file,
ending with `EngineObligations`, what an engine implementation proves.
The delivery of complete ADUs above is `Engine.Read` there.

## Scope and choices

All public TCP functions defined in [APP] are covered: 1-6, 15, 16, 20-24,
and 43/14. Serial-only 7, 8, 11, 12, 17 have no TCP service [APP 6.7-6.10,
6.13]; an `other` request for them gets 01. Serial framing/CRC, broadcast
execution on a serial bus, and gateway forwarding are jobs of other endpoints.
A client can address a gateway and receives the exception codes a server may
give its request, a gateway's 0A/0B among them (`GoodResponse`); this direct
server never fabricates gateway exceptions. CiA semantics of
43/13 and private function semantics are defined outside these documents
[APP 5, 6.19-6.20, Annex B]; their execution is an explicit application-supplied
relation confined to those constructors. Their standard Modbus transaction,
correlation, routing, and exception behavior remains covered here.

No fixed response time or server application deadline exists [TCP 4.4.1.4].
Only successful client sends start a response timer. A configured retry count
can be zero; a retry can retain or change the transaction identifier, provided
it remains unique on that connection. Time advances only by `tick delta`.
Exception responses, including busy, are positive confirmations; deciding
whether to send another demand belongs to the application [TCP 4.4.2.5].
There is no replay cache: receiving a repeated request is another transaction,
so retrying a write need not provide exactly-once execution.

Data/address error precedence follows the per-function diagrams, as the
protocol's `Modbus.RaisesFor` and `Modbus.RequestStep` do: a value, quantity,
byte count or length error is 03 before any address check, a static address
error is 02 [APP figures 11-16, 21-22, 24-27]. Function support and resource
checks precede service processing. An invalid function code (0 or 128-255)
and a reserved or unassigned one get 01 [APP 4.1, 5; TCP 4.4.2.2]. Every PDU
of a well-formed ADU is answered (`Interface.IndicationAnswered`). Only a
frame the stream reader refused is `unusable`, and it is discarded
[TCP figure 16]. Nothing turns a malformed frame into a successful request.
This engine's client offers none of the "(Serial Line only)" functions, also
not to a gateway target: an engine limit, which no sentence of the documents
forbids.

Device identification objects have a configured order, since [APP 6.21] does
not prescribe increasing identifiers. Segments are nonempty prefixes containing
whole objects; all remaining objects are returned if they fit. When they do not
fit, any nonempty fitting prefix is allowed, not only a maximal packing.
Unknown starting objects restart the stream; individual access to an unknown
object gets 02. Stream-only devices reject individual access with 03 (the
document does not separately define that case). `StreamSession` enforces the
client's first-object-zero and continuation rules across transactions; ordinary
`submit` cannot bypass it with a stream request.

Each definition below cites the section imposing its behavior. Progress is a
run obligation at the end, not a claimed theorem obtained by inventing a timer.
-/

namespace Spec

open scoped Modbus

/-! ## Semantic protocol boundary [APP 4, 6; TCP 3.1.3] -/

/-! ## Application data and execution [APP 4.3-4.4, 6] -/

/-- TCP-relevant projection of protocol `Modbus.DataModel`. `objectOrder`
is a device choice, not an imposed increasing order [APP 6.21]. -/
structure DataModel where
  discreteInputs : Nat → Option Bool
  coils : Nat → Option Bool
  inputRegisters : Nat → Option Nat
  holdingRegisters : Nat → Option Nat
  fileRecords : Nat → Nat → Option Nat
  fifoQueues : Nat → Option (List Nat)
  deviceObjects : Nat → Option Bytes
  level : Nat
  individual : Bool
  objectOrder : List Nat

abbrev objectCategory := Modbus.objCategory

/-- Shared model invariants [APP 4.3-4.4, 6.14-6.15, 6.18, 6.21].
FIFO queues may contain more than 31 words: reading one must return 03.
Identification invariants apply when that interface is implemented. -/
def DataModel.WellFormed (m : DataModel) (identification : Bool) : Prop :=
  (∀ a v, m.inputRegisters a = some v → a < 65536 ∧ v < 65536) ∧
  (∀ a v, m.holdingRegisters a = some v → a < 65536 ∧ v < 65536) ∧
  (∀ a, (m.coils a).isSome → a < 65536) ∧
  (∀ a, (m.discreteInputs a).isSome → a < 65536) ∧
  (∀ f a v, m.fileRecords f a = some v → 1 ≤ f ∧ f < 65536 ∧ a < 10000 ∧ v < 65536) ∧
  (∀ a vs, m.fifoQueues a = some vs → a < 65536 ∧ ∀ v ∈ vs, v < 65536) ∧
  (identification = true →
    1 ≤ m.level ∧ m.level ≤ 3 ∧ m.objectOrder.Nodup ∧ m.objectOrder.head? = some 0 ∧
    (∀ i, i ≤ 2 → (m.deviceObjects i).isSome) ∧
    (∀ i, i ∈ m.objectOrder ↔ (m.deviceObjects i).isSome) ∧
    ∀ i v, m.deviceObjects i = some v →
      i < 256 ∧ (i ≤ 6 ∨ 128 ≤ i) ∧ objectCategory i ≤ m.level ∧
      9 + v.length ≤ 253 ∧ (i ≤ 6 → ∀ b ∈ v, b.val < 128))

/-- Protocol `Modbus.Item`, extended with file cells and FIFO queues for
confinement of application data effects [APP 4.3, 6.14-6.18]. -/
inductive Item where
  | coil (a : Nat) | discreteInput (a : Nat)
  | inputRegister (a : Nat) | holdingRegister (a : Nat)
  | file (f a : Nat) | fifo (a : Nat)
  deriving DecidableEq

/-- Items directly written by a request [APP 6.5-6.6, 6.11-6.12,
6.15-6.17]. Read FIFO never clears a queue. -/
def Request.targets : Request → Item → Prop
  | .writeSingleCoil a _, .coil b => a = b
  | .writeMultipleCoils a vs, .coil b => a ≤ b ∧ b < a + vs.length
  | .writeSingleRegister a _, .holdingRegister b => a = b
  | .writeMultipleRegisters a vs, .holdingRegister b => a ≤ b ∧ b < a + vs.length
  | .maskWriteRegister a _ _, .holdingRegister b => a = b
  | .readWriteMultipleRegisters _ _ a vs, .holdingRegister b => a ≤ b ∧ b < a + vs.length
  | .writeFileRecord subs, .file f a =>
      ∃ sb ∈ subs, sb.fileNumber = f ∧ sb.recordNumber ≤ a ∧ a < sb.recordNumber + sb.data.length
  | _, _ => False

/-- Values of an item, encoded only for comparing model projections, not
for transmission [APP 4.3]. -/
def DataModel.item (m : DataModel) : Item → Option (List Nat)
  | .coil a => (m.coils a).map (fun b => [if b then 1 else 0])
  | .discreteInput a => (m.discreteInputs a).map (fun b => [if b then 1 else 0])
  | .inputRegister a => (m.inputRegisters a).map (fun v => [v])
  | .holdingRegister a => (m.holdingRegisters a).map (fun v => [v])
  | .file f a => (m.fileRecords f a).map (fun v => [v])
  | .fifo a => m.fifoQueues a

/-- Device capabilities, fixed for this module [APP 5, 6, 7; TCP 4.4.2.1].
`extension` supplies only behavior defined outside the two cited sources;
it cannot override a public service or its address/value checks. -/
structure Capabilities where
  supportsFunction : Nat → Bool
  supportsCanopen : Bool
  supportsIdentification : Bool
  overlay : Item → Item → Prop
  extension : DataModel → Request → DataModel → NormalResponse → Prop
  /-- Device-defined programming commands [APP 7, codes 05 and 06]. Only a
  user-defined function can be one: no Error row of [APP 6] lists 05
  (`Modbus.Request.raises`). -/
  programming : Request → Bool

/-- Actual support, including the fixed serial-only exclusions [APP 6.7-6.10,
6.13, 6.19-6.21; TCP 4.4.2.2]. -/
def Supported (c : Capabilities) (q : Request) : Prop :=
  c.supportsFunction q.functionCode = true ∧
  match q with
  | .canopenGeneralReference _ => c.supportsCanopen = true
  | .readDeviceIdentification .. => c.supportsIdentification = true
  | .other f _ => f ∉ [7, 8, 11, 12, 17]
  | _ => True

/-- A write changes only targets and device-defined aliases, and never
changes the identification/mapping configuration as a side effect [APP 4.3].
The overlay is fixed for a run; reads have no targets. -/
def Confined (c : Capabilities) (q : Request) (m m' : DataModel) : Prop :=
  (∀ i, (¬∃ j, q.targets j ∧ (j = i ∨ c.overlay j i)) → m'.item i = m.item i) ∧
  m'.deviceObjects = m.deviceObjects ∧ m'.level = m.level ∧
  m'.individual = m.individual ∧ m'.objectOrder = m.objectOrder ∧
  (∀ i, (m'.item i).isSome = (m.item i).isSome)

abbrev readRange := @Modbus.readRange

/-- Address and span checks include both the final address and holes
[APP 4.4, 7 code 02, figures 11-16, 21-22, 26-27]. -/
def RangeExists {α : Type} (table : Nat → Option α) (a n : Nat) : Prop :=
  a < 65536 ∧ a + n ≤ 65536 ∧ ∀ i, i < n → (table (a + i)).isSome

/-- File reference checks, including reference type 6 [APP 6.14-6.15,
figures 24-25]. File numbers above 10 are valid. -/
def FileAddressOk (m : DataModel) (ref : Byte) (f a n : Nat) : Prop :=
  ref = 6 ∧ 1 ≤ f ∧ f < 65536 ∧ a < 10000 ∧ a + n ≤ 10000 ∧
  ∀ i, i < n → (m.fileRecords f (a + i)).isSome

/-- Request address checks depend on the current application model
[APP 4.5, 6.1-6.6, 6.11-6.12, 6.14-6.18, 6.21]. Unknown stream object
identifiers restart; only individual object access requires existence. -/
def AddressOk (m : DataModel) : Request → Prop
  | .readCoils a n => RangeExists m.coils a n
  | .readDiscreteInputs a n => RangeExists m.discreteInputs a n
  | .readHoldingRegisters a n => RangeExists m.holdingRegisters a n
  | .readInputRegisters a n => RangeExists m.inputRegisters a n
  | .writeSingleCoil a _ => RangeExists m.coils a 1
  | .writeSingleRegister a _ | .maskWriteRegister a _ _ => RangeExists m.holdingRegisters a 1
  | .writeMultipleCoils a vs => RangeExists m.coils a vs.length
  | .writeMultipleRegisters a vs => RangeExists m.holdingRegisters a vs.length
  | .readWriteMultipleRegisters a n w vs =>
      RangeExists m.holdingRegisters a n ∧ RangeExists m.holdingRegisters w vs.length
  | .readFileRecord subs =>
      ∀ sb ∈ subs, FileAddressOk m sb.refType sb.fileNumber sb.recordNumber sb.recordLength
  | .writeFileRecord subs =>
      ∀ sb ∈ subs, FileAddressOk m sb.refType sb.fileNumber sb.recordNumber sb.data.length
  | .readFifoQueue a => a < 65536 ∧ (m.fifoQueues a).isSome
  | .readDeviceIdentification .specific o => (m.deviceObjects o).isSome
  | _ => True

/-- The stateful value checks [APP 6.18, 6.21]. Stored application values
are never rejected merely for being unexpected by the application [APP 7, 03]. -/
def ValueOk (m : DataModel) : Request → Prop
  | .readFifoQueue a => ∀ vs, m.fifoQueues a = some vs → vs.length ≤ 31
  | .readDeviceIdentification .specific _ => m.individual = true
  | _ => True

abbrev Written := @Modbus.Written

abbrev devIdSize := Modbus.devIdResponseSize

/-- The selected device stream, respecting the configured object order and
the actual conformity level [APP 6.21]. -/
def streamObjects (m : DataModel) (code : ReadDevIdCode) (oid : Nat) : List (Nat × Bytes) :=
  let all := m.objectOrder.filterMap fun i =>
    if objectCategory i ≤ min code.level m.level then (m.deviceObjects i).map (i, ·) else none
  if all.any (fun o => o.1 == oid) then all.dropWhile (fun o => o.1 != oid) else all

/-- Exact normal device identification behavior [APP 6.21]. Segmentation
never splits objects and must exhaust a stream when the remainder fits. -/
def DevIdExecutes (m : DataModel) (code : ReadDevIdCode) (oid : Nat) (r : DevIdResponse) : Prop :=
  let conformity := m.level + if m.individual then 128 else 0
  if code = .specific then
    ∃ v, m.deviceObjects oid = some v ∧
      r = ⟨code, conformity, false, 0, [(oid, v)]⟩
  else
    let all := streamObjects m code oid
    ∃ k, 1 ≤ k ∧ k ≤ all.length ∧ devIdSize (all.take k) ≤ 253 ∧
      (devIdSize all ≤ 253 → k = all.length) ∧
      r = ⟨code, conformity, decide (k < all.length),
        if k < all.length then ((all[k]?).map Prod.fst).getD 0 else 0, all.take k⟩

/-- Effects and returned values of every public TCP function [APP 6.1-6.6,
6.11-6.12, 6.14-6.18, 6.21]. Successful completion updates shared model
state before the response is queued. Concurrent services observe an execution
order, not snapshots taken when requests arrived [TCP 4.4.2.3-4]. -/
def Executes (c : Capabilities) (m : DataModel) (q : Request)
    (m' : DataModel) (r : NormalResponse) : Prop :=
  (match q with
    | .canopenGeneralReference _ | .other _ _ => True
    | _ => Confined c q m m') ∧
  match q with
  | .readCoils a n => ∃ vs, readRange m.coils a n = some vs ∧ r = .readCoils vs
  | .readDiscreteInputs a n => ∃ vs, readRange m.discreteInputs a n = some vs ∧ r = .readDiscreteInputs vs
  | .readHoldingRegisters a n => ∃ vs, readRange m.holdingRegisters a n = some vs ∧ r = .readHoldingRegisters vs
  | .readInputRegisters a n => ∃ vs, readRange m.inputRegisters a n = some vs ∧ r = .readInputRegisters vs
  | .writeSingleCoil a b => m'.coils a = some b ∧ r = .writeSingleCoil a b
  | .writeSingleRegister a v => m'.holdingRegisters a = some v ∧ r = .writeSingleRegister a v
  | .writeMultipleCoils a vs => Written m'.coils a vs ∧ r = .writeMultipleCoils a vs.length
  | .writeMultipleRegisters a vs => Written m'.holdingRegisters a vs ∧ r = .writeMultipleRegisters a vs.length
  | .maskWriteRegister a n o =>
      (∃ v, m.holdingRegisters a = some v ∧
        m'.holdingRegisters a = some ((v &&& n) ||| (o &&& (65535 - n)))) ∧
      r = .maskWriteRegister a n o
  | .readWriteMultipleRegisters a n w vs =>
      Written m'.holdingRegisters w vs ∧
      ∃ out, readRange m'.holdingRegisters a n = some out ∧ r = .readWriteMultipleRegisters out
  | .readFileRecord subs =>
      ∃ groups, subs.mapM (fun sb => readRange (m.fileRecords sb.fileNumber)
          sb.recordNumber sb.recordLength) = some groups ∧ r = .readFileRecord groups
  | .writeFileRecord subs =>
      (∀ sb ∈ subs, ∀ i, i < sb.data.length →
        ∃ source ∈ subs, ∃ j, j < source.data.length ∧ source.fileNumber = sb.fileNumber ∧
          source.recordNumber + j = sb.recordNumber + i ∧
          m'.fileRecords sb.fileNumber (sb.recordNumber + i) = source.data[j]?) ∧
      r = .writeFileRecord subs
  | .readFifoQueue a => ∃ vs, m.fifoQueues a = some vs ∧ r = .readFifoQueue vs
  | .readDeviceIdentification code oid =>
      ∃ dr, DevIdExecutes m code oid dr ∧ r = .readDeviceIdentification dr
  /- An externally defined reply is still a Modbus PDU of at most 253 bytes:
  after the function code (and MEI type 13) at most 251 or 252 data bytes
  [APP 4.1, 6.19]. A longer reply has no encoding for any request
  (`Modbus.RoundTrip.other_253`). -/
  | .canopenGeneralReference _ =>
      c.extension m q m' r ∧ ∃ d, r = .canopenGeneralReference d ∧ d.length ≤ 251
  | .other fc _ => c.extension m q m' r ∧ ∃ d, r = .other fc d ∧ d.length ≤ 252

/-! ## Codec rejections and response correlation [APP 7; TCP 4.4.1.3] -/

/-- TCP subset of protocol `Modbus.RequestError`. Byte/length errors have
already been detected by the codec [APP 4.1, 6, 7]. -/
inductive RequestError where
  | unassignedFunctionCode | reservedFunctionCode | addressOutOfRange
  | lengthMismatch | quantityOutOfRange | byteCountMismatch | byteCountOutOfRange
  | illegalCoilValue | reservedMeiType | illegalReadDevIdCode | devIdLengthMismatch
  | responseTooLong
  deriving DecidableEq

/-- Complete operands recovered by the codec before a syntax/value error.
No validity Boolean can be supplied instead of the operands [APP 4.5]. -/
inductive AddressProbe where
  | coils (a n : Nat) | discreteInputs (a n : Nat)
  | holdingRegisters (a n : Nat) | inputRegisters (a n : Nat)
  | file (ref : Byte) (f a n : Nat)
  | individualObject (oid : Nat)
  deriving DecidableEq

/-- Evaluate an address probe against the actual model [APP 4.5, 6, 7]. -/
def ProbeOk (m : DataModel) : AddressProbe → Prop
  | .coils a n => RangeExists m.coils a n
  | .discreteInputs a n => RangeExists m.discreteInputs a n
  | .holdingRegisters a n => RangeExists m.holdingRegisters a n
  | .inputRegisters a n => RangeExists m.inputRegisters a n
  | .file ref f a n => FileAddressOk m ref f a n
  | .individualObject oid => (m.deviceObjects oid).isSome

/-- The classes of indication supplied by the codec [APP 4.1, 7;
TCP 4.4.2.2]. Every PDU of a well-formed ADU is answerable. `unusable` is
only the header of a frame the stream reader refused [TCP figure 16], or a
PDU of no ADU (empty, or over 253 bytes). -/
inductive Indication where
  | decoded (q : Request)
  | rejected (fc : Fin 128) (reason : RequestError) (probes : List AddressProbe)
  /-- Projection of the protocol's serial-only request constructors
  [APP 6.7-6.10, 6.13]. No serial service is executed on TCP. -/
  | serialOnly (fc : Nat)
  /-- A function byte no request carries: 0 or 128-255 [APP 4.1]. "The
  function code is first controlled : in case of invalidity a MODBUS
  exception response is built (Exception code 1 : Invalid function)"
  [TCP 4.4.2.2]. -/
  | invalidFunction (fcb : Byte)
  | unusable

/-- Mandatory syntax refusal unless the function is unsupported, which is
checked first [APP 4.5; TCP 4.4.2.2]. The per-function diagrams check the
data value (03) before the data address (02) [APP figures 11-16, 21-22,
24-27], as `Modbus.RaisesFor` does, so a value, quantity, byte count or
length error is 03 whatever its address operand. A static address error is
02. No diagram names the exception for a Read File Record whose expected
response is too long [APP 6.14]: `Modbus.RaisesFor` allows 02 and 03, and
this engine sends 02 only when a parsed operand fails on the device. -/
def SyntaxRefusal (m : DataModel) (reason : RequestError)
    (probes : List AddressProbe) (code : Byte) : Prop :=
  match reason with
  | .reservedMeiType | .unassignedFunctionCode | .reservedFunctionCode => code = 1
  | .addressOutOfRange => code = 2 ∧ ∃ p ∈ probes, ¬ProbeOk m p
  | .responseTooLong => code = 3 ∨ (code = 2 ∧ ∃ p ∈ probes, ¬ProbeOk m p)
  | _ => code = 3

/-- A rejected response, corresponding to any `Modbus.ResponseError`.
The codec distinguishes the detailed causes; all terminate the matched
transaction with a negative confirmation [TCP 4.4.1.3]. -/
inductive ResponseError where
  | unexpectedFunctionCode | incorrectFormat
  deriving DecidableEq

/-- Category of error exposed to the application [TCP 4.4.1.1-4]. -/
inductive Failure where
  | noTransaction | invalidRequest | connectionClosed | sendFailed | timeout | badProtocolId
  | unexpectedFunctionCode | incorrectFormat
  deriving DecidableEq

/-- Correlation of normal semantic replies. Wire validity, including
identification object format and padding, is the codec's responsibility
[APP 6; TCP 4.4.1.3]. -/
def ResponseMatches : Request → NormalResponse → Prop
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
  | .readFileRecord subs, .readFileRecord groups =>
      groups.length = subs.length ∧
      (subs.zip groups).all (fun p => p.2.length == p.1.recordLength) = true ∧
      ∀ g ∈ groups, ∀ v ∈ g, v < 65536
  | .writeFileRecord subs, .writeFileRecord subs' => subs = subs'
  | .readFifoQueue _, .readFifoQueue vs => vs.length ≤ 31 ∧ ∀ v ∈ vs, v < 65536
  | .readDeviceIdentification code oid, .readDeviceIdentification dr =>
      dr.code = code ∧ (code = .specific →
        dr.moreFollows = false ∧ dr.nextObjectId = 0 ∧ ∃ v, dr.objects = [(oid, v)])
  | .canopenGeneralReference _, .canopenGeneralReference _ => True
  | .other f _, .other f' _ => f = f'
  | _, _ => False

/-! ## Lower-layer obligations [TCP 4.1-4.3] -/

/-- Connection roles cannot be mixed on one TCP flow [TCP 4.2.1.1 rule 5]. -/
inductive Role where
  | client | server
  deriving DecidableEq

/-- A lower-layer connection handle is the routing identity [TCP 4.4.2.2].
Remote is an opaque IP endpoint name assigned by TCP management. -/
structure Connection where
  id : Nat
  remote : Nat
  localPort : Fin 65536
  remotePort : Fin 65536
  role : Role
  isOpen : Bool

/-- Who manages the TCP connections: the TCP connection management module,
with its two pools, or the user application [TCP 4.2.1.1]. -/
inductive ConnectionManagement where
  | automatic | explicit
  deriving DecidableEq

/-- Binding contract for the separate TCP/IP management component.
Socket flags and IP fields are requirements, not tunable engine bypasses.
Its behavior on connection requests and closes is `Managed`
[TCP 4.1, 4.2.1, 4.2.3, 4.3.2-3]. -/
structure TransportRequirements where
  /-- Configured provider capacity for live connection rows. The provider
  reserves one row before reporting an open; an eviction reports the old
  close first. This is connection admission, not a Modbus exception or a
  cap on trusted configuration [TCP 4.2.1.1]. -/
  connectionLimit : Nat
  connectionPositive : 0 < connectionLimit
  listeningPorts : List Nat
  servicePort : Nat
  listens : 502 ∈ listeningPorts ∧ servicePort ∈ listeningPorts
  portRange : 1 ≤ servicePort ∧ servicePort < 65536
  /-- Every listening port is a TCP port (`Modbus.ListeningPortsOk`). -/
  portsInRange : ∀ p ∈ listeningPorts, 1 ≤ p ∧ p < 65536
  /-- Parameterizable service port, default 502 [TCP 4.1]. -/
  defaultPort : Nat := 502
  defaultCorrect : defaultPort = 502
  /-- "Without explicit user requirement, it is recommended to implement
  the automatic TCP connection management" [TCP 4.2.1.1 rule 1]. -/
  management : ConnectionManagement
  /-- Access control (security mode and its address list), the marked
  devices of the priority pool with their slots and per-device maxima, and
  the pool sizes [TCP 4.2.1.1, 4.2.3]. Under explicit management only its
  access control applies. -/
  policy : Modbus.ConnectionPolicy
  policyOk : policy.WellFormed
  /-- An engine choice: the three socket options [TCP 4.3.2] recommends
  (TCP-NODELAY, SO-REUSEADDR, KEEPALIVE) are required of the transport. -/
  noDelay : Bool
  reuseAddress : Bool
  keepalive : Bool
  options : noDelay = true ∧ reuseAddress = true ∧ keepalive = true
  receiveBuffer : Nat
  sendBuffer : Nat
  driverResources : Nat
  flowControl : receiveBuffer < driverResources ∧ sendBuffer < driverResources
  /-- IP configuration [TCP 4.3.3.1]: IPv4 addresses as integers. "The
  Subnet Mask has to be consistent with the IP address class"; the default
  gateway "has to be on the same subnet", "The value 0.0.0.0 is forbidden",
  and with no gateway it is 127.0.0.1 or the local address
  (`Modbus.IpConfigurationOk`). -/
  localAddress : Fin 4294967296
  subnetMask : Fin 4294967296
  defaultGateway : Fin 4294967296
  ip : Modbus.IpConfigurationOk (UInt32.ofNat localAddress.val) (UInt32.ofNat subnetMask.val)
    (UInt32.ofNat defaultGateway.val)
  /- The connection rules of [TCP 4.2.1.1-2, 4.2.3] (access control, the
  two pools, eviction, the closes a device may make, the client's duty to
  close) are `Managed` below. The recommendations of [TCP 4.2.1.1] rules
  1-3 are `Modbus.AutomaticManagementByDefault`,
  `Modbus.ClientConnectionLifetime` and `Modbus.ClientConnectionsMinimal`.
  This component also enables TCP's loss-recovery algorithms, adapts
  establishment and keepalive timing to the deployment [TCP 4.3.2], and
  reports TCP errors (keepalive and retransmission failures included) as a
  `close`; it never turns a TCP retransmission into a new Modbus request. -/

/-- The listening ports as the protocol states them [TCP 4.1]. -/
theorem TransportRequirements.listeningPortsOk (t : TransportRequirements) :
    Modbus.ListeningPortsOk t.servicePort t.listeningPorts :=
  ⟨t.listens.2, t.listens.1, t.portsInRange⟩

/-! ## State, timers and output queues [TCP 4.4] -/

/-- Module resource limits and client timing policy [TCP 4.4.1.2, 4.4.1.4,
4.4.2.1]. The expected maximum response includes transport and device time;
a retry timeout must be larger. Neither document sets a numeric timeout. -/
structure Config where
  clientLimit : Nat
  serverLimit : Nat
  limits : 1 ≤ clientLimit ∧ clientLimit ≤ 16 ∧ 1 ≤ serverLimit ∧ serverLimit ≤ 16
  /-- Engine output capacity, shared by the places admitted work holds
  (`held`); TCP flow control stalls reads rather than refusing an entitled
  reply [TCP 4.1, 4.3.2; APP 7]. -/
  tcpLimit : Nat
  tcpPositive : 0 < tcpLimit
  timeoutMs : Nat
  reasonableResponseMs : Nat
  timeoutPositive : 0 < timeoutMs
  retries : Nat
  retryDelay : 0 < retries → reasonableResponseMs < timeoutMs
  caps : Capabilities
  transport : TransportRequirements

/-- A timer is started only after TCP management reports Send OK
[TCP 4.4.1.1 figure 11]. -/
inductive ClientPhase where
  | queued | sending | awaiting (deadline : Nat) | retryReady
  deriving DecidableEq

/-- A pending request, extending protocol `Modbus.Txn` with its connection,
application context, send generation and response timer [TCP 4.4.1.2].
`stream` identifies the multi-transaction identification operation. -/
structure Pending where
  key : Nat
  demand : Nat
  connection : Nat
  tid : Fin 65536
  unit : Byte
  target : UnitTarget
  req : Request
  phase : ClientPhase
  attempt : Nat
  retriesLeft : Nat
  everSent : Bool
  stream : Option Nat

/-- The stream operation is engine state, not an unenforced application
side condition [APP 6.21]. Only one page is outstanding per operation. -/
structure StreamSession where
  key : Nat
  demand : Nat
  connection : Nat
  unit : Byte
  target : UnitTarget
  code : ReadDevIdCode
  nextObject : Nat
  objects : List (Nat × Bytes)
  pending : Bool

/-- An executing service or a response awaiting transport [TCP 4.4.2.1-5]. -/
inductive SlotPhase where
  | executing (q : Request)
  | ready (r : Response)

/-- Server-local keys are distinct from peer transaction identifiers.
Repeated peer identifiers are not grounds to replay/drop requests
[TCP 4.4.2.2]. -/
structure Slot where
  key : Nat
  connection : Nat
  tid : Fin 65536
  unit : Byte
  phase : SlotPhase

/-- One queued ADU. Response slot `none` is an unallocated busy reply.
Request attempt numbers prevent late send results from affecting retries
[TCP 4.4.1.1, 4.4.2.2-5]. -/
inductive TcpOutput where
  | request (key attempt connection remote : Nat) (adu : Envelope Request)
  | response (slot : Option Nat) (connection : Nat) (adu : Envelope Response)

/-- Queue filtering on completion/closure [TCP 4.4.1.3, 4.2.1.1]. -/
def TcpOutput.connection : TcpOutput → Nat
  | .request _ _ c _ _ | .response _ c _ => c

/-- Requests awaiting transport for one demand [TCP 4.4.1.1]. -/
def TcpOutput.forRequest (key : Nat) : TcpOutput → Bool
  | .request k _ _ _ _ => k == key
  | _ => false

/-- Protocol confirmation semantics: exceptions are positive, not local
failures [TCP 4.4.1.3]. A stream page is delivered as a normal confirmation;
its key is the application's original demand, and finality is explicit. -/
inductive Confirmation where
  /-- Direct-server unit identifiers are discarded. For gateway responses,
  retain the actual downstream source for the application [TCP 4.4.1.3]. -/
  | positive (demand : Nat) (sourceUnit : Option Byte) (response : Response)
  | negative (demand : Nat) (reason : Failure)
  | streamComplete (demand : Nat) (objects : List (Nat × Bytes))
  deriving DecidableEq

/-- Backend invocation retains a server-local correlation key and full
request. It never uses a peer transaction identifier as its local key
[TCP 4.4.2.3-4]. -/
structure Invocation where
  key : Nat
  connection : Nat
  req : Request

/-- Shared clock, transactions, data and FIFO output queues [TCP 4.4]. -/
structure State where
  now : Nat
  nextKey : Nat
  /-- Fresh local handles use a high-water summary instead of closed records
  [TCP 4.2.1.1-2]. Handles are assigned by TCP management, not the peer. -/
  nextConnection : Nat
  connections : List Connection
  pending : List Pending
  streams : List StreamSession
  slots : List Slot
  data : DataModel
  wrongStateFor : Nat → Bool
  tcp : List TcpOutput
  backend : List Invocation
  confirmations : List Confirmation

/-- Fresh module state; connection establishment is an input [TCP 4.2.1]. -/
def initial (data : DataModel) : State :=
  ⟨0, 0, 0, [], [], [], [], data, fun _ => false, [], [], []⟩

/-- A queued output that holds a place of its own: a busy reply, which has
no transaction to hold one for it [TCP 4.4.2.2]. Requests and slot replies
use the place their transaction holds. -/
def TcpOutput.unheld : TcpOutput → Bool
  | .response none _ _ => true
  | _ => false

/-- Places in the output queue that admitted work holds. A server transaction
holds one from allocation until its reply is handed to TCP management
[TCP 4.4.2.2, 4.4.2.5]. A client transaction holds one for its request and any
retry until it completes [TCP 4.4.1.1-2]. An idle stream operation holds one
for its next page [APP 6.21]. A queued busy reply holds its own. In every
reachable state the queued ADUs fit in these places. -/
def held (s : State) : Nat :=
  (s.tcp.filter TcpOutput.unheld).length + s.slots.length + s.pending.length +
    (s.streams.filter (fun st => !st.pending)).length

/-- Admission of new work: a place is free beyond those already held. This is
engine admission through TCP flow control [TCP 4.1, 4.3.2], not a Modbus
exception or permission to drop an accepted request [APP 7; TCP 4.4.2.2].
Because admitted work holds its place, new input never takes the room a
ready reply, a retry or a stream continuation needs [TCP 4.4.1.1, 4.4.2.5]. -/
def TcpRoom (c : Config) (s : State) : Prop := held s < c.tcpLimit

/-- Role and liveness of an actual registered connection [TCP 4.2.1.1]. -/
def Open (s : State) (conn : Nat) (role : Role) : Prop :=
  ∃ c ∈ s.connections, c.id = conn ∧ c.role = role ∧ c.isOpen = true

/-- A client transaction identifier is unique on its TCP connection,
including queued sends and retry preparation [TCP 4.4.1.2]. -/
def FreeTid (s : State) (conn : Nat) (tid : Fin 65536) (except : Option Nat := none) : Prop :=
  ∀ p ∈ s.pending, p.connection = conn → some p.key ≠ except → p.tid ≠ tid

/-- Requests for stream access cannot bypass stream state [APP 6.21]. -/
def Request.isStream : Request → Bool
  | .readDeviceIdentification .specific _ => false
  | .readDeviceIdentification _ _ => true
  | _ => false

/-- Pass the destination IP endpoint as well as the ADU to TCP management
[TCP 4.4.1.2]. `Open` and fresh connection handles make this lookup total
on every reachable send. -/
def requestOutput (s : State) (p : Pending) : TcpOutput :=
  let remote := ((s.connections.find? (fun x => x.id == p.connection)).map Connection.remote).getD 0
  .request p.key p.attempt p.connection remote ⟨p.tid, 0, p.unit, p.req⟩

/-- Instantiation of a client transaction [TCP 4.4.1.2 figure 12]. -/
def submit (c : Config) (s : State) (d conn : Nat) (tid : Fin 65536)
    (unit : Byte) (target : UnitTarget) (q : Request) (stream : Option Nat) : State :=
  let p : Pending := ⟨s.nextKey, d, conn, tid, unit, target, q, .queued, 0, c.retries, false, stream⟩
  { s with nextKey := s.nextKey + 1, pending := s.pending ++ [p], tcp := s.tcp ++ [requestOutput s p] }

/-- Build a reply from the memorized request context, never from backend
supplied MBAP metadata [TCP 4.4.2.5]. -/
def responseOutput (key : Option Nat) (conn : Nat) (tid : Fin 65536)
    (unit : Byte) (r : Response) : TcpOutput :=
  .response key conn ⟨tid, 0, unit, r⟩

/-- Allocate a refused transaction until its reply is handed to TCP
management [TCP 4.4.2.2, 4.4.2.5]. -/
def refuse (s : State) (conn : Nat) (tid : Fin 65536) (unit : Byte)
    (fc : Nat) (code : Byte) : State :=
  let r := Response.exception (fc + 128) code
  { s with
    nextKey := s.nextKey + 1
    slots := s.slots ++ [⟨s.nextKey, conn, tid, unit, .ready r⟩] }

/-- Complete a service, commit its actual data effects, and make its reply ready
[TCP 4.4.2.3-5]. The slot remains held until `drainTcp`. -/
def finish (s : State) (slot : Slot) (m : DataModel) (r : Response) : State :=
  { s with
    data := m
    slots := s.slots.map (fun x => if x.key = slot.key then { x with phase := .ready r } else x)
    backend := s.backend.filter (fun i => i.key != slot.key) }

/-- All complete server replies use their original connection [TCP 4.4.2.5].
No read or success result can manufacture a new transaction context. -/
def Waiting (s : State) (slot : Slot) (q : Request) : Prop :=
  slot ∈ s.slots ∧ slot.phase = .executing q ∧ Open s slot.connection .server

/-- Pending lookup uses connection AND transaction, and only requests that
have actually been handed to TCP management [TCP 4.4.1.3]. -/
def Matches (p : Pending) (conn : Nat) (tid : Fin 65536) : Prop :=
  p.connection = conn ∧ p.tid = tid ∧ p.everSent = true

/-- Completion removes unsent retries as well as the pending transaction
[TCP 4.4.1.3]. Timer/send results for old generations then have no effect. -/
def retire (s : State) (p : Pending) : State :=
  { s with pending := s.pending.filter (fun x => x.key != p.key),     tcp := s.tcp.filter (fun x => !x.forRequest p.key) }

/-- Objects a stream operation holds after a page. A page that begins at
object zero is the server starting again from the beginning, so it starts
a new accumulation [APP 6.21; `Modbus.Client.deviceIdReceived`]. -/
def StreamSession.after (st : StreamSession) (dr : DevIdResponse) : List (Nat × Bytes) :=
  (if dr.objects.head?.map Prod.fst = some 0 then [] else st.objects) ++ dr.objects

/-- Advance/finish an identification operation only from a positive normal
page. All exception bytes reach the application unchanged [APP 6.21;
TCP 4.4.1.3]. No automatic retry of exception 06 occurs. -/
def acceptResponse (s : State) (p : Pending) (unit : Byte) (r : Response) : State :=
  let base := retire s p
  let sourceUnit := match p.target with | .direct => none | .gateway _ => some unit
  let base := { base with confirmations := base.confirmations ++ [.positive p.demand sourceUnit r] }
  match p.stream, r with
  | some key, .normal (.readDeviceIdentification dr) =>
      match s.streams.find? (fun x => x.key == key) with
      | none => base
      | some st =>
          let objects := st.after dr
          if dr.moreFollows then
            { base with
              streams := base.streams.map (fun x => if x.key = key then
                { x with pending := false, nextObject := dr.nextObjectId, objects := objects } else x) }
          else
            { base with
              streams := base.streams.filter (fun x => x.key != key)
              confirmations := base.confirmations ++ [.streamComplete p.demand objects] }
  | some key, _ => { base with streams := base.streams.filter (fun x => x.key != key) }
  | none, _ => base

/-- Terminal local error also terminates its stream operation [TCP 4.4.1.1,
4.4.1.3]. It never removes other transactions with the same TID elsewhere. -/
def failPending (s : State) (p : Pending) (why : Failure) : State :=
  let base := retire s p
  { base with confirmations := base.confirmations ++ [.negative p.demand why],     streams := base.streams.filter (fun st => some st.key != p.stream) }

/-- Expiration is applied to every running response timer when time advances
[TCP 4.4.1.1 figure 11]. An unsent request has no response deadline. -/
def expireOne (now : Nat) (s : State) (p : Pending) : State :=
  match p.phase with
  | .awaiting deadline =>
      if deadline ≤ now then
        if p.retriesLeft = 0 then failPending s p .timeout
        else { s with pending := s.pending.map (fun x => if x.key = p.key then
          { x with phase := .retryReady, retriesLeft := p.retriesLeft - 1 } else x) }
      else s
  | _ => s

/-- Milliseconds are elapsed time, not caller-supplied absolute timestamps
that can go backwards [TCP 4.4.1.4]. -/
def tick (s : State) (delta : Nat) : State :=
  s.pending.foldl (expireOne (s.now + delta)) { s with now := s.now + delta }

/-- Closure clears only the named connection's queues/contexts, including
its live record. Committed effects and the fresh-handle summary remain
[TCP 4.2.1.1-2, 4.4.1.1]. -/
def close (s : State) (conn : Nat) : State :=
  let active := s.pending.filter (fun p => p.connection == conn)
  let idleStreams := s.streams.filter (fun st => st.connection == conn && !st.pending)
  { s with
    connections := s.connections.filter (fun x => x.id != conn)
    pending := s.pending.filter (fun x => x.connection != conn)
    streams := s.streams.filter (fun x => x.connection != conn)
    slots := s.slots.filter (fun x => x.connection != conn)
    tcp := s.tcp.filter (fun x => x.connection != conn)
    backend := s.backend.filter (fun x => x.connection != conn)
    confirmations := s.confirmations ++ active.map (fun p => .negative p.demand .connectionClosed) ++
      idleStreams.map (fun st => .negative st.demand .connectionClosed) }

/-- Closure frees the connection's row and leaves the fresh-handle mark, so a closed
handle is never fresh again (core's `Admission.Unused`) [TCP 4.2.1.1-2]. -/
theorem close_nextConnection (s : State) (conn : Nat) :
    (close s conn).nextConnection = s.nextConnection := rfl

/-- A successful drain hands exactly one ADU to TCP management. Sending a
server reply releases its context; a client waits for the send result before
starting its response timer [TCP 4.4.1.1, 4.4.2.5]. -/
def drainTcp (s : State) : Option TcpOutput × State :=
  match s.tcp with
  | [] => (none, s)
  | out :: rest =>
      let base := { s with tcp := rest }
      let next := match out with
        | .request key attempt _ _ _ =>
            { base with pending := base.pending.map (fun p => if p.key = key ∧ p.attempt = attempt then
              { p with phase := .sending, everSent := true } else p) }
        | .response (some key) _ _ => { base with slots := base.slots.filter (fun x => x.key != key) }
        | .response none _ _ => base
      (some out, next)

/-! ## Transition relation [TCP 4.4.1-4.4.2] -/

/-- Inputs include backend facts, never an arbitrary prevalidated success
Boolean. A successful backend result must satisfy `Executes` [TCP 4.4.2.3-4]. -/
inductive Input where
  | opened (connection remote : Nat) (localPort remotePort : Fin 65536) (role : Role)
  | close (connection : Nat)
  | submit (demand connection : Nat) (tid : Fin 65536) (unit : Byte) (target : UnitTarget) (q : Request)
  | startStream (demand connection : Nat) (tid : Fin 65536)
      (unit : Byte) (target : UnitTarget) (code : ReadDevIdCode)
  | continueStream (key : Nat) (tid : Fin 65536)
  | retry (key : Nat) (tid : Fin 65536)
  | sendResult (key attempt : Nat) (ok : Bool)
  | indication (connection : Nat) (adu : Envelope Indication)
  | response (connection : Nat) (adu : Envelope (Except ResponseError Response))
  | processError (key : Nat) (code : Byte)
  | success (key : Nat) (data : DataModel) (response : NormalResponse)
  | failure (key : Nat) (data : DataModel)
  | memoryParity (key : Nat)
  | programming (key : Nat) (code : Byte)
  | queueResponse (key : Nat)
  | application (data : DataModel) (wrongStateFor : Nat → Bool)
  | tick (deltaMs : Nat)
  | drainTcp | drainBackend | drainConfirmation

/-- Queue drain observations; other inputs have no synchronous output
[TCP 4.4, sans-I/O interface]. -/
inductive Observation where
  | none
  | tcp (output : Option TcpOutput)
  | backend (output : Option Invocation)
  | confirmation (output : Option Confirmation)

/-- Syntax-rejected function support is checked before value/address
errors [APP 4.5; TCP 4.4.2.2]. -/
def FunctionAllowed (c : Config) (s : State) (fc : Nat) (reason : RequestError) : Prop :=
  c.caps.supportsFunction fc = true ∧ fc ∉ [7, 8, 11, 12, 17] ∧
  s.wrongStateFor fc = false ∧
  (match reason with
    | .illegalReadDevIdCode | .devIdLengthMismatch => c.caps.supportsIdentification = true
    | _ => True)

/-- A fully processed response that can be positively confirmed
[TCP 4.4.1.3]. An exception response carries a code of the [APP 7] table
that a server may give for the request [APP 4.1; `Modbus.Request.raises`,
as `Modbus.decodeResponse` reads it]; any other is a response of incorrect
format. The codes are not restricted to those this engine's own server
sends: a gateway's 0A and 0B are among them. -/
def GoodResponse (q : Request) : Response → Prop
  | .normal r => ResponseMatches q r
  | .exception fc code => fc = q.functionCode + 128 ∧
      ∃ x, Modbus.ExceptionCode.ofByte? code = some x ∧ q.toWire.raises x = true

/-- A page continues its stream operation [APP 6.21;
`Modbus.Client.receive`]: no object is returned twice, a continuation
names an object not yet returned, and a complete stream holds the three
mandatory basic objects. Object identifiers, the Next Object Id included,
are one byte, so the next page's request can be sent. Every indivisible
object fits a response: seven fixed bytes and two object header bytes leave
244 data bytes in the 253-byte PDU [APP 4.1, 6.21]. -/
def PageOk (st : StreamSession) (dr : DevIdResponse) : Prop :=
  let ids := (st.after dr).map Prod.fst
  ids.Nodup ∧ (∀ i ∈ ids, i < 256) ∧
  (∀ o ∈ st.after dr, o.2.length ≤ 244) ∧
  if dr.moreFollows then dr.nextObjectId ∉ ids ∧ dr.nextObjectId < 256
  else ∀ i ∈ [0, 1, 2], i ∈ ids

/-- A matched page is read in the context of its stream operation, not
only of its own transaction [APP 6.21]. -/
def StreamOk (s : State) (p : Pending) : Response → Prop
  | .normal (.readDeviceIdentification dr) =>
      ∀ key, p.stream = some key →
        ∀ st, s.streams.find? (fun x => x.key == key) = some st → PageOk st dr
  | _ => True

/-- A server returns the Unit Identifier of the request [TCP 3.1.3]. From
a directly connected server it is not significant and is discarded; from
a gateway it names the serial device that answered, which is the one the
request addressed [TCP 4.4.1.3; `Modbus.clientReceive`]. -/
def UnitEchoed : UnitTarget → Byte → Prop
  | .direct, _ => True
  | .gateway slave, unit => unit.val = slave

/-- A matched response that is confirmed positively [TCP 4.4.1.3;
APP 6.21]. Any other matched response is a negative confirmation. -/
def Confirms (s : State) (p : Pending) (unit : Byte) (r : Response) : Prop :=
  GoodResponse p.req r ∧ UnitEchoed p.target unit ∧ StreamOk s p r

/-- An application-defined operation can have application-defined failure
effects. Public Modbus operations remain confined [APP 5, 6.19-6.20, Annex B]. -/
def FailureEffect (c : Capabilities) (q : Request) (m m' : DataModel) : Prop :=
  match q with
  | .canopenGeneralReference _ | .other _ _ => True
  | _ => Confined c q m m'

/-- No live executing context for a callback: it is stale after completion
or connection closure [TCP 4.4.2.3-5]. -/
def Stale (s : State) (key : Nat) : Prop :=
  ∀ slot ∈ s.slots, slot.key = key → ∀ q, slot.phase ≠ .executing q

/-- Prepare another send without restarting the timer until Send OK
[TCP 4.4.1.1]. Late replies still match when the identifier is retained. -/
def retryPending (s : State) (p : Pending) (tid : Fin 65536) : State :=
  let p' := { p with
    tid := tid, phase := .queued, attempt := p.attempt + 1
    everSent := if tid = p.tid then p.everSent else false }
  { s with
    pending := s.pending.map (fun x => if x.key = p.key then p' else x)
    tcp := s.tcp ++ [requestOutput s p'] }

/-- TCP management reports an accepted open only after reserving its
engine row. At capacity it handles refusal or eviction before notification;
the Modbus engine does not reject an already accepted connection. Both
explicit and automatic management configure their connection resources
[TCP 4.2.1.1]. -/
def ConnectionRoom (c : Config) (s : State) : Prop :=
  s.connections.length < c.transport.connectionLimit

/-- Complete transition rules. Admission uses `TcpRoom` [TCP 4.1, 4.3.2]
for every server input and every new client transaction. Trusted client demands
receive the API refusal `noTransaction` when transactions or output are full
[TCP 4.4.1.2]. Queuing a ready reply, a retry or a stream continuation uses
the place its admitted work already holds, so it needs only queue room
[APP 7; TCP 4.4.1.1, 4.4.2.5]. All unchanged fields are retained explicitly
by record update; no transition can replace the rest of the state arbitrarily.
[TCP 4.4.1 figures 11-13; 4.4.2 figures 15-17]. -/
inductive Transition (c : Config) : State → Input → Observation → State → Prop where
  /-- TCP management establishes separate flows and assigns a fresh handle
  [TCP 4.2.1.1]: one at or above the mark (core's `Admission.Unused`), which
  then moves just past it. -/
  | opened (s conn remote lp rp role) (fresh : Admission.Unused s.nextConnection conn)
      (ports : match role with
        | .client => 1024 < lp.val ∧ rp.val = c.transport.servicePort ∧
            ∀ x ∈ s.connections, x.role = .client → x.isOpen = true → x.localPort ≠ lp
        | .server => lp.val ∈ c.transport.listeningPorts)
      (reserved : ConnectionRoom c s) :
      Transition c s (.opened conn remote lp rp role) .none
        { s with
          nextConnection := conn + 1
          connections := s.connections ++ [⟨conn, remote, lp, rp, role, true⟩] }
  /-- Local or peer closure, including TCP errors [TCP 4.2.1.1-2]. -/
  | close (s conn) : Transition c s (.close conn) .none (close s conn)
  /-- Ordinary requests, including individual identification [TCP 4.4.1.2]. -/
  | submit (s d conn tid unit target q) (live : Open s conn .client)
      (valid : q.Valid) (unitOk : UnitIdOk target unit) (ordinary : q.isStream = false)
      (tcp : q.functionCode ∉ [7, 8, 11, 12, 17])
      (room : s.pending.length < c.clientLimit ∧ TcpRoom c s) (fresh : FreeTid s conn tid) :
      Transition c s (.submit d conn tid unit target q) .none
        (submit c s d conn tid unit target q none)
  /-- Reject unencodable application demands locally, and require the stream
  operation for stream access [APP 4.1, 6; TCP 4.4.1.2]. -/
  | invalid (s d conn tid unit target q) (live : Open s conn .client)
      (bad : ¬q.Valid ∨ ¬UnitIdOk target unit ∨ q.isStream = true ∨
        q.functionCode ∈ [7, 8, 11, 12, 17]) :
      Transition c s (.submit d conn tid unit target q) .none
        { s with confirmations := s.confirmations ++ [.negative d .invalidRequest] }
  /-- No resource means a negative confirmation, not silent backpressure
  [TCP 4.4.1.2 figure 12]. -/
  | full (s d conn tid unit target q) (live : Open s conn .client)
      (full : c.clientLimit ≤ s.pending.length ∨ ¬TcpRoom c s) :
      Transition c s (.submit d conn tid unit target q) .none
        { s with confirmations := s.confirmations ++ [.negative d .noTransaction] }
  /-- A demand for a closed or absent client connection fails [TCP 4.4.1.1]. -/
  | submitClosed (s d conn tid unit target q) (closed : ¬Open s conn .client) :
      Transition c s (.submit d conn tid unit target q) .none
        { s with confirmations := s.confirmations ++ [.negative d .connectionClosed] }
  /-- First stream request must use object zero [APP 6.21]. -/
  | startStream (s d conn tid unit target code) (live : Open s conn .client)
      (stream : code ≠ .specific) (unitOk : UnitIdOk target unit)
      (room : s.pending.length < c.clientLimit ∧ TcpRoom c s) (fresh : FreeTid s conn tid) :
      Transition c s (.startStream d conn tid unit target code) .none
        (submit c { s with streams := s.streams ++           [⟨s.nextKey, d, conn, unit, target, code, 0, [], true⟩] }
          d conn tid unit target (.readDeviceIdentification code 0) (some s.nextKey))
  | streamFull (s d conn tid unit target code) (live : Open s conn .client)
      (full : c.clientLimit ≤ s.pending.length ∨ ¬TcpRoom c s) :
      Transition c s (.startStream d conn tid unit target code) .none
        { s with confirmations := s.confirmations ++ [.negative d .noTransaction] }
  | streamClosed (s d conn tid unit target code) (closed : ¬Open s conn .client) :
      Transition c s (.startStream d conn tid unit target code) .none
        { s with confirmations := s.confirmations ++ [.negative d .connectionClosed] }
  | streamInvalid (s d conn tid unit target code) (live : Open s conn .client)
      (bad : code = .specific ∨ ¬UnitIdOk target unit) :
      Transition c s (.startStream d conn tid unit target code) .none
        { s with confirmations := s.confirmations ++ [.negative d .invalidRequest] }
  /-- Continuation uses exactly the previous response's Next Object Id,
  retaining the destination and access code [APP 6.21]. -/
  | continueStream (s st tid) (member : st ∈ s.streams) (idle : st.pending = false)
      (live : Open s st.connection .client)
      (room : s.pending.length < c.clientLimit ∧ s.tcp.length < c.tcpLimit)
      (fresh : FreeTid s st.connection tid) :
      Transition c s (.continueStream st.key tid) .none
        (submit c { s with streams := s.streams.map (fun x =>           if x.key = st.key then { x with pending := true } else x) }
          st.demand st.connection tid st.unit st.target
          (.readDeviceIdentification st.code st.nextObject) (some st.key))
  /-- Retry after timeout is an application-layer send, distinct from TCP
  retransmission. The identifier is an allowed choice [TCP 4.4.1.1-2]. -/
  | retry (s p tid) (member : p ∈ s.pending) (ready : p.phase = .retryReady)
      (live : Open s p.connection .client) (free : FreeTid s p.connection tid (some p.key))
      (room : s.tcp.length < c.tcpLimit) :
      Transition c s (.retry p.key tid) .none
        (retryPending s p tid)
  /-- Response timer starts at Send OK, using the engine clock [TCP 4.4.1.1]. -/
  | sendOk (s p) (member : p ∈ s.pending) (sending : p.phase = .sending) :
      Transition c s (.sendResult p.key p.attempt true) .none
        { s with pending := s.pending.map (fun x => if x.key = p.key then           { x with phase := .awaiting (s.now + c.timeoutMs) } else x) }
  | sendFailed (s p) (member : p ∈ s.pending) (sending : p.phase = .sending) :
      Transition c s (.sendResult p.key p.attempt false) .none (failPending s p .sendFailed)
  /-- Late completion of a canceled or older send is harmless [TCP 4.4.1.1]. -/
  | staleSendResult (s key attempt ok)
      (stale : ∀ p ∈ s.pending, p.key = key → p.attempt = attempt → p.phase ≠ .sending) :
      Transition c s (.sendResult key attempt ok) .none s
  /-- Time advances for all transactions. It never fails a server service
  merely for taking a long time [TCP 4.4.1.1, 4.4.1.4]. -/
  | tick (s delta) : Transition c s (.tick delta) .none (tick s delta)
  /-- Bad protocol indications are discarded before transaction allocation
  [TCP 4.4.2.2 figure 16]. -/
  | wrongProtocol (s conn a) (live : Open s conn .server) (bad : a.protocolId ≠ 0)
      (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn a) .none s
  | closedIndication (s conn a) (closed : ¬Open s conn .server) (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn a) .none s
  /-- "[Error on MBAP]" leads to "MB Indication discarded" [TCP figure 16]:
  no reply, no transaction, nothing else. -/
  | unusableDiscard (s conn tid unit) (live : Open s conn .server) (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .unusable⟩) .none s
  /-- Full server resources always give 06 before PDU service checks,
  on the original connection and with the original unit [APP 7;
  TCP 4.4.2.2]. Until output has room, the ADU stays at TCP [TCP 4.3.2]. -/
  | busyDecoded (s conn tid unit q) (live : Open s conn .server) (valid : q.Valid)
      (full : c.serverLimit ≤ s.slots.length) (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .decoded q⟩) .none
        { s with tcp := s.tcp ++ [responseOutput none conn tid unit (.exception (q.functionCode + 128) 6)] }
  | busyRejected (s conn tid unit fc reason probes) (live : Open s conn .server)
      (full : c.serverLimit ≤ s.slots.length) (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .rejected fc reason probes⟩) .none
        { s with tcp := s.tcp ++ [responseOutput none conn tid unit (.exception (fc.val + 128) 6)] }
  | busySerial (s conn tid unit fc) (live : Open s conn .server)
      (serial : fc ∈ [7, 8, 11, 12, 17]) (full : c.serverLimit ≤ s.slots.length)
      (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .serialOnly fc⟩) .none
        { s with tcp := s.tcp ++ [responseOutput none conn tid unit (.exception (fc + 128) 6)] }
  /-- An invalid function code is answered like any other request PDU: 06
  when no transaction is free, else 01 [TCP 4.4.2.2]. The response function
  code is the request byte with its most significant bit set, which a byte
  of 128-255 has already [APP 4.1, 7; `Modbus.exceptionFcByte`]:
  `fcb.val % 128 + 128`. -/
  | busyInvalid (s conn tid unit fcb) (live : Open s conn .server)
      (invalid : fcb.val = 0 ∨ 128 ≤ fcb.val) (full : c.serverLimit ≤ s.slots.length)
      (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .invalidFunction fcb⟩) .none
        { s with tcp := s.tcp ++
            [responseOutput none conn tid unit (.exception (fcb.val % 128 + 128) 6)] }
  | invalidFunction (s conn tid unit fcb) (live : Open s conn .server)
      (invalid : fcb.val = 0 ∨ 128 ≤ fcb.val) (room : s.slots.length < c.serverLimit)
      (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .invalidFunction fcb⟩) .none
        (refuse s conn tid unit (fcb.val % 128) 1)
  | serialOnly (s conn tid unit fc) (live : Open s conn .server)
      (serial : fc ∈ [7, 8, 11, 12, 17]) (room : s.slots.length < c.serverLimit)
      (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .serialOnly fc⟩) .none
        (refuse s conn tid unit fc 1)
  /-- Unsupported or currently inapplicable functions get 01, not a free
  backend refusal [APP 4.5, 7; TCP 4.4.2.2]. -/
  | unsupported (s conn tid unit q) (live : Open s conn .server) (valid : q.Valid)
      (room : s.slots.length < c.serverLimit)
      (bad : ¬Supported c.caps q ∨ s.wrongStateFor q.functionCode = true)
      (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .decoded q⟩) .none
        (refuse s conn tid unit q.functionCode 1)
  | rejectedUnsupported (s conn tid unit fc reason probes) (live : Open s conn .server)
      (room : s.slots.length < c.serverLimit) (bad : ¬FunctionAllowed c s fc.val reason)
      (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .rejected fc reason probes⟩) .none
        (refuse s conn tid unit fc.val 1)
  | rejected (s conn tid unit fc reason probes code) (live : Open s conn .server)
      (room : s.slots.length < c.serverLimit) (allowed : FunctionAllowed c s fc.val reason)
      (refusal : SyntaxRefusal s.data reason probes code) (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .rejected fc reason probes⟩) .none
        (refuse s conn tid unit fc.val code)
  /-- Every accepted indication creates its own local transaction. A unit of
  zero is ordinary direct TCP addressing, not a no-reply broadcast
  [TCP 4.4.1.2, 4.4.2.2]. -/
  | accept (s conn tid unit q) (live : Open s conn .server) (valid : q.Valid)
      (room : s.slots.length < c.serverLimit) (supported : Supported c.caps q)
      (stateOk : s.wrongStateFor q.functionCode = false) (outputRoom : TcpRoom c s) :
      Transition c s (.indication conn ⟨tid, 0, unit, .decoded q⟩) .none
        { s with
          nextKey := s.nextKey + 1
          slots := s.slots ++ [⟨s.nextKey, conn, tid, unit, .executing q⟩]
          backend := s.backend ++ [⟨s.nextKey, conn, q⟩] }
  /-- Address and stateful value errors require actual failing checks.
  The two stateful value checks follow the address check: the FIFO count
  is read at the pointer address, and figure 30 checks the Object Id
  before the Read Device ID code [APP 6.18, 6.21; `Modbus.RequestStep`].
  So 02 is sent when the address fails, and 03 only when it holds. -/
  | addressError (s slot q) (waiting : Waiting s slot q) (bad : ¬AddressOk s.data q)
      (stateOk : s.wrongStateFor q.functionCode = false) :
      Transition c s (.processError slot.key 2) .none
        (finish s slot s.data (.exception (q.functionCode + 128) 2))
  /-- Device configuration can become inapplicable while a service waits;
  01 still requires the real device state [APP 7 code 01]. -/
  | stateError (s slot q) (waiting : Waiting s slot q)
      (wrong : s.wrongStateFor q.functionCode = true) :
      Transition c s (.processError slot.key 1) .none
        (finish s slot s.data (.exception (q.functionCode + 128) 1))
  | valueError (s slot q) (waiting : Waiting s slot q) (bad : ¬ValueOk s.data q)
      (address : AddressOk s.data q) (stateOk : s.wrongStateFor q.functionCode = false) :
      Transition c s (.processError slot.key 3) .none
        (finish s slot s.data (.exception (q.functionCode + 128) 3))
  /-- A normal response is impossible without the specified execution and
  data effects [APP 6; TCP 4.4.2.3-5]. -/
  | success (s slot q m r) (waiting : Waiting s slot q)
      (address : AddressOk s.data q) (value : ValueOk s.data q)
      (stateOk : s.wrongStateFor q.functionCode = false)
      (effect : Executes c.caps s.data q m r)
      (model : m.WellFormed c.caps.supportsIdentification) :
      Transition c s (.success slot.key m r) .none (finish s slot m (.normal r))
  /-- An actual unrecoverable execution failure, not a timeout. Partial
  write effects are allowed, unrelated changes are not [APP 7, code 04]. -/
  | failure (s slot q m) (waiting : Waiting s slot q)
      (address : AddressOk s.data q) (value : ValueOk s.data q)
      (stateOk : s.wrongStateFor q.functionCode = false)
      (effect : FailureEffect c.caps q s.data m)
      (model : m.WellFormed c.caps.supportsIdentification) :
      Transition c s (.failure slot.key m) .none (finish s slot m (.exception (q.functionCode + 128) 4))
  /-- Extended file consistency failure only [APP 6.14-6.15, 7 code 08]. -/
  | memoryParity (s slot q) (waiting : Waiting s slot q)
      (address : AddressOk s.data q) (value : ValueOk s.data q)
      (stateOk : s.wrongStateFor q.functionCode = false)
      (file : (∃ subs, q = .readFileRecord subs) ∨ (∃ subs, q = .writeFileRecord subs)) :
      Transition c s (.memoryParity slot.key) .none
        (finish s slot s.data (.exception (q.functionCode + 128) 8))
  /-- Programming acknowledgement/busy is available only for actual
  device-defined programming commands, not as a substitute for processing
  ordinary public requests [APP 7 codes 05-06; TCP 4.4.2.5]. Such a
  command is a user-defined function: the Error rows of the public
  functions, function 43 included, list 01-04 [APP 6.1-6.21]. -/
  | programming (s slot q code) (waiting : Waiting s slot q)
      (extension : ∃ f d, q = .other f d)
      (program : c.caps.programming q = true) (codeOk : code = 5 ∨ code = 6)
      (stateOk : s.wrongStateFor q.functionCode = false) :
      Transition c s (.programming slot.key code) .none
        (finish s slot s.data (.exception (q.functionCode + 128) code))
  /-- Late backend callbacks do not revive released transaction contexts
  [TCP 4.4.2.5]. -/
  | staleSuccess (s key m r) (stale : Stale s key) :
      Transition c s (.success key m r) .none s
  | staleFailure (s key m) (stale : Stale s key) :
      Transition c s (.failure key m) .none s
  | staleParity (s key) (stale : Stale s key) :
      Transition c s (.memoryParity key) .none s
  | staleProgramming (s key code) (stale : Stale s key) :
      Transition c s (.programming key code) .none s
  | staleError (s key code) (stale : Stale s key) :
      Transition c s (.processError key code) .none s
  /-- Ready responses can be scheduled in any order, then enter the FIFO
  transport queue exactly once. Neither request order nor completion order
  is imposed as response order [TCP 4.2.1.1 rule 4, 4.4.2.5]. -/
  | queueResponse (s slot r) (member : slot ∈ s.slots) (ready : slot.phase = .ready r)
      (live : Open s slot.connection .server)
      (notQueued : ¬∃ conn a, TcpOutput.response (some slot.key) conn a ∈ s.tcp)
      (room : s.tcp.length < c.tcpLimit) :
      Transition c s (.queueResponse slot.key) .none
        { s with tcp := s.tcp ++ [responseOutput (some slot.key) slot.connection slot.tid slot.unit r] }
  /-- Explicit device activity can change inputs, mappings and configuration;
  this input is not part of request execution [APP 4.3-4.4; TCP 4.4.2.4]. -/
  | application (s m wrong) (model : m.WellFormed c.caps.supportsIdentification) :
      Transition c s (.application m wrong) .none { s with data := m, wrongStateFor := wrong }
  /-- No pending sent request on this connection: unconditional discard,
  even if the same TID is pending on another connection [TCP 4.4.1.3]. -/
  | unmatched (s conn a) (live : Open s conn .client)
      (missing : ∀ p ∈ s.pending, ¬Matches p conn a.transactionId) :
      Transition c s (.response conn a) .none s
  | closedResponse (s conn a) (closed : ¬Open s conn .client) :
      Transition c s (.response conn a) .none s
  | responseProtocol (s conn a p) (live : Open s conn .client)
      (member : p ∈ s.pending) (matched : Matches p conn a.transactionId) (bad : a.protocolId ≠ 0) :
      Transition c s (.response conn a) .none (failPending s p .badProtocolId)
  /-- Valid normal AND exception replies are positive confirmations; the
  exception code byte is handed up unchanged. A direct unit is ignored;
  a gateway unit is the serial device addressed, returned by the server
  [TCP 3.1.3, 4.4.1.3]. A stream page also continues its stream
  [APP 6.21]. -/
  | response (s conn tid unit p r) (live : Open s conn .client)
      (member : p ∈ s.pending) (matched : Matches p conn tid)
      (good : Confirms s p unit r) :
      Transition c s (.response conn ⟨tid, 0, unit, .ok r⟩) .none (acceptResponse s p unit r)
  | badResponse (s conn tid unit p r) (live : Open s conn .client)
      (member : p ∈ s.pending) (matched : Matches p conn tid)
      (bad : ¬Confirms s p unit r) :
      Transition c s (.response conn ⟨tid, 0, unit, .ok r⟩) .none (failPending s p .incorrectFormat)
  | codecResponseError (s conn tid unit p error) (live : Open s conn .client)
      (member : p ∈ s.pending) (matched : Matches p conn tid) :
      Transition c s (.response conn ⟨tid, 0, unit, .error error⟩) .none
        (failPending s p (match error with
          | .unexpectedFunctionCode => .unexpectedFunctionCode | .incorrectFormat => .incorrectFormat))
  /-- Queue drains expose only the queue head [TCP 4.4 interfaces]. -/
  | drainTcp (s) : Transition c s .drainTcp (.tcp (drainTcp s).1) (drainTcp s).2
  | drainBackend (s) : Transition c s .drainBackend (.backend s.backend.head?)
      { s with backend := s.backend.tail }
  | drainConfirmation (s) : Transition c s .drainConfirmation (.confirmation s.confirmations.head?)
      { s with confirmations := s.confirmations.tail }

/-! ## Whole-run obligations [TCP 4.4.1 figures 11-13; 4.4.2 figures 15-17]

Stuttering or forever neglecting a ready send is not an implementation.
Backpressure below and backend noncompletion are environmental conditions,
not reasons to manufacture a failure response. These obligations concern
actual queued requests/responses and actual services, not an unrelated counter.
-/

/-- A run consists entirely of the transitions above [TCP 4.4]. -/
def Run (c : Config) (states : Nat → State) (inputs : Nat → Input)
    (observations : Nat → Observation) : Prop :=
  (∃ data, states 0 = initial data ∧ data.WellFormed c.caps.supportsIdentification) ∧
  ∀ n, Transition c (states n) (inputs n) (observations n) (states (n + 1))

/-- Under a progressing transport consumer, every queued ADU is eventually
handed to TCP, or canceled by a response/closure [TCP 4.4.1.1, 4.4.2.5].
Internal retry and stream-continuation work is also eventually scheduled when
resources are available. This does not require a peer to answer. -/
def Progress (c : Config) (states : Nat → State) : Prop :=
  (∀ n p, p ∈ (states n).pending → p.phase = .queued ∨ p.phase = .retryReady →
    ∃ m, n < m ∧ (¬∃ p' ∈ (states m).pending, p'.key = p.key ∧ p'.phase = p.phase)) ∧
  (∀ n slot r, slot ∈ (states n).slots → slot.phase = .ready r →
    ∃ m, n < m ∧ ¬∃ slot' ∈ (states m).slots, slot'.key = slot.key) ∧
  (∀ n st, st ∈ (states n).streams → st.pending = false →
    (∃ after, n ≤ after ∧ ∀ m, after ≤ m → (states m).pending.length < c.clientLimit) →
    ∃ m, n < m ∧ ¬∃ st' ∈ (states m).streams, st'.key = st.key ∧ st'.pending = false) ∧
  (∀ n slot q, Waiting (states n) slot q →
    ∃ m, n < m ∧ (¬Waiting (states m) slot q ∨
      ((states m).wrongStateFor q.functionCode = false ∧
        AddressOk (states m).data q ∧ ValueOk (states m).data q)))

/-- FIFO queue consumers make progress when they are available. This is a
lower/upper-layer fairness condition, not a promise to send through permanent
backpressure. Disappearing queues include canceled sends and closed connections
[TCP 4.4.1.1, 4.4.2.3-5]. -/
def ConsumersFair (states : Nat → State) (inputs : Nat → Input) : Prop :=
  (∀ n, ∃ m, n ≤ m ∧ ((states m).tcp = [] ∨ inputs m = .drainTcp)) ∧
  (∀ n, ∃ m, n ≤ m ∧ ((states m).backend = [] ∨ inputs m = .drainBackend)) ∧
  (∀ n, ∃ m, n ≤ m ∧ ((states m).confirmations = [] ∨ inputs m = .drainConfirmation))

/-- Engine conformance includes initialization, transitions and progress
under a progressing environment. Backend completions are consumed by the
transition relation; no completion or failure is invented on the backend's
behalf [TCP 4.4]. -/
def Conforms (c : Config) (states : Nat → State) (inputs : Nat → Input)
    (observations : Nat → Observation) : Prop :=
  Run c states inputs observations ∧ (ConsumersFair states inputs → Progress c states)

/-- Time can be advanced arbitrarily far by millisecond ticks; no absolute
timestamp is accepted from a send or response [TCP 4.4.1.4]. -/
def ClockFair (states : Nat → State) : Prop :=
  ∀ bound n, ∃ m, n ≤ m ∧ bound < (states m).now

/-! ## TCP management [TCP 4.1, 4.2.1, 4.2.3]

TCP management decides which connections exist. Its rules are the
protocol's: `Modbus.ConnectionAuthorized`, `Modbus.AcceptConnection`,
`Modbus.OpenClientConnection`, `Modbus.ConnectionClose` and
`Modbus.ClientConnectionLifetime`, over its record of the engine's live
connections. The engine sees the outcome as `opened` and `close` inputs.
`Managed` says which of them a run may have. A refused connection request
gives the engine no input.
-/

/-- TCP management's record of a live connection [TCP 4.2.1]. The remote is
its IPv4 address, the key of access control and of the priority pool
[TCP 4.2.1.1, 4.2.3]. Handles only increase (`Transition.opened`), so the
handle orders the connections by establishment. A connection is unused
when no client transaction, stream operation or server transaction holds
it. -/
def Connection.managed (x : Connection) (s : State) : Modbus.TcpConnection :=
  { id := x.id
    peer := UInt32.ofNat x.remote
    localPort := x.localPort.val
    remotePort := x.remotePort.val
    role := match x.role with
      | .client => .client
      | .server => .server
    openedAt := x.id
    unused := !(s.pending.any (fun p => p.connection == x.id) ||
      s.streams.any (fun st => st.connection == x.id) ||
      s.slots.any (fun slot => slot.connection == x.id)) }

/-- The live connections as TCP management records them. -/
def State.managed (s : State) : List Modbus.TcpConnection :=
  s.connections.map (fun x => x.managed s)

/-- Who ended a connection: the network (a close request from the remote
or a TCP error [TCP 4.2.1.1 rule 2, 4.2.2]), or this device. -/
inductive Closer where
  | network | device
  deriving DecidableEq

/-- `rule before after` holds from the state at step `n`, or from the state
before the close this device made in the step just before to make room: the
oldest connection of a full non-priority pool, or an unused client
connection [TCP 4.2.1.1]. The engine takes that eviction as a `close`
followed by the `opened`. -/
def RoomMade (states : Nat → State) (inputs : Nat → Input) (closer : Nat → Closer) (n : Nat)
    (rule : List Modbus.TcpConnection → List Modbus.TcpConnection → Prop) : Prop :=
  rule (states n).managed (states (n + 1)).managed ∨
  ∃ m victim, n = m + 1 ∧ inputs m = .close victim ∧ closer m = .device ∧
    rule (states m).managed (states (n + 1)).managed

/-- The connection inputs TCP management may give at step `n`
[TCP 4.2.1.1-2, 4.2.3]. `closer n` is who ended the connection that a
`close` at step `n` reports.
* A server connection is reported open only for an authorized peer: "a
  connection coming from an unknown IP address is closed" in security mode
  [TCP 4.2.3]. Under automatic management `Modbus.AcceptConnection` accepts
  it: a marked device within its maximum takes a connection of the priority
  pool, and an unmarked device takes one of the other pool, whose oldest
  connection is closed first when none is free [TCP 4.2.1.1].
* A client connection is reported open as `Modbus.OpenClientConnection`
  opens it: within the configured number, or in place of an unused one
  [TCP 4.2.1.1-2].
* A close is one `Modbus.ConnectionClose` allows: this device never closes
  a connection of the priority pool. A client connection that this device
  closes has no communication in progress: "The connection has to maintain
  open during all the MODBUS communications" [TCP 4.2.1.2;
  `Modbus.ClientConnectionLifetime`]. -/
def ManagedStep (c : Config) (states : Nat → State) (inputs : Nat → Input)
    (closer : Nat → Closer) (n : Nat) : Prop :=
  let policy := c.transport.policy
  let ports := c.transport.listeningPorts
  match inputs n with
  | .opened conn remote lp rp .server =>
      let x : Modbus.TcpConnection :=
        ⟨conn, UInt32.ofNat remote, lp.val, rp.val, .server, conn, true⟩
      remote < 4294967296 ∧
      Modbus.ConnectionAuthorized policy.securityMode policy.permission x.peer ∧
      (c.transport.management = .automatic →
        RoomMade states inputs closer n fun before after =>
          Modbus.AcceptConnection policy ports before x after true)
  | .opened conn remote lp rp .client =>
      let x : Modbus.TcpConnection :=
        ⟨conn, UInt32.ofNat remote, lp.val, rp.val, .client, conn, true⟩
      remote < 4294967296 ∧
      (c.transport.management = .automatic →
        RoomMade states inputs closer n fun before after =>
          Modbus.OpenClientConnection policy ports before x after true)
  | .close conn =>
      ∃ victim ∈ (states n).managed, victim.id = conn ∧
        (c.transport.management = .automatic →
          Modbus.ConnectionClose policy (closer n == .network) (states n).managed victim
            (states (n + 1)).managed) ∧
        (victim.role = .client →
          Modbus.ClientConnectionLifetime victim.unused (closer n == .network) true)
  | _ => True

/-- TCP management's part of a run [TCP 4.2.1.1-2, 4.2.3]. Every connection
input follows `ManagedStep`. "When the MODBUS communications are ended
between a Client and a Server, the client has to initiate a connection
closing of the connection used for these communications" [TCP 4.2.1.2]:
`ended n conn` is the user application's word that its communications on
client connection `conn` are ended at step `n`, and such a connection is
then closed. -/
def Managed (c : Config) (states : Nat → State) (inputs : Nat → Input)
    (closer : Nat → Closer) (ended : Nat → Nat → Bool) : Prop :=
  (∀ n, ManagedStep c states inputs closer n) ∧
  ∀ n x, x ∈ (states n).connections → x.role = .client → ended n x.id = true →
    ∃ m, n ≤ m ∧ inputs m = .close x.id

/-! ## Source examples as engine checks

TCP 4.4.1.2 supplies the request header and PDU below. Its response value
is not specified; 42 is fixture data. The trace follows TCP figures 11-13:
open, submit, hand to transport, Send OK, response, confirmation, then idle.
Wire examples for every public function are checked in `ModbusProtoSpec`.
-/

private def exampleData : DataModel :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none,
   fun _ _ => none, fun _ => none,
   fun i => if i < 3 then some [] else none, 1, false, [0, 1, 2]⟩

private theorem exampleDataValid (identification : Bool) :
    exampleData.WellFormed identification := by
  simp [DataModel.WellFormed, exampleData, objectCategory, Modbus.objCategory]
  intro _
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; omega
  · intro i; omega
  · intro i hi
    simp [show i ≤ 2 by omega]
    omega

private def exampleOpened : State :=
  { initial exampleData with
    nextConnection := 2
    connections := [⟨1, 1, 1025, 502, .client, true⟩] }

private def exampleQueued (c : Config) : State :=
  submit c exampleOpened 7 1 0x1501 0xFF .direct (.readHoldingRegisters 4 1) none

private def exampleSending (c : Config) : State := (drainTcp (exampleQueued c)).2

private def examplePending (c : Config) : Pending :=
  ⟨0, 7, 1, 0x1501, 0xFF, .direct, .readHoldingRegisters 4 1,
   .awaiting c.timeoutMs, 0, c.retries, true, none⟩

private def exampleAwaiting (c : Config) : State :=
  { exampleSending c with pending := [examplePending c] }

private def exampleConfirmed (c : Config) : State :=
  acceptResponse (exampleAwaiting c) (examplePending c) 0xFF
    (.normal (.readHoldingRegisters [42]))

private def exampleFinished (c : Config) : State :=
  { exampleConfirmed c with confirmations := [] }

private def exampleStates (c : Config) : Nat → State
  | 0 => initial exampleData
  | 1 => exampleOpened
  | 2 => exampleQueued c
  | 3 => exampleSending c
  | 4 => exampleAwaiting c
  | 5 => exampleConfirmed c
  | _ => exampleFinished c

private def exampleInputs : Nat → Input
  | 0 => .opened 1 1 1025 502 .client
  | 1 => .submit 7 1 0x1501 0xFF .direct (.readHoldingRegisters 4 1)
  | 2 => .drainTcp
  | 3 => .sendResult 0 0 true
  | 4 => .response 1 ⟨0x1501, 0, 0xFF, .ok (.normal (.readHoldingRegisters [42]))⟩
  | 5 => .drainConfirmation
  | _ => .tick 0

private def exampleObservations (c : Config) : Nat → Observation
  | 2 => .tcp (drainTcp (exampleQueued c)).1
  | 5 => .confirmation (some (.positive 7 none (.normal (.readHoldingRegisters [42]))))
  | _ => .none

-- The named run really submits the published transaction, then confirms it.
example (c : Config) (port : c.transport.servicePort = 502) :
    Run c (exampleStates c) exampleInputs (exampleObservations c) := by
  constructor
  · exact ⟨exampleData, rfl, exampleDataValid _⟩
  · intro n
    match n with
    | 0 =>
      dsimp only [exampleStates, exampleInputs, exampleObservations]
      exact Transition.opened _ _ _ _ _ _ (by simp [initial, Admission.Unused])
        ⟨by decide, port.symm, by simp [initial]⟩
        (by simpa [ConnectionRoom, initial] using c.transport.connectionPositive)
    | 1 =>
      dsimp only [exampleStates, exampleInputs, exampleObservations]
      exact Transition.submit _ _ _ _ _ _ _
        (by simp [Open, exampleOpened, initial])
        (by unfold Request.Valid Request.FieldsValid Request.staticAddressOk; decide)
        (by left; rfl) rfl (by decide)
        ⟨(by change 0 < c.clientLimit; have := c.limits.1; omega), c.tcpPositive⟩
        (by simp [FreeTid, exampleOpened, initial])
    | 2 =>
      dsimp only [exampleStates, exampleInputs, exampleObservations]
      exact Transition.drainTcp _
    | 3 =>
      dsimp only [exampleStates, exampleInputs, exampleObservations]
      have sent := Transition.sendOk (c := c) (exampleSending c)
        { examplePending c with phase := .sending }
        (by simp [exampleSending, drainTcp, exampleQueued, submit, requestOutput, exampleOpened,
          initial, examplePending]) rfl
      simpa [exampleAwaiting, exampleSending, drainTcp, exampleQueued, submit,
        requestOutput, exampleOpened, initial, examplePending] using sent
    | 4 =>
      dsimp only [exampleStates, exampleInputs, exampleObservations]
      exact Transition.response _ _ _ _ (examplePending c) _
        (by simp [Open, exampleAwaiting, exampleSending, drainTcp, exampleQueued,
          submit, requestOutput, exampleOpened, initial])
        (by simp [exampleAwaiting])
        (by simp [Matches, examplePending])
        (by simp [Confirms, GoodResponse, ResponseMatches, UnitEchoed, StreamOk, examplePending])
    | 5 =>
      dsimp only [exampleStates, exampleInputs, exampleObservations]
      exact Transition.drainConfirmation _
    | n + 6 =>
      dsimp only [exampleStates, exampleInputs, exampleObservations]
      exact Transition.tick _ 0

-- Sending the published ADU keeps the destination and all MBAP metadata.
example (c : Config) : (exampleQueued c).tcp =
    [.request 0 0 1 1 ⟨0x1501, 0, 0xFF, .readHoldingRegisters 4 1⟩] := by rfl
example (c : Config) : (exampleFinished c).pending = [] ∧
    (exampleFinished c).confirmations = [] := by constructor <;> rfl

-- TCP 4.2.1.1-2: the named run is one TCP management allows. Its one
-- connection input opens a client connection from port 1025 to port 502
-- within the configured number; no communication is declared ended.
example (c : Config) (room : 0 < c.transport.policy.clientCapacity) :
    Managed c (exampleStates c) exampleInputs (fun _ => .network) (fun _ _ => false) := by
  refine ⟨fun n => ?_, fun n x _ _ ended => by cases ended⟩
  match n with
  | 0 =>
    have ports : Modbus.ListeningPortsOk Modbus.defaultServerPort c.transport.listeningPorts :=
      ⟨c.transport.listens.1, c.transport.listens.1, c.transport.portsInRange⟩
    refine ⟨by decide, fun _ => Or.inl ?_⟩
    show Modbus.OpenClientConnection c.transport.policy c.transport.listeningPorts []
      ⟨1, UInt32.ofNat 1, 1025, 502, .client, 1, true⟩
      [⟨1, UInt32.ofNat 1, 1025, 502, .client, 1, true⟩] true
    simp [Modbus.OpenClientConnection, Modbus.TcpConnectionsOk, Modbus.PoolsOk,
      Modbus.poolConnections, ports, c.transport.policyOk, room]
    omega
  | 1 | 2 | 3 | 4 | 5 => exact trivial
  | n + 6 => exact trivial

-- A named bad run attempts to report a different application value than received.
private def exampleBadObservations (c : Config) (n : Nat) : Observation :=
  if n = 5 then
    .confirmation (some (.positive 7 none (.normal (.readHoldingRegisters [43]))))
  else exampleObservations c n

example (c : Config) : ¬ Run c (exampleStates c) exampleInputs (exampleBadObservations c) := by
  intro h
  have step := h.2 5
  cases step

-- TCP 4.4.1.3: normal and exception replies are positive; wrong echoes fail.
example : GoodResponse (.writeSingleRegister 1 3) (.normal (.writeSingleRegister 1 3)) := by
  exact ⟨rfl, rfl⟩
example : ¬ GoodResponse (.writeSingleRegister 1 3) (.normal (.writeSingleRegister 1 4)) := by
  simp [GoodResponse, ResponseMatches]
example : GoodResponse (.readCoils 0x04A1 1) (.exception 0x81 2) :=
  ⟨rfl, .illegalDataAddress, rfl, rfl⟩
example : ¬ GoodResponse (.readCoils 0x04A1 1) (.exception 0x82 2) := by
  simp [GoodResponse, Request.functionCode]
-- APP 4.1, 7: code 07 is not in the table, and 08 goes with the file functions.
example : ¬ GoodResponse (.readCoils 0x04A1 1) (.exception 0x81 7) := by
  rintro ⟨-, x, hx, -⟩
  cases hx
example : ¬ GoodResponse (.readCoils 0x04A1 1) (.exception 0x81 8) := by
  rintro ⟨-, x, hx, hr⟩
  cases hx
  cases hr
-- Identifiers are local to a connection and cannot be reused while pending.
example (c : Config) : ¬ FreeTid (exampleAwaiting c) 1 0x1501 := by
  simp [FreeTid, exampleAwaiting, examplePending]
example (c : Config) : FreeTid (exampleAwaiting c) 2 0x1501 := by
  simp [FreeTid, exampleAwaiting, examplePending]
-- No client response timer runs before Send OK, even after a long tick.
example (c : Config) : ((tick (exampleSending c) 1000000).pending.map Pending.phase) =
    [.sending] := by rfl
-- APP 6.21: continuation from the example's first page uses object 2.
example (c : Config) :
    let st : StreamSession := ⟨0, 7, 1, 0xFF, .direct, .basic, 2, [(0, []), (1, [])], false⟩
    Transition c { exampleOpened with streams := [st] } (.continueStream 0 0x1501) .none
      (submit c { exampleOpened with streams := [{ st with pending := true }] }
        7 1 0x1501 0xFF .direct (.readDeviceIdentification .basic 2) (some 0)) := by
  dsimp only
  apply Transition.continueStream (st :=
    ⟨0, 7, 1, 0xFF, .direct, .basic, 2, [(0, []), (1, [])], false⟩)
  · simp
  · rfl
  · simp [Open, exampleOpened, initial]
  · exact ⟨(by change 0 < c.clientLimit; have := c.limits.1; omega), c.tcpPositive⟩
  · simp [FreeTid, exampleOpened, initial]

/-! ## INTERFACE in Lean

The prose INTERFACE section at the top, as definitions an implementation
is held to. The engine API is the transition system above: `Config` (with
`Capabilities` and `TransportRequirements`) configures it, `Input` feeds
it, and `Observation` is what a queue drain returns. This section adds
the pieces a Rust engine needs around it:

* reading: `IndicationOf` (a received request PDU as the `indication`
  input, with `probesOf` its address operands) and `ClientInbound` (a
  received response, read against the pending request it answers);
* the layer below: `Engine.Read`, what a connection's driver feeds
  the engine when bytes arrive, including after a frame error;
* writing: `OutboundBytes`, the bytes of one queued `TcpOutput`;
* application demands: `Demand`, an `Input.submit` or `Input.startStream`
  whose transaction identifier the engine chooses (`freshTid`);
* `Engine`, the API, and `EngineObligations`, what an implementation
  proves. The adapters `indicationOf`, `responseOf` and `encodeWith`
  build the reading and writing fields from a protocol codec that meets
  `Modbus.Interface.CodecObligations`.

Nothing here adds a rule. -/

namespace Interface

open Modbus.Interface (Codec CodecObligations exceptionPdu Header readStream)

/-! ### Reading requests -/

/-- The engine's error for a protocol request error ([APP] 4.1, 7).
`empty` and `pduTooLong` have none: no ADU carries such a PDU
([TCP] 3.1.3). An invalid function code has its own indication,
`invalidFunction`. The two Diagnostics errors have none: they belong to
function 08, which is serial-only on TCP. -/
def requestErrorOf : Modbus.RequestError → Option RequestError
  | .empty => none
  | .pduTooLong => none
  | .invalidFunctionCode _ => none
  | .unassignedFunctionCode => some .unassignedFunctionCode
  | .reservedFunctionCode => some .reservedFunctionCode
  | .lengthMismatch => some .lengthMismatch
  | .quantityOutOfRange => some .quantityOutOfRange
  | .addressOutOfRange => some .addressOutOfRange
  | .byteCountMismatch => some .byteCountMismatch
  | .byteCountOutOfRange => some .byteCountOutOfRange
  | .illegalCoilValue => some .illegalCoilValue
  | .reservedSubfunction => none
  | .illegalDiagnosticData _ => none
  | .reservedMeiType => some .reservedMeiType
  | .illegalReadDevIdCode => some .illegalReadDevIdCode
  | .devIdLengthMismatch => some .devIdLengthMismatch
  | .responseTooLong => some .responseTooLong

/-- The complete Read File Record sub-requests of a request body, in
order ([APP] 6.14): reference type, file number, record number, record
length. -/
def fileReadProbes : Bytes → List AddressProbe
  | r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest =>
      .file r (Modbus.be16 f1 f0) (Modbus.be16 n1 n0) (Modbus.be16 l1 l0) :: fileReadProbes rest
  | _ => []

/-- The complete Write File Record sub-request headers of a request body,
in order, each followed by its record data ([APP] 6.15). -/
def fileWriteProbes : Nat → Bytes → List AddressProbe
  | fuel + 1, r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest =>
      .file r (Modbus.be16 f1 f0) (Modbus.be16 n1 n0) (Modbus.be16 l1 l0) ::
        fileWriteProbes fuel (rest.drop (2 * Modbus.be16 l1 l0))
  | _, _ => []

/-- The address operands complete in a request PDU, as the engine checks
them against the device ([APP] 4.5, 6; the prose INTERFACE: rejections
"retain the actual function and any complete address operands parsed
from the rejected request"). A start address goes with its quantity; a
single write addresses one item; individual identification access
(code 04) addresses its object. -/
def probesOf : Bytes → List AddressProbe
  | [] => []
  | fcb :: d =>
    match fcb.val, d with
    | 0x01, a1 :: a0 :: q1 :: q0 :: _ => [.coils (Modbus.be16 a1 a0) (Modbus.be16 q1 q0)]
    | 0x02, a1 :: a0 :: q1 :: q0 :: _ => [.discreteInputs (Modbus.be16 a1 a0) (Modbus.be16 q1 q0)]
    | 0x03, a1 :: a0 :: q1 :: q0 :: _ => [.holdingRegisters (Modbus.be16 a1 a0) (Modbus.be16 q1 q0)]
    | 0x04, a1 :: a0 :: q1 :: q0 :: _ => [.inputRegisters (Modbus.be16 a1 a0) (Modbus.be16 q1 q0)]
    | 0x05, a1 :: a0 :: _ => [.coils (Modbus.be16 a1 a0) 1]
    | 0x06, a1 :: a0 :: _ => [.holdingRegisters (Modbus.be16 a1 a0) 1]
    | 0x0F, a1 :: a0 :: q1 :: q0 :: _ => [.coils (Modbus.be16 a1 a0) (Modbus.be16 q1 q0)]
    | 0x10, a1 :: a0 :: q1 :: q0 :: _ =>
        [.holdingRegisters (Modbus.be16 a1 a0) (Modbus.be16 q1 q0)]
    | 0x14, _ :: body => fileReadProbes body
    | 0x15, _ :: body => fileWriteProbes body.length body
    | 0x16, a1 :: a0 :: _ => [.holdingRegisters (Modbus.be16 a1 a0) 1]
    | 0x17, r1 :: r0 :: rq1 :: rq0 :: w1 :: w0 :: wq1 :: wq0 :: _ =>
        [.holdingRegisters (Modbus.be16 r1 r0) (Modbus.be16 rq1 rq0),
         .holdingRegisters (Modbus.be16 w1 w0) (Modbus.be16 wq1 wq0)]
    | 0x2B, mei :: code :: o :: _ =>
        if mei.val = 0x0E ∧ code.val = 4 then [.individualObject o.val] else []
    | _, _ => []

/-- The indications a request PDU may become: what the codec reports and
the engine consumes ([APP] 4.1, 4.5, 7; [TCP] 4.4.2.2).

* A decoded request in the engine's domain is `decoded`.
* A decoded serial-line request (07, 08, 11, 12, 17) is `serialOnly`, as
  is a Diagnostics request with a reserved sub-function or bad data.
* An invalid function code, 0 or 128-255, is `invalidFunction` with the
  function byte: it is answered 01 ([TCP] 4.4.2.2).
* Any other decode error with a function code below 128 is `rejected`,
  with the engine's error and the operands of `probesOf`.
* A PDU no ADU carries (`Modbus.RequestError.unanswered`: no function
  code, or over 253 bytes) is `unusable`. -/
inductive IndicationOf (pdu : Bytes) : Indication → Prop where
  | decoded {w : Modbus.Request} {q : Request} (h : Modbus.decodeRequest pdu = .ok w)
      (hq : Request.ofWire? w = some q) : IndicationOf pdu (.decoded q)
  | serialOnly {w : Modbus.Request} (h : Modbus.decodeRequest pdu = .ok w)
      (hq : Request.ofWire? w = none) : IndicationOf pdu (.serialOnly w.functionCode)
  | serialRejected {e : Modbus.RequestError} (h : Modbus.decodeRequest pdu = .error e)
      (he : e = .reservedSubfunction ∨ ∃ sub, e = .illegalDiagnosticData sub) :
      IndicationOf pdu (.serialOnly 8)
  | invalid {fcb : Byte} {d : Bytes} (hp : pdu = fcb :: d)
      (h : Modbus.decodeRequest pdu = .error (.invalidFunctionCode fcb.val)) :
      IndicationOf pdu (.invalidFunction fcb)
  | rejected {fcb : Byte} {d : Bytes} {e : Modbus.RequestError} {e' : RequestError}
      (hp : pdu = fcb :: d) (hfc : fcb.val < 128) (h : Modbus.decodeRequest pdu = .error e)
      (he : requestErrorOf e = some e') : IndicationOf pdu (.rejected ⟨fcb.val, hfc⟩ e' (probesOf pdu))
  | unusable {e : Modbus.RequestError} (h : Modbus.decodeRequest pdu = .error e)
      (hu : e.unanswered = true) : IndicationOf pdu .unusable

/-- A serial-only indication names a serial-line function, the condition
of `Transition.serialOnly` and `Transition.busySerial`. -/
theorem IndicationOf.serialOnly_listed {pdu : Bytes} {fc : Nat}
    (h : IndicationOf pdu (.serialOnly fc)) : fc ∈ [7, 8, 11, 12, 17] := by
  cases h with
  | serialOnly _ hq => simpa [Modbus.serialLineOnlyCodes] using Request.ofWire?_eq_none hq
  | serialRejected => simp

/-- An invalid-function indication carries a byte no request has, the
condition of `Transition.invalidFunction` and `Transition.busyInvalid`
([APP] 4.1). -/
theorem IndicationOf.invalid_code {pdu : Bytes} {fcb : Byte}
    (h : IndicationOf pdu (.invalidFunction fcb)) : fcb.val = 0 ∨ 128 ≤ fcb.val := by
  cases h with
  | invalid hp hd =>
    obtain ⟨fcb', d', hp', -, hv⟩ := Modbus.Interface.decodeRequest_error_invalid hd
    rw [hp] at hp'
    cases hp'
    exact hv

/-- One deterministic classification, the one a codec adapter can use. -/
def indicationOf (pdu : Bytes) : Indication :=
  match pdu, Modbus.decodeRequest pdu with
  | _, .ok w => (Request.ofWire? w).elim (.serialOnly w.functionCode) .decoded
  | [], .error _ => .unusable
  | fcb :: _, .error (.invalidFunctionCode _) => .invalidFunction fcb
  | fcb :: _, .error e =>
    match requestErrorOf e with
    | some e' =>
        if h : fcb.val < 128 then .rejected ⟨fcb.val, h⟩ e' (probesOf pdu) else .unusable
    | none => if e.unanswered then .unusable else .serialOnly 8

theorem indicationOf_sound (pdu : Bytes) : IndicationOf pdu (indicationOf pdu) := by
  cases pdu with
  | nil =>
    have h : Modbus.decodeRequest [] = .error .empty := rfl
    simp only [indicationOf, h]
    exact .unusable h rfl
  | cons fcb d =>
    cases h : Modbus.decodeRequest (fcb :: d) with
    | ok w =>
      simp only [indicationOf, h]
      cases hq : Request.ofWire? w with
      | none => exact .serialOnly h hq
      | some q => exact .decoded h hq
    | error e =>
      cases e
      all_goals simp only [indicationOf, h, requestErrorOf, Modbus.RequestError.unanswered,
        ite_true, ite_false, Bool.false_eq_true]
      all_goals first
        | exact .unusable h rfl
        | exact .serialRejected h (Or.inl rfl)
        | exact .serialRejected h (Or.inr ⟨_, rfl⟩)
        | (obtain ⟨fcb', d', hp, hn, -⟩ := Modbus.Interface.decodeRequest_error_invalid h
           cases hp
           subst hn
           exact .invalid rfl h)
        | (by_cases hfc : fcb.val < 128
           · simp only [hfc, dite_true]
             exact .rejected rfl hfc h rfl
           · exfalso
             rcases Modbus.Interface.decodeRequest_error_highBit (by omega) h with he | he <;>
               cases he)

/-- The envelope of an ADU's header around a payload ([TCP] 3.1.3). -/
def EnvelopeOf {α : Type} (a : Modbus.Adu) (x : α) (env : Envelope α) : Prop :=
  env.transactionId.val = a.transactionId ∧ env.protocolId.val = a.protocolId ∧
  env.unitId = a.unitId ∧ env.pdu = x

/-- A 16-bit header field. -/
def field16 (n : Nat) : Fin 65536 := ⟨n % 65536, Nat.mod_lt _ (by decide)⟩

/-- The envelope built from an ADU's header. -/
def envelopeOf {α : Type} (a : Modbus.Adu) (x : α) : Envelope α :=
  ⟨field16 a.transactionId, field16 a.protocolId, a.unitId, x⟩

theorem envelopeOf_sound {α : Type} {a : Modbus.Adu} (x : α) (h : a.WellFormed) :
    EnvelopeOf a x (envelopeOf a x) :=
  ⟨Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2.1, rfl, rfl⟩

/-- A request ADU read on a server connection, as the `indication`
input ([TCP] 4.4.2.2). -/
def ServerInbound (a : Modbus.Adu) (env : Envelope Indication) : Prop :=
  ∃ ind, IndicationOf a.pdu ind ∧ EnvelopeOf a ind env

theorem indicationWith_sound {a : Modbus.Adu} (h : a.WellFormed) :
    ServerInbound a (envelopeOf a (indicationOf a.pdu)) :=
  ⟨_, indicationOf_sound a.pdu, envelopeOf_sound _ h⟩

/-! ### Reading responses -/

/-- The engine's error for a protocol response error: an unexpected
function code stays one; every other cause is an incorrect format
([TCP] 4.4.1.3). -/
def responseErrorOf : Modbus.ResponseError → ResponseError
  | .unexpectedFunctionCode => .unexpectedFunctionCode
  | _ => .incorrectFormat

/-- A response PDU read against the request it answers ([APP] 6, 7;
[TCP] 4.4.1.3). -/
def responseOf (q : Request) (pdu : Bytes) : Except ResponseError Response :=
  match Modbus.decodeResponse q.toWire pdu with
  | .ok r => match Response.ofWire? r with
    | some r' => .ok r'
    | none => .error .incorrectFormat
  | .error e => .error (responseErrorOf e)

/-- The request a response on `conn` with identifier `tid` answers: a
pending request that has been handed to TCP (`Matches`). -/
def pendingRequest (s : State) (conn : Nat) (tid : Fin 65536) : Option Request :=
  (s.pending.find? (fun p => p.connection == conn && p.tid == tid && p.everSent)).map Pending.req

theorem pendingRequest_sound {s : State} {conn : Nat} {tid : Fin 65536} {q : Request}
    (h : pendingRequest s conn tid = some q) : ∃ p ∈ s.pending, Matches p conn tid ∧ p.req = q := by
  unfold pendingRequest at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hp
  have hpred := List.find?_some hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact ⟨p, hmem, ⟨hpred.1.1, hpred.1.2, hpred.2⟩, rfl⟩

theorem pendingRequest_complete {s : State} {conn : Nat} {tid : Fin 65536}
    (h : ∃ p ∈ s.pending, Matches p conn tid) : (pendingRequest s conn tid).isSome := by
  obtain ⟨p, hp, hc, ht, he⟩ := h
  unfold pendingRequest
  rw [Option.isSome_map]
  apply List.find?_isSome.mpr
  exact ⟨p, hp, by simp [hc, ht, he]⟩

/-- A response ADU read on a client connection, as the `response` input
([TCP] 4.4.1.3). It is read against the pending request it answers. With
none pending the engine discards it (`Transition.unmatched`), so its
payload is free. -/
def ClientInbound (s : State) (conn : Nat) (a : Modbus.Adu)
    (env : Envelope (Except ResponseError Response)) : Prop :=
  ∃ x, EnvelopeOf a x env ∧ ∀ q, pendingRequest s conn env.transactionId = some q → x = responseOf q a.pdu

/-- The adapter's reading of a response. -/
def responseWith (s : State) (conn : Nat) (a : Modbus.Adu) : Envelope (Except ResponseError Response) :=
  envelopeOf a ((pendingRequest s conn (field16 a.transactionId)).elim (.error .incorrectFormat)
    (fun q => responseOf q a.pdu))

theorem responseWith_sound (s : State) (conn : Nat) {a : Modbus.Adu} (h : a.WellFormed) :
    ClientInbound s conn a (responseWith s conn a) := by
  refine ⟨_, envelopeOf_sound _ h, fun q hq => ?_⟩
  simp only [responseWith, envelopeOf] at hq ⊢
  rw [hq]; rfl

/-! ### Writing -/

/-- The ADU of a queued output around a PDU ([TCP] 3.1.3, 4.4.1.2,
4.4.2.5): its header fields, which the engine set. -/
def _root_.Spec.TcpOutput.adu (out : TcpOutput) (pdu : Bytes) : Modbus.Adu :=
  match out with
  | .request _ _ _ _ env => ⟨env.transactionId.val, env.protocolId.val, env.unitId, pdu⟩
  | .response _ _ env => ⟨env.transactionId.val, env.protocolId.val, env.unitId, pdu⟩

/-- The PDUs a queued output may carry. A request: an encoding of it,
with zero Write Multiple Coils padding whenever one has it ([APP] 6.11).
A normal response: a valid answer to every request it can answer, and it
answers one. An exception response: its two bytes ([APP] 4.1, 7). -/
def OutboundPdu : TcpOutput → Bytes → Prop
  | .request _ _ _ _ env, b =>
      Modbus.EncodesRequest env.pdu.toWire b ∧
      ((∃ b', Modbus.EncodesRequest env.pdu.toWire b' ∧ Modbus.RequestPaddingZero b') →
        Modbus.RequestPaddingZero b)
  | .response _ _ env, b =>
      match env.pdu with
      | .normal r =>
          (∃ q, Modbus.EncodesResponse q (.normal r.toWire) b) ∧
          ∀ q, (∃ b', Modbus.EncodesResponse q (.normal r.toWire) b') →
            Modbus.EncodesResponse q (.normal r.toWire) b
      | .exception fc code => 0x80 ≤ fc ∧ fc < 0x100 ∧ b = exceptionPdu fc code

/-- The bytes of a queued output, handed to TCP management on
`out.connection` ([TCP] 3.1.3, 4.2.1.1 rule 6: one ADU per output). -/
def OutboundBytes (out : TcpOutput) (w : Bytes) : Prop :=
  ∃ b, OutboundPdu out b ∧ Modbus.EncodesAdu (out.adu b) w

/-- The adapter's writing, from a protocol codec. -/
def encodeWith (c : Codec) (out : TcpOutput) : Option Bytes :=
  let pdu := match out with
    | .request _ _ _ _ env => c.encodeRequest env.pdu.toWire
    | .response _ _ env => c.encodeResponse env.pdu.toWire
  pdu.bind fun b => c.encodeAdu (out.adu b)


theorem encodeWith_sound {c : Codec} (h : CodecObligations c) {out : TcpOutput} {w : Bytes}
    (he : encodeWith c out = some w) : OutboundBytes out w := by
  unfold encodeWith at he
  obtain ⟨b, hb, hw⟩ := Option.bind_eq_some_iff.mp he
  refine ⟨b, ?_, h.encodeAduSound _ _ hw⟩
  cases out with
  | request key attempt conn remote env =>
    exact ⟨h.encodeRequestSound _ _ hb, h.encodeRequestPadding _ _ hb⟩
  | response slot conn env =>
    simp only [OutboundPdu]
    cases hr : env.pdu with
    | normal r =>
      simp only [hr, Response.toWire] at hb
      exact h.encodeNormalSound _ _ hb
    | exception fc code =>
      simp only [hr, Response.toWire] at hb
      exact h.encodeExceptionSound _ _ _ hb

theorem encodeWith_complete {c : Codec} (h : CodecObligations c) {out : TcpOutput}
    (hw : ∃ w, OutboundBytes out w) : (encodeWith c out).isSome := by
  obtain ⟨w, b, hb, _⟩ := hw
  have adu : ∀ b0 : Bytes, 1 ≤ b0.length → b0.length ≤ Modbus.maxPduLength →
      (c.encodeAdu (out.adu b0)).isSome := fun b0 h1 h2 =>
    h.encodeAduComplete _ (by cases out <;> exact ⟨Fin.isLt _, Fin.isLt _, h1, h2⟩)
  unfold encodeWith
  cases out with
  | request key attempt conn remote env =>
    obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp (h.encodeRequestComplete _ ⟨b, hb.1⟩)
    have hl := h.encodeRequest_length hb0
    simp only [hb0, Option.bind_some]
    exact adu b0 hl.1 hl.2
  | response slot conn env =>
    cases hr : env.pdu with
    | normal r =>
      simp only [OutboundPdu, hr] at hb
      obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp
        (h.encodeNormalComplete _ (hb.1.elim fun q hq => ⟨q, b, hq⟩))
      obtain ⟨q, hq⟩ := (h.encodeNormalSound _ _ hb0).1
      have hl := Modbus.Interface.decodeResponse_length hq
      simp only [hr, Response.toWire, hb0, Option.bind_some]
      exact adu b0 hl.1 hl.2
    | exception fc code =>
      simp only [OutboundPdu, hr] at hb
      obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp
        (h.encodeExceptionComplete fc code hb.1 hb.2.1)
      obtain ⟨-, -, rfl⟩ := h.encodeExceptionSound _ _ _ hb0
      simp only [hr, Response.toWire, hb0, Option.bind_some]
      exact adu (exceptionPdu fc code) (by simp [exceptionPdu]) (by simp [exceptionPdu, Modbus.maxPduLength])

/-! ### Application demands -/

/-- What the application asks of the client side ([TCP] 4.4.1.2; [APP]
6.21 for a stream). It carries no transaction identifier: the engine
chooses one (the prose INTERFACE: identifiers "are engine choices subject
to `FreeTid`"). -/
inductive Demand where
  | submit (demand connection : Nat) (unit : Byte) (target : UnitTarget) (q : Request)
  | startStream (demand connection : Nat) (unit : Byte) (target : UnitTarget)
      (code : ReadDevIdCode)

def Demand.connection : Demand → Nat
  | .submit _ conn _ _ _ | .startStream _ conn _ _ _ => conn

/-- The input a demand becomes once the engine picks `tid`. -/
def Demand.input : Demand → Fin 65536 → Input
  | .submit d conn unit target q, tid => .submit d conn tid unit target q
  | .startStream d conn unit target code, tid => .startStream d conn tid unit target code

/-- An input the transition relation allows at a state. -/
def Enabled (c : Config) (s : State) (i : Input) : Prop := ∃ o t, Transition c s i o t

/-- Every demand is answered, given a free identifier: it is sent, or it
gets a negative confirmation (invalid, no transaction, closed). Output
exhaustion also gives the API busy refusal [TCP 4.4.1.2, 4.3.2]. -/
theorem Demand.enabled (c : Config) (s : State) (dm : Demand) (tid : Fin 65536)
    (fresh : FreeTid s dm.connection tid) : Enabled c s (dm.input tid) := by
  cases dm with
  | submit d conn unit target q =>
    by_cases live : Open s conn .client
    · by_cases bad : ¬q.Valid ∨ ¬UnitIdOk target unit ∨ q.isStream = true ∨
          q.functionCode ∈ [7, 8, 11, 12, 17]
      · exact ⟨_, _, .invalid s d conn tid unit target q live bad⟩
      · by_cases room : s.pending.length < c.clientLimit ∧ TcpRoom c s
        · simp only [not_or, not_not, Bool.not_eq_true] at bad
          obtain ⟨hv, hu, hs, ht⟩ := bad
          exact ⟨_, _, .submit s d conn tid unit target q live hv hu hs ht room fresh⟩
        · exact ⟨_, _, .full s d conn tid unit target q live (by
            by_cases h : s.pending.length < c.clientLimit
            · exact Or.inr (fun ht => room ⟨h, ht⟩)
            · exact Or.inl (by omega))⟩
    · exact ⟨_, _, .submitClosed s d conn tid unit target q live⟩
  | startStream d conn unit target code =>
    by_cases live : Open s conn .client
    · by_cases bad : code = .specific ∨ ¬UnitIdOk target unit
      · exact ⟨_, _, .streamInvalid s d conn tid unit target code live bad⟩
      · by_cases room : s.pending.length < c.clientLimit ∧ TcpRoom c s
        · simp only [not_or, not_not] at bad
          exact ⟨_, _, .startStream s d conn tid unit target code live bad.1 bad.2 room fresh⟩
        · exact ⟨_, _, .streamFull s d conn tid unit target code live (by
            by_cases h : s.pending.length < c.clientLimit
            · exact Or.inr (fun ht => room ⟨h, ht⟩)
            · exact Or.inl (by omega))⟩
    · exact ⟨_, _, .streamClosed s d conn tid unit target code live⟩

/-- A decoded indication is in the engine's domain, as
`Transition.accept`, `Transition.unsupported` and `Transition.busyDecoded`
assume ([APP] 4.1, 4.4, 6). -/
theorem IndicationOf.decoded_valid {pdu : Bytes} {q : Request}
    (h : IndicationOf pdu (.decoded q)) : q.Valid := by
  cases h with
  | decoded hd hq => exact Modbus.Interface.decodeRequest_valid hd hq

/-- With output room [TCP 4.3.2], an indication is taken, except a rejected request whose
static address error carries no operand that fails on the device: the
engine then has no exception to send ([APP] 4.5, 7, code 02). -/
theorem indication_enabled (c : Config) (s : State) (conn : Nat) (env : Envelope Indication)
    (outputRoom : TcpRoom c s)
    (hv : ∀ q, env.pdu = .decoded q → q.Valid)
    (hs : ∀ fc, env.pdu = .serialOnly fc → fc ∈ [7, 8, 11, 12, 17])
    (hi : ∀ fcb, env.pdu = .invalidFunction fcb → fcb.val = 0 ∨ 128 ≤ fcb.val)
    (hp : ∀ fc probes, env.pdu = .rejected fc .addressOutOfRange probes →
      ∃ p ∈ probes, ¬ProbeOk s.data p) :
    Enabled c s (.indication conn env) := by
  obtain ⟨tid, pid, unit, ind⟩ := env
  by_cases live : Open s conn .server
  · by_cases hpid : pid = 0
    · subst hpid
      by_cases full : c.serverLimit ≤ s.slots.length
      · cases ind with
        | decoded q => exact ⟨_, _, .busyDecoded s conn tid unit q live (hv q rfl) full outputRoom⟩
        | rejected fc reason probes =>
          exact ⟨_, _, .busyRejected s conn tid unit fc reason probes live full outputRoom⟩
        | serialOnly fc => exact ⟨_, _, .busySerial s conn tid unit fc live (hs fc rfl) full outputRoom⟩
        | invalidFunction fcb =>
          exact ⟨_, _, .busyInvalid s conn tid unit fcb live (hi fcb rfl) full outputRoom⟩
        | unusable => exact ⟨_, _, .unusableDiscard s conn tid unit live outputRoom⟩
      · have room : s.slots.length < c.serverLimit := by omega
        cases ind with
        | decoded q =>
          by_cases ok : Supported c.caps q ∧ s.wrongStateFor q.functionCode = false
          · exact ⟨_, _, .accept s conn tid unit q live (hv q rfl) room ok.1 ok.2 outputRoom⟩
          · have bad : ¬Supported c.caps q ∨ s.wrongStateFor q.functionCode = true := by
              by_cases hsup : Supported c.caps q
              · exact Or.inr (by simpa [hsup] using ok)
              · exact Or.inl hsup
            exact ⟨_, _, .unsupported s conn tid unit q live (hv q rfl) room bad outputRoom⟩
        | rejected fc reason probes =>
          by_cases allowed : FunctionAllowed c s fc.val reason
          · have : ∃ code, SyntaxRefusal s.data reason probes code := by
              cases reason with
              | addressOutOfRange =>
                obtain ⟨p, hp1, hp2⟩ := hp fc probes rfl
                exact ⟨2, rfl, p, hp1, hp2⟩
              | reservedMeiType => exact ⟨1, rfl⟩
              | unassignedFunctionCode => exact ⟨1, rfl⟩
              | reservedFunctionCode => exact ⟨1, rfl⟩
              | responseTooLong => exact ⟨3, Or.inl rfl⟩
              | _ => exact ⟨3, rfl⟩
            obtain ⟨code, hcode⟩ := this
            exact ⟨_, _, .rejected s conn tid unit fc reason probes code live room allowed hcode outputRoom⟩
          · exact ⟨_, _, .rejectedUnsupported s conn tid unit fc reason probes live room allowed outputRoom⟩
        | serialOnly fc => exact ⟨_, _, .serialOnly s conn tid unit fc live (hs fc rfl) room outputRoom⟩
        | invalidFunction fcb =>
          exact ⟨_, _, .invalidFunction s conn tid unit fcb live (hi fcb rfl) room outputRoom⟩
        | unusable => exact ⟨_, _, .unusableDiscard s conn tid unit live outputRoom⟩
    · exact ⟨_, _, .wrongProtocol s conn ⟨tid, pid, unit, ind⟩ live hpid outputRoom⟩
  · exact ⟨_, _, .closedIndication s conn ⟨tid, pid, unit, ind⟩ live outputRoom⟩

/-- With output room [TCP 4.3.2], an indication the codec allows is taken,
with the static-address exception of `indication_enabled` [APP 4.5, 7]. -/
theorem ServerInbound.enabled (c : Config) (s : State) (conn : Nat) {a : Modbus.Adu}
    {env : Envelope Indication} (h : ServerInbound a env)
    (outputRoom : TcpRoom c s)
    (hp : ∀ fc probes, env.pdu = .rejected fc .addressOutOfRange probes →
      ∃ p ∈ probes, ¬ProbeOk s.data p) :
    Enabled c s (.indication conn env) := by
  obtain ⟨ind, hind, -, -, -, hpdu⟩ := h
  refine indication_enabled c s conn env outputRoom (fun q hq => ?_) (fun fc hf => ?_)
    (fun fcb hf => ?_) hp
  · rw [hpdu] at hq; subst hq; exact hind.decoded_valid
  · rw [hpdu] at hf; subst hf; exact hind.serialOnly_listed
  · rw [hpdu] at hf; subst hf; exact hind.invalid_code

/-! ### The engine's server refines the protocol's

Stated properties, for the proofs to meet. The protocol's server is
`Modbus.ServerStep`: after the MBAP check, 06 when no transaction is free,
else `Modbus.RegularStep` ([TCP] 4.4.2.2). -/

/-- A protocol server that shows the engine's function support, device
state and transactions in use. The engine is no gateway, serves no
serial-line function, and is never in Listen Only Mode, a serial-line
state ([APP] 6.8.1). -/
def ServerView (c : Config) (s : State) (ps : Modbus.Server) : Prop :=
  (∀ fc, ps.caps.supportsFunction fc =
    (c.caps.supportsFunction fc && decide (fc ∉ [7, 8, 11, 12, 17]))) ∧
  ps.caps.supportsMei 0x0D = c.caps.supportsCanopen ∧
  ps.caps.supportsMei 0x0E = c.caps.supportsIdentification ∧
  ps.caps.isGateway = false ∧ ps.caps.maxServerTransactions = c.serverLimit ∧
  ps.openTransactions = s.slots.length ∧ ps.wrongStateFor = s.wrongStateFor ∧
  ps.comm.listenOnly = false

/-- The step answered the indication with the exception `fc`, `code`: a
busy reply in the output queue, or a refused transaction ready to send
([TCP] 4.4.2.2, 4.4.2.5). -/
def RepliedException (s t : State) (conn : Nat) (env : Envelope Indication)
    (fc : Nat) (code : Byte) : Prop :=
  t.tcp = s.tcp ++
    [responseOutput none conn env.transactionId env.unitId (.exception fc code)] ∨
  ∃ key, t.slots = s.slots ++
    [⟨key, conn, env.transactionId, env.unitId, .ready (.exception fc code)⟩]

/-- Every exception the engine gives a request ADU at once is the
protocol server's: 06 exactly when no transaction is free, else the code
of `Modbus.RegularStep` (01 for an invalid, unassigned, reserved or
unsupported function code, then 03, then 02), with the request's function
byte and its most significant bit set ([APP] 4.1, 4.5, 7; [TCP] 4.4.2.2). -/
def RefusalRefines (c : Config) : Prop :=
  ∀ (s t : State) (ps : Modbus.Server) (conn : Nat) (a : Modbus.Adu)
    (env : Envelope Indication) (fc : Nat) (code : Byte),
    a.WellFormed → ServerInbound a env → ServerView c s ps →
    Transition c s (.indication conn env) .none t →
    RepliedException s t conn env fc code →
    ∃ fcb d x, a.pdu = fcb :: d ∧ fc = (Modbus.exceptionFcByte fcb).val ∧ code = x.toByte ∧
      if c.serverLimit ≤ s.slots.length then x = Modbus.ExceptionCode.serverDeviceBusy
      else Modbus.RegularStep ps a.pdu ps (.exception x)

/-- No request ADU with the MODBUS protocol identifier is dropped: on an
open server connection it gets an exception at once or its service is
invoked ([TCP] 4.4.2.2: only a wrong Protocol Identifier or an MBAP error
discards an indication). -/
def IndicationAnswered (c : Config) : Prop :=
  ∀ (s t : State) (conn : Nat) (a : Modbus.Adu) (env : Envelope Indication),
    a.WellFormed → a.protocolId = 0 → ServerInbound a env → Open s conn .server →
    Transition c s (.indication conn env) .none t →
    (∃ fc code, RepliedException s t conn env fc code) ∨
    ∃ key q, t.backend = s.backend ++ [⟨key, conn, q⟩]

/-- A response is always taken: discarded, confirmed or failed
([TCP] 4.4.1.3). -/
theorem response_enabled (c : Config) (s : State) (conn : Nat)
    (env : Envelope (Except ResponseError Response)) : Enabled c s (.response conn env) := by
  obtain ⟨tid, pid, unit, x⟩ := env
  by_cases live : Open s conn .client
  · by_cases hm : ∃ p ∈ s.pending, Matches p conn tid
    · obtain ⟨p, hp, hmat⟩ := hm
      by_cases hpid : pid = 0
      · subst hpid
        cases x with
        | ok r =>
          by_cases good : Confirms s p unit r
          · exact ⟨_, _, .response s conn tid unit p r live hp hmat good⟩
          · exact ⟨_, _, .badResponse s conn tid unit p r live hp hmat good⟩
        | error err => exact ⟨_, _, .codecResponseError s conn tid unit p err live hp hmat⟩
      · exact ⟨_, _, .responseProtocol s conn ⟨tid, pid, unit, x⟩ p live hp hmat hpid⟩
    · exact ⟨_, _, .unmatched s conn ⟨tid, pid, unit, x⟩ live
        (fun p hp hmat => hm ⟨p, hp, hmat⟩)⟩
  · exact ⟨_, _, .closedResponse s conn ⟨tid, pid, unit, x⟩ live⟩

/-! ### The engine API and its obligations -/

/-- The engine's own steps (the prose INTERFACE: "Retry, continuation,
response scheduling and parameter error processing are internal engine
steps, represented as explicit inputs"). -/
def _root_.Spec.Input.isInternal : Input → Bool
  | .retry .. | .continueStream .. | .queueResponse _ | .processError .. => true
  | _ => false

/-- A Modbus TCP engine as a Rust crate offers it, over its own state `σ`.

* `start` makes the engine for the device's initial data; `step` takes
  one input and returns the observation (non-`none` only for a drain);
  `view` reads the state as the spec's `State`.
* `freshTid` picks the identifier for a demand on a connection
  (`Demand.input`); `internal` offers the engine's next own step, if any.
* `indication`, `response` and `encode` are the reading and writing
  around the codec: an ADU from a server connection's stream reader, an
  ADU from a client connection's, and the bytes of a drained output. -/
structure Engine (σ : Type) where
  start : DataModel → σ
  step : σ → Input → Observation × σ
  view : σ → State
  freshTid : σ → Nat → Fin 65536
  internal : σ → Option Input
  indication : Modbus.Adu → Envelope Indication
  response : σ → Nat → Modbus.Adu → Envelope (Except ResponseError Response)
  encode : TcpOutput → Option Bytes

variable {σ : Type}

/-- The states an engine reaches from well-formed initial data by
enabled inputs. -/
inductive Engine.Reachable (c : Config) (e : Engine σ) : σ → Prop where
  | start (data : DataModel) (h : data.WellFormed c.caps.supportsIdentification) :
      Engine.Reachable c e (e.start data)
  | step (s : σ) (i : Input) (hs : Engine.Reachable c e s) (hi : Enabled c (e.view s) i) :
      Engine.Reachable c e (e.step s i).2

/-- A run of the engine: it starts on well-formed data and each input is
enabled where it is taken. -/
structure Engine.Trace (c : Config) (e : Engine σ) (data : DataModel) (states : Nat → σ)
    (inputs : Nat → Input) : Prop where
  wellFormed : data.WellFormed c.caps.supportsIdentification
  start : states 0 = e.start data
  enabled : ∀ n, Enabled c (e.view (states n)) (inputs n)
  step : ∀ n, states (n + 1) = (e.step (states n) (inputs n)).2

/-- The driver takes the engine's offered step infinitely often, or the
engine stops offering one (as `ConsumersFair` does for the queues). -/
def Engine.InternalFair (e : Engine σ) (states : Nat → σ) (inputs : Nat → Input) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ (e.internal (states m) = none ∨ e.internal (states m) = some (inputs m))

/-! ### The layer below: a connection's received bytes

The protocol layer delivers admitted complete ADUs once, in stream order,
without requiring another network arrival for buffered work [TCP 3.1.2].
Full output stops consumption; unconsumed bytes stay in TCP, not in an
unbounded engine buffer [TCP 4.1, 4.3.2]. `Engine.Read` states what
the driver of one connection feeds the engine when bytes arrive. The
bytes are framed by `Modbus.Interface.readStream`; each complete ADU
becomes one input, in stream order (`Engine.feed`); the incomplete tail
waits for the next read. After a frame error the driver feeds what
`FrameErrorInput` allows and reads nothing more from that connection,
since the Length field is the stream's only message boundary. -/

/-- The `indication` for a header the stream reader refused: its fields
around `unusable` ([TCP] 4.4.2.2 figure 16, "Error on MBAP" then "MB
Indication discarded"; the engine discards it, `Transition.unusableDiscard`). -/
def unusableEnvelope (h : Header) : Envelope Indication :=
  ⟨field16 h.transactionId, field16 h.protocolId, h.unitId, .unusable⟩

/-- What a connection's driver may feed after a frame error. On a server
connection, the `unusable` indication of the refused header, which the
engine discards ([TCP] figure 16). On a client connection there is no
response to feed, and neither document defines one: the driver feeds
nothing, or reports the connection closed. No later byte of either
connection can be framed, so its driver reads nothing more. -/
inductive FrameErrorInput (conn : Nat) (h : Header) : Role → Option Input → Prop where
  | serverUnusable : FrameErrorInput conn h .server (some (.indication conn (unusableEnvelope h)))
  | clientClose : FrameErrorInput conn h .client (some (.close conn))
  | clientDiscard : FrameErrorInput conn h .client none

/-- A connection's receive side: the bytes received and not yet framed,
or stopped after a frame error. -/
inductive RecvBuffer where
  | bytes (b : Bytes)
  | stopped
  deriving DecidableEq

/-- The input for an ADU read on a connection: an `indication` on a
server connection ([TCP] 4.4.2.2), a `response` read against the
engine's current state on a client connection ([TCP] 4.4.1.3). -/
def Engine.inbound (e : Engine σ) (role : Role) (conn : Nat) (s : σ) (a : Modbus.Adu) : Input :=
  match role with
  | .server => .indication conn (e.indication a)
  | .client => .response conn (e.response s conn a)

/-- The engine after it takes one input per ADU, in order. -/
def Engine.feed (e : Engine σ) (role : Role) (conn : Nat) : σ → List Modbus.Adu → σ
  | s, [] => s
  | s, a :: rest => e.feed role conn (e.step s (e.inbound role conn s a)).2 rest

/-- Room to read one more ADU on a connection. A request can start a server
transaction or queue a reply, so a server connection reads only when
`TcpRoom` admits new work. A response releases its transaction and queues
application confirmations. A client drains those confirmations before
reading another response, so an adversarial stream cannot accumulate page
confirmations while its application is stalled. Bytes remain in TCP;
no response or confirmation is discarded. The TCP output queue also has room
[TCP 4.1, 4.3.2, 4.4.1.3]. -/
def ReadRoom (c : Config) (role : Role) (s : State) : Prop :=
  match role with
  | .server => TcpRoom c s
  | .client => s.tcp.length < c.tcpLimit ∧ s.confirmations = []

/-- Admission is checked again after each ADU, including coalesced ADUs.
No batch can read past output capacity [TCP 3.1.2, 4.1, 4.3.2]. -/
def Engine.FeedRoom (c : Config) (e : Engine σ) (role : Role) (conn : Nat) :
    σ → List Modbus.Adu → Prop
  | _, [] => True
  | s, a :: rest => ReadRoom c role (e.view s) ∧
      e.FeedRoom c role conn (e.step s (e.inbound role conn s a)).2 rest

/-- The engine after an optional last input. -/
def Engine.stepOpt (e : Engine σ) (s : σ) : Option Input → σ
  | none => s
  | some i => (e.step s i).2

/-- One admitted read: `more` contains only bytes actually consumed from
TCP. Each ADU needs output room; an incomplete tail is retained. Blocked
and stopped reads consume no bytes [TCP 3.1.2, 4.1, 4.3.2]. -/
inductive Engine.Read (c : Config) (e : Engine σ) (role : Role) (conn : Nat) :
    σ → RecvBuffer → Bytes → σ → RecvBuffer → Prop where
  | stopped (s : σ) : e.Read c role conn s .stopped [] s .stopped
  | blocked (s : σ) (buf : RecvBuffer) (full : ¬ReadRoom c role (e.view s)) :
      e.Read c role conn s buf [] s buf
  | needMore (s : σ) (buf more : Bytes) (adus : List Modbus.Adu) (rest : Bytes)
      (room : ReadRoom c role (e.view s)) (admitted : e.FeedRoom c role conn s adus)
      (tailRoom : rest = [] ∨ ReadRoom c role (e.view (e.feed role conn s adus)))
      (h : readStream (buf ++ more) = (adus, .needMore rest)) :
      e.Read c role conn s (.bytes buf) more (e.feed role conn s adus) (.bytes rest)
  | error (s : σ) (buf more : Bytes) (adus : List Modbus.Adu) (fe : Modbus.FrameError)
      (hd : Header) (i : Option Input)
      (room : ReadRoom c role (e.view s)) (admitted : e.FeedRoom c role conn s adus)
      (errorRoom : ReadRoom c role (e.view (e.feed role conn s adus)))
      (h : readStream (buf ++ more) = (adus, .error fe hd)) (hi : FrameErrorInput conn hd role i) :
      e.Read c role conn s (.bytes buf) more (e.stepOpt (e.feed role conn s adus) i) .stopped

/-- A receive buffer as a driver keeps it: stopped, or bytes that hold no
complete ADU. A read consumes from TCP only the ADUs it admits, so every
complete ADU it buffers has been fed and only an incomplete tail is kept
[TCP 3.1.2, 4.1, 4.3.2] (`Engine.Read.incomplete`). -/
def RecvBuffer.Incomplete : RecvBuffer → Prop
  | .bytes b => Modbus.decodeFrame b = .needMore
  | .stopped => True

/-- A driver consumes an admitted prefix and leaves the suffix in TCP,
outside engine storage. It stops only at backpressure or a frame error,
and resumes buffered work without another network arrival [TCP 3.1.2,
4.1, 4.3.2]. It starts from an incomplete buffer, the only kind a read
leaves (`Engine.Read.incomplete`). The result is state, incomplete
buffer, unconsumed bytes. -/
def Engine.Driver (c : Config) (e : Engine σ) (role : Role) (conn : Nat)
    (read : σ → RecvBuffer → Bytes → σ × RecvBuffer × Bytes) : Prop :=
  ∀ s buf more, buf.Incomplete → let result := read s buf more
    ∃ taken, more = taken ++ result.2.2 ∧
      e.Read c role conn s buf taken result.1 result.2.1 ∧
      (result.2.2 = [] ∨ ¬ReadRoom c role (e.view result.1) ∨ result.2.1 = .stopped)

/-- What an engine implementation proves. The spec side owns this
structure; provers never edit it. -/
structure EngineObligations (c : Config) (e : Engine σ) : Prop where
  /-- A fresh engine is `initial` ([TCP] 4.2.1: connections are inputs). -/
  start : ∀ data, data.WellFormed c.caps.supportsIdentification →
    e.view (e.start data) = initial data
  /-- Every enabled input at a reachable state is one transition. -/
  step : ∀ s i, e.Reachable c s → Enabled c (e.view s) i →
    Transition c (e.view s) i (e.step s i).1 (e.view (e.step s i).2)
  /-- The identifier for a demand is free on its connection ([TCP]
  4.4.1.2), so `Demand.enabled` applies. -/
  freshTid : ∀ s conn, e.Reachable c s → FreeTid (e.view s) conn (e.freshTid s conn)
  /-- The engine offers only its own steps, and only enabled ones. -/
  internal : ∀ s i, e.Reachable c s → e.internal s = some i →
    i.isInternal = true ∧ Enabled c (e.view s) i
  /-- Under fair queue consumers and a fair driver, queued work progresses
  ([TCP] 4.4 figures 11-17; `Progress`). -/
  progress : ∀ data states inputs, e.Trace c data states inputs →
    ConsumersFair (fun n => e.view (states n)) inputs → e.InternalFair states inputs →
    Progress c (fun n => e.view (states n))
  /-- A request ADU becomes an indication the codec allows. -/
  indication : ∀ a, a.WellFormed → ServerInbound a (e.indication a)
  /-- A response ADU is read against the request it answers. -/
  response : ∀ s conn a, a.WellFormed → ClientInbound (e.view s) conn a (e.response s conn a)
  /-- The bytes of an output are its ADU. -/
  encodeSound : ∀ out w, e.encode out = some w → OutboundBytes out w
  /-- An output that has bytes gets them. -/
  encodeComplete : ∀ out, (∃ w, OutboundBytes out w) → (e.encode out).isSome

/-- An implementation's runs are the spec's runs, and they conform. -/
theorem EngineObligations.conforms {c : Config} {e : Engine σ} (h : EngineObligations c e)
    {data : DataModel} {states : Nat → σ} {inputs : Nat → Input}
    (ht : e.Trace c data states inputs) (hf : e.InternalFair states inputs) :
    Conforms c (fun n => e.view (states n)) inputs (fun n => (e.step (states n) (inputs n)).1) := by
  have reach : ∀ n, e.Reachable c (states n) := by
    intro n
    induction n with
    | zero => rw [ht.start]; exact .start data ht.wellFormed
    | succ n ih => rw [ht.step n]; exact .step _ _ ih (ht.enabled n)
  refine ⟨⟨⟨data, by simp only [ht.start, h.start data ht.wellFormed], ht.wellFormed⟩,
    fun n => ?_⟩, fun hc => h.progress data states inputs ht hc hf⟩
  have := h.step _ _ (reach n) (ht.enabled n)
  simp only [ht.step n]
  exact this

/-- A codec that meets its obligations gives the engine's reading and
writing fields: the adapters meet the four codec-facing obligations. -/
theorem adapters_sound {c : Codec} (h : CodecObligations c) :
    (∀ a, a.WellFormed → ServerInbound a (envelopeOf a (indicationOf a.pdu))) ∧
    (∀ s conn a, a.WellFormed → ClientInbound s conn a (responseWith s conn a)) ∧
    (∀ out w, encodeWith c out = some w → OutboundBytes out w) ∧
    (∀ out, (∃ w, OutboundBytes out w) → (encodeWith c out).isSome) :=
  ⟨fun _ ha => indicationWith_sound ha, fun s conn _ ha => responseWith_sound s conn ha,
    fun _ _ he => encodeWith_sound h he, fun _ hw => encodeWith_complete h hw⟩

/-! ### Reads by the layer below -/

theorem Engine.feed_append (e : Engine σ) (role : Role) (conn : Nat) (s : σ)
    (xs ys : List Modbus.Adu) :
    e.feed role conn s (xs ++ ys) = e.feed role conn (e.feed role conn s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih _

/-- Admission composes at exactly the state reached by the first prefix
[TCP 3.1.2, 4.3.2]. -/
theorem Engine.FeedRoom.append {c : Config} {e : Engine σ} {role : Role} {conn : Nat}
    {s : σ} {xs ys : List Modbus.Adu} (hx : e.FeedRoom c role conn s xs)
    (hy : e.FeedRoom c role conn (e.feed role conn s xs) ys) :
    e.FeedRoom c role conn s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => exact hy
  | cons a xs ih => exact ⟨hx.1, ih hx.2 hy⟩

/-- Two reads feed the same ADUs, in the same order, as one read of their
bytes together: no ADU is fed twice, skipped or reordered, however the
stream is split into reads ([TCP] 3.1.2). -/
theorem Engine.Read.append {c : Config} {e : Engine σ} {role : Role} {conn : Nat} {s s1 s2 : σ}
    {b b1 b2 : RecvBuffer} {m1 m2 : Bytes}
    (h1 : e.Read c role conn s b m1 s1 b1) (h2 : e.Read c role conn s1 b1 m2 s2 b2) :
    e.Read c role conn s b (m1 ++ m2) s2 b2 := by
  have original := h1
  cases h1 with
  | stopped => simpa using h2
  | blocked => simpa using h2
  | needMore buf _ adus rest room admitted tailRoom h =>
    cases h2 with
    | blocked _ full => simpa using original
    | needMore _ _ adus2 rest2 _ admitted2 tailRoom2 h' =>
      rw [← Engine.feed_append]
      exact .needMore _ _ _ _ _ room (admitted.append admitted2)
        (by simpa [Engine.feed_append] using tailRoom2) (by
        rw [← List.append_assoc, Modbus.Interface.readStream_append_needMore h, h'])
    | error _ _ adus2 fe hd i _ admitted2 errorRoom h' hi =>
      rw [← Engine.feed_append]
      exact .error _ _ _ _ fe hd i room (admitted.append admitted2)
        (by simpa [Engine.feed_append] using errorRoom) (by
        rw [← List.append_assoc, Modbus.Interface.readStream_append_needMore h, h']) hi
  | error buf _ adus fe hd i room admitted errorRoom h hi =>
    cases h2 with
    | stopped => simpa using original
    | blocked => simpa using original

/-- An empty buffer, a connection's first, is incomplete. -/
theorem RecvBuffer.incomplete_nil : (RecvBuffer.bytes []).Incomplete := rfl

/-- A read leaves an incomplete buffer: every complete ADU it consumed has
been fed ([TCP] 3.1.2), so `Engine.Driver` covers every buffer a driver
keeps. -/
theorem Engine.Read.incomplete {c : Config} {e : Engine σ} {role : Role} {conn : Nat}
    {s s' : σ} {b b' : RecvBuffer} {more : Bytes} (hr : e.Read c role conn s b more s' b')
    (hb : b.Incomplete) : b'.Incomplete := by
  cases hr with
  | stopped => trivial
  | blocked => exact hb
  | needMore _ _ _ _ _ _ _ h => exact Modbus.Interface.readStream_needMore (by rw [h])
  | error => trivial

/-- The fact `indication_enabled` needs: a rejected
static address error carries an operand that fails on every device
([APP] 4.4, 7). -/
def AddressErrorsFail : Prop :=
  ∀ pdu fc probes, IndicationOf pdu (.rejected fc .addressOutOfRange probes) →
    ∃ p ∈ probes, ∀ m, ¬ProbeOk m p

private theorem fileReadProbes_parse (bs : Bytes) : ∀ subs,
    Modbus.parseReadSubs bs = some subs → ∀ x ∈ subs,
      AddressProbe.file x.refType x.fileNumber x.recordNumber x.recordLength ∈ fileReadProbes bs := by
  fun_induction Modbus.parseReadSubs bs with
  | case1 r f1 f0 n1 n0 l1 l0 rest ih =>
    intro subs h x hx
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih tail ht x hx)
  | case2 => intro subs h x hx; cases h; cases hx
  | case3 => intro subs h; cases h

private theorem fileWriteProbes_parse (fuel : Nat) (bs : Bytes) : ∀ subs,
    Modbus.parseWriteSubs fuel bs = some subs → ∀ x ∈ subs,
      AddressProbe.file x.refType x.fileNumber x.recordNumber x.data.length ∈
        fileWriteProbes fuel bs := by
  fun_induction Modbus.parseWriteSubs fuel bs
  all_goals intro subs h
  all_goals first
    | (cases h; done)
    | (cases h; intro x hx; cases hx)
    | (obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
       intro x hx
       rcases List.mem_cons.mp hx with rfl | hx
       · have hl := (Modbus.Interface.regsOf_spec ‹Modbus.regsOf _ = some _›).1
         simp only [List.length_take] at hl
         change _ ∈ _ :: _
         apply List.mem_cons.mpr
         left
         congr 1; dsimp only at *; omega
       · apply List.mem_cons_of_mem
         exact (‹∀ (subs : List Modbus.FileWriteSub),
           Modbus.parseWriteSubs _ _ = some subs → ∀ x ∈ subs,
             AddressProbe.file x.refType x.fileNumber x.recordNumber x.data.length ∈
               fileWriteProbes _ _›) tail ht x hx)

/-- Static address rejection always retains a failing operand, including
both spans of a read/write request and every file group [APP 4.4, 4.5,
6.14-6.17, 7]. The conclusion is independent of the device map. -/
theorem decode_address_error {pdu : Bytes}
    (h : Modbus.decodeRequest pdu = .error .addressOutOfRange) :
    ∃ p ∈ probesOf pdu, ∀ m, ¬ProbeOk m p := by
  unfold Modbus.decodeRequest at h
  split at h
  · next e fields =>
      cases h
      unfold Modbus.decodeRequestFields at fields
      simp only [Modbus.readBitsReq, Modbus.readRegsReq] at fields
      repeat' split at fields
      all_goals cases fields
  · next req fields =>
      split at h
      · cases h
      · next bad =>
          unfold Modbus.decodeRequestFields at fields
          simp only [Modbus.readBitsReq, Modbus.readRegsReq] at fields
          repeat' split at fields
          all_goals try cases fields
          all_goals simp_all [Modbus.Request.staticAddressOk]
          all_goals simp_all only [probesOf]
          all_goals first
            | (refine ⟨_, List.mem_cons_self, ?_⟩
               intro m hm
               simp only [ProbeOk, RangeExists] at hm
               omega)
            | (have hl := (Modbus.Interface.regsOf_spec ‹Modbus.regsOf _ = some _›).1
               refine ⟨_, List.mem_cons_self, ?_⟩
               intro m hm
               simp only [ProbeOk, RangeExists] at hm
               omega)
            | (have hl := (Modbus.Interface.regsOf_spec ‹Modbus.regsOf _ = some _›).1
               by_contra hn
               push Not at hn
               obtain ⟨m, hm⟩ := hn _ List.mem_cons_self
               obtain ⟨m', hm'⟩ := hn _ (List.mem_cons_of_mem _ List.mem_cons_self)
               simp only [ProbeOk, RangeExists] at hm hm'
               omega)
            | (obtain ⟨x, hx, hb⟩ := bad
               have hp := fileReadProbes_parse _ _ ‹Modbus.parseReadSubs _ = some _› x hx
               refine ⟨_, hp, ?_⟩
               intro m hm
               simp only [ProbeOk, FileAddressOk] at hm
               have := hb hm.1 hm.2.1 (by omega) (by omega)
               omega)
            | (obtain ⟨x, hx, hb⟩ := bad
               have hp := fileWriteProbes_parse _ _ _ ‹Modbus.parseWriteSubs _ _ = some _› x hx
               refine ⟨_, hp, ?_⟩
               intro m hm
               simp only [ProbeOk, FileAddressOk] at hm
               have := hb hm.1 hm.2.1 (by omega) (by omega)
               omega)

theorem addressErrorsFail : AddressErrorsFail := by
  intro pdu fc probes hi
  cases hi with
  | @rejected fcb d e _ hp hfc hd he =>
    have herr : e = .addressOutOfRange := by cases e <;> simp_all [requestErrorOf]
    exact decode_address_error (herr ▸ hd)

/-- With output room [TCP 4.3.2], the driver feeds the permitted frame-error
input [TCP 3.1.2, 4.4.2.2]. -/
theorem FrameErrorInput.enabled {conn : Nat} {hd : Header} {role : Role} {i : Option Input}
    (hi : FrameErrorInput conn hd role i) (c : Config) (s : State) (room : ReadRoom c role s) :
    ∀ x, i = some x → Enabled c s x := by
  intro x hx
  cases hi with
  | serverUnusable =>
    cases hx
    exact indication_enabled c s conn _ room (by simp [unusableEnvelope])
      (by simp [unusableEnvelope]) (by simp [unusableEnvelope]) (by simp [unusableEnvelope])
  | clientClose => cases hx; exact ⟨_, _, .close s conn⟩
  | clientDiscard => cases hx

/-- Every admitted decoded ADU has an enabled engine input, including
static address rejections [APP 4.4, 4.5, 7; TCP 4.4.2.2]. -/
theorem Engine.inbound_enabled {c : Config} {e : Engine σ} (h : EngineObligations c e)
    (role : Role) (conn : Nat) (s : σ) (a : Modbus.Adu) (ha : a.WellFormed)
    (room : ReadRoom c role (e.view s)) : Enabled c (e.view s) (e.inbound role conn s a) := by
  cases role with
  | server =>
    have hin := h.indication a ha
    refine ServerInbound.enabled c (e.view s) conn hin room (fun fc probes hpdu => ?_)
    obtain ⟨ind, hind, -, -, -, hpdu'⟩ := hin
    rw [hpdu'] at hpdu
    subst hpdu
    obtain ⟨p, hp, hf⟩ := addressErrorsFail a.pdu fc probes hind
    exact ⟨p, hp, hf _⟩
  | client => exact response_enabled c (e.view s) conn _

/-- Feeding admitted well-formed ADUs [TCP 3.1.2, 4.3.2] keeps an engine that meets its obligations
in reachable states, so `EngineObligations.step` applies to every input
fed. -/
theorem Engine.feed_reachable {c : Config} {e : Engine σ} (h : EngineObligations c e)
    (role : Role) (conn : Nat) :
    ∀ (adus : List Modbus.Adu) (s : σ), e.Reachable c s → (∀ a ∈ adus, a.WellFormed) →
      e.FeedRoom c role conn s adus →
      e.Reachable c (e.feed role conn s adus) := by
  intro adus
  induction adus with
  | nil => intro s hs _ _; exact hs
  | cons a rest ih =>
    intro s hs hw hr
    apply ih _ _ (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hr.2
    exact .step _ _ hs (e.inbound_enabled h role conn s a (hw a List.mem_cons_self) hr.1)

/-- Every read by the layer below keeps an engine that meets its
obligations in reachable states: each input a read feeds is enabled, so
it is one `Transition` ([TCP] 3.1.2, 4.4.1.3, 4.4.2.2). -/
theorem Engine.Read.reachable {c : Config} {e : Engine σ} (h : EngineObligations c e)
    {role : Role} {conn : Nat} {s s' : σ} {b b' : RecvBuffer}
    {more : Bytes} (hs : e.Reachable c s) (hr : e.Read c role conn s b more s' b') :
    e.Reachable c s' := by
  cases hr with
  | stopped => exact hs
  | blocked => exact hs
  | needMore _ _ adus rest _ admitted _ hrd =>
    exact Engine.feed_reachable h role conn adus s hs
      (Modbus.Interface.readStream_bytes hrd).1 admitted
  | error _ _ adus fe hd i _ admitted errorRoom hrd hi =>
    have hf := Engine.feed_reachable h role conn adus s hs (fun a ha =>
      Modbus.Interface.readStream_wellFormed (by rw [hrd]; exact ha)) admitted
    cases i with
    | none => exact hf
    | some x => exact .step _ _ hf (hi.enabled c _ errorRoom x rfl)

#print axioms decode_address_error
#print axioms addressErrorsFail
#print axioms Engine.inbound_enabled
#print axioms Engine.feed_reachable
#print axioms Engine.Read.reachable

/-! ### Checks on source PDUs -/

-- [APP] 6.1: the read coils request of the example is decoded.
example : indicationOf [0x01, 0x00, 0x13, 0x00, 0x13] = .decoded (.readCoils 19 19) := by rfl
-- [APP] 6.5: a coil value other than FF 00 or 00 00 is rejected, with the
-- coil's address as its operand.
example : indicationOf [0x05, 0x00, 0xAC, 0x12, 0x34] =
    .rejected ⟨5, by decide⟩ .illegalCoilValue [.coils 172 1] := by rfl
-- [APP] 6.7: Read Exception Status is serial-only on TCP.
example : indicationOf [0x07] = .serialOnly 7 := by rfl
-- [APP] 4.1, [TCP] 4.4.2.2: a function byte of 0 or 128-255 is invalid and
-- answered 01; so is a reserved function code ([APP] 5, Annex A).
example : indicationOf [0x81, 0x00] = .invalidFunction 0x81 := by rfl
example : indicationOf [0x00] = .invalidFunction 0x00 := by rfl
example : indicationOf [0x5A, 0x00] =
    .rejected ⟨0x5A, by decide⟩ .reservedFunctionCode [] := by rfl
-- [APP] 4.4: a span past address 65535 carries an operand that fails on
-- every device, so the engine can answer 02.
example : indicationOf [1, 0xFF, 0xFF, 0, 2] =
    .rejected ⟨1, by decide⟩ .addressOutOfRange [.coils 65535 2] := by rfl
example (m : DataModel) : ¬ProbeOk m (.coils 65535 2) := by simp [ProbeOk, RangeExists]

end Interface

end Spec
