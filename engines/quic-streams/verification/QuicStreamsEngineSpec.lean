module
public import Mathlib.Tactic
public import ByteStream.Service
public import ByteStream.Held
public import QuicProtoSpec.Types
public import Admission.Ids
@[expose] public section

/-!
# QUIC streams: RFC 9000 sections 2 through 4

## MUST and MUST NOT coverage

Names are in `QuicStreamSpec`. Wire-level rejection and transport parameter
validation are supplied by the connection as described in INTERFACE.
The table includes the section nineteen rules referenced by sections two
through four; optional final-size reporting remains optional.

| RFC section | Mandatory obligation | Definition |
| --- | --- | --- |
| 9000 2.1 | Never reuse stream ID in a connection | `createdIds`, `openThrough`, `Names`, `MachineStep` |
| 9000 2.2 | Ordered byte-stream delivery remains available; buffer reordered data up to advertised credit | `insertBytes`, `DeliveryAvailable`, `StreamStep`, `EngineDuties` |
| 9000 2.2 | Bytes at a repeated offset never change | `Content`, `StreamStep`, `ConflictingData` |
| 9000 2.2, 4.1 | Send neither connection nor stream data beyond peer credit | `StreamStep`, `MachineStep`, `FlowControl` |
| 9000 3.2 | Create all lower streams of same type first | `createdIds`, `openThrough`, `opened`, `prepare` |
| 9000 3.3 | No STREAM, STREAM_DATA_BLOCKED or RESET_STREAM from terminal sending state | `MaySend`, `StreamStep` |
| 9000 3.3 | No STREAM or STREAM_DATA_BLOCKED after RESET_STREAM | `MaySend`, `StreamStep` |
| 9000 3.5 | STOP_SENDING in Ready or Send sends RESET_STREAM; deferred Data Sent reset follows loss | `EntersReset`, `StreamStep`, `EngineDuties` |
| 9000 4.1 | Excess received stream or connection data closes with FLOW_CONTROL_ERROR | `DataError`, `Violation`, `Applicable`, `MachineStep` |
| 9000 4.1 | Ignore non-increasing MAX_DATA and MAX_STREAM_DATA | `StreamStep`, `MachineStep` |
| 9000 4.1 | Advertise no more credit than the receiver can buffer: per stream `read` plus its window, per connection the released offsets plus the connection window | `released`, `StreamStep.advertiseStreamData` (`window`), `MachineStep.maxData` (`window`) |
| 9000 4.2 | Never wait for DATA_BLOCKED or STREAM_DATA_BLOCKED before issuing credit | `StreamStarved`, `ConnectionStarved`, `released`, `EngineDuties` |
| 9000 4.4 | Reset of one direction preserves opposite direction's flow-control state | `resetSend`, `resetStream`, `StreamSafe`, `FlowControl` |
| 9000 4.5 | Account every stream's final size at connection level | `charge`, `replace`, `resetStream`, `FlowControl` |
| 9000 4.5 | Never send data at or beyond final size; established final size immutable | `StreamStep`, `ConsistentSize`, `StreamSafe` |
| 9000 4.6 | Initial stream limits and MAX_STREAMS at most two to the sixtieth | `Parameters.Valid`, `Violation`, `MachineStep` |
| 9000 4.6 | Do not open beyond peer stream limit; peer excess closes with STREAM_LIMIT_ERROR | `prepare`, `IdError`, `MachineStep` |
| 9000 4.6 | Ignore non-increasing MAX_STREAMS | `MachineStep`, `raiseOwnLimit` |
| 9000 4.6 | Never wait for STREAMS_BLOCKED before advertising more streams | `NamesStarved`, `EngineDuties` |
| 9000 11.2 | RESET_STREAM instigated only by application action or application's response to STOP_SENDING | `Choice.resetCode`, `StreamStep` |
| 9000 13.3 | Repeated RESET_STREAM contents immutable | `resetFrame`, `StreamStep`, `Retransmits` |
| 9000 19.4 | RESET_STREAM on send-only stream closes with STREAM_STATE_ERROR | `IdError`, `Violation`, `MachineStep` |
| 9000 19.5 | STOP_SENDING on locally uncreated or receive-only stream closes with STREAM_STATE_ERROR | `IdError`, `Violation`, `MachineStep` |
| 9000 19.8 | STREAM on locally uncreated or send-only stream closes with STREAM_STATE_ERROR | `IdError`, `Violation`, `MachineStep` |
| 9000 19.8 | End offset outside varint range closes with encoding or flow-control error | `DataError`, `Violation`, `closeCodeFor`, `MachineStep` |
| 9000 19.9 | Sum of all final sizes, including terminal streams, never exceeds MAX_DATA; excess closes | `charge`, `replace`, `FlowControl`, `DataError`, `MachineStep` |
| 9000 19.10 | Reject MAX_STREAM_DATA on locally uncreated or receive-only stream | `IdError`, `Violation`, `MachineStep` |
| 9000 19.10 | Data never exceeds greatest advertised stream maximum; excess closes | `StreamStep`, `DataError`, `MachineStep` |
| 9000 19.11 | Count overflow is FRAME_ENCODING_ERROR; ignore smaller limits; no excess stream creation and close on peer excess | `Violation`, `prepare`, `MachineStep` |
| 9000 19.13 | STREAM_DATA_BLOCKED on send-only stream closes with STREAM_STATE_ERROR | `IdError`, `Violation`, `MachineStep` |
| 9000 19.14 | STREAMS_BLOCKED above two to the sixtieth closes with STREAM_LIMIT_ERROR or FRAME_ENCODING_ERROR | `Violation`, `MachineStep` |
| 9000 21.7 | A peer withholding acknowledgements cannot make the sender store more than its send limits; receive windows stay within capacity | `WriteRoom`, `sendOwners`, `released`, the two `window` premises |

## INTERFACE

One endpoint of one QUIC connection, between its application and its packet
and recovery layers. Inputs are decoded stream and flow-control frames;
application open, owned write, finish, reset, read, abort, priority,
delivery-mode and incoming-stream acceptance requests; acknowledgements and losses naming
an earlier output batch; connection closure; and elapsed milliseconds with
the recovery layer’s current number of ack-eliciting packets in flight.
Outputs are ordered queues (`List Effect`) of frames and application events.
Each transition appends its batch to the caller’s output queues in order.
The caller drains them without changing stream state. Every emitted frame is
handed to recovery before further engine inputs are processed.

`Frame` mirrors the stream-related constructors of `QuicSpec.Frame` in
`protocols/quic/verification/spec/QuicProtoSpec.lean`; `Dir` mirrors `QuicSpec.Dir`.
The constructors have the same names, field order and meaning. STREAM byte
lists are `QuicSpec.Bytes` (List UInt8). `Parameters` is the decoded subset of
RFC 9000 section 18.2 described below; the protocol spec has no corresponding
transport-parameter structure. Connection errors are requests to the connection
layer, which sends `QuicSpec.Frame.connectionCloseQuic` with an applicable
code and triggering frame type (section 11). Close framing is its job.

Below this engine, the connection layer authenticates packets, validates
frame encoding and packet-level permissions, and routes the frames in this
file here. It supplies validated initial transport parameters and handles
remembered and rejected early-data limits (sections 7.4 and 18.2). This engine
can process streams as soon as those limits are usable; handshake completion
is not a condition for the transitions. Recovery retains each emitted frame,
reports its actual acknowledgement or loss, and supplies the actual flight
count on ticks. `FeedbackSound` requires feedback to identify an output that
really happened. Packetization, congestion control and packet retransmission
timing are below this engine (RFC 9002). The connection layer owns idle and
closing timers and reports closure here; it must continue ticking this engine
while live. The application transfers owned ranges into bounded local storage. Peer
credit is checked when transmitting STREAM frames, not when accepting a
local write. This reference machine records logical byte histories; live
storage and ownership require a separate implementation invariant. Invalid local
operations have no protocol meaning and are outside this API’s preconditions.
All application events in this model are subscribed to (section 2.4).
Recovery may discard lost-packet records after an adequate reordering period
or on memory limits (section 13.3); an unidentifiable late packet ACK then
need not produce frame feedback here. Information actually acknowledged to
this engine is not retransmitted. Priorities use smaller numbers for higher
priority; retransmissions precede new data unless application priority
overrides that order (sections 2.3 and 13.3).

## Requirements and choices

`MachineStep` specifies state transitions and exact output queues.
`Correct` also requires the safety invariants and `EngineDuties`, including
progress and repair of lost information, whenever the engine is scheduled.
These are obligations on the implementation, never assumptions about a
cooperative peer. There is no assumption that the peer sends BLOCKED frames.
SHOULD rules are required here unless the RFC explicitly permits an
alternative: section 4.5 expressly makes final-size error reporting optional;
section 3.5 expressly permits any application reset error code; section 4.2
expressly says initial data-blocked indications are not required. Periodic
blocked indications and repair after loss remain required.

Permitted choices include stream scheduling (the application can indicate
priorities, without mandating a particular algorithm), flow-control increment
sizes and timing consistent with the credit duties, reset versus delivery of
fully buffered data, keeping late data after reset, immediate versus deferred
reset in Data Sent, ordered or optional unordered reads, optional rejection
of changed duplicate bytes, and optional final-size errors. An empty retransmission
may retain its old offset. Lower MAX values never retract an advertised limit.
The positive periodic reporting interval is a configuration choice in
milliseconds, with no RFC-mandated constant.

## Scope boundaries

Wire encoding and packet validation belong to the protocol and connection
layers (sections 12, 16, 18 and 19). Values are represented as decoded fields;
checks on their numeric domains are defensive, not a second wire parser.
Connection establishment, migration, packet acknowledgements, congestion
control and connection termination are other components (sections 5 through
17 and RFC 9002). CRYPTO buffering is separate from stream flow control;
the section 4 recommendation to expose cryptographic buffering limits applies
to that component, not to the application stream buffer. Section 4.3 gives
performance considerations, without specifying a required window algorithm.
No stream rule is excluded on account of implementation difficulty.
-/

namespace QuicStreamSpec

open scoped Classical

noncomputable section

/-- RFC 9000 sections 2.1 and 19.8: exclusive bound on offsets and identifiers. -/
def bound : Nat := 2 ^ 62

/-- RFC 9000 sections 4.6 and 19.11: inclusive bound on stream counts. -/
def streamBound : Nat := 2 ^ 60

/-- RFC 9000 sections 2.1 and 19.11: corresponds to `QuicSpec.Dir`. -/
abbrev Dir := QuicSpec.Dir

/-- Core's owned-range storage limits and the footprint of one owned range. -/
abbrev Limits := ByteStream.Ownership.Limits
abbrev Footprint := ByteStream.Ownership.Footprint

/-- RFC 9000 section 3.1, Figure 2. Disabled is an absent unidirectional half. -/
inductive SendState where
  | disabled | ready | send | dataSent | dataReceived | resetSent | resetReceived
  deriving DecidableEq

/-- RFC 9000 section 3.2, Figure 3. Disabled is an absent unidirectional half. -/
inductive ReceiveState where
  | disabled | receive | sizeKnown | dataReceived | dataRead | resetReceived | resetRead
  deriving DecidableEq

/-- RFC 9000 sections 3.1 and 3.3: no sender frames after either terminal state. -/
def SendTerminal (s : SendState) : Prop :=
  s = .disabled ∨ s = .dataReceived ∨ s = .resetReceived

/-- RFC 9000 sections 3.2 and 3.4: application consumption completes reception. -/
def ReceiveTerminal (s : ReceiveState) : Prop :=
  s = .disabled ∨ s = .dataRead ∨ s = .resetRead

/-- RFC 9000 section 3.1: the two sending states after RESET_STREAM. -/
def SendReset (s : SendState) : Prop := s = .resetSent ∨ s = .resetReceived

/-- RFC 9000 section 3.1: notifications name the engine's send signals;
blocked also opens the sender, and retransmission does not reopen it. -/
inductive SendMessage where
  | data | blocked | finish | acknowledge | reset | acknowledgeReset | retransmit
  deriving DecidableEq

/-- RFC 9000 sections 3.1 and 3.3: all sender edges, including retransmission.
Acknowledgement here means acknowledgement of all data and FIN. -/
inductive SendStep : SendState → SendMessage → SendState → Prop where
  | data (h : s = .ready ∨ s = .send) : SendStep s .data .send
  | blocked (h : s = .ready ∨ s = .send) : SendStep s .blocked .send
  | finish (h : s = .ready ∨ s = .send) : SendStep s .finish .dataSent
  | acknowledge : SendStep .dataSent .acknowledge .dataReceived
  | reset (h : s = .ready ∨ s = .send ∨ s = .dataSent) : SendStep s .reset .resetSent
  | retransmit (h : s = .send ∨ s = .dataSent) : SendStep s .retransmit s
  | retransmitReset : SendStep .resetSent .reset .resetSent
  | acknowledgeReset : SendStep .resetSent .acknowledgeReset .resetReceived

/-- RFC 9000 section 3.2: notifications name the engine's receive signals. -/
inductive ReceiveMessage where
  | data | fin | complete | read | reset | readReset
  deriving DecidableEq

/-- RFC 9000 section 3.2: all receiver edges. The two optional edges of Figure 3
are included. Late frames are handled separately without reopening terminal halves. -/
inductive ReceiveStep : ReceiveState → ReceiveMessage → ReceiveState → Prop where
  | data (h : s = .receive ∨ s = .sizeKnown) : ReceiveStep s .data s
  | fin : ReceiveStep .receive .fin .sizeKnown
  | complete : ReceiveStep .sizeKnown .complete .dataReceived
  | read : ReceiveStep .dataReceived .read .dataRead
  | reset (h : s = .receive ∨ s = .sizeKnown ∨ s = .dataReceived) :
      ReceiveStep s .reset .resetReceived
  | suppressReset : ReceiveStep .dataReceived .reset .dataReceived
  | completeAfterReset : ReceiveStep .resetReceived .complete .dataReceived
  | readReset : ReceiveStep .resetReceived .readReset .resetRead

/-- RFC 9000 sections 4.1, 4.5, 4.6, 11, 19.4 through 19.14 and 20.1:
transport errors used by this engine. Encoding is FRAME_ENCODING_ERROR;
protocolViolation and internal are the generic codes PROTOCOL_VIOLATION and
INTERNAL_ERROR that 11 allows in place of any specific code. -/
inductive Error where
  | encoding | flowControl | streamLimit | streamState | finalSize | protocolViolation | internal
  deriving DecidableEq

/-- RFC 9000 sections 19.4, 19.5 and 19.8 through 19.14.
Each constructor corresponds to the identically named `QuicSpec.Frame`
constructor. Its fields have the same order, types and meaning.
These are decoded frames: optional offsets and lengths have already been resolved.
The length is the payload list length; packet framing belongs to the lower layer. -/
inductive Frame where
  | stream (streamId offset : Nat) (data : List UInt8) (fin : Bool)
  | resetStream (streamId appError finalSize : Nat)
  | stopSending (streamId appError : Nat)
  | maxData (maximum : Nat)
  | maxStreamData (streamId maximum : Nat)
  | maxStreams (dir : Dir) (maximum : Nat)
  | dataBlocked (maximum : Nat)
  | streamDataBlocked (streamId maximum : Nat)
  | streamsBlocked (dir : Dir) (maximum : Nat)
  deriving DecidableEq

/-- RFC 9000 section 2.4: the application observations provided by the engine. -/
inductive Event where
  | opened (id : Nat) (isLocal : Bool)
  | readable (id : Nat)
  | writeBlocked (id : Nat)
  | data (id offset : Nat) (span : ByteStream.Service.Range)
  | «end» (id : Nat)
  | reset (id : Nat) (sending : Bool) (error : Nat)
  | peerStopped (id error : Nat)
  | closed (id : Nat)
  | blocked (dir : Dir)
  | connectionClosed (error : Option Error)
  deriving DecidableEq

/-- RFC 9000 sections 2.4 and 3: wire sends and application deliveries are distinct. -/
inductive Effect where
  | wire (frame : Frame)
  | deliver (event : Event)
  /-- RFC 9000 section 11: ask the connection layer to close. -/
  | fail (error : Error) (trigger : Frame)
  deriving DecidableEq

/-- RFC 9000 section 18.2: the transport parameters that set stream limits,
as sent by one endpoint. Each is a variable-length integer. -/
structure Parameters where
  /-- initial_max_data (0x04). -/
  maxData : Nat
  /-- initial_max_stream_data_bidi_local (0x05): bidirectional streams opened
  by the endpoint that sends the parameter. -/
  bidiLocal : Nat
  /-- initial_max_stream_data_bidi_remote (0x06): bidirectional streams opened
  by the endpoint that receives the parameter. -/
  bidiRemote : Nat
  /-- initial_max_stream_data_uni (0x07): unidirectional streams opened by the
  endpoint that receives the parameter. -/
  uni : Nat
  /-- initial_max_streams_bidi (0x08). -/
  streamsBidi : Nat
  /-- initial_max_streams_uni (0x09). -/
  streamsUni : Nat
  /-- RFC 9000 section 4.6: this endpoint's trusted configuration, not a
  transport parameter; the most live stream rows of type `k` it keeps.
  How many streams to advertise is left to the implementation. -/
  liveCapacity : Nat → Nat := fun _ => streamBound

/-- RFC 9000 sections 4.6, 16 and 18.2: the connection has validated the
parameters; a stream count above 2^60 is a TRANSPORT_PARAMETER_ERROR there. -/
structure Parameters.Valid (p : Parameters) : Prop where
  maxData : p.maxData < bound
  bidiLocal : p.bidiLocal < bound
  bidiRemote : p.bidiRemote < bound
  uni : p.uni < bound
  streamsBidi : p.streamsBidi ≤ streamBound
  streamsUni : p.streamsUni ≤ streamBound
  live : ∀ k, k < 4 → (if k < 2 then p.streamsBidi else p.streamsUni) ≤ p.liveCapacity k

/-- RFC 9000 sections 2.2, 3, 4.5 and 13.3: offsets are absolute, byte
histories persist, and sparse acknowledgement is distinct from the highest
offset sent. Owned writes and reads describe the application interface
of section 2.4. `limitKnown` is the largest MAX_STREAM_DATA (or initial limit)
the peer has acknowledged; `stopAcknowledged` records that a STOP_SENDING
reached the peer. `finSent` records that a STREAM frame with FIN was sent, so
that its acknowledgement can be recorded also after RESET_STREAM (13.3).
`resetRequested` is a STOP_SENDING received in Data Sent whose RESET_STREAM
the engine deferred (3.5), with the application error code it will use. -/
structure Stream where
  id : Nat
  send : SendState
  receive : ReceiveState
  sendBytes : List UInt8
  /-- The footprint of every accepted write, oldest first. History, like
  `sendBytes`. -/
  writes : List Footprint := []
  emitted : Nat
  sent : Nat → Prop
  acknowledged : Nat → Prop
  /-- RFC 9000 section 3.5: outstanding loss survives until retransmission. -/
  lostBytes : Nat → Prop := fun _ => False
  finLost : Bool := false
  sendFinal : Option Nat
  finSent : Bool
  finAcknowledged : Bool
  resetRequested : Option Nat
  peerLimit : Nat
  receiveBytes : Nat → Option UInt8
  high : Nat
  finalSize : Option Nat
  read : Nat
  /-- Configured receive capacity past `read` (RFC 9000 section 4.1), and the
  replenishment target; not a read grant. -/
  receiveWindow : UInt64
  /-- Local send storage limits: trusted configuration, the same on every
  stream. -/
  sendLimits : Limits
  receiveLimit : Nat
  limitKnown : Nat
  stopped : Bool
  stopAcknowledged : Bool
  sendError : Nat
  receiveError : Nat
  /-- RFC 9000 section 2.3: relative priority supplied by the application. -/
  priority : Nat := 0
  /-- RFC 9000 section 2.4: edge notifications do not consume data or credit. -/
  readableNotified : Bool := false
  writeBlockedNotified : Bool := false
  /-- RFC 9000 section 3.5: record peer abort independently of reset timing. -/
  peerStop : Option Nat := none
  /-- RFC 9000 section 3.3: also remembered when a reset signal is suppressed. -/
  resetSeen : Bool := false
  /-- RFC 9000 section 2.2: ordered delivery is always available; the
  application may opt into an additional unordered interface before reading. -/
  ordered : Bool := true
  delivered : Nat → Prop := fun _ => False
  deliveredCount : Nat := 0

/-- RFC 9000 sections 2.1, 3.4, 4.1, 4.6 and 18.2: streams are keyed by stream
ID, so an ID names at most one stream; closed streams retain accounting; the
four next-name counters are cumulative, never counts of live streams.
`nameLimit k` is the cumulative limit for stream type `k` (Table 1): the peer's
limit for the types this endpoint opens, this endpoint's for the others.
`acceptLimit k`, for a type the peer opens, is the cumulative number of such
streams the application is ready to accept (2.4); 4.6 leaves "when and how
many streams should be advertised" to the implementation, and this is where
the application says it. -/
structure Machine where
  server : Bool
  localParameters : Parameters
  peerParameters : Parameters
  streams : Nat → Option Stream
  nextNames : Nat → Nat
  nameLimit : Nat → Nat
  nameLimitKnown : Nat → Nat
  acceptLimit : Nat → Nat
  peerMaxData : Nat
  receiveMaxData : Nat
  maxDataKnown : Nat
  closed : Bool
  /-- RFC 9000 section 4.1: time and actual flight count from recovery. -/
  nowMs : Nat := 0
  ackElicitingInFlight : Nat := 0
  /-- RFC 9000 section 4.1: any positive reporting interval is permitted. -/
  blockedPeriodMs : Nat := 1000
  /-- RFC 9000 sections 4.6 and 13.3: a failed open still awaiting credit. -/
  openDemand : Dir → Bool := fun _ => false
  /-- Per-stream receive capacity past `read`, and its replenishment target. -/
  receiveWindow : UInt64 := 65536
  /-- Local send storage limits for every stream. -/
  sendLimits : Limits
  /-- Connection receive capacity (RFC 9000 section 4.1). -/
  connectionWindow : UInt64
  /-- RFC 9000 sections 4.1 and 4.5: what retired streams add to every
  connection total; an implementation keeps one counter per total it uses. -/
  retiredTotal : (Stream → Nat) → Nat := fun _ => 0

/-- RFC 9000 section 2.1: the initiator bit is relative to the local endpoint. -/
def Local (m : Machine) (id : Nat) : Bool := (id % 2 == 1) == m.server

/-- RFC 9000 section 18.2: the limit on what this endpoint may send on stream
`id` comes from the peer's parameters. On a locally opened bidirectional stream
the peer sent it as initial_max_stream_data_bidi_remote; on a peer-opened one
as bidi_local; on a locally opened unidirectional stream as dir. A
peer-opened unidirectional stream has no sending part. -/
def initialSendLimit (m : Machine) (id : Nat) : Nat :=
  if id % 4 ≥ 2 then (if Local m id then m.peerParameters.uni else 0)
  else if Local m id then m.peerParameters.bidiRemote else m.peerParameters.bidiLocal

/-- RFC 9000 section 18.2: the limit on what the peer may send on stream `id`
is this endpoint's own parameter: bidi_local on streams it opened, bidi_remote
on bidirectional streams the peer opened, and dir on unidirectional streams
the peer opened. A locally opened unidirectional stream has no receiving part. -/
def initialReceiveLimit (m : Machine) (id : Nat) : Nat :=
  if id % 4 ≥ 2 then (if Local m id then 0 else m.localParameters.uni)
  else if Local m id then m.localParameters.bidiLocal else m.localParameters.bidiRemote

/-- RFC 9000 sections 2.1, 3 and 18.2: initial halves depend on direction and
initiator; the peer already knows the initial receive limit, which it set. -/
def initial (m : Machine) (id : Nat) : Stream :=
  { id, send := if id % 4 ≥ 2 ∧ !Local m id then .disabled else .ready,
    receive := if id % 4 ≥ 2 ∧ Local m id then .disabled else .receive,
    sendBytes := [], emitted := 0, sent := fun _ => False,
    acknowledged := fun _ => False, sendFinal := none, finSent := false,
    finAcknowledged := false, resetRequested := none,
    peerLimit := initialSendLimit m id,
    receiveBytes := fun _ => none, high := 0, finalSize := none,
    read := 0, receiveWindow := m.receiveWindow, sendLimits := m.sendLimits,
    receiveLimit := initialReceiveLimit m id,
    limitKnown := initialReceiveLimit m id, stopped := false,
    stopAcknowledged := false, sendError := 0, receiveError := 0 }

/-- RFC 9000 sections 4.6 and 18.2: initial stream-count limits per stream
type. This endpoint may open as many streams as the peer's
initial_max_streams_bidi or _uni allows, and the peer as many as this
endpoint's own. -/
def initialNameLimit (server : Bool) (lp pp : Parameters) (kind : Nat) : Nat :=
  if kind % 4 ≥ 2 then (if (kind % 2 == 1) == server then pp.streamsUni else lp.streamsUni)
  else if (kind % 2 == 1) == server then pp.streamsBidi else lp.streamsBidi

/-- RFC 9000 sections 4.1, 7.4 and 18.2: initial usable stream limits,
before any stream exists. initial_max_data is equivalent to a
MAX_DATA frame, and initial_max_streams to a MAX_STREAMS frame, that the peer
has already received. -/
def init (server : Bool) (lp pp : Parameters) (periodMs : Nat := 1000)
    (window : UInt64 := 65536) (connectionWindow : UInt64 := 65536)
    (sendLimits : Limits := ⟨16, 65536, 16384, 65536⟩) : Machine where
  receiveWindow := window
  connectionWindow := connectionWindow
  sendLimits := sendLimits
  blockedPeriodMs := periodMs
  server
  localParameters := lp
  peerParameters := pp
  streams := fun _ => none
  nextNames := fun _ => 0
  nameLimit := initialNameLimit server lp pp
  nameLimitKnown := initialNameLimit server lp pp
  acceptLimit := initialNameLimit server lp pp
  peerMaxData := pp.maxData
  receiveMaxData := lp.maxData
  maxDataKnown := lp.maxData
  closed := false

/-- RFC 9000 sections 2.1 and 3.2: the names created when stream `id` is
opened, in creation order: every missing name of the same type from the next
unused one through `id`. -/
def createdIds (m : Machine) (id : Nat) : List Nat :=
  ((List.range (id / 4 + 1 - m.nextNames (id % 4))).map
    (fun n => 4 * (m.nextNames (id % 4) + n) + id % 4)).filter (fun j => m.streams j = none)

/-- RFC 9000 sections 2.1 and 3.2 ("Before a stream is created, all streams of
the same type with lower-numbered stream IDs MUST be created"): opening a name
creates every preceding missing name of the same type. `nextNames k` is the
type's mark (core's `Admission.Unused` and `Admission.advance`); unlike HTTP/2,
the names an advance passes over are opened, not closed. -/
def openThrough (m : Machine) (id : Nat) : Machine :=
  { m with
    streams := fun j => match m.streams j with
      | some s => some s
      | none =>
          if j % 4 = id % 4 ∧ Admission.Unused (m.nextNames (id % 4)) (j / 4) ∧ j / 4 ≤ id / 4
          then some (initial m j) else none,
    nextNames := fun k => if k = id % 4 then Admission.advance (m.nextNames k) (id / 4) else m.nextNames k }

/-- RFC 9000 sections 2.1, 2.4 and 3.2: implicit creation is observable for
each name, in creation order. -/
def opened (m : Machine) (id : Nat) : List Effect :=
  (createdIds m id).map (fun j => .deliver (.opened j false))

/-- RFC 9000 sections 19.4, 19.5, 19.8, 19.10 and 19.13: direction, existence,
and peer stream limits are checked before any per-stream processing.
`sending` is true for frames about this endpoint's sending part
(STOP_SENDING, MAX_STREAM_DATA). RFC MUST: STREAM_STATE_ERROR for a send-only
or receive-only stream and for a locally initiated stream not yet created
(19.5, 19.8, 19.10); STREAM_LIMIT_ERROR above the advertised limit (4.6). -/
def prepare (m : Machine) (id : Nat) (sending : Bool) :
    Except Error (Machine × Stream × List Effect) :=
  if id ≥ bound then .error .encoding
  else if id % 4 ≥ 2 ∧ Local m id ≠ sending then .error .streamState
  else match m.streams id with
  | some s => .ok (m, s, [])
  | none =>
      if Local m id then .error .streamState
      else if id / 4 ≥ m.nameLimit (id % 4) then .error .streamLimit
      else .ok (openThrough m id, initial m id, opened m id)

/-- RFC 9000 sections 2.1 and 4.5: a name that was created (it is below the
type's next name) and whose row was retired. `sending` as in `prepare`. -/
def RetiredName (m : Machine) (id : Nat) (sending : Bool) : Prop :=
  id < bound ∧ ¬ (id % 4 ≥ 2 ∧ Local m id ≠ sending) ∧
    id / 4 < m.nextNames (id % 4) ∧ m.streams id = none

/-- RFC 9000 sections 2.1 and 4.5: the retired-name check is decidable. -/
instance (m : Machine) (id : Nat) (sending : Bool) : Decidable (RetiredName m id sending) := by
  unfold RetiredName
  infer_instance

/-- RFC 9000 sections 2.1 and 3.4: the live rows of stream type `k`. -/
noncomputable def LiveRows (m : Machine) (k : Nat) : Nat :=
  ((Finset.range bound).filter (fun i => i % 4 = k ∧ (m.streams i).isSome)).card

/-- RFC 9000 sections 4.6 and 19.11: names of type `k` the peer may still open
under the cumulative limit. -/
def Reserved (m : Machine) (k : Nat) : Nat := m.nameLimit k - m.nextNames k

/-- RFC 9000 section 4.6: for every type the peer opens, the live rows plus the
names it may still open fit this endpoint's row capacity. -/
def RowsReserved (m : Machine) : Prop :=
  ∀ k, k < 4 → Local m k = false → LiveRows m k + Reserved m k ≤ m.localParameters.liveCapacity k

/-- RFC 9000 sections 4.1 and 19.9: connection totals add one quantity over all
streams ever created. Retired streams stay in every total through
`retiredTotal`. This finite sum is
mathematical accounting; implementations can maintain it incrementally. -/
noncomputable def total (m : Machine) (f : Stream → Nat) : Nat :=
  (∑ i ∈ Finset.range bound, ((m.streams i).map f).getD 0) + m.retiredTotal f

/-- RFC 9000 sections 4.1, 4.4 and 19.9: highest offsets, not payload lengths,
are summed. -/
noncomputable def received (m : Machine) : Nat := total m (·.high)

/-- RFC 9000 sections 4.1 and 19.9: retransmissions consume no new credit. -/
noncomputable def emitted (m : Machine) : Nat := total m (·.emitted)

/-- RFC 9000 sections 2.4, 4.1 and 4.5: connection credit a stream holds.
Before a reset it is the highest emitted offset; after RESET_STREAM it is
the immutable final size (4.5). Locally queued bytes consume no peer credit. -/
def charge (s : Stream) : Nat :=
  if SendReset s.send then s.sendFinal.getD s.emitted else s.emitted

/-- RFC 9000 sections 4.1 and 4.5: sent offsets and reset final sizes share connection credit. -/
noncomputable def claimed (m : Machine) : Nat := total m charge

/-- RFC 9000 sections 2.1 and 4.4: replacing one stream cannot retire another. -/
def replace (m : Machine) (id : Nat) (s : Stream) : Machine :=
  { m with streams := Function.update m.streams id (some s) }

/-- RFC 9000 sections 2.2, 4.5 and 20.1: consistency of a STREAM range or a
RESET_STREAM final size with the final size already known and the data
already received. -/
def ConsistentSize (s : Stream) (endOffset : Nat) (fin : Bool) : Prop :=
  (∀ size, s.finalSize = some size → endOffset ≤ size ∧ (fin = true → endOffset = size)) ∧
  (fin = true → s.high ≤ endOffset)

/-- RFC 9000 sections 2.2 and 3.2: a byte is received once; duplicates are discarded.
Conflicting retransmissions need not cause an error at this receiver. This is
the shared first-copy-wins store into sparse storage (`ByteStream.Sparse.store`);
QUIC stream data is not put in the fixed ring. -/
def insertBytes (old : Nat → Option UInt8) (offset : Nat) (bytes : List UInt8)
    (i : Nat) : Option UInt8 :=
  ByteStream.Sparse.store old ⟨offset, bytes⟩ i

/-- RFC 9000 section 3.2: coverage means every offset below the final size,
not just seeing the largest offset or receiving the same byte several times. -/
def Complete (bytes : Nat → Option UInt8) (size : Nat) : Prop :=
  ∀ i, i < size → ∃ b, bytes i = some b

/-- RFC 9000 section 2.2: conflicting duplicates may be rejected, whereas
ordinary identical duplicates are always harmless. The shared check
`ByteStream.Sparse.Conflicts` on what the stream holds. -/
def ConflictingData (s : Stream) (offset : Nat) (bytes : List UInt8) : Prop :=
  ByteStream.Sparse.Conflicts s.receiveBytes ⟨offset, bytes⟩

/-- RFC 9000 sections 2.2 and 3.2: the first byte not yet delivered, bounded
by the received high-water position. This also tracks completion after the
application selects out-of-order delivery. -/
noncomputable def readPrefix (delivered : Nat → Prop) (high : Nat) : Nat :=
  Nat.find (show ∃ i, high ≤ i ∨ ¬ delivered i from ⟨high, Or.inl (Nat.le_refl _)⟩)

/-- RFC 9000 sections 2.2 and 2.4: ordered readiness requires the prefix;
the optional unordered interface can announce a buffered range beyond a gap. -/
def DeliveryAvailable (s : Stream) : Prop :=
  if s.ordered then (s.receiveBytes s.read).isSome
  else ∃ i byte, i < s.high ∧ s.receiveBytes i = some byte ∧ ¬ s.delivered i

/-- The choices RFC 9000 leaves to the receiver of a frame. Each received frame
may be handled with any valid choice. -/
structure Choice where
  /-- RFC 9000 section 2.2 MAY: reject changed data with PROTOCOL_VIOLATION,
  or keep the first copy without closing the connection. -/
  rejectChangedData : Bool
  /-- RFC 9000 sections 19.4 and 19.13 do not prescribe handling of a
  locally initiated, unopened bidirectional stream. Ignore it or report
  STREAM_STATE_ERROR; the explicit send-only direction checks still apply. -/
  ignoreUnopened : Bool
  /-- 3.2: "it is possible for remaining stream data to arrive after receiving
  a RESET_STREAM frame ... An implementation is free to manage this
  situation"; true keeps such data and may take the optional Reset Recvd to
  Data Recvd edge. -/
  keepAfterReset : Bool
  /-- 3.2: "A RESET_STREAM signal might be suppressed or withheld if stream data
  is completely received"; true stays in Data Recvd. -/
  suppressReset : Bool
  /-- 3.5: in Data Sent the endpoint "MAY defer sending the RESET_STREAM frame
  until the packets containing outstanding data are acknowledged or declared
  lost". True defers it: the stream stays in Data Sent and records the
  request in `resetRequested`. `lose` sends the deferred
  RESET_STREAM instead of retransmitting when outstanding data is declared
  lost (3.5); once all data is acknowledged the stream is in
  Data Recvd and needs no reset. -/
  deferReset : Bool
  /-- 3.5: the endpoint "SHOULD copy the error code from the STOP_SENDING frame
  ... but it can use any application error code"; none copies it. -/
  resetCode : Option Nat
  /-- 4.5: FINAL_SIZE_ERROR is a SHOULD ("Generating these errors is not
  mandatory"); false drops a frame whose only error is a final-size error.
  A frame that also breaks a MUST (flow control, 4.1; stream limits, 4.6;
  stream state and encoding, 19) still closes the connection. -/
  reportFinalSize : Bool
  /-- 11: "an endpoint MAY use any applicable error code when it detects an
  error condition; a generic error code (such as PROTOCOL_VIOLATION or
  INTERNAL_ERROR) can always be used". The connection closes with this code
  when it is applicable to the frame (`Applicable`), and otherwise with the
  code of the first error found. This covers the either-or codes of 19.8
  (FRAME_ENCODING_ERROR or FLOW_CONTROL_ERROR) and 19.14 (STREAM_LIMIT_ERROR
  or FRAME_ENCODING_ERROR). -/
  closeCode : Error

/-- RFC 9000 section 20.2: an application error code is a variable-length integer. -/
def Choice.Valid (c : Choice) : Prop := ∀ code, c.resetCode = some code → code < bound

/-- RFC 9000 section 3.2, Figure 3: the receiving state after a STREAM frame.
In Recv or Size Known, a known final size gives Size Known, and complete
coverage of it gives Data Recvd. In Reset Recvd, if the receiver keeps late
data, complete coverage takes the optional edge to Data Recvd. -/
def dataPhase (current : ReceiveState) (keep : Bool) (finalSize : Option Nat)
    (complete : Nat → Prop) : ReceiveState :=
  if current = .receive ∨ current = .sizeKnown then
    match finalSize with
    | none => .receive
    | some size => if complete size then .dataReceived else .sizeKnown
  else if current = .resetReceived ∧ keep = true then
    match finalSize with
    | none => .resetReceived
    | some size => if complete size then .dataReceived else .resetReceived
  else current

/-- RFC 9000 sections 2.2, 3.2 and 4.5: the stream after an accepted STREAM
frame: the highest offset, the final size if FIN, and the bytes kept while the
stream may still deliver them. -/
def dataStream (c : Choice) (s : Stream) (offset : Nat) (bytes : List UInt8) (fin : Bool) : Stream :=
  let finalSize := if fin then some (offset + bytes.length) else s.finalSize
  let keep := s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
    (s.receive = .resetReceived ∧ c.keepAfterReset = true)
  let data := if keep then insertBytes s.receiveBytes offset bytes else s.receiveBytes
  let phase := dataPhase s.receive c.keepAfterReset finalSize (Complete data)
  { s with
    receive := phase,
    read := if s.stopped = true ∧ phase = .dataReceived then finalSize.getD s.read else s.read,
    high := max s.high (offset + bytes.length), finalSize, receiveBytes := data }

/-- RFC 9000 sections 2.2, 3.2, 4.1, 4.5 and 19.8: processing of one STREAM frame
for a stream whose part may receive. RFC MUST: an end offset beyond 2^62-1 is an
error (19.8); data beyond the stream limit is FLOW_CONTROL_ERROR (4.1, 19.10).
FINAL_SIZE_ERROR is a SHOULD (4.5), made optional by `Choice.reportFinalSize`.
The order here only picks which error is found first; `input` decides from
`Violation`, which lists every error the frame meets, whether to close and
with which code. Bytes are inserted while the stream may still deliver them;
after reset the choice decides whether late data is kept. -/
noncomputable def receiveData (c : Choice) (s : Stream) (offset : Nat) (bytes : List UInt8)
    (fin : Bool) : Except Error Stream :=
  if offset + bytes.length ≥ bound then .error .encoding
  else if c.rejectChangedData = true ∧ ConflictingData s offset bytes then .error .protocolViolation
  else if ¬ ConsistentSize s (offset + bytes.length) fin then .error .finalSize
  else if offset + bytes.length > s.receiveLimit then .error .flowControl
  else .ok (dataStream c s offset bytes fin)

/-- RFC 9000 section 3.2: RESET_STREAM moves Recv, Size Known and (unless
suppressed) Data Recvd to Reset Recvd. -/
def EntersReset (c : Choice) (s : Stream) : Prop :=
  s.receive = .receive ∨ s.receive = .sizeKnown ∨
    (s.receive = .dataReceived ∧ c.suppressReset = false)

/-- RFC 9000 sections 3.2, 4.4 and 4.5: the stream after an accepted RESET_STREAM. -/
def resetStream (c : Choice) (s : Stream) (error size : Nat) : Stream :=
  { s with
    high := size, finalSize := some size,
    resetSeen := true,
    receive := if EntersReset c s then .resetReceived else s.receive,
    receiveError := if EntersReset c s then error else s.receiveError }

/-- RFC 9000 sections 3.2, 4.4, 4.5 and 19.4: reset fixes the final size, which
the receiver charges in full (4.5 MUST), after which delivery is optional
(`StreamStep.deliver`); already consumed
terminal streams do not reopen. In Data Recvd the reset may be suppressed. -/
noncomputable def receiveReset (c : Choice) (s : Stream) (error size : Nat) :
    Except Error Stream :=
  if size ≥ bound ∨ error ≥ bound then .error .encoding
  else if ¬ ConsistentSize s size true then .error .finalSize
  else if size > s.receiveLimit then .error .flowControl
  else .ok (resetStream c s error size)

/-- RFC 9000 sections 3.1, 3.5 and 4.5: abandoning transmission. The final size
is the bytes sent so far, or the FIN offset if FIN was sent, and does not
change afterwards (13.3: "The content of a RESET_STREAM frame MUST NOT
change"). Unsent bytes are abandoned; the receiving part is untouched (4.4). -/
def resetSend (s : Stream) (error : Nat) : Stream :=
  { s with
    send := .resetSent,
    sendFinal := some (if s.send = .dataSent then s.sendFinal.getD s.emitted else s.emitted),
    resetRequested := none, sendError := error }

/-- RFC 9000 sections 3.1, 13.3 and 19.4: RESET_STREAM is resent unchanged until ACK. -/
def resetFrame (s : Stream) : Frame := .resetStream s.id s.sendError (s.sendFinal.getD s.emitted)

/-- RFC 9000 sections 4.1, 4.5 and 19.9 (RFC MUST): a valid stream update must
also fit the connection window; credit is checked even after STOP_SENDING or
reset (3.5). -/
noncomputable def commit (p : Machine) (id : Nat) (events : List Effect) :
    Except Error Stream → Except Error (Machine × List Effect)
  | .error e => .error e
  | .ok t =>
      if received (replace p id t) ≤ p.receiveMaxData then .ok (replace p id t, events)
      else .error .flowControl

/-- RFC 9000 sections 4.6 and 19.11: a received MAX_STREAMS raises the limit on
the stream types this endpoint opens (bidirectional or unidirectional); a value
that does not increase it MUST be ignored. -/
def raiseOwnLimit (m : Machine) (dir : Dir) (maximum : Nat) (k : Nat) : Nat :=
  if ((k % 4 ≥ 2) ↔ dir = .uni) ∧ ((k % 2 == 1) == m.server) = true
  then max (m.nameLimit k) maximum else m.nameLimit k

/-- RFC 9000 section 3.5: information currently outstanding after a loss. -/
def HasLost (s : Stream) : Prop :=
  (∃ i, s.lostBytes i ∧ ¬ s.acknowledged i) ∨
    (s.finLost = true ∧ s.finAcknowledged = false)

/-- RFC 9000 sections 19.4 through 19.14 and 19.19: all authenticated frame
inputs have an outcome. Error checking occurs before effects are released.
MAX values use max, so values that do not increase a limit are ignored (4.1,
4.6, 19.11 MUST). Blocked frames grant no credit and change nothing but
stream creation. STOP_SENDING in Ready or Send MUST produce RESET_STREAM
(3.5); in Data Sent the engine may defer it, and then records the request.
Frames on a retired name are ignored: section 4.5 makes FINAL_SIZE_ERROR
after close optional; the protocol specification keeps the SHOULD. -/
noncomputable def receiveFrame (c : Choice) (m : Machine) (f : Frame) :
    Except Error (Machine × List Effect) :=
  match f with
  | .stream id offset bytes fin =>
      if offset + bytes.length ≥ bound then .error .encoding else
      if RetiredName m id false then .ok (m, []) else
      match prepare m id false with
      | .error e => .error e
      | .ok (p, s, events) => commit p id events (receiveData c s offset bytes fin)
  | .resetStream id error size =>
      if error ≥ bound ∨ size ≥ bound then .error .encoding else
      if c.ignoreUnopened = true ∧ id < bound ∧ id % 4 < 2 ∧
          Local m id = true ∧ m.streams id = none ∧ error < bound ∧ size < bound ∧
          size ≤ initialReceiveLimit m id ∧ received m + size ≤ m.receiveMaxData
      then .ok (m, []) else
      if RetiredName m id false then .ok (m, []) else
      match prepare m id false with
      | .error e => .error e
      | .ok (p, s, events) => commit p id events (receiveReset c s error size)
  | .stopSending id error =>
      if error ≥ bound then .error .encoding else
      if RetiredName m id true then .ok (m, []) else
      match prepare m id true with
      | .error e => .error e
      | .ok (p, s, events) =>
          let events := events ++
            (if s.peerStop = none then [.deliver (.peerStopped id error)] else [])
          let s := { s with peerStop := s.peerStop.or (some error) }
          if s.send = .ready ∨ s.send = .send ∨
              (s.send = .dataSent ∧ (c.deferReset = false ∨ HasLost s)) then
            .ok (replace p id (resetSend s (c.resetCode.getD error)),
              events ++ [.wire (resetFrame (resetSend s (c.resetCode.getD error))),
                .deliver (.reset id true (c.resetCode.getD error))])
          else if s.send = .dataSent then
            .ok (replace p id { s with resetRequested := some (c.resetCode.getD error) }, events)
          else .ok (replace p id s, events)
  | .maxStreamData id maximum =>
      if maximum ≥ bound then .error .encoding else
      if RetiredName m id true then .ok (m, []) else
      match prepare m id true with
      | .error e => .error e
      | .ok (p, s, events) => .ok (replace p id { s with peerLimit := max s.peerLimit maximum }, events)
  | .streamDataBlocked id maximum =>
      if maximum ≥ bound then .error .encoding else
      if c.ignoreUnopened = true ∧ id < bound ∧ id % 4 < 2 ∧
          Local m id = true ∧ m.streams id = none then .ok (m, []) else
      if RetiredName m id false then .ok (m, []) else
      match prepare m id false with
      | .error e => .error e
      | .ok (p, _, events) => .ok (p, events)
  | .maxData maximum =>
      if maximum ≥ bound then .error .encoding
      else .ok ({ m with peerMaxData := max m.peerMaxData maximum }, [])
  | .maxStreams dir maximum =>
      if maximum > streamBound then .error .encoding
      else .ok ({ m with nameLimit := raiseOwnLimit m dir maximum }, [])
  | .dataBlocked maximum =>
      if maximum ≥ bound then .error .encoding else .ok (m, [])
  | .streamsBlocked _ maximum =>
      if maximum > streamBound then .error .encoding
      else .ok (m, [])

/-- RFC 9000 section 3.5: a loss preceding STOP_SENDING prevents deferral. -/
theorem stop_after_loss_resets {m p : Machine} {s : Stream} {c : Choice}
    {id error : Nat} {events : List Effect} (code : error < bound)
    (prepared : prepare m id true = .ok (p, s, events))
    (phase : s.send = .dataSent) (lost : HasLost s) :
    ∃ next effects, receiveFrame c m (.stopSending id error) = .ok (next, effects) ∧
      ∃ resetCode size, .wire (.resetStream s.id resetCode size) ∈ effects := by
  have active : ¬ RetiredName m id true := by
    rintro ⟨small, direction, _, empty⟩
    unfold prepare at prepared
    simp only [ite_eq_right (by omega : ¬ id ≥ bound), ite_eq_right direction, empty] at prepared
    split_ifs at prepared
    simp_all only [Except.ok.injEq,
      Prod.mk.injEq]
    obtain ⟨_, rfl, _⟩ := prepared
    simp only [initial] at phase
    split at phase <;> cases phase
  let stopped := { s with peerStop := s.peerStop.or (some error) }
  have lost' : HasLost stopped := lost
  have phase' : stopped.send = .dataSent := phase
  have immediate : stopped.send = .ready ∨ stopped.send = .send ∨
      (stopped.send = .dataSent ∧ (c.deferReset = false ∨ HasLost stopped)) :=
    Or.inr (Or.inr ⟨phase', Or.inr lost'⟩)
  simp only [receiveFrame, ite_eq_right (by omega : ¬ error ≥ bound), ite_eq_right active, prepared]
  rw [ite_eq_left immediate]
  exact ⟨_, _, rfl, c.resetCode.getD error, s.sendFinal.getD s.emitted,
    by simp [resetFrame, resetSend, phase]⟩

/-- RFC 9000 sections 4.1, 4.6, 11 and 20.1: the transport code of each error. -/
def errorCode : Error → Nat
  | .internal => 0x01
  | .flowControl => 0x03
  | .streamLimit => 0x04
  | .streamState => 0x05
  | .finalSize => 0x06
  | .encoding => 0x07
  | .protocolViolation => 0x0a

/-- RFC 9000 sections 10.2, 11 and 19.19: a connection error closes the
connection with CONNECTION_CLOSE of type 0x1c and notifies the application. -/
def closeWith (m : Machine) (e : Error) (trigger : Frame) : Machine × List Effect :=
  ({ m with closed := true }, [.fail e trigger, .deliver (.connectionClosed (some e))])

/-- RFC 9000 sections 2.1, 3.2, 4.6, 19.4, 19.5, 19.8, 19.10, 19.13 and 20.1:
the error conditions on the stream ID of a frame about stream `id`. `sending`
is true for frames about this endpoint's sending part. An ID that cannot be
encoded is FRAME_ENCODING_ERROR (16); a frame for the absent part of a
unidirectional stream, or for a locally initiated stream not yet created, is
STREAM_STATE_ERROR (19.5, 19.8, 19.10, 20.1); a peer-initiated ID at or above
the limit this endpoint advertised is STREAM_LIMIT_ERROR (4.6). -/
def IdError (m : Machine) (id : Nat) (sending : Bool) (e : Error) : Prop :=
  (e = .encoding ∧ id ≥ bound) ∨
  (e = .streamState ∧ id < bound ∧
    ((id % 4 ≥ 2 ∧ Local m id ≠ sending) ∨ (m.streams id = none ∧ Local m id = true))) ∨
  (e = .streamLimit ∧ id < bound ∧ m.streams id = none ∧ Local m id = false ∧
    id / 4 ≥ m.nameLimit (id % 4))

/-- RFC 9000 sections 2.1 and 4.5: the stream a frame about `id` is checked
against: the existing one, or the one the frame would create. -/
def target (m : Machine) (id : Nat) : Stream := (m.streams id).getD (initial m id)

/-- RFC 9000 sections 4.1, 4.5, 19.4, 19.8 and 19.10: the error conditions on
data that ends at `endOffset` on the receiving part of stream `id` (with
`fin`, a STREAM frame with FIN or a RESET_STREAM, which state the final size).
A changed final size or data beyond it is FINAL_SIZE_ERROR (4.5); data beyond
the stream limit or the connection limit is FLOW_CONTROL_ERROR (4.1: "A
receiver MUST close the connection with an error of type FLOW_CONTROL_ERROR if
the sender violates the advertised connection or stream data limits"). The
connection total counts this stream at its new highest offset (4.1, 19.9). -/
def DataError (m : Machine) (id endOffset : Nat) (fin : Bool) (e : Error) : Prop :=
  id < bound ∧ ¬ (id % 4 ≥ 2 ∧ Local m id = true) ∧
  ((e = .finalSize ∧ ¬ ConsistentSize (target m id) endOffset fin) ∨
   (e = .flowControl ∧ (endOffset > (target m id).receiveLimit ∨
      received (replace m id { target m id with high := max (target m id).high endOffset }) >
        m.receiveMaxData)))

/-- RFC 9000 sections 4.1, 4.5, 4.6 and 19.4 through 19.19: every error
condition on fields and state, independent of the order in which an
implementation checks them. A value that cannot be encoded as a
variable-length integer is FRAME_ENCODING_ERROR (16); data beyond 2^62-1 is
FRAME_ENCODING_ERROR or FLOW_CONTROL_ERROR (19.8); a MAX_STREAMS above 2^60 is
FRAME_ENCODING_ERROR (4.6, 19.11); a STREAMS_BLOCKED above 2^60 is
STREAM_LIMIT_ERROR or FRAME_ENCODING_ERROR (19.14). Optional rejection of
conflicting byte values is handled by `receiveData`; its generic
PROTOCOL_VIOLATION is already an applicable close code. -/
def Violation (m : Machine) : Frame → Error → Prop
  | .stream id offset bytes fin, e =>
      IdError m id false e ∨ DataError m id (offset + bytes.length) fin e ∨
        ((e = .encoding ∨ e = .flowControl) ∧ offset + bytes.length ≥ bound)
  | .resetStream id error size, e =>
      IdError m id false e ∨ DataError m id size true e ∨
        (e = .encoding ∧ (size ≥ bound ∨ error ≥ bound))
  | .stopSending id error, e => IdError m id true e ∨ (e = .encoding ∧ error ≥ bound)
  | .maxStreamData id maximum, e => IdError m id true e ∨ (e = .encoding ∧ maximum ≥ bound)
  | .streamDataBlocked id maximum, e => IdError m id false e ∨ (e = .encoding ∧ maximum ≥ bound)
  | .maxData maximum, e => e = .encoding ∧ maximum ≥ bound
  | .dataBlocked maximum, e => e = .encoding ∧ maximum ≥ bound
  | .maxStreams _ maximum, e => e = .encoding ∧ maximum > streamBound
  | .streamsBlocked _ maximum, e => (e = .encoding ∨ e = .streamLimit) ∧ maximum > streamBound

/-- RFC 9000 section 11: "an endpoint MAY use any applicable error code when it
detects an error condition; a generic error code (such as PROTOCOL_VIOLATION
or INTERNAL_ERROR) can always be used in place of specific error codes". -/
def Applicable (m : Machine) (f : Frame) (e : Error) : Prop :=
  Violation m f e ∨ e = .protocolViolation ∨ e = .internal

/-- RFC 9000 section 11: the code a connection error is reported with: the
receiver's chosen code when it is applicable to the frame, otherwise the code
of the error found as represented by `Violation`. -/
def closeCodeFor (c : Choice) (m : Machine) (f : Frame) (e : Error) : Error :=
  if Applicable m f c.closeCode then c.closeCode else e

/-- RFC 9000 sections 4.5, 11, 19.19 and 3.4: errors close the connection with
any applicable code (11). A frame whose only error is a final-size error may
instead be dropped (4.5: "Generating these errors is not mandatory"); a frame
that breaks a MUST, such as a flow-control limit (4.1), always closes the
connection. No new stream activity after connection close. -/
noncomputable def input (c : Choice) (m : Machine) (f : Frame) : Machine × List Effect :=
  if m.closed then (m, []) else
    match receiveFrame c m f with
    | .ok result => result
    | .error e =>
        if e = .finalSize ∧ c.reportFinalSize = false ∧ ∀ e', Violation m f e' → e' = .finalSize
        then (m, [])
        else closeWith m (closeCodeFor c m f e) f

/-- RFC 9000 sections 3.1 and 4.5: ACK includes every byte and the FIN itself. -/
def AllAcknowledged (s : Stream) : Prop :=
  s.finAcknowledged = true ∧ ∀ i, i < s.sendBytes.length → s.acknowledged i

/-- RFC 9000 sections 3.1 and 13.3: acknowledgement of a STREAM frame records
its bytes, also after the frame was declared lost (13.3: packets can be
"acknowledged after being declared lost"). Its FIN counts once a FIN was sent,
also after RESET_STREAM, since 13.3 ends the duty to resend RESET_STREAM when
"all stream data is acknowledged". Data Recvd is entered from Data Sent once
every byte and the FIN are acknowledged. A frame whose bytes were never sent
cannot be acknowledged by the lower layer and is ignored. -/
noncomputable def acknowledgeStream (s : Stream) (offset : Nat) (bytes : List UInt8)
    (fin : Bool) : Stream :=
  if ∀ j, offset ≤ j → j < offset + bytes.length → s.sent j then
    let t := { s with
      acknowledged := fun j => s.acknowledged j ∨ offset ≤ j ∧ j < offset + bytes.length,
      finAcknowledged := s.finAcknowledged ||
        decide (fin = true ∧ s.finSent = true ∧ s.sendFinal = some (offset + bytes.length)) }
    { t with send := if (s.send = SendState.dataSent ∨ s.send = SendState.resetSent) ∧
        AllAcknowledged t then SendState.dataReceived else s.send }
  else s

/-- RFC 9000 sections 3.1, 3.3, 3.5, 13.3 and 19.4 through 19.14: the lower
layer reports a frame acknowledged. Every frame kind is accepted in every
state, including after close (3.3: frames can be delayed). Acknowledged
RESET_STREAM enters Reset Recvd (3.1); acknowledged limits become known to
the peer. -/
noncomputable def acknowledge (m : Machine) (f : Frame) : Machine :=
  if m.closed then m else
  match f with
  | .stream id offset bytes fin =>
      match m.streams id with
      | some s => replace m id (acknowledgeStream s offset bytes fin)
      | none => m
  | .resetStream id _ _ =>
      match m.streams id with
      | some s =>
          if s.send = .resetSent ∧ f = resetFrame s then replace m id { s with send := .resetReceived }
          else m
      | none => m
  | .stopSending id _ =>
      match m.streams id with
      | some s => if s.stopped = true then replace m id { s with stopAcknowledged := true } else m
      | none => m
  | .maxStreamData id maximum =>
      match m.streams id with
      | some s => replace m id { s with limitKnown := max s.limitKnown maximum }
      | none => m
  | .maxData maximum => { m with maxDataKnown := max m.maxDataKnown maximum }
  | .maxStreams dir maximum =>
      { m with nameLimitKnown := fun k =>
          if ((k % 4 ≥ 2) ↔ dir = .uni) ∧ ((k % 2 == 1) == m.server) = false
          then max (m.nameLimitKnown k) maximum else m.nameLimitKnown k }
  | _ => m

/-- RFC 9000 section 2.2: outgoing ranges contain only the immutable application
history; FIN always identifies the same final size. -/
def Content (s : Stream) (offset : Nat) (bytes : List UInt8) : Prop :=
  offset + bytes.length ≤ s.sendBytes.length ∧
  ∀ i b, bytes[i]? = some b → s.sendBytes[offset + i]? = some b

/-- RFC 9000 sections 3.1 and 3.3: frame permissions depend on the sending half. -/
def MaySend (s : SendState) (f : Frame) : Prop :=
  match f with
  | .stream .. => s = .ready ∨ s = .send ∨ s = .dataSent
  | .streamDataBlocked .. => s = .ready ∨ s = .send
  | .resetStream .. => s = .ready ∨ s = .send ∨ s = .dataSent ∨ s = .resetSent
  | _ => True

/-- RFC 9000 sections 3.2 and 3.3: receive-side control permissions.
MAX_STREAM_DATA only in Recv; "A receiver MAY send a STOP_SENDING frame in any
state where it has not received a RESET_STREAM frame -- that is, states other
than Reset Recvd or Reset Read" (and not for an absent receiving part). -/
def MayReceiveControl (s : Stream) (f : Frame) : Prop :=
  match f with
  | .maxStreamData .. => s.receive = .receive
  | .stopSending .. => s.resetSeen = false ∧
      (s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨ s.receive = .dataRead)
  | _ => True

/-- RFC 9000 sections 2.4, 3.1, 3.2 and 13.3: commands, frame inputs and
delivery feedback at the engine interface. Frame sends are separate from
application writes. -/
inductive Action where
  | receive (frame : Frame)
  | transmit (frame : Frame)
  | priority (id value : Nat)
  | notifyReadable (id : Nat)
  | notifyWriteBlocked (id : Nat)
  | deliveryMode (id : Nat) (ordered : Bool)
  | write (id : Nat) (span : ByteStream.Service.Range)
  | finish (id : Nat)
  | reset (id error : Nat)
  | stop (id error : Nat)
  | deliver (id : Nat) (span : ByteStream.Service.Range)
  | deliverAt (id offset : Nat) (span : ByteStream.Service.Range)
  | endRead (id : Nat)
  | readReset (id : Nat)
  | acknowledge (sentAt : Nat) (frame : Frame)
  | lost (sentAt : Nat) (frame : Frame)
  | open (dir : Dir)
  | cancelOpen (dir : Dir)
  | accept (dir : Dir) (count : Nat)
  | tick (elapsedMs ackElicitingInFlight : Nat)
  | closed
  | retire (id : Nat)
  deriving DecidableEq

/-- RFC 9000 sections 2.4 and 21.7: the write starting at `offset` still has a
byte the peer has not acknowledged, so the sender still stores it. -/
def Owed (s : Stream) (offset : Nat) (f : Footprint) : Prop :=
  ∃ i, offset ≤ i ∧ i < offset + f.size ∧ ¬ s.acknowledged i

/-- The writes from `offset` on that are still owed, with their offsets. -/
noncomputable def ownedFrom (s : Stream) : Nat → List Footprint → List (Nat × Footprint)
  | _, [] => []
  | offset, f :: rest =>
      if Owed s offset f then (offset, f) :: ownedFrom s (offset + f.size) rest
      else ownedFrom s (offset + f.size) rest

/-- RFC 9000 sections 3.3 and 21.7: writes the sender still stores, with their
offsets. A reset releases all of them. -/
noncomputable def sendOwners (s : Stream) : List (Nat × Footprint) :=
  if SendReset s.send then [] else ownedFrom s 0 s.writes

noncomputable def sendFootprints (s : Stream) : List Footprint := (sendOwners s).map (·.2)

/-- RFC 9000 section 21.7: core `ByteStream.Ownership.offer`'s admission test
over the live owners: the range fits the limits, a slot is free, and its bytes
fit beside the visible ones. A peer that withholds acknowledgements keeps
owners alive, and then no further write is admitted. -/
def WriteRoom (s : Stream) (f : Footprint) : Prop :=
  f.Fits s.sendLimits ∧ (sendFootprints s).length < s.sendLimits.slots ∧
    ByteStream.Ownership.visible (sendFootprints s) + f.size ≤ s.sendLimits.bytes

/-- RFC 9000 section 4.1: offsets the receiver no longer stores: the read
prefix, or everything received once the application aborted reading or took
the reset. -/
def released (s : Stream) : Nat :=
  if s.stopped = true ∨ s.receive = .resetRead then s.high else s.read

/-- RFC 9000 sections 2.4, 3 and 4: local stream operations, their exact effects,
and the corresponding state changes. No edge silently authorizes an invalid send. -/
inductive StreamStep : Stream → Action → List Effect → Stream → Prop where
  /-- 2.2 MAY: applications can select unordered delivery before consuming
  any bytes, while the ordered interface remains the default. -/
  | deliveryMode (unused : s.deliveredCount = 0) :
      StreamStep s (.deliveryMode s.id ordered) [] { s with ordered, readableNotified := false }
  /-- 2.3: the application supplies relative priorities. Allocation among
  enabled streams may use any algorithm informed by these values. -/
  | priority : StreamStep s (.priority s.id value) [] { s with priority := value }
  /-- 2.4 and 21.7: an owned write joins the logical history when local
  storage admits it (`WriteRoom`); peer credit constrains transmission. The
  history is specification state, not a retained runtime byte buffer. A write
  without room, or one that would reach 2^62, has no step: the application
  keeps its range and the stream is unchanged. -/
  | write (live : s.send = .ready ∨ s.send = .send) (notFinished : s.sendFinal = none)
      (range : s.sendBytes.length + span.bytes.length < bound)
      (room : WriteRoom s span.footprint) :
      StreamStep s (.write s.id span) []
        { s with sendBytes := s.sendBytes ++ span.bytes,
                 writes := s.writes ++ [span.footprint], writeBlockedNotified := false }
  /-- 2.4 and 3.1: the application ends the stream; the final size is fixed. -/
  | finish (live : s.send = .ready ∨ s.send = .send) (first : s.sendFinal = none) :
      StreamStep s (.finish s.id) []
        { s with sendFinal := some s.sendBytes.length }
  /-- 2.2, 3.1, 3.3, 4.1 and 4.5 (RFC MUST): STREAM frames carry history bytes,
  only in Ready, Send or Data Sent, within the peer's stream limit, never at or
  beyond the final size, and FIN carries the final size. In Data Sent only
  retransmission happens. A new empty frame carries the offset of the next byte
  that would be sent (19.8: "When a Stream Data field has a length of 0, the
  offset in the STREAM frame is the offset of the next byte that would be
  sent"). Copies of older empty frames may keep their old offset (13.3), so
  `emitted` stays one past the highest byte sent (4.5). Known acknowledged
  bytes and FIN are not resent (13.3 SHOULD). -/
  | transmit (content : Content s offset bytes)
      (empty : bytes = [] → offset ≤ s.emitted)
      (unacknowledged : ∀ i, offset ≤ i → i < offset + bytes.length → ¬ s.acknowledged i)
      (unacknowledgedFin : fin = true → s.finAcknowledged = false)
      (permission : MaySend s.send (.stream s.id offset bytes fin))
      (credit : offset + bytes.length ≤ s.peerLimit ∧ offset + bytes.length < bound)
      (final : fin = true → s.sendFinal = some (offset + bytes.length) ∧
        offset + bytes.length = s.sendBytes.length)
      (range : ∀ size, s.sendFinal = some size → offset + bytes.length ≤ size)
      (finished : fin = true → ∀ i, i < s.sendBytes.length →
        s.sent i ∨ offset ≤ i ∧ i < offset + bytes.length)
      (resend : s.send = .dataSent → ∀ i, offset ≤ i → i < offset + bytes.length → s.sent i)
      (phase : if s.send = .dataSent then next = .dataSent
               else SendStep s.send (if fin then .finish else .data) next) :
      StreamStep s (.transmit (.stream s.id offset bytes fin))
        [.wire (.stream s.id offset bytes fin)]
        { s with
          send := next, emitted := max s.emitted (offset + bytes.length),
          sent := fun i => s.sent i ∨ offset ≤ i ∧ i < offset + bytes.length,
          lostBytes := fun i => s.lostBytes i ∧ ¬ (offset ≤ i ∧ i < offset + bytes.length),
          finLost := s.finLost && !fin,
          finSent := s.finSent || fin }
  /-- 3.1, 4.1 and 19.13: STREAM_DATA_BLOCKED only in Ready or Send, at the limit. -/
  | blocked (phase : SendStep s.send .blocked .send) (atLimit : s.emitted = s.peerLimit)
      (waiting : s.emitted < s.sendBytes.length) :
      StreamStep s (.transmit (.streamDataBlocked s.id s.peerLimit))
        [.wire (.streamDataBlocked s.id s.peerLimit)] { s with send := .send }
  /-- 2.4, 3.1, 3.5 and 19.4: the application resets from Ready, Send or Data
  Sent, with any application error code. The engine takes the same transition
  to send a RESET_STREAM it deferred after STOP_SENDING (3.5,
  `Choice.deferReset`). -/
  | reset (live : s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent) (code : error < bound) :
      StreamStep s (.reset s.id error)
        [.wire (resetFrame (resetSend s error)), .deliver (.reset s.id true error)] (resetSend s error)
  /-- 13.3: RESET_STREAM is resent unchanged in Reset Sent. -/
  | retransmitReset (phase : s.send = .resetSent) :
      StreamStep s (.transmit (resetFrame s)) [.wire (resetFrame s)] s
  /-- 2.4: optional notification of a contiguous available prefix. Pulling
  owned data does not require a preceding notification or read request. -/
  | notifyReadable (live : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived)
      (accepting : s.stopped = false) (available : DeliveryAvailable s)
      (first : s.readableNotified = false) :
      StreamStep s (.notifyReadable s.id) [.deliver (.readable s.id)]
        { s with readableNotified := true }
  /-- 2.2 and 3.2: delivery is in order, from the next unread offset. In Reset
  Recvd, buffered data may still be delivered or may be dropped (3.2: "there is
  no requirement that stream data not be delivered if a RESET_STREAM is
  received. An implementation MAY interrupt delivery of stream data"), so
  delivery there is a permitted transition with no duty (`Readable`). -/
  | deliver (live : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
        s.receive = .resetReceived)
      (ordered : s.ordered = true)
      (accepting : s.stopped = false)
      (nonempty : span.bytes ≠ [])
      (content : ∀ i b, span.bytes[i]? = some b → s.receiveBytes (s.read + i) = some b)
      (range : s.read + span.bytes.length ≤ s.high) :
      StreamStep s (.deliver s.id span) [.deliver (.data s.id s.read span)]
        { s with
          read := s.read + span.bytes.length,
          readableNotified := false, deliveredCount := s.deliveredCount + span.bytes.length,
          delivered := fun i => s.delivered i ∨ s.read ≤ i ∧ i < s.read + span.bytes.length }
  /-- 2.2 MAY: unordered delivery can consume any buffered, unread range.
  Prefix completion still controls Data Read and the final notification. -/
  | deliverAt (live : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
        s.receive = .resetReceived) (unordered : s.ordered = false)
      (accepting : s.stopped = false)
      (nonempty : span.bytes ≠ []) (range : offset + span.bytes.length ≤ s.high)
      (content : ∀ i b, span.bytes[i]? = some b → s.receiveBytes (offset + i) = some b)
      (unread : ∀ i, offset ≤ i → i < offset + span.bytes.length → ¬ s.delivered i) :
      StreamStep s (.deliverAt s.id offset span) [.deliver (.data s.id offset span)]
        { s with
          read := readPrefix (fun i => s.delivered i ∨ offset ≤ i ∧ i < offset + span.bytes.length) s.high,
          deliveredCount := s.deliveredCount + span.bytes.length,
          delivered := fun i => s.delivered i ∨ offset ≤ i ∧ i < offset + span.bytes.length,
          readableNotified := false }
  /-- 3.2: Data Read once the application has read up to the final size. -/
  | endRead (phase : s.receive = .dataReceived) (complete : s.finalSize = some s.read) :
      StreamStep s (.endRead s.id) [.deliver (.«end» s.id)] { s with receive := .dataRead }
  /-- 3.2: Reset Read once the application has the reset signal. -/
  | readReset (phase : s.receive = .resetReceived) :
      StreamStep s (.readReset s.id) [.deliver (.reset s.id false s.receiveError)]
        { s with receive := .resetRead }
  /-- 3.3, 3.5 and 19.5: abort reading with STOP_SENDING. In Recv or Size
  Known the transport SHOULD send it (3.5); in Data Recvd and Data Read it MAY
  (3.3: "in any state where it has not received a RESET_STREAM frame"). The
  frameless abort is `discard`. In Data Recvd the buffered data is discarded
  and reading ends. -/
  | stop (phase : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
        s.receive = .dataRead) (notReset : s.resetSeen = false) (code : error < bound) :
      StreamStep s (.stop s.id error) [.wire (.stopSending s.id error)]
        { s with
          stopped := true
          receiveError := error
          read := if s.receive = .dataReceived then s.high else s.read
          receive := if s.receive = .dataReceived then .dataRead else s.receive }
  /-- 3.3, 3.5 and 13.3: STOP_SENDING may be sent again in any state where it
  may be sent. -/
  | retransmitStop (phase : s.receive = .receive ∨ s.receive = .sizeKnown ∨
        s.receive = .dataReceived ∨ s.receive = .dataRead) (notReset : s.resetSeen = false)
      (stopped : s.stopped = true) (unacknowledged : s.stopAcknowledged = false) :
      StreamStep s (.transmit (.stopSending s.id s.receiveError))
        [.wire (.stopSending s.id s.receiveError)] s
  /-- 3.3 and 3.5: once all data is buffered, abort may discard it without
  sending STOP_SENDING. In Recv and Size Known, `stop` sends the required
  signal instead. -/
  | discard (phase : s.receive = .dataReceived)
      (code : error < bound) :
      StreamStep s (.stop s.id error) []
        { s with
          stopped := true
          receiveError := error
          read := if s.receive = .dataReceived then s.high else s.read
          receive := if s.receive = .dataReceived then .dataRead else s.receive }
  /-- 3.2, 3.3, 4.1, 4.2 and 19.10: MAX_STREAM_DATA only in Recv, at most the
  receive window past `read`, so every offset the peer may send lies in
  `[read, read + window)` (4.1, 21.7); one that is not larger has no effect
  (4.1). -/
  | advertiseStreamData (phase : s.receive = .receive) (range : maximum < bound)
      (window : maximum ≤ s.read + s.receiveWindow.toNat) :
      StreamStep s (.transmit (.maxStreamData s.id maximum)) [.wire (.maxStreamData s.id maximum)]
        { s with receiveLimit := max s.receiveLimit maximum }

/-- RFC 9000 section 3.5: after deferral, loss of outstanding data or FIN
sends RESET_STREAM immediately instead of retransmitting that information.
The error code is the one selected when STOP_SENDING was received. Late loss
of information already acknowledged does not trigger a reset. -/
noncomputable def lose (m : Machine) (f : Frame) : Machine × List Effect :=
  if m.closed then (m, []) else
  match f with
  | .stream id offset bytes fin =>
      match m.streams id with
      | some s =>
          let s := { s with
            lostBytes := fun i => s.lostBytes i ∨
              (offset ≤ i ∧ i < offset + bytes.length ∧ s.sent i ∧ ¬ s.acknowledged i),
            finLost := s.finLost || (fin && s.finSent && !s.finAcknowledged) }
          if s.send = .dataSent ∧ s.resetRequested.isSome ∧ HasLost s then
            let t := resetSend s (s.resetRequested.getD 0)
            (replace m id t, [.wire (resetFrame t), .deliver (.reset id true t.sendError)])
          else (replace m id s, [])
      | none => (m, [])
  | _ => (m, [])

/-- RFC 9000 sections 2.3 and 13.3: lost information takes precedence over
new bytes unless the application has assigned the new data higher priority.
The updated sending half is used so one frame may finish retransmitting a
lost range and also include new data after it. Ties among retransmissions,
and among streams with no repair pending, remain scheduling choices. -/
def TransmissionPriority (m : Machine) (s t : Stream) (a : Action) : Prop :=
  ∀ offset bytes fin, a = .transmit (.stream s.id offset bytes fin) →
    (∃ i, offset ≤ i ∧ i < offset + bytes.length ∧ ¬ s.sent i) →
    ∀ id other, (replace m s.id t).streams id = some other →
      (other.send = .send ∨ other.send = .dataSent) → HasLost other →
      s.priority < other.priority

/-- RFC 9000 sections 2.4, 3, 4, 13.3 and 19: every engine transition. Local
operations share one connection gate (4.1 MUST NOT exceed either limit);
credit updates never wait for a BLOCKED frame. Connection closure is implicit
closure of every stream, without destroying their accounting histories. -/
inductive MachineStep : Machine → Action → List Effect → Machine → Prop where
  /-- 19: every received frame, with any permitted receiver choice. -/
  | receive (valid : c.Valid) : MachineStep m (.receive f) (input c m f).2 (input c m f).1
  /-- A local stream operation, inside connection send credit (4.1). -/
  | stream (live : m.closed = false) (member : m.streams s.id = some s)
      (step : StreamStep s a effects t)
      (priority : TransmissionPriority m s t a)
      (sendCredit : emitted (replace m s.id t) ≤ m.peerMaxData)
      (reserved : claimed (replace m s.id t) ≤ m.peerMaxData) :
      MachineStep m a effects (replace m s.id t)
  /-- 2.1 and 4.6 (RFC MUST NOT exceed the peer's limit): the next name of the type. -/
  | open (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if dir = .uni then 2 else 0))
      (credit : m.nextNames k < m.nameLimit k ∧ m.nextNames k < streamBound)
      (name : streamId = 4 * m.nextNames k + k) :
      MachineStep m (.open dir) [.deliver (.opened streamId true)]
        { openThrough m streamId with openDemand := Function.update m.openDemand dir false }
  /-- 2.4 and 4.6: opening at the limit reports that the application is blocked. -/
  | blocked (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if dir = .uni then 2 else 0))
      (limit : m.nameLimit k ≤ m.nextNames k) :
      MachineStep m (.open dir)
        [.wire (.streamsBlocked dir (m.nameLimit k)), .deliver (.blocked dir)]
        { m with openDemand := Function.update m.openDemand dir true }
  /-- 2.4 and 4.6: the application withdraws its outstanding open request. -/
  | cancelOpen : MachineStep m (.cancelOpen dir) []
      { m with openDemand := Function.update m.openDemand dir false }
  /-- 2.4: notify that queued data is waiting for peer flow-control credit. -/
  | notifyWriteBlocked (live : m.closed = false) (member : m.streams s.id = some s)
      (waiting : (s.send = .ready ∨ s.send = .send) ∧ s.emitted < s.sendBytes.length)
      (blocked : s.peerLimit ≤ s.emitted ∨ m.peerMaxData ≤ claimed m)
      (first : s.writeBlockedNotified = false) :
      MachineStep m (.notifyWriteBlocked s.id) [.deliver (.writeBlocked s.id)]
        (replace m s.id { s with writeBlockedNotified := true })
  /-- 2.4 and 4.6: the application says how many streams of a type the peer
  opens it is ready to accept in all. Lowering it has no effect. -/
  | accept (live : m.closed = false)
      (kind : k = (if m.server then 0 else 1) + (if dir = .uni then 2 else 0)) :
      MachineStep m (.accept dir count) []
        { m with acceptLimit := fun j => if j = k then max (m.acceptLimit k) count else m.acceptLimit j }
  /-- 4.1, 4.2 and 19.9: MAX_DATA up to the released offsets of every stream
  plus the connection window (4.1, 21.7); a smaller one has no effect. -/
  | maxData (live : m.closed = false) (range : maximum < bound)
      (window : maximum ≤ total m released + m.connectionWindow.toNat) :
      MachineStep m (.transmit (.maxData maximum)) [.wire (.maxData maximum)]
        { m with receiveMaxData := max m.receiveMaxData maximum }
  /-- RFC 9000 sections 2.4, 4.6 and 19.11: MAX_STREAMS for a type the peer
  opens; a smaller one has no effect. Never advertise more than the
  application accepts, or more names than free rows. -/
  | maxStreams (live : m.closed = false)
      (kind : k = (if m.server then 0 else 1) + (if dir = .uni then 2 else 0))
      (range : maximum ≤ streamBound)
      (accepted : maximum ≤ m.acceptLimit k)
      (room : LiveRows m k + (maximum - m.nextNames k) ≤ m.localParameters.liveCapacity k) :
      MachineStep m (.transmit (.maxStreams dir maximum)) [.wire (.maxStreams dir maximum)]
        { m with nameLimit := fun j => if j = k then max (m.nameLimit k) maximum else m.nameLimit j }
  /-- 4.1 and 19.12: DATA_BLOCKED at the connection limit. -/
  | dataBlocked (live : m.closed = false) (atLimit : emitted m = m.peerMaxData)
      (waiting : ∃ id s, m.streams id = some s ∧
        (s.send = .ready ∨ s.send = .send) ∧ s.emitted < s.sendBytes.length) :
      MachineStep m (.transmit (.dataBlocked m.peerMaxData)) [.wire (.dataBlocked m.peerMaxData)] m
  /-- 4.6 and 19.14: STREAMS_BLOCKED at the stream limit. -/
  | streamsBlocked (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if dir = .uni then 2 else 0))
      (atLimit : m.nextNames k = m.nameLimit k) (waiting : m.openDemand dir = true) :
      MachineStep m (.transmit (.streamsBlocked dir (m.nameLimit k)))
        [.wire (.streamsBlocked dir (m.nameLimit k))] m
  /-- RFC 9000 sections 3.4 and 4.5: the row is deleted; its name stays used
  (`nextNames`), its credit stays spent (`nameLimit`), and its totals stay
  counted (`retiredTotal`). -/
  | retire (live : m.closed = false) (member : m.streams name = some s)
      (send : SendTerminal s.send) (receive : ReceiveTerminal s.receive) :
      MachineStep m (.retire name) [.deliver (.closed name)]
        { m with streams := Function.update m.streams name none,
                 retiredTotal := fun f => m.retiredTotal f + f s }
  /-- 10 and 19.19: the connection reports closure (idle timeout, draining). -/
  | closed : MachineStep m .closed
      (if m.closed then [] else [.deliver (.connectionClosed none)]) { m with closed := true }
  /-- 3.1 and 13.3: acknowledgement of any frame, in any state. -/
  | acknowledge : MachineStep m (.acknowledge sentAt f) [] (acknowledge m f)
  /-- 3.5 and 13.3: loss of any frame, in any state. Deferred reset may
  produce an immediate frame; other repair duties are in `EngineDuties`. -/
  | lost : MachineStep m (.lost sentAt f) (lose m f).2 (lose m f).1
  /-- 4.1: time advances only by this elapsed-millisecond input. Recovery
  supplies the actual flight count, including packets from other components. -/
  | tick : MachineStep m (.tick elapsed count) []
      { m with nowMs := m.nowMs + elapsed, ackElicitingInFlight := count }

/-! ## Safety invariants -/

/-- RFC 9000 sections 2.1 and 4.6: stream IDs are bounded and each stream sits
under its own ID, and each type's cumulative
count stays within its advertised limit, itself at most 2^60. -/
structure Names (m : Machine) : Prop where
  keyed : ∀ id s, m.streams id = some s → s.id = id ∧ id < bound ∧ id / 4 < m.nextNames (id % 4)
  limits : ∀ kind, kind < 4 → m.nextNames kind ≤ m.nameLimit kind ∧ m.nameLimit kind ≤ streamBound

/-- RFC 9000 sections 2.2, 3.1, 3.2, 4.1 and 4.5: per-stream safety facts. -/
structure StreamSafe (s : Stream) : Prop where
  emittedBelow : s.emitted ≤ s.sendBytes.length
  sendBound : s.emitted ≤ s.peerLimit ∧ s.sendBytes.length < bound
  peerLimitBound : s.peerLimit < bound
  readBelow : s.read ≤ s.high
  deliveredBelow : s.deliveredCount ≤ s.high
  deliveredRange : ∀ i, s.delivered i → i < s.high
  highBelow : s.high ≤ s.receiveLimit
  receiveLimitBound : s.receiveLimit < bound
  finalHigh : ∀ size, s.finalSize = some size → s.high = size
  acknowledgedSent : ∀ i, s.acknowledged i → s.sent i
  sentEmitted : ∀ i, s.sent i → i < s.emitted
  finalLength : ¬ SendReset s.send → ∀ size, s.sendFinal = some size → size = s.sendBytes.length
  resetFinal : SendReset s.send → ∃ size, s.sendFinal = some size ∧ s.emitted ≤ size
  notAllAcknowledged : s.send = .dataSent → ¬ AllAcknowledged s
  finAfterFin : s.send = .disabled ∨ s.send = .ready ∨ s.send = .send → s.finAcknowledged = false
  dataSentFinal : s.send = .dataSent →
    s.sendFinal = some s.sendBytes.length ∧ ∀ i, i < s.sendBytes.length → s.sent i
  receiveFinal : s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨ s.receive = .dataRead ∨
    s.receive = .resetReceived ∨ s.receive = .resetRead → s.finalSize.isSome
  stoppedLive : s.stopped = true → s.receive ≠ .disabled
  finSentLive : s.finSent = true → s.send = .dataSent ∨ s.send = .dataReceived ∨ SendReset s.send
  dataSentFin : s.send = .dataSent → s.finSent = true

/-- RFC 9000 sections 4.1, 4.5 and 19.9: connection limits hold, and every
stream is safe. The final size charges even gaps, including after reset. -/
structure FlowControl (m : Machine) : Prop where
  emittedLimit : emitted m ≤ m.peerMaxData
  claimedLimit : claimed m ≤ m.peerMaxData
  receivedLimit : received m ≤ m.receiveMaxData
  streams : ∀ id s, m.streams id = some s → StreamSafe s
  /-- RFC 9000 sections 4.1 and 4.5: the retired totals are sums over streams
  that were safe when their rows were deleted. -/
  retired : ∃ ss : List Stream, (∀ s ∈ ss, StreamSafe s) ∧ ∀ f, m.retiredTotal f = (ss.map f).sum

/-- RFC 9000 section 18.2: the validated parameters stay as they were. -/
def Valid (m : Machine) : Prop := m.localParameters.Valid ∧ m.peerParameters.Valid

/-- RFC 9000 sections 2.1, 4 and 18.2: all safety invariants together. -/
def Inv (m : Machine) : Prop := Valid m ∧ Names m ∧ FlowControl m

/-! ## Runs, engine duties and environment assumptions -/

/-- RFC 9000 sections 4.1 and 18.2; RFC 9000 section 21.7: trusted
configuration. This endpoint's initial stream limits fit the per-stream receive
window, its initial_max_data fits the connection window, and the send limits are
valid core limits. -/
def Configured (lp : Parameters) (window connectionWindow : UInt64) (send : Limits) : Prop :=
  lp.bidiLocal ≤ window.toNat ∧ lp.bidiRemote ≤ window.toNat ∧ lp.uni ≤ window.toNat ∧
  lp.maxData ≤ connectionWindow.toNat ∧ send.Valid

/-- RFC 9000 sections 7.4 and 18.2: a machine with usable, validated initial stream
parameters and a configuration they fit (`Configured`). -/
def Initial (m : Machine) : Prop :=
  ∃ server lp pp periodMs window connectionWindow sendLimits,
    lp.Valid ∧ pp.Valid ∧ 0 < periodMs ∧ Configured lp window connectionWindow sendLimits ∧
    m = init server lp pp periodMs window connectionWindow sendLimits

/-- RFC 9000 sections 2.2 and 3: an infinite execution from the start of the
connection, with its actual inputs, outputs and states. -/
structure Run where
  state : Nat → Machine
  action : Nat → Action
  effects : Nat → List Effect
  step : ∀ n, MachineStep (state n) (action n) (effects n) (state (n + 1))
  start : Initial (state 0)

/-- RFC 9000 section 13.3: recovery feedback identifies an actual earlier
output batch. Loss followed by a late acknowledgement is allowed. Recovery
also supplies actual packet flight counts; those include other QUIC engines
and cannot be reconstructed from this stream-only trace. -/
def FeedbackSound (r : Run) : Prop :=
  ∀ n sentAt f, (r.action n = .acknowledge sentAt f ∨ r.action n = .lost sentAt f) →
    sentAt < n ∧ .wire f ∈ r.effects sentAt

/-- RFC 9000 sections 4.1, 4.6 and 13.3: each independent BLOCKED scope. -/
inductive BlockScope where
  | connection | stream (id : Nat) | streams (dir : Dir)
  deriving DecidableEq

/-- RFC 9000 section 13.3: scopes of the three BLOCKED frame kinds. -/
def blockScope : Frame → Option BlockScope
  | .dataBlocked _ => some .connection
  | .streamDataBlocked id _ => some (.stream id)
  | .streamsBlocked dir _ => some (.streams dir)
  | _ => none

/-- RFC 9000 sections 2.4 and 4.1: accepted bytes not yet emitted. -/
def WriteWaiting (s : Stream) : Prop :=
  (s.send = .ready ∨ s.send = .send) ∧ s.emitted < s.sendBytes.length

/-- RFC 9000 sections 4.1 and 4.6: blocked means actual wire credit is
exhausted with queued data or an open request waiting. A larger limit can end blocking immediately. -/
def Blocked (scope : BlockScope) (m : Machine) : Prop :=
  m.closed = false ∧ match scope with
  | .connection => emitted m = m.peerMaxData ∧
      ∃ id s, m.streams id = some s ∧ WriteWaiting s
  | .stream id => ∃ s, m.streams id = some s ∧ WriteWaiting s ∧ s.emitted = s.peerLimit
  | .streams dir => m.openDemand dir = true ∧
      let k := (if m.server then 1 else 0) + (if dir = .uni then 2 else 0)
      m.nextNames k = m.nameLimit k

/-- RFC 9000 section 13.3: replacement BLOCKED frames carry the current
limit for their scope, rather than the value in an old lost frame. -/
def CurrentBlocked (scope : BlockScope) (m : Machine) (effects : List Effect) : Prop :=
  match scope with
  | .connection => .wire (.dataBlocked m.peerMaxData) ∈ effects
  | .stream id => ∃ s, m.streams id = some s ∧
      .wire (.streamDataBlocked id s.peerLimit) ∈ effects
  | .streams dir =>
      let k := (if m.server then 1 else 0) + (if dir = .uni then 2 else 0)
      .wire (.streamsBlocked dir (m.nameLimit k)) ∈ effects

/-- RFC 9000 section 13.3: only loss of the most recently sent BLOCKED
frame in this scope requires another indication. Output-batch identity
distinguishes equal frames sent at different times. -/
def LatestBlocked (r : Run) (n sentAt : Nat) (scope : BlockScope) : Prop :=
  ∀ j f, sentAt < j → j < n → .wire f ∈ r.effects j → blockScope f ≠ some scope

/-- RFC 9000 sections 4.1, 4.6 and 13.3: a newer stale copy of a smaller
MAX frame does not supersede the information in a higher advertisement. -/
def SupersedesLimit (scope : BlockScope) (value : Nat) : Frame → Prop
  | .maxData maximum => scope = .connection ∧ value ≤ maximum
  | .maxStreamData id maximum => scope = .stream id ∧ value ≤ maximum
  | .maxStreams dir maximum => scope = .streams dir ∧ value ≤ maximum
  | _ => False

/-- RFC 9000 section 13.3: the most recent advertisement not covered by a
newer MAX in its scope. Sending an old lower copy is permitted but cannot
erase the repair obligation for lost higher credit. -/
def LatestLimit (r : Run) (n sentAt : Nat) (scope : BlockScope) (value : Nat) : Prop :=
  ∀ j f, sentAt < j → j < n → .wire f ∈ r.effects j → ¬ SupersedesLimit scope value f

/-- RFC 9000 section 4.1: a data sender may signal either blocking cause
when both connection and stream limits block the same write. -/
def DataBlockReport (id : Nat) (m : Machine) (effects : List Effect) : Prop :=
  (Blocked .connection m ∧ CurrentBlocked .connection m effects) ∨
  (Blocked (.stream id) m ∧ CurrentBlocked (.stream id) m effects)

/-- RFC 9000 section 4.1: a recent applicable data-blocked indication
satisfies the periodic duty until the configured interval elapses. -/
def RecentDataBlock (r : Run) (n id : Nat) : Prop :=
  ∃ j, j < n ∧ DataBlockReport id (r.state j) (r.effects j) ∧
    (r.state n).nowMs < (r.state j).nowMs + (r.state n).blockedPeriodMs

/-- RFC 9000 sections 2.2 and 3.1: a frame covers a particular stream byte. -/
def Covers (id i : Nat) (f : Frame) : Prop :=
  ∃ offset bytes fin, f = .stream id offset bytes fin ∧ offset ≤ i ∧ i < offset + bytes.length

/-- RFC 9000 section 13.3: the pieces of information that are sent again when
lost. A frame carries a piece when it holds it. -/
inductive Info where
  | byte (id i : Nat)
  | fin (id : Nat)
  | reset (id : Nat)
  | stop (id : Nat)
  deriving DecidableEq

/-- RFC 9000 sections 13.3 and 19: which frames carry which information. -/
def Carries : Info → Frame → Prop
  | .byte id i, f => Covers id i f
  | .fin id, f => ∃ offset bytes, f = .stream id offset bytes true
  | .reset id, f => ∃ error size, f = .resetStream id error size
  | .stop id, f => ∃ error, f = .stopSending id error

/-- RFC 9000 section 13.3 ("information is sent again when a packet containing
that information is determined to be lost"): a duty after a trigger at `n`. If
`need` holds in every later state, an output satisfying `done` occurs after
`n`. Weak fairness, stated as what the engine must do. -/
def After (r : Run) (n : Nat) (need : Machine → Prop) (done : Nat → Prop) : Prop :=
  (∀ k, n < k → need (r.state k)) → ∃ k, n < k ∧ done k

/-- RFC 9000 sections 2.2, 3.1 and 4.2: a duty with no trigger: a condition that
holds from `n` on is answered. -/
def Answers (r : Run) (need : Machine → Prop) (done : Nat → Prop) : Prop :=
  ∀ n, (∀ k, n ≤ k → need (r.state k)) → ∃ k, n ≤ k ∧ done k

/-- RFC 9000 section 13.3: a byte still owed to the peer. Only a byte that
was sent is owed again ("information is sent again when a packet containing
that information is determined to be lost"; 3.1 Data Sent: "the endpoint only
retransmits stream data"); a loss report naming bytes never sent creates no
duty, as an acknowledgement of them is ignored (`acknowledgeStream`). Not after
RESET_STREAM ("no further STREAM frames are needed") or acknowledgement. -/
def ByteNeeded (id i : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ (s.send = .send ∨ s.send = .dataSent) ∧
    s.sent i ∧ ¬ s.acknowledged i

/-- RFC 9000 sections 4.5 and 13.3: the FIN is owed until acknowledged or reset. -/
def FinNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.send = .dataSent ∧ s.finAcknowledged = false

/-- RFC 9000 sections 3.1, 4.5 and 13.3: the peer has acknowledged all stream
data up to the final size, the FIN included. -/
def AllDataAcknowledged (s : Stream) : Prop :=
  s.finAcknowledged = true ∧ ∀ i, i < s.sendFinal.getD s.emitted → s.acknowledged i

/-- RFC 9000 section 13.3: RESET_STREAM "is sent until acknowledged or until all
stream data is acknowledged by the peer (that is, either the Reset Recvd or
Data Recvd state is reached on the sending part of the stream)". -/
def ResetNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.send = .resetSent ∧ ¬ AllDataAcknowledged s

/-- RFC 9000 sections 3.5 and 13.3: STOP_SENDING is sent until the receiving
part leaves Recv and Size Known, unless a copy was acknowledged. -/
def StopNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.stopped = true ∧
    s.stopAcknowledged = false ∧ (s.receive = .receive ∨ s.receive = .sizeKnown)

/-- RFC 9000 section 13.3: the current MAX_STREAM_DATA is owed while the peer
does not know it, in Recv (it "SHOULD stop sending" in Size Known or Reset Recvd). -/
def StreamLimitNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.receive = .receive ∧ s.limitKnown < s.receiveLimit

/-- RFC 9000 section 13.3: the current MAX_DATA is owed while the peer does not know it. -/
def DataLimitNeeded (m : Machine) : Prop :=
  m.closed = false ∧ m.maxDataKnown < m.receiveMaxData

/-- RFC 9000 section 13.3: the current MAX_STREAMS of a type is owed while the
peer does not know it. `k` is the stream type the peer opens. -/
def NameLimitNeeded (k : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ m.nameLimitKnown k < m.nameLimit k

/-- RFC 9000 section 13.3 ("information is sent again when a packet containing
that information is determined to be lost"), for each frame this engine must
repair: STREAM data, FIN, RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA,
MAX_DATA and MAX_STREAMS. A repair of a limit carries the current value. -/
structure Retransmits (r : Run) : Prop where
  blocked : ∀ n sentAt f scope, r.action n = .lost sentAt f → blockScope f = some scope →
    LatestBlocked r n sentAt scope →
    After r n (Blocked scope) (fun k => CurrentBlocked scope (r.state k) (r.effects k))
  data : ∀ n sentAt f id i, r.action n = .lost sentAt f → Covers id i f →
    After r n (ByteNeeded id i) (fun k => ∃ g, Covers id i g ∧ .wire g ∈ r.effects k)
  fin : ∀ n sentAt f id, r.action n = .lost sentAt f → Carries (.fin id) f →
    After r n (FinNeeded id) (fun k => ∃ g, Carries (.fin id) g ∧ .wire g ∈ r.effects k)
  reset : ∀ n sentAt f id, r.action n = .lost sentAt f → Carries (.reset id) f →
    After r n (ResetNeeded id) (fun k => ∃ g, Carries (.reset id) g ∧ .wire g ∈ r.effects k)
  stop : ∀ n sentAt f id, r.action n = .lost sentAt f → Carries (.stop id) f →
    After r n (StopNeeded id) (fun k => ∃ g, Carries (.stop id) g ∧ .wire g ∈ r.effects k)
  streamLimit : ∀ n sentAt id v, r.action n = .lost sentAt (.maxStreamData id v) →
    LatestLimit r n sentAt (.stream id) v →
    After r n (StreamLimitNeeded id) (fun k => ∃ s v', (r.state k).streams id = some s ∧
      s.receiveLimit ≤ v' ∧ .wire (.maxStreamData id v') ∈ r.effects k)
  dataLimit : ∀ n sentAt v, r.action n = .lost sentAt (.maxData v) →
    LatestLimit r n sentAt .connection v →
    After r n DataLimitNeeded (fun k => ∃ v', (r.state k).receiveMaxData ≤ v' ∧
      .wire (.maxData v') ∈ r.effects k)
  nameLimit : ∀ n sentAt dir v k, r.action n = .lost sentAt (.maxStreams dir v) →
    LatestLimit r n sentAt (.streams dir) v →
    k = ((if (r.state n).server then 0 else 1) + if dir = .uni then 2 else 0) →
    After r n (NameLimitNeeded k) (fun j => ∃ v', (r.state j).nameLimit k ≤ v' ∧
      .wire (.maxStreams dir v') ∈ r.effects j)

/-- RFC 9000 sections 2.4 and 3.1 ("In the Send state, an endpoint transmits
... stream data"): a queued byte with sufficient stream and connection
credit is eventually sent. Credit-starved data instead has the BLOCKED
reporting obligation; accepting a local write cannot force peer credit. -/
def WrittenNeeded (id i : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ (s.send = .ready ∨ s.send = .send) ∧
    i < s.sendBytes.length ∧ ¬ s.sent i ∧ i < s.peerLimit ∧
      emitted m + (i + 1 - s.emitted) ≤ m.peerMaxData

/-- RFC 9000 sections 2.4 and 3.1: once all queued bytes have been sent,
an ended stream sends its FIN. FIN itself consumes no extra flow credit. -/
def EndNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ (s.send = .ready ∨ s.send = .send) ∧
    s.sendFinal.isSome ∧ ∀ i, i < s.sendBytes.length → s.sent i

/-- RFC 9000 section 3.2: a contiguous available byte can be pulled as an
owned range when the application has room. Aborted reading creates no delivery
obligation, and neither does Reset Recvd (3.2: "An implementation MAY
interrupt delivery of stream data"). -/
def Readable (m : Machine) (id i : Nat) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ (s.ordered = true → s.read = i) ∧
    i < s.high ∧ s.stopped = false ∧
    (s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived) ∧
    ¬ s.delivered i ∧ ∃ b, s.receiveBytes i = some b

/-- RFC 9000 sections 2.2, 3.2 and 4.2: read bytes free receive storage beyond
the advertised stream credit, up to the window past `read`. Updates can start
before credit is exhausted; they never depend on receiving
STREAM_DATA_BLOCKED. -/
def StreamStarved (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.receive = .receive ∧ s.stopped = false ∧
    s.receiveLimit < min (bound - 1) (s.read + s.receiveWindow.toNat)

/-- RFC 9000 sections 4.1 and 4.2: released offsets free connection receive
storage beyond the advertised connection credit, up to the connection window. -/
def ConnectionStarved (m : Machine) : Prop :=
  m.closed = false ∧ m.receiveMaxData < min (bound - 1) (total m released + m.connectionWindow.toNat)

/-- RFC 9000 sections 2.4 and 4.6: the application is ready to accept more
streams than advertised. This is independent of STREAMS_BLOCKED reception
and does not require waiting for every existing stream slot to be used. -/
def NamesStarved (k : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ k < 4 ∧ ((k % 2 == 1) == m.server) = false ∧
    m.nameLimit k < m.acceptLimit k ∧ m.nameLimit k < streamBound

/-- RFC 9000 section 3.2: the application can observe both kinds of receive
completion, including an empty stream and a reset without any data. -/
def EndNotificationNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.receive = .dataReceived ∧
    s.finalSize = some s.read

/-- RFC 9000 section 3.2: a buffered reset still awaits its application signal. -/
def ResetNotificationNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.receive = .resetReceived

/-- RFC 9000 section 2.4: readiness is observable without a pending read. -/
def ReadableNotificationNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.stopped = false ∧
    (s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived) ∧
    DeliveryAvailable s ∧ s.readableNotified = false

/-- RFC 9000 section 2.4: report exhausted peer credit for queued bytes. -/
def WriteBlockedNotificationNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ WriteWaiting s ∧
    (s.peerLimit ≤ s.emitted ∨ m.peerMaxData ≤ claimed m) ∧
    s.writeBlockedNotified = false

/-- RFC 9000 sections 2.4 and 3.4: both halves terminal means closed. -/
def RetirementNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ SendTerminal s.send ∧
    ReceiveTerminal s.receive

/-- RFC 9000 sections 2.4, 3 and 4: the engine's own outputs, frames it sends
and signals it delivers to the
application. Every other action is an input from the peer, the lower layer
or the application. -/
def EngineAction : Action → Prop
  | .transmit _ | .notifyReadable _ | .notifyWriteBlocked _ | .deliver _ _ | .deliverAt _ _ _ |
    .endRead _ | .readReset _ | .retire _ => True
  | _ => False

/-- Weak fairness for the engine: if some engine output stays enabled from `n`
on, the run eventually takes an engine output. The environment chooses every
input, so without this a run of only receive, acknowledge and loss steps would
deny the engine any step; the RFC duties (2.2, 2.4, 3.1, 4.2, 4.6, 13.3) are
about what the engine sends when it runs, so they are required only of runs
that let it run. -/
def EngineScheduled (r : Run) : Prop :=
  ∀ n, (∀ k, n ≤ k → ∃ a e m', EngineAction a ∧ MachineStep (r.state k) a e m') →
    ∃ k, n ≤ k ∧ EngineAction (r.action k)

/-- The engine's own liveness requirements. An engine is correct only if every
run it produces that schedules it fairly meets them (`Correct`). The
credit duties are how this specification states the RFC rules "a receiver
MUST NOT wait for a STREAM_DATA_BLOCKED or DATA_BLOCKED frame before sending a
MAX_STREAM_DATA or MAX_DATA frame" (4.2) and "An endpoint MUST NOT wait to
receive this signal [STREAMS_BLOCKED] before advertising additional credit"
(4.6): their conditions mention only state that BLOCKED frames cannot change
by construction. -/
structure EngineDuties (r : Run) : Prop where
  /-- 4.1: while flow limited with no ack-eliciting packets in flight,
  periodically send a current indication. An initial indication may be
  omitted (4.2), but elapsed intervals cannot be omitted indefinitely.
  A connection indication can cover several waiting streams. -/
  periodicBlocked : ∀ id n,
    (∀ k, n ≤ k →
      (∃ s, (r.state k).streams id = some s ∧ WriteWaiting s) ∧
      (Blocked .connection (r.state k) ∨ Blocked (.stream id) (r.state k)) ∧
      (r.state k).ackElicitingInFlight = 0 ∧ ¬ RecentDataBlock r k id) →
    ∃ k, n ≤ k ∧ DataBlockReport id (r.state k) (r.effects k)
  /-- 2.4: report read readiness and peer flow-control blockage. -/
  notifyReadable : ∀ id, Answers r (ReadableNotificationNeeded id)
    (fun k => .deliver (.readable id) ∈ r.effects k)
  notifyWriteBlocked : ∀ id, Answers r (WriteBlockedNotificationNeeded id)
    (fun k => .deliver (.writeBlocked id) ∈ r.effects k)
  /-- 3.2: signal completion after the final byte has been consumed. -/
  notifyEnd : ∀ id, Answers r (EndNotificationNeeded id)
    (fun k => .deliver (.«end» id) ∈ r.effects k)
  /-- 3.2: deliver a pending reset signal unless complete-data handling
  takes the explicitly optional path back to Data Recvd. -/
  notifyReset : ∀ id, Answers r (ResetNotificationNeeded id)
    (fun k => ∃ code, .deliver (.reset id false code) ∈ r.effects k)
  /-- 2.4 and 3.4: signal closure once both halves terminate. -/
  notifyClosed : ∀ id, Answers r (RetirementNeeded id)
    (fun k => .deliver (.closed id) ∈ r.effects k)
  /-- 13.3: lost information is sent again. -/
  retransmits : Retransmits r
  /-- 2.4 and 3.1: written bytes are sent. -/
  sendWritten : ∀ id i, Answers r (WrittenNeeded id i)
    (fun k => ∃ g, Covers id i g ∧ .wire g ∈ r.effects k)
  /-- 2.4 and 3.1: an ended stream sends a STREAM frame with FIN. -/
  sendEnd : ∀ id, Answers r (EndNeeded id)
    (fun k => ∃ g, Carries (.fin id) g ∧ .wire g ∈ r.effects k)
  /-- 2.2 (RFC MUST be able to deliver as an ordered byte stream): readable
  data is delivered at the application output boundary. A bounded concrete
  adapter must connect scheduling here to the receiver's Room. -/
  deliver : ∀ id i, Answers r (fun m => Readable m id i)
    (fun k => ∃ offset span, .deliver (.data id offset span) ∈ r.effects k ∧
      offset ≤ i ∧ i < offset + span.bytes.length)
  /-- 2.2, 3.2 and 4.2: a starved stream gets a larger MAX_STREAM_DATA. -/
  extendStream : ∀ id, Answers r (StreamStarved id)
    (fun k => ∃ s v, (r.state k).streams id = some s ∧ s.receiveLimit < v ∧
      .wire (.maxStreamData id v) ∈ r.effects k)
  /-- 2.2, 4.1 and 4.2: a starved connection gets a larger MAX_DATA. -/
  extendConnection : Answers r ConnectionStarved
    (fun k => ∃ v, (r.state k).receiveMaxData < v ∧ .wire (.maxData v) ∈ r.effects k)
  /-- 2.4 and 4.6: a peer at its stream limit gets a larger MAX_STREAMS of that
  type once the application accepts more streams. -/
  extendNames : ∀ k, Answers r (NamesStarved k)
    (fun j => ∃ dir v, ((k % 4 ≥ 2) ↔ dir = .uni) ∧ (r.state j).nameLimit k < v ∧
      .wire (.maxStreams dir v) ∈ r.effects j)

/-- RFC 9000 sections 2 through 4 and 13.3: what an engine must satisfy.
`produces` is the set of runs the engine can
produce, each already a `Run` of `MachineStep`; every one in which the engine
is scheduled fairly meets the duties. -/
def Correct (produces : Run → Prop) : Prop :=
  ∀ r, produces r → FeedbackSound r →
    (∀ n, Inv (r.state n)) ∧ (EngineScheduled r → EngineDuties r)

/-! ## Checked stream rules

These checks exercise protocol constraints and the corrected corner cases.
They do not claim implementation refinement or replace the obligations in
`Correct`. The behavioral specification above is independent of Rust code.
-/

variable {id n kind : Nat} {s t : Stream} {m next : Machine}

/-- RFC 9000 sections 2.2 and 3.2: sparse delivery never advances beyond
the received extent, and complete consumption reaches its end exactly. -/
theorem read_prefix_bounded : readPrefix delivered high ≤ high := by
  unfold readPrefix
  exact Nat.find_min' _ (Or.inl (Nat.le_refl _))

theorem read_prefix_complete (complete : ∀ i, i < high → delivered i) :
    readPrefix delivered high = high := by
  have found : high ≤ readPrefix delivered high ∨ ¬ delivered (readPrefix delivered high) :=
    Nat.find_spec (show ∃ i, high ≤ i ∨ ¬ delivered i from ⟨high, Or.inl (Nat.le_refl _)⟩)
  have upper := read_prefix_bounded (delivered := delivered) (high := high)
  rcases found with lower | missing
  · omega
  · by_contra different
    exact missing (complete _ (by omega))

/-- RFC 9000 section 2.2: optional rejection of changed bytes is available
without changing the mandatory flow-control error rules. -/
theorem changed_data_can_be_rejected (chosen : c.rejectChangedData = true)
    (conflict : ConflictingData s offset bytes) (range : offset + bytes.length < bound) :
    receiveData c s offset bytes fin = .error .protocolViolation := by
  simp [receiveData, Nat.not_le.mpr range, chosen, conflict]

/-- RFC 9000 sections 19.8 and 13.3: an old empty STREAM remains a permitted
retransmission after the high-water offset has advanced. -/
theorem empty_retransmission_allowed (phase : s.send = .send)
    (old : offset ≤ s.emitted) (written : s.emitted ≤ s.sendBytes.length)
    (credit : s.emitted ≤ s.peerLimit) (bounded : s.emitted < bound)
    (final : ∀ size, s.sendFinal = some size → offset ≤ size) :
    ∃ t, StreamStep s (.transmit (.stream s.id offset [] false))
      [.wire (.stream s.id offset [] false)] t := by
  refine ⟨_, StreamStep.transmit (next := .send) ?_ (fun _ => old) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp only [Content, List.length_nil, Nat.add_zero, List.getElem?_nil]
    exact ⟨by omega, by simp⟩
  · intro i lower upper
    simp only [List.length_nil, Nat.add_zero] at upper
    omega
  · simp
  · simp [MaySend, phase]
  · simp only [List.length_nil, Nat.add_zero]
    exact ⟨by omega, by omega⟩
  · simp
  · simpa using final
  · simp
  · simp [phase]
  · simp [phase]
    exact .data (Or.inr rfl)

/-- RFC 9000 section 13.3: data already acknowledged to this engine cannot
be selected for another STREAM output. -/
theorem known_acknowledged_data_forbidden
    (h : StreamStep s (.transmit (.stream id offset bytes fin)) effects t)
    (lower : offset ≤ i) (upper : i < offset + bytes.length) :
    ¬ s.acknowledged i := by
  cases h with
  | transmit _ _ unacknowledged _ _ _ _ _ _ _ _ => exact unacknowledged i lower upper

/-- RFC 9000 section 3.5: loss of a deferred FIN sends RESET_STREAM in the
same output batch and never emits another STREAM frame. -/
theorem deferred_fin_loss_resets (live : m.closed = false)
    (member : m.streams s.id = some s) (phase : s.send = .dataSent)
    (requested : s.resetRequested = some error) (sent : s.finSent = true)
    (notAcknowledged : s.finAcknowledged = false) :
    (lose m (.stream s.id offset [] true)).2 =
      [.wire (.resetStream s.id error (s.sendFinal.getD s.emitted)),
        .deliver (.reset s.id true error)] := by
  simp [lose, live, member, phase, requested, sent, notAcknowledged,
    HasLost, resetSend, resetFrame]

/-- RFC 9000 sections 4.1 and 13.3: a lower MAX copy cannot supersede lost
higher credit, while an equal or higher value does cover it. -/
example : ¬ SupersedesLimit .connection 20 (.maxData 10) ∧
    SupersedesLimit .connection 20 (.maxData 20) ∧
    SupersedesLimit .connection 20 (.maxData 30) := by
  norm_num [SupersedesLimit]

/-- RFC 9000 section 3.3: a terminal sender cannot emit sender frames. -/
theorem terminal_sender_forbids (terminal : SendTerminal state) :
    ¬ MaySend state (.stream id offset bytes fin) ∧
    ¬ MaySend state (.streamDataBlocked id maximum) ∧
    ¬ MaySend state (.resetStream id code size) := by
  cases state <;> simp_all [SendTerminal, MaySend]

/-- RFC 9000 section 3.3: Reset Sent forbids further STREAM data. -/
theorem reset_forbids_data :
    ¬ MaySend .resetSent (.stream id offset bytes fin) ∧
    ¬ MaySend .resetSent (.streamDataBlocked id maximum) := by
  simp [MaySend]

/-- RFC 9000 sections 2.2 and 4.1: an owned pull advances the read
position exactly once and exposes the exact buffered prefix. -/
theorem deliver_ordered (h : StreamStep s (.deliver id span) effects t) :
    t.read = s.read + span.bytes.length ∧ span.bytes ≠ [] ∧
    (∀ i b, span.bytes[i]? = some b → s.receiveBytes (s.read + i) = some b) := by
  cases h with
  | deliver _ _ _ nonempty content _ => exact ⟨rfl, nonempty, content⟩

/-- RFC 9000 section 2.2: duplicate bytes preserve the first received copy. -/
theorem insert_preserves (h : old i = some byte) :
    insertBytes old offset bytes i = some byte :=
  ByteStream.Sparse.store_of_some _ h

/-- RFC 9000 section 3.2: a gap prevents entering Data Recvd. -/
theorem gap_prevents_complete (gap : bytes i = none) (inside : i < size) :
    ¬ Complete bytes size := by
  intro complete
  obtain ⟨byte, found⟩ := complete i inside
  rw [gap] at found
  cases found

/-- RFC 9000 section 3.2: an end signal requires consumption to the final size. -/
theorem end_requires_consumption (h : StreamStep s (.endRead id) effects t) :
    s.receive = .dataReceived ∧ s.finalSize = some s.read ∧ t.receive = .dataRead := by
  cases h with
  | endRead phase complete => exact ⟨phase, complete, rfl⟩

/-- RFC 9000 section 3.2: an empty stream can signal completion without a
read request; the same transition applies after reading the last byte. -/
theorem complete_stream_can_notify (phase : s.receive = .dataReceived)
    (complete : s.finalSize = some s.read) :
    StreamStep s (.endRead s.id) [.deliver (.«end» s.id)] { s with receive := .dataRead } :=
  .endRead phase complete

/-- RFC 9000 section 3.2: a reset can be reported without a data-read request. -/
theorem reset_can_notify (phase : s.receive = .resetReceived) :
    StreamStep s (.readReset s.id) [.deliver (.reset s.id false s.receiveError)]
      { s with receive := .resetRead } := .readReset phase

/-- RFC 9000 section 3.5: an incomplete-stream abort always sends STOP_SENDING. -/
theorem incomplete_abort_sends_stop
    (phase : s.receive = .receive ∨ s.receive = .sizeKnown)
    (h : StreamStep s (.stop id code) effects t) :
    effects = [.wire (.stopSending id code)] := by
  cases h with
  | stop => rfl
  | discard complete => rcases phase with h | h <;> simp_all

/-- RFC 9000 section 3.3: receiving RESET_STREAM prevents further STOP_SENDING,
even if its application signal was suppressed in Data Recvd. -/
theorem received_reset_forbids_stop (seen : s.resetSeen = true) :
    ¬ MayReceiveControl s (.stopSending id code) := by
  simp [MayReceiveControl, seen]

/-- RFC 9000 sections 3.5 and 4.4: resetting transmission preserves receiving
flow-control and consumption positions. -/
theorem reset_preserves_receive :
    (resetSend s error).receive = s.receive ∧
    (resetSend s error).high = s.high ∧
    (resetSend s error).receiveLimit = s.receiveLimit ∧
    (resetSend s error).read = s.read := ⟨rfl, rfl, rfl, rfl⟩

/-- RFC 9000 section 4.5: a reset after sending FIN retains its wire final size. -/
theorem reset_preserves_sent_final (phase : s.send = .dataSent)
    (known : s.sendFinal = some size) :
    (resetSend s error).sendFinal = some size := by
  simp [resetSend, phase, known]

/-- RFC 9000 sections 4.1 and 4.5: unsent application data does not consume
connection credit after reset. -/
theorem reset_releases_credit :
    resetFrame (resetSend s error) =
      .resetStream s.id error (charge (resetSend s error)) := by
  simp [resetFrame, charge, resetSend, SendReset]

/-- RFC 9000 sections 2.2 and 4.1: connection credit gates every STREAM output. -/
theorem transmit_within_connection
    (h : MachineStep m (.transmit (.stream id offset bytes fin)) effects next) :
    emitted next ≤ m.peerMaxData ∧ claimed next ≤ m.peerMaxData := by
  cases h with
  | stream _ _ _ _ credit reserved => exact ⟨credit, reserved⟩

/-- RFC 9000 section 4.5: accepted FIN or reset final sizes cannot change. -/
theorem final_size_consistent (known : s.finalSize = some size)
    (consistent : ConsistentSize s endOffset fin) :
    endOffset ≤ size ∧ (fin = true → endOffset = size) := consistent.1 size known

/-- RFC 9000 sections 4.1 and 4.5: duplicate data consumes no extra credit. -/
theorem retransmission_no_credit (range : endOffset ≤ s.high) :
    max s.high endOffset = s.high := max_eq_left range

/-- RFC 9000 sections 4.1 and 11: suppressing optional final-size errors
cannot suppress a mandatory flow-control or stream-limit error. -/
theorem must_errors_close (live : m.closed = false)
    (failed : receiveFrame c m f = .error error)
    (violation : Violation m f other) (mandatory : other ≠ .finalSize) :
    (input c m f).1.closed = true := by
  have required : ¬ (error = .finalSize ∧ c.reportFinalSize = false ∧
      ∀ e, Violation m f e → e = .finalSize) := fun ⟨_, _, all⟩ => mandatory (all other violation)
  simp [input, live, failed, required, closeWith]

/-- RFC 9000 sections 2.1 and 3.2: creating a higher stream creates every
earlier stream of its type, without removing any existing stream. -/
theorem open_covers (lower : m.nextNames (id % 4) ≤ n) (upper : n ≤ id / 4) :
    ((openThrough m id).streams (4 * n + id % 4)).isSome := by
  have kind : (4 * n + id % 4) % 4 = id % 4 := by omega
  have index : (4 * n + id % 4) / 4 = n := by omega
  simp only [openThrough, Admission.Unused]
  cases h : m.streams (4 * n + id % 4) with
  | some stream => simp
  | none => simp [kind, index, lower, upper]

/-- RFC 9000 section 2.1: cumulative name counters never decrease. -/
theorem open_monotone : m.nextNames kind ≤ (openThrough m id).nextNames kind := by
  simp only [openThrough]
  split_ifs
  · exact Admission.le_advance _ _
  · exact Nat.le_refl _

/-- RFC 9000 section 4.1: a smaller MAX_DATA is ignored. -/
theorem lower_max_data_ignored (range : maximum < bound)
    (smaller : maximum ≤ m.peerMaxData) :
    receiveFrame c m (.maxData maximum) = .ok (m, []) := by
  simp [receiveFrame, Nat.not_le.mpr range, max_eq_left smaller]

/-- RFC 9000 section 4.6: MAX_STREAMS above the inclusive stream-count bound
is always an encoding error. -/
theorem excessive_stream_count_rejected (tooMany : streamBound < maximum) :
    receiveFrame c m (.maxStreams dir maximum) = .error .encoding := by
  simp [receiveFrame, tooMany]

/-- RFC 9000 sections 4.2 and 4.6: BLOCKED inputs grant no credit. -/
theorem blocked_frames_inert (range : maximum < bound)
    (streamRange : count ≤ streamBound) :
    receiveFrame c m (.dataBlocked maximum) = .ok (m, []) ∧
    receiveFrame c m (.streamsBlocked dir count) = .ok (m, []) := by
  simp [receiveFrame, Nat.not_le.mpr range, Nat.not_lt.mpr streamRange]

/-- RFC 9000 section 4.1: elapsed milliseconds never move the clock backwards. -/
theorem tick_advances (h : MachineStep m (.tick elapsed count) effects next) :
    next.nowMs = m.nowMs + elapsed ∧ next.ackElicitingInFlight = count := by
  cases h with
  | tick => exact ⟨rfl, rfl⟩
  | stream _ _ step _ _ _ => cases step

/-- RFC 9000 section 3.3: a closed connection emits no more stream frames. -/
theorem closed_input_absorbing (closed : m.closed = true) :
    input c m frame = (m, []) := by simp [input, closed]

/-! ## RFC examples and rejected runs -/

/-- RFC 9000 section 3.1, Figure 2: a complete clean sender run. -/
private def cleanSendRun : List (SendState × SendMessage × SendState) :=
  [(.ready, .data, .send), (.send, .finish, .dataSent),
   (.dataSent, .acknowledge, .dataReceived)]

example : ∀ edge ∈ cleanSendRun, SendStep edge.1 edge.2.1 edge.2.2 := by
  intro edge member
  simp only [cleanSendRun, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact .data (.inl rfl)
  · exact .finish (.inr rfl)
  · exact .acknowledge

/-- RFC 9000 section 3.3: a terminal sender cannot restart the run. -/
private def reopenedSendRun : List (SendState × SendMessage × SendState) :=
  cleanSendRun ++ [(.dataReceived, .data, .send)]

example : ¬ (∀ edge ∈ reopenedSendRun, SendStep edge.1 edge.2.1 edge.2.2) := by
  intro valid
  have bad := valid (.dataReceived, .data, .send) (by simp [reopenedSendRun])
  cases bad with
  | data allowed => cases allowed <;> contradiction

/-- RFC 9000 section 3.2, Figure 3: FIN, complete reassembly, then application read. -/
example : ReceiveStep .receive .fin .sizeKnown ∧
    ReceiveStep .sizeKnown .complete .dataReceived ∧
    ReceiveStep .dataReceived .read .dataRead :=
  ⟨.fin, .complete, .read⟩

/-- RFC 9000 section 19.11: server uni limit three permits three, seven,
and eleven but rejects fifteen at preparation, including its implicit lower streams. -/
private def threeStreams : Parameters := ⟨100, 100, 100, 100, 3, 3, fun _ => streamBound⟩

example : (prepare (init false threeStreams threeStreams) 11 false).isOk = true := by
  decide

example : prepare (init false threeStreams threeStreams) 15 false = .error .streamLimit := by
  rfl

example : createdIds (init true threeStreams threeStreams) 11 = [3, 7, 11] := by
  rfl

example : MachineStep (openThrough (init true threeStreams threeStreams) 7) (.open .uni)
    [.deliver (.opened 11 true)]
    { openThrough (openThrough (init true threeStreams threeStreams) 7) 11 with
      openDemand := Function.update (init true threeStreams threeStreams).openDemand .uni false } := by
  exact .open rfl rfl (by decide) rfl

example : ¬ ∃ after, MachineStep (openThrough (init true threeStreams threeStreams) 11)
    (.open .uni) [.deliver (.opened 15 true)] after := by
  rintro ⟨after, bad⟩
  cases bad with
  | stream _ _ step _ _ _ => cases step
  | «open» live kind credit name =>
    subst kind
    have impossible : ¬ ((openThrough (init true threeStreams threeStreams) 11).nextNames 3 <
        (openThrough (init true threeStreams threeStreams) 11).nameLimit 3) := by decide
    exact impossible credit.1

/-- RFC 9000 section 2.2: gap and duplicate input do not invent missing bytes. -/
example : insertBytes (fun _ => none) 2 [10, 11] 0 = none ∧
    insertBytes (insertBytes (fun _ => none) 2 [10, 11]) 2 [99] 2 = some 10 := by
  decide

end

end QuicStreamSpec
