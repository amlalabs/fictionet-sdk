module
public import Mathlib.Tactic
@[expose] public section

/-!
# QUIC streams: RFC 9000 sections 2, 3, 4 and 19 in Lean

This file states what a correct QUIC stream engine must do: the stream part of
RFC 9000 (sections 2, 3 and 4), the stream frames of section 19, the transport
parameters of section 18.2 that set the initial limits, and the retransmission
rules of section 13.3 for those frames. It imports nothing from any
implementation. An engine is correct (`Correct`) when every run it can produce
is a `Run` of `MachineStep`, and every such run that schedules the engine
fairly (`EngineScheduled`) meets `EngineDuties`.

## How the parts fit

* `MachineStep` is every transition the engine may take, including every input
  the engine must accept in every state: decoded frames from the peer
  (`input`), acknowledgement and loss reports from the lower layer
  (`acknowledge`, `.lost`), and connection close.
* Where the RFC leaves a choice (MAY, SHOULD, or "X or Y"), the choice is an
  argument of the transition (`Choice`, the free maximum of a MAX frame, the
  frames a sender picks), so each permitted behavior is a separate transition.
* `Names`, `FlowControl` and `Valid` are the safety invariants; theorem
  `step_preserves` proves that every transition keeps them, and `run_inv`
  that every state of a run satisfies them. `open_fresh` (2.1: no stream ID
  reuse), `stream_frames_permitted` (3.3: frame permissions by state),
  `transmit_within_connection` (4.1), `stop_requires_reset` (3.5),
  `reset_releases_credit` (4.5), `initial_limits` (18.2), `input_total` and
  `feedback_total` (every input in every state) state single-step rules.
* `EngineDuties` are the engine's own liveness requirements: retransmitting
  lost information (13.3), sending what the application wrote and ended
  (2.4, 3.1), delivering readable data (2.2), extending credit to an
  application that is reading (2.2, 3.2, 4.2), and raising the stream limit
  for an application that accepts more streams (4.6). They are requirements
  on the engine, not hypotheses that make the theorems easy. They are
  required of every run in which the engine gets a step whenever one of its
  outputs stays enabled (`EngineScheduled`, weak fairness): the environment
  picks every input, and a run that never lets the engine act could not meet
  any duty.
* `Violation` lists every error condition a received frame can meet. When a
  frame meets several, the engine may close with the code of any of them or
  with PROTOCOL_VIOLATION or INTERNAL_ERROR (11: "an endpoint MAY use any
  applicable error code"); theorem `input_close_applicable` proves the close
  code is always one of these.
* `EngineScheduled`, `LossDetection`, `FairDelivery` and `PeerFinalFair`
  are the only assumptions about the environment: the scheduler eventually
  runs an engine that has something to do, the lower layer eventually reports each
  frame acknowledged or lost (RFC 9002), information sent infinitely often is
  eventually delivered, and the peer obeys sections 3.5, 4.5 and 13.3.
* The progress theorems (`byte_progress`, `fin_progress`, `reset_progress`,
  `termination_progress`, `finish_progress`, `write_progress`,
  `read_progress`, `cancellation_progress`) derive the RFC's outcomes from
  those duties and assumptions.

## Engine policy and RFC requirements

Docstrings say "RFC MUST" for requirements and "engine policy" for a choice the
RFC permits and this engine fixes. One choice is fixed: a RESET_STREAM or
STREAM_DATA_BLOCKED frame for a locally initiated stream that does not exist
yet is a connection error, like the other stream frames (19.4 and 19.13 name
no error for these two, so the engine applies the 20.1 definition of
STREAM_STATE_ERROR). Its close code is still any applicable code (11).

## Left out, with reasons

* 2.3 prioritization (SHOULD): any order of enabled outputs is a run here, so
  every scheduling policy is allowed; priorities do not change correctness.
* 4.3 performance guidance: it has no requirement.
* Wire encoding (section 16 variable-length integers; the OFF, LEN and FIN
  bits of 19.8; the Frame Type and Reason Phrase of 19.19): the engine takes
  decoded frames from the connection layer. Values that cannot be encoded
  are still rejected where 19.4 to 19.14 require it.
* Transport parameter validation (7.4, 18.2, TRANSPORT_PARAMETER_ERROR) and
  remembered 0-RTT limits (7.4.1): the connection checks them; the engine
  starts from validated `Parameters` (`Parameters.Valid`).
* Out-of-order delivery and PROTOCOL_VIOLATION on changed data (2.2 MAY):
  this engine offers neither. Data received twice keeps its first copy.
* Loss detection, timers and the idle timeout (RFC 9002, 10.1): they belong
  to the lower layer and appear here as the acknowledge, lost and closed
  inputs and the assumptions `LossDetection` and `FairDelivery`.
* DATA_BLOCKED, STREAM_DATA_BLOCKED and STREAMS_BLOCKED (4.1, 4.6, 19.12 to
  19.14 SHOULD) and their repair after loss (13.3): permitted outputs with no
  duty, because sending them at all is only a SHOULD.
* CRYPTO, ACK, PADDING, PING, connection ID, token, path and HANDSHAKE_DONE
  frames: other engines handle them.
-/

namespace QuicStreamSpec

open scoped Classical

noncomputable section

/-- RFC 9000 sections 2.1 and 19.8: exclusive bound on offsets and identifiers. -/
def bound : Nat := 2 ^ 62

/-- RFC 9000 sections 4.6 and 19.11: inclusive bound on stream counts. -/
def streamBound : Nat := 2 ^ 60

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
Acknowledgement here means acknowledgement of ALL data and FIN, not one packet. -/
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

/-- RFC 9000 sections 19.4, 19.5, 19.8 through 19.14 and 19.19.
These are decoded frames: optional offsets and lengths have already been resolved.
The length is the payload list length; packet framing belongs to the lower layer. -/
inductive Frame where
  | stream (id offset : Nat) (bytes : List UInt8) (fin : Bool)
  | resetStream (id error finalSize : Nat)
  | stopSending (id error : Nat)
  | maxData (maximum : Nat)
  | maxStreamData (id maximum : Nat)
  | maxStreams (unidirectional : Bool) (maximum : Nat)
  | dataBlocked (maximum : Nat)
  | streamDataBlocked (id maximum : Nat)
  | streamsBlocked (unidirectional : Bool) (maximum : Nat)
  | close (application : Bool) (error : Nat)
  deriving DecidableEq

/-- RFC 9000 section 2.4: the application observations provided by the engine. -/
inductive Event where
  | opened (id : Nat) (isLocal : Bool)
  | writable (id more : Nat)
  | data (id offset : Nat) (bytes : List UInt8)
  | «end» (id : Nat)
  | reset (id : Nat) (sending : Bool) (error : Nat)
  | closed (id : Nat)
  | blocked (unidirectional : Bool)
  | connectionClosed (error : Option Error)
  deriving DecidableEq

/-- RFC 9000 sections 2.4 and 3: wire sends and application deliveries are distinct. -/
inductive Effect where
  | wire (frame : Frame)
  | deliver (event : Event)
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

/-- RFC 9000 sections 4.6, 16 and 18.2: the connection has validated the
parameters; a stream count above 2^60 is a TRANSPORT_PARAMETER_ERROR there. -/
structure Parameters.Valid (p : Parameters) : Prop where
  maxData : p.maxData < bound
  bidiLocal : p.bidiLocal < bound
  bidiRemote : p.bidiRemote < bound
  uni : p.uni < bound
  streamsBidi : p.streamsBidi ≤ streamBound
  streamsUni : p.streamsUni ≤ streamBound

/-- RFC 9000 sections 2.2, 3, 4.5 and 13.3: offsets are absolute, byte
histories persist, and sparse acknowledgement is distinct from the highest
offset sent. Reservations and read credit describe the application interface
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
  emitted : Nat
  sent : Nat → Prop
  acknowledged : Nat → Prop
  sendFinal : Option Nat
  finSent : Bool
  finAcknowledged : Bool
  resetRequested : Option Nat
  writeCredit : Nat
  peerLimit : Nat
  receiveBytes : Nat → Option UInt8
  high : Nat
  finalSize : Option Nat
  read : Nat
  readCredit : Nat
  receiveLimit : Nat
  limitKnown : Nat
  stopped : Bool
  stopAcknowledged : Bool
  sendError : Nat
  receiveError : Nat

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

/-- RFC 9000 section 2.1: the initiator bit is relative to the local endpoint. -/
def Local (m : Machine) (id : Nat) : Bool := (id % 2 == 1) == m.server

/-- RFC 9000 section 18.2: the limit on what this endpoint may send on stream
`id` comes from the peer's parameters. On a locally opened bidirectional stream
the peer sent it as initial_max_stream_data_bidi_remote; on a peer-opened one
as bidi_local; on a locally opened unidirectional stream as uni. A
peer-opened unidirectional stream has no sending part. -/
def initialSendLimit (m : Machine) (id : Nat) : Nat :=
  if id % 4 ≥ 2 then (if Local m id then m.peerParameters.uni else 0)
  else if Local m id then m.peerParameters.bidiRemote else m.peerParameters.bidiLocal

/-- RFC 9000 section 18.2: the limit on what the peer may send on stream `id`
is this endpoint's own parameter: bidi_local on streams it opened, bidi_remote
on bidirectional streams the peer opened, and uni on unidirectional streams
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
    writeCredit := 0, peerLimit := initialSendLimit m id,
    receiveBytes := fun _ => none, high := 0, finalSize := none,
    read := 0, readCredit := 0, receiveLimit := initialReceiveLimit m id,
    limitKnown := initialReceiveLimit m id, stopped := false,
    stopAcknowledged := false, sendError := 0, receiveError := 0 }

/-- RFC 9000 sections 4.6 and 18.2: initial stream-count limits per stream
type. This endpoint may open as many streams as the peer's
initial_max_streams_bidi or _uni allows, and the peer as many as this
endpoint's own. -/
def initialNameLimit (server : Bool) (lp pp : Parameters) (kind : Nat) : Nat :=
  if kind % 4 ≥ 2 then (if (kind % 2 == 1) == server then pp.streamsUni else lp.streamsUni)
  else if (kind % 2 == 1) == server then pp.streamsBidi else lp.streamsBidi

/-- RFC 9000 sections 4.1, 7.4 and 18.2: the state when the handshake has
completed, before any stream exists. initial_max_data is equivalent to a
MAX_DATA frame, and initial_max_streams to a MAX_STREAMS frame, that the peer
has already received. -/
def init (server : Bool) (lp pp : Parameters) : Machine where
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
creates every preceding missing name of the same type. -/
def openThrough (m : Machine) (id : Nat) : Machine :=
  { m with
    streams := fun j => match m.streams j with
      | some s => some s
      | none =>
          if j % 4 = id % 4 ∧ m.nextNames (id % 4) ≤ j / 4 ∧ j / 4 ≤ id / 4
          then some (initial m j) else none,
    nextNames := fun k => if k = id % 4 then max (m.nextNames k) (id / 4 + 1) else m.nextNames k }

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

/-- RFC 9000 sections 4.1 and 19.9: connection totals add one quantity over all
streams ever created. Retired streams stay in the sum. -/
noncomputable def total (m : Machine) (f : Stream → Nat) : Nat :=
  ∑ i ∈ Finset.range bound, ((m.streams i).map f).getD 0

/-- RFC 9000 sections 4.1, 4.4 and 19.9: highest offsets, not payload lengths,
are summed. -/
noncomputable def received (m : Machine) : Nat := total m (·.high)

/-- RFC 9000 sections 4.1 and 19.9: retransmissions consume no new credit. -/
noncomputable def emitted (m : Machine) : Nat := total m (·.emitted)

/-- RFC 9000 sections 2.4, 4.1 and 4.5: connection credit a stream holds.
Before a reset it is the written bytes plus the reservation; after
RESET_STREAM it is the final size, the credit the stream consumed (4.5), so
written but unsent bytes are released. -/
def charge (s : Stream) : Nat :=
  if SendReset s.send then s.sendFinal.getD s.emitted else s.sendBytes.length + s.writeCredit

/-- RFC 9000 sections 2.4 and 4.1: reservations share connection credit. -/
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
Conflicting retransmissions need not cause an error at this receiver. -/
def insertBytes (old : Nat → Option UInt8) (offset : Nat) (bytes : List UInt8)
    (i : Nat) : Option UInt8 :=
  match old i with
  | some b => some b
  | none => if offset ≤ i then bytes[i - offset]? else none

/-- RFC 9000 section 3.2: coverage means every offset below the final size,
not just seeing the largest offset or receiving the same byte several times. -/
def Complete (bytes : Nat → Option UInt8) (size : Nat) : Prop :=
  ∀ i, i < size → ∃ b, bytes i = some b

/-- The choices RFC 9000 leaves to the receiver of a frame. Each received frame
may be handled with any valid choice. -/
structure Choice where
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
  request in `resetRequested`. The deferred RESET_STREAM is the reset
  transition `StreamStep.reset`, which stays enabled in Data Sent with any
  application error code, so the engine can send it when outstanding data is
  declared lost (3.5: it "SHOULD send a RESET_STREAM frame instead of
  retransmitting the data"); once all data is acknowledged the stream is in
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
  { s with
    receive := dataPhase s.receive c.keepAfterReset finalSize (Complete data),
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
change"). The reservation is released; the receiving part is untouched (4.4). -/
def resetSend (s : Stream) (error : Nat) : Stream :=
  { s with
    send := .resetSent,
    sendFinal := some (if s.send = .dataSent then s.sendFinal.getD s.emitted else s.emitted),
    writeCredit := 0, sendError := error }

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
def raiseOwnLimit (m : Machine) (uni : Bool) (maximum : Nat) (k : Nat) : Nat :=
  if ((k % 4 ≥ 2) ↔ uni = true) ∧ ((k % 2 == 1) == m.server) = true
  then max (m.nameLimit k) maximum else m.nameLimit k

/-- RFC 9000 sections 19.4 through 19.14 and 19.19: all authenticated frame
inputs have an outcome. Error checking occurs before effects are released.
MAX values use max, so values that do not increase a limit are ignored (4.1,
4.6, 19.11 MUST). Blocked frames grant no credit and change nothing but
stream creation. STOP_SENDING in Ready or Send MUST produce RESET_STREAM
(3.5); in Data Sent the engine may defer it, and then records the request. -/
noncomputable def receiveFrame (c : Choice) (m : Machine) (f : Frame) :
    Except Error (Machine × List Effect) :=
  match f with
  | .stream id offset bytes fin =>
      match prepare m id false with
      | .error e => .error e
      | .ok (p, s, events) => commit p id events (receiveData c s offset bytes fin)
  | .resetStream id error size =>
      match prepare m id false with
      | .error e => .error e
      | .ok (p, s, events) => commit p id events (receiveReset c s error size)
  | .stopSending id error =>
      if error ≥ bound then .error .encoding else
      match prepare m id true with
      | .error e => .error e
      | .ok (p, s, events) =>
          if s.send = .ready ∨ s.send = .send ∨ (s.send = .dataSent ∧ c.deferReset = false) then
            .ok (replace p id (resetSend s (c.resetCode.getD error)),
              events ++ [.wire (resetFrame (resetSend s (c.resetCode.getD error))),
                .deliver (.reset id true error)])
          else if s.send = .dataSent then
            .ok (replace p id { s with resetRequested := some (c.resetCode.getD error) }, events)
          else .ok (p, events)
  | .maxStreamData id maximum =>
      if maximum ≥ bound then .error .encoding else
      match prepare m id true with
      | .error e => .error e
      | .ok (p, s, events) => .ok (replace p id { s with peerLimit := max s.peerLimit maximum }, events)
  | .streamDataBlocked id maximum =>
      if maximum ≥ bound then .error .encoding else
      match prepare m id false with
      | .error e => .error e
      | .ok (p, _, events) => .ok (p, events)
  | .maxData maximum =>
      if maximum ≥ bound then .error .encoding
      else .ok ({ m with peerMaxData := max m.peerMaxData maximum }, [])
  | .maxStreams uni maximum =>
      if maximum > streamBound then .error .encoding
      else .ok ({ m with nameLimit := raiseOwnLimit m uni maximum }, [])
  | .dataBlocked maximum =>
      if maximum ≥ bound then .error .encoding else .ok (m, [])
  | .streamsBlocked _ maximum =>
      if maximum > streamBound then .error .encoding
      else .ok (m, [])
  | .close _ error =>
      if error ≥ bound then .error .encoding
      else .ok ({ m with closed := true }, [.deliver (.connectionClosed none)])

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
def closeWith (m : Machine) (e : Error) : Machine × List Effect :=
  ({ m with closed := true }, [.wire (.close false (errorCode e)), .deliver (.connectionClosed (some e))])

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
condition a received frame meets, independent of the order in which an
implementation checks them. A value that cannot be encoded as a
variable-length integer is FRAME_ENCODING_ERROR (16); data beyond 2^62-1 is
FRAME_ENCODING_ERROR or FLOW_CONTROL_ERROR (19.8); a MAX_STREAMS above 2^60 is
FRAME_ENCODING_ERROR (4.6, 19.11); a STREAMS_BLOCKED above 2^60 is
STREAM_LIMIT_ERROR or FRAME_ENCODING_ERROR (19.14). -/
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
  | .close _ error, e => e = .encoding ∧ error ≥ bound

/-- RFC 9000 section 11: "an endpoint MAY use any applicable error code when it
detects an error condition; a generic error code (such as PROTOCOL_VIOLATION
or INTERNAL_ERROR) can always be used in place of specific error codes". -/
def Applicable (m : Machine) (f : Frame) (e : Error) : Prop :=
  Violation m f e ∨ e = .protocolViolation ∨ e = .internal

/-- RFC 9000 section 11: the code a connection error is reported with: the
receiver's chosen code when it is applicable to the frame, otherwise the code
of the error found (`input_close_applicable` proves it applicable). -/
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
        else closeWith m (closeCodeFor c m f e)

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
    { t with send := if s.send = SendState.dataSent ∧ AllAcknowledged t then SendState.dataReceived else s.send }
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
  | .maxStreams uni maximum =>
      { m with nameLimitKnown := fun k =>
          if ((k % 4 ≥ 2) ↔ uni = true) ∧ ((k % 2 == 1) == m.server) = false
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
def MayReceiveControl (s : ReceiveState) (f : Frame) : Prop :=
  match f with
  | .maxStreamData .. => s = .receive
  | .stopSending .. => s = .receive ∨ s = .sizeKnown ∨ s = .dataReceived ∨ s = .dataRead
  | _ => True

/-- RFC 9000 sections 2.4, 3.1, 3.2 and 13.3: commands, frame inputs and
delivery feedback at the engine interface. Frame sends are separate from
application writes. -/
inductive Action where
  | receive (frame : Frame)
  | transmit (frame : Frame)
  | grant (id more : Nat)
  | write (id : Nat) (bytes : List UInt8)
  | finish (id : Nat)
  | reset (id error : Nat)
  | read (id more : Nat)
  | stop (id error : Nat)
  | deliver (id : Nat) (bytes : List UInt8)
  | endRead (id : Nat)
  | readReset (id : Nat)
  | acknowledge (frame : Frame)
  | lost (frame : Frame)
  | open (unidirectional : Bool)
  | accept (unidirectional : Bool) (count : Nat)
  | close (application : Bool) (error : Nat)
  | closed
  | retire (id : Nat)
  deriving DecidableEq

/-- RFC 9000 sections 2.4, 3 and 4: local stream operations, their exact effects,
and the corresponding state changes. No edge silently authorizes an invalid send. -/
inductive StreamStep : Stream → Action → List Effect → Stream → Prop where
  /-- 2.4 and 4.1: the application may reserve stream credit up to the peer's limit. -/
  | grant (live : s.send = .ready ∨ s.send = .send) (notFinished : s.sendFinal = none)
      (credit : s.sendBytes.length + s.writeCredit + more ≤ s.peerLimit) :
      StreamStep s (.grant s.id more) [.deliver (.writable s.id more)]
        { s with writeCredit := s.writeCredit + more }
  /-- 2.4: written data uses reserved credit and joins the immutable history. -/
  | write (live : s.send = .ready ∨ s.send = .send) (notFinished : s.sendFinal = none)
      (credit : bytes.length ≤ s.writeCredit) :
      StreamStep s (.write s.id bytes) []
        { s with sendBytes := s.sendBytes ++ bytes, writeCredit := s.writeCredit - bytes.length }
  /-- 2.4 and 3.1: the application ends the stream; the final size is fixed. -/
  | finish (live : s.send = .ready ∨ s.send = .send) (first : s.sendFinal = none) :
      StreamStep s (.finish s.id) []
        { s with sendFinal := some s.sendBytes.length, writeCredit := 0 }
  /-- 2.2, 3.1, 3.3, 4.1 and 4.5 (RFC MUST): STREAM frames carry history bytes,
  only in Ready, Send or Data Sent, within the peer's stream limit, never at or
  beyond the final size, and FIN carries the final size. In Data Sent only
  retransmission happens. An empty frame carries the offset of the next byte
  that would be sent (19.8: "When a Stream Data field has a length of 0, the
  offset in the STREAM frame is the offset of the next byte that would be
  sent"), so `emitted` stays one past the highest byte sent (4.5). -/
  | transmit (content : Content s offset bytes)
      (empty : bytes = [] → offset = s.emitted)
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
          finSent := s.finSent || fin }
  /-- 3.1, 4.1 and 19.13: STREAM_DATA_BLOCKED only in Ready or Send, at the limit. -/
  | blocked (phase : SendStep s.send .blocked .send) (atLimit : s.sendBytes.length ≥ s.peerLimit) :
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
  /-- 2.4: the application asks to read more bytes. -/
  | read (enabled : ¬ ReceiveTerminal s.receive) :
      StreamStep s (.read s.id more) [] { s with readCredit := s.readCredit + more }
  /-- 2.2 and 3.2: delivery is in order, from the next unread offset. In Reset
  Recvd, buffered data may still be delivered or may be dropped (3.2: "there is
  no requirement that stream data not be delivered if a RESET_STREAM is
  received. An implementation MAY interrupt delivery of stream data"), so
  delivery there is a permitted transition with no duty (`Readable`). -/
  | deliver (live : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
        s.receive = .resetReceived)
      (accepting : s.stopped = false) (credit : bytes.length ≤ s.readCredit)
      (nonempty : bytes ≠ [])
      (content : ∀ i b, bytes[i]? = some b → s.receiveBytes (s.read + i) = some b)
      (range : s.read + bytes.length ≤ s.high) :
      StreamStep s (.deliver s.id bytes) [.deliver (.data s.id s.read bytes)]
        { s with read := s.read + bytes.length, readCredit := s.readCredit - bytes.length }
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
        s.receive = .dataRead) (code : error < bound) :
      StreamStep s (.stop s.id error) [.wire (.stopSending s.id error)]
        { s with
          stopped := true
          receiveError := error
          read := if s.receive = .dataReceived then s.high else s.read
          receive := if s.receive = .dataReceived then .dataRead else s.receive }
  /-- 3.3, 3.5 and 13.3: STOP_SENDING may be sent again in any state where it
  may be sent. -/
  | retransmitStop (phase : s.receive = .receive ∨ s.receive = .sizeKnown ∨
        s.receive = .dataReceived ∨ s.receive = .dataRead) (stopped : s.stopped = true) :
      StreamStep s (.transmit (.stopSending s.id s.receiveError))
        [.wire (.stopSending s.id s.receiveError)] s
  /-- 3.3 and 3.5: abort reading without a frame. In Recv or Size Known,
  STOP_SENDING is a SHOULD (3.5: "the transport SHOULD signal this by sending
  a STOP_SENDING frame"), so not sending it is permitted; in Data Recvd it is
  only a MAY (3.3). The code is kept for a STOP_SENDING sent later
  (`retransmitStop`). In Data Recvd the buffered data is discarded and reading
  ends. -/
  | discard (phase : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived)
      (code : error < bound) :
      StreamStep s (.stop s.id error) []
        { s with
          stopped := true
          receiveError := error
          read := if s.receive = .dataReceived then s.high else s.read
          receive := if s.receive = .dataReceived then .dataRead else s.receive }
  /-- 3.2, 3.3, 4.1, 4.2 and 19.10: MAX_STREAM_DATA only in Recv; any value may
  be sent, and one that is not larger has no effect (4.1). -/
  | advertiseStreamData (phase : s.receive = .receive) (range : maximum < bound) :
      StreamStep s (.transmit (.maxStreamData s.id maximum)) [.wire (.maxStreamData s.id maximum)]
        { s with receiveLimit := max s.receiveLimit maximum }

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
      (sendCredit : emitted (replace m s.id t) ≤ m.peerMaxData)
      (reserved : claimed (replace m s.id t) ≤ m.peerMaxData) :
      MachineStep m a effects (replace m s.id t)
  /-- 2.1 and 4.6 (RFC MUST NOT exceed the peer's limit): the next name of the type. -/
  | open (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if uni then 2 else 0))
      (credit : m.nextNames k < m.nameLimit k ∧ m.nextNames k < streamBound)
      (name : streamId = 4 * m.nextNames k + k) :
      MachineStep m (.open uni) [.deliver (.opened streamId true)] (openThrough m streamId)
  /-- 2.4 and 4.6: opening at the limit reports that the application is blocked. -/
  | blocked (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if uni then 2 else 0))
      (limit : m.nameLimit k ≤ m.nextNames k) :
      MachineStep m (.open uni) [.deliver (.blocked uni)] m
  /-- 2.4 and 4.6: the application says how many streams of a type the peer
  opens it is ready to accept in all. Lowering it has no effect. -/
  | accept (live : m.closed = false)
      (kind : k = (if m.server then 0 else 1) + (if uni then 2 else 0)) :
      MachineStep m (.accept uni count) []
        { m with acceptLimit := fun j => if j = k then max (m.acceptLimit k) count else m.acceptLimit j }
  /-- 4.1, 4.2 and 19.9: any MAX_DATA value may be sent; a smaller one has no effect. -/
  | maxData (live : m.closed = false) (range : maximum < bound) :
      MachineStep m (.transmit (.maxData maximum)) [.wire (.maxData maximum)]
        { m with receiveMaxData := max m.receiveMaxData maximum }
  /-- 4.6 and 19.11: MAX_STREAMS for a type the peer opens; a smaller one has no effect. -/
  | maxStreams (live : m.closed = false)
      (kind : k = (if m.server then 0 else 1) + (if uni then 2 else 0))
      (range : maximum ≤ streamBound) :
      MachineStep m (.transmit (.maxStreams uni maximum)) [.wire (.maxStreams uni maximum)]
        { m with nameLimit := fun j => if j = k then max (m.nameLimit k) maximum else m.nameLimit j }
  /-- 4.1 and 19.12: DATA_BLOCKED at the connection limit. -/
  | dataBlocked (live : m.closed = false) (atLimit : emitted m = m.peerMaxData) :
      MachineStep m (.transmit (.dataBlocked m.peerMaxData)) [.wire (.dataBlocked m.peerMaxData)] m
  /-- 4.6 and 19.14: STREAMS_BLOCKED at the stream limit. -/
  | streamsBlocked (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if uni then 2 else 0))
      (atLimit : m.nextNames k = m.nameLimit k) :
      MachineStep m (.transmit (.streamsBlocked uni (m.nameLimit k)))
        [.wire (.streamsBlocked uni (m.nameLimit k))] m
  /-- 3.4: a stream whose parts are both terminal is reported closed; its
  accounting stays (4.6 and 19.11: closed streams count toward limits). -/
  | retire (live : m.closed = false) (member : m.streams name = some s)
      (send : SendTerminal s.send) (receive : ReceiveTerminal s.receive) :
      MachineStep m (.retire name) [.deliver (.closed name)] m
  /-- 10.2 and 19.19: the application closes the connection. -/
  | close (live : m.closed = false) (code : error < bound) :
      MachineStep m (.close app error) [.wire (.close app error), .deliver (.connectionClosed none)]
        { m with closed := true }
  /-- 10 and 19.19: the connection reports closure (idle timeout, draining). -/
  | closed : MachineStep m .closed [.deliver (.connectionClosed none)] { m with closed := true }
  /-- 3.1 and 13.3: acknowledgement of any frame, in any state. -/
  | acknowledge : MachineStep m (.acknowledge f) [] (acknowledge m f)
  /-- 13.3: loss of any frame, in any state. The state is unchanged; the
  retransmission duty it creates is in `EngineDuties`. -/
  | lost : MachineStep m (.lost f) [] m

/-! ## Safety invariants -/

/-- RFC 9000 sections 2.1 and 4.6: stream IDs are bounded and each stream sits
under its own ID, all lower names of a type exist, and each type's cumulative
count stays within its advertised limit, itself at most 2^60. -/
structure Names (m : Machine) : Prop where
  keyed : ∀ id s, m.streams id = some s → s.id = id ∧ id < bound ∧ id / 4 < m.nextNames (id % 4)
  limits : ∀ kind, kind < 4 → m.nextNames kind ≤ m.nameLimit kind ∧ m.nameLimit kind ≤ streamBound
  lower : ∀ kind n, kind < 4 → n < m.nextNames kind → (m.streams (4 * n + kind)).isSome

/-- RFC 9000 sections 2.2, 3.1, 3.2, 4.1 and 4.5: per-stream safety facts. -/
structure StreamSafe (s : Stream) : Prop where
  emittedBelow : s.emitted ≤ s.sendBytes.length
  reserved : s.sendBytes.length + s.writeCredit ≤ s.peerLimit
  peerLimitBound : s.peerLimit < bound
  readBelow : s.read ≤ s.high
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

/-- RFC 9000 section 18.2: the validated parameters stay as they were. -/
def Valid (m : Machine) : Prop := m.localParameters.Valid ∧ m.peerParameters.Valid

/-- RFC 9000 sections 2.1, 4 and 18.2: all safety invariants together. -/
def Inv (m : Machine) : Prop := Valid m ∧ Names m ∧ FlowControl m

/-! ## Runs, engine duties and environment assumptions -/

/-- RFC 9000 sections 7.4 and 18.2: a machine at the end of a handshake with
validated parameters. -/
def Initial (m : Machine) : Prop :=
  ∃ server lp pp, lp.Valid ∧ pp.Valid ∧ m = init server lp pp

/-- RFC 9000 sections 2.2 and 3: an infinite execution from the start of the
connection, with its actual inputs, outputs and states. -/
structure Run where
  state : Nat → Machine
  action : Nat → Action
  effects : Nat → List Effect
  step : ∀ n, MachineStep (state n) (action n) (effects n) (state (n + 1))
  start : Initial (state 0)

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
  data : ∀ n f id i, r.action n = .lost f → Covers id i f →
    After r n (ByteNeeded id i) (fun k => ∃ g, Covers id i g ∧ .wire g ∈ r.effects k)
  fin : ∀ n f id, r.action n = .lost f → Carries (.fin id) f →
    After r n (FinNeeded id) (fun k => ∃ g, Carries (.fin id) g ∧ .wire g ∈ r.effects k)
  reset : ∀ n f id, r.action n = .lost f → Carries (.reset id) f →
    After r n (ResetNeeded id) (fun k => ∃ g, Carries (.reset id) g ∧ .wire g ∈ r.effects k)
  stop : ∀ n f id, r.action n = .lost f → Carries (.stop id) f →
    After r n (StopNeeded id) (fun k => ∃ g, Carries (.stop id) g ∧ .wire g ∈ r.effects k)
  streamLimit : ∀ n id v, r.action n = .lost (.maxStreamData id v) →
    After r n (StreamLimitNeeded id) (fun k => ∃ s v', (r.state k).streams id = some s ∧
      s.receiveLimit ≤ v' ∧ .wire (.maxStreamData id v') ∈ r.effects k)
  dataLimit : ∀ n v, r.action n = .lost (.maxData v) →
    After r n DataLimitNeeded (fun k => ∃ v', (r.state k).receiveMaxData ≤ v' ∧
      .wire (.maxData v') ∈ r.effects k)
  nameLimit : ∀ n uni v k, r.action n = .lost (.maxStreams uni v) →
    k = ((if (r.state n).server then 0 else 1) + if uni then 2 else 0) →
    After r n (NameLimitNeeded k) (fun j => ∃ v', (r.state j).nameLimit k ≤ v' ∧
      .wire (.maxStreams uni v') ∈ r.effects j)

/-- RFC 9000 sections 2.4 and 3.1 ("In the Send state, an endpoint transmits
... stream data"): a written byte is eventually sent, unless the stream is
reset or the connection closes. -/
def WrittenNeeded (id i : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ (s.send = .ready ∨ s.send = .send) ∧
    i < s.sendBytes.length ∧ ¬ s.sent i

/-- RFC 9000 sections 2.4 and 3.1: an ended stream eventually sends its FIN. -/
def EndNeeded (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ (s.send = .ready ∨ s.send = .send) ∧
    s.sendFinal.isSome

/-- RFC 9000 section 3.2: only a contiguous available byte with application
credit is currently deliverable. Aborted reading creates no delivery
obligation, and neither does Reset Recvd (3.2: "An implementation MAY
interrupt delivery of stream data"). -/
def Readable (m : Machine) (id i : Nat) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.read = i ∧
    i < s.high ∧ s.readCredit > 0 ∧ s.stopped = false ∧
    (s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived) ∧
    ∃ b, s.receiveBytes i = some b

/-- RFC 9000 sections 2.2, 3.2 and 4.2: a stream whose peer has used all its
credit while the application has read everything and asks for more. Reading
the stream past this point needs a larger MAX_STREAM_DATA, so a receiver that
waited for STREAM_DATA_BLOCKED could leave "the sender being blocked for the
rest of the connection" (4.2). -/
def StreamStarved (id : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ ∃ s, m.streams id = some s ∧ s.receive = .receive ∧ s.stopped = false ∧
    s.read = s.high ∧ s.high = s.receiveLimit ∧ s.readCredit > 0 ∧ s.receiveLimit + 1 < bound

/-- RFC 9000 section 4.1: data a stream has used that the application has
consumed or discarded (after reset or abort the whole final size). -/
def consumed (s : Stream) : Nat :=
  if s.stopped = true ∨ s.receive = .resetReceived ∨ s.receive = .resetRead then s.high else s.read

/-- RFC 9000 sections 2.2, 4.1 and 4.2: the peer has used all connection credit,
the application has consumed all of it, and some stream asks for more. -/
def ConnectionStarved (m : Machine) : Prop :=
  m.closed = false ∧ received m = m.receiveMaxData ∧ total m consumed = received m ∧
    m.receiveMaxData + 1 < bound ∧ ∃ id s, m.streams id = some s ∧ s.receive = .receive ∧
      s.stopped = false ∧ s.readCredit > 0

/-- RFC 9000 sections 2.4 and 4.6: the peer has opened every stream of type `k`
it may, and the application is ready to accept more. Opening another needs a
larger MAX_STREAMS, so a receiver that waited for STREAMS_BLOCKED could leave
the peer "blocked ... potentially indefinitely if the peer chooses not to send
STREAMS_BLOCKED frames" (4.6). -/
def NamesStarved (k : Nat) (m : Machine) : Prop :=
  m.closed = false ∧ k < 4 ∧ ((k % 2 == 1) == m.server) = false ∧
    m.nextNames k = m.nameLimit k ∧ m.nameLimit k < m.acceptLimit k ∧ m.nameLimit k < streamBound

/-- The engine's own outputs: frames it sends and signals it delivers to the
application. Every other action is an input from the peer, the lower layer
or the application. -/
def EngineAction : Action → Prop
  | .transmit _ | .deliver _ _ | .endRead _ | .readReset _ | .retire _ => True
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
(`blocked_frames_inert`). -/
structure EngineDuties (r : Run) : Prop where
  /-- 13.3: lost information is sent again. -/
  retransmits : Retransmits r
  /-- 2.4 and 3.1: written bytes are sent. -/
  sendWritten : ∀ id i, Answers r (WrittenNeeded id i)
    (fun k => ∃ g, Covers id i g ∧ .wire g ∈ r.effects k)
  /-- 2.4 and 3.1: an ended stream sends a STREAM frame with FIN. -/
  sendEnd : ∀ id, Answers r (EndNeeded id)
    (fun k => ∃ g, Carries (.fin id) g ∧ .wire g ∈ r.effects k)
  /-- 2.2 (RFC MUST be able to deliver as an ordered byte stream): readable
  data with application credit is delivered. -/
  deliver : ∀ id i, Answers r (fun m => Readable m id i)
    (fun k => ∃ offset bytes, .deliver (.data id offset bytes) ∈ r.effects k ∧
      offset ≤ i ∧ i < offset + bytes.length)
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
    (fun j => ∃ uni v, ((k % 4 ≥ 2) ↔ uni = true) ∧ (r.state j).nameLimit k < v ∧
      .wire (.maxStreams uni v) ∈ r.effects j)

/-- What an engine must satisfy. `produces` is the set of runs the engine can
produce, each already a `Run` of `MachineStep`; every one in which the engine
is scheduled fairly meets the duties. -/
def Correct (produces : Run → Prop) : Prop :=
  ∀ r, produces r → EngineScheduled r → EngineDuties r

/-- RFC 9002 (loss detection), on which RFC 9000 section 13.3 relies: every frame
released to the lower layer is eventually reported acknowledged or lost, unless
the connection closes (for example on idle timeout, 10.1). -/
def LossDetection (r : Run) : Prop :=
  ∀ n f, .wire f ∈ r.effects n → ∃ k, n < k ∧
    (r.action k = .acknowledge f ∨ r.action k = .lost f ∨ (r.state k).closed = true)

/-- A fair lossy network: information sent infinitely often is eventually
acknowledged, in a frame released earlier, unless the connection closes. -/
def FairDelivery (r : Run) : Prop :=
  ∀ info n, (∀ K, ∃ j, K ≤ j ∧ ∃ f, Carries info f ∧ .wire f ∈ r.effects j) →
    ∃ k, n ≤ k ∧ ((r.state k).closed = true ∨
      ∃ f j, Carries info f ∧ j < k ∧ .wire f ∈ r.effects j ∧ r.action k = .acknowledge f)

/-- RFC 9000 sections 3.5, 4.5 and 13.3, about the remote endpoint. Once the peer
has received this endpoint's STOP_SENDING, a peer in Ready or Send MUST send
RESET_STREAM (3.5), and a peer that has sent FIN or RESET_STREAM sends it until
it is acknowledged (4.5: "A sender always communicates the final size of a
stream to the receiver reliably"; 13.3). So while this endpoint does not know
the final size, a frame carrying it eventually arrives, unless the connection
closes. Only the case where the final size is still unknown is assumed. The
final size of a conforming peer is at least every offset it sent (4.5: "one
higher than the offset of the byte with the largest offset sent"). -/
def PeerFinalFair (r : Run) : Prop :=
  ∀ n id s, (r.state n).streams id = some s → s.stopAcknowledged = true →
    (∀ k, n ≤ k → (r.state k).closed = false ∧
      ∀ t, (r.state k).streams id = some t → t.finalSize = none) →
    ∃ k, n ≤ k ∧
      ((∃ code size, r.action k = .receive (.resetStream id code size) ∧
          ∀ t, (r.state k).streams id = some t → t.high ≤ size) ∨
        ∃ offset bytes, r.action k = .receive (.stream id offset bytes true) ∧
          ∀ t, (r.state k).streams id = some t → t.high ≤ offset + bytes.length)

/-- RFC 9000 sections 2.2 and 4.4: eventuality includes the current position. -/
def Eventually (n : Nat) (p : Nat → Prop) : Prop := ∃ k, n ≤ k ∧ p k

/-- RFC 9000 sections 3.1, 4.4 and 13.3: a sent byte is resolved once it is
acknowledged, once all data is acknowledged, or once RESET_STREAM abandons it;
connection termination resolves every stream. -/
def ByteResolved (m : Machine) (id i : Nat) : Prop :=
  m.closed = true ∨ ∃ s, m.streams id = some s ∧
    (s.acknowledged i ∨ s.send = .dataReceived ∨ SendReset s.send)

/-- RFC 9000 sections 3.1 and 4.5: the FIN is resolved once acknowledged. -/
def FinResolved (m : Machine) (id : Nat) : Prop :=
  m.closed = true ∨ ∃ s, m.streams id = some s ∧
    (s.finAcknowledged = true ∨ s.send = .dataReceived ∨ SendReset s.send)

/-- RFC 9000 sections 3.1 and 13.3: the sending part has reached a terminal
state, or is in Reset Sent with all stream data acknowledged, after which
RESET_STREAM need not be sent again (13.3). -/
def SendResolved (m : Machine) (id : Nat) : Prop :=
  m.closed = true ∨ ∃ s, m.streams id = some s ∧ (s.send = .dataReceived ∨ s.send = .resetReceived ∨
    (s.send = .resetSent ∧ AllDataAcknowledged s))

/-- RFC 9000 sections 2.4 and 3.2: a byte is delivered, or reading terminates. -/
def ReadResolved (m : Machine) (id i : Nat) : Prop :=
  m.closed = true ∨ ∃ s, m.streams id = some s ∧
    (i < s.read ∨ s.stopped = true ∨ s.receive = .resetReceived ∨ s.receive = .resetRead)

/-- RFC 9000 sections 3.5 and 4.4: cancellation is resolved once the final size
is known, so both endpoints agree on the credit consumed (4.4). -/
def FinalKnown (m : Machine) (id : Nat) : Prop :=
  m.closed = true ∨ ∃ s, m.streams id = some s ∧ s.finalSize.isSome = true

/-! ## Connection totals -/

variable {id : Nat}

theorem total_update (m : Machine) (f : Stream → Nat) (i : Nat) (hi : i < bound) (t : Stream) :
    total (replace m i t) f + ((m.streams i).map f).getD 0 = total m f + f t := by
  unfold total replace
  have hmem : i ∈ Finset.range bound := Finset.mem_range.mpr hi
  have h1 : (fun x => ((Function.update m.streams i (some t) x).map f).getD 0) =
      Function.update (fun x => ((m.streams x).map f).getD 0) i (f t) := by
    funext x
    by_cases hx : x = i
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  rw [h1, Finset.sum_update_of_mem hmem, Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ _ hmem]
  omega

theorem total_update_out (m : Machine) (f : Stream → Nat) (i : Nat) (hi : ¬ i < bound) (t : Stream) :
    total (replace m i t) f = total m f := by
  unfold total replace
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have : x ≠ i := by
    intro e; subst e; exact hi (Finset.mem_range.mp hx)
  simp [Function.update_of_ne this]

theorem total_replace_eq (h : m.streams i = some s) (hf : f t = f s) :
    total (replace m i t) f = total m f := by
  by_cases hi : i < bound
  · have := total_update m f i hi t
    rw [h] at this
    simp only [Option.map_some, Option.getD_some] at this
    omega
  · exact total_update_out m f i hi t

theorem total_replace_le (h : m.streams i = some s) (hf : f t ≤ f s) :
    total (replace m i t) f ≤ total m f := by
  by_cases hi : i < bound
  · have := total_update m f i hi t
    rw [h] at this
    simp only [Option.map_some, Option.getD_some] at this
    omega
  · exact (total_update_out m f i hi t).le

theorem total_congr (h : ∀ x, ((m'.streams x).map f).getD 0 = ((m.streams x).map f).getD 0) :
    total m' f = total m f :=
  Finset.sum_congr rfl (fun x _ => h x)

theorem openThrough_of_some (h : m.streams j = some s) : (openThrough m id).streams j = some s := by
  simp [openThrough, h]

theorem total_openThrough (hf : ∀ j, f (initial m j) = 0) :
    total (openThrough m id) f = total m f := by
  apply total_congr
  intro x
  cases hx : m.streams x with
  | some s => simp [openThrough, hx]
  | none =>
    simp only [openThrough, hx]
    split_ifs <;> simp [hf]

theorem charge_initial : charge (initial m j) = 0 := by
  simp only [charge, initial, SendReset]
  split_ifs <;> simp_all

/-! ## Per-stream safety -/

theorem initial_safe (hv : Valid m) : StreamSafe (initial m j) := by
  obtain ⟨lv, pv⟩ := hv
  have hp : initialSendLimit m j < bound := by
    unfold initialSendLimit
    split_ifs
    · exact pv.uni
    · simp [bound]
    · exact pv.bidiRemote
    · exact pv.bidiLocal
  have hr : initialReceiveLimit m j < bound := by
    unfold initialReceiveLimit
    split_ifs
    · simp [bound]
    · exact lv.uni
    · exact lv.bidiLocal
    · exact lv.bidiRemote
  constructor <;> simp only [initial, SendReset, AllAcknowledged] <;> (try split_ifs) <;> simp_all

theorem resetSend_safe
    (hs : StreamSafe s) : StreamSafe (resetSend s error) where
  emittedBelow := hs.emittedBelow
  reserved := by have := hs.reserved; simp only [resetSend]; omega
  peerLimitBound := hs.peerLimitBound
  readBelow := hs.readBelow
  highBelow := hs.highBelow
  receiveLimitBound := hs.receiveLimitBound
  finalHigh := hs.finalHigh
  acknowledgedSent := hs.acknowledgedSent
  sentEmitted := hs.sentEmitted
  finalLength := fun h => absurd (Or.inl rfl) h
  resetFinal := by
    intro _
    refine ⟨_, rfl, ?_⟩
    split_ifs with hd
    · rw [(hs.dataSentFinal hd).1]; exact hs.emittedBelow
    · exact le_refl _
  notAllAcknowledged := fun h => by simp [resetSend] at h
  finAfterFin := fun h => by simp [resetSend] at h
  dataSentFinal := fun h => by simp [resetSend] at h
  receiveFinal := hs.receiveFinal
  stoppedLive := hs.stoppedLive
  finSentLive := fun _ => Or.inr (Or.inr (Or.inl rfl))
  dataSentFin := fun h => by simp [resetSend] at h

theorem not_reset_of_live (h : s = .ready ∨ s = .send ∨ s = .dataSent) : ¬ SendReset s := by
  rcases h with rfl | rfl | rfl <;> simp [SendReset]

theorem sendStep_data (h : SendStep s .data t) : (s = .ready ∨ s = .send) ∧ t = .send := by
  cases h with | data h => exact ⟨h, rfl⟩

theorem sendStep_finish (h : SendStep s .finish t) : (s = .ready ∨ s = .send) ∧ t = .dataSent := by
  cases h with | finish h => exact ⟨h, rfl⟩

theorem sendStep_blocked (h : SendStep s .blocked t) : (s = .ready ∨ s = .send) ∧ t = .send := by
  cases h with | blocked h => exact ⟨h, rfl⟩

/-- RFC 9000 sections 3.1 and 3.3: a STREAM transmission moves Ready or Send to
Send, or to Data Sent with FIN, and keeps Data Sent. -/
theorem transmit_phase {s : Stream} {next : SendState} {fin : Bool}
    (phase : if s.send = .dataSent then next = .dataSent
             else SendStep s.send (if fin then .finish else .data) next) :
    (s.send = .dataSent ∧ next = .dataSent) ∨
      ((s.send = .ready ∨ s.send = .send) ∧ fin = false ∧ next = .send) ∨
      ((s.send = .ready ∨ s.send = .send) ∧ fin = true ∧ next = .dataSent) := by
  by_cases hd : s.send = .dataSent
  · simp only [hd, ↓reduceIte] at phase; exact Or.inl ⟨hd, phase⟩
  · simp only [hd, ↓reduceIte] at phase
    cases fin with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at phase
      exact Or.inr (Or.inl ⟨(sendStep_data phase).1, rfl, (sendStep_data phase).2⟩)
    | true =>
      simp only [↓reduceIte] at phase
      exact Or.inr (Or.inr ⟨(sendStep_finish phase).1, rfl, (sendStep_finish phase).2⟩)

theorem step_safe (h : StreamStep s a e t) (hs : StreamSafe s) : StreamSafe t := by
  cases h with
  | grant live notFinished credit =>
    exact { hs with reserved := by dsimp only; omega }
  | write live notFinished credit =>
    have he := hs.emittedBelow
    have hr := hs.reserved
    exact { hs with
      emittedBelow := by simp only [List.length_append]; omega
      reserved := by simp only [List.length_append]; omega
      finalLength := by intro _ size h; simp_all
      notAllAcknowledged := by intro hd; rcases live with h | h <;> simp_all
      dataSentFinal := by intro hd; rcases live with h | h <;> simp_all }
  | finish live first =>
    have hr := hs.reserved
    exact { hs with
      reserved := by dsimp only; omega
      finalLength := by intro _ size h; simp only [Option.some.injEq] at h; exact h.symm
      resetFinal := by intro hr; rcases live with h | h <;> simp_all [SendReset]
      notAllAcknowledged := by intro hd; rcases live with h | h <;> simp_all
      dataSentFinal := by intro hd; rcases live with h | h <;> simp_all }
  | transmit content emptyOffset permission credit final range finished resend phase =>
    rename_i offset bytes fin next
    have live : s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent := permission
    have hnext : (s.send = .dataSent ∧ next = .dataSent) ∨
        ((s.send = .ready ∨ s.send = .send) ∧ fin = false ∧ next = .send) ∨
        ((s.send = .ready ∨ s.send = .send) ∧ fin = true ∧ next = .dataSent) :=
      transmit_phase phase
    have notReset : ¬ SendReset next := by
      rcases hnext with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h, SendReset]
    exact { hs with
      emittedBelow := by dsimp only; have := content.1; have := hs.emittedBelow; omega
      acknowledgedSent := fun i hi => Or.inl (hs.acknowledgedSent i hi)
      sentEmitted := by
        intro i hi
        rcases hi with hi | hi
        · have := hs.sentEmitted i hi; dsimp only; omega
        · dsimp only; omega
      finalLength := fun _ => hs.finalLength (not_reset_of_live live)
      resetFinal := fun h => absurd h notReset
      notAllAcknowledged := by
        intro _ hall
        rcases hnext with ⟨hd, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact hs.notAllAcknowledged hd hall
        · have := hs.finAfterFin (Or.inr h); simp_all
        · have := hs.finAfterFin (Or.inr h); simp_all [AllAcknowledged]
      finAfterFin := by
        intro hn
        rcases hnext with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
        · simp_all
        · exact hs.finAfterFin (Or.inr h)
        · simp_all
      dataSentFinal := by
        intro hn
        rcases hnext with ⟨hd, _⟩ | ⟨_, _, h⟩ | ⟨_, hf, _⟩
        · exact ⟨(hs.dataSentFinal hd).1, fun i hi => Or.inl ((hs.dataSentFinal hd).2 i hi)⟩
        · simp_all
        · obtain ⟨hf1, hf2⟩ := final hf
          exact ⟨by rw [hf1, hf2], fun i hi => finished hf i hi⟩
      finSentLive := by
        intro hfs
        dsimp only at hfs ⊢
        rcases hnext with ⟨_, h⟩ | ⟨h, hf, h'⟩ | ⟨_, _, h⟩
        · exact Or.inl h
        · subst hf
          simp only [Bool.or_false] at hfs
          rcases hs.finSentLive hfs with h2 | h2 | h2 <;>
            rcases h with h | h <;> simp_all [SendReset]
        · exact Or.inl h
      dataSentFin := by
        intro hn
        dsimp only at hn ⊢
        rcases hnext with ⟨hd, _⟩ | ⟨_, _, h⟩ | ⟨_, hf, _⟩
        · simp [hs.dataSentFin hd]
        · simp_all
        · simp [hf] }
  | blocked phase atLimit =>
    have live : s.send = .ready ∨ s.send = .send := (sendStep_blocked phase).1
    exact { hs with
      finalLength := fun _ => hs.finalLength (by rcases live with h | h <;> simp [h, SendReset])
      resetFinal := fun h => by simp [SendReset] at h
      notAllAcknowledged := fun h => by simp at h
      finAfterFin := fun _ => hs.finAfterFin (Or.inr live)
      dataSentFinal := fun h => by simp at h
      finSentLive := fun h => by
        rcases hs.finSentLive h with h2 | h2 | h2 <;> rcases live with h | h <;> simp_all [SendReset]
      dataSentFin := fun h => by simp at h }
  | reset live code => exact resetSend_safe hs
  | retransmitReset phase => exact hs
  | read enabled => exact { hs with }
  | deliver live accepting credit nonempty content range =>
    exact { hs with readBelow := by dsimp only; omega }
  | endRead phase complete =>
    exact { hs with
      receiveFinal := fun _ => by simp [complete]
      stoppedLive := fun _ => by simp }
  | readReset phase =>
    exact { hs with
      receiveFinal := fun _ => hs.receiveFinal (by simp [phase])
      stoppedLive := fun _ => by simp }
  | stop phase code =>
    have hr := hs.readBelow
    refine { hs with readBelow := ?_, receiveFinal := ?_, stoppedLive := ?_ }
    · dsimp only; split_ifs <;> omega
    · intro hp
      dsimp only at hp ⊢
      split_ifs at hp with hd
      · exact hs.receiveFinal (by simp [hd])
      · exact hs.receiveFinal hp
    · intro _; dsimp only; split_ifs <;> rcases phase with h | h | h | h <;> simp_all
  | retransmitStop phase stopped => exact hs
  | discard phase code =>
    have hr := hs.readBelow
    refine { hs with readBelow := ?_, receiveFinal := ?_, stoppedLive := ?_ }
    · dsimp only; split_ifs <;> omega
    · intro hp
      dsimp only at hp ⊢
      split_ifs at hp with hd
      · exact hs.receiveFinal (by simp [hd])
      · exact hs.receiveFinal hp
    · intro _; dsimp only; split_ifs <;> rcases phase with h | h | h <;> simp_all
  | advertiseStreamData phase range =>
    have := hs.highBelow
    have := hs.receiveLimitBound
    exact { hs with
      highBelow := by dsimp only; omega
      receiveLimitBound := by dsimp only; omega }


theorem receiveData_ok (h : receiveData c s offset bytes fin = .ok t) :
    offset + bytes.length < bound ∧ ConsistentSize s (offset + bytes.length) fin ∧
    offset + bytes.length ≤ s.receiveLimit ∧ t = dataStream c s offset bytes fin := by
  unfold receiveData at h
  by_cases h1 : offset + bytes.length ≥ bound
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : ConsistentSize s (offset + bytes.length) fin
  · simp only [h2, not_true_eq_false, ↓reduceIte] at h
    by_cases h3 : offset + bytes.length > s.receiveLimit
    · simp only [h3, ↓reduceIte] at h; cases h
    · simp only [h3, ↓reduceIte] at h
      cases h
      exact ⟨by omega, h2, by omega, rfl⟩
  · simp only [h2, not_false_eq_true, ↓reduceIte] at h; cases h

theorem receiveReset_ok (h : receiveReset c s error size = .ok t) :
    size < bound ∧ error < bound ∧ ConsistentSize s size true ∧ size ≤ s.receiveLimit ∧
    t = resetStream c s error size := by
  unfold receiveReset at h
  by_cases h1 : size ≥ bound ∨ error ≥ bound
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : ConsistentSize s size true
  · simp only [h2, not_true_eq_false, ↓reduceIte] at h
    by_cases h3 : size > s.receiveLimit
    · simp only [h3, ↓reduceIte] at h; cases h
    · simp only [h3, ↓reduceIte] at h
      cases h
      exact ⟨by omega, by omega, h2, by omega, rfl⟩
  · simp only [h2, not_false_eq_true, ↓reduceIte] at h; cases h

/-- RFC 9000 section 3.2: a STREAM frame keeps the receiving state, moves Recv
or Size Known along Figure 3, or takes the optional Reset Recvd to Data Recvd
edge. -/
theorem dataPhase_cases :
    dataPhase cur keep fs comp = cur ∨
    ((cur = .receive ∨ cur = .sizeKnown) ∧
      ((dataPhase cur keep fs comp = .receive ∧ fs = none) ∨
        ((dataPhase cur keep fs comp = .sizeKnown ∨ dataPhase cur keep fs comp = .dataReceived) ∧
          fs.isSome = true))) ∨
    (cur = .resetReceived ∧ dataPhase cur keep fs comp = .dataReceived ∧ fs.isSome = true) := by
  unfold dataPhase
  split_ifs with h1 h2
  · cases fs with
    | none => exact Or.inr (Or.inl ⟨h1, Or.inl ⟨rfl, rfl⟩⟩)
    | some size =>
      dsimp only
      split_ifs <;> simp_all
  · cases fs with
    | none => exact Or.inl (by rw [h2.1])
    | some size =>
      dsimp only
      split_ifs
      · exact Or.inr (Or.inr ⟨h2.1, rfl, rfl⟩)
      · exact Or.inl (by rw [h2.1])
  · exact Or.inl rfl

theorem dataStream_safe (hc : ConsistentSize s (offset + bytes.length) fin)
    (hl : offset + bytes.length ≤ s.receiveLimit) (hs : StreamSafe s) :
    StreamSafe (dataStream c s offset bytes fin) := by
  have hr := hs.readBelow
  have hh := hs.highBelow
  have hfs : (if fin = true then some (offset + bytes.length) else s.finalSize).isSome = true ↔
      fin = true ∨ s.finalSize.isSome = true := by
    cases fin <;> simp
  refine { hs with
      readBelow := ?_, highBelow := ?_, finalHigh := ?_, receiveFinal := ?_,
      stoppedLive := ?_ }
  · simp only [dataStream]; omega
  · simp only [dataStream]; omega
  · intro size hsize
    simp only [dataStream] at hsize ⊢
    cases fin with
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hsize
      have := hc.2 rfl; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsize
      have := hs.finalHigh size hsize
      have := (hc.1 size hsize).1; omega
  · intro hp
    simp only [dataStream] at hp ⊢
    rcases dataPhase_cases (cur := s.receive) (keep := c.keepAfterReset)
      (fs := if fin = true then some (offset + bytes.length) else s.finalSize)
      (comp := Complete (if s.receive = .receive ∨ s.receive = .sizeKnown ∨
        s.receive = .dataReceived ∨ (s.receive = .resetReceived ∧ c.keepAfterReset = true)
        then insertBytes s.receiveBytes offset bytes else s.receiveBytes))
      with heq | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨_, _, h2⟩
    · rw [heq] at hp
      exact hfs.mpr (Or.inr (hs.receiveFinal hp))
    · rw [h1] at hp; simp at hp
    · exact h2
    · exact h2
  · intro hst
    have hne := hs.stoppedLive hst
    simp only [dataStream]
    rcases dataPhase_cases (cur := s.receive) (keep := c.keepAfterReset)
      (fs := if fin = true then some (offset + bytes.length) else s.finalSize)
      (comp := Complete (if s.receive = .receive ∨ s.receive = .sizeKnown ∨
        s.receive = .dataReceived ∨ (s.receive = .resetReceived ∧ c.keepAfterReset = true)
        then insertBytes s.receiveBytes offset bytes else s.receiveBytes))
      with heq | ⟨_, ⟨h1, _⟩ | ⟨h1 | h1, _⟩⟩ | ⟨_, h1, _⟩ <;> simp_all

theorem receiveData_safe (h : receiveData c s offset bytes fin = .ok t) (hs : StreamSafe s) :
    StreamSafe t := by
  obtain ⟨_, hc, hl, rfl⟩ := receiveData_ok h
  exact dataStream_safe hc hl hs

theorem resetStream_safe (hc : ConsistentSize s size true) (hl : size ≤ s.receiveLimit)
    (hs : StreamSafe s) : StreamSafe (resetStream c s error size) := by
  have hr := hs.readBelow
  have := hc.2 rfl
  refine { hs with
      readBelow := ?_, highBelow := ?_, finalHigh := ?_, receiveFinal := ?_,
      stoppedLive := ?_ }
  · simp only [resetStream]; omega
  · simp only [resetStream]; omega
  · intro x hx; simp only [resetStream, Option.some.injEq] at hx ⊢; exact hx
  · intro _; simp [resetStream]
  · intro hst
    simp only [resetStream]
    split_ifs
    · simp
    · exact hs.stoppedLive hst

theorem receiveReset_safe (h : receiveReset c s error size = .ok t) (hs : StreamSafe s) :
    StreamSafe t := by
  obtain ⟨_, _, hc, hl, rfl⟩ := receiveReset_ok h
  exact resetStream_safe hc hl hs

theorem limit_safe (range : v < bound) (hs : StreamSafe s) :
    StreamSafe { s with peerLimit := max s.peerLimit v } := by
  have := hs.reserved
  have := hs.peerLimitBound
  exact { hs with
    reserved := by dsimp only; omega
    peerLimitBound := by dsimp only; omega }

theorem acknowledgeStream_safe (hs : StreamSafe s) :
    StreamSafe (acknowledgeStream s offset bytes fin) := by
  unfold acknowledgeStream
  split_ifs with hcov
  · refine { hs with
        acknowledgedSent := ?_, finalLength := ?_, resetFinal := ?_,
        notAllAcknowledged := ?_, finAfterFin := ?_, dataSentFinal := ?_,
        finSentLive := ?_, dataSentFin := ?_ }
    · intro i hi
      rcases hi with hi | ⟨lo, hi⟩
      · exact hs.acknowledgedSent i hi
      · exact hcov i lo hi
    · intro hnr size hsize
      dsimp only at hnr hsize ⊢
      split_ifs at hnr with hd
      · rw [(hs.dataSentFinal hd.1).1] at hsize
        simp only [Option.some.injEq] at hsize; exact hsize.symm
      · exact hs.finalLength hnr size hsize
    · intro hr
      dsimp only at hr
      split_ifs at hr with hd
      · simp [SendReset] at hr
      · exact hs.resetFinal hr
    · intro hd hall
      dsimp only at hd hall
      split_ifs at hd with hd'
      exact hd' ⟨hd, hall⟩
    · intro hl
      dsimp only at hl ⊢
      split_ifs at hl with hd
      · rcases hl with h | h | h <;> simp at h
      · have hfs : s.finSent = false := by
          cases h : s.finSent with
          | false => rfl
          | true =>
            rcases hs.finSentLive h with h2 | h2 | h2 <;>
              rcases hl with h | h | h <;> simp_all [SendReset]
        rw [hs.finAfterFin hl]
        simp [hfs]
    · intro hd
      dsimp only at hd ⊢
      split_ifs at hd with hd'
      exact hs.dataSentFinal hd
    · intro hfs
      dsimp only at hfs ⊢
      split_ifs with hd
      · exact Or.inr (Or.inl rfl)
      · exact hs.finSentLive hfs
    · intro hd
      dsimp only at hd ⊢
      split_ifs at hd with hd'
      exact hs.dataSentFin hd
  · exact hs

/-! ## Names -/

theorem iteTrue {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem iteFalse {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem id_parts (id : Nat) : id = 4 * (id / 4) + id % 4 := by omega

theorem prepare_ok (h : prepare m id sending = .ok (p, s, ev)) :
    id < bound ∧ ((m.streams id = some s ∧ p = m ∧ ev = []) ∨
      (m.streams id = none ∧ Local m id = false ∧ id / 4 < m.nameLimit (id % 4) ∧
        p = openThrough m id ∧ s = initial m id ∧ ev = opened m id)) := by
  unfold prepare at h
  by_cases h1 : id ≥ bound
  · rw [iteTrue h1] at h; cases h
  rw [iteFalse h1] at h
  by_cases h2 : id % 4 ≥ 2 ∧ Local m id ≠ sending
  · rw [iteTrue h2] at h; cases h
  rw [iteFalse h2] at h
  cases hs : m.streams id with
  | some s' =>
    rw [hs] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | none =>
    rw [hs] at h
    dsimp only at h
    by_cases h3 : Local m id = true
    · rw [iteTrue h3] at h; cases h
    rw [iteFalse h3] at h
    by_cases h4 : id / 4 ≥ m.nameLimit (id % 4)
    · rw [iteTrue h4] at h; cases h
    rw [iteFalse h4] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by omega, Or.inr ⟨rfl, by simpa using h3, by omega, rfl, rfl, rfl⟩⟩

theorem next_le_of_none (hn : Names m) (hs : m.streams id = none) :
    m.nextNames (id % 4) ≤ id / 4 := by
  by_contra hlt
  have := hn.lower (id % 4) (id / 4) (by omega) (by omega)
  rw [← id_parts id, hs] at this
  simp at this

theorem openThrough_self (hn : Names m) (hs : m.streams id = none) :
    (openThrough m id).streams id = some (initial m id) := by
  have := next_le_of_none hn hs
  simp only [openThrough, hs]
  simp [this]

theorem openThrough_cases (h : (openThrough m id).streams j = some s) :
    m.streams j = some s ∨ (m.streams j = none ∧ j % 4 = id % 4 ∧
      m.nextNames (id % 4) ≤ j / 4 ∧ j / 4 ≤ id / 4 ∧ s = initial m j) := by
  simp only [openThrough] at h
  cases hj : m.streams j with
  | some s' => rw [hj] at h; exact Or.inl h
  | none =>
    rw [hj] at h
    dsimp only at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    exact Or.inr ⟨rfl, hc.1, hc.2.1, hc.2.2, h.symm⟩

theorem names_openThrough (hn : Names m) (hlim : id / 4 < m.nameLimit (id % 4)) :
    Names (openThrough m id) where
  keyed := by
    intro j s hj
    have hk : id % 4 < 4 := by omega
    have hlim' := (hn.limits (id % 4) hk).2
    rcases openThrough_cases hj with hj | ⟨_, hmod, _, hle, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hn.keyed j s hj
      refine ⟨h1, h2, ?_⟩
      simp only [openThrough]
      split_ifs <;> omega
    · refine ⟨rfl, ?_, ?_⟩
      · have := id_parts j
        simp only [bound, streamBound] at hlim' ⊢
        omega
      · simp only [openThrough, hmod, ↓reduceIte]
        omega
  limits := by
    intro kind hk
    have := hn.limits kind hk
    refine ⟨?_, this.2⟩
    simp only [openThrough]
    split_ifs with h
    · subst h; omega
    · exact this.1
  lower := by
    intro kind n hk hn'
    simp only [openThrough] at hn'
    by_cases hkind : kind = id % 4
    · subst hkind
      rw [iteTrue rfl] at hn'
      by_cases hold : n < m.nextNames (id % 4)
      · have := hn.lower (id % 4) n hk hold
        cases hs : m.streams (4 * n + id % 4) with
        | none => rw [hs] at this; simp at this
        | some s => rw [openThrough_of_some hs]; rfl
      · simp only [openThrough]
        cases hs : m.streams (4 * n + id % 4) with
        | some s => simp
        | none =>
          simp only
          rw [iteTrue (by omega)]
          rfl
    · rw [iteFalse hkind] at hn'
      have := hn.lower kind n hk hn'
      cases hs : m.streams (4 * n + kind) with
      | none => rw [hs] at this; simp at this
      | some s => rw [openThrough_of_some hs]; rfl

theorem replace_self : (replace m id t).streams id = some t := by
  simp [replace]

theorem replace_other (h : j ≠ id) : (replace m id t).streams j = m.streams j := by
  simp [replace, Function.update_of_ne h]

theorem names_replace (hn : Names m) (hs : m.streams id = some s) (ht : t.id = id) :
    Names (replace m id t) where
  keyed := by
    intro j u hj
    by_cases hji : j = id
    · subst hji
      rw [replace_self] at hj
      cases hj
      exact ⟨ht, (hn.keyed _ _ hs).2⟩
    · rw [replace_other hji] at hj
      exact hn.keyed j u hj
  limits := hn.limits
  lower := by
    intro kind n hk hlt
    by_cases hji : 4 * n + kind = id
    · rw [hji, replace_self]; rfl
    · rw [replace_other hji]; exact hn.lower kind n hk hlt

theorem stream_id_preserved (h : StreamStep s a effects t) : t.id = s.id := by
  cases h <;> simp_all [resetSend]

theorem dataStream_id : (dataStream c s offset bytes fin).id = s.id := rfl

theorem resetStream_id : (resetStream c s error size).id = s.id := rfl

theorem acknowledgeStream_id : (acknowledgeStream s offset bytes fin).id = s.id := by
  unfold acknowledgeStream; split_ifs <;> rfl

/-! ## How a received frame changes the machine -/

/-- RFC 9000 sections 19.4 through 19.14: the ways `receiveFrame` can succeed. -/
inductive Outcome (c : Choice) (m : Machine) : Machine → List Effect → Prop where
  | same : Outcome c m m []
  | created (prep : prepare m name sending = .ok (p, s, ev)) : Outcome c m p ev
  | data (prep : prepare m name false = .ok (p, s, ev))
      (h : receiveData c s offset bytes fin = .ok t)
      (credit : received (replace p name t) ≤ p.receiveMaxData) : Outcome c m (replace p name t) ev
  | reset (prep : prepare m name false = .ok (p, s, ev))
      (h : receiveReset c s error size = .ok t)
      (credit : received (replace p name t) ≤ p.receiveMaxData) : Outcome c m (replace p name t) ev
  | stop (prep : prepare m name true = .ok (p, s, ev))
      (live : s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent) (hcode : code < bound) :
      Outcome c m (replace p name (resetSend s code))
        (ev ++ [.wire (resetFrame (resetSend s code)), .deliver (.reset name true error)])
  | request (prep : prepare m name true = .ok (p, s, ev)) :
      Outcome c m (replace p name { s with resetRequested := some code }) ev
  | limit (prep : prepare m name true = .ok (p, s, ev)) (range : v < bound) :
      Outcome c m (replace p name { s with peerLimit := max s.peerLimit v }) ev
  | maxData (range : v < bound) : Outcome c m { m with peerMaxData := max m.peerMaxData v } []
  | maxStreams (range : v ≤ streamBound) :
      Outcome c m { m with nameLimit := raiseOwnLimit m uni v } []
  | close : Outcome c m { m with closed := true } [.deliver (.connectionClosed none)]

theorem commit_ok (h : commit p id events r = .ok (m', ev)) :
    ∃ t, r = .ok t ∧ received (replace p id t) ≤ p.receiveMaxData ∧
      m' = replace p id t ∧ ev = events := by
  cases r with
  | error e => cases h
  | ok t =>
    simp only [commit] at h
    split_ifs at h with hc
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨t, rfl, hc, h.1.symm, h.2.symm⟩

theorem receiveFrame_outcome (hc : c.Valid) (h : receiveFrame c m f = .ok (m', ev)) :
    Outcome c m m' ev := by
  cases f with
  | stream id offset bytes fin =>
    simp only [receiveFrame] at h
    cases hp : prepare m id false with
    | error e => rw [hp] at h; cases h
    | ok v =>
      obtain ⟨p, s, events⟩ := v
      rw [hp] at h
      obtain ⟨t, hd, hcr, rfl, rfl⟩ := commit_ok h
      exact Outcome.data hp hd hcr
  | resetStream id error size =>
    simp only [receiveFrame] at h
    cases hp : prepare m id false with
    | error e => rw [hp] at h; cases h
    | ok v =>
      obtain ⟨p, s, events⟩ := v
      rw [hp] at h
      obtain ⟨t, hd, hcr, rfl, rfl⟩ := commit_ok h
      exact Outcome.reset hp hd hcr
  | stopSending id error =>
    simp only [receiveFrame] at h
    by_cases he : error ≥ bound
    · rw [iteTrue he] at h; cases h
    rw [iteFalse he] at h
    cases hp : prepare m id true with
    | error e => rw [hp] at h; cases h
    | ok v =>
      obtain ⟨p, s, events⟩ := v
      rw [hp] at h
      dsimp only at h
      split_ifs at h with hl
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hcode : c.resetCode.getD error < bound := by
          cases hr : c.resetCode with
          | none => simp; omega
          | some code => simpa using hc code hr
        refine Outcome.stop hp ?_ hcode
        rcases hl with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h.1)
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Outcome.request hp
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Outcome.created hp
  | maxStreamData id maximum =>
    simp only [receiveFrame] at h
    by_cases he : maximum ≥ bound
    · rw [iteTrue he] at h; cases h
    rw [iteFalse he] at h
    cases hp : prepare m id true with
    | error e => rw [hp] at h; cases h
    | ok v =>
      obtain ⟨p, s, events⟩ := v
      rw [hp] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Outcome.limit hp (by omega)
  | streamDataBlocked id maximum =>
    simp only [receiveFrame] at h
    by_cases he : maximum ≥ bound
    · rw [iteTrue he] at h; cases h
    rw [iteFalse he] at h
    cases hp : prepare m id false with
    | error e => rw [hp] at h; cases h
    | ok v =>
      obtain ⟨p, s, events⟩ := v
      rw [hp] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Outcome.created hp
  | maxData maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Outcome.maxData (by omega)
  | maxStreams uni maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Outcome.maxStreams (by omega)
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Outcome.same
  | streamsBlocked uni maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Outcome.same
  | close app error =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Outcome.close

/-- RFC 9000 sections 11 and 19.19: how `input` changes the machine: nothing when closed, an outcome above, a
dropped frame, or a connection error. -/
theorem input_cases (hc : c.Valid) :
    (input c m f = (m, [])) ∨ (m.closed = false ∧ Outcome c m (input c m f).1 (input c m f).2) ∨
      (∃ e, input c m f = closeWith m e) := by
  unfold input
  split_ifs with hcl
  · exact Or.inl rfl
  · cases hr : receiveFrame c m f with
    | ok v =>
      obtain ⟨m', ev⟩ := v
      exact Or.inr (Or.inl ⟨by simpa using hcl, receiveFrame_outcome hc hr⟩)
    | error e =>
      dsimp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-! ## Every transition keeps the invariants -/

theorem total_streams (h : m'.streams = m.streams) : total m' f = total m f := by
  unfold total; rw [h]

theorem names_same (hn : Names m) (h1 : m'.streams = m.streams) (h2 : m'.nextNames = m.nextNames)
    (h3 : ∀ k, m.nameLimit k ≤ m'.nameLimit k) (h4 : ∀ k, k < 4 → m'.nameLimit k ≤ streamBound) :
    Names m' where
  keyed := by intro j s hj; rw [h1] at hj; rw [h2]; exact hn.keyed j s hj
  limits := by
    intro k hk
    rw [h2]
    exact ⟨le_trans (hn.limits k hk).1 (h3 k), h4 k hk⟩
  lower := by intro k n hk hlt; rw [h1]; rw [h2] at hlt; exact hn.lower k n hk hlt

theorem names_eq (hn : Names m) (h1 : m'.streams = m.streams) (h2 : m'.nextNames = m.nextNames)
    (h3 : m'.nameLimit = m.nameLimit) : Names m' :=
  names_same hn h1 h2 (fun k => by rw [h3]) (fun k hk => by rw [h3]; exact (hn.limits k hk).2)

theorem flow_same (hf : FlowControl m) (h1 : m'.streams = m.streams)
    (h2 : m.peerMaxData ≤ m'.peerMaxData) (h3 : m.receiveMaxData ≤ m'.receiveMaxData) :
    FlowControl m' where
  emittedLimit := by
    have := hf.emittedLimit; unfold emitted at *; rw [total_streams h1]; omega
  claimedLimit := by
    have := hf.claimedLimit; unfold claimed at *; rw [total_streams h1]; omega
  receivedLimit := by
    have := hf.receivedLimit; unfold received at *; rw [total_streams h1]; omega
  streams := by intro j s hj; rw [h1] at hj; exact hf.streams j s hj

theorem flow_replace (hf : FlowControl m) (hs : m.streams id = some s) (ht : StreamSafe t)
    (he : t.emitted = s.emitted) (hc : charge t ≤ charge s)
    (hh : received (replace m id t) ≤ m.receiveMaxData) : FlowControl (replace m id t) where
  emittedLimit := by
    have := hf.emittedLimit
    unfold emitted at *
    rw [total_replace_eq (f := (·.emitted)) hs he]; exact this
  claimedLimit := by
    have := hf.claimedLimit
    unfold claimed at *
    exact le_trans (total_replace_le hs hc) this
  receivedLimit := hh
  streams := by
    intro j u hj
    by_cases hji : j = id
    · subst hji; rw [replace_self] at hj; cases hj; exact ht
    · rw [replace_other hji] at hj; exact hf.streams j u hj

theorem received_replace_same (hs : m.streams id = some s) (hh : t.high = s.high) :
    received (replace m id t) = received m :=
  total_replace_eq (f := (·.high)) hs hh

theorem prepared_stream (hn : Names m) (h : prepare m id sending = .ok (p, s, ev)) :
    p.streams id = some s ∧ s.id = id ∧ id < bound := by
  obtain ⟨hb, ⟨hs, rfl, _⟩ | ⟨hs, _, _, rfl, rfl, _⟩⟩ := prepare_ok h
  · exact ⟨hs, (hn.keyed id s hs).1, hb⟩
  · exact ⟨openThrough_self hn hs, rfl, hb⟩

theorem prepared_fields (h : prepare m id sending = .ok (p, s, ev)) :
    p.server = m.server ∧ p.localParameters = m.localParameters ∧
    p.peerParameters = m.peerParameters ∧ p.nameLimit = m.nameLimit ∧
    p.nameLimitKnown = m.nameLimitKnown ∧ p.peerMaxData = m.peerMaxData ∧
    p.receiveMaxData = m.receiveMaxData ∧ p.maxDataKnown = m.maxDataKnown ∧
    p.closed = m.closed := by
  obtain ⟨_, ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩⟩ := prepare_ok h <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prepared_inv (hi : Inv m) (h : prepare m id sending = .ok (p, s, ev)) : Inv p := by
  obtain ⟨hv, hn, hf⟩ := hi
  obtain ⟨hb, ⟨_, rfl, _⟩ | ⟨hs, _, hlim, rfl, rfl, _⟩⟩ := prepare_ok h
  · exact ⟨hv, hn, hf⟩
  · refine ⟨hv, names_openThrough hn hlim, ?_⟩
    exact {
      emittedLimit := by
        have := hf.emittedLimit; unfold emitted at *
        rw [total_openThrough (fun j => rfl)]; exact this
      claimedLimit := by
        have := hf.claimedLimit; unfold claimed at *
        rw [total_openThrough (fun j => charge_initial)]; exact this
      receivedLimit := by
        have := hf.receivedLimit; unfold received at *
        rw [total_openThrough (fun j => rfl)]; exact this
      streams := by
        intro j u hj
        rcases openThrough_cases hj with hj | ⟨_, _, _, _, rfl⟩
        · exact hf.streams j u hj
        · exact initial_safe hv }

theorem valid_of (hv : Valid m) (h1 : m'.localParameters = m.localParameters)
    (h2 : m'.peerParameters = m.peerParameters) : Valid m' := by
  unfold Valid at *; rw [h1, h2]; exact hv

theorem charge_resetSend (live : s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent)
    (hs : StreamSafe s) : charge (resetSend s code) ≤ charge s := by
  have hnr := not_reset_of_live live
  have he := hs.emittedBelow
  have h1 : SendReset SendState.resetSent := Or.inl rfl
  simp only [charge, resetSend, h1, hnr, ↓reduceIte, Option.getD_some]
  split_ifs with hd
  · rw [(hs.dataSentFinal hd).1]; simp
  · omega

theorem charge_acknowledgeStream :
    charge (acknowledgeStream s offset bytes fin) = charge s := by
  unfold acknowledgeStream
  split_ifs with hcov
  · simp only [charge]
    split_ifs with h1 h2 h3 <;> simp_all [SendReset]
  · rfl

/-- RFC 9000 sections 2.1 and 4.1: replacing the stream under its own ID by a safe stream with the same send
accounting, inside a prepared machine, keeps the invariants. -/
theorem replace_inv (hi : Inv p) (hs : p.streams id = some s) (ht : StreamSafe t)
    (hid : t.id = id) (he : t.emitted = s.emitted) (hc : charge t ≤ charge s)
    (hh : received (replace p id t) ≤ p.receiveMaxData) : Inv (replace p id t) := by
  obtain ⟨hv, hn, hf⟩ := hi
  exact ⟨hv, names_replace hn hs hid, flow_replace hf hs ht he hc hh⟩

theorem outcome_inv (hi : Inv m) (ho : Outcome c m m' ev) : Inv m' := by
  cases ho with
  | same => exact hi
  | created prep => exact prepared_inv hi prep
  | data prep h credit =>
    have hp := prepared_inv hi prep
    obtain ⟨hs, hid, _⟩ := prepared_stream hi.2.1 prep
    obtain ⟨_, _, _, rfl⟩ := receiveData_ok h
    exact replace_inv hp hs (dataStream_safe (receiveData_ok h).2.1 (receiveData_ok h).2.2.1
      (hp.2.2.streams _ _ hs)) hid rfl (le_refl _) credit
  | reset prep h credit =>
    have hp := prepared_inv hi prep
    obtain ⟨hs, hid, _⟩ := prepared_stream hi.2.1 prep
    obtain ⟨_, _, hc, hl, rfl⟩ := receiveReset_ok h
    exact replace_inv hp hs (resetStream_safe hc hl (hp.2.2.streams _ _ hs)) hid rfl (le_refl _) credit
  | stop prep live hcode =>
    have hp := prepared_inv hi prep
    obtain ⟨hs, hid, _⟩ := prepared_stream hi.2.1 prep
    have hsafe := hp.2.2.streams _ _ hs
    refine replace_inv hp hs (resetSend_safe hsafe) hid rfl (charge_resetSend live hsafe) ?_
    exact le_trans (le_of_eq (received_replace_same hs rfl)) hp.2.2.receivedLimit
  | request prep =>
    have hp := prepared_inv hi prep
    obtain ⟨hs, hid, _⟩ := prepared_stream hi.2.1 prep
    have hsafe := hp.2.2.streams _ _ hs
    refine replace_inv hp hs { hsafe with } hid rfl (le_refl _) ?_
    exact le_trans (le_of_eq (received_replace_same hs rfl)) hp.2.2.receivedLimit
  | limit prep range =>
    have hp := prepared_inv hi prep
    obtain ⟨hs, hid, _⟩ := prepared_stream hi.2.1 prep
    have hsafe := hp.2.2.streams _ _ hs
    refine replace_inv hp hs (limit_safe range hsafe) hid rfl (le_refl _) ?_
    exact le_trans (le_of_eq (received_replace_same hs rfl)) hp.2.2.receivedLimit
  | maxData range =>
    obtain ⟨hv, hn, hf⟩ := hi
    exact ⟨valid_of hv rfl rfl, names_eq hn rfl rfl rfl, flow_same hf rfl (le_max_left _ _) (le_refl _)⟩
  | maxStreams range =>
    rename_i v uni
    obtain ⟨hv, hn, hf⟩ := hi
    refine ⟨hv, names_same hn rfl rfl ?_ ?_, flow_same hf rfl (le_refl _) (le_refl _)⟩
    · intro k; simp only [raiseOwnLimit]; split_ifs <;> omega
    · intro k hk
      have := (hn.limits k hk).2
      simp only [raiseOwnLimit]; split_ifs <;> omega
  | close =>
    obtain ⟨hv, hn, hf⟩ := hi
    exact ⟨valid_of hv rfl rfl, names_eq hn rfl rfl rfl, flow_same hf rfl (le_refl _) (le_refl _)⟩

theorem closed_inv (hi : Inv m) : Inv { m with closed := true } := by
  obtain ⟨hv, hn, hf⟩ := hi
  exact ⟨valid_of hv rfl rfl, names_eq hn rfl rfl rfl, flow_same hf rfl (le_refl _) (le_refl _)⟩

theorem input_inv (hi : Inv m) (hc : c.Valid) : Inv (input c m f).1 := by
  rcases input_cases (f := f) hc with he | ⟨_, ho⟩ | ⟨e, he⟩
  · rw [he]; exact hi
  · exact outcome_inv hi ho
  · rw [he]; exact closed_inv hi

theorem acknowledge_inv (hi : Inv m) : Inv (acknowledge m f) := by
  obtain ⟨hv, hn, hf⟩ := hi
  unfold acknowledge
  split_ifs with hcl
  · exact ⟨hv, hn, hf⟩
  cases f with
  | stream id offset bytes fin =>
    dsimp only
    cases hs : m.streams id with
    | none => exact ⟨hv, hn, hf⟩
    | some s =>
      have hsafe := hf.streams id s hs
      refine replace_inv ⟨hv, hn, hf⟩ hs (acknowledgeStream_safe hsafe)
        (by rw [acknowledgeStream_id]; exact (hn.keyed id s hs).1) ?_
        (le_of_eq charge_acknowledgeStream) ?_
      · unfold acknowledgeStream; split_ifs <;> rfl
      · refine le_trans (le_of_eq (received_replace_same hs ?_)) hf.receivedLimit
        unfold acknowledgeStream; split_ifs <;> rfl
  | resetStream id error size =>
    dsimp only
    cases hs : m.streams id with
    | none => exact ⟨hv, hn, hf⟩
    | some s =>
      dsimp only
      split_ifs with hr
      · have hsafe := hf.streams id s hs
        refine replace_inv ⟨hv, hn, hf⟩ hs ?_ (hn.keyed id s hs).1 rfl ?_ ?_
        · exact { hsafe with
            finalLength := fun h => absurd (Or.inr rfl) h
            resetFinal := fun _ => hsafe.resetFinal (Or.inl hr.1)
            notAllAcknowledged := fun h => by simp at h
            finAfterFin := fun h => by simp at h
            dataSentFinal := fun h => by simp at h
            finSentLive := fun _ => Or.inr (Or.inr (Or.inr rfl))
            dataSentFin := fun h => by simp at h }
        · simp [charge, SendReset, hr.1]
        · exact le_trans (le_of_eq (received_replace_same hs rfl)) hf.receivedLimit
      · exact ⟨hv, hn, hf⟩
  | stopSending id error =>
    dsimp only
    cases hs : m.streams id with
    | none => exact ⟨hv, hn, hf⟩
    | some s =>
      dsimp only
      split_ifs with hr
      · have hsafe := hf.streams id s hs
        refine replace_inv ⟨hv, hn, hf⟩ hs { hsafe with } (hn.keyed id s hs).1 rfl (le_refl _) ?_
        exact le_trans (le_of_eq (received_replace_same hs rfl)) hf.receivedLimit
      · exact ⟨hv, hn, hf⟩
  | maxStreamData id maximum =>
    dsimp only
    cases hs : m.streams id with
    | none => exact ⟨hv, hn, hf⟩
    | some s =>
      have hsafe := hf.streams id s hs
      refine replace_inv ⟨hv, hn, hf⟩ hs { hsafe with } (hn.keyed id s hs).1 rfl (le_refl _) ?_
      exact le_trans (le_of_eq (received_replace_same hs rfl)) hf.receivedLimit
  | maxData maximum => exact ⟨valid_of hv rfl rfl, names_eq hn rfl rfl rfl, flow_same hf rfl (le_refl _) (le_refl _)⟩
  | maxStreams uni maximum => exact ⟨valid_of hv rfl rfl, names_eq hn rfl rfl rfl, flow_same hf rfl (le_refl _) (le_refl _)⟩
  | dataBlocked _ => exact ⟨hv, hn, hf⟩
  | streamDataBlocked _ _ => exact ⟨hv, hn, hf⟩
  | streamsBlocked _ _ => exact ⟨hv, hn, hf⟩
  | close _ _ => exact ⟨hv, hn, hf⟩

theorem step_high (h : StreamStep s a effects t) : t.high = s.high := by
  cases h <;> rfl

/-- RFC 9000 sections 2.1, 4.1, 4.5 and 4.6: every transition keeps the safety
invariants. In particular no stream ID is ever reused (2.1 MUST NOT), the
engine never sends beyond either flow control limit (4.1 MUST NOT), never opens
more streams than the peer allows (4.6 MUST NOT), and accepts no more data than
it advertised (4.1 MUST close otherwise). -/
theorem step_preserves (hi : Inv m) (h : MachineStep m a e m') : Inv m' := by
  cases h with
  | receive valid => exact input_inv hi valid
  | stream live member step sendCredit reserved =>
    rename_i s t
    obtain ⟨hv, hn, hf⟩ := hi
    refine ⟨hv, names_replace hn member (stream_id_preserved step), ?_⟩
    exact {
      emittedLimit := sendCredit
      claimedLimit := reserved
      receivedLimit := by
        rw [received_replace_same member (step_high step)]; exact hf.receivedLimit
      streams := by
        intro j u hj
        by_cases hji : j = s.id
        · subst hji; rw [replace_self] at hj; cases hj
          exact step_safe step (hf.streams _ _ member)
        · rw [replace_other hji] at hj; exact hf.streams j u hj }
  | «open» live kind credit name =>
    rename_i k uni streamId
    obtain ⟨hv, hn, hf⟩ := hi
    have hk : streamId % 4 = k ∧ streamId / 4 = m.nextNames k := by
      subst name; subst kind; constructor <;> split_ifs <;> omega
    have hlim : streamId / 4 < m.nameLimit (streamId % 4) := by rw [hk.1, hk.2]; exact credit.1
    refine ⟨hv, names_openThrough hn hlim, ?_⟩
    exact {
      emittedLimit := by
        have := hf.emittedLimit; unfold emitted at *
        rw [total_openThrough (fun j => rfl)]; exact this
      claimedLimit := by
        have := hf.claimedLimit; unfold claimed at *
        rw [total_openThrough (fun j => charge_initial)]; exact this
      receivedLimit := by
        have := hf.receivedLimit; unfold received at *
        rw [total_openThrough (fun j => rfl)]; exact this
      streams := by
        intro j u hj
        rcases openThrough_cases hj with hj | ⟨_, _, _, _, rfl⟩
        · exact hf.streams j u hj
        · exact initial_safe hv }
  | blocked => exact hi
  | accept =>
    obtain ⟨hv, hn, hf⟩ := hi
    exact ⟨valid_of hv rfl rfl, names_eq hn rfl rfl rfl, flow_same hf rfl (le_refl _) (le_refl _)⟩
  | maxData live range =>
    obtain ⟨hv, hn, hf⟩ := hi
    exact ⟨valid_of hv rfl rfl, names_eq hn rfl rfl rfl, flow_same hf rfl (le_refl _) (le_max_left _ _)⟩
  | maxStreams live kind range =>
    rename_i k uni maximum
    obtain ⟨hv, hn, hf⟩ := hi
    refine ⟨hv, names_same hn rfl rfl ?_ ?_, flow_same hf rfl (le_refl _) (le_refl _)⟩
    · intro j; dsimp only; split_ifs with h <;> [subst h; skip] <;> omega
    · intro j hj
      have := (hn.limits j hj).2
      have := (hn.limits k (by subst kind; split_ifs <;> omega)).2
      dsimp only; split_ifs with h <;> [subst h; skip] <;> omega
  | dataBlocked => exact hi
  | streamsBlocked => exact hi
  | retire => exact hi
  | close => exact closed_inv hi
  | closed => exact closed_inv hi
  | acknowledge => exact acknowledge_inv hi
  | lost => exact hi

/-- RFC 9000 sections 7.4 and 18.2: the machine after the handshake satisfies the
invariants. -/
theorem init_inv (lv : lp.Valid) (pv : pp.Valid) : Inv (init server lp pp) := by
  refine ⟨⟨lv, pv⟩, ?_, ?_⟩
  · exact {
      keyed := by intro j s h; simp [init] at h
      limits := by
        intro k _
        refine ⟨Nat.zero_le _, ?_⟩
        simp only [init, initialNameLimit]
        split_ifs
        · exact pv.streamsUni
        · exact lv.streamsUni
        · exact pv.streamsBidi
        · exact lv.streamsBidi
      lower := by intro k n _ h; simp [init] at h }
  · have hz : ∀ f, total (init server lp pp) f = 0 := by
      intro f; simp [total, init]
    exact {
      emittedLimit := by unfold emitted; rw [hz]; exact Nat.zero_le _
      claimedLimit := by unfold claimed; rw [hz]; exact Nat.zero_le _
      receivedLimit := by unfold received; rw [hz]; exact Nat.zero_le _
      streams := by intro j s h; simp [init] at h }

/-- RFC 9000 sections 2.1, 4.1, 4.5 and 4.6: every state of a run satisfies the invariants. -/
theorem run_inv (r : Run) (n : Nat) : Inv (r.state n) := by
  induction n with
  | zero =>
    obtain ⟨server, lp, pp, lv, pv, h⟩ := r.start
    rw [h]; exact init_inv lv pv
  | succ n ih => exact step_preserves ih (r.step n)

/-! ## How one transition changes the stream under one ID -/

/-- RFC 9000 sections 3, 13.3 and 19: the single-stream changes a transition can make. -/
inductive Change : Stream → Action → List Effect → Stream → Prop where
  | step (h : StreamStep s a e t) : Change s a e t
  | data : Change s a e (dataStream c s offset bytes fin)
  | reset (hc : ConsistentSize s size true) : Change s a e (resetStream c s error size)
  | stop (live : s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent)
      (hw : .wire (resetFrame (resetSend s code)) ∈ e) : Change s a e (resetSend s code)
  | request : Change s a e { s with resetRequested := some code }
  | limit : Change s a e { s with peerLimit := max s.peerLimit v }
  | ack : Change s a e (acknowledgeStream s offset bytes fin)
  | ackReset (h : s.send = .resetSent) : Change s a e { s with send := .resetReceived }
  | ackStop : Change s a e { s with stopAcknowledged := true }
  | ackLimit : Change s a e { s with limitKnown := max s.limitKnown v }

/-- RFC 9000 sections 2.1 and 3.2: the three ways a transition treats one ID: untouched, newly created, changed. -/
def StepCases (m m' : Machine) (a : Action) (e : List Effect) (j : Nat) : Prop :=
  m'.streams j = m.streams j ∨
  (m.streams j = none ∧ ∃ t, m'.streams j = some t ∧ (t = initial m j ∨ Change (initial m j) a e t)) ∨
  (∃ s t, m.streams j = some s ∧ m'.streams j = some t ∧ Change s a e t)

theorem openThrough_streams (j : Nat) :
    (openThrough m id).streams j = m.streams j ∨
      (m.streams j = none ∧ (openThrough m id).streams j = some (initial m j)) := by
  cases hj : (openThrough m id).streams j with
  | none =>
    left
    simp only [openThrough] at hj
    cases hm : m.streams j with
    | none => rfl
    | some s => rw [hm] at hj; cases hj
  | some u =>
    rcases openThrough_cases hj with h | ⟨h, _, _, _, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, rfl⟩

theorem prepared_streams (h : prepare m id sending = .ok (p, s, ev)) (j : Nat) :
    p.streams j = m.streams j ∨ (m.streams j = none ∧ p.streams j = some (initial m j)) := by
  obtain ⟨_, ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩⟩ := prepare_ok h
  · exact Or.inl rfl
  · exact openThrough_streams j

theorem prepared_target (hn : Names m) (h : prepare m id sending = .ok (p, s, ev)) :
    p.streams id = some s ∧ (m.streams id = some s ∨ (m.streams id = none ∧ s = initial m id)) := by
  refine ⟨(prepared_stream hn h).1, ?_⟩
  obtain ⟨_, ⟨hs, _, _⟩ | ⟨hs, _, _, _, rfl, _⟩⟩ := prepare_ok h
  · exact Or.inl hs
  · exact Or.inr ⟨hs, rfl⟩

theorem cases_prepared (h : prepare m id sending = .ok (p, s, ev)) (j : Nat) :
    StepCases m p a e j := by
  rcases prepared_streams h j with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h1, _, h2, Or.inl rfl⟩)

theorem cases_replace_prepared (hn : Names m) (h : prepare m name sending = .ok (p, s, ev))
    (hc : Change s a e t) (j : Nat) : StepCases m (replace p name t) a e j := by
  by_cases hj : j = name
  · subst hj
    obtain ⟨_, hs | ⟨hs, rfl⟩⟩ := prepared_target hn h
    · exact Or.inr (Or.inr ⟨s, t, hs, replace_self, hc⟩)
    · exact Or.inr (Or.inl ⟨hs, t, replace_self, Or.inr hc⟩)
  · rw [StepCases, replace_other hj]
    exact cases_prepared h j

theorem cases_same (h : m'.streams = m.streams) (j : Nat) : StepCases m m' a e j :=
  Or.inl (by rw [h])

theorem cases_replace (hs : m.streams name = some s) (hc : Change s a e t) (j : Nat) :
    StepCases m (replace m name t) a e j := by
  by_cases hj : j = name
  · subst hj; exact Or.inr (Or.inr ⟨s, t, hs, replace_self, hc⟩)
  · exact Or.inl (replace_other hj)

theorem outcome_cases (hn : Names m) (ho : Outcome c m m' e) (j : Nat) :
    StepCases m m' (.receive f) e j := by
  cases ho with
  | same => exact cases_same rfl j
  | created prep => exact cases_prepared prep j
  | data prep h credit =>
    obtain ⟨_, _, _, rfl⟩ := receiveData_ok h
    exact cases_replace_prepared hn prep Change.data j
  | reset prep h credit =>
    obtain ⟨_, _, hc, _, rfl⟩ := receiveReset_ok h
    exact cases_replace_prepared hn prep (Change.reset hc) j
  | stop prep live hcode =>
    exact cases_replace_prepared hn prep (Change.stop live (by simp)) j
  | request prep => exact cases_replace_prepared hn prep Change.request j
  | limit prep range => exact cases_replace_prepared hn prep Change.limit j
  | maxData => exact cases_same rfl j
  | maxStreams => exact cases_same rfl j
  | close => exact cases_same rfl j

theorem openThrough_cases_step (j : Nat) : StepCases m (openThrough m id) a e j := by
  rcases openThrough_streams (id := id) (m := m) j with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, _, h2, Or.inl rfl⟩)

theorem acknowledge_cases (j : Nat) : StepCases m (acknowledge m f) (.acknowledge f) [] j := by
  unfold acknowledge
  split_ifs with hcl
  · exact cases_same rfl j
  cases f with
  | stream id offset bytes fin =>
    dsimp only
    cases hs : m.streams id with
    | none => exact cases_same rfl j
    | some s => exact cases_replace hs Change.ack j
  | resetStream id error size =>
    dsimp only
    cases hs : m.streams id with
    | none => exact cases_same rfl j
    | some s =>
      dsimp only
      split_ifs with hr
      · exact cases_replace hs (Change.ackReset hr.1) j
      · exact cases_same rfl j
  | stopSending id error =>
    dsimp only
    cases hs : m.streams id with
    | none => exact cases_same rfl j
    | some s =>
      dsimp only
      split_ifs
      · exact cases_replace hs Change.ackStop j
      · exact cases_same rfl j
  | maxStreamData id maximum =>
    dsimp only
    cases hs : m.streams id with
    | none => exact cases_same rfl j
    | some s => exact cases_replace hs Change.ackLimit j
  | maxData => exact cases_same rfl j
  | maxStreams => exact cases_same rfl j
  | dataBlocked => exact cases_same rfl j
  | streamDataBlocked => exact cases_same rfl j
  | streamsBlocked => exact cases_same rfl j
  | close => exact cases_same rfl j

/-- Every transition leaves each ID untouched, creates it, or changes its
stream by one `Change`. -/
theorem step_cases (hi : Inv m) (h : MachineStep m a e m') (j : Nat) : StepCases m m' a e j := by
  cases h with
  | receive valid =>
    rcases input_cases (f := ‹Frame›) valid with he | ⟨_, ho⟩ | ⟨er, he⟩
    · rw [he]; exact cases_same rfl j
    · exact outcome_cases hi.2.1 ho j
    · rw [he]; exact cases_same rfl j
  | stream live member step => exact cases_replace member (Change.step step) j
  | «open» => exact openThrough_cases_step j
  | blocked => exact cases_same rfl j
  | accept => exact cases_same rfl j
  | maxData => exact cases_same rfl j
  | maxStreams => exact cases_same rfl j
  | dataBlocked => exact cases_same rfl j
  | streamsBlocked => exact cases_same rfl j
  | retire => exact cases_same rfl j
  | close => exact cases_same rfl j
  | closed => exact cases_same rfl j
  | acknowledge => exact acknowledge_cases j
  | lost => exact cases_same rfl j

/-- RFC 9000 section 19.19 and 10.2: a closed connection stays closed. -/
theorem step_closed (h : MachineStep m a e m') (hc : m.closed = true) : m'.closed = true := by
  cases h with
  | receive valid => simp [input, hc]
  | stream live => simp_all
  | «open» live => simp_all
  | blocked live => simp_all
  | accept live => simp_all
  | maxData live => simp_all
  | maxStreams live => simp_all
  | dataBlocked live => simp_all
  | streamsBlocked live => simp_all
  | retire live => simp_all
  | close => rfl
  | closed => rfl
  | acknowledge => simp [acknowledge, hc]
  | lost => exact hc

/-! ## What persists along a run -/

/-- RFC 9000 sections 3.1, 3.2, 4.5 and 13.3: facts about a stream that later
states keep. -/
structure Evolves (s t : Stream) : Prop where
  sent : ∀ i, s.sent i → t.sent i
  acknowledged : ∀ i, s.acknowledged i → t.acknowledged i
  dataReceived : s.send = .dataReceived → t.send = .dataReceived
  resetReceived : s.send = .resetReceived → t.send = .resetReceived
  resetSent : s.send = .resetSent →
    (t.send = .resetSent ∧ resetFrame t = resetFrame s) ∨ t.send = .resetReceived
  dataSent : s.send = .dataSent →
    (t.send = .dataSent ∧ t.sendFinal = s.sendFinal ∧ t.sendBytes = s.sendBytes) ∨
      t.send = .dataReceived ∨ SendReset t.send
  sending : s.send = .send → t.send = .send ∨ t.send = .dataSent ∨ t.send = .dataReceived ∨
    SendReset t.send
  finAcknowledged : s.finAcknowledged = true → t.finAcknowledged = true
  finalSize : s.finalSize.isSome = true → t.finalSize.isSome = true
  stopped : s.stopped = true → t.stopped = true
  stopAcknowledged : s.stopAcknowledged = true → t.stopAcknowledged = true
  sendFinal : s.sendFinal.isSome = true → t.sendFinal.isSome = true
  live : s.send ≠ .disabled → t.send ≠ .disabled
  bytes : s.sendBytes.length ≤ t.sendBytes.length

theorem Evolves.refl (s : Stream) : Evolves s s where
  sendFinal := id
  live := id
  bytes := le_refl _
  sent := fun _ h => h
  acknowledged := fun _ h => h
  dataReceived := id
  resetReceived := id
  resetSent := fun _ => Or.inl ⟨by assumption, rfl⟩
  dataSent := fun h => Or.inl ⟨h, rfl, rfl⟩
  sending := fun h => Or.inl h
  finAcknowledged := id
  finalSize := id
  stopped := id
  stopAcknowledged := id

theorem Evolves.trans (h1 : Evolves s t) (h2 : Evolves t u) : Evolves s u where
  sent := fun i h => h2.sent i (h1.sent i h)
  acknowledged := fun i h => h2.acknowledged i (h1.acknowledged i h)
  dataReceived := fun h => h2.dataReceived (h1.dataReceived h)
  resetReceived := fun h => h2.resetReceived (h1.resetReceived h)
  resetSent := by
    intro h
    rcases h1.resetSent h with ⟨ht, hf⟩ | ht
    · rcases h2.resetSent ht with ⟨hu, hf'⟩ | hu
      · exact Or.inl ⟨hu, hf'.trans hf⟩
      · exact Or.inr hu
    · exact Or.inr (h2.resetReceived ht)
  dataSent := by
    intro h
    rcases h1.dataSent h with ⟨ht, hf, hb⟩ | ht | ht
    · rcases h2.dataSent ht with ⟨hu, hf', hb'⟩ | hu | hu
      · exact Or.inl ⟨hu, hf'.trans hf, hb'.trans hb⟩
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr hu)
    · exact Or.inr (Or.inl (h2.dataReceived ht))
    · rcases ht with ht | ht
      · rcases h2.resetSent ht with ⟨hu, _⟩ | hu
        · exact Or.inr (Or.inr (Or.inl hu))
        · exact Or.inr (Or.inr (Or.inr hu))
      · exact Or.inr (Or.inr (Or.inr (h2.resetReceived ht)))
  sending := by
    intro h
    rcases h1.sending h with ht | ht | ht | ht
    · exact h2.sending ht
    · rcases h2.dataSent ht with ⟨hu, _, _⟩ | hu | hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inl hu))
      · exact Or.inr (Or.inr (Or.inr hu))
    · exact Or.inr (Or.inr (Or.inl (h2.dataReceived ht)))
    · rcases ht with ht | ht
      · rcases h2.resetSent ht with ⟨hu, _⟩ | hu
        · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hu)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (h2.resetReceived ht))))
  finAcknowledged := fun h => h2.finAcknowledged (h1.finAcknowledged h)
  finalSize := fun h => h2.finalSize (h1.finalSize h)
  stopped := fun h => h2.stopped (h1.stopped h)
  stopAcknowledged := fun h => h2.stopAcknowledged (h1.stopAcknowledged h)
  sendFinal := fun h => h2.sendFinal (h1.sendFinal h)
  live := fun h => h2.live (h1.live h)
  bytes := le_trans h1.bytes h2.bytes

/-- RFC 9000 section 3.1: send-side fields unchanged gives evolution, given the receive-side facts. -/
theorem evolves_of_send (hsend : t.send = s.send) (hsent : t.sent = s.sent)
    (hack : t.acknowledged = s.acknowledged) (hfinal : t.sendFinal = s.sendFinal)
    (hbytes : t.sendBytes = s.sendBytes) (hframe : resetFrame t = resetFrame s)
    (hfin : t.finAcknowledged = s.finAcknowledged)
    (hsize : s.finalSize.isSome = true → t.finalSize.isSome = true)
    (hstop : s.stopped = true → t.stopped = true)
    (hstopAck : s.stopAcknowledged = true → t.stopAcknowledged = true) : Evolves s t where
  sent := by rw [hsent]; exact fun _ h => h
  acknowledged := by rw [hack]; exact fun _ h => h
  dataReceived := by rw [hsend]; exact id
  resetReceived := by rw [hsend]; exact id
  resetSent := fun h => Or.inl ⟨by rw [hsend, h], hframe⟩
  dataSent := fun h => Or.inl ⟨by rw [hsend, h], hfinal, hbytes⟩
  sending := fun h => Or.inl (by rw [hsend, h])
  finAcknowledged := by rw [hfin]; exact id
  finalSize := hsize
  stopped := hstop
  stopAcknowledged := hstopAck
  sendFinal := by rw [hfinal]; exact id
  live := by rw [hsend]; exact id
  bytes := by rw [hbytes]

theorem resetSend_evolves (live : s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent) :
    Evolves s (resetSend s code) where
  sent := fun _ h => h
  acknowledged := fun _ h => h
  dataReceived := fun h => by rcases live with h' | h' | h' <;> simp_all
  resetReceived := fun h => by rcases live with h' | h' | h' <;> simp_all
  resetSent := fun h => by rcases live with h' | h' | h' <;> simp_all
  dataSent := fun _ => Or.inr (Or.inr (Or.inl rfl))
  sending := fun _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  finAcknowledged := id
  finalSize := id
  stopped := id
  stopAcknowledged := id
  sendFinal := fun _ => by simp [resetSend]
  live := fun _ => by simp [resetSend]
  bytes := le_refl _

theorem step_evolves (h : StreamStep s a e t) : Evolves s t := by
  cases h with
  | grant live => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id
  | write live notFinished credit =>
    refine { Evolves.refl s with
      dataReceived := ?_, resetReceived := ?_, resetSent := ?_, dataSent := ?_,
      bytes := by simp } <;>
    intro h <;> rcases live with h' | h' <;> simp_all
  | finish live first =>
    refine { Evolves.refl s with
      dataReceived := ?_, resetReceived := ?_, resetSent := ?_, dataSent := ?_,
      sendFinal := fun _ => rfl } <;>
    intro h <;> rcases live with h' | h' <;> simp_all
  | transmit content emptyOffset permission credit final range finished resend phase =>
    rename_i offset bytes fin next
    have hn := transmit_phase phase
    refine { Evolves.refl s with
      sent := fun i h => Or.inl h
      live := ?_
      dataReceived := ?_, resetReceived := ?_, resetSent := ?_, dataSent := ?_, sending := ?_ }
    · intro h; rcases hn with ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨h' | h', _⟩ <;> simp_all
    · intro h; rcases hn with ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨h' | h', _⟩ <;> simp_all
    · intro h; rcases hn with ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨h' | h', _⟩ <;> simp_all
    · intro h
      rcases hn with ⟨_, h'⟩ | ⟨h' | h', _⟩ | ⟨h' | h', _⟩
      · exact Or.inl ⟨h', rfl, rfl⟩
      all_goals simp_all
    · intro h
      rcases hn with ⟨h', _⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩
      · simp_all
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · intro _; rcases hn with ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> simp [h']
  | blocked phase atLimit =>
    have live := (sendStep_blocked phase).1
    refine { Evolves.refl s with
      dataReceived := ?_, resetReceived := ?_, resetSent := ?_, dataSent := ?_,
      sending := fun _ => Or.inl rfl, live := fun _ => by simp } <;>
    intro h <;> rcases live with h' | h' <;> simp_all
  | reset live code => exact resetSend_evolves live
  | retransmitReset => exact Evolves.refl s
  | read => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id
  | deliver => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id
  | endRead => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id
  | readReset => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id
  | stop => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id (fun _ => rfl) id
  | retransmitStop => exact Evolves.refl s
  | discard => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id (fun _ => rfl) id
  | advertiseStreamData => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id

theorem change_evolves (h : Change s a e t) : Evolves s t := by
  cases h with
  | step h => exact step_evolves h
  | data =>
    refine evolves_of_send rfl rfl rfl rfl rfl rfl rfl ?_ id id
    intro h; simp only [dataStream]; split_ifs <;> simp_all
  | reset hc => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) id id
  | stop live hw => exact resetSend_evolves live
  | request => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id
  | limit => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id
  | ack =>
    rename_i offset bytes fin
    unfold acknowledgeStream
    split_ifs with hcov
    · exact {
        sent := fun _ h => h
        acknowledged := fun _ h => Or.inl h
        dataReceived := by intro h; dsimp only; split_ifs with h' <;> simp_all
        resetReceived := by intro h; dsimp only; split_ifs with h' <;> simp_all
        resetSent := by intro h; left; dsimp only; split_ifs with h' <;> simp_all [resetFrame]
        dataSent := by
          intro h; dsimp only; split_ifs with h'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h, rfl, rfl⟩
        sending := by intro h; dsimp only; split_ifs with h' <;> simp_all
        finAcknowledged := by intro h; simp [h]
        finalSize := id
        stopped := id
        stopAcknowledged := id
        sendFinal := id
        live := by intro h; dsimp only; split_ifs with h' <;> simp_all
        bytes := le_refl _ }
    · exact Evolves.refl s
  | ackReset h =>
    exact { Evolves.refl s with
      live := fun _ => by simp
      resetSent := fun _ => Or.inr rfl
      dataReceived := fun h' => by simp_all
      resetReceived := fun _ => rfl
      dataSent := fun h' => by simp_all
      sending := fun h' => by simp_all }
  | ackStop => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id (fun _ => rfl)
  | ackLimit => exact evolves_of_send rfl rfl rfl rfl rfl rfl rfl id id id

/-- RFC 9000 sections 3.4 and 4.4: streams are never destroyed, and what a
stream has done stays done. -/
theorem step_keeps (hi : Inv m) (h : MachineStep m a e m') (hs : m.streams j = some s) :
    ∃ t, m'.streams j = some t ∧ Evolves s t := by
  rcases step_cases hi h j with he | ⟨hn, _⟩ | ⟨s', t, hs', ht, hc⟩
  · exact ⟨s, by rw [he, hs], Evolves.refl s⟩
  · rw [hs] at hn; cases hn
  · rw [hs] at hs'; cases hs'; exact ⟨t, ht, change_evolves hc⟩

theorem run_closed (r : Run) (hc : (r.state n).closed = true) :
    ∀ k, n ≤ k → (r.state k).closed = true := by
  intro k hk
  induction k with
  | zero => have : n = 0 := by omega
            subst this; exact hc
  | succ k ih =>
    by_cases hk' : n = k + 1
    · subst hk'; exact hc
    · exact step_closed (r.step k) (ih (by omega))

theorem run_keeps (r : Run) (hs : (r.state n).streams j = some s) :
    ∀ k, n ≤ k → ∃ t, (r.state k).streams j = some t ∧ Evolves s t := by
  intro k hk
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst this; exact ⟨s, hs, Evolves.refl s⟩
  | succ k ih =>
    by_cases hk' : n = k + 1
    · subst hk'; exact ⟨s, hs, Evolves.refl s⟩
    · obtain ⟨t, ht, he⟩ := ih (by omega)
      obtain ⟨u, hu, he'⟩ := step_keeps (run_inv r k) (r.step k) ht
      exact ⟨u, hu, he.trans he'⟩

theorem run_persist (r : Run) (P : Machine → Prop)
    (hp : ∀ {m a e m'}, Inv m → MachineStep m a e m' → P m → P m')
    (h : P (r.state k)) : ∀ k', k ≤ k' → P (r.state k') := by
  intro k' hk'
  induction k' with
  | zero =>
    have : k = 0 := by omega
    subst this; exact h
  | succ k' ih =>
    by_cases he : k = k' + 1
    · subst he; exact h
    · exact hp (run_inv r k') (r.step k') (ih (by omega))

theorem eventually_from (r : Run) (P : Machine → Prop)
    (hp : ∀ {m a e m'}, Inv m → MachineStep m a e m' → P m → P m')
    (h : Eventually j (fun k => P (r.state k))) (n : Nat) : Eventually n (fun k => P (r.state k)) := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨max k n, le_max_right _ _, run_persist r P hp hk _ (le_max_left _ _)⟩

theorem eventually_all (r : Run) (P : Nat → Machine → Prop)
    (hp : ∀ i {m a e m'}, Inv m → MachineStep m a e m' → P i m → P i m') (L n : Nat)
    (h : ∀ i, i < L → Eventually n (fun k => P i (r.state k))) :
    Eventually n (fun k => ∀ i, i < L → P i (r.state k)) := by
  induction L with
  | zero => exact ⟨n, le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨k1, hk1, h1⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨k2, hk2, h2⟩ := h L (by omega)
    refine ⟨max k1 k2, le_trans hk1 (le_max_left _ _), fun i hi => ?_⟩
    by_cases hiL : i < L
    · exact run_persist r (P i) (hp i) (h1 i hiL) _ (le_max_left _ _)
    · have : i = L := by omega
      subst this
      exact run_persist r (P i) (hp i) h2 _ (le_max_right _ _)

theorem infinitely_often {P : Nat → Prop} (n : Nat) (start : ∃ j, n ≤ j ∧ P j)
    (next : ∀ j, n ≤ j → P j → ∃ j', j < j' ∧ P j') : ∀ K, ∃ j, K ≤ j ∧ P j := by
  have : ∀ K, ∃ j, n ≤ j ∧ K ≤ j ∧ P j := by
    intro K
    induction K with
    | zero => obtain ⟨j, hj, hp⟩ := start; exact ⟨j, hj, Nat.zero_le _, hp⟩
    | succ K ih =>
      obtain ⟨j, hn, _, hp⟩ := ih
      obtain ⟨j', hj', hp'⟩ := next j hn hp
      exact ⟨j', by omega, by omega, hp'⟩
  intro K
  obtain ⟨j, _, hK, hp⟩ := this K
  exact ⟨j, hK, hp⟩

/-! ## Resolution persists -/

theorem byteResolved_step (hi : Inv m) (h : MachineStep m a e m') (hr : ByteResolved m id i) :
    ByteResolved m' id i := by
  rcases hr with hc | ⟨s, hs, hr⟩
  · exact Or.inl (step_closed h hc)
  · obtain ⟨t, ht, hev⟩ := step_keeps hi h hs
    refine Or.inr ⟨t, ht, ?_⟩
    rcases hr with hr | hr | hr | hr
    · exact Or.inl (hev.acknowledged i hr)
    · exact Or.inr (Or.inl (hev.dataReceived hr))
    · rcases hev.resetSent hr with ⟨h1, _⟩ | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inr (hev.resetReceived hr)))

theorem finResolved_step (hi : Inv m) (h : MachineStep m a e m') (hr : FinResolved m id) :
    FinResolved m' id := by
  rcases hr with hc | ⟨s, hs, hr⟩
  · exact Or.inl (step_closed h hc)
  · obtain ⟨t, ht, hev⟩ := step_keeps hi h hs
    refine Or.inr ⟨t, ht, ?_⟩
    rcases hr with hr | hr | hr | hr
    · exact Or.inl (hev.finAcknowledged hr)
    · exact Or.inr (Or.inl (hev.dataReceived hr))
    · rcases hev.resetSent hr with ⟨h1, _⟩ | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inr (hev.resetReceived hr)))

/-- RFC 9000 sections 13.3 and 19.4: in Reset Sent the RESET_STREAM content,
and so the final size, does not change; acknowledgements persist. -/
theorem allData_evolves (hev : Evolves s t) (hf : resetFrame t = resetFrame s)
    (h : AllDataAcknowledged s) : AllDataAcknowledged t := by
  simp only [resetFrame, Frame.resetStream.injEq] at hf
  refine ⟨hev.finAcknowledged h.1, fun i hi => hev.acknowledged i (h.2 i ?_)⟩
  rw [← hf.2.2]; exact hi

theorem sendResolved_step (hi : Inv m) (h : MachineStep m a e m') (hr : SendResolved m id) :
    SendResolved m' id := by
  rcases hr with hc | ⟨s, hs, hr⟩
  · exact Or.inl (step_closed h hc)
  · obtain ⟨t, ht, hev⟩ := step_keeps hi h hs
    rcases hr with hr | hr | ⟨hr, hall⟩
    · exact Or.inr ⟨t, ht, Or.inl (hev.dataReceived hr)⟩
    · exact Or.inr ⟨t, ht, Or.inr (Or.inl (hev.resetReceived hr))⟩
    · rcases hev.resetSent hr with ⟨h1, hf⟩ | h1
      · exact Or.inr ⟨t, ht, Or.inr (Or.inr ⟨h1, allData_evolves hev hf hall⟩)⟩
      · exact Or.inr ⟨t, ht, Or.inr (Or.inl h1)⟩

theorem finalKnown_step (hi : Inv m) (h : MachineStep m a e m') (hr : FinalKnown m id) :
    FinalKnown m' id := by
  rcases hr with hc | ⟨s, hs, hr⟩
  · exact Or.inl (step_closed h hc)
  · obtain ⟨t, ht, hev⟩ := step_keeps hi h hs
    exact Or.inr ⟨t, ht, hev.finalSize hr⟩

/-! ## What released frames and deliveries imply -/

theorem prepare_events (h : prepare m id sending = .ok (p, s, ev)) (hg : g ∈ ev) :
    ∃ j, g = .deliver (.opened j false) := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := prepare_ok h
  · simp at hg
  · simp only [opened, List.mem_map] at hg
    obtain ⟨j, _, rfl⟩ := hg
    exact ⟨j, rfl⟩

/-- RFC 9000 sections 3.5, 19.4 and 19.19: what processing a received frame can
emit: stream-open and reset notices, connection close, and the RESET_STREAM
answering a STOP_SENDING. It never emits stream data, STOP_SENDING or data
deliveries. -/
def InputEffect (m' : Machine) (g : Effect) : Prop :=
  (∃ j, g = .deliver (.opened j false)) ∨ (∃ er, g = .deliver (.connectionClosed er)) ∨
  (∃ x y z, g = .deliver (.reset x y z)) ∨ (∃ x y, g = .wire (.close x y)) ∨
  (∃ t, g = .wire (resetFrame t) ∧ m'.streams t.id = some t ∧ t.send = .resetSent)

theorem outcome_effects (hn : Names m) (ho : Outcome c m m' ev) (hg : g ∈ ev) :
    InputEffect m' g := by
  cases ho with
  | same => simp at hg
  | created prep => exact Or.inl (prepare_events prep hg)
  | data prep => exact Or.inl (prepare_events prep hg)
  | reset prep => exact Or.inl (prepare_events prep hg)
  | limit prep => exact Or.inl (prepare_events prep hg)
  | request prep => exact Or.inl (prepare_events prep hg)
  | stop prep live hcode =>
    rename_i name p s ev0 code error
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg | hg
    · exact Or.inl (prepare_events prep hg)
    · obtain ⟨_, hid, _⟩ := prepared_stream hn prep
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨resetSend s code, hg, ?_, rfl⟩)))
      have : (resetSend s code).id = name := hid
      rw [this]; exact replace_self
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, hg⟩))
  | maxData => simp at hg
  | maxStreams => simp at hg
  | close =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    exact Or.inr (Or.inl ⟨_, hg⟩)

theorem input_effects (hi : Inv m) (hc : c.Valid) (hg : g ∈ (input c m f).2) :
    InputEffect (input c m f).1 g := by
  rcases input_cases (f := f) hc with he | ⟨_, ho⟩ | ⟨er, he⟩
  · rw [he] at hg; simp at hg
  · exact outcome_effects hi.2.1 ho hg
  · rw [he] at hg ⊢
    simp only [closeWith, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hg⟩)))
    · exact Or.inr (Or.inl ⟨_, hg⟩)

/-- RFC 9000 sections 3.1 and 19.8: after a STREAM frame is released, its bytes
are recorded as sent and the sending part is in Send or Data Sent; with FIN it
is in Data Sent with that final size. -/
def StreamSentAfter (t : Stream) (off : Nat) (b : List UInt8) (fin : Bool) : Prop :=
  (∀ j, off ≤ j → j < off + b.length → t.sent j) ∧ (t.send = .send ∨ t.send = .dataSent) ∧
    (fin = true → t.send = .dataSent ∧ t.sendFinal = some (off + b.length))

theorem streamStep_wire_stream (h : StreamStep s a e t) (hw : .wire (.stream id off b fin) ∈ e) :
    id = s.id ∧ StreamSentAfter t off b fin := by
  cases h with
  | transmit content emptyOffset permission credit final range finished resend phase =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq,
      Frame.stream.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    refine ⟨rfl, fun j lo hi => Or.inr ⟨lo, hi⟩, ?_, ?_⟩
    · rcases transmit_phase phase with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]
    · intro hf
      rcases transmit_phase phase with ⟨_, h⟩ | ⟨_, h', _⟩ | ⟨_, _, h⟩
      · exact ⟨h, (final hf).1⟩
      · simp_all
      · exact ⟨h, (final hf).1⟩
  | grant => simp at hw
  | write => simp at hw
  | finish => simp at hw
  | blocked => simp at hw
  | reset => simp [resetFrame] at hw
  | retransmitReset => simp [resetFrame] at hw
  | read => simp at hw
  | deliver => simp at hw
  | endRead => simp at hw
  | readReset => simp at hw
  | stop => simp at hw
  | retransmitStop => simp at hw
  | discard => simp at hw
  | advertiseStreamData => simp at hw

theorem step_wire_stream (hi : Inv m) (h : MachineStep m a e m')
    (hw : .wire (.stream id off b fin) ∈ e) :
    ∃ t, m'.streams id = some t ∧ StreamSentAfter t off b fin := by
  cases h with
  | receive valid =>
    rcases input_effects hi valid hw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;>
      simp [resetFrame] at h
  | stream live member step sendCredit reserved =>
    obtain ⟨rfl, hs⟩ := streamStep_wire_stream step hw
    exact ⟨_, replace_self, hs⟩
  | «open» => simp at hw
  | blocked => simp at hw
  | accept => simp at hw
  | maxData => simp at hw
  | maxStreams => simp at hw
  | dataBlocked => simp at hw
  | streamsBlocked => simp at hw
  | retire => simp at hw
  | close => simp at hw
  | closed => simp at hw
  | acknowledge => simp at hw
  | lost => simp at hw

theorem streamStep_wire_reset (h : StreamStep s a e t) (hw : .wire (.resetStream id er sz) ∈ e) :
    id = s.id ∧ t.send = .resetSent ∧ resetFrame t = .resetStream id er sz := by
  cases h with
  | reset live code =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw
    · simp only [Effect.wire.injEq] at hw
      have hid : s.id = id := by simp [resetFrame, resetSend] at hw; exact hw.1.symm
      exact ⟨hid.symm, rfl, hw.symm⟩
    · simp at hw
  | retransmitReset phase =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq] at hw
    have hid : s.id = id := by simp [resetFrame] at hw; exact hw.1.symm
    exact ⟨hid.symm, phase, hw.symm⟩
  | transmit => simp at hw
  | grant => simp at hw
  | write => simp at hw
  | finish => simp at hw
  | blocked => simp at hw
  | read => simp at hw
  | deliver => simp at hw
  | endRead => simp at hw
  | readReset => simp at hw
  | stop => simp at hw
  | retransmitStop => simp at hw
  | discard => simp at hw
  | advertiseStreamData => simp at hw

/-- RFC 9000 sections 3.1 and 13.3: after RESET_STREAM is released, the sending
part is in Reset Sent and that frame is its RESET_STREAM. -/
theorem step_wire_reset (hi : Inv m) (h : MachineStep m a e m')
    (hw : .wire (.resetStream id er sz) ∈ e) :
    ∃ t, m'.streams id = some t ∧ t.send = .resetSent ∧ resetFrame t = .resetStream id er sz := by
  cases h with
  | receive valid =>
    rcases input_effects hi valid hw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨t, h, ht, hs⟩
    · simp at h
    · simp at h
    · simp at h
    · simp at h
    · simp only [Effect.wire.injEq] at h
      have hid : t.id = id := by simp [resetFrame] at h; exact h.1.symm
      rw [hid] at ht
      exact ⟨t, ht, hs, h.symm⟩
  | stream live member step sendCredit reserved =>
    obtain ⟨rfl, hs, hf⟩ := streamStep_wire_reset step hw
    exact ⟨_, replace_self, hs, hf⟩
  | «open» => simp at hw
  | blocked => simp at hw
  | accept => simp at hw
  | maxData => simp at hw
  | maxStreams => simp at hw
  | dataBlocked => simp at hw
  | streamsBlocked => simp at hw
  | retire => simp at hw
  | close => simp at hw
  | closed => simp at hw
  | acknowledge => simp at hw
  | lost => simp at hw

theorem streamStep_wire_stop (h : StreamStep s a e t) (hw : .wire (.stopSending id er) ∈ e) :
    id = s.id ∧ t.stopped = true := by
  cases h with
  | stop phase code =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq,
      Frame.stopSending.injEq] at hw
    exact ⟨hw.1, rfl⟩
  | retransmitStop phase stopped =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq,
      Frame.stopSending.injEq] at hw
    exact ⟨hw.1, stopped⟩
  | transmit => simp at hw
  | grant => simp at hw
  | write => simp at hw
  | finish => simp at hw
  | blocked => simp at hw
  | reset => simp [resetFrame] at hw
  | retransmitReset => simp [resetFrame] at hw
  | read => simp at hw
  | deliver => simp at hw
  | endRead => simp at hw
  | readReset => simp at hw
  | discard => simp at hw
  | advertiseStreamData => simp at hw

/-- RFC 9000 section 3.5: STOP_SENDING is released only for a stream whose
reading was aborted. -/
theorem step_wire_stop (hi : Inv m) (h : MachineStep m a e m') (hw : .wire (.stopSending id er) ∈ e) :
    ∃ t, m'.streams id = some t ∧ t.stopped = true := by
  cases h with
  | receive valid =>
    rcases input_effects hi valid hw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;>
      simp [resetFrame] at h
  | stream live member step sendCredit reserved =>
    obtain ⟨rfl, hs⟩ := streamStep_wire_stop step hw
    exact ⟨_, replace_self, hs⟩
  | «open» => simp at hw
  | blocked => simp at hw
  | accept => simp at hw
  | maxData => simp at hw
  | maxStreams => simp at hw
  | dataBlocked => simp at hw
  | streamsBlocked => simp at hw
  | retire => simp at hw
  | close => simp at hw
  | closed => simp at hw
  | acknowledge => simp at hw
  | lost => simp at hw

theorem streamStep_deliver_data (h : StreamStep s a e t) (hw : .deliver (.data id off b) ∈ e) :
    id = s.id ∧ off + b.length ≤ t.read := by
  cases h with
  | deliver live accepting credit nonempty content range =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.deliver.injEq,
      Event.data.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    exact ⟨rfl, le_refl _⟩
  | transmit => simp at hw
  | grant => simp at hw
  | write => simp at hw
  | finish => simp at hw
  | blocked => simp at hw
  | reset => simp at hw
  | retransmitReset => simp at hw
  | read => simp at hw
  | endRead => simp at hw
  | readReset => simp at hw
  | stop => simp at hw
  | retransmitStop => simp at hw
  | discard => simp at hw
  | advertiseStreamData => simp at hw

/-- RFC 9000 section 2.2: a data delivery advances the read offset past it. -/
theorem step_deliver_data (hi : Inv m) (h : MachineStep m a e m')
    (hw : .deliver (.data id off b) ∈ e) :
    ∃ t, m'.streams id = some t ∧ off + b.length ≤ t.read := by
  cases h with
  | receive valid =>
    rcases input_effects hi valid hw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;>
      simp at h
  | stream live member step sendCredit reserved =>
    obtain ⟨rfl, hs⟩ := streamStep_deliver_data step hw
    exact ⟨_, replace_self, hs⟩
  | «open» => simp at hw
  | blocked => simp at hw
  | accept => simp at hw
  | maxData => simp at hw
  | maxStreams => simp at hw
  | dataBlocked => simp at hw
  | streamsBlocked => simp at hw
  | retire => simp at hw
  | close => simp at hw
  | closed => simp at hw
  | acknowledge => simp at hw
  | lost => simp at hw

theorem step_acknowledge (h : MachineStep m (.acknowledge f) e m') : m' = acknowledge m f := by
  cases h with
  | stream _ _ step => cases step
  | acknowledge => rfl

theorem step_receive (h : MachineStep m (.receive f) e m') : ∃ c, c.Valid ∧ m' = (input c m f).1 := by
  cases h with
  | receive valid => exact ⟨_, valid, rfl⟩
  | stream _ _ step => cases step

theorem acknowledge_stream_at (hs : m.streams id = some s) (hcl : m.closed = false) :
    (acknowledge m (.stream id off b fin)).streams id = some (acknowledgeStream s off b fin) := by
  simp [acknowledge, hcl, hs, replace_self]

theorem acknowledgeStream_covers (hcov : ∀ j, off ≤ j → j < off + b.length → s.sent j)
    (lo : off ≤ i) (hi : i < off + b.length) : (acknowledgeStream s off b fin).acknowledged i := by
  unfold acknowledgeStream
  split_ifs
  · exact Or.inr ⟨lo, hi⟩

theorem acknowledgeStream_fin (hcov : ∀ j, off ≤ j → j < off + b.length → s.sent j)
    (hd : s.finSent = true) (hf : s.sendFinal = some (off + b.length)) :
    (acknowledgeStream s off b true).finAcknowledged = true := by
  unfold acknowledgeStream
  split_ifs
  · simp [hd, hf]

theorem acknowledge_reset_at (hs : m.streams id = some s) (hid : s.id = id)
    (hcl : m.closed = false) (hr : s.send = .resetSent) :
    (acknowledge m (resetFrame s)).streams id = some { s with send := .resetReceived } := by
  subst hid
  simp [acknowledge, resetFrame, hcl, hs, hr, replace_self]

theorem acknowledge_stop_at (hs : m.streams id = some s) (hcl : m.closed = false)
    (hst : s.stopped = true) :
    (acknowledge m (.stopSending id er)).streams id = some { s with stopAcknowledged := true } := by
  simp [acknowledge, hcl, hs, hst, replace_self]

/-! ## Where sent bytes, Data Sent and Reset Sent come from -/

theorem initial_not_sent : ¬ (initial m j).sent i := fun h => h

theorem initial_send : (initial m j).send = .ready ∨ (initial m j).send = .disabled := by
  simp only [initial]; split_ifs <;> simp

theorem acknowledgeStream_send :
    (acknowledgeStream s offset bytes fin).send = s.send ∨
      (s.send = .dataSent ∧ (acknowledgeStream s offset bytes fin).send = .dataReceived) := by
  unfold acknowledgeStream
  split_ifs with h1
  · dsimp only
    split_ifs with h2
    · exact Or.inr ⟨h2.1, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem acknowledgeStream_frame : resetFrame (acknowledgeStream s offset bytes fin) = resetFrame s := by
  unfold acknowledgeStream
  split_ifs <;> rfl

theorem change_sent (hc : Change s a e t) (ht : t.sent i) (hs : ¬ s.sent i) :
    ∃ g, Covers s.id i g ∧ .wire g ∈ e := by
  cases hc with
  | step h =>
    cases h
    all_goals (try (exact absurd ht hs))
    case transmit offset bytes fin next content empty permission credit final range finished resend phase =>
      rcases ht with ht | ⟨lo, hi⟩
      · exact absurd ht hs
      · exact ⟨_, ⟨offset, bytes, fin, rfl, lo, hi⟩, List.mem_singleton_self _⟩
  | ack => unfold acknowledgeStream at ht; split_ifs at ht <;> exact absurd ht hs
  | _ => exact absurd ht hs

theorem change_dataSent (hc : Change s a e t) (ht : t.send = .dataSent) :
    s.send = .dataSent ∨ ∃ g, Carries (.fin s.id) g ∧ .wire g ∈ e := by
  cases hc with
  | step h =>
    cases h
    all_goals (try (exact Or.inl ht))
    case transmit offset bytes fin next content empty permission credit final range finished resend phase =>
      rcases transmit_phase phase with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, hf, _⟩
      · exact Or.inl h
      · simp_all
      · subst hf; exact Or.inr ⟨_, ⟨offset, bytes, rfl⟩, List.mem_singleton_self _⟩
    case blocked => simp at ht
    case reset => simp [resetSend] at ht
  | stop => simp [resetSend] at ht
  | ack =>
    rcases acknowledgeStream_send (s := s) with h | ⟨h, h'⟩
    · rw [h] at ht; exact Or.inl ht
    · exact Or.inl h
  | ackReset => simp at ht
  | _ => exact Or.inl ht

theorem change_resetSent (hc : Change s a e t) (ht : t.send = .resetSent) :
    (s.send = .resetSent ∧ resetFrame t = resetFrame s) ∨ .wire (resetFrame t) ∈ e := by
  cases hc with
  | step h =>
    cases h
    all_goals (try (exact Or.inl ⟨ht, rfl⟩))
    case transmit offset bytes fin next content empty permission credit final range finished resend phase =>
      rcases transmit_phase phase with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
    case blocked => simp at ht
    case finish live first => rcases live with h | h <;> simp_all
    case reset => exact Or.inr (List.mem_cons_self ..)
  | stop live hw => exact Or.inr hw
  | ack =>
    rcases acknowledgeStream_send (s := s) with h | ⟨h, h'⟩
    · rw [h] at ht; exact Or.inl ⟨ht, acknowledgeStream_frame⟩
    · rw [h'] at ht; simp at ht
  | ackReset => simp at ht
  | _ => exact Or.inl ⟨ht, rfl⟩

theorem run_start_none (r : Run) : (r.state 0).streams id = none := by
  obtain ⟨_, _, _, _, _, h⟩ := r.start
  rw [h]; rfl

theorem run_sent_origin (r : Run) : ∀ n s, (r.state n).streams id = some s → s.sent i →
    ∃ j, j < n ∧ ∃ g, Covers id i g ∧ .wire g ∈ r.effects j := by
  intro n
  induction n with
  | zero => intro s hs; rw [run_start_none] at hs; cases hs
  | succ n ih =>
    intro s hs hsent
    have hi := run_inv r n
    rcases step_cases hi (r.step n) id with he | ⟨hn, t, ht, ht' | hc⟩ | ⟨s0, t, hs0, ht, hc⟩
    · rw [he] at hs
      obtain ⟨j, hj, rest⟩ := ih s hs hsent
      exact ⟨j, by omega, rest⟩
    · rw [hs] at ht; cases ht; subst ht'; exact absurd hsent initial_not_sent
    · rw [hs] at ht; cases ht
      obtain ⟨g, hg, hw⟩ := change_sent hc hsent initial_not_sent
      exact ⟨n, by omega, g, hg, hw⟩
    · rw [hs] at ht; cases ht
      by_cases h0 : s0.sent i
      · obtain ⟨j, hj, rest⟩ := ih s0 hs0 h0
        exact ⟨j, by omega, rest⟩
      · obtain ⟨g, hg, hw⟩ := change_sent hc hsent h0
        rw [(hi.2.1.keyed id s0 hs0).1] at hg
        exact ⟨n, by omega, g, hg, hw⟩

theorem run_dataSent_origin (r : Run) : ∀ n s, (r.state n).streams id = some s →
    s.send = .dataSent → ∃ j, j < n ∧ ∃ g, Carries (.fin id) g ∧ .wire g ∈ r.effects j := by
  intro n
  induction n with
  | zero => intro s hs; rw [run_start_none] at hs; cases hs
  | succ n ih =>
    intro s hs hd
    have hi := run_inv r n
    rcases step_cases hi (r.step n) id with he | ⟨hn, t, ht, ht' | hc⟩ | ⟨s0, t, hs0, ht, hc⟩
    · rw [he] at hs
      obtain ⟨j, hj, rest⟩ := ih s hs hd
      exact ⟨j, by omega, rest⟩
    · rw [hs] at ht; cases ht; subst ht'
      rcases initial_send (m := r.state n) (j := id) with h | h <;> simp_all
    · rw [hs] at ht; cases ht
      rcases change_dataSent hc hd with h0 | ⟨g, hg, hw⟩
      · rcases initial_send (m := r.state n) (j := id) with h | h <;> simp_all
      · exact ⟨n, by omega, g, hg, hw⟩
    · rw [hs] at ht; cases ht
      rcases change_dataSent hc hd with h0 | ⟨g, hg, hw⟩
      · obtain ⟨j, hj, rest⟩ := ih s0 hs0 h0
        exact ⟨j, by omega, rest⟩
      · rw [(hi.2.1.keyed id s0 hs0).1] at hg
        exact ⟨n, by omega, g, hg, hw⟩

theorem run_resetSent_origin (r : Run) : ∀ n s, (r.state n).streams id = some s →
    s.send = .resetSent → ∃ j, j < n ∧ .wire (resetFrame s) ∈ r.effects j := by
  intro n
  induction n with
  | zero => intro s hs; rw [run_start_none] at hs; cases hs
  | succ n ih =>
    intro s hs hd
    have hi := run_inv r n
    rcases step_cases hi (r.step n) id with he | ⟨hn, t, ht, ht' | hc⟩ | ⟨s0, t, hs0, ht, hc⟩
    · rw [he] at hs
      obtain ⟨j, hj, rest⟩ := ih s hs hd
      exact ⟨j, by omega, rest⟩
    · rw [hs] at ht; cases ht; subst ht'
      rcases initial_send (m := r.state n) (j := id) with h | h <;> simp_all
    · rw [hs] at ht; cases ht
      rcases change_resetSent hc hd with ⟨h0, _⟩ | hw
      · rcases initial_send (m := r.state n) (j := id) with h | h <;> simp_all
      · exact ⟨n, by omega, hw⟩
    · rw [hs] at ht; cases ht
      rcases change_resetSent hc hd with ⟨h0, hf⟩ | hw
      · obtain ⟨j, hj, rest⟩ := ih s0 hs0 h0
        exact ⟨j, by omega, by rw [hf]; exact rest⟩
      · exact ⟨n, by omega, hw⟩


/-! ## Progress -/

/-- RFC 9000 section 3.1, Figure 2: the sending part after a STREAM frame stays in Send or Data Sent until it is
resolved. -/
theorem live_or_resolved (hev : Evolves t0 t) (h0 : t0.send = .send ∨ t0.send = .dataSent) :
    t.send = .send ∨ t.send = .dataSent ∨ t.send = .dataReceived ∨ SendReset t.send := by
  rcases h0 with h0 | h0
  · exact hev.sending h0
  · rcases hev.dataSent h0 with ⟨h, _⟩ | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem closed_of_not_open {m : Machine} (h : ¬ m.closed = false) : m.closed = true := by
  simpa using h

/-- RFC 9000 sections 3.1 and 13.3: an acknowledgement of a released STREAM frame
resolves every byte it carries. -/
theorem byte_ack (r : Run) (hw : .wire g ∈ r.effects j) (hc : Covers id i g) (hjk : j < k)
    (ha : r.action k = .acknowledge g) : ByteResolved (r.state (k + 1)) id i := by
  obtain ⟨off, b, fin, rfl, lo, hi⟩ := hc
  obtain ⟨t0, ht0, hsent, _, _⟩ := step_wire_stream (run_inv r j) (r.step j) hw
  obtain ⟨t, ht, hev⟩ := run_keeps r ht0 k (by omega)
  have hstep := r.step k
  rw [ha] at hstep
  have hm := step_acknowledge hstep
  by_cases hcl : (r.state k).closed = true
  · exact Or.inl (step_closed (r.step k) hcl)
  · right
    refine ⟨acknowledgeStream t off b fin, ?_, Or.inl ?_⟩
    · rw [hm]; exact acknowledge_stream_at ht (by simpa using hcl)
    · exact acknowledgeStream_covers (fun j' lo' hi' => hev.sent j' (hsent j' lo' hi')) lo hi

/-- RFC 9000 sections 2.2, 3.1 and 13.3: every byte released in a STREAM frame is
eventually acknowledged, or abandoned by RESET_STREAM, or the connection
closes. The engine's retransmission duty and loss reporting make lost copies
reappear; fair delivery makes one of them arrive. -/
theorem byte_progress (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (hw : .wire f ∈ r.effects n) (hc : Covers id i f) :
    Eventually (n + 1) (fun k => ByteResolved (r.state k) id i) := by
  by_contra never
  have nv : ∀ k, n + 1 ≤ k → ¬ ByteResolved (r.state k) id i := fun k hk h => never ⟨k, hk, h⟩
  have tx : ∀ K, ∃ j, K ≤ j ∧ ∃ g, Carries (.byte id i) g ∧ .wire g ∈ r.effects j := by
    refine infinitely_often n ⟨n, le_refl _, f, hc, hw⟩ ?_
    rintro j hj ⟨g, hcg, hg⟩
    obtain ⟨k, hjk, ha | hl | hcl⟩ := loss j g hg
    · exact absurd (byte_ack r hg hcg hjk ha) (nv (k + 1) (by omega))
    · have hcg' : Covers id i g := hcg
      obtain ⟨off, b, fin, rfl, lo, hi⟩ := hcg'
      obtain ⟨t0, ht0, hsent0, hsend, _⟩ := step_wire_stream (run_inv r j) (r.step j) hg
      have need : ∀ k', k < k' → ByteNeeded id i (r.state k') := by
        intro k' hk'
        refine ⟨?_, ?_⟩
        · by_contra hcl'
          exact nv k' (by omega) (Or.inl (closed_of_not_open hcl'))
        · obtain ⟨t, ht, hev⟩ := run_keeps r ht0 k' (by omega)
          refine ⟨t, ht, ?_, ?_⟩
          · rcases live_or_resolved hev hsend with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd (Or.inr ⟨t, ht, Or.inr (Or.inl h)⟩) (nv k' (by omega))
            · exact absurd (Or.inr ⟨t, ht, Or.inr (Or.inr h)⟩) (nv k' (by omega))
          · exact ⟨hev.sent i (hsent0 i lo hi),
              fun hack => nv k' (by omega) (Or.inr ⟨t, ht, Or.inl hack⟩)⟩
      obtain ⟨k'', hk'', g', hcg', hg'⟩ := duties.retransmits.data k _ id i hl hcg need
      exact ⟨k'', by omega, g', hcg', hg'⟩
    · exact absurd (Or.inl hcl) (nv k (by omega))
  obtain ⟨k, hk, hcl | ⟨g, j0, hcg, hj0, hg, ha⟩⟩ := fair (.byte id i) (n + 1) tx
  · exact nv k hk (Or.inl hcl)
  · exact nv (k + 1) (by omega) (byte_ack r hg hcg hj0 ha)

/-- RFC 9000 sections 3.1 and 4.5: every byte recorded as sent is eventually
resolved. -/
theorem sent_progress (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (hs : (r.state n).streams id = some s) (hsent : s.sent i) :
    Eventually n (fun k => ByteResolved (r.state k) id i) := by
  obtain ⟨j, _, g, hcg, hg⟩ := run_sent_origin r n s hs hsent
  exact eventually_from r (fun m => ByteResolved m id i) byteResolved_step
    (byte_progress r duties loss fair hg hcg) n

/-- RFC 9000 sections 3.1 and 4.5: an acknowledgement of a released FIN records
the FIN. -/
theorem fin_ack (r : Run) (hw : .wire g ∈ r.effects j) (hc : Carries (.fin id) g) (hjk : j < k)
    (ha : r.action k = .acknowledge g) : FinResolved (r.state (k + 1)) id := by
  obtain ⟨off, b, rfl⟩ := hc
  obtain ⟨t0, ht0, hsent, _, hfin⟩ := step_wire_stream (run_inv r j) (r.step j) hw
  obtain ⟨hd0, hf0⟩ := hfin rfl
  obtain ⟨t, ht, hev⟩ := run_keeps r ht0 k (by omega)
  have hstep := r.step k
  rw [ha] at hstep
  have hm := step_acknowledge hstep
  by_cases hcl : (r.state k).closed = true
  · exact Or.inl (step_closed (r.step k) hcl)
  rcases hev.dataSent hd0 with ⟨hd, hfs, _⟩ | hd | hd
  · right
    refine ⟨acknowledgeStream t off b true, ?_, Or.inl ?_⟩
    · rw [hm]; exact acknowledge_stream_at ht (by simpa using hcl)
    · exact acknowledgeStream_fin (fun j' lo hi => hev.sent j' (hsent j' lo hi))
        (((run_inv r k).2.2.streams id t ht).dataSentFin hd) (hfs.trans hf0)
  · exact finResolved_step (run_inv r k) (r.step k) (Or.inr ⟨t, ht, Or.inr (Or.inl hd)⟩)
  · exact finResolved_step (run_inv r k) (r.step k) (Or.inr ⟨t, ht, Or.inr (Or.inr hd)⟩)

/-- RFC 9000 sections 4.5 ("A sender always communicates the final size of a
stream to the receiver reliably") and 13.3: a released FIN is eventually
acknowledged, or the stream is reset, or the connection closes. -/
theorem fin_progress (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (hw : .wire f ∈ r.effects n) (hc : Carries (.fin id) f) :
    Eventually (n + 1) (fun k => FinResolved (r.state k) id) := by
  by_contra never
  have nv : ∀ k, n + 1 ≤ k → ¬ FinResolved (r.state k) id := fun k hk h => never ⟨k, hk, h⟩
  have tx : ∀ K, ∃ j, K ≤ j ∧ ∃ g, Carries (.fin id) g ∧ .wire g ∈ r.effects j := by
    refine infinitely_often n ⟨n, le_refl _, f, hc, hw⟩ ?_
    rintro j hj ⟨g, hcg, hg⟩
    obtain ⟨k, hjk, ha | hl | hcl⟩ := loss j g hg
    · exact absurd (fin_ack r hg hcg hjk ha) (nv (k + 1) (by omega))
    · have hcg' := hcg
      obtain ⟨off, b, rfl⟩ := hcg'
      obtain ⟨t0, ht0, _, _, hfin⟩ := step_wire_stream (run_inv r j) (r.step j) hg
      have hd0 := (hfin rfl).1
      have need : ∀ k', k < k' → FinNeeded id (r.state k') := by
        intro k' hk'
        refine ⟨?_, ?_⟩
        · by_contra hcl'
          exact nv k' (by omega) (Or.inl (closed_of_not_open hcl'))
        · obtain ⟨t, ht, hev⟩ := run_keeps r ht0 k' (by omega)
          refine ⟨t, ht, ?_, ?_⟩
          · rcases hev.dataSent hd0 with ⟨h, _⟩ | h | h
            · exact h
            · exact absurd (Or.inr ⟨t, ht, Or.inr (Or.inl h)⟩) (nv k' (by omega))
            · exact absurd (Or.inr ⟨t, ht, Or.inr (Or.inr h)⟩) (nv k' (by omega))
          · cases hfa : t.finAcknowledged with
            | false => rfl
            | true => exact absurd (Or.inr ⟨t, ht, Or.inl hfa⟩) (nv k' (by omega))
      obtain ⟨k'', hk'', g', hcg', hg'⟩ := duties.retransmits.fin k _ id hl hcg need
      exact ⟨k'', by omega, g', hcg', hg'⟩
    · exact absurd (Or.inl hcl) (nv k (by omega))
  obtain ⟨k, hk, hcl | ⟨g, j0, hcg, hj0, hg, ha⟩⟩ := fair (.fin id) (n + 1) tx
  · exact nv k hk (Or.inl hcl)
  · exact nv (k + 1) (by omega) (fin_ack r hg hcg hj0 ha)

/-- RFC 9000 section 3.1 ("Once a packet containing a RESET_STREAM has been
acknowledged, the sending part of the stream enters the Reset Recvd state"). -/
theorem reset_ack (r : Run) (hw : .wire g ∈ r.effects j) (hc : Carries (.reset id) g) (hjk : j < k)
    (ha : r.action k = .acknowledge g) : SendResolved (r.state (k + 1)) id := by
  obtain ⟨er, sz, rfl⟩ := hc
  obtain ⟨t0, ht0, hr0, hf0⟩ := step_wire_reset (run_inv r j) (r.step j) hw
  obtain ⟨t, ht, hev⟩ := run_keeps r ht0 k (by omega)
  have hstep := r.step k
  rw [ha] at hstep
  have hm := step_acknowledge hstep
  by_cases hcl : (r.state k).closed = true
  · exact Or.inl (step_closed (r.step k) hcl)
  rcases hev.resetSent hr0 with ⟨hr, hf⟩ | hr
  · right
    refine ⟨{ t with send := .resetReceived }, ?_, Or.inr (Or.inl rfl)⟩
    rw [hm, ← hf0, ← hf]
    exact acknowledge_reset_at ht ((run_inv r k).2.1.keyed id t ht).1 (by simpa using hcl) hr
  · exact sendResolved_step (run_inv r k) (r.step k) (Or.inr ⟨t, ht, Or.inr (Or.inl hr)⟩)

/-- RFC 9000 sections 3.1, 4.5 and 13.3 ("Cancellation of stream transmission, as
carried in a RESET_STREAM frame, is sent until acknowledged or until all stream
data is acknowledged by the peer"): after a RESET_STREAM is released, the
sending part eventually reaches Reset Recvd or Data Recvd, or has all its data
acknowledged, unless the connection closes. -/
theorem reset_progress (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (hw : .wire f ∈ r.effects n) (hc : Carries (.reset id) f) :
    Eventually (n + 1) (fun k => SendResolved (r.state k) id) := by
  by_contra never
  have nv : ∀ k, n + 1 ≤ k → ¬ SendResolved (r.state k) id := fun k hk h => never ⟨k, hk, h⟩
  have tx : ∀ K, ∃ j, K ≤ j ∧ ∃ g, Carries (.reset id) g ∧ .wire g ∈ r.effects j := by
    refine infinitely_often n ⟨n, le_refl _, f, hc, hw⟩ ?_
    rintro j hj ⟨g, hcg, hg⟩
    obtain ⟨k, hjk, ha | hl | hcl⟩ := loss j g hg
    · exact absurd (reset_ack r hg hcg hjk ha) (nv (k + 1) (by omega))
    · have hcg' := hcg
      obtain ⟨er, sz, rfl⟩ := hcg'
      obtain ⟨t0, ht0, hr0, _⟩ := step_wire_reset (run_inv r j) (r.step j) hg
      have need : ∀ k', k < k' → ResetNeeded id (r.state k') := by
        intro k' hk'
        refine ⟨?_, ?_⟩
        · by_contra hcl'
          exact nv k' (by omega) (Or.inl (closed_of_not_open hcl'))
        · obtain ⟨t, ht, hev⟩ := run_keeps r ht0 k' (by omega)
          rcases hev.resetSent hr0 with ⟨h, _⟩ | h
          · refine ⟨t, ht, h, fun hall => ?_⟩
            exact nv k' (by omega) (Or.inr ⟨t, ht, Or.inr (Or.inr ⟨h, hall⟩)⟩)
          · exact absurd (Or.inr ⟨t, ht, Or.inr (Or.inl h)⟩) (nv k' (by omega))
      obtain ⟨k'', hk'', g', hcg', hg'⟩ := duties.retransmits.reset k _ id hl hcg need
      exact ⟨k'', by omega, g', hcg', hg'⟩
    · exact absurd (Or.inl hcl) (nv k (by omega))
  obtain ⟨k, hk, hcl | ⟨g, j0, hcg, hj0, hg, ha⟩⟩ := fair (.reset id) (n + 1) tx
  · exact nv k hk (Or.inl hcl)
  · exact nv (k + 1) (by omega) (reset_ack r hg hcg hj0 ha)

theorem reset_termination (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (hs : (r.state n).streams id = some s) (hr : s.send = .resetSent) :
    Eventually n (fun k => SendResolved (r.state k) id) := by
  obtain ⟨j, _, hw⟩ := run_resetSent_origin r n s hs hr
  have hid : s.id = id := ((run_inv r n).2.1.keyed id s hs).1
  have hc : Carries (.reset id) (resetFrame s) := ⟨_, _, by rw [resetFrame, hid]⟩
  exact eventually_from r (fun m => SendResolved m id) sendResolved_step
    (reset_progress r duties loss fair hw hc) n

/-- RFC 9000 sections 3.1 (Figure 2) and 13.3: a sending part in Data Sent or
Reset Sent eventually reaches Data Recvd or Reset Recvd, or stays in Reset Sent
with all stream data acknowledged (where 13.3 lets the engine stop resending
RESET_STREAM), unless the connection closes. -/
theorem termination_progress (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (hs : (r.state n).streams id = some s)
    (hsend : s.send = .dataSent ∨ s.send = .resetSent) :
    Eventually n (fun k => SendResolved (r.state k) id) := by
  rcases hsend with hd | hr
  · obtain ⟨j, _, g, hcg, hg⟩ := run_dataSent_origin r n s hs hd
    have hfin := eventually_from r (fun m => FinResolved m id) finResolved_step
      (fin_progress r duties loss fair hg hcg) n
    have hsafe := (run_inv r n).2.2.streams id s hs
    have hbytes := eventually_all r (fun i m => ByteResolved m id i)
      (fun i _ _ _ _ hi h hr => byteResolved_step hi h hr) s.sendBytes.length n
      (fun i hi => sent_progress r duties loss fair hs ((hsafe.dataSentFinal hd).2 i hi))
    obtain ⟨k1, hk1, h1⟩ := hfin
    obtain ⟨k2, hk2, h2⟩ := hbytes
    let K := max k1 k2
    have hK1 := run_persist r (fun m => FinResolved m id) finResolved_step h1 K (le_max_left _ _)
    have hK2 : ∀ i, i < s.sendBytes.length → ByteResolved (r.state K) id i := fun i hi =>
      run_persist r (fun m => ByteResolved m id i) byteResolved_step (h2 i hi) K (le_max_right _ _)
    have hKn : n ≤ K := le_trans hk1 (le_max_left _ _)
    by_cases hcl : (r.state K).closed = true
    · exact ⟨K, hKn, Or.inl hcl⟩
    obtain ⟨t, ht, hev⟩ := run_keeps r hs K hKn
    rcases hev.dataSent hd with ⟨htd, _, hbs⟩ | htd | htd
    · exfalso
      have hsafeK := (run_inv r K).2.2.streams id t ht
      apply hsafeK.notAllAcknowledged htd
      refine ⟨?_, ?_⟩
      · rcases hK1 with h | ⟨t', ht', h⟩
        · exact absurd h hcl
        · rw [ht] at ht'; cases ht'
          rcases h with h | h | h
          · exact h
          · simp_all
          · rcases h with h | h <;> simp_all
      · intro i hi
        rw [hbs] at hi
        rcases hK2 i hi with h | ⟨t', ht', h⟩
        · exact absurd h hcl
        · rw [ht] at ht'; cases ht'
          rcases h with h | h | h
          · exact h
          · simp_all
          · rcases h with h | h <;> simp_all
    · exact ⟨K, hKn, Or.inr ⟨t, ht, Or.inl htd⟩⟩
    · rcases htd with htd | htd
      · obtain ⟨k, hk, h⟩ := reset_termination r duties loss fair ht htd
        exact ⟨k, le_trans hKn hk, h⟩
      · exact ⟨K, hKn, Or.inr ⟨t, ht, Or.inr (Or.inl htd)⟩⟩
  · exact reset_termination r duties loss fair hs hr

/-- RFC 9000 sections 2.4, 3.1 and 13.3: once the application ends a stream,
the sending part is eventually resolved (`SendResolved`), unless the
connection closes. -/
theorem finish_progress (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (hs : (r.state n).streams id = some s)
    (hsend : s.send = .ready ∨ s.send = .send) (hfin : s.sendFinal.isSome = true) :
    Eventually n (fun k => SendResolved (r.state k) id) := by
  by_cases hall : ∀ k, n ≤ k → EndNeeded id (r.state k)
  · obtain ⟨k, hk, g, ⟨off, b, rfl⟩, hg⟩ := duties.sendEnd id n hall
    obtain ⟨t, ht, _, _, hd⟩ := step_wire_stream (run_inv r k) (r.step k) hg
    obtain ⟨k', hk', h⟩ := termination_progress r duties loss fair ht (Or.inl (hd rfl).1)
    exact ⟨k', by omega, h⟩
  · push Not at hall
    obtain ⟨k, hk, hnot⟩ := hall
    obtain ⟨t, ht, hev⟩ := run_keeps r hs k hk
    by_cases hcl : (r.state k).closed = true
    · exact ⟨k, hk, Or.inl hcl⟩
    have hlive : t.send ≠ .disabled := hev.live (by rcases hsend with h | h <;> simp [h])
    have hnot' : ¬ (t.send = .ready ∨ t.send = .send) := fun h =>
      hnot ⟨by simpa using hcl, t, ht, h, hev.sendFinal hfin⟩
    cases htsend : t.send with
    | disabled => exact absurd htsend hlive
    | ready => exact absurd (Or.inl htsend) hnot'
    | send => exact absurd (Or.inr htsend) hnot'
    | dataSent =>
      obtain ⟨k', hk', h⟩ := termination_progress r duties loss fair ht (Or.inl htsend)
      exact ⟨k', by omega, h⟩
    | dataReceived => exact ⟨k, hk, Or.inr ⟨t, ht, Or.inl htsend⟩⟩
    | resetSent =>
      obtain ⟨k', hk', h⟩ := termination_progress r duties loss fair ht (Or.inr htsend)
      exact ⟨k', by omega, h⟩
    | resetReceived => exact ⟨k, hk, Or.inr ⟨t, ht, Or.inr (Or.inl htsend)⟩⟩

/-- RFC 9000 sections 2.4 and 3.1: every byte the application wrote is
eventually acknowledged, or abandoned by RESET_STREAM, or the connection closes. -/
theorem write_progress (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (hs : (r.state n).streams id = some s)
    (hsend : s.send = .ready ∨ s.send = .send) (hlen : i < s.sendBytes.length) :
    Eventually n (fun k => ByteResolved (r.state k) id i) := by
  by_cases hall : ∀ k, n ≤ k → WrittenNeeded id i (r.state k)
  · obtain ⟨k, hk, g, hcg, hg⟩ := duties.sendWritten id i n hall
    obtain ⟨k', hk', h⟩ := byte_progress r duties loss fair hg hcg
    exact ⟨k', by omega, h⟩
  · push Not at hall
    obtain ⟨k, hk, hnot⟩ := hall
    obtain ⟨t, ht, hev⟩ := run_keeps r hs k hk
    by_cases hcl : (r.state k).closed = true
    · exact ⟨k, hk, Or.inl hcl⟩
    by_cases hsent : t.sent i
    · obtain ⟨k', hk', h⟩ := sent_progress r duties loss fair ht hsent
      exact ⟨k', by omega, h⟩
    have hlen' : i < t.sendBytes.length := lt_of_lt_of_le hlen hev.bytes
    have hlive : t.send ≠ .disabled := hev.live (by rcases hsend with h | h <;> simp [h])
    have hnot' : ¬ (t.send = .ready ∨ t.send = .send) := fun h =>
      hnot ⟨by simpa using hcl, t, ht, h, hlen', hsent⟩
    cases htsend : t.send with
    | disabled => exact absurd htsend hlive
    | ready => exact absurd (Or.inl htsend) hnot'
    | send => exact absurd (Or.inr htsend) hnot'
    | dataSent =>
      exact absurd ((((run_inv r k).2.2.streams id t ht).dataSentFinal htsend).2 i hlen') hsent
    | dataReceived => exact ⟨k, hk, Or.inr ⟨t, ht, Or.inr (Or.inl htsend)⟩⟩
    | resetSent => exact ⟨k, hk, Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inl htsend))⟩⟩
    | resetReceived => exact ⟨k, hk, Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inr htsend))⟩⟩

/-- RFC 9000 section 2.2: previously accepted byte data never changes. -/
theorem insert_preserves (h : old i = some b) : insertBytes old offset bytes i = some b := by
  simp [insertBytes, h]

theorem acknowledgeStream_receive :
    (acknowledgeStream s offset bytes fin).receive = s.receive ∧
    (acknowledgeStream s offset bytes fin).read = s.read ∧
    (acknowledgeStream s offset bytes fin).high = s.high ∧
    (acknowledgeStream s offset bytes fin).readCredit = s.readCredit ∧
    (acknowledgeStream s offset bytes fin).stopped = s.stopped ∧
    (acknowledgeStream s offset bytes fin).receiveBytes = s.receiveBytes := by
  unfold acknowledgeStream
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9000 sections 2.2 and 3.2: a readable byte stays readable until it is
delivered or reading ends. -/
theorem readable_step (hi : Inv m) (h : MachineStep m a e m') (hr : Readable m id i) :
    Readable m' id i ∨ ReadResolved m' id i := by
  obtain ⟨_, s, hs, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩ := hr
  by_cases hcl : m'.closed = true
  · exact Or.inr (Or.inl hcl)
  have hcl' : m'.closed = false := by simpa using hcl
  rcases step_cases hi h id with he | ⟨hn, _⟩ | ⟨s', t, hs', ht, hc⟩
  · exact Or.inl ⟨hcl', s, by rw [he, hs], hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
  · rw [hs] at hn; cases hn
  · rw [hs] at hs'; cases hs'
    have hsafe := hi.2.2.streams id s hs
    cases hc with
    | step hstep =>
      cases hstep with
      | deliver live accepting credit nonempty content range =>
        refine Or.inr (Or.inr ⟨_, ht, Or.inl ?_⟩)
        have := List.length_pos_of_ne_nil nonempty
        dsimp only; omega
      | read =>
        exact Or.inl ⟨hcl', _, ht, hread, hhigh, by dsimp only; omega, hstop, hrecv, b, hb⟩
      | endRead phase complete =>
        exfalso; have := hsafe.finalHigh _ complete; omega
      | readReset phase => rcases hrecv with h' | h' | h' <;> simp_all
      | stop => exact Or.inr (Or.inr ⟨_, ht, Or.inr (Or.inl rfl)⟩)
      | discard => exact Or.inr (Or.inr ⟨_, ht, Or.inr (Or.inl rfl)⟩)
      | advertiseStreamData => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
      | transmit => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
      | grant => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
      | write => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
      | finish => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
      | blocked => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
      | reset => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
      | retransmitReset => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
      | retransmitStop => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
    | data =>
      rename_i c offset bytes fin
      have hkeep : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
          (s.receive = .resetReceived ∧ c.keepAfterReset = true) := by
        rcases hrecv with h' | h' | h' <;> simp [h']
      refine Or.inl ⟨hcl', _, ht, hread, ?_, hcredit, hstop, ?_, b, ?_⟩
      · simp only [dataStream]; omega
      · simp only [dataStream]
        rcases dataPhase_cases (cur := s.receive) (keep := c.keepAfterReset)
          (fs := if fin = true then some (offset + bytes.length) else s.finalSize)
          (comp := Complete (if s.receive = .receive ∨ s.receive = .sizeKnown ∨
            s.receive = .dataReceived ∨ (s.receive = .resetReceived ∧ c.keepAfterReset = true)
            then insertBytes s.receiveBytes offset bytes else s.receiveBytes))
          with heq | ⟨_, ⟨h1, _⟩ | ⟨h1 | h1, _⟩⟩ | ⟨h1, _, _⟩
        · rw [heq]; exact hrecv
        · rw [h1]; exact Or.inl rfl
        · rw [h1]; exact Or.inr (Or.inl rfl)
        · rw [h1]; exact Or.inr (Or.inr rfl)
        · rcases hrecv with h' | h' | h' <;> simp_all
      · simp only [dataStream]
        rw [iteTrue hkeep]
        exact insert_preserves hb
    | reset hc =>
      rename_i size c error
      simp only [resetStream] at ht
      by_cases he : EntersReset c s
      · exact Or.inr (Or.inr ⟨_, ht, Or.inr (Or.inr (Or.inl (by rw [iteTrue he])))⟩)
      · have := hc.2 rfl
        refine Or.inl ⟨hcl', _, ht, hread, by dsimp only; omega, hcredit, hstop, ?_, b, hb⟩
        rw [iteFalse he]; exact hrecv
    | stop => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
    | request => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
    | limit => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
    | ack =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := acknowledgeStream_receive (s := s) (offset := ‹_›)
        (bytes := ‹_›) (fin := ‹_›)
      exact Or.inl ⟨hcl', _, ht, by rw [h2]; exact hread, by rw [h3]; exact hhigh,
        by rw [h4]; exact hcredit, by rw [h5]; exact hstop, by rw [h1]; exact hrecv, b,
        by rw [h6]; exact hb⟩
    | ackReset => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
    | ackStop => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩
    | ackLimit => exact Or.inl ⟨hcl', _, ht, hread, hhigh, hcredit, hstop, hrecv, b, hb⟩

/-- RFC 9000 section 2.2 ("Endpoints MUST be able to deliver stream data to an
application as an ordered byte stream"): a byte that is next in order, has
arrived, and has application credit is eventually delivered, unless reading
ends or the connection closes. -/
theorem read_progress (r : Run) (duties : EngineDuties r) (hr : Readable (r.state n) id i) :
    Eventually n (fun k => ReadResolved (r.state k) id i) := by
  by_contra never
  have nv : ∀ k, n ≤ k → ¬ ReadResolved (r.state k) id i := fun k hk h => never ⟨k, hk, h⟩
  have stay : ∀ k, n ≤ k → Readable (r.state k) id i := by
    intro k hk
    induction k with
    | zero =>
      have : n = 0 := by omega
      subst this; exact hr
    | succ k ih =>
      by_cases hk' : n = k + 1
      · subst hk'; exact hr
      · rcases readable_step (run_inv r k) (r.step k) (ih (by omega)) with h | h
        · exact h
        · exact absurd h (nv (k + 1) (by omega))
  obtain ⟨k, hk, off, b, hd, lo, hi⟩ := duties.deliver id i n stay
  obtain ⟨t, ht, hread⟩ := step_deliver_data (run_inv r k) (r.step k) hd
  exact nv (k + 1) (by omega) (Or.inr ⟨t, ht, Or.inl (by omega)⟩)

/-- RFC 9000 section 13.3: an acknowledged STOP_SENDING is recorded. -/
theorem stop_ack (r : Run) (hw : .wire g ∈ r.effects j) (hc : Carries (.stop id) g) (hjk : j < k)
    (ha : r.action k = .acknowledge g) :
    (r.state (k + 1)).closed = true ∨
      ∃ t, (r.state (k + 1)).streams id = some t ∧ t.stopAcknowledged = true := by
  obtain ⟨er, rfl⟩ := hc
  obtain ⟨t0, ht0, hst⟩ := step_wire_stop (run_inv r j) (r.step j) hw
  obtain ⟨t, ht, hev⟩ := run_keeps r ht0 k (by omega)
  have hstep := r.step k
  rw [ha] at hstep
  have hm := step_acknowledge hstep
  by_cases hcl : (r.state k).closed = true
  · exact Or.inl (step_closed (r.step k) hcl)
  · right
    refine ⟨{ t with stopAcknowledged := true }, ?_, rfl⟩
    rw [hm]
    exact acknowledge_stop_at ht (by simpa using hcl) (hev.stopped hst)

theorem prepare_existing (hs : m.streams id = some s) (hb : id < bound)
    (hdir : ¬ (id % 4 ≥ 2 ∧ Local m id ≠ sending)) : prepare m id sending = .ok (m, s, []) := by
  unfold prepare
  rw [iteFalse (by omega), iteFalse hdir, hs]

theorem prepare_wrong_direction (hb : id < bound) (hdir : id % 4 ≥ 2 ∧ Local m id ≠ sending) :
    prepare m id sending = .error .streamState := by
  unfold prepare
  rw [iteFalse (by omega), iteTrue hdir]

theorem commit_error (h : commit p id ev r = .error er) : r = .error er ∨ er = .flowControl := by
  cases r with
  | error e => cases h; exact Or.inl rfl
  | ok t =>
    simp only [commit] at h
    split_ifs at h
    cases h; exact Or.inr rfl

theorem receiveReset_error (hc : ConsistentSize s size true)
    (h : receiveReset c s error size = .error er) : er ≠ .finalSize := by
  unfold receiveReset at h
  by_cases h1 : size ≥ bound ∨ error ≥ bound
  · rw [iteTrue h1] at h; cases h; simp
  rw [iteFalse h1, iteFalse (not_not.mpr hc)] at h
  by_cases h3 : size > s.receiveLimit
  · rw [iteTrue h3] at h; cases h; simp
  · rw [iteFalse h3] at h; cases h

theorem receiveData_error (hc : ConsistentSize s (offset + bytes.length) fin)
    (h : receiveData c s offset bytes fin = .error er) : er ≠ .finalSize := by
  unfold receiveData at h
  by_cases h1 : offset + bytes.length ≥ bound
  · rw [iteTrue h1] at h; cases h; simp
  rw [iteFalse h1, iteFalse (not_not.mpr hc)] at h
  by_cases h3 : offset + bytes.length > s.receiveLimit
  · rw [iteTrue h3] at h; cases h; simp
  · rw [iteFalse h3] at h; cases h

/-- RFC 9000 sections 4.5 and 11: a received frame either succeeds or closes the connection, unless it is a
dropped final-size error. -/
theorem input_known (hcl : m.closed = false)
    (hok : ∀ m' ev, receiveFrame c m f = .ok (m', ev) → FinalKnown m' id)
    (herr : ∀ er, receiveFrame c m f = .error er → er ≠ .finalSize) :
    FinalKnown (input c m f).1 id := by
  unfold input
  rw [iteFalse (by simp [hcl])]
  cases hr : receiveFrame c m f with
  | ok v =>
    obtain ⟨m', ev⟩ := v
    exact hok m' ev hr
  | error er =>
    dsimp only
    rw [iteFalse (fun h => herr er hr h.1)]
    exact Or.inl rfl

/-- RFC 9000 sections 3.2, 4.5 and 19.4: a RESET_STREAM, or a STREAM frame with
FIN, whose final size is consistent with the data received, fixes the final
size (or the connection closes on another error). -/
theorem final_frame_known (hi : Inv m) (h : MachineStep m (.receive f) e m')
    (hs : m.streams id = some t) (hnone : t.finalSize = none)
    (hf : (∃ code size, f = .resetStream id code size ∧ t.high ≤ size) ∨
      (∃ off b, f = .stream id off b true ∧ t.high ≤ off + b.length)) : FinalKnown m' id := by
  obtain ⟨c, hc, rfl⟩ := step_receive h
  have hb := (hi.2.1.keyed id t hs).2.1
  by_cases hcl : m.closed = true
  · unfold input; rw [iteTrue hcl]; exact Or.inl hcl
  have hcl' : m.closed = false := by simpa using hcl
  have hcons : ∀ x, t.high ≤ x → ConsistentSize t x true := fun x hx =>
    ⟨fun size h => (by rw [hnone] at h; cases h), fun _ => hx⟩
  by_cases hdir : id % 4 ≥ 2 ∧ Local m id ≠ false
  · have hp := prepare_wrong_direction (sending := false) hb hdir
    apply input_known hcl'
    · intro m' ev hr
      rcases hf with ⟨code, size, rfl, _⟩ | ⟨off, b, rfl, _⟩ <;>
        simp only [receiveFrame, hp] at hr <;> cases hr
    · intro er hr
      rcases hf with ⟨code, size, rfl, _⟩ | ⟨off, b, rfl, _⟩ <;>
        simp only [receiveFrame, hp] at hr <;> (cases hr; simp)
  have hp := prepare_existing (sending := false) hs hb hdir
  apply input_known hcl'
  · intro m' ev hr
    rcases hf with ⟨code, size, rfl, hsz⟩ | ⟨off, b, rfl, hsz⟩
    · simp only [receiveFrame, hp] at hr
      obtain ⟨t', hr', _, rfl, _⟩ := commit_ok hr
      obtain ⟨_, _, _, _, rfl⟩ := receiveReset_ok hr'
      exact Or.inr ⟨_, replace_self, by simp [resetStream]⟩
    · simp only [receiveFrame, hp] at hr
      obtain ⟨t', hr', _, rfl, _⟩ := commit_ok hr
      obtain ⟨_, _, _, rfl⟩ := receiveData_ok hr'
      exact Or.inr ⟨_, replace_self, by simp [dataStream]⟩
  · intro er hr
    rcases hf with ⟨code, size, rfl, hsz⟩ | ⟨off, b, rfl, hsz⟩
    · simp only [receiveFrame, hp] at hr
      rcases commit_error hr with hr' | rfl
      · exact receiveReset_error (hcons size hsz) hr'
      · simp
    · simp only [receiveFrame, hp] at hr
      rcases commit_error hr with hr' | rfl
      · exact receiveData_error (hcons _ hsz) hr'
      · simp

/-- RFC 9000 sections 3.5, 4.4 and 4.5: after this endpoint sends STOP_SENDING,
both endpoints eventually agree on the final size (4.4: "Endpoints need to
eventually agree on the amount of flow control credit that has been consumed
on every stream"), unless the connection closes. -/
theorem cancellation_progress (r : Run) (duties : EngineDuties r) (loss : LossDetection r)
    (fair : FairDelivery r) (peer : PeerFinalFair r)
    (hw : .wire (.stopSending id er) ∈ r.effects n) :
    Eventually (n + 1) (fun k => FinalKnown (r.state k) id) := by
  by_contra never
  have nv : ∀ k, n + 1 ≤ k → ¬ FinalKnown (r.state k) id := fun k hk h => never ⟨k, hk, h⟩
  have openAt : ∀ k, n + 1 ≤ k → (r.state k).closed = false := fun k hk => by
    by_contra h; exact nv k hk (Or.inl (closed_of_not_open h))
  have unknown : ∀ k, n + 1 ≤ k → ∀ t, (r.state k).streams id = some t → t.finalSize = none :=
    fun k hk t ht => by
      cases hfs : t.finalSize with
      | none => rfl
      | some x => exact absurd (Or.inr ⟨t, ht, by simp [hfs]⟩) (nv k hk)
  -- the peer eventually has the STOP_SENDING
  have acked : ∃ k, n + 1 ≤ k ∧ ∃ t, (r.state k).streams id = some t ∧ t.stopAcknowledged = true := by
    by_contra none
    push Not at none
    have nack : ∀ k, n + 1 ≤ k → ∀ t, (r.state k).streams id = some t →
        t.stopAcknowledged = false := fun k hk t ht => by
      cases hsa : t.stopAcknowledged with
      | false => rfl
      | true => exact absurd hsa (none k hk t ht)
    have ackOk : ∀ j g k, Carries (.stop id) g → .wire g ∈ r.effects j → j < k →
        r.action k = .acknowledge g → n ≤ k → False := by
      intro j g k hcg hg hjk ha hk
      rcases stop_ack r hg hcg hjk ha with h | ⟨t, ht, h⟩
      · exact nv (k + 1) (by omega) (Or.inl h)
      · rw [nack (k + 1) (by omega) t ht] at h; cases h
    have tx : ∀ K, ∃ j, K ≤ j ∧ ∃ g, Carries (.stop id) g ∧ .wire g ∈ r.effects j := by
      refine infinitely_often n ⟨n, le_refl _, _, ⟨er, rfl⟩, hw⟩ ?_
      rintro j hj ⟨g, hcg, hg⟩
      obtain ⟨k, hjk, ha | hl | hcl⟩ := loss j g hg
      · exact (ackOk j g k hcg hg hjk ha (by omega)).elim
      · have hcg' := hcg
        obtain ⟨er', rfl⟩ := hcg'
        obtain ⟨t0, ht0, hst⟩ := step_wire_stop (run_inv r j) (r.step j) hg
        have need : ∀ k', k < k' → StopNeeded id (r.state k') := by
          intro k' hk'
          obtain ⟨t, ht, hev⟩ := run_keeps r ht0 k' (by omega)
          have hsafe := (run_inv r k').2.2.streams id t ht
          have hfs := unknown k' (by omega) t ht
          refine ⟨openAt k' (by omega), t, ht, hev.stopped hst, nack k' (by omega) t ht, Or.inl ?_⟩
          have hne := hsafe.stoppedLive (hev.stopped hst)
          cases hrc : t.receive with
          | receive => rfl
          | disabled => exact absurd hrc hne
          | sizeKnown => have := hsafe.receiveFinal (by simp [hrc]); simp [hfs] at this
          | dataReceived => have := hsafe.receiveFinal (by simp [hrc]); simp [hfs] at this
          | dataRead => have := hsafe.receiveFinal (by simp [hrc]); simp [hfs] at this
          | resetReceived => have := hsafe.receiveFinal (by simp [hrc]); simp [hfs] at this
          | resetRead => have := hsafe.receiveFinal (by simp [hrc]); simp [hfs] at this
        obtain ⟨k'', hk'', g', hcg', hg'⟩ := duties.retransmits.stop k _ id hl hcg need
        exact ⟨k'', by omega, g', hcg', hg'⟩
      · exact absurd (Or.inl hcl) (nv k (by omega))
    obtain ⟨k, hk, hcl | ⟨g, j0, hcg, hj0, hg, ha⟩⟩ := fair (.stop id) (n + 1) tx
    · exact nv k hk (Or.inl hcl)
    · exact ackOk j0 g k hcg hg hj0 ha (by omega)
  obtain ⟨k, hk, t, ht, hack⟩ := acked
  obtain ⟨k', hk', hrecv⟩ := peer k id t ht hack
    (fun k'' hk'' => ⟨openAt k'' (by omega), unknown k'' (by omega)⟩)
  obtain ⟨t', ht', _⟩ := run_keeps r ht k' hk'
  have hstep := r.step k'
  rcases hrecv with ⟨code, size, ha, hsz⟩ | ⟨off, b, ha, hsz⟩
  · rw [ha] at hstep
    exact nv (k' + 1) (by omega) (final_frame_known (run_inv r k') hstep ht'
      (unknown k' (by omega) t' ht') (Or.inl ⟨code, size, rfl, hsz t' ht'⟩))
  · rw [ha] at hstep
    exact nv (k' + 1) (by omega) (final_frame_known (run_inv r k') hstep ht'
      (unknown k' (by omega) t' ht') (Or.inr ⟨off, b, rfl, hsz t' ht'⟩))

/-! ## RFC statements about single transitions -/

/-- RFC 9000 section 3.1: exactly the RFC terminal or absent send halves are stuck. -/
theorem send_stuck_iff_terminal (s : SendState) :
    (¬ ∃ message t, SendStep s message t) ↔ SendTerminal s := by
  constructor
  · intro h
    cases s with
    | disabled => exact Or.inl rfl
    | dataReceived => exact Or.inr (Or.inl rfl)
    | resetReceived => exact Or.inr (Or.inr rfl)
    | ready => exact (h ⟨_, _, SendStep.data (Or.inl rfl)⟩).elim
    | send => exact (h ⟨_, _, SendStep.data (Or.inr rfl)⟩).elim
    | dataSent => exact (h ⟨_, _, SendStep.acknowledge⟩).elim
    | resetSent => exact (h ⟨_, _, SendStep.acknowledgeReset⟩).elim
  · intro terminal
    rcases terminal with rfl | rfl | rfl <;>
      rintro ⟨_, _, step⟩ <;> cases step <;> simp_all

/-- RFC 9000 section 3.2: exactly the RFC terminal or absent receive halves are stuck. -/
theorem receive_stuck_iff_terminal (s : ReceiveState) :
    (¬ ∃ message t, ReceiveStep s message t) ↔ ReceiveTerminal s := by
  constructor
  · intro h
    cases s with
    | disabled => exact Or.inl rfl
    | dataRead => exact Or.inr (Or.inl rfl)
    | resetRead => exact Or.inr (Or.inr rfl)
    | receive => exact (h ⟨_, _, ReceiveStep.data (Or.inl rfl)⟩).elim
    | sizeKnown => exact (h ⟨_, _, ReceiveStep.complete⟩).elim
    | dataReceived => exact (h ⟨_, _, ReceiveStep.read⟩).elim
    | resetReceived => exact (h ⟨_, _, ReceiveStep.readReset⟩).elim
  · intro terminal
    rcases terminal with rfl | rfl | rfl <;>
      rintro ⟨_, _, step⟩ <;> cases step <;> simp_all

/-- RFC 9000 section 3.3: terminal send halves cannot emit any sender frame. -/
theorem terminal_send_forbidden (h : SendTerminal s) :
    ¬ MaySend s (.stream id offset bytes fin) ∧
    ¬ MaySend s (.streamDataBlocked id maximum) ∧
    ¬ MaySend s (.resetStream id error size) := by
  rcases h with h | h | h <;> subst s <;> simp [MaySend]

/-- RFC 9000 section 3.3: after RESET_STREAM no more STREAM or blocked frames. -/
theorem reset_forbids_data :
    ¬ MaySend .resetSent (.stream id offset bytes fin) ∧
    ¬ MaySend .resetSent (.streamDataBlocked id maximum) := by
  simp [MaySend]

/-- RFC 9000 section 3.3: every frame a stream operation emits is permitted in
the state it is emitted from: STREAM, STREAM_DATA_BLOCKED and RESET_STREAM by the
sending part (never from a terminal state, no data after RESET_STREAM),
MAX_STREAM_DATA only in Recv, STOP_SENDING only before RESET_STREAM is received. -/
theorem stream_frames_permitted (h : StreamStep s a e t) (hw : .wire f ∈ e) :
    MaySend s.send f ∧ MayReceiveControl s.receive f := by
  cases h with
  | transmit content emptyOffset permission =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq] at hw
    subst hw; exact ⟨permission, trivial⟩
  | blocked phase =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq] at hw
    subst hw; exact ⟨(sendStep_blocked phase).1, trivial⟩
  | reset live =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw
    · simp only [Effect.wire.injEq] at hw
      subst hw
      simp only [resetFrame, MaySend, MayReceiveControl, and_true]
      rcases live with h | h | h <;> simp [h]
    · simp at hw
  | retransmitReset phase =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq] at hw
    subst hw; simp [resetFrame, MaySend, MayReceiveControl, phase]
  | stop phase =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq] at hw
    subst hw; exact ⟨trivial, phase⟩
  | retransmitStop phase =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq] at hw
    subst hw; exact ⟨trivial, phase⟩
  | advertiseStreamData phase =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.wire.injEq] at hw
    subst hw; exact ⟨trivial, phase⟩
  | grant => simp at hw
  | write => simp at hw
  | finish => simp at hw
  | read => simp at hw
  | deliver => simp at hw
  | endRead => simp at hw
  | readReset => simp at hw
  | discard => simp at hw

/-- RFC 9000 sections 3.2 and 19.10: advertising stream credit requires Recv. -/
theorem advertise_requires_receive (h : StreamStep s (.transmit (.maxStreamData id maximum)) e t) :
    s.receive = .receive := by
  cases h with
  | advertiseStreamData phase => exact phase

/-- RFC 9000 sections 3.2, 3.5, 4.5 and 11: a choice that takes every default:
copy the error code, send RESET_STREAM at once, report final size errors, and
close with PROTOCOL_VIOLATION, which is always applicable (11). -/
def defaultChoice : Choice where
  keepAfterReset := false
  suppressReset := false
  deferReset := false
  resetCode := none
  reportFinalSize := true
  closeCode := .protocolViolation

theorem defaultChoice_valid : defaultChoice.Valid := by
  intro code h; simp [defaultChoice] at h

/-- RFC 9000 sections 3.3 and 19.4 through 19.14: every incoming frame has a
transition in every state, including malformed, delayed and post-close frames. -/
theorem input_total (m : Machine) (f : Frame) :
    ∃ effects next, MachineStep m (.receive f) effects next :=
  ⟨_, _, MachineStep.receive (c := defaultChoice) defaultChoice_valid⟩

/-- RFC 9000 sections 3.1, 3.3 and 13.3: acknowledgement and loss of any frame
have a transition in every state, including after close; the lower layer may
report them for frames released at any time. -/
theorem feedback_total (m : Machine) (f : Frame) :
    (∃ effects next, MachineStep m (.acknowledge f) effects next) ∧
    (∃ effects next, MachineStep m (.lost f) effects next) :=
  ⟨⟨_, _, MachineStep.acknowledge⟩, ⟨_, _, MachineStep.lost⟩⟩

/-- RFC 9000 sections 4.2 and 4.6 ("MUST NOT wait for a STREAM_DATA_BLOCKED or
DATA_BLOCKED frame", "MUST NOT wait to receive this signal"): a received
DATA_BLOCKED or STREAMS_BLOCKED changes nothing, and a received
STREAM_DATA_BLOCKED only creates the streams a STREAM frame for that ID would
create. So no credit duty in `EngineDuties` can depend on a BLOCKED frame. -/
theorem blocked_frames_inert :
    (maximum < bound → receiveFrame c m (.dataBlocked maximum) = .ok (m, [])) ∧
    (maximum ≤ streamBound → receiveFrame c m (.streamsBlocked uni maximum) = .ok (m, [])) ∧
    (receiveFrame c m (.streamDataBlocked id maximum) = .ok (p, ev) →
      p.receiveMaxData = m.receiveMaxData ∧ p.nameLimit = m.nameLimit ∧
      p.peerMaxData = m.peerMaxData ∧
      ∀ j, p.streams j = m.streams j ∨ (m.streams j = none ∧ p.streams j = some (initial m j))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [receiveFrame]; rw [iteFalse (by omega)]
  · simp only [receiveFrame]; rw [iteFalse (by omega)]
  · simp only [receiveFrame] at h
    by_cases hb : maximum ≥ bound
    · rw [iteTrue hb] at h; cases h
    rw [iteFalse hb] at h
    cases hp : prepare m id false with
    | error e => rw [hp] at h; cases h
    | ok v =>
      obtain ⟨p', s, events⟩ := v
      rw [hp] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, _, h1, _, h2, h3, _, _⟩ := prepared_fields hp
      exact ⟨h3, h1, h2, prepared_streams hp⟩

/-- RFC 9000 sections 2.1, 4 and 18.2: the invariants have a live initial witness. -/
theorem consistent : ∃ m : Machine, m.closed = false ∧ Inv m := by
  let p : Parameters := ⟨0, 0, 0, 0, 0, 0⟩
  have hp : p.Valid := ⟨by simp [p, bound], by simp [p, bound], by simp [p, bound],
    by simp [p, bound], by simp [p, streamBound], by simp [p, streamBound]⟩
  exact ⟨init false p p, rfl, init_inv hp hp⟩

/-- RFC 9000 section 18.2: initial stream limits by initiator and direction.
On a locally opened bidirectional stream this endpoint may send up to the peer's
initial_max_stream_data_bidi_remote and receive up to its own bidi_local; on a
peer-opened one the peer's bidi_local and its own bidi_remote; on unidirectional
streams the uni parameter of the receiving side. -/
theorem initial_limits (m : Machine) (id : Nat) :
    (Local m id = true → id % 4 < 2 →
      (initial m id).peerLimit = m.peerParameters.bidiRemote ∧
      (initial m id).receiveLimit = m.localParameters.bidiLocal) ∧
    (Local m id = false → id % 4 < 2 →
      (initial m id).peerLimit = m.peerParameters.bidiLocal ∧
      (initial m id).receiveLimit = m.localParameters.bidiRemote) ∧
    (Local m id = true → id % 4 ≥ 2 → (initial m id).peerLimit = m.peerParameters.uni) ∧
    (Local m id = false → id % 4 ≥ 2 → (initial m id).receiveLimit = m.localParameters.uni) := by
  refine ⟨fun hl hk => ?_, fun hl hk => ?_, fun hl hk => ?_, fun hl hk => ?_⟩ <;>
    simp only [initial, initialSendLimit, initialReceiveLimit, hl] <;>
    split_ifs <;> first | (exfalso; omega) | simp_all

/-- RFC 9000 section 2.1: an encoded name has exactly its type and sequence. -/
theorem name_parts (hk : kind < 4) :
    (4 * n + kind) % 4 = kind ∧ (4 * n + kind) / 4 = n := by omega

/-- RFC 9000 sections 2.1 and 4.6: all permitted stream sequences fit in 62 bits. -/
theorem name_within_bound (sequence : n < streamBound) (kindBound : kind < 4) :
    4 * n + kind < bound := by
  simp only [streamBound, bound] at *
  omega

/-- RFC 9000 section 2.1: different stream sequences or types cannot share an ID. -/
theorem name_injective (left : kind < 4) (right : otherKind < 4)
    (same : 4 * n + kind = 4 * other + otherKind) : n = other ∧ kind = otherKind := by omega

/-- RFC 9000 sections 2.1 and 4.6: cumulative stream counters cannot decrease. -/
theorem open_monotone : m.nextNames kind ≤ (openThrough m id).nextNames kind := by
  simp only [openThrough]; split_ifs <;> omega

/-- RFC 9000 sections 2.1 and 3.2: opening a name creates every missing lower
name of its type. -/
theorem open_covers (lo : m.nextNames (id % 4) ≤ n) (hi : n ≤ id / 4) :
    ((openThrough m id).streams (4 * n + id % 4)).isSome := by
  cases hs : m.streams (4 * n + id % 4) with
  | some s => rw [openThrough_of_some hs]; rfl
  | none =>
    have hp := name_parts (n := n) (Nat.mod_lt id (by omega : 0 < 4))
    simp only [openThrough, hs, hp.1, hp.2]
    simp [lo, hi]

/-- RFC 9000 section 2.1 ("A QUIC endpoint MUST NOT reuse a stream ID within a
connection"): a stream this endpoint opens has an ID no stream had before. -/
theorem open_fresh (hn : Names m) (h : MachineStep m (.open uni) e m')
    (hopened : .deliver (.opened streamId true) ∈ e) : m.streams streamId = none := by
  cases h with
  | «open» live kind credit name =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Effect.deliver.injEq,
      Event.opened.injEq, and_true] at hopened
    subst hopened
    cases hs : m.streams _ with
    | none => rfl
    | some s =>
      have := (hn.keyed _ s hs).2.2
      have hk : ((if m.server = true then 1 else 0) + if uni = true then 2 else 0) < 4 := by
        split_ifs <;> omega
      rw [name, kind, (name_parts hk).1, (name_parts hk).2] at this
      omega
  | blocked => simp at hopened
  | stream _ _ step => cases step

/-- RFC 9000 sections 2.2 and 3.2: a new in-range byte fills its own offset. -/
theorem insert_fills (empty : old (offset + i) = none) (h : bytes[i]? = some b) :
    insertBytes old offset bytes (offset + i) = some b := by
  simpa [insertBytes, empty] using h

/-- RFC 9000 section 3.2: a gap precludes completion, regardless of duplicates. -/
theorem gap_prevents_complete (gap : bytes i = none) (inside : i < size) : ¬ Complete bytes size := by
  intro complete
  obtain ⟨b, hb⟩ := complete i inside
  rw [gap] at hb
  contradiction

/-- RFC 9000 sections 4.1 and 19.10: retransmitting offsets below the high-water
mark does not consume additional stream or connection credit. -/
theorem retransmission_no_credit (s : Stream) (range : endOffset ≤ s.high) :
    max s.high endOffset - s.high = 0 := by omega

/-- RFC 9000 section 4.5: once known, final size is immutable, including FIN duplicates. -/
theorem receive_final_immutable (known : s.finalSize = some size)
    (h : receiveData c s offset bytes fin = .ok t) : t.finalSize = some size := by
  obtain ⟨_, hc, _, rfl⟩ := receiveData_ok h
  simp only [dataStream]
  cases fin with
  | false => exact known
  | true => simp only [↓reduceIte]; rw [(hc.1 size known).2 rfl]

/-- RFC 9000 section 3.2: in Recv or Size Known, reception enters Data Recvd
exactly on complete coverage of the known final size, including a FIN that
fills the last gap. -/
theorem receive_completion_exact (active : s.receive = .receive ∨ s.receive = .sizeKnown)
    (h : receiveData c s offset bytes fin = .ok t) (known : t.finalSize = some size) :
    t.receive = .dataReceived ↔ Complete t.receiveBytes size := by
  obtain ⟨_, _, _, rfl⟩ := receiveData_ok h
  have hkeep : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
      (s.receive = .resetReceived ∧ c.keepAfterReset = true) := by
    rcases active with h' | h' <;> simp [h']
  simp only [dataStream] at known ⊢
  rw [iteTrue hkeep]
  simp only [dataPhase, iteTrue active, known]
  split_ifs <;> simp_all

/-- RFC 9000 section 4.5: a late reset cannot revise a previously known final size. -/
theorem reset_final_immutable (known : s.finalSize = some size)
    (h : receiveReset c s error finalSize = .ok t) : t.finalSize = some size := by
  obtain ⟨_, _, hc, _, rfl⟩ := receiveReset_ok h
  simp only [resetStream, Option.some.injEq]
  exact ((hc.1 size known).2 rfl)

/-- RFC 9000 sections 4.1 and 19.9: accepted aggregate data fits connection credit. -/
theorem commit_within_connection (h : commit p id ev r = .ok (next, ev')) :
    received next ≤ p.receiveMaxData := by
  obtain ⟨_, _, hc, rfl, _⟩ := commit_ok h
  exact hc

/-- RFC 9000 section 4.1: a smaller MAX value cannot reduce usable credit. -/
theorem lower_limit_ignored {maximum limit : Nat} (smaller : maximum ≤ limit) :
    max limit maximum = limit := by omega

/-- RFC 9000 sections 4.1 and 19.9: valid MAX_DATA only increases the peer window. -/
theorem max_data_monotone (h : receiveFrame c m (.maxData maximum) = .ok (next, effects)) :
    m.peerMaxData ≤ next.peerMaxData := by
  simp only [receiveFrame] at h
  split at h
  · contradiction
  · cases h; exact Nat.le_max_left _ _

theorem prepare_error (h : prepare m id sending = .error e) : IdError m id sending e := by
  unfold prepare at h
  by_cases h1 : id ≥ bound
  · rw [iteTrue h1] at h; cases h; exact Or.inl ⟨rfl, h1⟩
  rw [iteFalse h1] at h
  by_cases h2 : id % 4 ≥ 2 ∧ Local m id ≠ sending
  · rw [iteTrue h2] at h; cases h; exact Or.inr (Or.inl ⟨rfl, by omega, Or.inl h2⟩)
  rw [iteFalse h2] at h
  cases hs : m.streams id with
  | some s' => rw [hs] at h; cases h
  | none =>
    rw [hs] at h
    dsimp only at h
    by_cases h3 : Local m id = true
    · rw [iteTrue h3] at h; cases h; exact Or.inr (Or.inl ⟨rfl, by omega, Or.inr ⟨hs, h3⟩⟩)
    rw [iteFalse h3] at h
    by_cases h4 : id / 4 ≥ m.nameLimit (id % 4)
    · rw [iteTrue h4] at h; cases h
      exact Or.inr (Or.inr ⟨rfl, by omega, hs, by simpa using h3, h4⟩)
    · rw [iteFalse h4] at h; cases h

theorem prepare_direction (h : prepare m id sending = .ok (p, s, ev)) :
    ¬ (id % 4 ≥ 2 ∧ Local m id ≠ sending) := by
  intro h2
  unfold prepare at h
  rw [iteFalse (by have := (prepare_ok h).1; omega), iteTrue h2] at h
  cases h

theorem prepare_target (h : prepare m id sending = .ok (p, s, ev)) : s = target m id := by
  obtain ⟨_, ⟨hs, _, _⟩ | ⟨hs, _, _, _, rfl, _⟩⟩ := prepare_ok h
  · simp [target, hs]
  · simp [target, hs]

theorem received_replace_high (h : t.high = t'.high) :
    received (replace m id t) = received (replace m id t') := by
  unfold received
  apply total_congr
  intro x
  by_cases hx : x = id
  · subst hx; simp [replace_self, h]
  · rw [replace_other hx, replace_other hx]

theorem prepare_received (h : prepare m id sending = .ok (p, s, ev)) :
    received (replace p id t) = received (replace m id t) := by
  obtain ⟨_, ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩⟩ := prepare_ok h
  · rfl
  · unfold received
    apply total_congr
    intro x
    by_cases hx : x = id
    · subst hx; simp [replace_self]
    · rw [replace_other hx, replace_other hx]
      rcases openThrough_streams (m := m) (id := id) x with h1 | ⟨h1, h2⟩
      · rw [h1]
      · rw [h1, h2]; rfl

theorem commit_error_cases (h : commit p id ev r = .error er) :
    r = .error er ∨ ∃ t, r = .ok t ∧ ¬ received (replace p id t) ≤ p.receiveMaxData ∧
      er = .flowControl := by
  cases r with
  | error e => cases h; exact Or.inl rfl
  | ok t =>
    simp only [commit] at h
    split_ifs at h with hc
    cases h; exact Or.inr ⟨t, rfl, hc, rfl⟩

/-- RFC 9000 sections 4.1, 4.5, 4.6, 11 and 19: every error `receiveFrame`
finds is an error condition the frame meets. -/
theorem receiveFrame_error_violation (h : receiveFrame c m f = .error e) : Violation m f e := by
  cases f with
  | stream id offset bytes fin =>
    simp only [receiveFrame] at h
    cases hp : prepare m id false with
    | error e' => rw [hp] at h; cases h; exact Or.inl (prepare_error hp)
    | ok v =>
      obtain ⟨p, s, events⟩ := v
      rw [hp] at h
      have hb := (prepare_ok hp).1
      have hdir : ¬ (id % 4 ≥ 2 ∧ Local m id = true) := by
        have := prepare_direction hp; simpa using this
      have ht := prepare_target hp
      rcases commit_error_cases h with hr | ⟨t, hr, hc, rfl⟩
      · unfold receiveData at hr
        by_cases h1 : offset + bytes.length ≥ bound
        · rw [iteTrue h1] at hr; cases hr; exact Or.inr (Or.inr ⟨Or.inl rfl, h1⟩)
        rw [iteFalse h1] at hr
        by_cases h2 : ConsistentSize s (offset + bytes.length) fin
        · rw [iteFalse (not_not.mpr h2)] at hr
          by_cases h3 : offset + bytes.length > s.receiveLimit
          · rw [iteTrue h3] at hr; cases hr
            exact Or.inr (Or.inl ⟨by omega, hdir, Or.inr ⟨rfl, Or.inl (by rw [← ht]; exact h3)⟩⟩)
          · rw [iteFalse h3] at hr; cases hr
        · rw [iteTrue h2] at hr; cases hr
          exact Or.inr (Or.inl ⟨by omega, hdir, Or.inl ⟨rfl, by rw [← ht]; exact h2⟩⟩)
      · obtain ⟨_, _, _, rfl⟩ := receiveData_ok hr
        have hm := (prepared_fields hp).2.2.2.2.2.2.1
        refine Or.inr (Or.inl ⟨by omega, hdir, Or.inr ⟨rfl, Or.inr ?_⟩⟩)
        have h1 : received (replace m id { s with high := max s.high (offset + bytes.length) }) =
            received (replace p id (dataStream c s offset bytes fin)) := by
          rw [prepare_received hp]; exact received_replace_high (by simp [dataStream])
        rw [← ht, h1, ← hm]
        omega
  | resetStream id error size =>
    simp only [receiveFrame] at h
    cases hp : prepare m id false with
    | error e' => rw [hp] at h; cases h; exact Or.inl (prepare_error hp)
    | ok v =>
      obtain ⟨p, s, events⟩ := v
      rw [hp] at h
      have hb := (prepare_ok hp).1
      have hdir : ¬ (id % 4 ≥ 2 ∧ Local m id = true) := by
        have := prepare_direction hp; simpa using this
      have ht := prepare_target hp
      rcases commit_error_cases h with hr | ⟨t, hr, hc, rfl⟩
      · unfold receiveReset at hr
        by_cases h1 : size ≥ bound ∨ error ≥ bound
        · rw [iteTrue h1] at hr; cases hr; exact Or.inr (Or.inr ⟨rfl, h1⟩)
        rw [iteFalse h1] at hr
        by_cases h2 : ConsistentSize s size true
        · rw [iteFalse (not_not.mpr h2)] at hr
          by_cases h3 : size > s.receiveLimit
          · rw [iteTrue h3] at hr; cases hr
            exact Or.inr (Or.inl ⟨by omega, hdir, Or.inr ⟨rfl, Or.inl (by rw [← ht]; exact h3)⟩⟩)
          · rw [iteFalse h3] at hr; cases hr
        · rw [iteTrue h2] at hr; cases hr
          exact Or.inr (Or.inl ⟨by omega, hdir, Or.inl ⟨rfl, by rw [← ht]; exact h2⟩⟩)
      · obtain ⟨_, _, hcons, _, rfl⟩ := receiveReset_ok hr
        have hm := (prepared_fields hp).2.2.2.2.2.2.1
        have hhigh := hcons.2 rfl
        refine Or.inr (Or.inl ⟨by omega, hdir, Or.inr ⟨rfl, Or.inr ?_⟩⟩)
        have h1 : received (replace m id { s with high := max s.high size }) =
            received (replace p id (resetStream c s error size)) := by
          rw [prepare_received hp]
          exact received_replace_high (by simp only [resetStream]; omega)
        rw [← ht, h1, ← hm]
        omega
  | stopSending id error =>
    simp only [receiveFrame] at h
    by_cases he : error ≥ bound
    · rw [iteTrue he] at h; cases h; exact Or.inr ⟨rfl, he⟩
    rw [iteFalse he] at h
    cases hp : prepare m id true with
    | error e' => rw [hp] at h; cases h; exact Or.inl (prepare_error hp)
    | ok v =>
      obtain ⟨p, s, events⟩ := v
      rw [hp] at h
      dsimp only at h
      split_ifs at h
  | maxStreamData id maximum =>
    simp only [receiveFrame] at h
    by_cases he : maximum ≥ bound
    · rw [iteTrue he] at h; cases h; exact Or.inr ⟨rfl, he⟩
    rw [iteFalse he] at h
    cases hp : prepare m id true with
    | error e' => rw [hp] at h; cases h; exact Or.inl (prepare_error hp)
    | ok v => obtain ⟨p, s, events⟩ := v; rw [hp] at h; cases h
  | streamDataBlocked id maximum =>
    simp only [receiveFrame] at h
    by_cases he : maximum ≥ bound
    · rw [iteTrue he] at h; cases h; exact Or.inr ⟨rfl, he⟩
    rw [iteFalse he] at h
    cases hp : prepare m id false with
    | error e' => rw [hp] at h; cases h; exact Or.inl (prepare_error hp)
    | ok v => obtain ⟨p, s, events⟩ := v; rw [hp] at h; cases h
  | maxData maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    cases h; exact ⟨rfl, he⟩
  | maxStreams uni maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    cases h; exact ⟨rfl, he⟩
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    cases h; exact ⟨rfl, he⟩
  | streamsBlocked uni maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    cases h; exact ⟨Or.inl rfl, he⟩
  | close app error =>
    simp only [receiveFrame] at h
    split_ifs at h with he
    cases h; exact ⟨rfl, he⟩

theorem outcome_no_error_close (ho : Outcome c m m' ev) :
    .deliver (.connectionClosed (some x)) ∉ ev := by
  intro hg
  cases ho with
  | same => simp at hg
  | created prep => obtain ⟨_, h⟩ := prepare_events prep hg; cases h
  | data prep => obtain ⟨_, h⟩ := prepare_events prep hg; cases h
  | reset prep => obtain ⟨_, h⟩ := prepare_events prep hg; cases h
  | limit prep => obtain ⟨_, h⟩ := prepare_events prep hg; cases h
  | request prep => obtain ⟨_, h⟩ := prepare_events prep hg; cases h
  | stop prep =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg | hg
    · obtain ⟨_, h⟩ := prepare_events prep hg; cases h
    · cases hg
    · cases hg
  | maxData => simp at hg
  | maxStreams => simp at hg
  | close => simp at hg

/-- RFC 9000 section 11 ("an endpoint MAY use any applicable error code when it
detects an error condition; a generic error code ... can always be used"): a
connection closed on a received frame reports an error code applicable to
that frame. -/
theorem input_close_applicable (hc : c.Valid)
    (hx : .deliver (.connectionClosed (some x)) ∈ (input c m f).2) : Applicable m f x := by
  unfold input at hx
  split_ifs at hx with hcl
  · simp at hx
  cases hr : receiveFrame c m f with
  | ok v =>
    obtain ⟨m', ev⟩ := v
    rw [hr] at hx
    exact absurd hx (outcome_no_error_close (receiveFrame_outcome hc hr))
  | error e =>
    rw [hr] at hx
    dsimp only at hx
    split_ifs at hx with hdrop
    · simp at hx
    · simp only [closeWith, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · cases hx
      · cases hx
        unfold closeCodeFor
        split_ifs with happ
        · exact happ
        · exact Or.inl (receiveFrame_error_violation hr)

/-- RFC 9000 sections 4.1, 4.6, 11 and 19.19: a reported error closes a live
connection and tells the application, with an applicable code. -/
theorem error_closes (live : m.closed = false) (hc : c.Valid) (h : receiveFrame c m f = .error e)
    (reported : e ≠ .finalSize ∨ c.reportFinalSize = true) :
    (input c m f).1.closed = true ∧
      ∃ x, Applicable m f x ∧ .deliver (.connectionClosed (some x)) ∈ (input c m f).2 := by
  have hne : ¬ (e = .finalSize ∧ c.reportFinalSize = false ∧
      ∀ e', Violation m f e' → e' = .finalSize) := by
    rintro ⟨h1, h2, _⟩
    rcases reported with h3 | h3
    · exact h3 h1
    · rw [h2] at h3; cases h3
  have hin : input c m f = closeWith m (closeCodeFor c m f e) := by
    simp only [input, live, h, Bool.false_eq_true, ↓reduceIte]
    rw [iteFalse hne]
  have hmem : .deliver (.connectionClosed (some (closeCodeFor c m f e))) ∈ (input c m f).2 := by
    rw [hin]; simp [closeWith]
  exact ⟨by rw [hin]; rfl, _, input_close_applicable hc hmem, hmem⟩

/-- RFC 9000 sections 4.1 ("A receiver MUST close the connection with an error
of type FLOW_CONTROL_ERROR if the sender violates the advertised connection or
stream data limits"), 4.5 and 4.6: a frame that meets any error condition
other than a final-size error closes the connection, whatever the receiver
chooses; only a frame whose sole error is its final size may be dropped. -/
theorem must_errors_close (live : m.closed = false) (h : receiveFrame c m f = .error e)
    (hv : Violation m f e') (hne : e' ≠ .finalSize) : (input c m f).1.closed = true := by
  have hnd : ¬ (e = .finalSize ∧ c.reportFinalSize = false ∧
      ∀ e', Violation m f e' → e' = .finalSize) := fun ⟨_, _, hall⟩ => hne (hall e' hv)
  simp only [input, live, h, Bool.false_eq_true, ↓reduceIte]
  rw [iteFalse hnd]
  rfl

/-- RFC 9000 section 19.19: closed connections cannot emit new stream frames. -/
theorem closed_input_absorbing (closed : m.closed = true) :
    (input c m f).1 = m ∧ (input c m f).2 = [] := by simp [input, closed]

/-- RFC 9000 section 2.2: delivery advances exactly through the contiguous
application-visible prefix, with no gaps and without duplicating consumed bytes. -/
theorem deliver_ordered (h : StreamStep s (.deliver streamId bytes) effects t) :
    t.read = s.read + bytes.length ∧ bytes.length ≤ s.readCredit ∧
    (∀ i b, bytes[i]? = some b → s.receiveBytes (s.read + i) = some b) := by
  cases h with
  | deliver _ _ credit _ content _ => exact ⟨rfl, credit, content⟩

/-- RFC 9000 section 3.2: an end notification requires consumption up to final size. -/
theorem end_requires_consumption (h : StreamStep s (.endRead streamId) effects t) :
    s.receive = .dataReceived ∧ s.finalSize = some s.read ∧ t.receive = .dataRead := by
  cases h with
  | endRead phase complete => exact ⟨phase, complete, rfl⟩

/-- RFC 9000 sections 4.4 and 3.5: resetting transmission preserves the receiving
half and both of its flow-control and consumption positions. -/
theorem reset_preserves_receive :
    (resetSend s error).receive = s.receive ∧
    (resetSend s error).high = s.high ∧
    (resetSend s error).receiveLimit = s.receiveLimit ∧
    (resetSend s error).read = s.read := ⟨rfl, rfl, rfl, rfl⟩

/-- RFC 9000 section 4.5: a reset after sending FIN uses the same wire final size. -/
theorem reset_preserves_sent_final (phase : s.send = .dataSent) (known : s.sendFinal = some size) :
    (resetSend s error).sendFinal = some size := by simp [resetSend, phase, known]

/-- RFC 9000 sections 4.1 and 4.5 ("The final size is the amount of flow control
credit that is consumed by a stream"): after RESET_STREAM the stream holds
exactly the final size its RESET_STREAM carries; bytes written but never sent
no longer count against connection credit. -/
theorem reset_releases_credit :
    resetFrame (resetSend s error) = .resetStream s.id error (charge (resetSend s error)) := by
  simp [resetFrame, charge, resetSend, SendReset]

/-- RFC 9000 section 2.2: local operations only append to the byte history;
all retransmissions are checked against that persistent history by Content. -/
theorem send_history_preserved (h : StreamStep s a effects t) :
    ∃ tail, t.sendBytes = s.sendBytes ++ tail := by
  cases h <;> first
    | exact ⟨_, rfl⟩
    | exact ⟨[], by simp_all [resetSend]⟩

/-- RFC 9000 sections 2.2 and 4.1: connection send credit gates every STREAM output. -/
theorem transmit_within_connection
    (h : MachineStep m (.transmit (.stream streamId offset bytes fin)) effects next) :
    emitted next ≤ m.peerMaxData ∧ claimed next ≤ m.peerMaxData := by
  cases h with
  | stream _ _ _ credit reserved => exact ⟨credit, reserved⟩

/-- RFC 9000 section 3.1: emitting FIN cannot strand data that was never sent. -/
theorem fin_sends_all (h : StreamStep s (.transmit (.stream id offset bytes true)) effects t) :
    ∀ i, i < s.sendBytes.length → t.sent i := by
  cases h with
  | transmit _ emptyOffset _ _ _ _ finished _ _ => exact finished rfl

/-- RFC 9000 section 3.5 ("An endpoint that receives a STOP_SENDING frame MUST send
a RESET_STREAM frame if the stream is in the Ready or Send state"): with any
receiver choice, STOP_SENDING in Ready or Send produces RESET_STREAM. -/
theorem stop_requires_reset (code : error < bound)
    (prepared : prepare m id true = .ok (p, s, ev))
    (live : s.send = .ready ∨ s.send = .send) :
    ∃ next effects, receiveFrame c m (.stopSending id error) = .ok (next, effects) ∧
      ∃ code', .wire (resetFrame (resetSend s code')) ∈ effects := by
  have hl : s.send = .ready ∨ s.send = .send ∨ (s.send = .dataSent ∧ c.deferReset = false) := by
    rcases live with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  simp only [receiveFrame]
  rw [iteFalse (by omega), prepared]
  dsimp only
  rw [iteTrue hl]
  exact ⟨_, _, rfl, c.resetCode.getD error, by simp⟩

end

end QuicStreamSpec
