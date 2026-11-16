import Std.Tactic

namespace Http2Spec

/- RFC 9113 sections 4.3 and 6.5. This specification starts after frame
   decoding and field compression, as does Http2. It covers SETTINGS and
   their acknowledgment (6.5), PING (6.7) and GOAWAY (6.8).
   HEADERS denotes a complete, validated field block; the decoder says only
   whether it is an informational (1xx) head and its status (8.1).
   It assembles field blocks from CONTINUATION frames (4.3, 6.10).
   PRIORITY signals are checked and otherwise ignored (5.3.2).
   Our outstanding PINGs and unacknowledged SETTINGS are bounded (10.5).
   Left out here: frame syntax and sizes and field decoding (the frame
   decoder and HPACK in protocols), the connection preface and TLS.
   DATA carries content length and total padding length, including its length
   octet. No HTTP/2 frame acknowledges individual bytes (sections 5.2 and 6.9).
   Refused is the engine's pending refusal bookkeeping, not an eighth RFC state.
   Outputs describe observable obligations, independently of polling order. -/

/- RFC 9113 section 5.1, Figure 2, and section 7 (REFUSED_STREAM). -/
inductive State where
  | idle | reservedLocal | reservedRemote | opened
  | halfClosedLocal | halfClosedRemote | closed | refused
  deriving DecidableEq, Repr

/- RFC 9113 sections 2.2 and 5.1. Directions are relative to this endpoint. -/
inductive Direction where
  | send | receive
  deriving DecidableEq, Repr

/- RFC 9113 section 2.2. -/
inductive Role where
  | client | server
  deriving DecidableEq, Repr

/- RFC 9113 section 7. Only errors used by the typed engine are classified;
   unknown wire error codes retain their value and have no special behavior. -/
inductive ErrorCode where
  | noError | protocolError | flowControlError | streamClosed | frameSizeError
  | refusedStream | cancel | other (code : Nat)
  deriving DecidableEq, Repr

/- RFC 9113 section 6.5.2. One SETTINGS entry with its value as sent.
   Unknown identifiers are carried and ignored. -/
inductive Setting where
  | headerTableSize (v : Nat) | enablePush (v : Nat) | maxConcurrentStreams (v : Nat)
  | initialWindowSize (v : Nat) | maxFrameSize (v : Nat) | maxHeaderListSize (v : Nat)
  | unknown (id v : Nat)
  deriving DecidableEq, Repr

/- RFC 9113 section 6.5.2. The values one endpoint has set; the defaults
   are the initial values. None is the initial unlimited value. -/
structure Settings where
  headerTableSize : Nat := 4096
  enablePush : Bool := true
  maxConcurrentStreams : Option Nat := none
  initialWindowSize : Nat := 65535
  maxFrameSize : Nat := 16384
  maxHeaderListSize : Option Nat := none
  deriving DecidableEq, Repr

/- RFC 9113 sections 4.3, 6.10 and 8.1. How a HEADERS or CONTINUATION
   frame ends a field block: END_HEADERS clear (more), set (done), or set on a
   block that decodes to an informational (1xx) response head with a status. -/
inductive Fields where
  | more | done | informational (status : Nat)
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.3, 6.1 through 6.4, 6.6, 6.9 and 6.10. headers and
   pushPromise are complete field blocks, as processed and as sent.
   headersFrame is a received HEADERS frame with its priority dependency, if
   any; pushPromiseMore is PUSH_PROMISE without END_HEADERS. CONTINUATION
   frames complete a block. PRIORITY carries its dependency; weight and
   exclusivity are ignored (section 5.3.2). -/
inductive Message where
  | headers (endStream : Bool)
  | headersFrame (endStream : Bool) (depends : Option Nat) (fields : Fields)
  | pushPromiseMore (promised : Nat)
  | continuation (fields : Fields)
  | data (bytes padding : Nat) (endStream : Bool)
  | pushPromise (promised : Nat)
  | reset (error : ErrorCode)
  | priority (depends : Nat)
  | windowUpdate (more : Nat)
  | goaway (lastStream : Nat) (error : ErrorCode)
  | ping (data : Nat) | pingAck (data : Nat)
  | settings (entries : List Setting) | settingsAck
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.4, 6.1, 6.6 and 8.1. Lengths describe delivered content;
   padding is never delivered. These names follow the engine's Event enum. -/
inductive Event where
  | request (stream : Nat) | opened (stream : Nat)
  | promised (stream parent : Nat) | response (stream : Nat)
  | informational (stream status : Nat)
  | data (stream bytes : Nat) | endStream (stream : Nat)
  | reset (stream : Nat) (error : ErrorCode) | closed (stream : Nat)
  | goaway (lastStream : Nat) (error : ErrorCode)
  | pingAck (data : Nat)
  | settings (localSettings peerSettings : Settings)
  | error (error : ErrorCode)
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.4.1 and 6.8. Transport closure is an obligation of
   the driver after an error GOAWAY, whose last identifier is mandatory. -/
inductive Wire where
  | frame (stream : Nat) (message : Message)
  | goaway (lastStream : Nat) (error : ErrorCode)
  | closeTransport
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.1 and 5.4.2. Compression processing remains required
   even when a closed stream's field block is discarded. -/
structure Output where
  wire : List Wire := []
  events : List Event := []
  processFields : Bool := false
  deriving DecidableEq, Repr

/- RFC 9113 section 5.1. A refused stream is already RFC-closed. -/
def RfcState : State → State
  | .refused => .closed
  | s => s

/- RFC 9113 section 5.1.2. Reserved streams do not count toward concurrency. -/
def Active (s : State) : Bool :=
  s == .opened || s == .halfClosedLocal || s == .halfClosedRemote

/- RFC 9113 section 5.1. END_STREAM is processed after HEADERS opens a stream. -/
def Finish (s : State) (d : Direction) (flag : Bool) : State :=
  if flag then
    match s, d with
    | .opened, .send => .halfClosedLocal
    | .opened, .receive => .halfClosedRemote
    | .halfClosedLocal, .receive | .halfClosedRemote, .send => .closed
    | _, _ => s
  else s

/- RFC 9113 sections 5.1 and 5.4. Illegal sends are blocked locally, while
   illegal receives cause a stream or connection error with the required scope. -/
inductive Outcome where
  | accept (state : State)
  | blocked
  | streamError (error : ErrorCode)
  | connectionError (error : ErrorCode)
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.1, 5.4 and 6.6. PUSH_PROMISE has a connection error
   for an invalid parent state, including half-closed (remote) on receipt. -/
def Forbidden (s : State) (d : Direction) (promise : Bool := false) : Outcome :=
  match d with
  | .send => .blocked
  | .receive =>
    if promise then .connectionError .protocolError
    else if s == .halfClosedRemote then .streamError .streamClosed
    else .connectionError .protocolError

/- RFC 9113 sections 5.1, 6.3, 6.4 and 6.6. This covers every state and
   typed frame in both directions. Closed receives use the RFC's permitted
   minimal-processing policy for all closed streams, not a timer heuristic.
   Reservation of the promised stream is checked separately by FrameError. -/
def Transition (state : State) (d : Direction) (m : Message) : Outcome :=
  let s := RfcState state
  match m with
  | .priority _ => .accept s
  | .reset _ =>
    if s == .idle then Forbidden s d
    else if s == .closed && d == .send then .blocked
    else .accept .closed
  | .windowUpdate _ =>
    if s == .idle || (s == .reservedLocal && d == .send) ||
        (s == .reservedRemote && d == .receive) then Forbidden s d
    else if s == .closed && d == .send then .blocked
    else .accept s
  | .headers flag =>
    match s, d with
    | .idle, _ => .accept (Finish .opened d flag)
    | .reservedLocal, .send => .accept (Finish .halfClosedRemote d flag)
    | .reservedRemote, .receive => .accept (Finish .halfClosedLocal d flag)
    | .opened, _ | .halfClosedLocal, .receive | .halfClosedRemote, .send =>
      .accept (Finish s d flag)
    | .closed, .receive => .accept .closed
    | _, _ => Forbidden s d
  | .data _ _ flag =>
    match s, d with
    | .opened, _ | .halfClosedLocal, .receive | .halfClosedRemote, .send =>
      .accept (Finish s d flag)
    | .closed, .receive => .accept .closed
    | _, _ => Forbidden s d
  | .pushPromise _ =>
    match s, d with
    | .opened, _ | .halfClosedLocal, .receive | .halfClosedRemote, .send => .accept s
    | .closed, .receive => .accept .closed
    | _, _ => Forbidden s d true
  | .goaway _ _ | .ping _ | .pingAck _ | .settings _ | .settingsAck
  | .headersFrame _ _ _ | .pushPromiseMore _ | .continuation _ => Forbidden s d true

/- RFC 9113 sections 5.1.1 and 6.9. The identifier and window share this bound. -/
def MaxWindow : Nat := 2 ^ 31 - 1

/- RFC 9113 sections 5.2.1 and 6.9.2. -/
def InitialWindow : Nat := 65535

/- RFC 9113 section 10.5. The engine's bounds: PINGs of ours outstanding,
   and SETTINGS of ours waiting for an ACK. -/
def PingLimit : Nat := 8
def SettingsLimit : Nat := 4

/- RFC 9113 sections 6.7 and 10.5. The newest PingLimit outstanding PINGs;
   an older one is forgotten, and its late ACK matches nothing. -/
def Recent (pings : List Nat) : List Nat := pings.drop (pings.length - PingLimit)

/- RFC 9113 section 5.1.1. Zero is reserved for connection control. -/
def ValidId (id : Nat) : Prop := 0 < id ∧ id ≤ MaxWindow

/- RFC 9113 section 8.1. Initial HEADERS here means request or final
   response HEADERS; informational heads leave the phase initial. -/
inductive Phase where
  | initial | body | ended
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.1, 5.2 and 8.1. Counters identify content positions,
   not wire sequence numbers. Reset preserves counters for run specifications. -/
structure Stream where
  state : State := .idle
  sendWindow : Int := InitialWindow
  recvWindow : Int := InitialWindow
  sendPhase : Phase := .initial
  recvPhase : Phase := .initial
  received : Nat := 0
  delivered : Nat := 0
  requested : Bool := false
  responded : Bool := false
  failed : Bool := false
  endDelivered : Bool := false
  closedDelivered : Bool := false
  deriving DecidableEq, Repr

/- RFC 9113 sections 4.3 and 6.10. A received field block waiting for
   CONTINUATION frames: its stream, what the whole block amounts to, and the
   HEADERS priority dependency, checked once the block is whole. -/
inductive Block where
  | headers (stream : Nat) (endStream : Bool) (depends : Option Nat)
  | promise (stream : Nat) (promised : Nat)
  deriving DecidableEq, Repr

def Block.stream : Block → Nat
  | .headers id _ _ | .promise id _ => id

def Block.complete : Block → Message
  | .headers _ e _ => .headers e
  | .promise _ p => .pushPromise p

/- RFC 9113 section 5.3.1. "A stream cannot depend on itself." -/
def Block.selfDependent : Block → Bool
  | .headers id _ dep => dep == some id && id != 0
  | .promise _ _ => false

/- RFC 9113 sections 5.1.1, 5.1.2, 6.5.2 and 6.9.2. None means the initial
   unlimited concurrent-stream setting; zero is an ordinary finite limit. -/
structure Connection where
  role : Role
  streams : Nat → Stream := fun _ => {}
  localHigh : Nat := 0
  remoteHigh : Nat := 0
  peerSettings : Settings := {}
  localSettings : Settings := {}
  unacked : List Settings := []
  waiting : Option Settings := none
  sendWindow : Int := InitialWindow
  recvWindow : Int := InitialWindow
  failure : Option ErrorCode := none
  goawaySent : Option Nat := none
  goawayReceived : Option Nat := none
  transportClosed : Bool := false
  pings : List Nat := []
  block : Option Block := none

/- RFC 9113 section 5.1.1. -/
def Local (c : Connection) (id : Nat) : Bool :=
  match c.role with | .client => id % 2 == 1 | .server => id % 2 == 0

/- RFC 9113 section 5.1.1. Skipped idle identifiers are implicitly closed. -/
def Lookup (c : Connection) (id : Nat) : Stream :=
  let s := c.streams id
  let high := if Local c id then c.localHigh else c.remoteHigh
  if s.state == .idle && id ≤ high then { s with state := .closed } else s

/- RFC 9113 section 5.1.1. An update changes exactly one explicit stream. -/
def Put (c : Connection) (id : Nat) (s : Stream) : Connection :=
  { c with streams := fun other => if other = id then s else c.streams other }

/- RFC 9113 section 5.1.1. Opening and reserving both advance the high-water mark. -/
def Establish (c : Connection) (id : Nat) (s : Stream) : Connection :=
  let c' := Put c id s
  if Local c id then { c' with localHigh := max c.localHigh id }
  else { c' with remoteHigh := max c.remoteHigh id }

/- RFC 9113 section 5.1.2. Count active streams independently for each initiator. -/
def ActiveCount (c : Connection) (localSide : Bool) : Nat :=
  ((List.range ((if localSide then c.localHigh else c.remoteHigh) + 1)).filter
    fun id => id != 0 && Local c id == localSide && Active (Lookup c id).state).length

/- RFC 9113 sections 5.1.2 and 6.5.2. A reduced limit does not invalidate
   existing streams, but forbids another opening while at or over the limit. -/
def Room (count : Nat) (limit : Option Nat) : Bool :=
  match limit with | none => true | some n => count < n

/- RFC 9113 section 5.1.1. There is no reuse and no wrap at exhaustion. -/
def Fresh (c : Connection) (d : Direction) (id : Nat) : Bool :=
  0 < id && id ≤ MaxWindow &&
    (match d with
    | .send => Local c id && c.localHigh < id
    | .receive => !Local c id && c.remoteHigh < id)

/- RFC 9113 sections 5.2.1, 6.1 and 6.9.1. The full DATA payload consumes
   both windows. A zero-length END_STREAM is allowed even with negative credit. -/
def DataAllowed (stream connection : Int) (bytes padding : Nat) (last : Bool) : Bool :=
  let size := bytes + padding
  (size == 0 && last) ||
    (0 ≤ stream && 0 ≤ connection && (size : Int) ≤ stream && (size : Int) ≤ connection)

/- RFC 9113 sections 6.1 and 6.9.1. Frame headers consume no flow credit. -/
def ReceiveDebit (before after : Int) (bytes padding : Nat) : Prop :=
  after = before - (bytes + padding : Nat)

/- RFC 9113 sections 6.9 and 6.9.1. A zero increment is PROTOCOL_ERROR;
   overflowing the upper bound is FLOW_CONTROL_ERROR. Negative windows are valid. -/
def WindowError (before : Int) (more : Nat) : Option ErrorCode :=
  if more = 0 || more > MaxWindow then some .protocolError
  else if before + (more : Int) > (MaxWindow : Int) then some .flowControlError
  else none

/- RFC 9113 sections 6.9 and 6.9.1. -/
def WindowIncrease (before after : Int) (more : Nat) : Prop :=
  0 < more ∧ more ≤ MaxWindow ∧ after = before + more ∧ after ≤ (MaxWindow : Int)

/- RFC 9113 section 6.9.2. A SETTINGS delta applies to every maintained
   stream window. There is deliberately no lower-bound clamp. -/
def InitialWindowChange (before after : Int) (old new : Nat) : Prop :=
  new ≤ MaxWindow ∧ after = before + (new : Int) - old ∧ after ≤ (MaxWindow : Int)

/- RFC 9113 sections 5.2 and 6.9.1. Writable reservations must fit the
   stream buffer, its unconsumed window and the unreserved connection credit.
   The bounded buffer capacity is the engine's resource policy, not an RFC size. -/
def Grant (queued outstanding more capacity : Nat) (window connection : Int) : Prop :=
  queued + outstanding + more ≤ capacity ∧
    ((queued + outstanding + more : Nat) : Int) ≤ window ∧ (more : Int) ≤ connection

/- RFC 9113 section 8.1. Initial headers precede DATA; additional headers
   are trailers and must terminate the message. Field validation is upstream. -/
def SequenceAllowed (phase : Phase) (m : Message) : Bool :=
  match m with
  | .headers last => phase == .initial || (phase == .body && last)
  | .data _ _ _ => phase == .body
  | _ => true

/- RFC 9113 section 8.1. -/
def NextPhase (phase : Phase) (m : Message) : Phase :=
  match m with
  | .headers last | .data _ _ last => if last then .ended else .body
  | .reset _ => .ended
  | _ => phase

/- RFC 9113 sections 5.4 and 7. -/
inductive Fault where
  | blocked | stream (error : ErrorCode) | connection (error : ErrorCode)
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.4 and 6.9. An illegal local command emits no frame. -/
def Scope (d : Direction) (connection : Bool) (error : ErrorCode) : Fault :=
  if d == .send then .blocked
  else if connection then .connection error else .stream error

/- RFC 9113 sections 4.2, 5.1, 5.1.1, 5.1.2, 6.1, 6.4, 6.6, 6.9 and 8.1.
   Priority is universally permitted but still requires a nonzero stream ID.
   PUSH_PROMISE needs push enabled by its receiver (6.5.2).
   Closed frames bypass message sequencing, never connection DATA accounting.
   Outbound DATA fits the peer's MAX_FRAME_SIZE (4.2); inbound frame sizes
   are checked by the frame decoder against our acknowledged value. -/
def FrameError (c : Connection) (d : Direction) (id : Nat) (m : Message) : Option Fault := Id.run do
  if id > MaxWindow then return some (Scope d true .protocolError)
  match m with
  | .headersFrame _ _ _ | .pushPromiseMore _ | .continuation _ =>
    return some (Scope d true .protocolError)
  | _ => pure ()
  if id == 0 then
    match m with
    | .windowUpdate more =>
      match WindowError (if d == .receive then c.sendWindow else c.recvWindow) more with
      | some e => return some (Scope d true e)
      | none => return none
    | .goaway _ _ => return (if d == .send then some .blocked else none)
    | .ping _ => return none
    | .pingAck _ => return (if d == .send then some .blocked else none)
    | .settings _ | .settingsAck => return (if d == .send then some .blocked else none)
    | _ => return some (Scope d true .protocolError)
  -- RFC 9113 section 6.8: a GOAWAY in either direction ends new streams.
  if d == .send && (c.goawaySent.isSome || c.goawayReceived.isSome) then
    match m with
    | .headers _ => if (Lookup c id).state == .idle then return some .blocked
    | .pushPromise _ => return some .blocked
    | _ => pure ()
  if let .data bytes padding last := m then
    if padding > 256 then return some (Scope d true .frameSizeError)
    if d == .send && bytes + padding > c.peerSettings.maxFrameSize then return some .blocked
    let cw := if d == .send then c.sendWindow else c.recvWindow
    if !DataAllowed cw cw bytes padding last then
      return some (Scope d true .flowControlError)
  let s := Lookup c id
  match Transition s.state d m with
  | .blocked => return some .blocked
  | .streamError e => return some (.stream e)
  | .connectionError e => return some (.connection e)
  | .accept _ => pure ()
  let phase := if d == .send then s.sendPhase else s.recvPhase
  if RfcState s.state != .closed && !SequenceAllowed phase m then
    return some (Scope d false .protocolError)
  match m with
  | .headers _ =>
    if s.state == .idle then
      if !Fresh c d id || (d == .send && c.role != .client) ||
          (d == .receive && c.role != .server) then
        return some (Scope d true .protocolError)
    let opening := s.state == .idle || s.state == .reservedLocal || s.state == .reservedRemote
    if opening && !Room (ActiveCount c (Local c id))
        (if Local c id then c.peerSettings.maxConcurrentStreams
         else c.localSettings.maxConcurrentStreams) then
      return some (Scope d false .refusedStream)
  | .pushPromise promised =>
    if (d == .send && c.role != .server) || (d == .receive && c.role != .client) ||
        id % 2 != 1 || !Fresh c d promised || (Lookup c promised).state != .idle ||
        (d == .send && !c.peerSettings.enablePush) ||
        (d == .receive && !c.localSettings.enablePush) then
      return some (Scope d true .protocolError)
  | .data bytes padding last =>
    let cw := if d == .send then c.sendWindow else c.recvWindow
    let sw := if d == .send then s.sendWindow else s.recvWindow
    if RfcState s.state != .closed && !DataAllowed sw cw bytes padding last then
      return some (Scope d false .flowControlError)
  | .windowUpdate more =>
    if RfcState s.state != .closed then
      match WindowError (if d == .receive then s.sendWindow else s.recvWindow) more with
      | some e => return some (Scope d false e)
      | none => pure ()
  | _ => pure ()
  return none

/- RFC 9113 section 6.8. "Endpoints MUST NOT increase the value they send
   in the last stream identifier": a later GOAWAY names at most the earlier one. -/
def LastProcessed (c : Connection) : Nat :=
  match c.goawaySent with | some l => min l c.remoteHigh | none => c.remoteHigh

/- RFC 9113 sections 5.4.1 and 6.8. On a connection error, no new stream
   work is permitted; the last peer identifier, error and transport closure
   must be emitted. -/
def Fail (c : Connection) (e : ErrorCode) : Output × Connection :=
  ({ wire := [.goaway (LastProcessed c) e, .closeTransport], events := [.error e] },
   { c with failure := some e, goawaySent := some (LastProcessed c), transportClosed := true })

/- RFC 9113 section 6.8. A received last stream never raises an earlier one. -/
def GoawayLast (c : Connection) (last : Nat) : Nat :=
  match c.goawayReceived with | some before => min before last | none => last

/- RFC 9113 sections 6.8 and 8.7. Streams this endpoint started above the
   peer's last stream were not processed by the peer. -/
def Unprocessed (c : Connection) (last id : Nat) : Bool :=
  id != 0 && Local c id && last < id && (Lookup c id).state != .idle &&
    RfcState (Lookup c id).state != .closed

/- RFC 9113 sections 6.8 and 8.7. A received GOAWAY is reported; each
   unprocessed stream ends as refused (safe to retry) with no reset sent.
   Streams at or below the last stream continue. -/
def Refused (s : Stream) : Stream :=
  { s with state := .closed, failed := true, sendPhase := .ended, recvPhase := .ended }

def ReceiveGoaway (c : Connection) (last : Nat) (e : ErrorCode) : Output × Connection :=
  let l := GoawayLast c last
  let refused := (List.range (c.localHigh + 1)).filter (Unprocessed c l)
  ({ events := .goaway l e :: refused.map (fun id => Event.reset id .refusedStream) },
   { c with goawayReceived := some l, streams := fun id =>
       if Unprocessed c l id then Refused (Lookup c id) else c.streams id })

/- RFC 9113 section 6.8. "After sending a GOAWAY frame, the sender can
   discard frames for streams initiated by the receiver with identifiers
   higher than the identified last stream", including promised streams. -/
def Ignored (c : Connection) (d : Direction) (id : Nat) (m : Message) : Bool :=
  d == .receive && match c.goawaySent with
  | none => false
  | some last => (id != 0 && !Local c id && last < id) ||
      (match m with | .pushPromise promised => last < promised | _ => false)

/- RFC 9113 sections 5.4.2, 6.4 and 7. Refusal happens before application
   processing. A received reset never elicits a reset; this is also enforced
   for errors on an invalid reset by HandleFrame's escalation rule. -/
def Reset (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) : Output × Connection :=
  let s := Lookup c id
  let s' := { s with
    state := (if e == .refusedStream && send then .refused else .closed)
    failed := true
    sendPhase := .ended
    recvPhase := .ended }
  ({ wire := if send then [.frame id (.reset e)] else [], events := [.reset id e] },
   Establish c id s')

/- RFC 9113 sections 5.1 and 6.9. Even discarded or erroneous DATA
   debits the connection window unless processing terminates the connection. -/
def DebitConnection (c : Connection) (d : Direction) (m : Message) : Connection :=
  match m with
  | .data bytes padding _ =>
    if d == .send then { c with sendWindow := c.sendWindow - (bytes + padding : Nat) }
    else { c with recvWindow := c.recvWindow - (bytes + padding : Nat) }
  | _ => c

/- RFC 9113 sections 6.5.2 and 6.9.2. Settings are applied in arrival
   order. Existing streams can exceed a newly
   lowered concurrency limit. Only stream windows change with initial size. -/
def SettingsWindow (c : Connection) (new : Nat) : Connection :=
  { c with peerSettings := { c.peerSettings with initialWindowSize := new }, streams := fun id =>
      let s := c.streams id
      if s.state == .idle then s
      else { s with sendWindow := s.sendWindow + (new : Int) - c.peerSettings.initialWindowSize } }

/- RFC 9113 section 6.9.2. Overflow of any maintained window is a
   connection error, rather than a per-stream reset. -/
def SettingsAllowed (c : Connection) (new : Nat) : Prop :=
  new ≤ MaxWindow ∧ ∀ id, (c.streams id).state ≠ .idle →
    (c.streams id).sendWindow + (new : Int) - c.peerSettings.initialWindowSize ≤ (MaxWindow : Int)

/- RFC 9113 section 4.2. The largest frame payload any endpoint may allow. -/
def MaxFrame : Nat := 2 ^ 24 - 1

/- RFC 9113 section 6.5.2. Values a sender may set. -/
def Settings.Valid (v : Settings) : Bool :=
  v.initialWindowSize ≤ MaxWindow && 16384 ≤ v.maxFrameSize && v.maxFrameSize ≤ MaxFrame

/- RFC 9113 sections 6.5.1 and 6.5.2. The entries sent for some values.
   A server leaves out ENABLE_PUSH: "if a server does include a value, it
   MUST be 0", and its value has no meaning for a server. -/
def Entries (r : Role) (v : Settings) : List Setting :=
  [.headerTableSize v.headerTableSize] ++
  (if r == .client then [.enablePush (if v.enablePush then 1 else 0)] else []) ++
  (match v.maxConcurrentStreams with | some n => [.maxConcurrentStreams n] | none => []) ++
  [.initialWindowSize v.initialWindowSize, .maxFrameSize v.maxFrameSize] ++
  (match v.maxHeaderListSize with | some n => [.maxHeaderListSize n] | none => [])

/- RFC 9113 section 6.5.2. One received entry, with the connection error
   each invalid value requires; unknown identifiers "MUST" be ignored. -/
noncomputable def ApplySetting (c : Connection) (x : Setting) : Except ErrorCode Connection := by
  classical
  exact match x with
  | .headerTableSize v => .ok { c with peerSettings := { c.peerSettings with headerTableSize := v } }
  | .enablePush v =>
    if 1 < v || (v == 1 && c.role == .client) then .error .protocolError
    else .ok { c with peerSettings := { c.peerSettings with enablePush := v == 1 } }
  | .maxConcurrentStreams v =>
    .ok { c with peerSettings := { c.peerSettings with maxConcurrentStreams := some v } }
  | .initialWindowSize v =>
    if SettingsAllowed c v then .ok (SettingsWindow c v) else .error .flowControlError
  | .maxFrameSize v =>
    if 16384 ≤ v && v ≤ MaxFrame then
      .ok { c with peerSettings := { c.peerSettings with maxFrameSize := v } }
    else .error .protocolError
  | .maxHeaderListSize v =>
    .ok { c with peerSettings := { c.peerSettings with maxHeaderListSize := some v } }
  | .unknown _ _ => .ok c

/- RFC 9113 section 6.5.3. "The values in the SETTINGS frame MUST be
   processed in the order they appear". -/
noncomputable def ApplySettings (c : Connection) : List Setting → Except ErrorCode Connection
  | [] => .ok c
  | x :: xs =>
    match ApplySetting c x with
    | .ok c' => ApplySettings c' xs
    | .error e => .error e

/- RFC 9113 section 6.5.3. "Once all values have been processed, the
   recipient MUST immediately emit a SETTINGS frame with the ACK flag set."
   An invalid value is a connection error instead, with no ACK. -/
noncomputable def ReceiveSettings (c : Connection) (entries : List Setting) : Output × Connection :=
  match ApplySettings c entries with
  | .ok c' => ({ wire := [.frame 0 .settingsAck],
                 events := [.settings c'.localSettings c'.peerSettings] }, c')
  | .error e => Fail c e

/- RFC 9113 section 6.9.2. A receiver adjusts every stream window it
   maintains by the difference when its own initial size takes effect. -/
def LocalWindow (c : Connection) (delta : Int) : Connection :=
  { c with streams := fun id =>
      let s := c.streams id
      if s.state == .idle then s else { s with recvWindow := s.recvWindow + delta } }

/- RFC 9113 section 6.5.3. Our values take effect when the peer
   acknowledges them, oldest first. An ACK for nothing changes nothing.
   Values set while SettingsLimit frames were unacknowledged go out now. -/
def ReceiveAck (c : Connection) : Output × Connection :=
  match c.unacked with
  | [] => ({}, c)
  | v :: rest =>
    let c' := LocalWindow { c with localSettings := v, unacked := rest }
      ((v.initialWindowSize : Int) - c.localSettings.initialWindowSize)
    match c.waiting with
    | none => ({ events := [.settings v c.peerSettings] }, c')
    | some w =>
      ({ wire := [.frame 0 (.settings (Entries c.role w))],
         events := [.settings v c.peerSettings] },
       { c' with unacked := rest ++ [w], waiting := none })

/- RFC 9113 sections 5.1, 6.1, 6.2, 6.4, 6.6, 6.9 and 8.1. Successful frames
   emit exactly their wire obligation or application indication. Content is
   buffered by position and delivered by Deliver, so padding cannot leak.
   Push reservation is performed even when its parent is already closed. -/
noncomputable def AcceptFrame (c : Connection) (d : Direction) (id : Nat) (m : Message) : Output × Connection := Id.run do
  let out : Output := {
    wire := (if d == .send then [.frame id m] else [])
    processFields := d == .receive && (match m with | .headers _ | .pushPromise _ => true | _ => false) }
  if id == 0 then
    match m with
    | .windowUpdate more =>
      return (out, if d == .receive then { c with sendWindow := c.sendWindow + more }
                   else { c with recvWindow := c.recvWindow + more })
    | .goaway last e => return ReceiveGoaway c last e
    | .ping x =>
      if d == .receive then return ({ wire := [.frame 0 (.pingAck x)] }, c)
      else return (out, { c with pings := Recent (c.pings ++ [x]) })
    | .pingAck x =>
      if x ∈ c.pings then return ({ events := [.pingAck x] }, { c with pings := c.pings.erase x })
      else return ({}, c)
    | .settings entries => return ReceiveSettings c entries
    | .settingsAck => return ReceiveAck c
    | _ => return (out, c)
  let s := Lookup c id
  if let .reset e := m then
    if RfcState s.state == .closed then return (out, c)
    if d == .receive && e == .noError && c.role == .client && s.recvPhase == .ended then
      return (out, Put c id { s with state := .closed, sendPhase := .ended })
    let (resetOut, c') := Reset c id e false
    return ({ out with events := resetOut.events }, c')
  if let .pushPromise promised := m then
    let reserved : Stream := {
      state := (if d == .send then .reservedLocal else .reservedRemote)
      sendWindow := c.peerSettings.initialWindowSize
      recvWindow := c.localSettings.initialWindowSize
      sendPhase := (if d == .receive then .ended else .initial)
      recvPhase := (if d == .send then .ended else .initial)
      endDelivered := d == .send
      requested := true }
    return ({ out with events := if d == .receive then [.promised promised id] else [.opened promised] },
      Establish c promised reserved)
  let c' := DebitConnection c d m
  if RfcState s.state == .closed then return (out, c')
  let state := match Transition s.state d m with | .accept next => next | _ => s.state
  let sw := if s.state == .idle then (c.peerSettings.initialWindowSize : Int) else s.sendWindow
  let rw := if s.state == .idle then (c.localSettings.initialWindowSize : Int) else s.recvWindow
  let s' := { s with
    state := state
    sendWindow := sw
    recvWindow := rw
    sendPhase := if d == .send then NextPhase s.sendPhase m else s.sendPhase,
    recvPhase := if d == .receive then NextPhase s.recvPhase m else s.recvPhase }
  let s' := match m with
    | .data bytes padding _ =>
      if d == .send then { s' with sendWindow := s'.sendWindow - (bytes + padding : Nat) }
      else { s' with recvWindow := s'.recvWindow - (bytes + padding : Nat), received := s'.received + bytes }
    | .windowUpdate more =>
      if d == .receive then { s' with sendWindow := s'.sendWindow + more }
      else { s' with recvWindow := s'.recvWindow + more }
    | _ => s'
  let events := match m with
    | .headers _ =>
      if s.state == .idle then
        if d == .send then [Event.opened id] else [.request id]
      else if d == .receive && s.recvPhase == .initial then [.response id] else []
    | _ => []
  let s' := match m with
    | .headers _ =>
      if s.state == .idle then { s' with requested := true }
      else if d == .receive && c.role == .client then { s' with responded := true }
      else if d == .send && c.role == .server then { s' with responded := true }
      else s'
    | _ => s'
  return ({ out with events := events }, Establish c' id s')

/- RFC 9113 sections 5.1, 5.4.2 and 6.9. No RST_STREAM response to reset,
   including malformed reset input. Stream errors preserve connection accounting. -/
noncomputable def HandleFrame (c : Connection) (d : Direction) (id : Nat) (m : Message) : Output × Connection :=
  if Ignored c d id m then ({}, DebitConnection c d m) else
  match FrameError c d id m with
  | none => AcceptFrame c d id m
  | some .blocked => ({}, c)
  | some (.connection e) => Fail c e
  | some (.stream e) =>
    match m with
    | .reset _ => Fail c e
    | _ =>
      let (out, c') := Reset (DebitConnection c d m) id e true
      ({ out with processFields := d == .receive &&
          (match m with | .headers _ | .pushPromise _ => true | _ => false) }, c')

/- RFC 9113 sections 5.3.1, 5.4.1 and 8.1.1. A self-dependency ("A stream
   cannot depend on itself") or a malformed message is a stream PROTOCOL_ERROR
   on a live stream. A stream with no live state cannot be reset, so the error
   is then a connection error. -/
def ProtocolFault (c : Connection) (id : Nat) : Output × Connection :=
  let s := (Lookup c id).state
  if s != .idle && RfcState s != .closed then Reset c id .protocolError true
  else Fail c .protocolError

/- RFC 9113 section 8.1. "An endpoint ... can send zero or more HEADERS
   frames containing the message headers of informational (1xx) HTTP
   responses" before the final one. A 1xx head from a client, after the final
   head, or with END_STREAM ("A HEADERS frame with the END_STREAM flag set that
   carries an informational status code is malformed") is malformed, and so is
   101: "HTTP/2 does not support the 101 (Switching Protocols) informational
   status code" (section 8.6). A valid one is indicated on its own, moves the
   stream as HEADERS without END_STREAM does, and leaves the final response
   still expected. Stream-state errors are those of HEADERS. -/
noncomputable def Informational (c : Connection) (id : Nat) (endStream : Bool) (status : Nat) : Output × Connection :=
  let s := Lookup c id
  if Ignored c .receive id (.headers endStream) then ({}, c)
  else if c.role == .server || endStream || status == 101 || status < 100 || 199 < status ||
      (s.state != .idle && RfcState s.state != .closed && s.recvPhase != .initial) then
    ProtocolFault c id
  else match FrameError c .receive id (.headers false) with
    | some _ => HandleFrame c .receive id (.headers false)
    | none =>
      let next := match Transition s.state .receive (.headers false) with
        | .accept n => n
        | _ => s.state
      ({ events := [.informational id status], processFields := true }, Put c id { s with state := next })

/- RFC 9113 sections 4.3 and 6.10. "Field blocks MUST be transmitted as
   a contiguous sequence of frames, with no interleaved frames of any other
   type or from any other stream." A received HEADERS or PUSH_PROMISE without
   END_HEADERS opens a block; only CONTINUATION on its stream may follow, and
   the one with END_HEADERS makes the block one frame. Anything else is a
   connection PROTOCOL_ERROR. This endpoint sends complete blocks. -/
noncomputable def Assemble (c : Connection) (d : Direction) (id : Nat) (m : Message) : Output × Connection :=
  if d == .send then HandleFrame c d id m else
  match c.block, m with
  | some b, .continuation f =>
    if b.stream == id then
      match f with
      | .more => ({}, c)
      | .done =>
        if b.selfDependent then ProtocolFault { c with block := none } id
        else HandleFrame { c with block := none } .receive id b.complete
      | .informational st =>
        if b.selfDependent then ProtocolFault { c with block := none } id
        else match b with
        | .headers _ e _ => Informational { c with block := none } id e st
        | .promise _ _ => Fail c .protocolError
    else Fail c .protocolError
  | some _, _ => Fail c .protocolError
  | none, .continuation _ => Fail c .protocolError
  | none, .headersFrame e dep f =>
    match f with
    | .more =>
      if id == 0 then Fail c .protocolError else ({}, { c with block := some (.headers id e dep) })
    | .done =>
      if dep == some id && id != 0 then ProtocolFault c id else HandleFrame c .receive id (.headers e)
    | .informational st =>
      if dep == some id && id != 0 then ProtocolFault c id else Informational c id e st
  | none, .priority dep =>
    if dep == id && id != 0 then ProtocolFault c id else HandleFrame c .receive id (.priority dep)
  | none, .pushPromiseMore p =>
    if id == 0 then Fail c .protocolError else ({}, { c with block := some (.promise id p) })
  | none, m => HandleFrame c .receive id m

/- RFC 9113 sections 5.1, 5.4 and 6.5.2. Frames include both directions;
   application Read causes Deliver. Pause represents an idle scheduler turn.
   Timeout cancellation is an application policy expressed as an ordinary reset. -/
inductive Input where
  | frame (d : Direction) (stream : Nat) (message : Message)
  | settings (values : Settings)
  | deliver (stream bytes : Nat)
  | endStream (stream : Nat)
  | closed (stream : Nat)
  | connectionError (error : ErrorCode)
  | shutdown
  | finish
  | pause
  deriving DecidableEq, Repr

/- RFC 9113 section 6.8. No stream is open or reserved. -/
def Quiet (c : Connection) : Bool :=
  (List.range (max c.localHigh c.remoteHigh + 1)).all fun id =>
    (Lookup c id).state == .idle || RfcState (Lookup c id).state == .closed

/- RFC 9113 sections 5.1, 5.4 and 8.1. END is delivered only after all
   buffered content. Reset discards undelivered content except that a client
   retains a completed response after a received NO_ERROR reset (section 8.1). -/
noncomputable def Advance (c : Connection) (input : Input) : Output × Connection := by
  classical
  exact if c.failure.isSome then ({}, c) else
    match input with
    | .frame d id m => if d == .send && c.transportClosed then ({}, c) else Assemble c d id m
    | .settings v =>
      if v.Valid && !c.transportClosed then
        if c.unacked.length < SettingsLimit then
          ({ wire := [.frame 0 (.settings (Entries c.role v))] }, { c with unacked := c.unacked ++ [v] })
        else ({}, { c with waiting := some v })
      else ({}, c)
    | .deliver id bytes =>
      let s := Lookup c id
      if !s.failed && 0 < bytes && s.delivered + bytes ≤ s.received then
        ({ events := [.data id bytes] }, Put c id { s with delivered := s.delivered + bytes })
      else ({}, c)
    | .endStream id =>
      let s := Lookup c id
      if !s.failed && !s.endDelivered && s.recvPhase == .ended && s.delivered == s.received then
        ({ events := [.endStream id] }, Put c id { s with endDelivered := true })
      else ({}, c)
    | .closed id =>
      let s := Lookup c id
      if !s.failed && !s.closedDelivered && s.state == .closed && s.endDelivered then
        ({ events := [.closed id] }, Put c id { s with closedDelivered := true })
      else ({}, c)
    | .connectionError e => Fail c e
    | .shutdown =>
      match c.goawaySent with
      | some _ => ({}, c)
      | none => if c.transportClosed then ({}, c) else ({ wire := [.goaway c.remoteHigh .noError] }, { c with goawaySent := some c.remoteHigh })
    | .finish =>
      if (c.goawaySent.isSome || c.goawayReceived.isSome) && !c.transportClosed && Quiet c then
        ({ wire := [.closeTransport] }, { c with transportClosed := true })
      else ({}, c)
    | .pause => ({}, c)

/- RFC 9113 sections 5.1 through 5.4. This relation is the complete
   specification step, including errors and the effects each step requires. -/
def Step (before : Connection) (input : Input) (output : Output) (after : Connection) : Prop :=
  Advance before input = (output, after)

/- RFC 9113 sections 5.1 through 5.4. Every input has a specified result,
   including forbidden commands, protocol errors and terminal connections. -/
theorem step_total (c : Connection) (i : Input) : ∃ o c', Step c i o c' := by
  exact ⟨(Advance c i).1, (Advance c i).2, rfl⟩

/- RFC 9113 sections 5.1 through 5.4. A single observed input cannot have
   conflicting obligations in the chosen minimal-processing policy. -/
theorem step_deterministic (h₁ : Step c i o₁ c₁) (h₂ : Step c i o₂ c₂) :
    o₁ = o₂ ∧ c₁ = c₂ := by
  have h := h₁.symm.trans h₂
  exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

/- RFC 9113 section 5.1. Closed/refused streams never reopen through a frame. -/
theorem closed_absorbing (d : Direction) (m : Message) (next : State)
    (h : Transition .closed d m = .accept next) : next = .closed := by
  cases d <;> cases m <;> simp_all [Transition, RfcState, Forbidden]

/- RFC 9113 section 5.1. Refusal is the same terminal RFC state as closure. -/
theorem refusal_is_closed (d : Direction) (m : Message) :
    Transition .refused d m = Transition .closed d m := by rfl

/- RFC 9113 sections 5.1 and 6.3. Priority neither opens nor closes a stream. -/
theorem priority_preserves (s : State) (d : Direction) :
    Transition s d (.priority dep) = .accept (RfcState s) := by rfl

/- RFC 9113 sections 5.1 and 6.4. Every nonterminal state can advance to
   closure; the only state with no state-changing frame is the RFC terminal one. -/
theorem terminal_exactly_closed (s : State) :
    (¬ ∃ d m next, Transition s d m = .accept next ∧ next ≠ RfcState s) ↔
      RfcState s = .closed := by
  constructor
  · intro h
    cases s with
    | idle => exact False.elim (h ⟨.send, .headers false, .opened, rfl, by decide⟩)
    | closed | refused => rfl
    | _ => exact False.elim (h ⟨.send, .reset .cancel, .closed, rfl, by decide⟩)
  · intro h ⟨d, m, next, step, different⟩
    have hc : Transition s d m = Transition .closed d m := by
      cases s <;> simp_all [RfcState, Transition]
    exact different ((closed_absorbing d m next (hc ▸ step)).trans h.symm)

/- RFC 9113 section 5.1. END_STREAM in either order reaches closed. -/
theorem two_ends_close :
    Finish (Finish .opened .send true) .receive true = .closed ∧
    Finish (Finish .opened .receive true) .send true = .closed := by decide

/- RFC 9113 sections 5.1 and 6.4. Reset on idle is a connection error on
   receipt and forbidden on send; a valid received reset emits no reset reply. -/
theorem idle_reset_forbidden (e : ErrorCode) :
    Transition .idle .receive (.reset e) = .connectionError .protocolError ∧
    Transition .idle .send (.reset e) = .blocked := by exact ⟨rfl, rfl⟩

/- RFC 9113 section 5.1. A half-closed local endpoint cannot send content. -/
theorem half_closed_send_forbidden (b p : Nat) (last : Bool) :
    Transition .halfClosedLocal .send (.data b p last) = .blocked := by rfl

/- RFC 9113 section 5.1. Content arriving after peer END_STREAM is a stream error. -/
theorem half_closed_receive_error (b p : Nat) (last : Bool) :
    Transition .halfClosedRemote .receive (.data b p last) = .streamError .streamClosed := by rfl

/- RFC 9113 section 6.6. An invalid push parent is a connection error. -/
theorem invalid_push_parent (id : Nat) :
    Transition .halfClosedRemote .receive (.pushPromise id) = .connectionError .protocolError := by rfl

/- RFC 9113 section 5.1.2. Reservation does not consume active concurrency. -/
theorem reservations_not_active : Active .reservedLocal = false ∧
    Active .reservedRemote = false := by decide

/- RFC 9113 section 5.1.2. Exhausting a limit blocks a new active stream. -/
theorem limit_blocks (count limit : Nat) (h : limit ≤ count) :
    Room count (some limit) = false := by simp [Room]; omega

/- RFC 9113 section 5.1.1. Fresh IDs cannot be zero, reused or wrap. -/
theorem fresh_bounds (c : Connection) (d : Direction) (id : Nat)
    (h : Fresh c d id = true) : ValidId id ∧
      (if d = .send then c.localHigh else c.remoteHigh) < id := by
  cases d <;> simp_all [Fresh, ValidId, Bool.and_eq_true]

/- RFC 9113 section 5.1.1. Neither opening nor reservation can decrease
   either initiator's largest used identifier, including after reset. -/
theorem establish_high_monotone (c : Connection) (id : Nat) (s : Stream) :
    c.localHigh ≤ (Establish c id s).localHigh ∧
    c.remoteHigh ≤ (Establish c id s).remoteHigh := by
  unfold Establish
  split <;> simp [Put, Nat.le_max_left]

/- RFC 9113 section 5.1.1. Advancing one name does not overwrite another. -/
theorem put_other (c : Connection) (id other : Nat) (s : Stream) (h : other ≠ id) :
    (Put c id s).streams other = c.streams other := by simp [Put, h]

/- RFC 9113 section 5.1.1. A skipped name is closed rather than reusable. -/
theorem skipped_closed (c : Connection) (id : Nat) (idle : (c.streams id).state = .idle)
    (below : id ≤ if Local c id then c.localHigh else c.remoteHigh) :
    (Lookup c id).state = .closed := by simp [Lookup, idle, below]

/- RFC 9113 section 6.9.1. Valid increments preserve the maximum window. -/
theorem window_increase_bound (h : WindowIncrease before after more) :
    before < after ∧ after ≤ (MaxWindow : Int) := by
  rcases h with ⟨positive, _, equation, bound⟩
  constructor
  · omega
  · exact bound

/- RFC 9113 sections 6.9 and 6.9.1. Accepted increments satisfy the
   arithmetic window specification, including the nonzero requirement. -/
theorem window_check_sound (before : Int) (more : Nat) (h : WindowError before more = none) :
    WindowIncrease before (before + more) more := by
  simp only [WindowError] at h
  split at h
  · contradiction
  · rename_i legal
    split at h
    · contradiction
    · rename_i bound
      simp only [Bool.or_eq_true, decide_eq_true_eq] at legal
      exact ⟨by omega, by omega, rfl, by omega⟩

/- RFC 9113 section 6.9.1. Accepted DATA fits both windows, except the
   explicitly permitted empty END_STREAM, which consumes no credit. -/
theorem data_respects_windows (h : DataAllowed sw cw bytes padding last = true) :
    (bytes + padding = 0 ∧ last = true) ∨
    (0 ≤ sw ∧ 0 ≤ cw ∧ (bytes + padding : Nat) ≤ sw ∧ (bytes + padding : Nat) ≤ cw) := by
  simpa [DataAllowed, Bool.or_eq_true, Bool.and_eq_true, and_assoc] using h

/- RFC 9113 section 6.9.1. Sending positive content cannot make a window negative. -/
theorem debit_nonnegative (before after : Int) (bytes padding : Nat)
    (fits : (bytes + padding : Nat) ≤ before)
    (h : ReceiveDebit before after bytes padding) : 0 ≤ after := by
  simp only [ReceiveDebit] at h
  omega

/- RFC 9113 section 6.9.2. SETTINGS never changes connection-level credit. -/
theorem settings_connection_unchanged (c : Connection) (n : Nat) :
    (SettingsWindow c n).sendWindow = c.sendWindow ∧
    (SettingsWindow c n).recvWindow = c.recvWindow := by exact ⟨rfl, rfl⟩

/- RFC 9113 section 6.9.2. Valid SETTINGS applies the exact delta to every
   maintained stream, without saturation or replacement by the new initial value. -/
theorem settings_delta (c : Connection) (n id : Nat) (allowed : SettingsAllowed c n)
    (live : (c.streams id).state ≠ .idle) :
    InitialWindowChange (c.streams id).sendWindow
      ((SettingsWindow c n).streams id).sendWindow c.peerSettings.initialWindowSize n := by
  simp [SettingsWindow, live, InitialWindowChange, allowed.1, allowed.2 id live]

/- RFC 9113 section 6.9.2. Decreasing initial size can produce a negative
   window; tracking that value is required, not an arithmetic error. -/
theorem settings_can_be_negative (before old new : Nat) (h : before + new < old) :
    (before : Int) + new - old < 0 := by omega

/- RFC 9113 sections 6.9.1 and 6.9.2. Negative stream credit forbids
   every positive-size DATA payload, including one carrying only padding. -/
theorem negative_window_blocks (sw cw : Int) (bytes padding : Nat) (last : Bool)
    (negative : sw < 0) (positive : 0 < bytes + padding) :
    DataAllowed sw cw bytes padding last = false := by
  simp [DataAllowed, show ¬ 0 ≤ sw by omega]
  intro hb hp
  omega

/- RFC 9113 section 6.9.1. Empty DATA with END_STREAM needs no flow credit. -/
theorem empty_end_allowed (sw cw : Int) : DataAllowed sw cw 0 0 true = true := by
  simp [DataAllowed]

/- RFC 9113 sections 5.2 and 6.9.1. A granted reservation cannot overcommit
   any of the three resource constraints it reserves. -/
theorem grant_safe (h : Grant queued outstanding more capacity window connection) :
    more ≤ capacity ∧ (more : Int) ≤ window ∧ (more : Int) ≤ connection := by
  rcases h with ⟨buffer, stream, conn⟩
  constructor
  · omega
  · constructor
    · omega
    · exact conn

/- RFC 9113 section 8.1. DATA cannot precede the initial header block. -/
theorem data_requires_headers (b p : Nat) (last : Bool) :
    SequenceAllowed .initial (.data b p last) = false := by rfl

/- RFC 9113 section 8.1. A nonterminating second header block is malformed. -/
theorem trailers_require_end : SequenceAllowed .body (.headers false) = false := by rfl

/- RFC 9113 sections 5.4.1 and 6.8. Failure is terminal for stream work. -/
theorem failed_connection_stops (c : Connection) (i : Input) (h : c.failure.isSome = true) :
    Advance c i = ({}, c) := by simp [Advance, h]

/- RFC 9113 section 6.8. Nothing is sent after the transport close: no
   GOAWAY, SETTINGS, PING or other frame. -/
theorem closed_transport_sends_nothing (c : Connection) (h : c.transportClosed = true)
    (id : Nat) (m : Message) (v : Settings) :
    Advance c (.frame .send id m) = ({}, c) ∧ Advance c (.settings v) = ({}, c) ∧
    Advance c .shutdown = ({}, c) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hf : c.failure <;> simp [Advance, h, hf]
  · cases hf : c.failure <;> simp [Advance, h, hf]
  · cases hf : c.failure <;> cases hs : c.goawaySent <;> simp [Advance, h, hf, hs]

/- RFC 9113 sections 5.4.1 and 6.8. GOAWAY on error carries the last peer
   stream and is followed by the transport-close obligation. -/
theorem error_goaway_closes (c : Connection) (e : ErrorCode) :
    (Fail c e).1.wire = [.goaway (LastProcessed c) e, .closeTransport] ∧
    (Fail c e).2.failure = some e := by exact ⟨rfl, rfl⟩

/- RFC 9113 section 6.8. The error GOAWAY names no stream above the peer's
   highest, and never more than an earlier graceful GOAWAY named. -/
theorem goaway_last_not_increased (c : Connection) :
    LastProcessed c ≤ c.remoteHigh ∧ ∀ l, c.goawaySent = some l → LastProcessed c ≤ l := by
  unfold LastProcessed
  cases c.goawaySent <;> simp [Nat.min_le_left, Nat.min_le_right]

/- RFC 9113 section 6.8. "Receivers of a GOAWAY frame MUST NOT open
   additional streams on the connection"; neither does its sender. -/
theorem goaway_blocks_open (c : Connection) (id : Nat) (flag : Bool)
    (valid : ValidId id) (h : c.goawaySent.isSome || c.goawayReceived.isSome)
    (idle : (Lookup c id).state = .idle) :
    FrameError c .send id (.headers flag) = some .blocked := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  simp [FrameError, big, nz, h, idle]

/- RFC 9113 section 6.8. Ignored frames change no stream; DATA still counts
   toward the connection window. -/
theorem ignored_frames_change_no_stream (c : Connection) (id : Nat) (m : Message)
    (h : Ignored c .receive id m = true) :
    HandleFrame c .receive id m = ({}, DebitConnection c .receive m) ∧
    (DebitConnection c .receive m).streams = c.streams := by
  refine ⟨by simp [HandleFrame, h], ?_⟩
  cases m <;> simp [DebitConnection]

/- RFC 9113 section 6.8. The received last stream never increases. -/
theorem received_last_never_increases (c : Connection) (last : Nat) (e : ErrorCode) :
    ∃ l, (ReceiveGoaway c last e).2.goawayReceived = some l ∧ l ≤ last ∧
      ∀ before, c.goawayReceived = some before → l ≤ before := by
  refine ⟨GoawayLast c last, rfl, ?_, ?_⟩
  · unfold GoawayLast; cases c.goawayReceived <;> simp [Nat.min_le_right]
  · intro before h; simp [GoawayLast, h, Nat.min_le_left]

/- RFC 9113 sections 6.8 and 8.7. An unprocessed stream ends refused; every
   other stream, including all at or below the last stream, is unchanged. -/
theorem goaway_refuses_only_unprocessed (c : Connection) (last : Nat) (e : ErrorCode) (id : Nat) :
    (Unprocessed c (GoawayLast c last) id = true →
      ((ReceiveGoaway c last e).2.streams id).state = .closed ∧
      ((ReceiveGoaway c last e).2.streams id).failed = true) ∧
    (Unprocessed c (GoawayLast c last) id = false →
      (ReceiveGoaway c last e).2.streams id = c.streams id) := by
  constructor
  · intro h; simp [ReceiveGoaway, Refused, h]
  · intro h; simp [ReceiveGoaway, h]

/- RFC 9113 section 6.8. A stream at or below the last stream is processed. -/
theorem below_last_processed (c : Connection) (l id : Nat) (h : id ≤ l) :
    Unprocessed c l id = false := by
  simp [Unprocessed]
  intros
  omega

/- RFC 9113 section 6.8. Graceful shutdown sends one NO_ERROR GOAWAY naming
   the highest peer stream; a second shutdown sends nothing. -/
theorem shutdown_once (c : Connection) (live : c.failure = none)
    (open_ : c.transportClosed = false) :
    (c.goawaySent = none →
      (Advance c .shutdown).1.wire = [.goaway c.remoteHigh .noError] ∧
      (Advance c .shutdown).2.goawaySent = some c.remoteHigh) ∧
    (c.goawaySent.isSome → (Advance c .shutdown).1 = {}) := by
  constructor
  · intro h; simp [Advance, live, open_, h]
  · intro h
    cases hs : c.goawaySent with
    | none => simp [hs] at h
    | some l => simp [Advance, live, hs]

/- RFC 9113 section 6.8. After either GOAWAY, closing the transport is
   permitted once no stream is open or reserved, and happens once. -/
theorem finish_closes_once (c : Connection) (live : c.failure = none)
    (open_ : c.transportClosed = false) (g : c.goawaySent.isSome || c.goawayReceived.isSome)
    (quiet : Quiet c = true) :
    (Advance c .finish).1.wire = [.closeTransport] ∧
    Advance (Advance c .finish).2 .finish = ({}, (Advance c .finish).2) := by
  constructor
  · simp [Advance, live, open_, g, quiet]
  · simp [Advance, live, open_, g, quiet]

/- RFC 9113 section 5.4.2. Reset preserves every other stream's stored state. -/
theorem reset_other (c : Connection) (id other : Nat) (e : ErrorCode) (send : Bool)
    (h : other ≠ id) : (Reset c id e send).2.streams other = c.streams other := by
  simp only [Reset, Establish]
  split <;> simp [Put, h]

/- RFC 9113 sections 5.1 and 6.9. Closed-stream DATA is discarded, but
   continues to consume connection credit, including its padding. -/
theorem closed_data_accounted (c : Connection) (id bytes padding : Nat) (last : Bool)
    (nonzero : id ≠ 0) (closed : RfcState (Lookup c id).state = .closed) :
    (AcceptFrame c .receive id (.data bytes padding last)).1.events = [] ∧
    (AcceptFrame c .receive id (.data bytes padding last)).2.recvWindow =
      c.recvWindow - (bytes + padding : Nat) := by
  simp [AcceptFrame, nonzero, closed, DebitConnection]

/- RFC 9113 section 5.4.2. No reset input, even an invalid one, elicits
   another reset. A connection error can elicit GOAWAY instead. -/
theorem reset_never_replied (c : Connection) (id stream : Nat) (e reply : ErrorCode) :
    Wire.frame stream (.reset reply) ∉ (HandleFrame c .receive id (.reset e)).1.wire := by
  unfold HandleFrame
  split
  · simp
  split
  · simp [AcceptFrame]
    split
    · simp
    · split
      · simp
      · split <;> simp
  · simp
  · simp [Fail]
  · simp [Fail]

/- RFC 9113 section 8.1. A client with a complete response retains its
   content and read permission when NO_ERROR cancels the unfinished request. -/
theorem completed_response_retained (c : Connection) (id : Nat)
    (nonzero : id ≠ 0) (client : c.role = .client)
    (half : (Lookup c id).state = .halfClosedRemote)
    (ended : (Lookup c id).recvPhase = .ended) :
    ((AcceptFrame c .receive id (.reset .noError)).2.streams id).received =
      (Lookup c id).received ∧
    ((AcceptFrame c .receive id (.reset .noError)).2.streams id).failed =
      (Lookup c id).failed := by
  simp [AcceptFrame, nonzero, client, half, ended, RfcState, Put]

/- RFC 9113 section 8.1. "Clients MUST NOT discard responses as a result of
   receiving such a RST_STREAM": the NO_ERROR reset after a complete response
   gives no reset indication, closes the stream, and keeps delivery open. -/
theorem no_error_reset_keeps_response (c : Connection) (id : Nat)
    (nonzero : id ≠ 0) (client : c.role = .client)
    (half : (Lookup c id).state = .halfClosedRemote)
    (ended : (Lookup c id).recvPhase = .ended) :
    (AcceptFrame c .receive id (.reset .noError)).1.events = [] ∧
    ((AcceptFrame c .receive id (.reset .noError)).2.streams id).state = .closed ∧
    ((AcceptFrame c .receive id (.reset .noError)).2.streams id).delivered =
      (Lookup c id).delivered := by
  simp [AcceptFrame, nonzero, client, half, ended, RfcState, Put]

/- RFC 9113 section 6.8. Only stream frames and promises are ever ignored. -/
theorem control_not_ignored (c : Connection) (d : Direction) (m : Message)
    (h : ∀ p, m ≠ .pushPromise p) : Ignored c d 0 m = false := by
  unfold Ignored
  cases c.goawaySent <;> cases m <;> simp_all

/- RFC 9113 section 6.7. "Receivers of a PING frame that does not include
   an ACK flag MUST send a PING frame with the ACK flag set in response, with
   an identical frame payload." The answer is the step's only obligation. -/
theorem ping_answered (c : Connection) (x : Nat) :
    HandleFrame c .receive 0 (.ping x) = ({ wire := [.frame 0 (.pingAck x)] }, c) := by
  simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow]

/- RFC 9113 section 6.7. A PING on a stream is a connection PROTOCOL_ERROR. -/
theorem ping_on_stream_fails (c : Connection) (id x : Nat) (valid : ValidId id)
    (h : Ignored c .receive id (.ping x) = false) :
    HandleFrame c .receive id (.ping x) = Fail c .protocolError := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  simp [HandleFrame, h, FrameError, big, nz, Transition, Forbidden]

/- RFC 9113 section 6.7. A sent PING is outstanding until its ACK. -/
theorem ping_sent_outstanding (c : Connection) (x : Nat) :
    (HandleFrame c .send 0 (.ping x)).2.pings = Recent (c.pings ++ [x]) ∧
    (HandleFrame c .send 0 (.ping x)).1.wire = [.frame 0 (.ping x)] := by
  simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow]

/- RFC 9113 section 10.5. At most PingLimit PINGs are outstanding; below
   the limit nothing is forgotten, and the newest PING is always kept. -/
theorem recent_bounded (pings : List Nat) : (Recent pings).length ≤ PingLimit := by
  simp [Recent]; omega

theorem recent_keeps_all (pings : List Nat) (room : pings.length ≤ PingLimit) :
    Recent pings = pings := by
  simp [Recent, Nat.sub_eq_zero_of_le room]

theorem recent_keeps_newest (pings : List Nat) (x : Nat) : x ∈ Recent (pings ++ [x]) := by
  unfold Recent
  rw [List.drop_append_of_le_length (by simp [PingLimit])]
  simp

/- RFC 9113 section 6.7. An ACK matching an outstanding PING answers it
   once; an ACK that matches none changes nothing. -/
theorem ping_ack_matches (c : Connection) (x : Nat) :
    (x ∈ c.pings → HandleFrame c .receive 0 (.pingAck x) =
      ({ events := [.pingAck x] }, { c with pings := c.pings.erase x })) ∧
    (x ∉ c.pings → HandleFrame c .receive 0 (.pingAck x) = ({}, c)) := by
  constructor
  · intro h; simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow, h]
  · intro h; simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow, h]

/- RFC 9113 section 6.5.2. The initial window default is section 6.9.2's. -/
theorem default_window : ({} : Settings).initialWindowSize = InitialWindow := rfl

/- RFC 9113 section 6.5.2. ENABLE_PUSH: "Any value other than 0 or 1 MUST
   be treated as a connection error ... of type PROTOCOL_ERROR", and "A client
   MUST treat receipt of a SETTINGS frame with SETTINGS_ENABLE_PUSH set to 1"
   the same way. -/
theorem enable_push_errors (c : Connection) (v : Nat) (h : 1 < v ∨ (v = 1 ∧ c.role = .client)) :
    ApplySetting c (.enablePush v) = .error .protocolError := by
  rcases h with big | ⟨one, client⟩
  · simp [ApplySetting, big]
  · simp [ApplySetting, one, client]

/- RFC 9113 sections 6.5.2 and 6.9.2. INITIAL_WINDOW_SIZE above 2^31-1 is
   a FLOW_CONTROL_ERROR. -/
theorem window_setting_error (c : Connection) (v : Nat) (h : MaxWindow < v) :
    ApplySetting c (.initialWindowSize v) = .error .flowControlError := by
  have no : ¬ SettingsAllowed c v := fun allowed => by have := allowed.1; omega
  simp [ApplySetting, no]

/- RFC 9113 section 6.5.2. MAX_FRAME_SIZE outside [2^14, 2^24-1] is a
   PROTOCOL_ERROR. -/
theorem frame_size_setting_error (c : Connection) (v : Nat) (h : v < 16384 ∨ MaxFrame < v) :
    ApplySetting c (.maxFrameSize v) = .error .protocolError := by
  have no : ¬ (16384 ≤ v ∧ v ≤ MaxFrame) := by omega
  simp only [ApplySetting]
  split
  · rename_i yes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
    exact absurd yes no
  · rfl

/- RFC 9113 section 6.5.2. "An endpoint that receives a SETTINGS frame with
   any unknown or unsupported identifier MUST ignore that setting." -/
theorem unknown_setting_ignored (c : Connection) (i v : Nat) :
    ApplySetting c (.unknown i v) = .ok c := rfl

/- RFC 9113 section 6.5.3. Valid peer values are applied, then
   acknowledged once; an invalid one is a connection error with no ACK. -/
theorem peer_settings_acknowledged (c c' : Connection) (entries : List Setting)
    (h : ApplySettings c entries = .ok c') :
    ReceiveSettings c entries =
      ({ wire := [.frame 0 .settingsAck]
         events := [.settings c'.localSettings c'.peerSettings] }, c') := by
  simp [ReceiveSettings, h]

theorem invalid_settings_not_acknowledged (c : Connection) (entries : List Setting) (e : ErrorCode)
    (h : ApplySettings c entries = .error e) :
    ReceiveSettings c entries = Fail c e ∧
    Wire.frame 0 .settingsAck ∉ (ReceiveSettings c entries).1.wire := by
  simp [ReceiveSettings, h, Fail]

/- RFC 9113 section 6.5.3. Sending values does not apply them. -/
theorem our_settings_wait_for_ack (c : Connection) (v : Settings) (live : c.failure = none) :
    (Advance c (.settings v)).2.localSettings = c.localSettings := by
  by_cases valid : v.Valid = true <;> cases hc : c.transportClosed <;>
    by_cases room : c.unacked.length < SettingsLimit <;> simp [Advance, live, valid, hc, room]

/- RFC 9113 sections 6.5.3 and 10.5. At most SettingsLimit SETTINGS of ours
   wait for an ACK. Values set beyond them wait unsent, and newer values
   replace them: SETTINGS values are absolute, so the newest decide. -/
theorem settings_bounded (c : Connection) (v : Settings)
    (bound : c.unacked.length ≤ SettingsLimit) :
    (Advance c (.settings v)).2.unacked.length ≤ SettingsLimit := by
  cases hf : c.failure with
  | some e => simp [Advance, hf, bound]
  | none =>
    by_cases valid : v.Valid = true
    · cases hc : c.transportClosed
      · by_cases room : c.unacked.length < SettingsLimit
        · simp [Advance, hf, valid, hc, room] <;> omega
        · simp [Advance, hf, valid, hc, room, bound]
      · simp [Advance, hf, valid, hc, bound]
    · simp [Advance, hf, valid, bound]

theorem settings_wait_when_full (c : Connection) (v : Settings) (live : c.failure = none)
    (open_ : c.transportClosed = false) (valid : v.Valid = true)
    (full : SettingsLimit ≤ c.unacked.length) :
    Advance c (.settings v) = ({}, { c with waiting := some v }) := by
  have : ¬ c.unacked.length < SettingsLimit := by omega
  simp [Advance, live, open_, valid, this]

theorem ack_bounded (c : Connection) (bound : c.unacked.length ≤ SettingsLimit) :
    (ReceiveAck c).2.unacked.length ≤ SettingsLimit := by
  cases h : c.unacked with
  | nil => simp [ReceiveAck, h]
  | cons v rest =>
    rw [h] at bound
    cases hw : c.waiting <;> simp_all [ReceiveAck, LocalWindow] <;> omega

/- RFC 9113 section 6.5.3. Each ACK applies the oldest unacknowledged
   values, and waiting values then go out; an ACK with none outstanding
   changes nothing. -/
theorem ack_applies_oldest (c : Connection) (v : Settings) (rest : List Settings)
    (h : c.unacked = v :: rest) :
    (ReceiveAck c).2.localSettings = v ∧ (ReceiveAck c).2.unacked = rest ++ c.waiting.toList ∧
    (ReceiveAck c).2.waiting = none := by
  cases hw : c.waiting <;> simp [ReceiveAck, h, hw, LocalWindow]

theorem ack_sends_waiting (c : Connection) (v w : Settings) (rest : List Settings)
    (h : c.unacked = v :: rest) (hw : c.waiting = some w) :
    (ReceiveAck c).1.wire = [.frame 0 (.settings (Entries c.role w))] := by
  simp [ReceiveAck, h, hw]

theorem stray_ack_ignored (c : Connection) (h : c.unacked = []) : ReceiveAck c = ({}, c) := by
  simp [ReceiveAck, h]

/- RFC 9113 section 6.9.2. When our initial window takes effect, every
   maintained stream's receive window moves by exactly the difference. -/
theorem ack_moves_receive_windows (c : Connection) (v : Settings) (rest : List Settings) (id : Nat)
    (h : c.unacked = v :: rest) (live : (c.streams id).state ≠ .idle) :
    ((ReceiveAck c).2.streams id).recvWindow =
      (c.streams id).recvWindow + v.initialWindowSize - c.localSettings.initialWindowSize := by
  cases hw : c.waiting <;> simp [ReceiveAck, h, hw, LocalWindow, live] <;> omega

/- RFC 9113 sections 6.5.2 and 6.6. With push disabled, a received
   PUSH_PROMISE is never accepted. -/
theorem push_disabled_never_accepted (c : Connection) (id p : Nat)
    (off : c.localSettings.enablePush = false) :
    FrameError c .receive id (.pushPromise p) ≠ none := by
  unfold FrameError
  simp [off]
  repeat' split
  all_goals simp_all

/- RFC 9113 sections 4.3 and 6.10. Inside a block, any frame other than
   CONTINUATION, on any stream, is a connection PROTOCOL_ERROR. -/
theorem block_interrupted_fails (c : Connection) (b : Block) (id : Nat) (m : Message)
    (open_ : c.block = some b) (other : ∀ f, m ≠ .continuation f) :
    Assemble c .receive id m = Fail c .protocolError := by
  cases m <;> simp_all [Assemble]

/- RFC 9113 section 6.10. CONTINUATION on another stream is a connection
   PROTOCOL_ERROR, and so is CONTINUATION with no block open. -/
theorem continuation_elsewhere_fails (c : Connection) (b : Block) (id : Nat) (f : Fields)
    (open_ : c.block = some b) (other : b.stream ≠ id) :
    Assemble c .receive id (.continuation f) = Fail c .protocolError := by
  simp [Assemble, open_, other]

theorem stray_continuation_fails (c : Connection) (id : Nat) (f : Fields) (none_ : c.block = none) :
    Assemble c .receive id (.continuation f) = Fail c .protocolError := by
  simp [Assemble, none_]

/- RFC 9113 section 6.10. A CONTINUATION without END_HEADERS only waits. -/
theorem continuation_more_waits (c : Connection) (b : Block) (open_ : c.block = some b) :
    Assemble c .receive b.stream (.continuation .more) = ({}, c) := by
  simp [Assemble, open_]

/- RFC 9113 sections 4.3 and 6.10. HEADERS without END_HEADERS followed by
   CONTINUATION frames up to END_HEADERS is the same step as the complete
   HEADERS frame; the same holds for PUSH_PROMISE. -/
theorem block_assembles (c : Connection) (id : Nat) (e : Bool) (nz : id ≠ 0)
    (none_ : c.block = none) :
    Assemble (Assemble c .receive id (.headersFrame e none .more)).2 .receive id
      (.continuation .done) =
      HandleFrame c .receive id (.headers e) := by
  have back : { { c with block := some (Block.headers id e none) } with block := none } = c := by
    cases c; simp_all
  simp [Assemble, none_, nz, Block.stream, Block.complete, Block.selfDependent, back]

theorem promise_assembles (c : Connection) (id p : Nat) (nz : id ≠ 0) (none_ : c.block = none) :
    Assemble (Assemble c .receive id (.pushPromiseMore p)).2 .receive id (.continuation .done) =
      HandleFrame c .receive id (.pushPromise p) := by
  have back : { { c with block := some (Block.promise id p) } with block := none } = c := by
    cases c; simp_all
  simp [Assemble, none_, nz, Block.stream, Block.complete, Block.selfDependent, back]

/- RFC 9113 section 5.3.2. Priority signals are otherwise ignored: a
   PRIORITY frame with another dependency is the plain PRIORITY step, which
   changes no stream state, and HEADERS acts as if it had no priority field. -/
theorem priority_ignored (c : Connection) (id dep : Nat) (other : dep ≠ id)
    (none_ : c.block = none) :
    Assemble c .receive id (.priority dep) = HandleFrame c .receive id (.priority dep) := by
  simp [Assemble, none_, other]

theorem headers_priority_ignored (c : Connection) (id dep : Nat) (e : Bool) (other : dep ≠ id)
    (none_ : c.block = none) :
    Assemble c .receive id (.headersFrame e (some dep) .done) =
      Assemble c .receive id (.headersFrame e none .done) := by
  simp [Assemble, none_, other]

/- RFC 9113 section 5.3.1. A self-dependency on a live stream resets that
   stream with PROTOCOL_ERROR; on any other stream it fails the connection. -/
theorem self_dependency_errors (c : Connection) (id : Nat) (nz : id ≠ 0) (none_ : c.block = none)
    (whole : f ≠ .more) :
    Assemble c .receive id (.priority id) = ProtocolFault c id ∧
    Assemble c .receive id (.headersFrame e (some id) f) = ProtocolFault c id := by
  cases f <;> simp_all [Assemble]

/- RFC 9113 sections 4.3, 5.3.1 and 6.10. A self-dependent HEADERS without
   END_HEADERS still opens its block, so the CONTINUATION frames that must
   follow are taken, and the stream error comes when the block is whole. -/
theorem split_self_dependency_errors (c : Connection) (id : Nat) (e : Bool) (nz : id ≠ 0)
    (none_ : c.block = none) :
    (Assemble c .receive id (.headersFrame e (some id) .more)).2.block =
      some (.headers id e (some id)) ∧
    Assemble (Assemble c .receive id (.headersFrame e (some id) .more)).2 .receive id
      (.continuation .done) = ProtocolFault c id := by
  have back : { { c with block := some (Block.headers id e (some id)) } with block := none } = c := by
    cases c; simp_all
  constructor
  · simp [Assemble, none_, nz]
  · simp [Assemble, none_, nz, Block.stream, Block.selfDependent, back]

theorem self_dependency_scope (c : Connection) (id : Nat) :
    (((Lookup c id).state ≠ .idle ∧ RfcState (Lookup c id).state ≠ .closed) →
      ProtocolFault c id = Reset c id .protocolError true) ∧
    (((Lookup c id).state = .idle ∨ RfcState (Lookup c id).state = .closed) →
      ProtocolFault c id = Fail c .protocolError) := by
  constructor
  · intro ⟨a, b⟩; simp [ProtocolFault, a, b]
  · intro h
    rcases h with h | h <;> simp [ProtocolFault, h]

/- RFC 9113 sections 8.1 and 8.6. 101 is refused, and so is a 1xx head
   with END_STREAM, from a client, or after the final head. -/
theorem switching_protocols_refused (c : Connection) (id : Nat) (e : Bool)
    (h : Ignored c .receive id (.headers e) = false) :
    Informational c id e 101 = ProtocolFault c id := by
  simp [Informational, h]

theorem informational_end_stream_malformed (c : Connection) (id st : Nat)
    (h : Ignored c .receive id (.headers true) = false) :
    Informational c id true st = ProtocolFault c id := by
  simp [Informational, h]

theorem informational_from_client_malformed (c : Connection) (id st : Nat) (e : Bool)
    (server : c.role = .server) (h : Ignored c .receive id (.headers e) = false) :
    Informational c id e st = ProtocolFault c id := by
  simp [Informational, h, server]

theorem informational_after_final_malformed (c : Connection) (id st : Nat) (e : Bool)
    (h : Ignored c .receive id (.headers e) = false)
    (live : (Lookup c id).state ≠ .idle ∧ RfcState (Lookup c id).state ≠ .closed)
    (final : (Lookup c id).recvPhase ≠ .initial) :
    Informational c id e st = ProtocolFault c id := by
  simp [Informational, h, live.1, live.2, final]

/- RFC 9113 section 8.1. A valid 1xx head is its own indication, and the
   stream still waits for its final response. -/
theorem informational_delivered (c : Connection) (id st : Nat)
    (h : Ignored c .receive id (.headers false) = false) (client : c.role = .client)
    (range : 100 ≤ st ∧ st ≤ 199) (not101 : st ≠ 101)
    (initial : (Lookup c id).recvPhase = .initial)
    (ok : FrameError c .receive id (.headers false) = none) :
    (Informational c id false st).1.events = [.informational id st] ∧
    ((Informational c id false st).2.streams id).recvPhase = .initial ∧
    ((Informational c id false st).2.streams id).responded = (Lookup c id).responded := by
  have lo : ¬ st < 100 := by omega
  have hi : ¬ 199 < st := by omega
  simp [Informational, h, client, lo, hi, not101, initial, ok, Put]

/- RFC 9113 sections 4.3 and 8.1. A block whose last CONTINUATION carries
   a 1xx head is that informational step; a promised request carrying one is
   a connection error. -/
theorem informational_block (c : Connection) (id st : Nat) (e : Bool) (dep : Option Nat)
    (open_ : c.block = some (.headers id e dep)) (other : dep ≠ some id) :
    Assemble c .receive id (.continuation (.informational st)) =
      Informational { c with block := none } id e st := by
  simp [Assemble, open_, Block.stream, Block.selfDependent, other]

theorem informational_promise_fails (c : Connection) (id p st : Nat)
    (open_ : c.block = some (.promise id p)) :
    Assemble c .receive id (.continuation (.informational st)) = Fail c .protocolError := by
  simp [Assemble, open_, Block.stream, Block.selfDependent]

/- RFC 9113 sections 5.1 through 5.4. Runs include idle turns, so progress
   is not obtained by excluding stalled executions from the transition system. -/
structure Run where
  state : Nat → Connection
  input : Nat → Input
  output : Nat → Output
  valid : ∀ n, Step (state n) (input n) (output n) (state (n + 1))

/- RFC 9113 sections 5.2.2 and 8.1. Enabledness means that a real Step
   with this action exists, not that the scheduler has already chosen it. -/
def Enabled (action : Connection → Input → Output → Connection → Prop) (c : Connection) : Prop :=
  ∃ i o c', Step c i o c' ∧ action c i o c'

/- RFC 9113 section 5.2.2. Weak fairness is an environmental assumption:
   an action continuously enabled from a point is eventually scheduled.
   The RFC requires timely processing to avoid deadlock, not a time bound. -/
def WeakFair (r : Run) (action : Connection → Input → Output → Connection → Prop) : Prop :=
  ∀ n, (∀ m, n ≤ m → Enabled action (r.state m)) →
    ∃ m, n ≤ m ∧ action (r.state m) (r.input m) (r.output m) (r.state (m + 1))

/- RFC 9113 sections 5.2.2 and 8.1. An outstanding content position or
   unanswered request is an obligation; reset/connection failure resolves it
   with an error, rather than pretending delivery or response occurred. -/
def PendingByte (id position : Nat) (c : Connection) : Prop :=
  c.failure = none ∧ (Lookup c id).failed = false ∧
    (Lookup c id).delivered ≤ position

/- RFC 9113 sections 5.4 and 8.1. The request obligation concerns the first
   response indication; completion of an unbounded response body needs further
   application assumptions and is not implied by receiving response headers. -/
def PendingRequest (id : Nat) (c : Connection) : Prop :=
  c.failure = none ∧ (Lookup c id).failed = false ∧
    (Lookup c id).requested = true ∧ (Lookup c id).responded = false

/- RFC 9113 sections 5.2.2, 5.4 and 8.1. Resolution is an action of Step,
   not a separate hand-written protocol machine. -/
def Resolves (pending : Connection → Prop) : Connection → Input → Output → Connection → Prop :=
  fun before _ _ after => pending before ∧ ¬ pending after

/- RFC 9113 sections 5.2.2 and 8.1. Readiness is stronger than scheduling
   fairness: the application permits reading, or the peer/application can
   respond, or an error/cancellation can be processed. It must be assumed
   separately; a silent peer and a stalled application are RFC-possible. -/
def Ready (r : Run) (pending : Connection → Prop) (start : Nat) : Prop :=
  ∀ n, start ≤ n → pending (r.state n) → Enabled (Resolves pending) (r.state n)

/- RFC 9113 sections 5.2.2, 5.4 and 8.1. Weak fairness plus continuous
   readiness suffices for eventual resolution, without any bounded delay. -/
theorem fair_resolution (r : Run) (pending : Connection → Prop) (start : Nat)
    (ready : Ready r pending start) (fair : WeakFair r (Resolves pending)) :
    ∃ n, start ≤ n ∧ ¬ pending (r.state n) := by
  classical
  apply Classical.byContradiction
  intro h
  have forever : ∀ n, start ≤ n → pending (r.state n) := by
    intro n hn
    exact Classical.byContradiction (fun absent => h ⟨n, hn, absent⟩)
  obtain ⟨n, hn, _, resolved⟩ := fair start (fun n hn => ready n hn (forever n hn))
  exact resolved (forever (n + 1) (by omega))

/- RFC 9113 sections 5.2.2, 5.4 and 6.9. This is content delivery or error,
   not per-byte acknowledgment. Fairness schedules a resolving delivery/error
   action; readiness requires read permission or an enabled error at every
   still-pending suffix. No claim follows from WINDOW_UPDATE alone. -/
theorem byte_eventually_resolved (r : Run) (id position start : Nat)
    (ready : Ready r (PendingByte id position) start)
    (fair : WeakFair r (Resolves (PendingByte id position))) :
    ∃ n, start ≤ n ∧ ((r.state n).failure.isSome = true ∨
      (Lookup (r.state n) id).failed = true ∨ position < (Lookup (r.state n) id).delivered) := by
  obtain ⟨n, hn, resolved⟩ := fair_resolution r _ start ready fair
  refine ⟨n, hn, ?_⟩
  cases hf : (r.state n).failure with
  | some e => exact Or.inl rfl
  | none =>
    right
    cases hs : (Lookup (r.state n) id).failed with
    | true => exact Or.inl rfl
    | false =>
      right
      have h : ¬ (Lookup (r.state n) id).delivered ≤ position := by
        intro hle
        exact resolved ⟨hf, hs, hle⟩
      omega

/- RFC 9113 sections 5.4 and 8.1. A response or error eventually resolves
   a request provided the peer/application continually permits a resolving
   response/error and those actions are weakly fair. RFC 9113 supplies no
   unconditional response guarantee for an uncooperative peer/application.
   The requested marker must persist, expressing that stream IDs are not reused. -/
theorem request_eventually_resolved (r : Run) (id start : Nat)
    (ready : Ready r (PendingRequest id) start)
    (fair : WeakFair r (Resolves (PendingRequest id)))
    (requested : ∀ n, start ≤ n → (Lookup (r.state n) id).requested = true) :
    ∃ n, start ≤ n ∧ ((r.state n).failure.isSome = true ∨
      (Lookup (r.state n) id).failed = true ∨ (Lookup (r.state n) id).responded = true) := by
  obtain ⟨n, hn, resolved⟩ := fair_resolution r _ start ready fair
  refine ⟨n, hn, ?_⟩
  cases hf : (r.state n).failure with
  | some e => exact Or.inl rfl
  | none =>
    right
    cases hs : (Lookup (r.state n) id).failed with
    | true => exact Or.inl rfl
    | false =>
      right
      cases hr : (Lookup (r.state n) id).responded with
      | true => rfl
      | false => exact False.elim (resolved ⟨hf, hs, requested n hn, hr⟩)

/- RFC 9113 sections 5.1 and 8.1. Updating delivery credit cannot change
   the delivered content position, even for an implicitly closed stream. -/
theorem lookup_put_delivered (c : Connection) (id : Nat) (s : Stream) :
    (Lookup (Put c id s) id).delivered = s.delivered := by
  have same : (Put c id s).streams id = s := by simp [Put]
  simp only [Lookup, same]
  split <;> split <;> rfl

/- RFC 9113 sections 5.2.2 and 8.1. A concrete fair action is draining the
   currently buffered content. It refers to the real input, not its outcome. -/
def Drain (id : Nat) : Connection → Input → Output → Connection → Prop :=
  fun c i _ _ => i = .deliver id ((Lookup c id).received - (Lookup c id).delivered)

/- RFC 9113 sections 5.2.2 and 8.1. A permitted drain delivers all current
   content without delivering padding or depending on further wire credit. -/
theorem drain_delivers (c : Connection) (id : Nat) (live : c.failure = none)
    (unfailed : (Lookup c id).failed = false)
    (waiting : (Lookup c id).delivered < (Lookup c id).received) :
    (Lookup (Advance c (.deliver id ((Lookup c id).received -
      (Lookup c id).delivered))).2 id).delivered = (Lookup c id).received := by
  have positive : 0 < (Lookup c id).received - (Lookup c id).delivered := by omega
  have sum : (Lookup c id).delivered +
      ((Lookup c id).received - (Lookup c id).delivered) = (Lookup c id).received := by omega
  simp [Advance, live, unfailed, positive, sum, lookup_put_delivered]

/- RFC 9113 sections 5.2.2 and 8.1. For an already received position,
   readiness here only asks that buffered content is retained until delivery
   or failure. Fairness is on the concrete drain input. This gives a delivery
   theorem without assuming fairness of an action defined by its success. -/
theorem fair_drain_delivers (r : Run) (id position start : Nat)
    (retained : ∀ n, start ≤ n → PendingByte id position (r.state n) →
      position < (Lookup (r.state n) id).received)
    (fair : WeakFair r (Drain id)) :
    ∃ n, start ≤ n ∧ ¬ PendingByte id position (r.state n) := by
  classical
  apply Classical.byContradiction
  intro absent
  have pending : ∀ n, start ≤ n → PendingByte id position (r.state n) := by
    intro n hn
    exact Classical.byContradiction (fun h => absent ⟨n, hn, h⟩)
  have enabled : ∀ n, start ≤ n → Enabled (Drain id) (r.state n) := by
    intro n hn
    let c := r.state n
    let i := Input.deliver id ((Lookup c id).received - (Lookup c id).delivered)
    exact ⟨i, (Advance c i).1, (Advance c i).2, rfl, rfl⟩
  obtain ⟨n, hn, chosen⟩ := fair start enabled
  have before := pending n hn
  have prior := before.2.2
  have received := retained n hn before
  have delivered := drain_delivers (r.state n) id before.1 before.2.1 (by omega)
  have step := r.valid n
  rw [show r.input n = .deliver id ((Lookup (r.state n) id).received -
    (Lookup (r.state n) id).delivered) from chosen] at step
  have next := congrArg Prod.snd step
  rw [next] at delivered
  dsimp only at delivered
  have after := pending (n + 1) (by omega)
  have bound := after.2.2
  omega

/- RFC 9113 sections 5.2.2 and 8.1. The fairness assumptions are necessary:
   the relation admits an idle run from any state, including pending work. -/
noncomputable def IdleRun (c : Connection) : Run where
  state := fun _ => c
  input := fun _ => .pause
  output := fun _ => {}
  valid := by
    intro n
    simp [Step, Advance]

/- RFC 9113 sections 5.2.2 and 8.1. Idle scheduling never resolves pending work. -/
theorem idle_has_no_progress (c : Connection) (pending : Connection → Prop) (h : pending c) :
    ∀ n, pending ((IdleRun c).state n) := by intro n; exact h

end Http2Spec
