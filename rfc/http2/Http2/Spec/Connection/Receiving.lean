import Http2.Spec.Connection

section

namespace Http2
open Violation

/-- §5.2.1, §7, §5.4, §6.9.3: DATA beyond the advertised windows MAY be
reported as FLOW_CONTROL_ERROR. The whole payload counts (§6.1: "The entire
DATA frame payload is included in flow control, including the Pad Length and
Padding fields"). The selected snapshot supplies the stream initial window;
the isolated check defaults to the largest possible value. `ReceiveAllowed`
compares all snapshots to protect in-flight data (§6.9.3). Empty END_STREAM
DATA is explicitly permitted even when the window is negative (§6.9.1). -/
def dataFlowViolations (c : Conn) (s len : Nat) (endStream : Bool := false)
    (view : Option Settings := none) : List Violation :=
  if len == 0 && endStream then [] else
  (if (len : Int) > c.recvConnWindow then [mayConn .flowControlExceeded .flowControlError]
   else []) ++
  (if (len : Int) >
      (((view.map (·.initialWindowSize)).getD c.localInitialWindowMax : Nat) : Int) +
        c.recvStreamDelta s then
     [mayStrm .flowControlExceeded s .flowControlError]
   else [])

/- RFC 9113 §6.9, verbatim:

   Flow control only applies to frames that are identified as being
   subject to flow control.  Of the frame types defined in this
   document, this includes only DATA frames.  Frames that are exempt
   from flow control MUST be accepted and processed, unless the receiver
   is unable to assign resources to handling the frame.  A receiver MAY
   respond with a stream error (Section 5.4.2) or connection error
   (Section 5.4.1) of type FLOW_CONTROL_ERROR if it is unable to accept
   a frame.
-/

/-- §6.9: a receiver unable to assign resources to a frame exempt from flow
control MAY refuse it with FLOW_CONTROL_ERROR. -/
def resourceViolations (env : Env) (t : FrameType) (s : Nat) : List Violation :=
  if env.resourcesExhausted then
    match t with
    | .data | .unknown _ => []
    | _ =>
      mayConn .cannotAssignResources .flowControlError ::
        (if s == 0 then [] else [mayStrm .cannotAssignResources s .flowControlError])
  else []

/- RFC 9113 §6.5.3, verbatim:

   If the sender of a SETTINGS frame does not receive an acknowledgment
   within a reasonable amount of time, it MAY issue a connection error
   (Section 5.4.1) of type SETTINGS_TIMEOUT.  In setting a timeout, some
   allowance needs to be made for processing delays at the peer; a
   timeout that is solely based on the round-trip time between endpoints
   might result in spurious errors.
-/

/-- §6.5.3: the SETTINGS_TIMEOUT connection error this endpoint MAY issue
once an acknowledgement of a SETTINGS frame it sent is overdue. -/
def timeoutViolations (env : Env) (c : Conn) : List Violation :=
  if env.settingsAckOverdue && !c.localPending.isEmpty then
    [mayConn .settingsTimeout .settingsTimeout]
  else []

/- RFC 9113 §5.1, verbatim:

      An endpoint that sends a RST_STREAM frame on a stream that is in
      the "open" or "half-closed (local)" state could receive any type
      of frame.  The peer might have sent or enqueued for sending these
      frames before processing the RST_STREAM frame.  An endpoint MUST
      minimally process and then discard any frames it receives in this
      state.  This means updating header compression state for HEADERS
      and PUSH_PROMISE frames.  Receiving a PUSH_PROMISE frame also
      causes the promised stream to become "reserved (remote)", even
      when the PUSH_PROMISE frame is received on a closed stream.
      Additionally, the content of DATA frames counts toward the
      connection flow-control window.
-/

/- RFC 9113 §5.4.2, verbatim:

   A RST_STREAM is the last frame that an endpoint can send on a stream.
   The peer that sends the RST_STREAM frame MUST be prepared to receive
   any frames that were sent or enqueued for sending by the remote peer.
   These frames can be ignored, except where they modify connection
   state (such as the state maintained for field section compression
   (Section 4.3) or flow control).

   Normally, an endpoint SHOULD NOT send more than one RST_STREAM frame
   for any stream.  However, an endpoint MAY send additional RST_STREAM
   frames if it receives frames on a closed stream after more than a
   round-trip time.  This behavior is permitted to deal with misbehaving
   implementations.

   To avoid looping, an endpoint MUST NOT send a RST_STREAM in response
   to a RST_STREAM frame.
-/

/-- §5.4: "The first stream error reported for a given stream prevents any
other errors on that stream from being reported"; §5.4.2: "an endpoint MAY
send additional RST_STREAM frames if it receives frames on a closed stream
after more than a round-trip time". Once this endpoint has sent RST_STREAM
on stream `s`, its stream errors are dropped, or only allowed once a
round-trip time has passed. -/
def afterStreamReported (env : Env) (c : Conn) (s : Nat) (vs : List Violation) :
    List Violation :=
  match c.streamState s with
  | .closed _ true _ =>
    vs.filterMap fun v =>
      if v.scope == .stream s then
        if env.rttSinceReset s then some { v with mandatory := false } else none
      else some v
  | _ => vs

/- RFC 9113 §6.4, verbatim:

   The RST_STREAM frame fully terminates the referenced stream and
   causes it to enter the "closed" state.  After receiving a RST_STREAM
   on a stream, the receiver MUST NOT send additional frames for that
   stream, except for PRIORITY.  However, after sending the RST_STREAM,
   the sending endpoint MUST be prepared to receive and process
   additional frames sent on the stream that might have been sent by the
   peer prior to the arrival of the RST_STREAM.
-/

/-- §6.4: "After receiving a RST_STREAM on a stream, the receiver MUST NOT
send additional frames for that stream, except for PRIORITY." A stream error
on a stream the peer reset cannot be sent as RST_STREAM, so it is not
required; it stays listed, so §5.4.1 ("An endpoint MAY choose to treat a
stream error as a connection error") still allows a connection error with its
code. `ReceiveAllowed` rules out the RST_STREAM itself. -/
def afterPeerReset (c : Conn) (s : Nat) (vs : List Violation) : List Violation :=
  if s != 0 && c.streams.resetReceived s then
    vs.map fun v => if v.scope == .stream s then { v with mandatory := false } else v
  else vs

/-- The rules that keep the connection-level state consistent: framing and
frame size, field block contiguity, stream identifiers, payload layout, the
preface, and field compression. §6.8: frames an endpoint discards after
GOAWAY "cannot be completely ignored", so these still apply to them. -/
def frameLevelViolations (c : Conn) (h : FrameHeader)
    (p : Bytes) (view : Option Settings := none) :
    List Violation :=
  sizeLimitViolations c h view ++ fieldBlockViolations c h ++ streamIdViolations h ++
    structuralViolations h p ++ prefaceViolations c h ++
    compressionViolations c (decodeFrame h p)

/-- §6.5.3: every rule a received frame breaks for one atomic settings
snapshot. All setting-dependent rules use the same snapshot. -/
def receiveViolationsAt (env : Env) (c : Conn) (h : FrameHeader)
    (p : Bytes) (view : Settings) : List Violation :=
  let t := FrameType.ofNat h.type
  let s := h.streamId
  let content : List Violation :=
    match decodeFrame h p with
    | some (.settings false ps) => settingsViolations c ps
    | some (.pushPromise _ _ _ promised _) => pushViolations c promised (some view)
    | some (.windowUpdate s inc) => windowUpdateViolations c s inc
    | some (.data s es _ _) => dataFlowViolations c s p.length es (some view)
    | _ => []
  afterPeerReset c s <| afterStreamReported env c s
    (frameLevelViolations c h p (some view) ++ stateViolations c t s (some view) ++ content ++
      resourceViolations env t s ++ timeoutViolations env c)

/-- §6.5.3: candidate violations across the still-possible settings
snapshots. `ReceiveAllowed` checks whole snapshots, not independent maxima. -/
def receiveViolations (env : Env) (c : Conn) (h : FrameHeader)
    (p : Bytes) : List Violation :=
  c.localViews.flatMap (receiveViolationsAt env c h p)

/-! ## What a receiver may do (§5.4, §6.8) -/

/- RFC 9113 §5.4, verbatim:

   HTTP/2 framing permits two classes of errors:

   *  An error condition that renders the entire connection unusable is
      a connection error.

   *  An error in an individual stream is a stream error.

   A list of error codes is included in Section 7.

   It is possible that an endpoint will encounter frames that would
   cause multiple errors.  Implementations MAY discover multiple errors
   during processing, but they SHOULD report at most one stream and one
   connection error as a result.

   The first stream error reported for a given stream prevents any other
   errors on that stream from being reported.  In comparison, the
   protocol permits multiple GOAWAY frames, though an endpoint SHOULD
   report just one type of connection error unless an error is
   encountered during graceful shutdown.  If this occurs, an endpoint
   MAY send an additional GOAWAY frame with the new error code, in
   addition to any prior GOAWAY that contained NO_ERROR.

   If an endpoint detects multiple different errors, it MAY choose to
   report any one of those errors.  If a frame causes a connection
   error, that error MUST be reported.  Additionally, an endpoint MAY
   use any applicable error code when it detects an error condition; a
   generic error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can
   always be used in place of more specific error codes.
-/

/-- The receiver's verdict on one frame. -/
inductive Response where
  /-- The frame is processed with this meaning (an unknown type is then
  discarded, §5.5). -/
  | accept (f : Frame)
  /-- §5.4.2: a stream error, sent as RST_STREAM on that stream. -/
  | streamError (streamId : Nat) (code : ErrorCode)
  /-- §5.4.1: a connection error: optionally GOAWAY, then the TCP connection
  is closed. -/
  | connectionError (code : ErrorCode)
  /-- §5.4: one stream error and one connection error may both be reported
  for a frame that violates rules of both scopes. -/
  | streamAndConnectionError (streamId : Nat) (streamCode connectionCode : ErrorCode)
  /-- §6.8: after sending GOAWAY, "the sender can discard frames for streams
  initiated by the receiver with identifiers higher than the identified last
  stream"; §5.4.2: frames on a stream this endpoint reset "can be ignored,
  except where they modify connection state". The field block it carries is
  still decompressed and a DATA frame still counts against the connection
  window. -/
  | discard
  deriving DecidableEq, Repr

/- RFC 9113 §5.4, verbatim:

   If an endpoint detects multiple different errors, it MAY choose to
   report any one of those errors.  If a frame causes a connection
   error, that error MUST be reported.  Additionally, an endpoint MAY
   use any applicable error code when it detects an error condition; a
   generic error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can
   always be used in place of more specific error codes.
-/

/-- §5.4: "an endpoint MAY use any applicable error code when it detects an
error condition; a generic error code (such as PROTOCOL_ERROR or
INTERNAL_ERROR) can always be used in place of more specific error codes." -/
def substitutes (required sent : ErrorCode) : Bool :=
  sent == required || sent == .protocolError || sent == .internalError

/-- The stream table after a received frame's own transition (§5.1), before
any response to it. -/
def streamsAfterFrame (ss : Streams) : Option Frame → Streams
  | some f => ss.onRecv f
  | none => ss

/- RFC 9113 §5.4, verbatim:

   The first stream error reported for a given stream prevents any other
   errors on that stream from being reported.  In comparison, the
   protocol permits multiple GOAWAY frames, though an endpoint SHOULD
   report just one type of connection error unless an error is
   encountered during graceful shutdown.  If this occurs, an endpoint
   MAY send an additional GOAWAY frame with the new error code, in
   addition to any prior GOAWAY that contained NO_ERROR.
-/

/-- §5.4.2, §6.4: whether a stream error can be reported as RST_STREAM.
Connection errors are checked separately so both scopes can be reported. -/
def CanReportStream (c : Conn) (h : FrameHeader) (decoded : Option Frame)
    (vs : List Violation) (s : Nat) (code : ErrorCode) : Prop :=
  FrameType.ofNat h.type ≠ .rstStream ∧
  (∃ v ∈ vs, v.scope = .stream s ∧ substitutes v.code code = true) ∧
  (streamsAfterFrame c.streams decoded).state s ≠ .idle ∧
  c.streams.resetReceived s = false ∧
  (code = .refusedStream → s ∉ c.processedStreams)

/- RFC 9113 §5.4.1, verbatim:

   An endpoint can end a connection at any time.  In particular, an
   endpoint MAY choose to treat a stream error as a connection error.
   Endpoints SHOULD send a GOAWAY frame when ending a connection,
   providing that circumstances permit it.
-/

/- RFC 9113 §5.4, verbatim:

   If an endpoint detects multiple different errors, it MAY choose to
   report any one of those errors.  If a frame causes a connection
   error, that error MUST be reported.  Additionally, an endpoint MAY
   use any applicable error code when it detects an error condition; a
   generic error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can
   always be used in place of more specific error codes.
-/

/-- §5.4, §5.4.1, §5.4.2, §6.4, §6.8: the responses a receiver in state `c`
may give to a frame with header `h` and payload `p` (as split from the input
by `parseHeader`).

* The frame may be accepted only when it breaks no MUST rule.
* "If a frame causes a connection error, that error MUST be reported": when a
  required connection error exists, the response is a connection error whose
  code is applicable to a detected error (or a frame §6.8 lets
  this endpoint discard is discarded; see below).
* "If an endpoint detects multiple different errors, it MAY choose to report
  any one of those errors": otherwise any listed error may be reported, and
  §5.4.1 "An endpoint MAY choose to treat a stream error as a connection
  error".
* §5.4.2 "To avoid looping, an endpoint MUST NOT send a RST_STREAM in
  response to a RST_STREAM frame."
* §6.4 "RST_STREAM frames MUST NOT be sent for a stream in the "idle"
  state": a stream error on a stream that is still idle after the frame (a
  PRIORITY frame of the wrong length, a frame of unknown type that is too
  large) cannot be sent as RST_STREAM; since the error must still be
  reported, it is reported as a connection error (§5.4.1).
* §6.4 "After receiving a RST_STREAM on a stream, the receiver MUST NOT send
  additional frames for that stream, except for PRIORITY": no stream error is
  sent on a stream the peer reset (`afterPeerReset` makes its stream errors
  optional, so a connection error or no error report remains).
* §6.8: a frame on a stream this endpoint may discard may be discarded,
  unless it breaks a required connection-level rule (`frameLevelViolations`).
* §5.4.2: "The peer that sends the RST_STREAM frame MUST be prepared to
  receive any frames that were sent or enqueued for sending by the remote
  peer. These frames can be ignored, except where they modify connection
  state". A frame on a stream this endpoint reset (`Conn.resetSent`) may be
  discarded on the same terms. With §5.4 ("The first stream error reported for
  a given stream prevents any other errors on that stream from being
  reported"), that is the only response to such a frame that breaks only
  rules of its stream, as a padded DATA frame with no Pad Length octet does.
-/
def ReceiveAllowedAt (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (view : Settings) (r : Response) : Prop :=
  let vs := receiveViolationsAt env c h p view
  let decoded := decodeFrame h p
  match r with
  | .accept f => c.discardable h.streamId = false ∧
      (∀ v ∈ vs, v.mandatory = false) ∧ decoded = some f
  | .streamError s code =>
    (∀ v ∈ vs, v.mandatory = true → v.scope ≠ .connection) ∧
    CanReportStream c h decoded vs s code
  | .connectionError code =>
    ∃ v ∈ vs, substitutes v.code code = true
  | .streamAndConnectionError s streamCode connectionCode =>
    CanReportStream c h decoded vs s streamCode ∧
    (∃ v ∈ vs, v.scope = .connection) ∧
    (∃ v ∈ vs, substitutes v.code connectionCode = true)
  | .discard =>
    (c.discardable h.streamId = true ∨ c.resetSent h.streamId = true) ∧
    ∀ v ∈ frameLevelViolations c h p (some view),
      v.mandatory = true → v.scope ≠ .connection

/-- §6.5.3, §6.9.3: acceptance requires one common possible settings
snapshot. An error report must be justified for every possible snapshot,
so an unacknowledged reduction cannot reject legal in-flight traffic.
Snapshots remain correlated across frames through `Conn.observeSettings`. -/
def ReceiveAllowed (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (r : Response) : Prop :=
  match r with
  | .accept _ | .discard =>
    ∃ view ∈ c.localViews, ReceiveAllowedAt env c h p view r
  | _ => c.localViews ≠ [] ∧
    ∀ view ∈ c.localViews, ReceiveAllowedAt env c h p view r

/-- §6.5.3: preserve every settings history consistent with an accepted
frame by retaining the least compatible prefix and all later prefixes.
The peer may advance settings before the next frame, never undo them.
Rejected input is not evidence of conforming peer progress. -/
def Conn.observeSettings (env : Env) (c : Conn)
    (h : FrameHeader) (p : Bytes) (r : Response) : Conn :=
  let compatible (view : Settings) : Bool :=
    match r with
    | .accept _ => (receiveViolationsAt env c h p view).all (fun v => !v.mandatory)
    | .discard => (frameLevelViolations c h p (some view)).all
        (fun v => !(v.mandatory && v.scope == .connection))
    | _ => true
  { c with localObserved := c.localObserved + c.localViews.findIdx compatible }

/- RFC 9113 §5.1, verbatim:

      An endpoint MUST NOT send any type of frame other than HEADERS,
      RST_STREAM, or PRIORITY in this state.

      An endpoint MUST NOT send any type of frame other than RST_STREAM,
      WINDOW_UPDATE, or PRIORITY in this state.

   half-closed (local):  A stream that is in the "half-closed (local)"
      state cannot be used for sending frames other than WINDOW_UPDATE,
      PRIORITY, and RST_STREAM.

      An endpoint MUST NOT send frames other than PRIORITY on a closed
      stream.  An endpoint MAY treat receipt of any other type of frame
      on a closed stream as a connection error (Section 5.4.1) of type
      STREAM_CLOSED, except as noted below.
-/
/- RFC 9113 §6.4, verbatim:

   RST_STREAM frames MUST NOT be sent for a stream in the "idle" state.
   If a RST_STREAM frame identifying an idle stream is received, the
   recipient MUST treat this as a connection error (Section 5.4.1) of
   type PROTOCOL_ERROR.
-/

/-- §5.1: whether the state of stream `s` allows sending a frame of type `t`
(PRIORITY is allowed in every state; CONTINUATION follows its field block).
"An endpoint MUST NOT send frames other than PRIORITY on a closed stream."
The RST_STREAM that reports a stream error in a received frame (for example
§6.1 STREAM_CLOSED for DATA on a closed stream) is governed by
`ReceiveAllowed` and `ResponseFrames`, not by this table. -/
def stateAllowsSend (st : StreamState) (t : FrameType) : Bool :=
  match t with
  | .priority | .continuation | .unknown _ => true
  | _ =>
    match st with
    | .idle => t == .headers
    | .reservedLocal => t == .headers || t == .rstStream
    | .reservedRemote => t == .rstStream || t == .windowUpdate
    | .open => true
    | .halfClosedLocal => t == .windowUpdate || t == .rstStream
    | .halfClosedRemote => true
    | .closed .. => false
/- RFC 9113 §6.9.1, verbatim:

   Two flow-control windows are applicable: the stream flow-control
   window and the connection flow-control window.  The sender MUST NOT
   send a flow-controlled frame with a length that exceeds the space
   available in either of the flow-control windows advertised by the
   receiver.  Frames with zero length with the END_STREAM flag set (that
   is, an empty DATA frame) MAY be sent if there is no available space
   in either flow-control window.
-/

/-- §6.9.1, §6.9.2: whether a flow-controlled frame of `len` octets fits both
send windows; the stream window is the peer's SETTINGS_INITIAL_WINDOW_SIZE
plus the stream's delta. "Frames with zero length with the END_STREAM flag
set (that is, an empty DATA frame) MAY be sent if there is no available space
in either flow-control window." A negative window allows nothing else
(§6.9.2). -/
def fitsWindows (c : Conn) (s len : Nat) (endStream : Bool) : Bool :=
  (len == 0 && endStream) ||
    (!c.sendStreamBlocked s && decide ((len : Int) ≤ c.sendConnWindow) &&
      decide ((len : Int) ≤ (c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s))

/- RFC 9113 §6.8, verbatim:

   An endpoint MAY send multiple GOAWAY frames if circumstances change.
   For instance, an endpoint that sends GOAWAY with NO_ERROR during
   graceful shutdown could subsequently encounter a condition that
   requires immediate termination of the connection.  The last stream
   identifier from the last GOAWAY frame received indicates which
   streams could have been acted upon.  Endpoints MUST NOT increase the
   value they send in the last stream identifier, since the peers might
   already have retried unprocessed requests on another connection.
-/

/-- §6.8: the Last-Stream-ID rules for a GOAWAY this endpoint sends, on its
own or for a connection error: a 31-bit value, never above the value of an
earlier GOAWAY ("Endpoints MUST NOT increase the value they send in the last
stream identifier"), and never below a peer stream this endpoint has
actually processed at the application layer. -/
def goawayLastViolations (c : Conn) (last : Nat) : List SendRule :=
  (if last > maxStreamId then [.streamIdRange] else []) ++
    (match c.lastGoawaySent with
     | some prev => if last > prev then [.goawayIncrease] else []
     | none => []) ++
    (if last < c.lastPeerStreamProcessed then [.goawayBelowProcessed] else [])

/- RFC 9113 §8.7, verbatim:

   A server MUST NOT indicate that a stream has not been processed
   unless it can guarantee that fact.  If frames that are on a stream
   are passed to the application layer for any stream, then
   REFUSED_STREAM MUST NOT be used for that stream, and a GOAWAY frame
   MUST include a stream identifier that is greater than or equal to the
   given stream identifier.
-/

/- RFC 9113 §6.8, verbatim:

   Once the GOAWAY is sent, the sender will ignore frames sent on
   streams initiated by the receiver if the stream has an identifier
   higher than the included last stream identifier.  Receivers of a
   GOAWAY frame MUST NOT open additional streams on the connection,
   although a new connection can be established for new streams.
-/
/- RFC 9113 §5.1.2, verbatim:

   Endpoints MUST NOT exceed the limit set by their peer.  An endpoint
   that receives a HEADERS frame that causes its advertised concurrent
   stream limit to be exceeded MUST treat this as a stream error
   (Section 5.4.2) of type PROTOCOL_ERROR or REFUSED_STREAM.  The choice
   of error code determines whether the endpoint wishes to enable
   automatic retry (see Section 8.7 for details).
-/
/- RFC 9113 §6.6, verbatim:

   PUSH_PROMISE frames MUST only be sent on a peer-initiated stream that
   is in either the "open" or "half-closed (remote)" state.  The stream
   identifier of a PUSH_PROMISE frame indicates the stream it is
   associated with.  If the Stream Identifier field specifies the value
   0x00, a recipient MUST respond with a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.

   PUSH_PROMISE MUST NOT be sent if the SETTINGS_ENABLE_PUSH setting of
   the peer endpoint is set to 0.  An endpoint that has set this setting
   and has received acknowledgment MUST treat the receipt of a
   PUSH_PROMISE frame as a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.
-/
/- RFC 9113 §5.1.1, verbatim:

   The identifier of a newly established stream MUST be numerically
   greater than all streams that the initiating endpoint has opened or
   reserved.  This governs streams that are opened using a HEADERS frame
   and streams that are reserved using PUSH_PROMISE.  An endpoint that
   receives an unexpected stream identifier MUST respond with a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.7, verbatim:

   Receivers of a PING frame that does not include an ACK flag MUST send
   a PING frame with the ACK flag set in response, with an identical
   frame payload.  PING responses SHOULD be given higher priority than
   any other frame.
-/
/- RFC 9113 §6.5.3, verbatim:

   The values in the SETTINGS frame MUST be processed in the order they
   appear, with no other frame processing between values.  Unsupported
   settings MUST be ignored.  Once all values have been processed, the
   recipient MUST immediately emit a SETTINGS frame with the ACK flag
   set.  Upon receiving a SETTINGS frame with the ACK flag set, the
   sender of the altered settings can rely on the values from the oldest
   unacknowledged SETTINGS frame having been applied.
-/

/-- Every send rule a frame `f` breaks when sent in state `c`. -/
def sendViolations (c : Conn) (f : Frame) : List SendRule :=
  let t := f.frameType
  let s := f.streamId
  let st := c.streamState s
  let general : List SendRule :=
    (if c.closed then [.connectionClosed] else []) ++
    (if f.payload.length > c.peerSettings.maxFrameSize || f.payload.length ≥ 2 ^ 24 then
       [.frameTooLarge] else []) ++
    (if s > maxStreamId then [.streamIdRange] else []) ++
    (match c.sendBlock with
     | some (b, _) => if t == .continuation && s == b then [] else [.fieldBlockOrder]
     | none => if t == .continuation then [.fieldBlockOrder] else []) ++
    (match t with
     | .data | .headers | .priority | .rstStream | .pushPromise | .continuation =>
       if s == 0 then [.streamIdZero] else []
     | _ => []) ++
    (if s != 0 && !stateAllowsSend st t then [.stateForbids] else []) ++
    -- §6.4, §5.4.2: unknown extensions do not bypass reset finality.
    -- CONTINUATION still completes the logically earlier field block (§5.1).
    (match t with
     | .unknown _ =>
       if c.streams.resetReceived s ||
           (match st with | .closed _ true _ => true | _ => false) then [.stateForbids]
       else []
     | _ => []) ++
    -- §6.8: application responses cannot contradict our advertised cutoff.
    (if c.discardable s && (t == .headers || t == .data) then [.afterGoaway] else []) ++
    -- §3.4, §6.5: the preface SETTINGS comes first.
    (if !c.prefaceSent && !(match f with | .settings false _ => true | _ => false) then
       [.prefaceFirst] else []) ++
    -- §6.5.3: an owed SETTINGS acknowledgement goes out immediately, once the
    -- preface is sent and outside a field block of this endpoint (§4.3).
    (if c.prefaceSent && !c.settingsToAck.isEmpty && c.sendBlock.isNone &&
        !(match f with | .settings true _ => true | _ => false) then
       [.settingsAckNotImmediate] else [])
  let specific : List SendRule :=
    match f with
    | .data s es pad _ =>
      padSendViolations pad ++
        (if fitsWindows c s f.payload.length es then [] else [.flowControl])
    | .headers s _ _ pad pri _ =>
      padSendViolations pad ++
        (match pri with | some p => prioritySendViolations p | none => []) ++
        (match st with
         | .idle =>
           (if c.role == .client && Role.client.initiates s then [] else [.badNewStream]) ++
             (if c.goawayReceived then [.afterGoaway] else []) ++
             (match c.peerSettings.maxConcurrentStreams with
              | some n => if c.streams.activeCount c.role + 1 > n then [.concurrencyLimit] else []
              | none => [])
         | .reservedLocal =>
           -- §5.1: this HEADERS opens the stream in half-closed (remote).
           (if c.goawayReceived then [.afterGoaway] else []) ++
             (match c.peerSettings.maxConcurrentStreams with
              | some n => if c.streams.activeCount c.role + 1 > n then [.concurrencyLimit] else []
              | none => [])
         | _ => [])
    | .priority _ p => prioritySendViolations p
    | .rstStream s code =>
      (if code.valid then [] else [.errorCodeRange]) ++
        (if code == .refusedStream && c.processedStreams.contains s then
           [.refusedAfterProcessing] else [])
    | .settings ack ps =>
      if ack then
        (if ps.isEmpty && !c.settingsToAck.isEmpty then [] else [.settingsAck])
      else ps.flatMap (settingSendViolations c.role)
    | .pushPromise s _ pad promised _ =>
      padSendViolations pad ++
        (if c.role == .server then [] else [.pushFromClient]) ++
        (if c.peerSettings.enablePush == 0 then [.pushDisabled] else []) ++
        (if Role.client.initiates s && (st == .open || st == .halfClosedRemote) then []
         else [.pushBadStream]) ++
        (if Role.server.initiates promised && c.streamState promised == .idle then []
         else [.pushBadPromisedId])
    | .ping ack d =>
      (if d.length != 8 then [.pingLength] else []) ++
        (if ack && !c.pendingPingAcks.contains d then [.pingAck] else [])
    | .goaway last code _ =>
      goawayLastViolations c last ++ (if code.valid then [] else [.errorCodeRange])
    | .windowUpdate _ inc =>
      if inc == 0 || inc > maxWindow then [.incrementRange] else []
    | .continuation .. => []
    | .unknown ty fl _ _ =>
      if ty < 256 && fl < 256 && (match FrameType.ofNat ty with | .unknown _ => true | _ => false)
      then [] else [.unknownRange]
  general ++ specific

/- RFC 9113 §4.3.1, verbatim:

   Once an endpoint acknowledges a change to SETTINGS_HEADER_TABLE_SIZE
   that reduces the maximum below the current size of the dynamic table,
   its HPACK encoder MUST start the next field block with a Dynamic
   Table Size Update instruction that sets the dynamic table to a size
   that is less than or equal to the reduced maximum; see Section 4.2 of
   [COMPRESSION].  An endpoint MUST treat a field block that follows an
   acknowledgment of the reduction to the maximum dynamic table size as
   a connection error (Section 5.4.1) of type COMPRESSION_ERROR if it
   does not start with a conformant Dynamic Table Size Update
   instruction.
-/

/- RFC 7541 §2, verbatim:

   This specification does not describe a specific algorithm for an
   encoder.  Instead, it defines precisely how a decoder is expected to
   operate, allowing encoders to produce any encoding that this
   definition permits.
-/

/-- §4.3, §4.3.1: a field block this endpoint sends is one RFC 7541 lets an
encoder in the encoding context send (`Hpack.EncoderAllowed`). That relation
holds the §4.3.1 rules on the encoder: the block starts with the Dynamic
Table Size Update an acknowledged reduction calls for (`Hpack.PendingMet`,
set by `acknowledgeTableSizes`), and every size it declares is at most the
maximum the peer set and this endpoint acknowledged (`Hpack.step`). The
fragments of a block not yet complete must be the start of such a block. -/
def SendCompressionValid (c : Conn) (f : Frame) : Prop :=
  match f.fragment with
  | none => True
  | some fragment =>
    let block := c.sendPrefix f ++ fragment
    if f.endsBlock then ∃ hs x', Hpack.EncoderAllowed c.encoder hs block x'
    else ∃ suffix hs x', Hpack.EncoderAllowed c.encoder hs (block ++ suffix) x'

/-- §4, §6: a frame this endpoint may send now, including actual HPACK
validity rather than an unconstrained encoder verdict. -/
def SendValid (c : Conn) (f : Frame) : Prop :=
  sendViolations c f = [] ∧ SendCompressionValid c f

/- RFC 9113 §3.4, verbatim:

   That is, the connection preface starts with the string "PRI *
   HTTP/2.0\r\n\r\nSM\r\n\r\n".  This sequence MUST be followed by a
   SETTINGS frame (Section 6.5), which MAY be empty.  The client sends
   the client connection preface as the first application data octets of
   a connection.
-/

/-- The octets a sender may emit on its own as one frame: the encoding of a
frame it may send, preceded by the 24 magic octets when it is the client's
first frame (§3.4: "The client sends the client connection preface as the
first application data octets of a connection"). -/
def Emits (c : Conn) (bs : Bytes) : Prop :=
  ∃ f, SendValid c f ∧
    bs = (if c.role == .client && !c.prefaceSent then clientMagic else []) ++ encode f


end Http2

end
