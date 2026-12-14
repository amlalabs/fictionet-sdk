import HpackReference
import Http2.Spec.Core

section

namespace Http2
open Violation

/-! ## Stream states (§5.1, §5.1.1) -/

/- RFC 9113 §5.1, verbatim:

   closed:  The "closed" state is the terminal state.

      A stream enters the "closed" state after an endpoint both sends
      and receives a frame with an END_STREAM flag set.  A stream also
      enters the "closed" state after an endpoint either sends or
      receives a RST_STREAM frame.

      An endpoint MUST NOT send frames other than PRIORITY on a closed
      stream.  An endpoint MAY treat receipt of any other type of frame
      on a closed stream as a connection error (Section 5.4.1) of type
      STREAM_CLOSED, except as noted below.

      An endpoint that sends a frame with the END_STREAM flag set or a
      RST_STREAM frame might receive a WINDOW_UPDATE or RST_STREAM frame
      from its peer in the time before the peer receives and processes
      the frame that closes the stream.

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

      An endpoint can perform this minimal processing for all streams
      that are in the "closed" state.  Endpoints MAY use other signals
      to detect that a peer has received the frames that caused the
      stream to enter the "closed" state and treat receipt of any frame
      other than PRIORITY as a connection error (Section 5.4.1) of type
      PROTOCOL_ERROR.  Endpoints can use frames that indicate that the
      peer has received the closing signal to drive this.  Endpoints
      SHOULD NOT use timers for this purpose.  For example, an endpoint
      that sends a SETTINGS frame after closing a stream can safely
      treat receipt of a DATA frame on that stream as an error after
      receiving an acknowledgment of the settings.  Other things that
      might be used are PING frames, receiving data on streams that were
      created after closing the stream, or responses to requests created
      after closing the stream.
-/

/-- §5.1: how a closed stream was closed, as far as the rules for frames
received on it differ. -/
inductive ClosedBy where
  /-- This endpoint sent RST_STREAM. `peerMaySend` holds when the stream was
  open or half-closed (local) at that time. §5.1: the endpoint then "could
  receive any type of frame" sent before the peer processed the RST_STREAM
  and "MUST minimally process and then discard" them; §6.6: it "MUST handle
  PUSH_PROMISE frames that might have been created before the RST_STREAM
  frame is received and processed". From any other state, §5.1: it "might
  receive a WINDOW_UPDATE or RST_STREAM frame from its peer in the time
  before the peer receives and processes the frame that closes the
  stream". -/
  | localReset (peerMaySend : Bool)
  /-- This endpoint's END_STREAM closed the stream (sent on a half-closed
  (remote) stream). §5.1: it "might receive a WINDOW_UPDATE or RST_STREAM
  frame" sent before the peer processed it. -/
  | localEndStream
  /-- The peer's frame closed the stream: its END_STREAM on a half-closed
  (local) stream, its END_STREAM on HEADERS that opened a reserved (remote)
  stream, or its RST_STREAM. `localEndStreamSent` holds when this endpoint
  had sent END_STREAM on the stream (it was half-closed (local)). §5.1: "An
  endpoint that sends a frame with the END_STREAM flag set ... might receive
  a WINDOW_UPDATE or RST_STREAM frame from its peer in the time before the
  peer receives and processes the frame that closes the stream": the peer
  may have sent its END_STREAM from its own open state and then, from
  half-closed (local), a RST_STREAM, before it processed this endpoint's
  END_STREAM. -/
  | peerClosed (localEndStreamSent : Bool)
  /-- §5.1.1: the stream never left the idle state and was closed when a
  stream with a higher identifier of the same initiator was opened or
  reserved: "an endpoint may skip a stream identifier, with the effect being
  that the skipped stream is immediately closed". -/
  | skipped
  deriving DecidableEq, Repr

/- RFC 9113 §5.1, verbatim:

   Streams have the following states:

   idle:  All streams start in the "idle" state.

      The following transitions are valid from this state:

      *  Sending a HEADERS frame as a client, or receiving a HEADERS
         frame as a server, causes the stream to become "open".  The
         stream identifier is selected as described in Section 5.1.1.
         The same HEADERS frame can also cause a stream to immediately
         become "half-closed".

      *  Sending a PUSH_PROMISE frame on another stream reserves the
         idle stream that is identified for later use.  The stream state
         for the reserved stream transitions to "reserved (local)".
         Only a server may send PUSH_PROMISE frames.

      *  Receiving a PUSH_PROMISE frame on another stream reserves an
         idle stream that is identified for later use.  The stream state
         for the reserved stream transitions to "reserved (remote)".
         Only a client may receive PUSH_PROMISE frames.

      *  Note that the PUSH_PROMISE frame is not sent on the idle stream
         but references the newly reserved stream in the Promised Stream
         ID field.

      *  Opening a stream with a higher-valued stream identifier causes
         the stream to transition immediately to a "closed" state; note
         that this transition is not shown in the diagram.

      Receiving any frame other than HEADERS or PRIORITY on a stream in
      this state MUST be treated as a connection error (Section 5.4.1)
      of type PROTOCOL_ERROR.  If this stream is initiated by the
      server, as described in Section 5.1.1, then receiving a HEADERS
      frame MUST also be treated as a connection error (Section 5.4.1)
      of type PROTOCOL_ERROR.

   reserved (local):  A stream in the "reserved (local)" state is one
      that has been promised by sending a PUSH_PROMISE frame.  A
      PUSH_PROMISE frame reserves an idle stream by associating the
      stream with an open stream that was initiated by the remote peer
      (see Section 8.4).

      In this state, only the following transitions are possible:

      *  The endpoint can send a HEADERS frame.  This causes the stream
         to open in a "half-closed (remote)" state.

      *  Either endpoint can send a RST_STREAM frame to cause the stream
         to become "closed".  This releases the stream reservation.

      An endpoint MUST NOT send any type of frame other than HEADERS,
      RST_STREAM, or PRIORITY in this state.

      A PRIORITY or WINDOW_UPDATE frame MAY be received in this state.
      Receiving any type of frame other than RST_STREAM, PRIORITY, or
      WINDOW_UPDATE on a stream in this state MUST be treated as a
      connection error (Section 5.4.1) of type PROTOCOL_ERROR.

   reserved (remote):  A stream in the "reserved (remote)" state has
      been reserved by a remote peer.

      In this state, only the following transitions are possible:

      *  Receiving a HEADERS frame causes the stream to transition to
         "half-closed (local)".

      *  Either endpoint can send a RST_STREAM frame to cause the stream
         to become "closed".  This releases the stream reservation.

      An endpoint MUST NOT send any type of frame other than RST_STREAM,
      WINDOW_UPDATE, or PRIORITY in this state.

      Receiving any type of frame other than HEADERS, RST_STREAM, or
      PRIORITY on a stream in this state MUST be treated as a connection
      error (Section 5.4.1) of type PROTOCOL_ERROR.

   open:  A stream in the "open" state may be used by both peers to send
      frames of any type.  In this state, sending peers observe
      advertised stream-level flow-control limits (Section 5.2).

      From this state, either endpoint can send a frame with an
      END_STREAM flag set, which causes the stream to transition into
      one of the "half-closed" states.  An endpoint sending an
      END_STREAM flag causes the stream state to become "half-closed
      (local)"; an endpoint receiving an END_STREAM flag causes the
      stream state to become "half-closed (remote)".

      Either endpoint can send a RST_STREAM frame from this state,
      causing it to transition immediately to "closed".

   half-closed (local):  A stream that is in the "half-closed (local)"
      state cannot be used for sending frames other than WINDOW_UPDATE,
      PRIORITY, and RST_STREAM.

      A stream transitions from this state to "closed" when a frame is
      received with the END_STREAM flag set or when either peer sends a
      RST_STREAM frame.

      An endpoint can receive any type of frame in this state.
      Providing flow-control credit using WINDOW_UPDATE frames is
      necessary to continue receiving flow-controlled frames.  In this
      state, a receiver can ignore WINDOW_UPDATE frames, which might
      arrive for a short period after a frame with the END_STREAM flag
      set is sent.

      PRIORITY frames can be received in this state.

   half-closed (remote):  A stream that is "half-closed (remote)" is no
      longer being used by the peer to send frames.  In this state, an
      endpoint is no longer obligated to maintain a receiver flow-
      control window.

      If an endpoint receives additional frames, other than
      WINDOW_UPDATE, PRIORITY, or RST_STREAM, for a stream that is in
      this state, it MUST respond with a stream error (Section 5.4.2) of
      type STREAM_CLOSED.

      A stream that is "half-closed (remote)" can be used by the
      endpoint to send frames of any type.  In this state, the endpoint
      continues to observe advertised stream-level flow-control limits
      (Section 5.2).

      A stream can transition from this state to "closed" by sending a
      frame with the END_STREAM flag set or when either peer sends a
      RST_STREAM frame.

   closed:  The "closed" state is the terminal state.
-/

/-- §5.1: the states of a stream in one endpoint's view. `closed` records
how it closed, whether this endpoint has sent RST_STREAM on it (§5.4: "The
first stream error reported for a given stream prevents any other errors on
that stream from being reported"; §5.4.2: "A RST_STREAM is the last frame
that an endpoint can send on a stream"), and whether this endpoint knows the
peer processed the frame that closed it (§5.1: "Endpoints MAY use other
signals to detect that a peer has received the frames that caused the stream
to enter the closed state"). -/
inductive StreamState where
  | idle
  | reservedLocal
  | reservedRemote
  | «open»
  | halfClosedLocal
  | halfClosedRemote
  | closed (by_ : ClosedBy) (resetSent : Bool) (peerSawClose : Bool)
  deriving DecidableEq, Repr

/- RFC 9113 §5.1.1, verbatim:

   Streams are identified by an unsigned 31-bit integer.  Streams
   initiated by a client MUST use odd-numbered stream identifiers; those
   initiated by the server MUST use even-numbered stream identifiers.  A
   stream identifier of zero (0x00) is used for connection control
   messages; the stream identifier of zero cannot be used to establish a
   new stream.
-/

/-- §5.1.1: the endpoint that initiates stream `s`: odd identifiers are the
client's, even identifiers the server's. -/
def initiatorOf (s : Nat) : Role := if s % 2 == 1 then .client else .server

/- RFC 9113 §5.1.1, verbatim:

   The identifier of a newly established stream MUST be numerically
   greater than all streams that the initiating endpoint has opened or
   reserved.  This governs streams that are opened using a HEADERS frame
   and streams that are reserved using PUSH_PROMISE.  An endpoint that
   receives an unexpected stream identifier MUST respond with a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.

   Stream identifiers cannot be reused.  Long-lived connections can
   result in an endpoint exhausting the available range of stream
   identifiers.  A client that is unable to establish a new stream
   identifier can establish a new connection for new streams.  A server
   that is unable to establish a new stream identifier can send a GOAWAY
   frame so that the client is forced to open a new connection for new
   streams.
-/

/-- One endpoint's view of all streams of a connection. A stream that has
never left the idle state through its own transition has `used = none`; its
state follows from §5.1.1 (`Streams.state`). -/
structure Streams where
  /-- §5.1.1: the highest identifier the client has opened (0: none). -/
  maxClient : Nat
  /-- §5.1.1: the highest identifier the server has opened or reserved
  (0: none). -/
  maxServer : Nat
  /-- The state of each stream that has left the idle state. -/
  used : Nat → Option StreamState
  /-- §6.4: this endpoint has received a RST_STREAM on the stream ("After
  receiving a RST_STREAM on a stream, the receiver MUST NOT send additional
  frames for that stream, except for PRIORITY"). -/
  resetReceived : Nat → Bool

/-- §5.1: "All streams start in the idle state." -/
def Streams.init : Streams := ⟨0, 0, fun _ => none, fun _ => false⟩

/-- The highest identifier initiator `r` has used. -/
def Streams.maxOf (ss : Streams) : Role → Nat
  | .client => ss.maxClient
  | .server => ss.maxServer

/- RFC 9113 §5.1, verbatim:

      *  Opening a stream with a higher-valued stream identifier causes
         the stream to transition immediately to a "closed" state; note
         that this transition is not shown in the diagram.
-/
/- RFC 9113 §5.1.1, verbatim:

   A HEADERS frame will transition the client-initiated stream
   identified by the stream identifier in the frame header from "idle"
   to "open".  A PUSH_PROMISE frame will transition the server-initiated
   stream identified by the Promised Stream ID field in the frame
   payload from "idle" to "reserved (local)" or "reserved (remote)".
   When a stream transitions out of the "idle" state, all streams in the
   "idle" state that might have been opened by the peer with a lower-
   valued stream identifier immediately transition to "closed".  That
   is, an endpoint may skip a stream identifier, with the effect being
   that the skipped stream is immediately closed.
-/

/-- §5.1, §5.1.1: the state of stream `s`. A stream that never left the idle
state is idle while its identifier is above every identifier its initiator
has used, and closed otherwise: "When a stream transitions out of the idle
state, all streams in the idle state that might have been opened by the peer
with a lower-valued stream identifier immediately transition to closed", and
"Stream identifiers cannot be reused." -/
def Streams.state (ss : Streams) (s : Nat) : StreamState :=
  match ss.used s with
  | some st => st
  | none =>
    if s == 0 || s > ss.maxOf (initiatorOf s) then .idle else .closed .skipped false false

/-- Set the state of stream `s`. -/
def Streams.set (ss : Streams) (s : Nat) (st : StreamState) : Streams :=
  { ss with used := fun i => if i == s then some st else ss.used i }

/-- §5.1.1: record that stream `s` was opened or reserved by its initiator. -/
def Streams.bump (ss : Streams) (s : Nat) : Streams :=
  match initiatorOf s with
  | .client => { ss with maxClient := max ss.maxClient s }
  | .server => { ss with maxServer := max ss.maxServer s }

/- RFC 9113 §5.1, verbatim:

      A stream enters the "closed" state after an endpoint both sends
      and receives a frame with an END_STREAM flag set.  A stream also
      enters the "closed" state after an endpoint either sends or
      receives a RST_STREAM frame.
-/

/-- §5.1: the state after this endpoint sends RST_STREAM ("Either endpoint
can send a RST_STREAM frame ... causing it to transition immediately to
closed"). -/
def StreamState.afterLocalReset : StreamState → StreamState
  | .closed by_ _ saw => .closed by_ true saw
  | .open | .halfClosedLocal => .closed (.localReset true) true false
  | _ => .closed (.localReset false) true false

/- RFC 9113 §5.1, verbatim:

   idle:  All streams start in the "idle" state.

      The following transitions are valid from this state:

      *  Sending a HEADERS frame as a client, or receiving a HEADERS
         frame as a server, causes the stream to become "open".  The
         stream identifier is selected as described in Section 5.1.1.
         The same HEADERS frame can also cause a stream to immediately
         become "half-closed".

      *  Sending a PUSH_PROMISE frame on another stream reserves the
         idle stream that is identified for later use.  The stream state
         for the reserved stream transitions to "reserved (local)".
         Only a server may send PUSH_PROMISE frames.

      *  Receiving a PUSH_PROMISE frame on another stream reserves an
         idle stream that is identified for later use.  The stream state
         for the reserved stream transitions to "reserved (remote)".
         Only a client may receive PUSH_PROMISE frames.

      *  Note that the PUSH_PROMISE frame is not sent on the idle stream
         but references the newly reserved stream in the Promised Stream
         ID field.

      *  Opening a stream with a higher-valued stream identifier causes
         the stream to transition immediately to a "closed" state; note
         that this transition is not shown in the diagram.

   reserved (local):  A stream in the "reserved (local)" state is one
      that has been promised by sending a PUSH_PROMISE frame.  A
      PUSH_PROMISE frame reserves an idle stream by associating the
      stream with an open stream that was initiated by the remote peer
      (see Section 8.4).

      In this state, only the following transitions are possible:

      *  The endpoint can send a HEADERS frame.  This causes the stream
         to open in a "half-closed (remote)" state.

      *  Either endpoint can send a RST_STREAM frame to cause the stream
         to become "closed".  This releases the stream reservation.

      An endpoint MUST NOT send any type of frame other than HEADERS,
      RST_STREAM, or PRIORITY in this state.

   open:  A stream in the "open" state may be used by both peers to send
      frames of any type.  In this state, sending peers observe
      advertised stream-level flow-control limits (Section 5.2).

      From this state, either endpoint can send a frame with an
      END_STREAM flag set, which causes the stream to transition into
      one of the "half-closed" states.  An endpoint sending an
      END_STREAM flag causes the stream state to become "half-closed
      (local)"; an endpoint receiving an END_STREAM flag causes the
      stream state to become "half-closed (remote)".

      Either endpoint can send a RST_STREAM frame from this state,
      causing it to transition immediately to "closed".

   half-closed (local):  A stream that is in the "half-closed (local)"
      state cannot be used for sending frames other than WINDOW_UPDATE,
      PRIORITY, and RST_STREAM.

      A stream transitions from this state to "closed" when a frame is
      received with the END_STREAM flag set or when either peer sends a
      RST_STREAM frame.

   half-closed (remote):  A stream that is "half-closed (remote)" is no
      longer being used by the peer to send frames.  In this state, an
      endpoint is no longer obligated to maintain a receiver flow-
      control window.

      If an endpoint receives additional frames, other than
      WINDOW_UPDATE, PRIORITY, or RST_STREAM, for a stream that is in
      this state, it MUST respond with a stream error (Section 5.4.2) of
      type STREAM_CLOSED.

      A stream that is "half-closed (remote)" can be used by the
      endpoint to send frames of any type.  In this state, the endpoint
      continues to observe advertised stream-level flow-control limits
      (Section 5.2).

      A stream can transition from this state to "closed" by sending a
      frame with the END_STREAM flag set or when either peer sends a
      RST_STREAM frame.
-/

/-- §5.1: the transition caused by sending frame `f`. HEADERS opens an idle
stream (half-closed (local) at once with END_STREAM) and opens a reserved
(local) stream "in a half-closed (remote) state"; END_STREAM moves open to
half-closed (local) and half-closed (remote) to closed; PUSH_PROMISE
reserves the promised stream as reserved (local); RST_STREAM closes the
stream. CONTINUATION causes no transition ("they are effectively part of the
HEADERS or PUSH_PROMISE that they follow"). -/
def Streams.onSend (ss : Streams) : Frame → Streams
  | .headers s es _ _ _ _ =>
    match ss.state s with
    | .idle => (ss.bump s).set s (if es then .halfClosedLocal else .open)
    | .reservedLocal =>
      ss.set s (if es then .closed .localEndStream false false else .halfClosedRemote)
    | .open => if es then ss.set s .halfClosedLocal else ss
    | .halfClosedRemote => if es then ss.set s (.closed .localEndStream false false) else ss
    | _ => ss
  | .data s es _ _ =>
    if es then
      match ss.state s with
      | .open => ss.set s .halfClosedLocal
      | .halfClosedRemote => ss.set s (.closed .localEndStream false false)
      | _ => ss
    else ss
  | .pushPromise _ _ _ p _ => (ss.bump p).set p .reservedLocal
  | .rstStream s _ => ss.set s (ss.state s).afterLocalReset
  | _ => ss

/- RFC 9113 §5.1, verbatim:

      *  Receiving a PUSH_PROMISE frame on another stream reserves an
         idle stream that is identified for later use.  The stream state
         for the reserved stream transitions to "reserved (remote)".
         Only a client may receive PUSH_PROMISE frames.

      *  Receiving a HEADERS frame causes the stream to transition to
         "half-closed (local)".
-/
/- RFC 9113 §6.4, verbatim:

   The RST_STREAM frame fully terminates the referenced stream and
   causes it to enter the "closed" state.  After receiving a RST_STREAM
   on a stream, the receiver MUST NOT send additional frames for that
   stream, except for PRIORITY.  However, after sending the RST_STREAM,
   the sending endpoint MUST be prepared to receive and process
   additional frames sent on the stream that might have been sent by the
   peer prior to the arrival of the RST_STREAM.
-/

/-- §5.1: the transition caused by receiving and accepting frame `f`.
HEADERS opens an idle stream (half-closed (remote) at once with END_STREAM)
and moves reserved (remote) to half-closed (local); END_STREAM moves open to
half-closed (remote) and half-closed (local) to closed; PUSH_PROMISE
reserves the promised stream as reserved (remote), "even when the
PUSH_PROMISE frame is received on a closed stream"; RST_STREAM closes the
stream. -/
def Streams.onRecv (ss : Streams) : Frame → Streams
  | .headers s es _ _ _ _ =>
    match ss.state s with
    | .idle => (ss.bump s).set s (if es then .halfClosedRemote else .open)
    | .reservedRemote =>
      ss.set s (if es then .closed (.peerClosed false) false false else .halfClosedLocal)
    | .open => if es then ss.set s .halfClosedRemote else ss
    | .halfClosedLocal =>
      if es then ss.set s (.closed (.peerClosed true) false false) else ss
    | _ => ss
  | .data s es _ _ =>
    if es then
      match ss.state s with
      | .open => ss.set s .halfClosedRemote
      | .halfClosedLocal => ss.set s (.closed (.peerClosed true) false false)
      | _ => ss
    else ss
  | .pushPromise _ _ _ p _ => (ss.bump p).set p .reservedRemote
  | .rstStream s _ =>
    let ss' : Streams :=
      { ss with resetReceived := fun i => if i == s then true else ss.resetReceived i }
    match ss.state s with
    | .closed .. => ss'
    | _ => ss'.set s (.closed (.peerClosed false) false true)
  | _ => ss

/- RFC 9113 §5.1, verbatim:

      An endpoint can perform this minimal processing for all streams
      that are in the "closed" state.  Endpoints MAY use other signals
      to detect that a peer has received the frames that caused the
      stream to enter the "closed" state and treat receipt of any frame
      other than PRIORITY as a connection error (Section 5.4.1) of type
      PROTOCOL_ERROR.  Endpoints can use frames that indicate that the
      peer has received the closing signal to drive this.  Endpoints
      SHOULD NOT use timers for this purpose.  For example, an endpoint
      that sends a SETTINGS frame after closing a stream can safely
      treat receipt of a DATA frame on that stream as an error after
      receiving an acknowledgment of the settings.  Other things that
      might be used are PING frames, receiving data on streams that were
      created after closing the stream, or responses to requests created
      after closing the stream.
-/

/-- §5.1: this endpoint has a signal that the peer processed the frames that
closed stream `s`. -/
def Streams.markPeerSaw (ss : Streams) (s : Nat) : Streams :=
  match ss.state s with
  | .closed by_ r _ => ss.set s (.closed by_ r true)
  | _ => ss

/-! ## Settings (§6.5) -/

/- RFC 9113 §6.5.2, verbatim:

   The following settings are defined:

   SETTINGS_HEADER_TABLE_SIZE (0x01):  This setting allows the sender to
      inform the remote endpoint of the maximum size of the compression
      table used to decode field blocks, in units of octets.  The
      encoder can select any size equal to or less than this value by
      using signaling specific to the compression format inside a field
      block (see [COMPRESSION]).  The initial value is 4,096 octets.

   SETTINGS_ENABLE_PUSH (0x02):  This setting can be used to enable or
      disable server push.  A server MUST NOT send a PUSH_PROMISE frame
      if it receives this parameter set to a value of 0; see
      Section 8.4.  A client that has both set this parameter to 0 and
      had it acknowledged MUST treat the receipt of a PUSH_PROMISE frame
      as a connection error (Section 5.4.1) of type PROTOCOL_ERROR.

      The initial value of SETTINGS_ENABLE_PUSH is 1.  For a client,
      this value indicates that it is willing to receive PUSH_PROMISE
      frames.  For a server, this initial value has no effect, and is
      equivalent to the value 0.  Any value other than 0 or 1 MUST be
      treated as a connection error (Section 5.4.1) of type
      PROTOCOL_ERROR.

      A server MUST NOT explicitly set this value to 1.  A server MAY
      choose to omit this setting when it sends a SETTINGS frame, but if
      a server does include a value, it MUST be 0.  A client MUST treat
      receipt of a SETTINGS frame with SETTINGS_ENABLE_PUSH set to 1 as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.

   SETTINGS_MAX_CONCURRENT_STREAMS (0x03):  This setting indicates the
      maximum number of concurrent streams that the sender will allow.
      This limit is directional: it applies to the number of streams
      that the sender permits the receiver to create.  Initially, there
      is no limit to this value.  It is recommended that this value be
      no smaller than 100, so as to not unnecessarily limit parallelism.

      A value of 0 for SETTINGS_MAX_CONCURRENT_STREAMS SHOULD NOT be
      treated as special by endpoints.  A zero value does prevent the
      creation of new streams; however, this can also happen for any
      limit that is exhausted with active streams.  Servers SHOULD only
      set a zero value for short durations; if a server does not wish to
      accept requests, closing the connection is more appropriate.

   SETTINGS_INITIAL_WINDOW_SIZE (0x04):  This setting indicates the
      sender's initial window size (in units of octets) for stream-level
      flow control.  The initial value is 2^16-1 (65,535) octets.

      This setting affects the window size of all streams (see
      Section 6.9.2).

      Values above the maximum flow-control window size of 2^31-1 MUST
      be treated as a connection error (Section 5.4.1) of type
      FLOW_CONTROL_ERROR.

   SETTINGS_MAX_FRAME_SIZE (0x05):  This setting indicates the size of
      the largest frame payload that the sender is willing to receive,
      in units of octets.

      The initial value is 2^14 (16,384) octets.  The value advertised
      by an endpoint MUST be between this initial value and the maximum
      allowed frame size (2^24-1 or 16,777,215 octets), inclusive.
      Values outside this range MUST be treated as a connection error
      (Section 5.4.1) of type PROTOCOL_ERROR.

   SETTINGS_MAX_HEADER_LIST_SIZE (0x06):  This advisory setting informs
      a peer of the maximum field section size that the sender is
      prepared to accept, in units of octets.  The value is based on the
      uncompressed size of field lines, including the length of the name
      and value in units of octets plus an overhead of 32 octets for
      each field line.
-/

/-- §6.5.2: the value of each defined setting; `none` means unlimited. The
default values are the initial values of §6.5.2. -/
structure Settings where
  headerTableSize : Nat := defaultHeaderTableSize
  enablePush : Nat := 1
  maxConcurrentStreams : Option Nat := none
  initialWindowSize : Nat := defaultWindow
  maxFrameSize : Nat := minMaxFrameSize
  maxHeaderListSize : Option Nat := none
  deriving DecidableEq, Repr

/-- §6.5.2: the initial values. For a server, §6.5.2 says the initial
ENABLE_PUSH value "has no effect, and is equivalent to the value 0". -/
def Settings.initial : Settings := {}

/- RFC 9113 §6.5.2, verbatim:

   An endpoint that receives a SETTINGS frame with any unknown or
   unsupported identifier MUST ignore that setting.
-/
/- RFC 9113 §6.5, verbatim:

   A SETTINGS frame MUST be sent by both endpoints at the start of a
   connection and MAY be sent at any other time by either endpoint over
   the lifetime of the connection.  Implementations MUST support all of
   the settings defined by this specification.
-/

/-- §6.5: "Each parameter in a SETTINGS frame replaces any existing value for
that parameter"; unknown identifiers are ignored (§6.5.2). -/
def Settings.apply (s : Settings) (p : Setting) : Settings :=
  match SettingId.ofNat p.id with
  | .headerTableSize => { s with headerTableSize := p.value }
  | .enablePush => { s with enablePush := p.value }
  | .maxConcurrentStreams => { s with maxConcurrentStreams := some p.value }
  | .initialWindowSize => { s with initialWindowSize := p.value }
  | .maxFrameSize => { s with maxFrameSize := p.value }
  | .maxHeaderListSize => { s with maxHeaderListSize := some p.value }
  | .unknown _ => s

/- RFC 9113 §6.5.3, verbatim:

   The values in the SETTINGS frame MUST be processed in the order they
   appear, with no other frame processing between values.  Unsupported
   settings MUST be ignored.  Once all values have been processed, the
   recipient MUST immediately emit a SETTINGS frame with the ACK flag
   set.  Upon receiving a SETTINGS frame with the ACK flag set, the
   sender of the altered settings can rely on the values from the oldest
   unacknowledged SETTINGS frame having been applied.
-/

/-- §6.5, §6.5.3: settings are processed in the order they appear; the value
of each setting is the last one seen. -/
def Settings.applyAll (s : Settings) (ps : List Setting) : Settings :=
  ps.foldl Settings.apply s

/-- The SETTINGS_HEADER_TABLE_SIZE values in a SETTINGS frame, in order. -/
def headerTableSizes (ps : List Setting) : List Nat :=
  (ps.filter (fun p => SettingId.ofNat p.id == .headerTableSize)).map (·.value)

/- RFC 9113 §4.3.1, verbatim:

   Any change to the maximum value set using SETTINGS_HEADER_TABLE_SIZE
   takes effect when the endpoint acknowledges settings (Section 6.5.3).
   The HPACK encoder at that endpoint can set the dynamic table to any
   size up to the maximum value set by the decoder.  An HPACK encoder
   declares the size of the dynamic table with a Dynamic Table Size
   Update instruction (Section 6.3 of [COMPRESSION]).
-/
/- RFC 7541 §6.3, verbatim:

   The new maximum size MUST be lower than or equal to the limit
   determined by the protocol using HPACK.  A value that exceeds this
   limit MUST be treated as a decoding error.  In HTTP/2, this limit is
   the last value of the SETTINGS_HEADER_TABLE_SIZE parameter (see
   Section 6.5.2 of [HTTP2]) received from the decoder and acknowledged
   by the encoder (see Section 6.5.3 of [HTTP2]).
-/

/-- §4.3.1: the SETTINGS_HEADER_TABLE_SIZE values of an acknowledged SETTINGS
frame take effect, in order, as the maximum the HPACK context allows
(`Hpack.Ctx.setLimit`, RFC 7541 §4.2 and §6.3). -/
def acknowledgeTableSizes (x : Hpack.Ctx) (ps : List Setting) : Hpack.Ctx :=
  (headerTableSizes ps).foldl Hpack.Ctx.setLimit x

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
/- RFC 7541 §4.1, verbatim:

   The size of the dynamic table is the sum of the size of its entries.
-/

/-- §4.3.1: the reduced maximum the next field block must open with, after
the SETTINGS_HEADER_TABLE_SIZE values `ps` are acknowledged: each value
below the current size of the dynamic table (RFC 7541 §4.1: the sum of its
entries' sizes) is a reduction that calls for the update, and the smallest
one is the bound (RFC 7541 §4.2: "the smallest maximum table size that occurs
in that interval MUST be signaled"). `due` is the bound already owed. -/
def reductionDue (x : Hpack.Ctx) (due : Option Nat) (ps : List Setting) : Option Nat :=
  (headerTableSizes ps).foldl
    (fun acc n =>
      if n < Hpack.tableSize x.table then
        some (match acc with
              | some m => min m n
              | none => n)
      else acc)
    due

/-- RFC 7541 §3.2: the decoding context after the complete field block
`block`, under the receiver's limits `L`: the context `Hpack.DecoderAllowed`
names for an accepted block (`decodedContext_of_allowed`). A block that does
not decode is a connection error (§4.3), so the context is then unchanged. -/
def decodedContext (L : Hpack.Limits) (x : Hpack.Ctx) (block : Bytes) : Hpack.Ctx :=
  match Hpack.Reference.decodeAny L x block with
  | some (_, x') => x'
  | none => x

/-- RFC 7541 §3.2: the peer's decoding context after this endpoint sends the
complete field block `block`: the context `Hpack.EncoderAllowed` names for it
(`encodedContext_of_allowed`). -/
def encodedContext (x : Hpack.Ctx) (block : Bytes) : Hpack.Ctx :=
  (Hpack.Reference.contextAfter x block).getD x

/-- §4.3.1: the field block starts with a Dynamic Table Size Update
instruction (RFC 7541 §6.3) that sets the dynamic table to a size of at most
`m`, its integer within the receiver's limits `L`. -/
def StartsWithSizeUpdateAtMost (L : Hpack.Limits) (block : Bytes) (m : Nat) : Prop :=
  ∃ v a rest, block = a ++ rest ∧ Hpack.RepWire L.policy (.sizeUpdate v) a ∧ v ≤ m

instance decStartsWithSizeUpdateAtMost (L : Hpack.Limits) (block : Bytes) (m : Nat) :
    Decidable (StartsWithSizeUpdateAtMost L block m) :=
  decidable_of_iff
    ((match Hpack.Reference.readRep L false block with
      | some (.sizeUpdate v, _) => decide (v ≤ m)
      | _ => false) = true) <| by
    constructor
    · intro h
      cases read : Hpack.Reference.readRep L false block with
      | none => rw [read] at h; cases h
      | some p =>
        obtain ⟨r, rest⟩ := p
        rw [read] at h
        cases r with
        | sizeUpdate v =>
          obtain ⟨a, split, wire, _⟩ := Hpack.Reference.readRep_sound L false _ _ _ read
          exact ⟨v, a, rest, split, wire, of_decide_eq_true h⟩
        | indexed _ => cases h
        | literal _ _ _ => cases h
    · rintro ⟨v, a, rest, rfl, wire, le⟩
      rw [Hpack.Reference.readRep_complete L false wire (fun h => nomatch h) rest]
      exact decide_eq_true le



/- RFC 9113 §4.3, verbatim:

   Field block fragments can only be sent as the frame payload of
   HEADERS, PUSH_PROMISE, or CONTINUATION frames because these frames
   carry data that can modify the compression context maintained by a
   receiver.  An endpoint receiving HEADERS, PUSH_PROMISE, or
   CONTINUATION frames needs to reassemble field blocks and perform
   decompression even if the frames are to be discarded.  A receiver
   MUST terminate the connection with a connection error (Section 5.4.1)
   of type COMPRESSION_ERROR if it does not decompress a field block.
-/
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

/-- §4.3, §4.3.1: rules on the complete field block `block`, decoded in the
context `x` under the receiver's HPACK limits `L`.

* RFC 9113 §4.3: "A decoding error in a field block MUST be treated as a
  connection error (Section 5.4.1) of type COMPRESSION_ERROR." The error is required
  when RFC 7541 allows the decoder no result (`Hpack.DecoderAllowed .ok`),
  and allowed whenever RFC 7541 allows the decoding error
  (`Hpack.DecoderAllowed .decodingError`): a block that decodes only by
  breaking the encoder's RFC 7541 §4.2 rules.
* §4.3.1: when an acknowledged SETTINGS_HEADER_TABLE_SIZE reduced the
  maximum below the current size of the dynamic table since the last block
  (`due = some m`, see `reductionDue`), a block that does not start with a
  conformant Dynamic Table Size Update is a connection error of type
  COMPRESSION_ERROR. -/
def fieldSectionViolations (L : Hpack.Limits) (x : Hpack.Ctx) (due : Option Nat)
    (block : Bytes) : List Violation :=
  (if ∃ hs x', Hpack.DecoderAllowed L x block (.ok hs x') then
     (if Hpack.DecoderAllowed L x block .decodingError then
        [mayConn .fieldBlockDecode .compressionError]
      else [])
   else [conn .fieldBlockDecode .compressionError]) ++
  (match due with
   | some m =>
     if StartsWithSizeUpdateAtMost L block m then []
     else [conn .missingTableSizeUpdate .compressionError]
   | none => [])
/-! ## One endpoint's connection state -/

/-- Add `d` to the value of stream `s`. -/
def bumpAt (g : Nat → Int) (s : Nat) (d : Int) : Nat → Int :=
  fun i => if i == s then g i + d else g i

/-- §5.1.2: "Streams that are in the "open" state or in either of the
"half-closed" states count toward the maximum number of streams". -/
def StreamState.active : StreamState → Bool
  | .open | .halfClosedLocal | .halfClosedRemote => true
  | _ => false

/-- §6.9.1, §6.9.2: the streams on which this endpoint keeps a send window
(it may send DATA there now or, from reserved (local), after opening it):
"streams with active flow-control windows (that is, streams in the "open" or
"half-closed (remote)" state)", and reserved (local). -/
def StreamState.keepsSendWindow : StreamState → Bool
  | .open | .halfClosedRemote | .reservedLocal => true
  | _ => false

/-- The streams on which the peer keeps a send window, in this endpoint's view
(the mirror of `keepsSendWindow`). -/
def StreamState.peerKeepsSendWindow : StreamState → Bool
  | .open | .halfClosedLocal | .reservedRemote => true
  | _ => false

/-- Every stream identifier that has left the idle state or been skipped
(§5.1.1): 1 up to the highest identifier used. -/
def Streams.ids (ss : Streams) : List Nat :=
  (List.range (max ss.maxClient ss.maxServer + 1)).filter (· != 0)

/- RFC 9113 §5.1.2, verbatim:

   Streams that are in the "open" state or in either of the "half-
   closed" states count toward the maximum number of streams that an
   endpoint is permitted to open.  Streams in any of these three states
   count toward the limit advertised in the
   SETTINGS_MAX_CONCURRENT_STREAMS setting.  Streams in either of the
   "reserved" states do not count toward the stream limit.
-/

/-- §5.1.2: the number of active streams initiated by `r`. -/
def Streams.activeCount (ss : Streams) (r : Role) : Nat :=
  (ss.ids.filter fun s => initiatorOf s == r && (ss.state s).active).length

/- RFC 9113 §3.4, verbatim:

   In HTTP/2, each endpoint is required to send a connection preface as
   a final confirmation of the protocol in use and to establish the
   initial settings for the HTTP/2 connection.  The client and server
   each send a different connection preface.
-/

/-- One endpoint's state of an HTTP/2 connection: everything the receive and
send rules read. It starts at `Conn.init` and changes only by the steps of
`Conn.Step`, so every fact here is determined by the frames exchanged. -/
structure Conn where
  /-- The endpoint. -/
  role : Role
  /-- §5.4.1: the connection is closed (after a connection error, a GOAWAY
  for an error condition, or the endpoint ending it). -/
  closed : Bool
  /-- §3.4: this endpoint has sent its connection preface. -/
  prefaceSent : Bool
  /-- §3.4: a server has received the 24 octets of the client magic. A client
  starts with `true`. -/
  magicReceived : Bool
  /-- §3.4: the peer's first frame has been received. -/
  peerPrefaceReceived : Bool
  /-- §6.5.3: this endpoint's settings that the peer has acknowledged. -/
  localAcked : Settings
  /-- §6.5.3: the settings of each SETTINGS frame this endpoint sent that is
  not yet acknowledged, oldest first. -/
  localPending : List (List Setting)
  /-- §6.5.3: the least prefix of pending settings consistent with frames
  already accepted. Peer settings can advance, but cannot move backward. -/
  localObserved : Nat
  /-- §6.5: the settings the peer has sent, each applied on receipt. -/
  peerSettings : Settings
  /-- §6.5.3: received SETTINGS frames without ACK not yet acknowledged,
  oldest first. -/
  settingsToAck : List (List Setting)
  /-- §6.7: opaque data of received PINGs without ACK not yet answered. -/
  pendingPingAcks : List Bytes
  /-- §5.1, §5.1.1: this endpoint's view of the streams. -/
  streams : Streams
  /-- §4.3: the field block being received: its stream and its fragments so
  far. -/
  recvBlock : Option (Nat × Bytes)
  /-- §4.3, §6.6, §6.8: the stream whose field section is being received:
  the promised stream for PUSH_PROMISE, otherwise the HEADERS stream. -/
  recvBlockTarget : Option Nat
  /-- §4.3: the field block being sent: its stream and its fragments so far. -/
  sendBlock : Option (Nat × Bytes)
  /-- RFC 7541 §5.1, §7.4: this endpoint's HPACK implementation limits for
  the integers of the field blocks it receives. They are its configuration,
  fixed for the connection. -/
  hpackLimits : Hpack.Limits
  /-- §4.3, RFC 7541 §2.2: this endpoint's HPACK decoding context: its
  dynamic table, the size the peer's encoder last declared, the maximum this
  endpoint's acknowledged SETTINGS_HEADER_TABLE_SIZE allows (§4.3.1), and the
  reduction the next received block must signal. -/
  decoder : Hpack.Ctx
  /-- §4.3.1: `some m` when the next field block received must open with a
  Dynamic Table Size Update to at most `m` (`reductionDue`). -/
  sizeUpdateDue : Option Nat
  /-- §4.3, RFC 7541 §2.2: the encoding context for the blocks this endpoint
  sends, which is the peer's decoding context: the same parts, with the
  maximum the peer's SETTINGS_HEADER_TABLE_SIZE allows as of the last
  SETTINGS frame this endpoint acknowledged (RFC 9113 §4.3.1: "Any change to
  the maximum value set using SETTINGS_HEADER_TABLE_SIZE takes effect when the
  endpoint acknowledges settings"). -/
  encoder : Hpack.Ctx
  /-- §6.8: a GOAWAY was received. -/
  goawayReceived : Bool
  /-- §6.8: the most recent received Last-Stream-ID determines which local
  streams the peer says it might have processed. -/
  lastGoawayReceived : Option Nat
  /-- §6.8: the Last-Stream-ID of the last GOAWAY this endpoint sent. -/
  lastGoawaySent : Option Nat
  /-- §6.8: the highest peer-initiated stream on which this endpoint actually
  acted at the application layer (0 if none). -/
  lastPeerStreamProcessed : Nat
  /-- §6.8, RFC 7541 §3.1: streams with accepted DATA, a complete field
  section, or a decoded field prefix available for upper-layer delivery. -/
  applicationStreams : List Nat
  /-- §6.8, §7: streams actually passed to a higher layer or answered with
  application data; REFUSED_STREAM cannot describe them. -/
  processedStreams : List Nat
  /-- §6.9.1, §6.9.2: the connection send window. -/
  sendConnWindow : Int
  /-- §6.9.1, §6.9.2: per stream, WINDOW_UPDATE increments received minus
  DATA octets sent. The stream's send window is the peer's
  SETTINGS_INITIAL_WINDOW_SIZE plus this, so a change of that setting adjusts
  every stream window "by the difference between the new value and the old
  value", and a new stream starts at the peer's initial value. -/
  sendStreamDelta : Nat → Int
  /-- §6.9.2: a stream whose window became negative by a change to
  SETTINGS_INITIAL_WINDOW_SIZE remains blocked until a WINDOW_UPDATE on it
  leaves its window positive. A later SETTINGS increase does not unblock it. -/
  sendStreamBlocked : Nat → Bool
  /-- §6.9: the connection window this endpoint has advertised: 65,535 plus
  WINDOW_UPDATE increments sent, minus DATA octets received. -/
  recvConnWindow : Int
  /-- §6.9: per stream, WINDOW_UPDATE increments sent minus DATA octets
  received. -/
  recvStreamDelta : Nat → Int

/- RFC 9113 §6.9.2, verbatim:

   When an HTTP/2 connection is first established, new streams are
   created with an initial flow-control window size of 65,535 octets.
   The connection flow-control window is also 65,535 octets.  Both
   endpoints can adjust the initial window size for new streams by
   including a value for SETTINGS_INITIAL_WINDOW_SIZE in the SETTINGS
   frame.  The connection flow-control window can only be changed using
   WINDOW_UPDATE frames.
-/
/- RFC 9113 §4.3.1, verbatim:

   The dynamic table has a maximum size that is set by an HPACK decoder.
   An endpoint communicates the size chosen by its HPACK decoder context
   using the SETTINGS_HEADER_TABLE_SIZE setting; see Section 6.5.2.
   When a connection is established, the dynamic table size for the
   HPACK decoder and encoder at both endpoints starts at 4,096 bytes,
   the initial value of the SETTINGS_HEADER_TABLE_SIZE setting.
-/

/-- §3.4, §4.3.1, §5.1, §6.5.2, §6.9.2: the state at the start of a
connection. All streams are idle, every setting has its initial value, both
dynamic tables are 4,096 octets, and every window is 65,535 octets. `L` is
the endpoint's HPACK implementation limits. -/
def Conn.init (r : Role) (L : Hpack.Limits) : Conn :=
  { role := r
    closed := false
    prefaceSent := false
    magicReceived := r == .client
    peerPrefaceReceived := false
    localAcked := Settings.initial
    localPending := []
    localObserved := 0
    peerSettings := Settings.initial
    settingsToAck := []
    pendingPingAcks := []
    streams := Streams.init
    recvBlock := none
    recvBlockTarget := none
    sendBlock := none
    hpackLimits := L
    decoder := Hpack.Ctx.initial defaultHeaderTableSize
    sizeUpdateDue := none
    encoder := Hpack.Ctx.initial defaultHeaderTableSize
    goawayReceived := false
    lastGoawayReceived := none
    lastGoawaySent := none
    lastPeerStreamProcessed := 0
    applicationStreams := []
    processedStreams := []
    sendConnWindow := defaultWindow
    sendStreamDelta := fun _ => 0
    sendStreamBlocked := fun _ => false
    recvConnWindow := defaultWindow
    recvStreamDelta := fun _ => 0 }

/-- This endpoint's state of stream `s` (§5.1). -/
def Conn.streamState (c : Conn) (s : Nat) : StreamState := c.streams.state s

/-- §6.5.3: the settings the peer may be holding for this endpoint: the
acknowledged ones, and those after each unacknowledged SETTINGS frame in
order (the peer may have processed any prefix of them). -/
def settingsViews (acked : Settings) : List (List Setting) → List Settings
  | [] => [acked]
  | ps :: rest => acked :: settingsViews (acked.applyAll ps) rest

/- RFC 9113 §6.9.3, verbatim:

   A receiver that wishes to use a smaller flow-control window than the
   current size can send a new SETTINGS frame.  However, the receiver
   MUST be prepared to receive data that exceeds this window size, since
   the sender might send data that exceeds the lower limit prior to
   processing the SETTINGS frame.
-/

/-- The settings the peer may be holding for this endpoint. -/
def Conn.localViews (c : Conn) : List Settings :=
  (settingsViews c.localAcked c.localPending).drop c.localObserved

/-- §4.2: the largest SETTINGS_MAX_FRAME_SIZE the peer may be holding. -/
def Conn.localMaxFrameSize (c : Conn) : Nat :=
  c.localViews.foldl (fun m s => max m s.maxFrameSize) 0

/-- §5.1.2: the largest SETTINGS_MAX_CONCURRENT_STREAMS the peer may be
holding (`none`: unlimited). -/
def Conn.localMaxConcurrent (c : Conn) : Option Nat :=
  c.localViews.foldl
    (fun acc s =>
      match acc, s.maxConcurrentStreams with
      | some a, some b => some (max a b)
      | _, _ => none)
    (some 0)

/- RFC 9113 §6.5.2, verbatim:

   SETTINGS_ENABLE_PUSH (0x02):  This setting can be used to enable or
      disable server push.  A server MUST NOT send a PUSH_PROMISE frame
      if it receives this parameter set to a value of 0; see
      Section 8.4.  A client that has both set this parameter to 0 and
      had it acknowledged MUST treat the receipt of a PUSH_PROMISE frame
      as a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- §6.5.2, §6.6: the peer holds SETTINGS_ENABLE_PUSH = 0 for this endpoint
whatever it has processed: this endpoint set it to 0, the peer acknowledged
it, and no later SETTINGS frame changes it. -/
def Conn.pushDisabled (c : Conn) : Bool :=
  c.localAcked.enablePush == 0 && c.localViews.all (·.enablePush == 0)

/-- §6.9.2: the largest SETTINGS_INITIAL_WINDOW_SIZE the peer may be holding
for this endpoint. -/
def Conn.localInitialWindowMax (c : Conn) : Nat :=
  c.localViews.foldl (fun m s => max m s.initialWindowSize) 0

/- RFC 9113 §6.8, verbatim:

   After sending a GOAWAY frame, the sender can discard frames for
   streams initiated by the receiver with identifiers higher than the
   identified last stream.  However, any frames that alter connection
   state cannot be completely ignored.  For instance, HEADERS,
   PUSH_PROMISE, and CONTINUATION frames MUST be minimally processed to
   ensure that the state maintained for field section compression is
   consistent (see Section 4.3); similarly, DATA frames MUST be counted
   toward the connection flow-control window.  Failure to process these
   frames can cause flow control or field section compression state to
   become unsynchronized.
-/

/-- §6.8: frames this endpoint may discard after sending GOAWAY: on streams
initiated by the peer "with identifiers higher than the identified last
stream". -/
def Conn.discardable (c : Conn) (s : Nat) : Bool :=
  match c.lastGoawaySent with
  | some last => c.role.peer.initiates s && s > last
  | none => false

/- RFC 9113 §5.4.2, verbatim:

   A RST_STREAM is the last frame that an endpoint can send on a stream.
   The peer that sends the RST_STREAM frame MUST be prepared to receive
   any frames that were sent or enqueued for sending by the remote peer.
   These frames can be ignored, except where they modify connection
   state (such as the state maintained for field section compression
   (Section 4.3) or flow control).
-/

/-- §5.4.2: this endpoint has sent RST_STREAM on stream `s`, so frames the
peer sent on it "can be ignored, except where they modify connection
state". -/
def Conn.resetSent (c : Conn) (s : Nat) : Bool :=
  match c.streamState s with
  | .closed _ true _ => true
  | _ => false

/-- §6.8: a locally initiated stream above the peer's last GOAWAY cutoff
may be treated as never created and retried on another connection. -/
def Conn.unprocessedByPeer (c : Conn) (s : Nat) : Bool :=
  match c.lastGoawayReceived with
  | some last => c.role.initiates s && s > last
  | none => false

/-- The fragments received so far of the field block a frame continues. -/
def Conn.recvPrefix (c : Conn) (f : Frame) : Bytes :=
  if f.frameType == .continuation then (c.recvBlock.map Prod.snd).getD [] else []

/-- The fragments sent so far of the field block a frame continues. -/
def Conn.sendPrefix (c : Conn) (f : Frame) : Bytes :=
  if f.frameType == .continuation then (c.sendBlock.map Prod.snd).getD [] else []

/- RFC 7541 §3.1, verbatim:

   Once a header field is decoded and added to the reconstructed header
   list, the header field cannot be removed.  A header field added to
   the header list can be safely passed to the application.
-/

/-- §4.3 and RFC 7541 §3.1: a header field decoded from the first octets of a
field block may be delivered before END_HEADERS: some prefix of the octets
received so far decodes, following the encoder's rules, to at least one
field (`Hpack.Reference.decode`, which decides `Hpack.Decodes`). -/
def Conn.hasDecodedField (c : Conn) (block : Bytes) : Bool :=
  (List.range (block.length + 1)).any fun n =>
    match Hpack.Reference.decode c.hpackLimits c.decoder (block.take n) with
    | some (fields, _) => !fields.isEmpty
    | none => false

/- RFC 9113 §6.8, verbatim:

   The last stream identifier in the GOAWAY frame contains the highest-
   numbered stream identifier for which the sender of the GOAWAY frame
   might have taken some action on or might yet take action on.  All
   streams up to and including the identified stream might have been
   processed in some way.  The last stream identifier can be set to 0 if
   no streams were processed.
-/

/-- §4.3, §6.6, §6.8: DATA and complete or incrementally decoded field
sections can reach the application. PUSH_PROMISE targets its promised stream. -/
def Conn.applicationStream (c : Conn) (f : Frame) : Option Nat :=
  match f with
  | .data s _ _ _ => some s
  | _ =>
    match f.fragment with
    | none => none
    | some fragment =>
      if f.endsBlock || c.hasDecodedField (c.recvPrefix f ++ fragment) then
        match f with
        | .headers s .. => some s
        | .pushPromise _ _ _ promised _ => some promised
        | .continuation .. => c.recvBlockTarget
        | _ => none
      else none

/-- §5.1, §6.8: data on reset streams and streams excluded by GOAWAY is
processed only for connection state, never delivered to the application. -/
def Conn.mayDeliver (c : Conn) (s : Nat) : Bool :=
  !c.discardable s && !c.streams.resetReceived s &&
    match c.streamState s with
    | .closed (.localReset _) _ _ | .closed .skipped _ _ => false
    | .closed _ true _ => false
    | _ => true

/-- §6.8: record actual upper-layer action, rather than merely receiving a
frame. Only peer-initiated streams contribute to Last-Stream-ID. -/
def Conn.markProcessed (c : Conn) (s : Nat) : Conn :=
  { c with
    processedStreams := s :: c.processedStreams
    lastPeerStreamProcessed :=
      if c.role.peer.initiates s then max c.lastPeerStreamProcessed s
      else c.lastPeerStreamProcessed }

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
/- RFC 9113 §6.5.3, verbatim:

   If the sender of a SETTINGS frame does not receive an acknowledgment
   within a reasonable amount of time, it MAY issue a connection error
   (Section 5.4.1) of type SETTINGS_TIMEOUT.  In setting a timeout, some
   allowance needs to be made for processing delays at the peer; a
   timeout that is solely based on the round-trip time between endpoints
   might result in spurious errors.
-/
/- RFC 9113 §5.4.2, verbatim:

   To avoid looping, an endpoint MUST NOT send a RST_STREAM in response
   to a RST_STREAM frame.
-/

/-- What the receiver judges at the moment a frame arrives, beyond the frames
exchanged: the clock-based judgements of §6.5.3 and §5.4.2 and the resource
judgement of §6.9. -/
structure Env where
  /-- The receiver cannot assign resources to handle a frame (§6.9). -/
  resourcesExhausted : Bool
  /-- An acknowledgement of a SETTINGS frame this endpoint sent has not come
  within what it judges a reasonable amount of time (§6.5.3). -/
  settingsAckOverdue : Bool
  /-- More than a round-trip time has passed since this endpoint sent
  RST_STREAM on the stream (§5.4.2). -/
  rttSinceReset : Nat → Bool

/-! ## Receiving a frame -/
/- RFC 9113 §4.2, verbatim:

   An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame
   exceeds the size defined in SETTINGS_MAX_FRAME_SIZE, exceeds any
   limit defined for the frame type, or is too small to contain
   mandatory frame data.  A frame size error in a frame that could alter
   the state of the entire connection MUST be treated as a connection
   error (Section 5.4.1); this includes any frame carrying a field block
   (Section 4.3) (that is, HEADERS, PUSH_PROMISE, and CONTINUATION), a
   SETTINGS frame, and any frame with a stream identifier of 0.
-/

/-- §4.2, §6.5.2: the SETTINGS_MAX_FRAME_SIZE limit for a selected snapshot,
or the largest possible value when used as an isolated check. -/
def sizeLimitViolations (c : Conn) (h : FrameHeader) (view : Option Settings := none) :
    List Violation :=
  if h.length > (view.map (·.maxFrameSize)).getD c.localMaxFrameSize then
    [sizeViolation .exceedsMaxFrameSize (FrameType.ofNat h.type) h.streamId]
  else []


/- RFC 9113 §4.3, verbatim:

   Each field block is processed as a discrete unit.  Field blocks MUST
   be transmitted as a contiguous sequence of frames, with no
   interleaved frames of any other type or from any other stream.  The
   last frame in a sequence of HEADERS or CONTINUATION frames has the
   END_HEADERS flag set.  The last frame in a sequence of PUSH_PROMISE
   or CONTINUATION frames has the END_HEADERS flag set.  This allows a
   field block to be logically equivalent to a single frame.
-/
/- RFC 9113 §6.10, verbatim:

   The CONTINUATION frame (type=0x09) is used to continue a sequence of
   field block fragments (Section 4.3).  Any number of CONTINUATION
   frames can be sent, as long as the preceding frame is on the same
   stream and is a HEADERS, PUSH_PROMISE, or CONTINUATION frame without
   the END_HEADERS flag set.

   A CONTINUATION frame MUST be preceded by a HEADERS, PUSH_PROMISE or
   CONTINUATION frame without the END_HEADERS flag set.  A recipient
   that observes violation of this rule MUST respond with a connection
   error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §5.5, verbatim:

   Implementations MUST ignore unknown or unsupported values in all
   extensible protocol elements.  Implementations MUST discard frames
   that have unknown or unsupported types.  This means that any of these
   extension points can be safely used by extensions without prior
   arrangement or negotiation.  However, extension frames that appear in
   the middle of a field block (Section 4.3) are not permitted; these
   MUST be treated as a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.
-/

/-- §4.3, §5.5, §6.2, §6.6, §6.10: field block contiguity. -/
def fieldBlockViolations (c : Conn) (h : FrameHeader) : List Violation :=
  let t := FrameType.ofNat h.type
  match c.recvBlock with
  | some (s, _) =>
    if t == .continuation && h.streamId == s then []
    else [conn .fieldBlockInterrupted .protocolError]
  | none => if t == .continuation then [conn .unexpectedContinuation .protocolError] else []

/- RFC 9113 §3.4, verbatim:

   The server connection preface consists of a potentially empty
   SETTINGS frame (Section 6.5) that MUST be the first frame the server
   sends in the HTTP/2 connection.

   Clients and servers MUST treat an invalid connection preface as a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.  A GOAWAY
   frame (Section 6.8) MAY be omitted in this case, since an invalid
   preface indicates that the peer is not using HTTP/2.
-/

/-- §3.4: the peer's first frame must be the SETTINGS frame of its preface
("This sequence MUST be followed by a SETTINGS frame"; the server's SETTINGS
"MUST be the first frame the server sends"). It is a SETTINGS frame without
ACK: "The SETTINGS frames received from a peer as part of the connection
preface MUST be acknowledged", and a frame with ACK must not be (§6.5).
"Clients and servers MUST treat an invalid connection preface as a connection
error (Section 5.4.1) of type PROTOCOL_ERROR." -/
def prefaceViolations (c : Conn) (h : FrameHeader) : List Violation :=
  if !c.peerPrefaceReceived && !(FrameType.ofNat h.type == .settings && !h.ack) then
    [conn .invalidPreface .protocolError]
  else []

/- RFC 9113 §4.3, verbatim:

   A receiving endpoint reassembles the field block by concatenating its
   fragments and then decompresses the block to reconstruct the field
   section.

   Field block fragments can only be sent as the frame payload of
   HEADERS, PUSH_PROMISE, or CONTINUATION frames because these frames
   carry data that can modify the compression context maintained by a
   receiver.  An endpoint receiving HEADERS, PUSH_PROMISE, or
   CONTINUATION frames needs to reassemble field blocks and perform
   decompression even if the frames are to be discarded.  A receiver
   MUST terminate the connection with a connection error (Section 5.4.1)
   of type COMPRESSION_ERROR if it does not decompress a field block.
-/

/-- §4.3, §4.3.1: a frame that completes a field block: the reassembled block
(RFC 9113 §4.3: "A receiving endpoint reassembles the field block by
concatenating its fragments and then decompresses the block") is decoded in this endpoint's
decoding context under its HPACK limits (RFC 7541 §5.1: "Integer encodings
that exceed implementation limits -- in value or octet length -- MUST be
treated as decoding errors"). -/
def compressionViolations (c : Conn) : Option Frame → List Violation
  | some f =>
    match f.fragment with
    | some frag =>
      if f.endsBlock then
        fieldSectionViolations c.hpackLimits c.decoder c.sizeUpdateDue (c.recvPrefix f ++ frag)
      else []
    | none => []
  | none => []

/- RFC 9113 §5.1.1, verbatim:

   The identifier of a newly established stream MUST be numerically
   greater than all streams that the initiating endpoint has opened or
   reserved.  This governs streams that are opened using a HEADERS frame
   and streams that are reserved using PUSH_PROMISE.  An endpoint that
   receives an unexpected stream identifier MUST respond with a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §5.1.2, verbatim:

   Endpoints MUST NOT exceed the limit set by their peer.  An endpoint
   that receives a HEADERS frame that causes its advertised concurrent
   stream limit to be exceeded MUST treat this as a stream error
   (Section 5.4.2) of type PROTOCOL_ERROR or REFUSED_STREAM.  The choice
   of error code determines whether the endpoint wishes to enable
   automatic retry (see Section 8.7 for details).
-/
/- RFC 9113 §6.1, verbatim:

   DATA frames are subject to flow control and can only be sent when a
   stream is in the "open" or "half-closed (remote)" state.  The entire
   DATA frame payload is included in flow control, including the Pad
   Length and Padding fields if present.  If a DATA frame is received
   whose stream is not in the "open" or "half-closed (local)" state, the
   recipient MUST respond with a stream error (Section 5.4.2) of type
   STREAM_CLOSED.
-/
/- RFC 9113 §6.4, verbatim:

   RST_STREAM frames MUST NOT be sent for a stream in the "idle" state.
   If a RST_STREAM frame identifying an idle stream is received, the
   recipient MUST treat this as a connection error (Section 5.4.1) of
   type PROTOCOL_ERROR.
-/

/- RFC 9113 §5.1, verbatim:

      Receiving any frame other than HEADERS or PRIORITY on a stream in
      this state MUST be treated as a connection error (Section 5.4.1)
      of type PROTOCOL_ERROR.  If this stream is initiated by the
      server, as described in Section 5.1.1, then receiving a HEADERS
      frame MUST also be treated as a connection error (Section 5.4.1)
      of type PROTOCOL_ERROR.

      A PRIORITY or WINDOW_UPDATE frame MAY be received in this state.
      Receiving any type of frame other than RST_STREAM, PRIORITY, or
      WINDOW_UPDATE on a stream in this state MUST be treated as a
      connection error (Section 5.4.1) of type PROTOCOL_ERROR.

   reserved (remote):  A stream in the "reserved (remote)" state has
      been reserved by a remote peer.

      In this state, only the following transitions are possible:

      *  Receiving a HEADERS frame causes the stream to transition to
         "half-closed (local)".

      *  Either endpoint can send a RST_STREAM frame to cause the stream
         to become "closed".  This releases the stream reservation.

      An endpoint MUST NOT send any type of frame other than RST_STREAM,
      WINDOW_UPDATE, or PRIORITY in this state.

      Receiving any type of frame other than HEADERS, RST_STREAM, or
      PRIORITY on a stream in this state MUST be treated as a connection
      error (Section 5.4.1) of type PROTOCOL_ERROR.

      If an endpoint receives additional frames, other than
      WINDOW_UPDATE, PRIORITY, or RST_STREAM, for a stream that is in
      this state, it MUST respond with a stream error (Section 5.4.2) of
      type STREAM_CLOSED.

      An endpoint MUST NOT send frames other than PRIORITY on a closed
      stream.  An endpoint MAY treat receipt of any other type of frame
      on a closed stream as a connection error (Section 5.4.1) of type
      STREAM_CLOSED, except as noted below.

      An endpoint that sends a frame with the END_STREAM flag set or a
      RST_STREAM frame might receive a WINDOW_UPDATE or RST_STREAM frame
      from its peer in the time before the peer receives and processes
      the frame that closes the stream.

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

      An endpoint can perform this minimal processing for all streams
      that are in the "closed" state.  Endpoints MAY use other signals
      to detect that a peer has received the frames that caused the
      stream to enter the "closed" state and treat receipt of any frame
      other than PRIORITY as a connection error (Section 5.4.1) of type
      PROTOCOL_ERROR.  Endpoints can use frames that indicate that the
      peer has received the closing signal to drive this.  Endpoints
      SHOULD NOT use timers for this purpose.  For example, an endpoint
      that sends a SETTINGS frame after closing a stream can safely
      treat receipt of a DATA frame on that stream as an error after
      receiving an acknowledgment of the settings.  Other things that
      might be used are PING frames, receiving data on streams that were
      created after closing the stream, or responses to requests created
      after closing the stream.

   In the absence of more specific rules, implementations SHOULD treat
   the receipt of a frame that is not expressly permitted in the
   description of a state as a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.  Note that PRIORITY can be sent and received in any
   stream state.
-/

/-- §5.1, §6.1, §6.4, §6.6, §6.9: the rules that depend on the state of the
frame's stream. They apply to defined frame types other than PRIORITY (which
"can be sent and received in any stream state", §5.1) and CONTINUATION
(which is part of the HEADERS or PUSH_PROMISE it follows, §5.1, and is
governed by `fieldBlockViolations`). Stream 0 is handled by
`streamIdViolations`. -/
def stateViolations (c : Conn) (t : FrameType) (s : Nat) (view : Option Settings := none) :
    List Violation :=
  let st := c.streamState s
  -- §6.1: DATA outside open and half-closed (local).
  -- A stream this endpoint already reset gets no further stream error; see
  -- `afterStreamReported`.
  let dataRule : List Violation :=
    if t == .data then
      match st with
      | .open | .halfClosedLocal => []
      | _ => [strm .dataNotOpen s .streamClosed]
    else []
  -- §5.1: the per-state receive rules.
  let perState : List Violation :=
    match st with
    | .idle =>
      if t == .headers then
        (if c.role == .server && Role.client.initiates s then []
         else [conn .idleHeaders .protocolError])
      else if t == .rstStream then [conn .rstStreamIdle .protocolError]
      else [conn .idleFrame .protocolError]
    | .reservedLocal =>
      if t == .rstStream || t == .windowUpdate then []
      else [conn .reservedLocalFrame .protocolError]
    | .reservedRemote =>
      if t == .headers || t == .rstStream then []
      else [conn .reservedRemoteFrame .protocolError]
    | .open | .halfClosedLocal => []
    | .halfClosedRemote =>
      if t == .windowUpdate || t == .rstStream then []
      else [strm .halfClosedRemoteFrame s .streamClosed]
    | .closed by_ _ peerSaw =>
      if by_ == .skipped && t == .headers then
        -- §5.1.1: an attempt to open a stream below an identifier its
        -- initiator already used.
        [conn .unexpectedStreamId .protocolError]
      else if peerSaw then
        [mayConn .closedAfterPeerSaw .protocolError, mayConn .closedFrame .streamClosed]
      else
        match by_ with
        | .localReset true => []
        | .localReset false | .localEndStream =>
          if t == .windowUpdate || t == .rstStream then []
          else [mayConn .closedFrame .streamClosed]
        | .peerClosed localEnd =>
          -- A peer that sent END_STREAM may still send WINDOW_UPDATE (§6.9:
          -- "A receiver MUST NOT treat this as an error"). If this endpoint
          -- had sent END_STREAM, the peer may also have sent RST_STREAM before
          -- processing it (§5.1, the exception for an endpoint that sends a
          -- frame with END_STREAM).
          if t == .windowUpdate || (localEnd && t == .rstStream) then []
          else [mayConn .closedFrame .streamClosed]
        | .skipped => [mayConn .closedFrame .streamClosed]
  -- §6.6: the stream a PUSH_PROMISE is associated with.
  let pushRule : List Violation :=
    if t == .pushPromise then
      match st with
      | .open | .halfClosedLocal => []
      | .closed (.localReset true) _ false => []
      | _ => [conn .pushOnBadStream .protocolError]
    else []
  -- §5.1.2: HEADERS that opens or activates a peer-initiated stream beyond
  -- the selected limit, or every possible limit for an isolated check.
  let concurrency : List Violation :=
    if t == .headers then
      let activates :=
        match st with
        | .idle => c.role == .server && Role.client.initiates s
        | .reservedRemote => true
        | _ => false
      match (match view with | some v => v.maxConcurrentStreams | none => c.localMaxConcurrent) with
      | some n =>
        if activates && c.streams.activeCount c.role.peer + 1 > n then
          [strm .concurrencyExceeded s .refusedStream]
        else []
      | none => []
    else []
  match t with
  | .priority | .continuation | .unknown _ => []
  | _ => if s == 0 then [] else dataRule ++ perState ++ pushRule ++ concurrency

/- RFC 9113 §8.4, verbatim:

   A client cannot push.  Thus, servers MUST treat the receipt of a
   PUSH_PROMISE frame as a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.  A server cannot set the SETTINGS_ENABLE_PUSH setting
   to a value other than 0 (see Section 6.5.2).
-/

/- RFC 9113 §6.6, verbatim:

   Promised Stream ID:  An unsigned 31-bit integer that identifies the
      stream that is reserved by the PUSH_PROMISE.  The promised stream
      identifier MUST be a valid choice for the next stream sent by the
      sender (see "new stream identifier" in Section 5.1.1).

   Promised streams are not required to be used in the order they are
   promised.  The PUSH_PROMISE only reserves stream identifiers for
   later use.

   Since PUSH_PROMISE reserves a stream, ignoring a PUSH_PROMISE frame
   causes the stream state to become indeterminate.  A receiver MUST
   treat the receipt of a PUSH_PROMISE on a stream that is neither
   "open" nor "half-closed (local)" as a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.  However, an endpoint that
   has sent RST_STREAM on the associated stream MUST handle PUSH_PROMISE
   frames that might have been created before the RST_STREAM frame is
   received and processed.
-/
/- RFC 9113 §6.5.2, verbatim:

   SETTINGS_ENABLE_PUSH (0x02):  This setting can be used to enable or
      disable server push.  A server MUST NOT send a PUSH_PROMISE frame
      if it receives this parameter set to a value of 0; see
      Section 8.4.  A client that has both set this parameter to 0 and
      had it acknowledged MUST treat the receipt of a PUSH_PROMISE frame
      as a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- §8.4, §6.5.2, §6.6, §5.1.1: PUSH_PROMISE rules beyond the associated
stream's state. `promised` is the decoded Promised Stream ID. -/
def pushViolations (c : Conn) (promised : Nat) (view : Option Settings := none) :
    List Violation :=
  (if c.role == .server then [conn .pushToServer .protocolError] else []) ++
  (if (match view with
       | some v => c.localAcked.enablePush == 0 && v.enablePush == 0
       | none => c.pushDisabled) then [conn .pushDisabled .protocolError] else []) ++
  (if Role.server.initiates promised && c.streamState promised == .idle then []
   else [conn .pushIllegalPromisedId .protocolError])

/- RFC 9113 §6.9.2, verbatim:

   In addition to changing the flow-control window for streams that are
   not yet active, a SETTINGS frame can alter the initial flow-control
   window size for streams with active flow-control windows (that is,
   streams in the "open" or "half-closed (remote)" state).  When the
   value of SETTINGS_INITIAL_WINDOW_SIZE changes, a receiver MUST adjust
   the size of all stream flow-control windows that it maintains by the
   difference between the new value and the old value.

   A change to SETTINGS_INITIAL_WINDOW_SIZE can cause the available
   space in a flow-control window to become negative.  A sender MUST
   track the negative flow-control window and MUST NOT send new flow-
   controlled frames until it receives WINDOW_UPDATE frames that cause
   the flow-control window to become positive.

   For example, if the client sends 60 KB immediately on connection
   establishment and the server sets the initial window size to be 16
   KB, the client will recalculate the available flow-control window to
   be -44 KB on receipt of the SETTINGS frame.  The client retains a
   negative flow-control window until WINDOW_UPDATE frames restore the
   window to being positive, after which the client can resume sending.

   A SETTINGS frame cannot alter the connection flow-control window.

   An endpoint MUST treat a change to SETTINGS_INITIAL_WINDOW_SIZE that
   causes any flow-control window to exceed the maximum size as a
   connection error (Section 5.4.1) of type FLOW_CONTROL_ERROR.
-/

/-- §6.9.2: each in-range SETTINGS_INITIAL_WINDOW_SIZE value, processed in
order (§6.5.3), sets every stream send window this endpoint keeps to the new
value plus that stream's delta; any window above 2^31-1 is a connection error
of type FLOW_CONTROL_ERROR. -/
def initialWindowViolations (c : Conn) (ps : List Setting) : List Violation :=
  ps.flatMap fun p =>
    if SettingId.ofNat p.id == .initialWindowSize && p.value ≤ maxWindow &&
        c.streams.ids.any (fun s =>
          (c.streamState s).keepsSendWindow &&
            decide ((p.value : Int) + c.sendStreamDelta s > (maxWindow : Int))) then
      [conn .initialWindowOverflow .flowControlError]
    else []

/-- §6.5.2, §6.9.2: the rules on the settings in a SETTINGS frame without
ACK. -/
def settingsViolations (c : Conn) (ps : List Setting) : List Violation :=
  ps.flatMap (settingValueViolations c.role) ++ initialWindowViolations c ps

/- RFC 9113 §6.9, verbatim:

   A receiver MUST treat the receipt of a WINDOW_UPDATE frame with a
   flow-control window increment of 0 as a stream error (Section 5.4.2)
   of type PROTOCOL_ERROR; errors on the connection flow-control window
   MUST be treated as a connection error (Section 5.4.1).

   WINDOW_UPDATE can be sent by a peer that has sent a frame with the
   END_STREAM flag set.  This means that a receiver could receive a
   WINDOW_UPDATE frame on a stream in a "half-closed (remote)" or
   "closed" state.  A receiver MUST NOT treat this as an error (see
   Section 5.1).
-/
/- RFC 9113 §6.9.1, verbatim:

   A sender MUST NOT allow a flow-control window to exceed 2^31-1
   octets.  If a sender receives a WINDOW_UPDATE that causes a flow-
   control window to exceed this maximum, it MUST terminate either the
   stream or the connection, as appropriate.  For streams, the sender
   sends a RST_STREAM with an error code of FLOW_CONTROL_ERROR; for the
   connection, a GOAWAY frame with an error code of FLOW_CONTROL_ERROR
   is sent.
-/

/-- §6.9, §6.9.1: WINDOW_UPDATE increment rules. A stream window exists on the
streams where this endpoint keeps one (`StreamState.keepsSendWindow`). -/
def windowUpdateViolations (c : Conn) (s inc : Nat) : List Violation :=
  if inc == 0 then
    if s == 0 then [conn .zeroIncrement .protocolError]
    else [strm .zeroIncrement s .protocolError]
  else if s == 0 then
    if c.sendConnWindow + inc > (maxWindow : Int) then
      [conn .windowOverflow .flowControlError]
    else []
  else if (c.streamState s).keepsSendWindow &&
      decide ((c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s + inc >
        (maxWindow : Int)) then
    [strm .windowOverflow s .flowControlError]
  else []

/- RFC 9113 §5.2.1, verbatim:

   3.  Flow control is directional with overall control provided by the
       receiver.  A receiver MAY choose to set any window size that it
       desires for each stream and for the entire connection.  A sender
       MUST respect flow-control limits imposed by a receiver.  Clients,
       servers, and intermediaries all independently advertise their
       flow-control window as a receiver and abide by the flow-control
       limits set by their peer when sending.
-/
/- RFC 9113 §6.9.3, verbatim:

   A receiver that wishes to use a smaller flow-control window than the
   current size can send a new SETTINGS frame.  However, the receiver
   MUST be prepared to receive data that exceeds this window size, since
   the sender might send data that exceeds the lower limit prior to
   processing the SETTINGS frame.
-/
/- RFC 9113 §6.1, verbatim:

   DATA frames are subject to flow control and can only be sent when a
   stream is in the "open" or "half-closed (remote)" state.  The entire
   DATA frame payload is included in flow control, including the Pad
   Length and Padding fields if present.  If a DATA frame is received
   whose stream is not in the "open" or "half-closed (local)" state, the
   recipient MUST respond with a stream error (Section 5.4.2) of type
   STREAM_CLOSED.
-/


end Http2

end
