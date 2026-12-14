import Http2.Spec.Connection
import Http2.Spec.Connection.Receiving

section

namespace Http2
open Violation

/-! ## How the state changes -/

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
/- RFC 9113 §6.9, verbatim:

   A receiver that receives a flow-controlled frame MUST always account
   for its contribution against the connection flow-control window,
   unless the receiver treats this as a connection error
   (Section 5.4.1).  This is necessary even if the frame is in error.
   The sender counts the frame toward the flow-control window, but if
   the receiver does not, the flow-control window at the sender and
   receiver can become different.
-/

/-- §4.3, §4.3.1, §6.9: what every received frame not answered by a
connection error does: it completes the preface, extends or completes the
field block it belongs to (a completed block is decompressed in the decoding
context, which becomes the context the block leaves), and a DATA frame counts against
the connection window ("A receiver that receives a flow-controlled frame MUST
always account for its contribution against the connection flow-control
window, unless the receiver treats this as a connection error"). §4.3: "An
endpoint receiving HEADERS, PUSH_PROMISE, or CONTINUATION frames needs to
reassemble field blocks and perform decompression even if the frames are to
be discarded." -/
def Conn.recvCommon (c : Conn) (h : FrameHeader) (decoded : Option Frame) : Conn :=
  let c1 : Conn :=
    { c with
      peerPrefaceReceived := true
      recvConnWindow :=
        if FrameType.ofNat h.type == .data then c.recvConnWindow - h.length
        else c.recvConnWindow }
  match decoded with
  | some f =>
    match f.fragment with
    | some frag =>
      let block := c1.recvPrefix f ++ frag
      if f.endsBlock then
        { c1 with
          recvBlock := none
          recvBlockTarget := none
          decoder := decodedContext c1.hpackLimits c1.decoder block
          sizeUpdateDue := none }
      else { c1 with
        recvBlock := some (f.streamId, block)
        recvBlockTarget := match f with
          | .headers s .. => some s
          | .pushPromise _ _ _ promised _ => some promised
          | _ => c1.recvBlockTarget }
    | none => c1
  | none => c1

/- RFC 9113 §6.9.2, verbatim:

   A change to SETTINGS_INITIAL_WINDOW_SIZE can cause the available
   space in a flow-control window to become negative.  A sender MUST
   track the negative flow-control window and MUST NOT send new flow-
   controlled frames until it receives WINDOW_UPDATE frames that cause
   the flow-control window to become positive.
-/

/-- §6.9.2: "A change to SETTINGS_INITIAL_WINDOW_SIZE can cause the available
space in a flow-control window to become negative. A sender MUST track the
negative flow-control window": a stream whose window is negative after a
SETTINGS_INITIAL_WINDOW_SIZE value is applied becomes blocked. A SETTINGS
value never ends a block: the sender "MUST NOT send new flow-controlled
frames until it receives WINDOW_UPDATE frames that cause the flow-control
window to become positive". -/
def Conn.blockNegativeWindows (c : Conn) : Conn :=
  { c with sendStreamBlocked := fun s =>
      c.sendStreamBlocked s ||
        decide ((c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s < 0) }

/- RFC 9113 §6.9.2, verbatim:

   A change to SETTINGS_INITIAL_WINDOW_SIZE can cause the available
   space in a flow-control window to become negative.  A sender MUST
   track the negative flow-control window and MUST NOT send new flow-
   controlled frames until it receives WINDOW_UPDATE frames that cause
   the flow-control window to become positive.
-/

/-- §6.9.2: a blocked stream stays blocked "until it receives WINDOW_UPDATE
frames that cause the flow-control window to become positive". After a
WINDOW_UPDATE on stream `s`, that stream is blocked exactly when it was
blocked and its window is still not positive. No other stream changes. -/
def Conn.unblockPositiveWindow (c : Conn) (s : Nat) : Conn :=
  { c with sendStreamBlocked := fun i =>
      if i == s then
        c.sendStreamBlocked i &&
          decide ((c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta i ≤ 0)
      else c.sendStreamBlocked i }

/- RFC 9113 §6.5.3, verbatim:

   The values in the SETTINGS frame MUST be processed in the order they
   appear, with no other frame processing between values.  Unsupported
   settings MUST be ignored.  Once all values have been processed, the
   recipient MUST immediately emit a SETTINGS frame with the ACK flag
   set.  Upon receiving a SETTINGS frame with the ACK flag set, the
   sender of the altered settings can rely on the values from the oldest
   unacknowledged SETTINGS frame having been applied.
-/
/- RFC 9113 §6.9.1, verbatim:

   After sending a flow-controlled frame, the sender reduces the space
   available in both windows by the length of the transmitted frame.

   A sender that receives a WINDOW_UPDATE frame updates the
   corresponding window by the amount specified in the frame.
-/

/-- §5.1, §6.5, §6.5.3, §6.7, §6.8, §6.9.1: what accepting frame `f` (whose
payload is `len` octets) does: the stream makes its transition;
DATA reduces the stream's advertised window; a
SETTINGS frame without ACK is applied and owes an acknowledgement; a SETTINGS
ACK confirms this endpoint's oldest unacknowledged SETTINGS frame, whose
SETTINGS_HEADER_TABLE_SIZE values take effect in the decoder (§4.3.1); a PING
without ACK owes a reply with the same data; GOAWAY is recorded; WINDOW_UPDATE
"updates the corresponding window by the amount specified in the frame". -/
def Conn.applyAccepted (c : Conn) (f : Frame) (len : Nat) : Conn :=
  let c1 : Conn :=
    { c with streams := c.streams.onRecv f }
  match f with
  | .data s _ _ _ => { c1 with recvStreamDelta := bumpAt c1.recvStreamDelta s (-(len : Int)) }
  | .settings false ps =>
    let updated := ps.foldl (fun acc p =>
      let next := { acc with peerSettings := acc.peerSettings.apply p }
      if SettingId.ofNat p.id == .initialWindowSize then next.blockNegativeWindows else next) c1
    { updated with settingsToAck := c1.settingsToAck ++ [ps] }
  | .settings true _ =>
    match c1.localPending with
    | [] => c1
    | ps :: rest =>
      { c1 with
        localAcked := c1.localAcked.applyAll ps
        localPending := rest
        localObserved := c1.localObserved - 1
        decoder := acknowledgeTableSizes c1.decoder ps
        sizeUpdateDue := reductionDue c1.decoder c1.sizeUpdateDue ps }
  | .ping false d => { c1 with pendingPingAcks := c1.pendingPingAcks ++ [d] }
  | .goaway last _ _ => { c1 with goawayReceived := true, lastGoawayReceived := some last }
  | .windowUpdate 0 inc => { c1 with sendConnWindow := c1.sendConnWindow + inc }
  | .windowUpdate s inc =>
    ({ c1 with sendStreamDelta := bumpAt c1.sendStreamDelta s inc }).unblockPositiveWindow s
  | _ => c1

/- RFC 9113 §3.4, verbatim:

   The SETTINGS frames received from a peer as part of the connection
   preface MUST be acknowledged (see Section 6.5.3) after sending the
   connection preface.
-/
/- RFC 9113 §6.9.2, verbatim:

   In addition to changing the flow-control window for streams that are
   not yet active, a SETTINGS frame can alter the initial flow-control
   window size for streams with active flow-control windows (that is,
   streams in the "open" or "half-closed (remote)" state).  When the
   value of SETTINGS_INITIAL_WINDOW_SIZE changes, a receiver MUST adjust
   the size of all stream flow-control windows that it maintains by the
   difference between the new value and the old value.
-/

/-- The state after this endpoint's response to a received frame (before the
error frames of the response are sent). A connection error closes the
connection (§5.4.1: "the endpoint MUST close the TCP connection"). A stream
error applies the frame's stream transition; the RST_STREAM then sent closes
the stream. A discarded frame retains connection state, including identifier
allocation and promise reservations (§5.1.1, §6.6, §6.8). -/
def Conn.afterRecv (c : Conn) (h : FrameHeader) (p : Bytes) : Response → Conn
  | .connectionError _ => { c with closed := true }
  | .streamAndConnectionError _ _ _ => { c with closed := true }
  | .accept f =>
    let c1 := (c.recvCommon h (decodeFrame h p)).applyAccepted f p.length
    match c.applicationStream f with
    | some s =>
      if c.mayDeliver s then { c1 with applicationStreams := s :: c1.applicationStreams }
      else c1
    | none => c1
  | .streamError _ _ =>
    let c1 := c.recvCommon h (decodeFrame h p)
    { c1 with streams := streamsAfterFrame c1.streams (decodeFrame h p) }
  | .discard =>
    let c1 := c.recvCommon h (decodeFrame h p)
    match decodeFrame h p with
    | some (.headers s ..) =>
      if c.role == .server && Role.client.initiates s && c.streamState s == .idle then
        { c1 with streams := c1.streams.bump s }
      else c1
    | some (.pushPromise associated _ _ promised _) =>
      if c.role == .client && Role.client.initiates associated &&
          Role.server.initiates promised && c.streamState promised == .idle then
        { c1 with streams := (c1.streams.bump promised).set promised .reservedRemote }
      else c1
    | _ => c1

/- RFC 9113 §5.4.1, verbatim:

   A connection error is any error that prevents further processing of
   the frame layer or corrupts any connection state.

   An endpoint that encounters a connection error SHOULD first send a
   GOAWAY frame (Section 6.8) with the stream identifier of the last
   stream that it successfully received from its peer.  The GOAWAY frame
   includes an error code (Section 7) that indicates why the connection
   is terminating.  After sending the GOAWAY frame for an error
   condition, the endpoint MUST close the TCP connection.
-/

/-- §3.4, §4.3, §4.3.1, §5.1, §5.4.1, §6.5.3, §6.7, §6.8, §6.9.1: the state
after this endpoint sends frame `f`. The preface is sent; the stream makes its
transition; a field block opens, continues or ends (its leading Dynamic Table
Size Updates set the encoder's table size, and an owed update is discharged);
a SETTINGS ACK acknowledges the oldest received SETTINGS frame, whose
SETTINGS_HEADER_TABLE_SIZE becomes the encoder's maximum and whose reduction
below the encoder's table size must be signalled; a SETTINGS frame waits for its acknowledgement; an owed PING reply
is discharged; a GOAWAY records its Last-Stream-ID, and one for an error
condition (an error code other than NO_ERROR) closes the connection ("After
sending the GOAWAY frame for an error condition, the endpoint MUST close the
TCP connection"); DATA reduces both send windows by its length ("the sender
reduces the space available in both windows by the length of the transmitted
frame"); WINDOW_UPDATE enlarges the advertised window. -/
def Conn.afterSend (c : Conn) (f : Frame) : Conn :=
  let c1 : Conn := { c with prefaceSent := true, streams := c.streams.onSend f }
  let c1 :=
    if c.role.peer.initiates f.streamId &&
        (f.frameType == .headers || f.frameType == .data) then c1.markProcessed f.streamId
    else c1
  let c2 : Conn :=
    match f.fragment with
    | some frag =>
      let block := c1.sendPrefix f ++ frag
      if f.endsBlock then
        { c1 with
          sendBlock := none
          encoder := encodedContext c1.encoder block }
      else { c1 with sendBlock := some (f.streamId, block) }
    | none => c1
  match f with
  | .settings true _ =>
    match c2.settingsToAck with
    | [] => c2
    | ps :: rest =>
      { c2 with
        settingsToAck := rest
        encoder := acknowledgeTableSizes c2.encoder ps }
  | .settings false ps => { c2 with localPending := c2.localPending ++ [ps] }
  | .ping true d => { c2 with pendingPingAcks := c2.pendingPingAcks.erase d }
  | .goaway last code _ =>
    { c2 with lastGoawaySent := some last, closed := c2.closed || code != .noError }
  | .data s _ _ _ =>
    let n : Int := f.payload.length
    { c2 with
      sendConnWindow := c2.sendConnWindow - n
      sendStreamDelta := bumpAt c2.sendStreamDelta s (-n) }
  | .windowUpdate 0 inc => { c2 with recvConnWindow := c2.recvConnWindow + inc }
  | .windowUpdate s inc => { c2 with recvStreamDelta := bumpAt c2.recvStreamDelta s inc }
  | .rstStream s .refusedStream =>
    { c2 with applicationStreams := c2.applicationStreams.filter (· != s) }
  | _ => c2

/-- Send frames in order. -/
def Conn.sendAll (c : Conn) (out : List Frame) : Conn := out.foldl Conn.afterSend c

/-- Frames sent in order, each allowed by `SendValid` in the state left by the
ones before it. -/
def SendsValid : Conn → List Frame → Prop
  | _, [] => True
  | c, f :: fs => SendValid c f ∧ SendsValid (c.afterSend f) fs

/-- The frames that report an error may go out now: the preface is sent
(§3.4), no field block of this endpoint is in progress (§4.3: "Field blocks
MUST be transmitted as a contiguous sequence of frames"), and no SETTINGS
acknowledgement is owed (§6.5.3: it goes out "immediately"). -/
def Conn.readyToRespond (c : Conn) : Bool :=
  c.prefaceSent && c.sendBlock.isNone && c.settingsToAck.isEmpty

/-- The frames an endpoint may send ahead of an error frame to become ready
to send it (`Conn.readyToRespond`): its preface SETTINGS (§3.4), the
CONTINUATION frames that finish its own field block (§4.3), and the SETTINGS
acknowledgements it owes (§6.5.3). Each must still be allowed by `SendValid`
when sent. -/
def Frame.preliminary : Frame → Bool
  | .continuation .. => true
  | .settings .. => true
  | _ => false

/- RFC 9113 §5.4.1, verbatim:

   An endpoint that encounters a connection error SHOULD first send a
   GOAWAY frame (Section 6.8) with the stream identifier of the last
   stream that it successfully received from its peer.  The GOAWAY frame
   includes an error code (Section 7) that indicates why the connection
   is terminating.  After sending the GOAWAY frame for an error
   condition, the endpoint MUST close the TCP connection.
-/

/-- §6.9.1: "If a sender receives a WINDOW_UPDATE that causes a flow-control
window to exceed this maximum ... for the connection, a GOAWAY frame with an
error code of FLOW_CONTROL_ERROR is sent." -/
def goawayRequired (vs : List Violation) : Bool :=
  vs.any (fun v => v.rule == .windowOverflow && v.scope == .connection && v.mandatory)

/- RFC 9113 §5.4.2, verbatim:

   An endpoint that detects a stream error sends a RST_STREAM frame
   (Section 6.4) that contains the stream identifier of the stream where
   the error occurred.  The RST_STREAM frame includes an error code that
   indicates the type of error.
-/
/- RFC 9113 §5.4.1, verbatim:

   An endpoint that encounters a connection error SHOULD first send a
   GOAWAY frame (Section 6.8) with the stream identifier of the last
   stream that it successfully received from its peer.  The GOAWAY frame
   includes an error code (Section 7) that indicates why the connection
   is terminating.  After sending the GOAWAY frame for an error
   condition, the endpoint MUST close the TCP connection.
-/

/-- §5.4.1, §5.4.2, §6.4, §6.8, §6.9.1: the frames that carry the receiver's
response to a frame breaking the rules `vs`, sent from state `base`. An
accepted or discarded frame is answered by no error frame (the replies an
accepted frame obliges are recorded by `Conn.afterRecv` and sent under
`SendValid`). A stream error is one RST_STREAM on the stream with the error
code ("An endpoint that detects a stream error sends a RST_STREAM frame"). For
a connection error the endpoint "SHOULD first send a GOAWAY frame", which §3.4
allows omitting for an invalid preface and §6.8 for misbehaving peers, except
that §6.9.1 requires it for a connection window overflow; its Last-Stream-ID
obeys the §6.8 rules (`goawayLastViolations`). The connection is then closed
(`Conn.afterRecv`).

The error frame obeys the ordering rules of every frame (§3.4, §4.3, §6.5.3).
When the endpoint is not ready to send it, it first sends what makes it
ready (`Frame.preliminary`): the preface, the rest of its own field block, and
the owed SETTINGS acknowledgements. So a stream error is reported by
RST_STREAM, and a connection window overflow by GOAWAY, also while a field
block or an acknowledgement is outstanding. -/
def ResponseFrames (base : Conn) (vs : List Violation) : Response → List Frame → Prop
  | .accept _, out => out = []
  | .discard, out => out = []
  | .streamError s code, out =>
    ∃ pre, out = pre ++ [.rstStream s code] ∧ pre.all Frame.preliminary = true ∧
      SendsValid base pre ∧ (base.sendAll pre).readyToRespond = true ∧ code.valid = true
  | .connectionError code, out =>
    (out = [] ∧ goawayRequired vs = false) ∨
      ∃ pre last dbg, out = pre ++ [.goaway last code dbg] ∧
        pre.all Frame.preliminary = true ∧ SendsValid base pre ∧
        (base.sendAll pre).readyToRespond = true ∧ code.valid = true ∧
        goawayLastViolations (base.sendAll pre) last = [] ∧
        SendValid (base.sendAll pre) (.goaway last code dbg)
  | .streamAndConnectionError s streamCode connectionCode, out =>
    ∃ pre last dbg,
      out = pre ++ [.rstStream s streamCode, .goaway last connectionCode dbg] ∧
      pre.all Frame.preliminary = true ∧ SendsValid base pre ∧
      (base.sendAll pre).readyToRespond = true ∧ streamCode.valid = true ∧
      SendValid ((base.sendAll pre).afterSend (.rstStream s streamCode))
        (.goaway last connectionCode dbg)

/-- The state the error frames of a response go out from: for a stream error,
after the frame's own transition (§5.1); for a connection error, the state
before the frame, which is not processed (§5.4.1: it "prevents further
processing of the frame layer"). -/
def Conn.responseBase (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) : Conn :=
  match r with
  | .connectionError _ | .streamAndConnectionError _ _ _ => c
  | _ => c.afterRecv h p r
/-- What happens to one endpoint. -/
inductive Event where
  /-- §3.4: a server reads the octets of the client magic (at most 24), and
  sends `out` if they are invalid. -/
  | magic (octets : Bytes) (out : List Frame)
  /-- The endpoint receives one frame (its 9-octet header and exactly its
  payload), responds with `r`, and sends `out` to report an error. -/
  | recv (frame : Bytes) (r : Response) (out : List Frame)
  /-- The endpoint sends a frame on its own. -/
  | send (f : Frame)
  /-- §5.1: "Endpoints MAY use other signals to detect that a peer has
  received the frames that caused the stream to enter the closed state":
  this endpoint has such a signal for stream `s`. -/
  | peerSaw (s : Nat)
  /-- §6.8: accepted stream data is passed to a higher layer that might
  act on it. A framing implementation must record every such delivery. -/
  | process (s : Nat)
  /-- §5.4.3, §6.5: input ends with an optional partial frame. An incomplete
  SETTINGS frame is a connection error, rather than pending input. -/
  | eof (trailing : Bytes) (error : Option ErrorCode) (out : List Frame)
  /-- §5.4.1: "An endpoint can end a connection at any time." -/
  | close

/-- One step of an endpoint, with the receiver's judgements `env`. Nothing happens on a closed connection. -/
inductive Conn.Step (env : Env) : Conn → Event → Conn → Prop
  /-- §3.4: the client magic arrives intact. -/
  | magicValid {c : Conn} :
      c.closed = false → c.magicReceived = false →
      Conn.Step env c (.magic clientMagic []) { c with magicReceived := true }
  /-- §3.4: octets that cannot begin the client magic are an invalid preface:
  "a connection error (Section 5.4.1) of type PROTOCOL_ERROR. A GOAWAY frame
  (Section 6.8) MAY be omitted in this case". -/
  | magicInvalid {c : Conn} {octets : Bytes} {code : ErrorCode} {out : List Frame} :
      c.closed = false → c.magicReceived = false →
      octets.length ≤ clientMagic.length → octets ≠ clientMagic.take octets.length →
      substitutes .protocolError code = true →
      ResponseFrames c [] (.connectionError code) out →
      Conn.Step env c (.magic octets out) ({ c with closed := true }.sendAll out)
  /-- A received frame: an allowed response, its error frames, and the
  resulting state. -/
  | recv {c : Conn} {frame : Bytes} {h : FrameHeader} {p : Bytes} {r : Response}
      {out : List Frame} :
      c.closed = false → c.magicReceived = true →
      parseHeader frame = some (h, p) → p.length = h.length →
      ReceiveAllowed env c h p r →
      ResponseFrames (c.responseBase h p r) (receiveViolations env c h p) r out →
      Conn.Step env c (.recv frame r out)
        (((c.observeSettings env h p r).afterRecv h p r).sendAll out)
  /-- A frame sent on the endpoint's own initiative. -/
  | send {c : Conn} {f : Frame} :
      SendValid c f → Conn.Step env c (.send f) (c.afterSend f)
  /-- §5.1: a signal that the peer processed the frame closing stream `s`. -/
  | peerSaw {c : Conn} (s : Nat) :
      c.closed = false →
      Conn.Step env c (.peerSaw s) { c with streams := c.streams.markPeerSaw s }
  /-- §6.8: only previously accepted application data can be delivered, and
  no delivery can contradict a GOAWAY cutoff already sent. -/
  | process {c : Conn} (s : Nat) :
      c.closed = false → s ∈ c.applicationStreams → c.discardable s = false →
      Conn.Step env c (.process s) (c.markProcessed s)
  /-- §5.4.3: termination without a complete next frame. -/
  | eof {c : Conn} (trailing : Bytes) :
      c.closed = false → splitFrame trailing = none → incompleteSettings trailing = false →
      Conn.Step env c (.eof trailing none []) { c with closed := true }
  /-- §6.5: an incomplete SETTINGS frame is a connection PROTOCOL_ERROR. -/
  | eofSettings {c : Conn} {trailing : Bytes} {code : ErrorCode} {out : List Frame} :
      c.closed = false → incompleteSettings trailing = true →
      substitutes .protocolError code = true →
      ResponseFrames c [conn .incompleteSettings .protocolError] (.connectionError code) out →
      Conn.Step env c (.eof trailing (some code) out) ({ c with closed := true }.sendAll out)
  /-- §5.4.1: the endpoint ends the connection. -/
  | close {c : Conn} : c.closed = false → Conn.Step env c .close { c with closed := true }

/-- The states an endpoint can reach from the start of a connection. The
receive and send rules are meant for these states. -/
inductive Conn.Reachable : Conn → Prop
  | init (r : Role) (L : Hpack.Limits) : Conn.Reachable (Conn.init r L)
  | step {c c' : Conn} (env : Env) (e : Event) :
      Conn.Reachable c → Conn.Step env c e c' → Conn.Reachable c'

/-! ## Replies an endpoint owes (§3.4, §6.5.3, §6.7) -/

/-- The frames an event sends. -/
def Event.sentFrames : Event → List Frame
  | .magic _ out => out
  | .recv _ _ out => out
  | .eof _ _ out => out
  | .send f => [f]
  | _ => []

/-- The frame an event receives and accepts. -/
def Event.accepted : Event → Option Frame
  | .recv _ (.accept f) _ => some f
  | _ => none

/-- `g 0 + ... + g (n - 1)`. -/
def sumBelow (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow g n + g n

/-- An endless run of one endpoint from the start of a connection: its states,
the events between them, and the receiver's judgements at each step. No step
is possible on a closed connection, so an endless run never closes; a run
that closes is finite. -/
structure Conn.Run where
  role : Role
  /-- The endpoint's HPACK implementation limits. -/
  limits : Hpack.Limits
  state : Nat → Conn
  event : Nat → Event
  env : Nat → Env
  start : state 0 = Conn.init role limits
  step : ∀ i, Conn.Step (env i) (state i) (event i) (state (i + 1))

/-- The number of frames with property `q` received and accepted in the
first `n` events. -/
def Conn.Run.received (run : Conn.Run) (q : Frame → Bool)
    (n : Nat) : Nat :=
  sumBelow (fun k => match (run.event k).accepted with
    | some f => if q f then 1 else 0
    | none => 0) n

/-- The number of frames with property `q` sent in the first `n` events. -/
def Conn.Run.sent (run : Conn.Run) (q : Frame → Bool)
    (n : Nat) : Nat :=
  sumBelow (fun k => ((run.event k).sentFrames.filter q).length) n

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

/-- §3.4, §6.5.3, §6.7: every owed reply is sent. "Receivers of a PING frame
that does not include an ACK flag MUST send a PING frame with the ACK flag set
in response"; "Once all values have been processed, the recipient MUST
immediately emit a SETTINGS frame with the ACK flag set"; "The SETTINGS frames
received from a peer as part of the connection preface MUST be acknowledged".

`SendValid` lets a PING ACK answer only an owed PING with the same data
(`SendRule.pingAck`) and a SETTINGS ACK acknowledge only an owed SETTINGS frame
(`SendRule.settingsAck`). PING replies are counted separately for each opaque
payload, so replies to later PINGs cannot hide an unanswered PING with other
data. For every point of the run, replies catch up with requests accepted up
to that point. "Immediately" is the ordering rule `SendRule.settingsAckNotImmediate`
together with this property: the acknowledgement is the next frame sent once
the endpoint's preface is out and its own field block is finished, and it is
sent. A connection may end at any time (§5.4.1: "An endpoint can end a
connection at any time"), which ends what it owes; such a run is finite and
this property is about endless runs. An endpoint conforms when every endless
run of it satisfies this. -/
def Conn.Run.RepliesSent (run : Conn.Run) : Prop :=
  (∀ i, ∃ j, run.received Frame.owesSettingsAck i ≤ run.sent Frame.isSettingsAck j) ∧
  (∀ payload i, ∃ j,
    run.received (fun f => f == .ping false payload) i ≤
      run.sent (fun f => f == .ping true payload) j)

/- RFC 9113 §4.3, verbatim:

   Each field block is processed as a discrete unit.  Field blocks MUST
   be transmitted as a contiguous sequence of frames, with no
   interleaved frames of any other type or from any other stream.  The
   last frame in a sequence of HEADERS or CONTINUATION frames has the
   END_HEADERS flag set.  The last frame in a sequence of PUSH_PROMISE
   or CONTINUATION frames has the END_HEADERS flag set.  This allows a
   field block to be logically equivalent to a single frame.
-/

/-- §4.3, §6.2, §6.6, §6.10: a sender that keeps the connection alive
finishes each field block with END_HEADERS; endless CONTINUATION fragments
cannot substitute for a complete field section. -/
def Conn.Run.BlocksCompleted (run : Conn.Run) : Prop :=
  ∀ i, (run.state i).sendBlock.isSome = true →
    ∃ j, i ≤ j ∧ (run.state j).sendBlock = none

/-- §4.3, §6.5.3, §6.7: a continuing conforming run sends every owed reply
and finishes each field block. -/
def Conn.Run.Conforms (run : Conn.Run) : Prop :=
  run.RepliesSent ∧ run.BlocksCompleted

/-! ## Reading frames promptly (§5.2.2)

RFC 9113 §5.2.2:

   Even with full awareness of the current bandwidth * delay product,
   implementation of flow control can be difficult.  Endpoints MUST read
   and process HTTP/2 frames from the TCP receive buffer as soon as data
   is available.  Failure to read promptly could lead to a deadlock when
   critical frames, such as WINDOW_UPDATE, are not read and acted upon.
   Reading frames promptly does not expose endpoints to resource
   exhaustion attacks, as HTTP/2 flow control limits resource
   commitments.

The endpoint reads octets from the TCP receive buffer through the events
that consume them (`Event.readOctets`): the client magic (§3.4), a frame,
or the trailing octets at the end of input. Processing a frame is the
`Conn.Step` that reads it: its state change, including a WINDOW_UPDATE's
window increase (§6.9), happens in the same step. -/

/-- The octets an event takes from the TCP receive buffer. -/
def Event.readOctets : Event → Bytes
  | .magic octets _ => octets
  | .recv frame _ _ => frame
  | .eof trailing _ _ => trailing
  | _ => []

/-- The octets the first `n` events of a run took from the receive buffer, in
order. -/
def Conn.Run.readBefore (run : Conn.Run) : Nat → Bytes
  | 0 => []
  | n + 1 => run.readBefore n ++ (run.event n).readOctets

/-- §5.2.2: what is in the TCP receive buffer of the run's connection.
`arrived i` is every octet the peer's TCP stream has delivered before event
`i`. Octets arrive in order and stay arrived, and the endpoint reads only
octets that have arrived. -/
structure Conn.Run.Buffer (run : Conn.Run) where
  arrived : Nat → Bytes
  grows : ∀ i, arrived i <+: arrived (i + 1)
  readArrived : ∀ i, run.readBefore (i + 1) <+: arrived i

/-- The octets in the receive buffer before event `i` that the endpoint has
not read. -/
def Conn.Run.Buffer.unread {run : Conn.Run}
    (b : run.Buffer) (i : Nat) : Bytes :=
  (b.arrived i).drop (run.readBefore i).length

/-- §5.2.2: "data is available": the unread octets before event `i` hold the
next thing the endpoint reads in full. Before the client magic that is the
magic's 24 octets (§3.4); after it, a complete frame (§4.1: the 9-octet
header and the payload of the length it gives). -/
def Conn.Run.Buffer.Available {run : Conn.Run}
    (b : run.Buffer) (i : Nat) : Prop :=
  ((run.state i).magicReceived = false ∧ clientMagic.length ≤ (b.unread i).length) ∨
    ((run.state i).magicReceived = true ∧ (splitFrame (b.unread i)).isSome = true)

/-- §5.2.2: "Endpoints MUST read and process HTTP/2 frames from the TCP
receive buffer as soon as data is available." In an endless run, whenever
data is available the endpoint reads it: some later event takes octets from
the buffer. The step that reads a frame processes it (`Conn.Step.recv`).
No event of the model waits on anything outside the connection, so reading
is never held back for the application to consume data first. -/
def Conn.Run.ReadsPromptly (run : Conn.Run) (b : run.Buffer) :
    Prop :=
  ∀ i, b.Available i → ∃ j, i ≤ j ∧ (run.event j).readOctets ≠ []

namespace Examples
def invalidPreface : Event := .magic [0] []
end Examples


end Http2

end
