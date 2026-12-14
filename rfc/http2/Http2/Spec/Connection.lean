import HpackReference
import Http2.Spec.Core
import Http2.Spec.Connection.RfcQuotes1
import Http2.Spec.Connection.RfcQuotes2

section

namespace Http2
open Violation

/-! ## Stream states (§5.1, §5.1.1) -/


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


/-- §5.1.1: the endpoint that initiates stream `s`: odd identifiers are the
client's, even identifiers the server's. -/
def initiatorOf (s : Nat) : Role := if s % 2 == 1 then .client else .server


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


/-- §5.1: the state after this endpoint sends RST_STREAM ("Either endpoint
can send a RST_STREAM frame ... causing it to transition immediately to
closed"). -/
def StreamState.afterLocalReset : StreamState → StreamState
  | .closed by_ _ saw => .closed by_ true saw
  | .open | .halfClosedLocal => .closed (.localReset true) true false
  | _ => .closed (.localReset false) true false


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


/-- §5.1: this endpoint has a signal that the peer processed the frames that
closed stream `s`. -/
def Streams.markPeerSaw (ss : Streams) (s : Nat) : Streams :=
  match ss.state s with
  | .closed by_ r _ => ss.set s (.closed by_ r true)
  | _ => ss

/-! ## Settings (§6.5) -/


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


/-- §6.5, §6.5.3: settings are processed in the order they appear; the value
of each setting is the last one seen. -/
def Settings.applyAll (s : Settings) (ps : List Setting) : Settings :=
  ps.foldl Settings.apply s

/-- The SETTINGS_HEADER_TABLE_SIZE values in a SETTINGS frame, in order. -/
def headerTableSizes (ps : List Setting) : List Nat :=
  (ps.filter (fun p => SettingId.ofNat p.id == .headerTableSize)).map (·.value)


/-- §4.3.1: the SETTINGS_HEADER_TABLE_SIZE values of an acknowledged SETTINGS
frame take effect, in order, as the maximum the HPACK context allows
(`Hpack.Ctx.setLimit`, RFC 7541 §4.2 and §6.3). -/
def acknowledgeTableSizes (x : Hpack.Ctx) (ps : List Setting) : Hpack.Ctx :=
  (headerTableSizes ps).foldl Hpack.Ctx.setLimit x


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


/-- §5.1.2: the number of active streams initiated by `r`. -/
def Streams.activeCount (ss : Streams) (r : Role) : Nat :=
  (ss.ids.filter fun s => initiatorOf s == r && (ss.state s).active).length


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


/-- §6.5.2, §6.6: the peer holds SETTINGS_ENABLE_PUSH = 0 for this endpoint
whatever it has processed: this endpoint set it to 0, the peer acknowledged
it, and no later SETTINGS frame changes it. -/
def Conn.pushDisabled (c : Conn) : Bool :=
  c.localAcked.enablePush == 0 && c.localViews.all (·.enablePush == 0)

/-- §6.9.2: the largest SETTINGS_INITIAL_WINDOW_SIZE the peer may be holding
for this endpoint. -/
def Conn.localInitialWindowMax (c : Conn) : Nat :=
  c.localViews.foldl (fun m s => max m s.initialWindowSize) 0


/-- §6.8: frames this endpoint may discard after sending GOAWAY: on streams
initiated by the peer "with identifiers higher than the identified last
stream". -/
def Conn.discardable (c : Conn) (s : Nat) : Bool :=
  match c.lastGoawaySent with
  | some last => c.role.peer.initiates s && s > last
  | none => false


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


/-- §4.3 and RFC 7541 §3.1: a header field decoded from the first octets of a
field block may be delivered before END_HEADERS: some prefix of the octets
received so far decodes, following the encoder's rules, to at least one
field (`Hpack.Reference.decode`, which decides `Hpack.Decodes`). -/
def Conn.hasDecodedField (c : Conn) (block : Bytes) : Bool :=
  (List.range (block.length + 1)).any fun n =>
    match Hpack.Reference.decode c.hpackLimits c.decoder (block.take n) with
    | some (fields, _) => !fields.isEmpty
    | none => false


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

/-- §4.2, §6.5.2: the SETTINGS_MAX_FRAME_SIZE limit for a selected snapshot,
or the largest possible value when used as an isolated check. -/
def sizeLimitViolations (c : Conn) (h : FrameHeader) (view : Option Settings := none) :
    List Violation :=
  if h.length > (view.map (·.maxFrameSize)).getD c.localMaxFrameSize then
    [sizeViolation .exceedsMaxFrameSize (FrameType.ofNat h.type) h.streamId]
  else []



/-- §4.3, §5.5, §6.2, §6.6, §6.10: field block contiguity. -/
def fieldBlockViolations (c : Conn) (h : FrameHeader) : List Violation :=
  let t := FrameType.ofNat h.type
  match c.recvBlock with
  | some (s, _) =>
    if t == .continuation && h.streamId == s then []
    else [conn .fieldBlockInterrupted .protocolError]
  | none => if t == .continuation then [conn .unexpectedContinuation .protocolError] else []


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



end Http2

end
