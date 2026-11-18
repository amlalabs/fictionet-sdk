import Http3EngineSpec
import FictionetEngineHttp3
import Table
import Queue
import Http3Deque

/-! # The translated HTTP/3 engine as a spec state

What each value of the Aeneas translation of `engines/http3/src` means in
`Http3EngineSpec` (namespace `Http3Engine`), and the relation `Rel` between
a translated engine and a spec `Connection`.

The glue is conversion only. Identities and counters are the spec's
naturals; a stream row's fields the engine does not keep are the spec's
initial values. `Lower.Settings` names the configuration's local SETTINGS,
which the spec writes out in the command (`.frame id (.settings
c.localSettings)`).

`Rel` also carries the facts about reachable states the refinement uses:
the row table's keys are distinct, the counters equal the spec's counts,
no epoch barrier is queued outside a restart, a client has no request row,
request rows still receive, and the spec state's push, GOAWAY, deferred
control and QPACK feedback parts are empty (this engine takes no event that
fills them). -/

open Aeneas Aeneas.Std Result
open TableProofs (keyOf valueOf hit Distinct)

namespace Http3EngineRefines

abbrev Engine (ROWS LOWER UPPER : Usize) := fictionet_engine_http3.Http3 ROWS LOWER UPPER

/-! ## Values -/

def role : fictionet_engine_http3.Role → Http3Spec.Role
  | .Client => .client
  | .Server => .server

def direction : fictionet_engine_http3.Direction → Http3Stream.Direction
  | .Bidi => .bidi
  | .Uni => .uni

def request (r : fictionet_engine_http3.OpenRequest) : Http3Stream.OpenRequest :=
  ⟨r.epoch.val, r.ticket.val, direction r.direction⟩

def failure : fictionet_engine_http3.OpenFailure → Http3Stream.OpenFailure
  | .Closed => .closed
  | .Exhausted => .exhausted

def cause : fictionet_engine_http3.CloseCause → Http3Stream.CloseCause
  | .Application code => .application code.val
  | .Transport code => .transport code.val
  | .Tls alert => .tls alert.val
  | .IdleTimeout => .idleTimeout
  | .HandshakeFailure => .handshakeFailure
  | .LocalExhaustion => .localExhaustion
  | .ProviderClosed => .providerClosed

def error : fictionet_engine_http3.Error → Http3Engine.Error
  | .NoError => .noError
  | .General => .general
  | .Internal => .internal
  | .StreamCreation => .streamCreation
  | .ClosedCritical => .closedCritical
  | .FrameUnexpected => .frameUnexpected
  | .Frame => .frame
  | .ExcessiveLoad => .excessiveLoad
  | .Id => .id
  | .Settings => .settings
  | .MissingSettings => .missingSettings
  | .RequestRejected => .requestRejected
  | .RequestCancelled => .requestCancelled
  | .RequestIncomplete => .requestIncomplete
  | .Message => .message
  | .Connect => .connect
  | .VersionFallback => .versionFallback
  | .Decompression => .decompression
  | .EncoderStream => .encoderStream
  | .DecoderStream => .decoderStream
  | .Unknown code => .unknown code.val

def critical : fictionet_engine_http3.Critical → Http3Engine.Critical
  | .Control => .control
  | .Encoder => .encoder
  | .Decoder => .decoder

def kind : fictionet_engine_http3.Kind → Http3Engine.Kind
  | .Prefix => .prefix
  | .Request => .request
  | .Control => .control
  | .Encoder => .encoder
  | .Decoder => .decoder
  | .PushPrefix => .pushPrefix
  | .Ignored => .ignored

/-- A row: the fields the engine keeps, every other field initial. -/
def row (r : fictionet_engine_http3.Row) : Http3Engine.Stream :=
  { kind := kind r.kind, isLocal := r.«local», receivingOpen := r.receiving_open,
    sendingOpen := r.sending_open, settingsSeen := r.settings_seen }

def lower (c : Http3Engine.Config) : fictionet_engine_http3.Lower → Http3Engine.Lower
  | .RequestOpen r => .requestOpen (request r)
  | .Prefix stream k => .prefix stream.val (critical k).type
  | .Settings stream => .frame stream.val (.settings c.localSettings)
  | .Reset stream e => .reset stream.val (error e)
  | .Stop stream e => .stop stream.val (error e)
  | .Close e => .close (error e)
  | .Shutdown k => .shutdown (cause k)
  | .Keepalive => .keepalive
  | .DiscardEarly old new => .discardEarly old.val new.val

def upper : fictionet_engine_http3.Upper → Http3Engine.Upper
  | .Allocated r stream => .allocated (request r) stream.val
  | .AllocationFailed r reason => .allocationFailed (request r) (failure reason)
  | .Closed k => .closed (cause k)
  | .Fallback => .fallback
  | .NewConnection => .newConnection

/-- A translated event is a spec event. Unknown stream octets are named by
their count: any spec octets of that length. -/
def EventRel : fictionet_engine_http3.Event → Http3Engine.Event → Prop
  | .SendOpportunity, e => e = .sendOpportunity
  | .OpenQpack k, e => e = .openQpack (critical k)
  | .Allocate d, e => e = .allocate (direction d)
  | .AbandonAllocation d stream, e => e = .abandonAllocation (direction d) stream.val
  | .RetireStream stream, e => e = .retireStream stream.val
  | .Opened r stream, e => e = .opened (request r) stream.val
  | .OpenFailed r reason, e => e = .openFailed (request r) (failure reason)
  | .PeerOpen stream, e => e = .peerOpen stream.val
  | .Prefix stream k stop, e => e = .prefix stream.val k.val stop
  | .UnknownData stream length, e =>
      ∃ bytes : Http3Engine.Bytes, bytes.length = length.val ∧ e = .unknownData stream.val bytes
  | .Finish stream, e => e = .finish stream.val
  | .Reset stream err, e => e = .reset stream.val (error err)
  | .Stop stream err, e => e = .stop stream.val (error err)
  | .Tick now, e => e = .tick now.val
  | .TransportActivity, e => e = .transportActivity
  | .EarlyOutcome epoch accepted, e => e = .earlyOutcome epoch.val accepted
  | .EarlyRestarted old new, e => e = .earlyRestarted old.val new.val
  | .Excessive, e => e = .excessive
  | .Keepalive, e => e = .keepalive
  | .IdleClose, e => e = .idleClose
  | .GracefulClose, e => e = .gracefulClose
  | .AbortConnection, e => e = .abortConnection
  | .TransportClosed k, e => e = .transportClosed (cause k)
  | .OriginInvalid, e => e = .originInvalid
  | .ServiceUnavailable, e => e = .serviceUnavailable

/-- The translated configuration is the spec configuration's scalars. The
spec's HTTP services, settings list and static table are the owner's; the
engine keeps only whether the settings advertise a dynamic table. -/
structure ConfigRel (cfg : fictionet_engine_http3.Config) (c : Http3Engine.Config) : Prop where
  role : c.role = role cfg.role
  decoder : cfg.decoder_required = decide (Http3Engine.DecoderRequired c)
  maxBidirectional : c.maxBidirectional = cfg.max_bidirectional.val
  bidirectionalCredit : c.bidirectionalCredit = cfg.bidirectional_credit.val
  maxUnidirectional : c.maxUnidirectional = cfg.max_unidirectional.val
  unidirectionalCredit : c.unidirectionalCredit = cfg.unidirectional_credit.val
  pushWait : c.pushWaitMilliseconds = cfg.push_wait.val
  idleTimeout : c.idleTimeoutMilliseconds = cfg.idle_timeout.val
  rememberedPushes : c.maximumRememberedPushes = cfg.maximum_remembered_pushes.val
  unknownBytes : c.maximumUnknownBytes = cfg.maximum_unknown_bytes.val
  localStreams : c.maximumLocalStreams = cfg.maximum_local_streams.val

/-! ## The row table -/

abbrev Rows := List (Option (U64 × fictionet_engine_http3.Row))

/-- The row a stream identity names: the first row holding that key. -/
def lookup (rows : Rows) (id : Nat) : Option fictionet_engine_http3.Row :=
  match rows.findIdx? (hit (fun k => decide (k.val = id))) with
  | some i => rows[i]?.bind valueOf
  | none => none

/-- The keys held, in row order. -/
def keysOf (rows : Rows) : List Nat := rows.filterMap fun o => (keyOf o).map (·.val)

/-- The spec's request rows: the count the engine keeps as `messages`. -/
def isRequest (a : Http3Engine.Connection) (id : Nat) : Bool :=
  match a.streams id with
  | some r => r.kind == .request
  | none => false

/-! ## The relation -/

/-- The translated engine `s` is the spec connection `a` under configuration
`c`. -/
structure Rel {ROWS LOWER UPPER : Usize} (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER)
    (a : Http3Engine.Connection) : Prop where
  config : ConfigRel s.config c
  closed : a.closed = s.closed
  restart : a.restartPending = s.restart_pending.map (·.val)
  early : a.earlyPending = s.early_pending
  now : a.now = s.now.val
  lastActivity : a.lastActivity = s.last_activity.val
  epoch : a.epoch = s.epoch.val
  opening : a.opening = s.opening.map request
  applicationBidi : a.applicationBidi = s.application_bidi.map request
  applicationUni : a.applicationUni = s.application_uni.map request
  availableBidi : a.availableBidi = s.available_bidi.map (·.val)
  availableUni : a.availableUni = s.available_uni.map (·.val)
  ticket : a.nextOpenTicket = if s.tickets_spent then Http3Stream.counterBound else s.next_ticket.val
  localControl : a.localControl = s.local_control.map (·.val)
  localEncoder : a.localEncoder = s.local_encoder.map (·.val)
  localDecoder : a.localDecoder = s.local_decoder.map (·.val)
  peerControl : a.peerControl = s.peer_control.map (·.val)
  peerEncoder : a.peerEncoder = s.peer_encoder.map (·.val)
  peerDecoder : a.peerDecoder = s.peer_decoder.map (·.val)
  originUsable : a.originUsable = s.origin_usable
  unknownBytes : a.unknownBytes = s.unknown_bytes.val
  /-- The provider commands, front first. -/
  lowerHeld : ∃ xs, Http3DequeProofs.Holds s.lower xs ∧ a.lower = xs.map (lower c)
  /-- The notifications, oldest first. -/
  upperHeld : ∃ ys, QueueProofs.Holds s.upper ys ∧ a.upper = ys.map upper
  /-- The rows. -/
  distinct : Distinct s.rows.rows.val
  streams : ∀ id, a.streams id = (lookup s.rows.rows.val id).map row
  streamIds : a.streamIds.Perm (keysOf s.rows.rows.val)
  peerBidi : s.peer_bidi.val = Http3Engine.peerRowCount c a true
  peerUni : s.peer_uni.val = Http3Engine.peerRowCount c a false
  messages : s.messages.val = a.streamIds.countP (isRequest a)
  /-- What this engine never fills. -/
  pushIds : a.pushIds = []
  pushes : ∀ push, a.pushes push = none
  sentGoaway : a.sentGoaway = none
  peerGoaway : a.peerGoaway = none
  deferred : a.deferredControl = []
  feedback : a.qpack.feedback = []
  reported : a.qpack.decoding.insertCount ≤ a.qpack.reportedReceived
  /-- Facts of every reachable state. -/
  barriers : a.restartPending = none → ∀ out ∈ a.lower, out.epochBarrier = false
  clientRequests : ∀ id r, a.streams id = some r → r.kind = .request → c.role = .server
  requestsOpen : ∀ id r, a.streams id = some r → r.kind = .request →
    r.receivingOpen = true ∧ id % 4 < 2 ∧ Http3Engine.localStreamId c id = false

end Http3EngineRefines
