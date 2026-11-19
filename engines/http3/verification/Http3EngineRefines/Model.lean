import Http3EngineSpec
import FictionetEngineHttp3
import Deque
import Http3EngineRefines.Rows

/-! # The translated HTTP/3 engine as a spec state

What each value of the Aeneas translation of `engines/http3/src` means in
`Http3EngineSpec` (namespace `Http3Engine`), and the relation `Rel` between
a translated engine and a spec `Connection`.

The glue is conversion only. Identities and counters are the spec's
naturals; a stream row's fields the engine does not keep are the spec's
initial values. `Lower.Settings` names the configuration's local SETTINGS,
which the spec writes out in the command (`.frame id (.settings
c.localSettings)`).

`Rel` relates every field of the spec connection. The fields no event of
this engine changes yet (the GOAWAY floor, deferred control frames, the
QPACK tables and counts, and the promised-push count) are related to their
initial values in `Unfilled`; the transitions that change them are not
written. The owed QPACK feedback is the engine's `feedback` deque; the
pushes are the engine's push table. `Rel` also carries the facts about
reachable states the refinement uses: the queue charges and the capacity
bound (`Output.Bounded`), the counts, no epoch barrier outside a restart, a
client has no request row, a request row still receiving has taken
nothing, and every push remembered is a cancelled one a client allowed,
with every permission it granted still held. -/

open Aeneas Aeneas.Std Result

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

def scope : fictionet_engine_http3.Scope → Http3Engine.Scope
  | .Stream => .stream
  | .Connection => .connection

/-- A fault the byte reader found. -/
def fault (f : fictionet_engine_http3.Fault) : Http3Engine.Fault := ⟨error f.error, scope f.scope⟩

/-- A decoder-stream instruction the QPACK reader read (RFC 9204 section 4.4). -/
def decoderInstr : fictionet_engine_http3.DecoderInstruction → Http3Engine.DecoderInstr
  | .SectionAck w => .sectionAck w.val
  | .StreamCancel w => .streamCancel w.val
  | .InsertCountIncrement n => .insertCountIncrement n.val

/-- The encoder-stream instructions that carry no octets (RFC 9204 sections
4.3.1 and 4.3.4). -/
def encoderInstr : fictionet_engine_http3.EncoderInstruction → Http3Engine.EncoderInstr
  | .SetCapacity n => .setCapacity n.val
  | .Duplicate r => .duplicate r.val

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

/-- The Required Insert Count of a section begun. -/
def requiredSection (r : fictionet_engine_http3.RequiredSection) : Http3Engine.RequiredSection :=
  ⟨r.encoded.val, r.required.val, r.arrival.val, r.push.map (·.val)⟩

/-- The whole prefix of a section begun. -/
def startedSection (h : fictionet_engine_http3.StartedSection) : Http3Engine.StartedSection :=
  ⟨⟨h.encoded.val, h.sign, h.delta.val⟩, h.required.val,
    (Http3Engine.prefixBase h.required.val h.sign h.delta.val).getD 0, h.arrival.val, h.push.map (·.val)⟩

/-- A section prefix as the QPACK reader delivers it. -/
def prefixOf (p : fictionet_proto_qpack.qpack.Prefix) : Qpack.Interface.Prefix :=
  ⟨p.insert_count.val, p.sign, p.delta_base.val⟩

theorem prefixOf_iff {p q : fictionet_proto_qpack.qpack.Prefix} : prefixOf p = prefixOf q ↔ p = q := by
  constructor
  · intro h
    obtain ⟨e, sg, d⟩ := p
    obtain ⟨e', sg', d'⟩ := q
    simp only [prefixOf, Qpack.Interface.Prefix.mk.injEq] at h
    obtain ⟨h1, rfl, h3⟩ := h
    rw [UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h3]
  · rintro rfl; rfl

/-- A kept Required Insert Count is the one its encoding stands for
against the inserts at its arrival (RFC 9204 section 4.5.1.1). -/
def PendingValid (c : Http3Engine.Config) (p : List Http3Engine.Pending) : Prop :=
  ∀ count, p = [.required count] →
    Http3Engine.reconstructRequired (Http3Engine.settingsValues c.localSettings).table count.arrival
      count.encoded = some count.required

theorem pendingValid_nil (c : Http3Engine.Config) : PendingValid c [] := fun _ h => by cases h

theorem pendingValid_started (c : Http3Engine.Config) (h : Http3Engine.StartedSection) :
    PendingValid c [.started h] := fun _ e => by cases e

/-- The section a row has begun, as the spec's pending list. -/
@[simp] def pendingOf : fictionet_engine_http3.Pending → List Http3Engine.Pending
  | .Empty => []
  | .Required r => [.required (requiredSection r)]
  | .Started h => [.started (startedSection h)]

/-- What a row's sending half has sent. -/
def sendingOf : fictionet_engine_http3.Sending → Http3Engine.Message
  | .Initial => {}
  | .Finished => { phase := .finished, complete := true }

@[simp] theorem sendingOf_initial : sendingOf .Initial = {} := rfl

theorem sendingOf_inj {x y : fictionet_engine_http3.Sending} (h : sendingOf x = sendingOf y) : x = y := by
  cases x <;> cases y <;> first | rfl | simp [sendingOf] at h

/-- A row: the fields the engine keeps, every other field initial. -/
def row (r : fictionet_engine_http3.Row) : Http3Engine.Stream :=
  { kind := kind r.kind, isLocal := r.«local», receivingOpen := r.receiving_open,
    sendingOpen := r.sending_open, settingsSeen := r.settings_seen,
    peerAskedRejected := r.peer_asked_rejected,
    sending := sendingOf r.sending,
    receiving := if r.receiving_abandoned then { phase := .abandoned } else {},
    cancellationNotified := r.cancellation_notified, decodingAbandoned := r.decoding_abandoned,
    pending := pendingOf r.pending }

theorem pending_empty {p : fictionet_engine_http3.Pending} (h : pendingOf p = []) : p = .Empty := by
  cases p <;> simp_all

theorem kind_inj {k k' : fictionet_engine_http3.Kind} (h : kind k = kind k') : k = k' := by
  cases k <;> cases k' <;> simp_all [kind]

theorem u64_val_inj {x y : U64} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h

theorem push_inj {p q : Option U64} (h : p.map (·.val) = q.map (·.val)) : p = q := by
  cases p <;> cases q <;> simp_all
  exact u64_val_inj h

theorem push_map_iff {p q : Option U64} : p.map (·.val) = q.map (·.val) ↔ p = q :=
  ⟨push_inj, fun h => by rw [h]⟩

theorem pendingOf_inj {p q : fictionet_engine_http3.Pending} (h : pendingOf p = pendingOf q) : p = q := by
  cases p with
  | Empty => cases q <;> simp_all [pendingOf]
  | Required r =>
    cases q with
    | Required r' =>
      obtain ⟨e, rq, ar, pu⟩ := r
      obtain ⟨e', rq', ar', pu'⟩ := r'
      simp only [pendingOf, requiredSection, List.cons.injEq, Http3Engine.Pending.required.injEq,
        Http3Engine.RequiredSection.mk.injEq, and_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      rw [u64_val_inj h1, u64_val_inj h2, u64_val_inj h3, push_inj h4]
    | _ => simp_all [pendingOf]
  | Started s =>
    cases q with
    | Started s' =>
      obtain ⟨e, sg, d, rq, ar, pu⟩ := s
      obtain ⟨e', sg', d', rq', ar', pu'⟩ := s'
      simp only [pendingOf, startedSection, List.cons.injEq, Http3Engine.Pending.started.injEq,
        Http3Engine.StartedSection.mk.injEq, Qpack.Interface.Prefix.mk.injEq, and_true] at h
      obtain ⟨⟨h1, h2, h3⟩, h4, -, h6, h7⟩ := h
      rw [u64_val_inj h1, h2, u64_val_inj h3, u64_val_inj h4, u64_val_inj h6, push_inj h7]
    | _ => simp_all [pendingOf]

/-- The spec row names the engine row. -/
theorem row_inj {v v' : fictionet_engine_http3.Row} (h : row v = row v') : v = v' := by
  obtain ⟨k, l, ro, so, ss, par, ra, cn, da, pe, se⟩ := v
  obtain ⟨k', l', ro', so', ss', par', ra', cn', da', pe', se'⟩ := v'
  have hk := kind_inj (congrArg Http3Engine.Stream.kind h)
  have hph := congrArg (fun r => r.receiving.phase) h
  have hpe := pendingOf_inj (congrArg Http3Engine.Stream.pending h)
  have hse := sendingOf_inj (congrArg Http3Engine.Stream.sending h)
  simp only [row, Http3Engine.Stream.mk.injEq] at h
  subst hk hpe hse
  cases ra <;> cases ra' <;> simp_all

/-- The status a `Status` command sends. -/
def statusCode : fictionet_engine_http3.Status → Nat
  | .FieldsTooLarge => 431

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
  | .StreamCancel decoder stream => .decoder decoder.val (.streamCancel stream.val)
  | .Goaway stream bound => .frame stream.val (.goaway bound.val)
  | .MaxPushId stream push => .frame stream.val (.maxPushId push.val)
  | .Status stream status => .frame stream.val (.headers (Http3Engine.literalSection (Http3Engine.statusFields (statusCode status))))
  | .Finish stream => .finish stream.val
  | .Encoder stream i => .encoder stream.val (encoderInstr i)

def upper : fictionet_engine_http3.Upper → Http3Engine.Upper
  | .Allocated r stream => .allocated (request r) stream.val
  | .AllocationFailed r reason => .allocationFailed (request r) (failure reason)
  | .Closed k => .closed (cause k)
  | .Fallback => .fallback
  | .NewConnection => .newConnection
  | .Cancelled stream e retry => .cancelled stream.val (error e) retry
  | .RequestAborted stream => .requestAborted stream.val
  | .Goaway bound => .goaway bound.val

/-- The peer settings the engine keeps, as the spec's `Settings`. -/
def settings (p : fictionet_engine_http3.PeerSettings) : Http3Engine.Settings :=
  { fields := p.fields.map (·.val), table := p.table.val, blocked := p.blocked.val }

/-- The shortest encoding of a SETTINGS payload (RFC 9114 section 7.2.4,
RFC 9000 section 16). -/
def settingsWire (ss : List Http3Spec.Setting) : Http3Engine.Bytes :=
  ss.flatMap fun x => Wire.Varint.write x.id ++ Wire.Varint.write x.value

/-- A Rust peer frame is a spec frame. A SETTINGS frame is named by what
the engine keeps of its entries. The entries are variable-length integers,
and some SETTINGS payload of a length a frame can carry reads back as
them. An unknown frame is named by its length. Only frames some raw frame decodes to are named: their integers are
variable-length integers, and an unknown frame has a type with no defined
payload (`decodePeerFrame`). -/
def FrameRel : fictionet_engine_http3.PeerFrame → Http3Engine.Frame → Prop
  | .Settings sf, v => ∃ ss, v = .settings ss ∧
      (∀ x ∈ ss, Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value) ∧
      (∃ wire : Http3Engine.Bytes, Http3Spec.settingsParams wire = (ss, true) ∧ Http3Engine.VarInt wire.length) ∧
      settings sf.values = Http3Engine.settingsValues ss ∧
      sf.reserved = ss.any (fun x => Http3Spec.isReservedH2Setting x.id) ∧
      sf.distinct = decide (ss.map Http3Spec.Setting.id).Nodup
  | .Goaway bound, v => v = .goaway bound.val ∧ Http3Engine.VarInt bound.val
  | .MaxPushId push, v => v = .maxPushId push.val ∧ Http3Engine.VarInt push.val
  | .CancelPush push, v => v = .cancelPush push.val ∧ Http3Engine.VarInt push.val
  | .Unknown kind length, v =>
      ∃ bytes : Http3Engine.Bytes, bytes.length = length.val ∧ v = .unknown kind.val bytes ∧
        Http3Engine.VarInt kind.val ∧ Http3Engine.VarInt length.val ∧
        (Http3Spec.isReservedH2FrameType kind.val = true ∨ Http3Spec.isDefinedFrameType kind.val = false)

/-- An owed Stream Cancellation, as the spec's feedback list holds it. -/
def owed (stream : U64) : Http3Engine.DecoderInstr × Nat := (.streamCancel stream.val, 0)

/-- A translated event is a spec event. Unknown stream octets and DATA
payload are named by their count: any spec octets of that length. No row
this engine keeps reads DATA payload (a request row has taken no HEADERS),
so the octets never matter yet; `DataChunk` carries them once request rows
take HEADERS (brief step 3b). -/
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
  | .DataChunk stream length, e =>
      ∃ bytes : Http3Engine.Bytes, bytes.length = length.val ∧ e = .dataChunk stream.val bytes
  | .Malformed stream f, e => e = .malformed stream.val (fault f)
  | .Frame stream f duplicates, e =>
      ∃ v excess repair, FrameRel f v ∧ e = .frame stream.val v duplicates excess repair
  | .Decoder stream i, e => e = .decoder stream.val (decoderInstr i)
  | .Encoder stream i, e => e = .encoder stream.val (encoderInstr i)
  | .SectionRequired stream push encoded, e =>
      e = .sectionRequired stream.val (push.map (·.val)) encoded.val
  | .SectionPrefix stream push p, e =>
      e = .sectionPrefix stream.val (push.map (·.val)) (prefixOf p)
  | .SectionTooLarge stream minimum, e => e = .sectionTooLarge stream.val minimum.val
  | .Finish stream, e => e = .finish stream.val
  | .Reset stream err, e => e = .reset stream.val (error err)
  | .Stop stream err, e => e = .stop stream.val (error err)
  | .StopReading stream, e => e = .stopReading stream.val
  | .CancelRequest stream err, e => e = .cancelRequest stream.val (error err)
  | .SendGoaway bound, e => e = .sendGoaway bound.val
  | .GracefulClose, e => e = .gracefulClose
  | .Feedback i, e => e = .feedback (decoderInstr i)
  | .Encode i, e => e = .encode (encoderInstr i) none
  | .IncreasePush push, e => e = .increasePush push.val
  | .Tick now, e => e = .tick now.val
  | .TransportActivity, e => e = .transportActivity
  | .EarlyOutcome epoch accepted, e => e = .earlyOutcome epoch.val accepted
  | .EarlyRestarted old new, e => e = .earlyRestarted old.val new.val
  | .Excessive, e => e = .excessive
  | .Keepalive, e => e = .keepalive
  | .IdleClose, e => e = .idleClose
  | .AbortConnection, e => e = .abortConnection
  | .TransportClosed k, e => e = .transportClosed (cause k)
  | .OriginInvalid, e => e = .originInvalid
  | .ServiceUnavailable, e => e = .serviceUnavailable
  | .Drain l u, e => e = .drain l.val u.val

/-- The translated configuration is the spec configuration's scalars. The
spec's HTTP services, settings list and static table are the owner's; the
engine keeps how many local settings there are, whether they advertise a
dynamic table, and the field section size they advertise. -/
structure ConfigRel (cfg : fictionet_engine_http3.Config) (c : Http3Engine.Config) : Prop where
  role : c.role = role cfg.role
  decoder : cfg.decoder_required = decide (Http3Engine.DecoderRequired c)
  settings : c.localSettings.length = cfg.settings_count.val
  fieldMax : c.fieldMax = cfg.field_max.val
  maxBidirectional : c.maxBidirectional = cfg.max_bidirectional.val
  bidirectionalCredit : c.bidirectionalCredit = cfg.bidirectional_credit.val
  maxUnidirectional : c.maxUnidirectional = cfg.max_unidirectional.val
  unidirectionalCredit : c.unidirectionalCredit = cfg.unidirectional_credit.val
  pushWait : c.pushWaitMilliseconds = cfg.push_wait.val
  idleTimeout : c.idleTimeoutMilliseconds = cfg.idle_timeout.val
  rememberedPushes : c.maximumRememberedPushes = cfg.maximum_remembered_pushes.val
  unknownBytes : c.maximumUnknownBytes = cfg.maximum_unknown_bytes.val
  localStreams : c.maximumLocalStreams = cfg.maximum_local_streams.val
  /-- A request with no fields may be retried (`RetrySafe` of a row this
  engine keeps). -/
  idempotent : cfg.idempotent_empty = true ↔ c.http.idempotent []
  /-- The local SETTINGS_QPACK_MAX_TABLE_CAPACITY and
  SETTINGS_QPACK_BLOCKED_STREAMS (RFC 9204 section 5). -/
  table : (Http3Engine.settingsValues c.localSettings).table = cfg.table_capacity_bytes.val
  blocked : (Http3Engine.settingsValues c.localSettings).blocked = cfg.blocked_streams_max.val

/-- The output capacity of a translated configuration. -/
def capacity (cfg : fictionet_engine_http3.Config) : Http3Engine.Interface.Output.Capacity :=
  ⟨cfg.capacity.lower.val, cfg.capacity.upper.val, cfg.capacity.outstanding.val,
    cfg.capacity.mandatory.val, cfg.capacity.lower_items.val, cfg.capacity.upper_items.val⟩

/-- What `new` checked (`fits`): the types hold every row and item the
configuration admits, and no charge sum overflows. -/
structure Fits (ROWS LOWER UPPER : Usize) (cfg : fictionet_engine_http3.Config) : Prop where
  rows : cfg.max_bidirectional.val + cfg.max_unidirectional.val + cfg.maximum_local_streams.val + 3 ≤ ROWS.val
  /-- The push table holds every push a client may remember. -/
  pushes : cfg.maximum_remembered_pushes.val ≤ ROWS.val
  /-- The command queue holds the application items and the mandatory
  commands (each charges at least one). -/
  lower : cfg.capacity.lower_items.val + cfg.capacity.mandatory.val ≤ LOWER.val
  /-- The notification queue holds the notification items. -/
  upper : cfg.capacity.upper_items.val ≤ UPPER.val
  capacityLower : cfg.capacity.lower.val < 2 ^ 62
  capacityMandatory : cfg.capacity.mandatory.val < 2 ^ 62
  capacityUpper : cfg.capacity.upper.val < 2 ^ 62
  lowerItems : cfg.capacity.lower_items.val < 2 ^ 62
  upperItems : cfg.capacity.upper_items.val < 2 ^ 62
  settings : cfg.settings_count.val < 2 ^ 62

/-- The counts `new` keeps below 2^62 beyond those `Fits` names. -/
structure Small (cfg : fictionet_engine_http3.Config) : Prop where
  fieldMax : cfg.field_max.val < 2 ^ 62
  maxBidirectional : cfg.max_bidirectional.val < 2 ^ 62
  maxUnidirectional : cfg.max_unidirectional.val < 2 ^ 62
  localStreams : cfg.maximum_local_streams.val < 2 ^ 62
  tableCapacity : cfg.table_capacity_bytes.val < 2 ^ 62

/-! ## The rows -/

abbrev Entries := List (U64 × fictionet_engine_http3.Row)

/-- The row a stream identity names. -/
def lookup (rs : Entries) (id : Nat) : Option Http3Engine.Stream :=
  (rs.find? fun p => p.1.val == id).map fun p => row p.2

/-- The spec's request rows: the count the engine keeps as `messages`. -/
def isRequest (a : Http3Engine.Connection) (id : Nat) : Bool :=
  match a.streams id with
  | some r => r.kind == .request
  | none => false

/-- The number of local critical streams not yet open. -/
def unopened (a : Http3Engine.Connection) : Nat :=
  [a.localControl, a.localEncoder, a.localDecoder].countP Option.isNone

/-! ## The pushes -/

/-- A push the engine remembers: the fields it keeps, every other field
initial (no promise, no stream). -/
def pushRow (p : fictionet_engine_http3.Push) : Http3Engine.Push :=
  { cancelled := p.cancelled, firstSeen := p.first_seen.val }

abbrev PushEntries := List (U64 × fictionet_engine_http3.Push)

/-- The push a push ID names. -/
def lookupPush (ps : PushEntries) (id : Nat) : Option Http3Engine.Push :=
  (ps.find? fun p => p.1.val == id).map fun p => pushRow p.2

/-! ## The relation -/

/-- The spec fields no event of this engine changes yet, at the values
`initial` gives them. -/
structure Unfilled (c : Http3Engine.Config) (a : Http3Engine.Connection) : Prop where
  goawayFloor : a.goawayFloor = 0
  deferred : a.deferredControl = []
  /-- Every QPACK field but the owed feedback (`Core.feedbackHeld`) and
  the decoder's insert count (`Core.insertCount`). The engine owes no
  Insert Count Increment: every insert is reported (RFC 9204 section
  4.4.3). The decoder's table holds no entry: the engine reads no insert
  (brief step 3d); its capacity is `Core.decoderCapacity`. The encoder's
  table holds no entry either (the engine sends no insert); its capacity is
  `Core.encoderCapacity`. -/
  qpack : a.qpack =
    { feedback := a.qpack.feedback
      encoding := { capacity := a.qpack.encoding.capacity }
      decoding := { insertCount := a.qpack.decoding.insertCount, capacity := a.qpack.decoding.capacity }
      reportedReceived := a.qpack.decoding.insertCount }
  pushCount : a.pushCount = 0

/-- The translated engine `s` is the spec connection `a` under configuration
`c`, before the capacity check: everything but `Output.Bounded`. -/
structure Core {ROWS LOWER UPPER : Usize} (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER)
    (a : Http3Engine.Connection) : Prop where
  config : ConfigRel s.config c
  fits : Fits ROWS LOWER UPPER s.config
  small : Small s.config
  /-- The capacity meets the spec's floor (`new` checked it; the
  configuration never changes). -/
  floor : Http3Engine.Interface.Output.Floor c (capacity s.config)
  closed : a.closed = s.closed
  restart : a.restartPending = s.restart_pending.map (·.val)
  early : a.earlyPending = s.early_pending
  earlyAttempted : a.negotiated.earlyAttempted = s.early_attempted
  earlyAccepted : a.negotiated.earlyAccepted = s.early_accepted
  now : a.now = s.now.val
  lastActivity : a.lastActivity = s.last_activity.val
  epoch : a.epoch = s.epoch.val
  opening : a.opening = s.opening.map request
  applicationBidi : a.applicationBidi = s.application_bidi.map request
  applicationUni : a.applicationUni = s.application_uni.map request
  availableBidi : a.availableBidi = s.available_bidi.map (·.val)
  availableUni : a.availableUni = s.available_uni.map (·.val)
  ticket : a.nextOpenTicket = if s.tickets_spent then Http3Stream.counterBound else s.next_ticket.val
  ticketFloor : 3 ≤ a.nextOpenTicket
  localControl : a.localControl = s.local_control.map (·.val)
  localEncoder : a.localEncoder = s.local_encoder.map (·.val)
  localDecoder : a.localDecoder = s.local_decoder.map (·.val)
  peerControl : a.peerControl = s.peer_control.map (·.val)
  peerEncoder : a.peerEncoder = s.peer_encoder.map (·.val)
  peerDecoder : a.peerDecoder = s.peer_decoder.map (·.val)
  originUsable : a.originUsable = s.origin_usable
  unknownBytes : a.unknownBytes = s.unknown_bytes.val
  /-- The peer's control stream: its SETTINGS, GOAWAY and MAX_PUSH_ID. -/
  peerSettings : a.peerSettings = settings s.peer_settings
  remembered : a.negotiated.remembered.getD {} = settings s.remembered
  settingsReceived : a.settingsReceived = s.settings_received
  peerGoaway : a.peerGoaway = s.peer_goaway.map (·.val)
  peerMaximumPush : a.peerMaximumPush = s.peer_maximum_push.map (·.val)
  /-- The bound of the last GOAWAY sent. -/
  sentGoaway : a.sentGoaway = s.sent_goaway.map (·.val)
  /-- The last MAX_PUSH_ID sent. -/
  sentMaximumPush : a.sentMaximumPush = s.sent_maximum_push.map (·.val)
  /-- The pushes, in the order first seen. -/
  pushesHeld : ∃ ps, Http3Rows.Holds s.pushes ps ∧ (ps.map (·.1.val)).Nodup ∧
    a.pushIds = ps.map (·.1.val) ∧ ∀ id, a.pushes id = lookupPush ps id
  /-- The provider commands, front first, and their charges. -/
  lowerHeld : ∃ xs, DequeProofs.Holds s.lower xs ∧ a.lower = xs.map (lower c)
  application : s.charge.application.val = Http3Engine.Interface.Output.applicationCharge a.lower
  applicationItems : s.charge.application_items.val = Http3Engine.Interface.Output.applicationItems a.lower
  /-- The mandatory charge counts the owed feedback (`Output.deferred`). -/
  mandatory : s.charge.mandatory.val =
    Http3Engine.Interface.Output.mandatoryCharge a.lower + Http3Engine.Interface.Output.deferred a
  /-- The streams owed a Stream Cancellation, oldest first. -/
  feedbackHeld : ∃ ids, DequeProofs.Holds s.feedback ids ∧ a.qpack.feedback = ids.map owed
  /-- The notifications, oldest first, and their charge. -/
  upperHeld : ∃ ys, DequeProofs.Holds s.upper ys ∧ a.upper = ys.map upper
  upperCharge : s.charge.upper.val = (a.upper.map Http3Engine.Interface.Output.upper).sum
  upperItems : s.charge.upper_items.val = a.upper.length
  /-- The rows, in the spec's order. -/
  rowsHeld : ∃ rs, Http3Rows.Holds s.rows rs ∧ (rs.map (·.1.val)).Nodup ∧
    a.streamIds = rs.map (·.1.val) ∧ ∀ id, a.streams id = lookup rs id
  peerBidi : s.peer_bidi.val = Http3Engine.peerRowCount c a true
  peerUni : s.peer_uni.val = Http3Engine.peerRowCount c a false
  /-- Every local row is a critical stream's. -/
  localRows : Http3Engine.localRowSlots c a = 3
  unfilled : Unfilled c a
  /-- Facts of every reachable state. -/
  barriers : a.restartPending = none → ∀ out ∈ a.lower, out.epochBarrier = false
  restartClient : a.restartPending ≠ none → c.role = .client
  openingTicket : ∀ r, a.opening = some r → r.ticket < 3 ∧ r.direction = .uni
  pendingTicket : ∀ r, a.applicationBidi = some r ∨ a.applicationUni = some r → 3 ≤ r.ticket
  clientRequests : ∀ id r, a.streams id = some r → r.kind = .request → c.role = .server
  /-- A request row is a peer's bidirectional stream, and while it still
  receives it has taken nothing and sent nothing (phases `initial`). -/
  requestsOpen : ∀ id r, a.streams id = some r → r.kind = .request →
    id % 4 < 2 ∧ Http3Engine.localStreamId c id = false ∧ (r.receivingOpen = true → r.receiving = {} ∧ r.sending = {})
  /-- Peer rows stay within the stream credit granted (`PeerOpenCredit`). -/
  peerBound : Http3Engine.peerRowCount c a true ≤ c.maxBidirectional ∧
    Http3Engine.peerRowCount c a false ≤ c.maxUnidirectional
  /-- Every local row is a critical stream's. -/
  localCritical : ∀ id r, a.streams id = some r → Http3Engine.localStreamId c id = true →
    r.kind = .control ∨ r.kind = .encoder ∨ r.kind = .decoder
  /-- No push is retired, so a client still holds every permission it
  granted: the push IDs below the grant (`increasePush`). -/
  pushPermissions : a.pushPermissions = List.range (Http3Engine.grantedPushes a)
  /-- The grant fits what a client may remember (`CanIncreasePush`). -/
  pushGrant : Http3Engine.grantedPushes a ≤ c.maximumRememberedPushes
  /-- Every push remembered is one a client's peer cancelled
  (`controlFrame`, CANCEL_PUSH) below the grant. -/
  pushRecords : ∀ id p, a.pushes id = some p →
    c.role = .client ∧ p.cancelled = true ∧ id < Http3Engine.grantedPushes a
  /-- The decoder's insert count (RFC 9204 section 3.2.4), on both sides. -/
  insertCount : a.qpack.decoding.insertCount = s.insert_count.val
  /-- The decoder's dynamic table capacity the peer's encoder set (RFC 9204
  section 3.2.3), on both sides. -/
  decoderCapacity : a.qpack.decoding.capacity = s.decoder_capacity.val
  /-- The encoder's dynamic table capacity this endpoint set (RFC 9204
  section 3.2.3, `encode`), on both sides. -/
  encoderCapacity : a.qpack.encoding.capacity = s.encoder_capacity.val
  /-- The engine's bound on its insert count: reconstructing a Required
  Insert Count against it cannot pass 64 bits (the QPACK crate's
  `required_insert_count`). A counter limit of the machine (owner
  decision 1). -/
  insertBound : s.insert_count.val + 3 * Qpack.maxEntries (Http3Engine.settingsValues c.localSettings).table ≤
    U64.max
  /-- A section is begun only on a request row that still receives:
  every transition that ends the receiving half forgets it. -/
  pendingRows : ∀ id r, a.streams id = some r → r.pending ≠ [] →
    r.kind = .request ∧ r.receivingOpen = true
  /-- A kept Required Insert Count is the one its encoding stands for
  against the inserts at its arrival (`receiveSectionRequired`), so
  `receiveSectionPrefix`'s second reconstruction always agrees. -/
  pendingValid : ∀ id r, a.streams id = some r → PendingValid c r.pending

/-- The decoder's insert count, on both sides. -/
theorem insertCount_rel {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Core c s a) : a.qpack.decoding.insertCount = s.insert_count.val :=
  h.insertCount

/-- `Core.insertBound` at an insert count of zero, under the engine's
table bound (`Small.tableCapacity`). -/
theorem insertBound_zero {table : Nat} (small : table < 2 ^ 62) :
    0 + 3 * Qpack.maxEntries table ≤ U64.max := by
  have hm : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  rw [hm]
  unfold Qpack.maxEntries
  omega

/-- `Core` and the capacity bound: a reachable state. -/
structure Rel {ROWS LOWER UPPER : Usize} (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER)
    (a : Http3Engine.Connection) : Prop extends Core c s a where
  bounded : Http3Engine.Interface.Output.Bounded (capacity s.config) a

/-! ## The two sides of a step -/

/-- The charge `prepare` computes is every term of `Output.Bounded` for `a`:
the application share of the commands, their mandatory share with the
deferred duties (`Output.deferred`), and the notifications; no section is
retained, which the engine keeps no counter for. -/
def ChargeOf (ch : fictionet_engine_http3.Charge) (a : Http3Engine.Connection) : Prop :=
  ch.application.val = Http3Engine.Interface.Output.applicationCharge a.lower ∧
  ch.mandatory.val = Http3Engine.Interface.Output.mandatoryCharge a.lower +
    Http3Engine.Interface.Output.deferred a ∧
  ch.upper.val = (a.upper.map Http3Engine.Interface.Output.upper).sum ∧
  Http3Engine.outstandingStorage a.qpack.outstanding = 0 ∧
  ch.application_items.val = Http3Engine.Interface.Output.applicationItems a.lower ∧
  ch.upper_items.val = a.upper.length

/-- What `reserve` checks: the charge is within the capacity. -/
def Within (ch : fictionet_engine_http3.Charge) (cap : Http3Engine.Interface.Output.Capacity) : Prop :=
  ch.application.val ≤ cap.lower ∧ ch.mandatory.val ≤ cap.mandatory ∧ ch.upper.val ≤ cap.upper ∧
    ch.application_items.val ≤ cap.lowerItems ∧ ch.upper_items.val ≤ cap.upperItems

/-- For the charge of a state, `reserve`'s check is `Output.Bounded`. -/
theorem within_iff {ch : fictionet_engine_http3.Charge} {a : Http3Engine.Connection}
    {cap : Http3Engine.Interface.Output.Capacity} (hc : ChargeOf ch a) :
    Within ch cap ↔ Http3Engine.Interface.Output.Bounded cap a := by
  obtain ⟨hA, hM, hU, hO, hAI, hUI⟩ := hc
  unfold Within Http3Engine.Interface.Output.Bounded
  rw [hA, hM, hU, hO, hAI, hUI]
  simp only [Nat.zero_le, true_and]

/-- What `prepare` decided, on both sides. `none`: the spec has no step for
the event. `some`: the
spec steps to a connection whose queue charge `prepare` computed, and when
that charge is within the capacity (what `reserve` checks), `commit` makes
the step to a related state. With `within_iff`, the charge is within the
capacity exactly when the spec's successor is `Output.Bounded`. -/
def Prepared {ROWS LOWER UPPER : Usize} (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER)
    (a : Http3Engine.Connection) (e : Http3Engine.Event) :
    Option (fictionet_engine_http3.Transition × fictionet_engine_http3.Charge) → Prop
  | none => ¬ ∃ a', Http3Engine.Step c a e a'
  | some (t, ch) => ∃ a', Http3Engine.Step c a e a' ∧ ChargeOf ch a' ∧
      (Within ch (capacity s.config) →
        ∃ s', fictionet_engine_http3.Http3.commit s t = ok s' ∧ s'.config = s.config ∧ Rel c s' a')

/-- `Prepared` of a plan, with the spec successor named: the spec steps to
`a'`, the plan's charge is `a'`'s, and within the capacity `commit` makes
the step to a state related to `a'`. -/
def PreparedTo {ROWS LOWER UPPER : Usize} (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER)
    (a : Http3Engine.Connection) (e : Http3Engine.Event)
    (p : fictionet_engine_http3.Transition × fictionet_engine_http3.Charge) (a' : Http3Engine.Connection) : Prop :=
  Http3Engine.Step c a e a' ∧ ChargeOf p.2 a' ∧
    (Within p.2 (capacity s.config) →
      ∃ s', fictionet_engine_http3.Http3.commit s p.1 = ok s' ∧ s'.config = s.config ∧ Rel c s' a')

theorem PreparedTo.prepared {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} {e : Http3Engine.Event}
    {p : fictionet_engine_http3.Transition × fictionet_engine_http3.Charge} {a' : Http3Engine.Connection}
    (h : PreparedTo c s a e p a') : Prepared c s a e (some p) :=
  ⟨a', h⟩

end Http3EngineRefines
