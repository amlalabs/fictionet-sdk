import FictionetEngineHttp2
import Http2EngineSpec
import Http2EngineSpec.Memory

/-! # The translated HTTP/2 engine read as the spec's state

The Aeneas translation of `engines/http2/src` (namespace
`fictionet_engine_http2`) and the spec's `Interface.State`
(`Http2EngineSpec.lean`), used as written. The definitions below are
conversion only: each translated value as the spec value it stands for.
`Represents bytes x a` is the refinement relation: the translated engine `x`
is the spec state `a`, field for field, with the bookkeeping the engine keeps
for speed (queued octet counts, ring positions, table order) consistent.

Bytes the caller owns (`B`) are read through `bytes : B → List UInt8`, the
meaning of the caller's buffers.
-/

open Aeneas Aeneas.Std Result

namespace Http2EngineView

open Http2Spec Http2Spec.Interface

abbrev Conn := fictionet_engine_http2.Http2
abbrev Fifo := fictionet_engine_http2.ring.Ring
abbrev Table := fictionet_engine_http2.streams.Streams
abbrev Row := fictionet_engine_http2.streams.Row
abbrev RecordOf := fictionet_engine_http2.streams.Stream

/-! ## Values -/

def role : fictionet_engine_http2.Role → Http2.Role
  | .Client => .client
  | .Server => .server

def code : fictionet_engine_http2.ErrorCode → Http2.ErrorCode
  | .NoError => .noError
  | .ProtocolError => .protocolError
  | .InternalError => .internalError
  | .FlowControlError => .flowControlError
  | .SettingsTimeout => .settingsTimeout
  | .StreamClosed => .streamClosed
  | .FrameSizeError => .frameSizeError
  | .RefusedStream => .refusedStream
  | .Cancel => .cancel
  | .CompressionError => .compressionError
  | .ConnectError => .connectError
  | .EnhanceYourCalm => .enhanceYourCalm
  | .InadequateSecurity => .inadequateSecurity
  | .Http11Required => .http11Required
  | .Unknown c => .unknown c.val

def settings (v : fictionet_engine_http2.Settings) : Http2Spec.Settings where
  headerTableSize := v.header_table_size.val
  enablePush := v.enable_push
  maxConcurrentStreams := v.max_concurrent_streams.map (·.val)
  initialWindowSize := v.initial_window_size.val
  maxFrameSize := v.max_frame_size.val
  maxHeaderListSize := v.max_header_list_size.map (·.val)

def state : fictionet_engine_http2.streams.State → Http2Spec.State
  | .Idle => .idle
  | .ReservedLocal => .reservedLocal
  | .ReservedRemote => .reservedRemote
  | .Opened => .opened
  | .HalfClosedLocal => .halfClosedLocal
  | .HalfClosedRemote => .halfClosedRemote
  | .Closed => .closed
  | .Refused => .refused

def phase : fictionet_engine_http2.streams.Phase → Http2Spec.Phase
  | .Initial => .initial
  | .Body => .body
  | .Ended => .ended

def stream (s : RecordOf) : Http2Spec.Stream where
  state := state s.state
  sendWindow := s.send_window.val
  sendAwaitsPositive := s.send_awaits_positive
  recvWindow := s.recv_window.val
  owed := s.owed.val
  sendPhase := phase s.send_phase
  recvPhase := phase s.recv_phase
  received := s.received.val
  delivered := s.delivered.val
  requested := s.requested
  responded := s.responded
  failed := s.failed
  endDelivered := s.end_delivered
  closedDelivered := s.closed_delivered
  racing := s.racing
  closedAt := s.closed_at.val
  passed := s.passed
  declared := s.declared.map (·.val)
  resetAt := s.reset_at.map (·.val)
  connectRequested := s.connect_requested
  headRequested := s.head_requested
  tunnel := s.tunnel
  noContent := s.no_content
  sendDeclared := s.send_declared.map (·.val)
  sentContent := s.sent_content.val
  sendNoContent := s.send_no_content
  connectReady := s.connect_ready
  peerSaw := s.peer_saw

def block : fictionet_engine_http2.Block → Http2Spec.Block
  | .Headers id e => .headers id.val e
  | .Promise id p => .promise id.val p.val

def octet (b : U8) : UInt8 := UInt8.ofNat b.val

/-- A queued transmission (`Interface.Transmission`). -/
def transmission (r : fictionet_engine_http2.Role) :
    fictionet_engine_http2.Transmission → Interface.Transmission
  | .Settings v => .frame (.settings false ((Entries (role r) (settings v)).map protocolSetting))
  | .SettingsAck => .frame (.settings true [])
  | .Ping ack data => .frame (.ping ack (data.val.map octet))
  | .Goaway last e => .frame (.goaway last.val (code e) [])
  | .CloseTransport => .closeTransport

/-- A queued notice (`Interface.Notice`). -/
def notice : fictionet_engine_http2.Event → Notice
  | .EndStream id => ⟨.endStream id.val, none, []⟩
  | .Closed id => ⟨.closed id.val, none, []⟩
  | .Error e => ⟨.error (code e), none, []⟩
  | .TunnelFin id => ⟨.tunnelFin id.val, none, []⟩
  | .TunnelReset id => ⟨.tunnelReset id.val, none, []⟩

/-! ## The ring -/

/-- The ring holds `xs`, oldest first: item `i` is in slot `(head + i) mod
capacity`, the head is a slot, and no more items than slots. -/
structure RingHolds {T : Type} (r : Fifo T) (xs : List T) : Prop where
  len : r.len.val = xs.length
  fits : xs.length ≤ r.slots.val.length
  head : r.head.val < r.slots.val.length ∨ (r.slots.val.length = 0 ∧ r.head.val = 0)
  items : ∀ i (h : i < xs.length),
    r.slots.val[(r.head.val + i) % r.slots.val.length]? = some (some xs[i])

/-! ## The stream table -/

/-- The stored rows of a table, `rows[..count]`. -/
def stored (t : Table) : List Row := t.rows.val.take t.count.val

/-- The stored records: ascending identifiers, no default record, and the
spec's records `m` are exactly them. -/
structure TableHolds (t : Table) (m : Std.ExtTreeMap Nat Http2Spec.Stream) : Prop where
  count : t.count.val ≤ t.rows.val.length
  sorted : (stored t).Pairwise (fun r s => r.id.val < s.id.val)
  nondefault : ∀ r ∈ stored t, stream r.stream ≠ {}
  get : ∀ k : Nat, m[k]? = ((stored t).find? (fun r => r.id.val = k)).map (fun r => stream r.stream)

/-! ## The relation -/

/-- What the queues and table hold at most: the spec's memory bound
(`Memory.Bounded`) sizes every ring. -/
def queueCapacity (x : Conn B) : Nat := x.limits.output.val + 2 * (x.limits.streams.val + 4)

/-- The translated engine `x` is the spec state `a`. Reached states also
meet the spec's memory bound (`Memory.Bounded`, see `Http2EngineSteps`). Fields not yet carried
by any input the engine takes (field blocks, content) are empty on both
sides. -/
structure Represents (bytes : B → List UInt8) (x : Conn B) (a : Interface.State) : Prop where
  role : a.engine.role = role x.role
  table : ∃ m, a.engine.streams = .finite m ∧ TableHolds x.streams m
  localHigh : a.engine.localHigh = x.local_high.val
  remoteHigh : a.engine.remoteHigh = x.remote_high.val
  peerSettings : a.engine.peerSettings = settings x.peer
  localSettings : a.engine.localSettings = settings x.local
  unacked : ∃ us, RingHolds x.unacked us ∧
    a.engine.unacked = us.map (fun u => settings u.values) ∧
    a.engine.settingsSentAt = us.map (fun u => u.sent_at.val) ∧
    a.engine.unackedEntries =
      us.map (fun u => Entries (Http2EngineView.role x.role) (settings u.values))
  waiting : a.engine.waiting = x.waiting.map settings
  sendWindow : a.engine.sendWindow = x.send_window.val
  recvWindow : a.engine.recvWindow = x.recv_window.val
  owed : a.engine.owed = x.owed.val
  prefaceReceived : a.engine.prefaceReceived = x.preface_received
  failure : a.engine.failure = x.failure.map code
  goawaySent : a.engine.goawaySent = x.goaway_sent.map (·.val)
  goawayReceived : a.engine.goawayReceived = x.goaway_received.map (·.val)
  transportClosed : a.engine.transportClosed = x.transport_closed
  block : a.engine.block = x.block.map Http2EngineView.block
  settingsAcked : a.engine.settingsAcked = x.settings_acked.val
  now : a.engine.now = x.now.val
  rtt : a.engine.rtt = x.rtt.val
  settingsDelay : a.engine.settingsDelay = x.settings_delay.val
  firstGoawayAt : a.engine.firstGoawayAt = x.first_goaway_at.map (·.val)
  reservedLimit : a.engine.reservedLimit = x.reserved_limit.val
  settingsLimit : a.engine.settingsLimit = x.settings_limit.val
  pings : a.engine.pings = (List.range x.ping_count.val).map (fun i =>
    ((x.pings.val.getD (x.ping_order.val.getD i 0#usize).val ⟨0#u64, 0#usize⟩).key.val))
  pingClosed : a.engine.pingClosed.length = x.ping_count.val ∧
    a.engine.pingClosed.map (·.1) = a.engine.pings
  authorities : a.authorities = x.authorities.val.map (fun p => (bytes p.1, bytes p.2))
  wire : ∃ ws, RingHolds x.wire ws ∧ a.wire = ws.map (transmission x.role)
  events : ∃ es, RingHolds x.events es ∧ a.events = es.map notice
  processFields : a.processFields = []
  fragments : a.fragments = []
  content : ∃ c, a.content = .finite c ∧ ∀ k : Nat, c[k]? = none
  prefaceDrained : a.prefaceDrained = x.preface_drained
  outputLimit : a.outputLimit = x.limits.output.val
  blockLimit : a.blockLimit = x.limits.block.val
  streamLimit : a.streamLimit = x.limits.streams.val
  receiveLimit : a.receiveLimit = x.limits.receive.val
  outputByteLimit : a.outputByteLimit = x.limits.output_bytes.val
  queuedBytes : x.queued_bytes.val = queuedBytes a
  contentBytes : x.content_bytes.val = 0
  wireRoom : x.wire.slots.val.length = queueCapacity x
  eventRoom : x.events.slots.val.length = queueCapacity x

end Http2EngineView
