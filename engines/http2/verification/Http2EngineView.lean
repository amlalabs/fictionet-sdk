import FictionetEngineHttp2
import Http2EngineSpec
import Http2EngineSpec.Memory

/-! # The translated HTTP/2 engine read as the spec's state

The Aeneas translation of `engines/http2/src` (namespace
`fictionet_engine_http2`) and the spec's `Interface.State`
(`Http2EngineSpec.lean`), used as written. The definitions below are
conversion only: each translated value as the spec value it stands for.
`Represents bytes x a` is the refinement relation: the translated engine `x`
is the spec state `a`, with the bookkeeping the engine keeps for speed
(queued octet counts, ring positions, slot order, kept counts, arena chains)
consistent.

Every field of the spec state is related. `processFields` (the payload
octets of each completed field block) and `fragments` (the open block's
frame count, payload octets and fragment octets) are the numbers and octets
the engine keeps, related by equality.

Bytes the caller owns (`B`) are read through `bytes : B → List UInt8`, the
meaning of the caller's buffers.
-/

open Aeneas Aeneas.Std Result

namespace Http2EngineView

open Http2Spec Http2Spec.Interface

abbrev Conn := fictionet_engine_http2.Http2
abbrev Fifo := fictionet_engine_http2.ring.Ring
abbrev Table := fictionet_engine_http2.streams.Streams
abbrev RecordOf := fictionet_engine_http2.streams.Stream
abbrev Chunks := fictionet_engine_http2.octets.Arena
abbrev Held := fictionet_engine_http2.octets.Octets
abbrev Octets := fictionet_engine_http2.octets.ByteRing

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

/-- An optional count kept as a value and a flag. -/
def optional (present : Bool) (value : U64) : Option Nat :=
  if present then some value.val else none

/-- A kept content-length: `Beyond` is `capLength` of any value at or past
2^64 (owner decision 1). -/
def keptLength : fictionet_engine_http2.fields.Declared → Option Nat
  | .Absent => none
  | .Exactly v => some v.val
  | .Beyond => some (2 ^ 64)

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
  declared := keptLength s.declared
  resetAt := optional s.has_reset_at s.reset_at
  connectRequested := s.connect_requested
  headRequested := s.head_requested
  tunnel := s.tunnel
  noContent := s.no_content
  sendDeclared := keptLength s.send_declared
  sentContent := s.sent_content.val
  sendNoContent := s.send_no_content
  connectReady := s.connect_ready
  peerSaw := s.peer_saw

def block : fictionet_engine_http2.Block → Http2Spec.Block
  | .Headers id e => .headers id.val e
  | .Promise id p => .promise id.val p.val

def octet (b : U8) : UInt8 := UInt8.ofNat b.val

/-- The open field block (`Interface.Fragments`): the frame count, their
payload octets, and the fragment octets in `bytes[..len]`. -/
def fragmentsOf (f : fictionet_engine_http2.Fragments) : Interface.Fragments where
  frames := f.frames.val
  payload := f.payload.val
  bytes := (f.bytes.val.take f.len.val).map octet

/-- The fields whose lengths are `fs`, from the octets `os`. -/
def fieldsOf : List fictionet_engine_http2.FieldLengths → List U8 → List Hpack.Field
  | [], _ => []
  | f :: fs, os =>
    ⟨(os.take f.name.val).map octet, ((os.drop f.name.val).take f.value.val).map octet⟩ ::
      fieldsOf fs (os.drop (f.name.val + f.value.val))

def fieldOctets (fs : List fictionet_engine_http2.FieldLengths) : Nat :=
  (fs.map (fun f => f.name.val + f.value.val)).sum

/-! ## The wire

A queued HEADERS keeps its field list in the wire's field storage, in queue
order: each field's lengths in `wire_fields.fields` and its name and value
octets in `wire_fields.octets`. Every other transmission carries nothing
there. -/

/-- What a queued transmission carries in the wire's field storage: its
fields' name and value octets, and its field count (`Transmission::carried`:
a HEADERS keeps `fieldBytes` of its list, 32 more per field than the
octets). -/
def carriedW : fictionet_engine_http2.Transmission B → Nat × Nat
  | .Headers _ _ n b => (b.val - 32 * n.val, n.val)
  | _ => (0, 0)

/-- What the queued transmissions carry together. -/
def wireCarried (ws : List (fictionet_engine_http2.Transmission B)) : Nat × Nat :=
  ((ws.map (fun w => (carriedW w).1)).sum, (ws.map (fun w => (carriedW w).2)).sum)

/-- A queued transmission (`Interface.Transmission`), a HEADERS taking its
field list from the front of `os` and `fs`. DATA padding is that many zero
octets (RFC 9113 section 6.1: "Padding octets MUST be set to zero when
sending"). -/
def transmission (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) (os : List U8)
    (fs : List fictionet_engine_http2.FieldLengths) :
    fictionet_engine_http2.Transmission B → Interface.Transmission
  | .Settings v => .frame (.settings false ((Entries (role r) (settings v)).map protocolSetting))
  | .SettingsAck => .frame (.settings true [])
  | .Ping ack data => .frame (.ping ack (data.val.map octet))
  | .Goaway last e => .frame (.goaway last.val (code e) [])
  | .Data id last padding data _ =>
    .frame (.data id.val last (padding.map (fun n => List.replicate n.val 0)) (bytes data))
  | .Headers id last n _ => .headers id.val last (fieldsOf (fs.take n.val) os)
  | .CloseTransport => .closeTransport

/-- The queued transmissions, each taking what it carries from the front. -/
def transmissionsOf (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) :
    List (fictionet_engine_http2.Transmission B) → List U8 →
      List fictionet_engine_http2.FieldLengths → List Interface.Transmission
  | [], _, _ => []
  | w :: ws, os, fs =>
    transmission bytes r os fs w ::
      transmissionsOf bytes r ws (os.drop (carriedW w).1) (fs.drop (carriedW w).2)

/-- The engine's octet count of a queued transmission agrees with what it
stands for: a DATA frame's is its handle's (`Transmission::Data` keeps the
length the caller gave with its buffer); a HEADERS keeps `n` fields, all
stored (`fs` holds the lengths from its first field on), and its count is
their `fieldBytes`. -/
def lengthsAgree (bytes : B → List UInt8) (fs : List fictionet_engine_http2.FieldLengths) :
    fictionet_engine_http2.Transmission B → Prop
  | .Data _ _ _ data length => length.val = (bytes data).length
  | .Headers _ _ n b => n.val ≤ fs.length ∧ b.val = fieldOctets (fs.take n.val) + 32 * n.val
  | _ => True

/-- Every queued transmission agrees, each against the field lengths from
its own first field on. -/
def WireAgrees (bytes : B → List UInt8) :
    List (fictionet_engine_http2.Transmission B) → List fictionet_engine_http2.FieldLengths → Prop
  | [], _ => True
  | w :: ws, fs => lengthsAgree bytes fs w ∧ WireAgrees bytes ws (fs.drop (carriedW w).2)

/-! ## Notices

A notice's fields and octets are in the notice rings, in notice order:
each field's lengths in the field ring and its name and value octets in the
octet ring; DATA content in the octet ring; SETTINGS entries as six octets
each (RFC 9113 section 6.5.1); `TransportLost` streams in the identifier
ring. -/

def rejection : fictionet_engine_http2.Rejection → FieldRejection
  | .Malformed => .malformed
  | .IgnoredAfterGoaway => .ignoredAfterGoaway
  | .CompressionError => .compressionError
  | .ResourceLimit => .resourceLimit

/-- RFC 9113 section 6.5.1: one setting from its six octets. -/
def settingOf (os : List U8) : Http2Spec.Setting :=
  let n (i : Nat) := ((os[i]?).map (·.val)).getD 0
  settingValue ⟨n 0 * 256 + n 1, ((n 2 * 256 + n 3) * 256 + n 4) * 256 + n 5⟩

def settingsOf : Nat → List U8 → List Http2Spec.Setting
  | 0, _ => []
  | k + 1, os => settingOf (os.take 6) :: settingsOf k (os.drop 6)

/-- The octets, fields and identifiers a notice carries. -/
def carried (fs : List fictionet_engine_http2.FieldLengths) :
    fictionet_engine_http2.Event → Nat × Nat × Nat
  | .Request _ (some n) | .Promised _ _ (some n) | .Response _ (some n)
  | .Informational _ _ (some n) | .Trailers _ (some n) =>
    (fieldOctets (fs.take n.val), n.val, 0)
  | .Data _ _ content | .TunnelData _ _ content => (content.val, 0, 0)
  | .EncoderSettings n | .DecoderSettings n => (6 * n.val, 0, 0)
  | .TransportLost n => (0, 0, n.val)
  | _ => (0, 0, 0)

/-- The field list of a notice that has one. -/
def listOf (fields : Option U32) (fs : List fictionet_engine_http2.FieldLengths)
    (os : List U8) : Option (List Hpack.Field) :=
  fields.map (fun n => fieldsOf (fs.take n.val) os)

/-- One queued notice (`Interface.Notice`), its carried values at the front
of `os`, `fs` and `is`. -/
def noticeOf (os : List U8) (fs : List fictionet_engine_http2.FieldLengths) (is : List U32) :
    fictionet_engine_http2.Event → Notice
  | .Request id f => ⟨.request id.val, listOf f fs os, []⟩
  | .Opened id => ⟨.opened id.val, none, []⟩
  | .Promised id parent f => ⟨.promised id.val parent.val, listOf f fs os, []⟩
  | .Response id f => ⟨.response id.val, listOf f fs os, []⟩
  | .Informational id status f => ⟨.informational id.val status.val, listOf f fs os, []⟩
  | .Data id n content => ⟨.data id.val n.val, none, (os.take content.val).map octet⟩
  | .EndStream id => ⟨.endStream id.val, none, []⟩
  | .Reset id e => ⟨.reset id.val (code e), none, []⟩
  | .Closed id => ⟨.closed id.val, none, []⟩
  | .Goaway last e => ⟨.goaway last.val (code e), none, []⟩
  | .PingAck key => ⟨.pingAck key.val, none, []⟩
  | .Settings l p => ⟨.settings (settings l) (settings p), none, []⟩
  | .Error e => ⟨.error (code e), none, []⟩
  | .Trailers id f => ⟨.trailers id.val, listOf f fs os, []⟩
  | .EncoderSettings n => ⟨.encoderSettings (settingsOf n.val os), none, []⟩
  | .DecoderSettings n => ⟨.decoderSettings (settingsOf n.val os), none, []⟩
  | .TransportLost n => ⟨.transportLost ((is.take n.val).map (·.val)), none, []⟩
  | .Malformed id n reason => ⟨.malformed id.val n.val (rejection reason), none, []⟩
  | .TunnelData id n content => ⟨.tunnelData id.val n.val, none, (os.take content.val).map octet⟩
  | .TunnelFin id => ⟨.tunnelFin id.val, none, []⟩
  | .TunnelReset id => ⟨.tunnelReset id.val, none, []⟩

/-- The queued notices, each taking its carried values from the front. -/
def noticesOf : List fictionet_engine_http2.Event → List U8 →
    List fictionet_engine_http2.FieldLengths → List U32 → List Notice
  | [], _, _, _ => []
  | e :: es, os, fs, is =>
    let (o, f, i) := carried fs e
    noticeOf os fs is e :: noticesOf es (os.drop o) (fs.drop f) (is.drop i)

/-- What all the queued notices carry together. -/
def carriedAll : List fictionet_engine_http2.Event → List fictionet_engine_http2.FieldLengths →
    Nat × Nat × Nat
  | [], _ => (0, 0, 0)
  | e :: es, fs =>
    let (o, f, i) := carried fs e
    let (o', f', i') := carriedAll es (fs.drop f)
    (o + o', f + f', i + i')

/-! ## Rings -/

/-- The ring holds `xs`, oldest first: item `i` is in slot `(head + i) mod
capacity`, the head is a slot, and no more items than slots. -/
structure RingHolds {T : Type} (r : Fifo T) (xs : List T) : Prop where
  len : r.len.val = xs.length
  fits : xs.length ≤ r.slots.val.length
  head : r.head.val < r.slots.val.length ∨ (r.slots.val.length = 0 ∧ r.head.val = 0)
  items : ∀ i (h : i < xs.length),
    r.slots.val[(r.head.val + i) % r.slots.val.length]? = some (some xs[i])

/-- The octet ring holds `bs`, oldest first, the same way. -/
structure OctetsHold (r : Octets) (bs : List U8) : Prop where
  len : r.len.val = bs.length
  fits : bs.length ≤ r.bytes.val.length
  head : r.head.val < r.bytes.val.length ∨ (r.bytes.val.length = 0 ∧ r.head.val = 0)
  items : ∀ i (h : i < bs.length),
    r.bytes.val[(r.head.val + i) % r.bytes.val.length]? = some bs[i]

/-! ## The content arena

Each stream's content is a chain of 256-octet chunks: `first`, then
`next[first]`, and so on, `chunks` of them; the content is `len` octets
starting `start` octets into the first. The free chunks are one more chain
from `free_head`. The stored streams' chains and the free chain partition
the chunks. -/

def chunk : Nat := 256

/-- The `k` chunks of a chain starting at `c`. -/
def chain (next : List Usize) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, c => c :: chain next k (((next[c]?).map (·.val)).getD 0)

/-- How many chunks content holds (`Octets::chunks`). -/
def chunksOf (o : Held) : Nat :=
  if o.len.val = 0 then 0 else (o.start.val + o.len.val + chunk - 1) / chunk

def chainOf (A : Chunks) (o : Held) : List Nat := chain A.next.val (chunksOf o) o.first.val

def freeChain (A : Chunks) : List Nat := chain A.next.val A.free.val A.free_head.val

/-- The octets of content `o`. -/
def octetsOf (A : Chunks) (o : Held) : List U8 :=
  (((chainOf A o).flatMap (fun c => (A.bytes.val.drop (c * chunk)).take chunk)).drop
    o.start.val).take o.len.val

/-- The arena holds the content `os` of the stored streams. -/
structure ArenaHolds (A : Chunks) (os : List Held) : Prop where
  bytes : A.bytes.val.length = chunk * A.next.val.length
  partition : ((os.flatMap (chainOf A)) ++ freeChain A).Perm (List.range A.next.val.length)
  shape : ∀ o ∈ os, 0 < o.len.val →
    o.start.val < chunk ∧ (chainOf A o).getLast? = some o.last.val
  /-- At most 2^23 chunks (2^31 octets): the budgets' maxima allow fewer. -/
  small : A.next.val.length ≤ 2 ^ 23

/-! ## The stream table

`order[..count]` are the slots of the stored records, ascending by
identifier; `free[..free_count]` are the other slots. -/

def order (t : Table) : List Usize := t.order.val.take t.count.val

def freeSlots (t : Table) : List Usize := t.free.val.take t.free_count.val

def idOf (t : Table) (s : Usize) : Nat := ((t.ids.val[s.val]?).map (·.val)).getD 0

/-- The spec record in slot `s`. -/
def recordOf (t : Table) (s : Usize) : Http2Spec.Stream :=
  ((t.records.val[s.val]?).map stream).getD {}

/-- The content held in slot `s`. -/
def heldOf (t : Table) (s : Usize) : Held :=
  (t.content.val[s.val]?).getD ⟨0#usize, 0#usize, 0#usize, 0#usize⟩

/-- RFC 9113 section 5.1.1 (`Local`) on the table's side. -/
def localOf (server : Bool) (id : Nat) : Bool :=
  if server then decide (id % 2 = 0) else decide (id % 2 = 1)

def idleS : fictionet_engine_http2.streams.State → Bool
  | .Idle => true
  | _ => false

def closedS : fictionet_engine_http2.streams.State → Bool
  | .Closed | .Refused => true
  | _ => false

def activeS : fictionet_engine_http2.streams.State → Bool
  | .Opened | .HalfClosedLocal | .HalfClosedRemote => true
  | _ => false

def reservedS : fictionet_engine_http2.streams.State → Bool
  | .ReservedRemote => true
  | _ => false

/-- A test of the translated record in a slot. -/
def holds (t : Table) (p : RecordOf → Bool) (s : Usize) : Bool :=
  (t.records.val[s.val]?).any p

def endingS (r : RecordOf) : Bool :=
  !idleS r.state && (closedS r.state || r.failed || r.closed_delivered)

def activeLocalS (t : Table) (s : Usize) : Bool :=
  holds t (fun r => activeS r.state) s && localOf t.server (idOf t s)

def activeRemoteS (t : Table) (s : Usize) : Bool :=
  holds t (fun r => activeS r.state) s && !localOf t.server (idOf t s)

/-- The kept counts are those of the records in the slots `L`. -/
structure CountedOver (t : Table) (L : List Usize) : Prop where
  activeLocal : t.active_local.val = (L.filter (activeLocalS t)).length
  activeRemote : t.active_remote.val = (L.filter (activeRemoteS t)).length
  reserved : t.reserved_remote.val = (L.filter (holds t (fun r => reservedS r.state))).length
  live : t.live.val = (L.filter (holds t (fun r => !idleS r.state))).length
  ending : t.ending.val = (L.filter (holds t endingS)).length

/-- The table's slots: each exactly once among the stored and the free,
storage of one length, stored identifiers ascending. -/
structure Slots (t : Table) : Prop where
  ids : t.ids.val.length = t.order.val.length
  records : t.records.val.length = t.order.val.length
  content : t.content.val.length = t.order.val.length
  free : t.free.val.length = t.order.val.length
  counted : t.count.val + t.free_count.val = t.order.val.length
  partition : ((order t) ++ (freeSlots t)).map (·.val) |>.Perm (List.range t.order.val.length)
  sorted : (order t).Pairwise (fun r s => idOf t r < idOf t s)

/-- The slot stored for identifier `k`, if any. -/
def slotOf (t : Table) (k : Nat) : Option Usize := (order t).find? (fun s => idOf t s = k)

/-- A finite map that stores no default value. `Records.put` erases a
default and `Records.change` filters them out, so every spec step keeps its
maps so. Two such maps with the same lookups are equal. -/
def FiniteNormal {V : Type} [Inhabited V] (r : Records V) : Prop :=
  ∃ m : Std.ExtTreeMap Nat V, r = .finite m ∧ ∀ (k : Nat) (v : V), m[k]? = some v → v ≠ default

theorem FiniteNormal.change {V : Type} [Inhabited V] [DecidableEq V] {r : Records V}
    (h : ∃ m, r = .finite m) (f : Nat → V → V) : FiniteNormal (r.change f) := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨_, rfl, fun k v hv => ?_⟩
  rw [Std.ExtTreeMap.getElem?_filterMap'] at hv
  cases e : m[k]? with
  | none => rw [e] at hv; cases hv
  | some w =>
    rw [e] at hv
    simp only [Option.bind_some] at hv
    split at hv
    · cases hv
    · rename_i hn; cases hv; exact hn

theorem FiniteNormal.put {V : Type} [Inhabited V] [DecidableEq V] {r : Records V}
    (h : FiniteNormal r) (id : Nat) (v : V) : FiniteNormal (r.put id v) := by
  obtain ⟨m, rfl, hn⟩ := h
  refine ⟨_, rfl, fun k w hw => ?_⟩
  by_cases e : v = default
  · simp only [e, ↓reduceIte, Std.ExtTreeMap.getElem?_erase] at hw
    split at hw
    · cases hw
    · exact hn k w hw
  · simp only [e, ↓reduceIte, Std.ExtTreeMap.getElem?_insert] at hw
    split at hw
    · cases hw; exact e
    · exact hn k w hw

theorem FiniteNormal.empty {V : Type} [Inhabited V] :
    FiniteNormal (.finite (∅ : Std.ExtTreeMap Nat V) : Records V) :=
  ⟨∅, rfl, fun k v hv => by simp at hv⟩

theorem FiniteNormal.finite {V : Type} [Inhabited V] {r : Records V} (h : FiniteNormal r) :
    ∃ m, r = .finite m :=
  let ⟨m, hm, _⟩ := h; ⟨m, hm⟩

/-- The spec's records, from the table: each identifier's record is the one
stored for it, or the default one, in a finite map that stores no default
record (`FiniteNormal`), so the records are determined. -/
def RecordsAre (t : Table) (r : Records Http2Spec.Stream) : Prop :=
  FiniteNormal r ∧ ∀ k : Nat, r k = ((slotOf t k).map (recordOf t)).getD {}

/-- The spec's content, from the table and the arena, the same way. -/
def ContentIs (t : Table) (A : Chunks) (r : Records Bytes) : Prop :=
  FiniteNormal r ∧
  ∀ k : Nat, r k = ((slotOf t k).map (fun s => (octetsOf A (heldOf t s)).map octet)).getD []

/-! ## PINGs -/

/-- The `i`th outstanding PING's slot. -/
def pingSlot (x : Conn B) (i : Nat) : Nat := ((x.ping_order.val[i]?).map (·.val)).getD 0

def pingKey (x : Conn B) (slot : Nat) : Nat := ((x.pings.val[slot]?).map (·.key.val)).getD 0

/-- The closed streams recorded with the PING in `slot`. -/
def pingClosedOf (x : Conn B) (slot : Nat) : List Nat :=
  let closed := ((x.pings.val[slot]?).map (·.closed.val)).getD 0
  ((x.ping_closed.val.drop (slot * x.limits.streams.val)).take closed).map (·.val)

/-! ## The relation -/

/-- What the queues hold at most: the spec's memory bound
(`Memory.Bounded`) sizes every ring. -/
def queueCapacity (x : Conn B) : Nat := x.limits.output.val + 2 * (x.limits.streams.val + 4)

/-- The translated engine `x` is the spec state `a`. -/
structure Represents (bytes : B → List UInt8) (x : Conn B) (a : Interface.State) : Prop where
  role : a.engine.role = role x.role
  /- The stream table. -/
  slots : Slots x.streams
  counted : CountedOver x.streams (order x.streams)
  server : x.streams.server = (Http2EngineView.role x.role == .server)
  records : RecordsAre x.streams a.engine.streams
  nondefault : ∀ s ∈ order x.streams, recordOf x.streams s ≠ {}
  named : ∀ s ∈ order x.streams, 0 < idOf x.streams s ∧
    idOf x.streams s ≤ (if localOf x.streams.server (idOf x.streams s) then x.local_high.val
      else x.remote_high.val)
  tableRoom : x.streams.order.val.length = x.limits.streams.val
  /- Received content. -/
  content : ContentIs x.streams x.arena a.content
  arena : ArenaHolds x.arena ((order x.streams).map (heldOf x.streams))
  contentBytes : x.content_bytes.val =
    ((order x.streams).map (fun s => (heldOf x.streams s).len.val)).sum
  /- The connection. -/
  localHigh : a.engine.localHigh = x.local_high.val
  remoteHigh : a.engine.remoteHigh = x.remote_high.val
  peerSettings : a.engine.peerSettings = settings x.peer
  localSettings : a.engine.localSettings = settings x.local
  unacked : ∃ us, RingHolds x.unacked us ∧
    a.engine.unacked = us.map settings ∧
    a.engine.unackedEntries =
      us.map (fun u => Entries (Http2EngineView.role x.role) (settings u))
  /- RFC 9113 section 6.5.3: when the written frames were written. -/
  stamps : ∃ ts, RingHolds x.stamps ts ∧ a.engine.settingsSentAt = ts.map (·.val)
  stampRoom : x.stamps.slots.val.length = x.unacked.slots.val.length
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
  /- PINGs: `ping_order` holds each slot once; the first `ping_count` are
     the outstanding PINGs, oldest first. -/
  pingSlots : x.ping_order.val.map (·.val) |>.Perm (List.range PingLimit)
  pingCount : x.ping_count.val ≤ PingLimit
  pingRoom : x.ping_closed.val.length = PingLimit * x.limits.streams.val ∧
    ∀ slot < PingLimit, ((x.pings.val[slot]?).map (·.closed.val)).getD 0 ≤ x.limits.streams.val
  pings : a.engine.pings = (List.range x.ping_count.val).map (fun i => pingKey x (pingSlot x i))
  pingClosed : a.engine.pingClosed = (List.range x.ping_count.val).map (fun i =>
    (pingKey x (pingSlot x i), pingClosedOf x (pingSlot x i)))
  authorities : a.authorities = x.authorities.val.map (fun p => (bytes p.1, bytes p.2))
  /- The queues. -/
  /- The wire: the queued transmissions, a HEADERS's field list in the
     wire's field storage, which holds exactly what they carry. -/
  wire : ∃ ws os fs, RingHolds x.wire ws ∧ OctetsHold x.wire_fields.octets os ∧
    RingHolds x.wire_fields.fields fs ∧ a.wire = transmissionsOf bytes x.role ws os fs ∧
    wireCarried ws = (os.length, fs.length) ∧ WireAgrees bytes ws fs
  /- The wire's field storage holds the octet budget: a field list's
     octets are at most its `fieldBytes`, and each field costs 32 of it. -/
  wireFieldsRoom : x.wire_fields.octets.bytes.val.length = x.limits.output_bytes.val ∧
    x.wire_fields.fields.slots.val.length = x.limits.output_bytes.val / 32
  events : ∃ es os fs is, RingHolds x.events es ∧ OctetsHold x.notices.octets os ∧
    RingHolds x.notices.fields fs ∧ RingHolds x.notices.ids is ∧
    a.events = noticesOf es os fs is ∧ carriedAll es fs = (os.length, fs.length, is.length)
  processFields : ∃ bs, RingHolds x.blocks bs ∧ a.processFields = bs.map (·.val)
  fragments : a.fragments = fragmentsOf x.fragments ∧
    x.fragments.len.val ≤ x.fragments.bytes.val.length
  /- Facts every spec step restores (`contentAfter`, `baseAdvance`): a
     failed stream holds no content, and no fragments are kept outside an
     open field block on a live connection. -/
  failedEmpty : ∀ k, (Lookup a.engine k).failed = true → a.content k = []
  fragmentsClear : (a.engine.block = none ∨ a.engine.failure.isSome = true ∨
    a.engine.transportClosed = true) → a.fragments = {}
  prefaceDrained : a.prefaceDrained = x.preface_drained
  /- The budgets. -/
  outputLimit : a.outputLimit = x.limits.output.val
  blockLimit : a.blockLimit = x.limits.block.val
  streamLimit : a.streamLimit = x.limits.streams.val
  receiveLimit : a.receiveLimit = x.limits.receive.val
  outputByteLimit : a.outputByteLimit = x.limits.output_bytes.val
  queuedBytes : x.queued_bytes.val = queuedBytes a
  /- The queued octet count has room for what the connection error still
     to come adds without a budget test: its GOAWAY (RFC 9113 section 5.4.1).
     Every other addition passes `fits`, which bounds the count by the octet
     budget. -/
  queuedRoom : x.queued_bytes.val + (if x.failure.isNone then 8 else 0) ≤ 2 ^ 63
  wireRoom : x.wire.slots.val.length = queueCapacity x
  eventRoom : x.events.slots.val.length = queueCapacity x
  blockRoom : x.blocks.slots.val.length = queueCapacity x
  noticeRoom : x.notices.octets.bytes.val.length ≤ 2 ^ 28
  /- The documented maxima `new` checks (`MAX_RECORDS`): counts of
     descriptors and records stay far inside `usize`. -/
  limitsRoom : x.limits.output.val ≤ 2 ^ 20 ∧ x.limits.streams.val ≤ 2 ^ 20
  /- The documented octet maximum `new` checks (`MAX_OCTETS`): the queued
     octet count, which `fits` keeps within this budget, stays far inside
     `u64` (`queuedRoom`). -/
  outputBytesRoom : x.limits.output_bytes.val ≤ 2 ^ 28
  /- Classifier scratch (`fields::classify` writes origin keys there), as
     `new` allocates it: three octets per octet of the output budget, plus
     128, the room `classify_request_sized` asks for a field list of at most
     that many octets (`localReady` checks a local list against the budget
     first). -/
  scratchRoom : x.scratch.val.length = 3 * x.limits.output_bytes.val + 128

/-- The receiver choices and error options this engine makes: the spec's
defaults. One constant, used by every step theorem. -/
def engineOptions : Interface.Options := {}

/-- The engine's `step` is the spec's `advance` with the engine's options:
`i` is admitted from `a` and leads to `a'`. -/
def Taken (a : Interface.State) (i : Interface.Input) (a' : Interface.State) : Prop :=
  admitted engineOptions a i = true ∧ advance engineOptions a i = a'

/-- A taken input is an accepted `Submission`. -/
theorem Taken.submission {a a' : Interface.State} {i : Interface.Input} (h : Taken a i a') :
    Submission a i true a' :=
  ⟨engineOptions, h.1, h.2⟩

/-- A taken input keeps the spec's memory bound (`Memory.step_bounded`). -/
theorem bounded_taken {a a' : Interface.State} {i : Interface.Input} (h : Taken a i a')
    (b : Memory.Bounded a) : Memory.Bounded a' :=
  h.2 ▸ Memory.step_bounded engineOptions a i b

end Http2EngineView
