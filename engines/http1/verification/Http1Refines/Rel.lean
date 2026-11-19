import Http1Refines.Items
import Queue
import Table

/-!
# The translated engine and the machine's state

`Http1Machine.Rel W X s a`: the translated engine `s` stands for the machine
state `a`. It is stated field by field. The engine keeps less than the
machine: of a pending request it keeps the facts its rules read (`Info`,
`RequestFacts`), and the machine keeps the request. So the relation says what
each kept fact is of the machine's request, and leaves the rest of the
request free. Nothing here says how a rule computes.

The codec is a parameter (`Codec`): the spec decoder and encoder the machine
is set up with, how the engine's decoder and encoder states stand for the
reader's position and the encoder's state (`Codec.Reading`, `Codec.Writing`),
and the facts of sending the engine takes from its `Knowledge`. The codec
units give the instance for the translated codec and the reference codec.

Not related, on purpose: `head_at`, `field_rows` and `visible_fields`. They
serve the head accessors (`request`, `response`, `field`, `octets`), which
are not steps of the machine.

Request numbers: the engine counts in 64 bits and the machine in `Nat`.
`Pending.numbers` relates them below `2 ^ 64`; the owner of `insert` states
what bounds the count.
-/

namespace Http1Machine

open Machines Aeneas Aeneas.Std Result
open fictionet_engine_http1
open HttpSpec HttpSpec.Interface
open Http1ChunkLine (specBytes)

set_option autoImplicit false

/-! ## The codec side -/

/-- What the codec fixes for a connection. -/
structure Codec (K C ε : Type) (HEAD LINES : Usize) where
  /-- The spec decoder and encoder. -/
  dec : Http1Spec.Interface.Decoder
  enc : Http1Spec.Interface.Encoder ε
  /-- The spec decoder's configuration for a side (`true`: server) and the
  engine's decoder limits. -/
  dcfg : Bool → fictionet_proto_http1.http1.head.Config → Http1Spec.Interface.DecoderConfig
  /-- The decoder limits the translated decoder accepts for a side. -/
  accepts : Bool → fictionet_proto_http1.http1.head.Config → Prop
  /-- What the application has proved of its requests. -/
  facts : ApplicationFacts
  /-- The sender facts a `Knowledge` stands for. -/
  sendFacts : K → SendFacts
  /-- The UTC reading a clock gives at a moment. -/
  dateAt : C → Nat → Option ClockReading
  /-- The request and framing the parts of a request command stand for. -/
  reads : K → RawRequest → Request → BodyKind → Prop
  /-- The response and framing the parts of a response command stand for. -/
  answers : K → RawResponse → Response → BodyKind → Prop
  /-- The protocols an Upgrade value names. -/
  protocols : Octets → List Octets
  /-- The translated decoder of a side stands for the reader's position. -/
  Reading : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES → Bool → Reader → Prop
  /-- The translated encoder stands for the encoder state of the message
  being written. -/
  Writing : fictionet_proto_http1.http1.encoder.Encoder K LINES → Option ε → Prop

variable {B H K C ε : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-! ## Configuration -/

/-- The engine's configuration. -/
abbrev EngineConfig := fictionet_engine_http1.Config

/-- The capacities `Http1::new` accepts (`Http1::fits`). -/
def Fit (PENDING USER WIRE : Usize) (c : EngineConfig) : Prop :=
  1 ≤ PENDING.val ∧ PENDING.val + 5 ≤ USER.val ∧ 6 ≤ WIRE.val ∧
    1 ≤ c.user_octets.val ∧ 1 ≤ c.piece.val ∧ c.piece.val ≤ c.transport_octets.val ∧
    1 ≤ c.stream_segment.val

/-- The machine's capacities for a configuration. One that `Http1::new`
refuses has no engine; its capacities are the least ones. -/
noncomputable def limitsOf (PENDING USER WIRE : Usize) (c : EngineConfig) : Limits := by
  classical
  exact if h : Fit PENDING USER WIRE c then
    { pending := PENDING.val
      user := USER.val
      wire := WIRE.val
      userOctets := c.user_octets.val
      wireOctets := c.transport_octets.val
      piece := c.piece.val
      segment := c.stream_segment.val
      backing := c.stream_backing.val
      pendingRoom := h.1
      userRoom := h.2.1
      wireRoom := h.2.2.1
      userOctetsRoom := h.2.2.2.1
      pieceRoom := h.2.2.2.2.1
      pieceFits := h.2.2.2.2.2.1
      segmentRoom := h.2.2.2.2.2.2 }
  else
    { pending := 1, user := 6, wire := 6, userOctets := 1, wireOctets := 1, piece := 1
      segment := 1, backing := 0
      pendingRoom := Nat.le_refl _, userRoom := Nat.le_refl _, wireRoom := Nat.le_refl _
      userOctetsRoom := Nat.le_refl _, pieceRoom := Nat.le_refl _, pieceFits := Nat.le_refl _
      segmentRoom := Nat.le_refl _ }

/-- The engine spec's queue limits for the machine's capacities. Its
transport queue counts the write being given too. -/
def queuesOf (l : Limits) : QueueLimits where
  pending := l.pending
  user := l.user
  transport := l.wire + 1
  userOctets := l.userOctets
  transportOctets := l.wireOctets
  pendingRoom := l.pendingRoom
  userRoom := l.userRoom
  transportRoom := by have := l.wireRoom; omega
  userOctetsRoom := l.userOctetsRoom
  transportOctetsRoom := Nat.le_trans l.pieceRoom l.pieceFits

/-- What `Http1::new` is given: the configuration, the side (`true`:
server), the encoder's knowledge and the clock. -/
abbrev Given (K C : Type) := EngineConfig × Bool × K × C

/-- The recovery record a connection starts with: one that replaces a failed
pipeline holds no request of it (RFC 9112 9.3.2). -/
def recoveryOf (c : EngineConfig) : Option Recovery :=
  if c.failed_pipeline then some ⟨[], true, true, false⟩ else none

/-- The setup of the machine for what `Http1::new` is given. -/
noncomputable def setupOf (X : Codec K C ε HEAD LINES) (PENDING USER WIRE : Usize)
    (g : Given K C) : Setup ε where
  cfg :=
    { queues := queuesOf (limitsOf PENDING USER WIRE g.1)
      idleTimeout := g.1.idle_timeout.map (·.val)
      continueWait := g.1.continue_wait.val
      peerKnown11 := g.1.peer_known_11
      dateAt := X.dateAt g.2.2.2 }
  facts := X.facts
  sf := X.sendFacts g.2.2.1
  dcfg := X.dcfg g.2.1 g.1.decoder
  dec := X.dec
  enc := X.enc
  lim := limitsOf PENDING USER WIRE g.1
  server := g.2.1
  recovery := recoveryOf g.1
  reads := X.reads g.2.2.1
  answers := X.answers g.2.2.1
  protocols := X.protocols

/-- The configurations `Http1::new` builds an engine for. -/
def Valid (X : Codec K C ε HEAD LINES) (PENDING USER WIRE : Usize) (g : Given K C) : Prop :=
  Fit PENDING USER WIRE g.1 ∧ X.accepts g.2.1 g.1.decoder

/-! ## A pending request -/

def workOf : fictionet_engine_http1.Work → HttpSpec.Work
  | .Waiting => .waiting
  | .Running => .running
  | .Finished => .finished

/-- How a response to this method is framed (RFC 9112 6.3). -/
def askedOf (method : Octets) : fictionet_proto_http1.http1.head.Asked :=
  if method = bytes "HEAD" then .Head else if method = bytes "CONNECT" then .Connect else .Other

/-- The values of the field lines of one name, joined with commas; none when
no line has the name. -/
def joined (fs : List HttpSpec.Field) (field : String) : Option Octets :=
  match valuesOf fs field with
  | [] => none
  | v :: vs => some (vs.foldl (fun out w => out ++ [0x2C] ++ w) v)

/-- What the engine keeps of a pending request `e`. A server keeps the
method, the version and the TE and Upgrade values for the sender's checks; a
client keeps none of them. The client's own head parts (`x.head`) are not
related here: the owner of `client_upgrade` states what they are of
`e.request`. -/
structure ExchangeIs (server : Bool) (x : fictionet_engine_http1.Exchange H)
    (e : HttpSpec.Exchange) : Prop where
  asked : x.info.asked = askedOf e.request.method
  close : x.info.close = (e.mustClose || option e.request.headers "close")
  received : x.info.received = e.received
  work : workOf x.info.work = e.work
  upgrade : x.info.upgrade = option e.request.headers "upgrade"
  error : x.info.error.map (fun p => (Http1EngineProofs.error p.1, p.2.val)) = e.error
  modern : x.info.traits.modern = e.request.version.atLeast11
  safe : x.info.traits.safe = HttpSpec.safe e.request.method
  idempotent : x.info.traits.idempotent = HttpSpec.idempotent e.request.method
  continueDue : x.info.expect.continue_due = e.continueDue
  sent100 : x.info.expect.sent100 = e.sent100
  expects : x.info.expect.expects = expects100 e.request
  method : server = true → specBytes x.request.method.val = e.request.method
  version : server = true → versionOf x.request.version = e.request.version
  te : server = true → x.request.te.map (fun v => specBytes v.val) = joined e.request.headers "te"
  offers : server = true →
    x.request.upgrade.map (fun v => specBytes v.val) = joined e.request.headers "upgrade"

/-- The exchange table holds the pending requests `es`, oldest first: one
row for each, keyed by its number; the numbers run on from `first`; `oldest`
is the row of the first; and the two counts are of the requests with an
error to answer and of those that are not idempotent. -/
structure Pending (s : Engine B H K C HEAD LINES PENDING USER WIRE)
    (es : List HttpSpec.Exchange) : Prop where
  count : s.pending.val = es.length
  numbers : ∀ k (h : k < es.length), es[k].number = s.first.val + k
  next : es ≠ [] → s.first.val + es.length = s.next_number.val
  rows : ∀ k (h : k < es.length), ∃ (r : Nat) (key : U64) (x : fictionet_engine_http1.Exchange H),
    s.exchanges.rows.val[r]? = some (some (key, x)) ∧ key.val = s.first.val + k ∧
      ExchangeIs s.server x es[k]
  others : ∀ (r : Nat) (key : U64) (x : fictionet_engine_http1.Exchange H),
    s.exchanges.rows.val[r]? = some (some (key, x)) →
      s.first.val ≤ key.val ∧ key.val < s.first.val + es.length
  distinct : TableProofs.Distinct s.exchanges.rows.val
  oldest : es ≠ [] → ∃ x, s.exchanges.rows.val[s.oldest.val]? = some (some (s.first, x))
  errors : s.errors.val = (es.filter (fun e => e.error.isSome)).length
  unrepeatable :
    s.unrepeatable.val = (es.filter (fun e => !HttpSpec.idempotent e.request.method)).length

/-! ## The two directions -/

/-- The message being read. Of a request, a server keeps whether it closes
the connection and whether it is a CONNECT. -/
inductive ReadIs (server : Bool) : fictionet_engine_http1.Read → ReadState → Prop
  | head : ReadIs server .Head .head
  | paused : ReadIs server .Paused .paused
  | discard : ReadIs server .Discard .discard
  | ended : ReadIs server .Ended .ended
  | body {rd : fictionet_engine_http1.Receiving} {r : HttpSpec.Receiving} :
      rd.number.val = r.exchange.number → rd.discard = r.discardContent →
      rd.to_close = closeDelimited r.kind → rd.after.close_after = r.closeAfter →
      rd.after.explicit = r.response.any (fun p => option p.headers "close") →
      (server = true →
        rd.close = (r.exchange.mustClose || option r.exchange.request.headers "close") ∧
        rd.after.connect = (r.exchange.request.method == bytes "CONNECT")) →
      ReadIs server (.Body rd) (.body r)

/-- The content octets a body of a known length still takes. -/
def leftOf (kind : BodyKind) (count : Nat) : Option Nat :=
  match kind with
  | .length n => some (n - count)
  | _ => none

/-- The message being written. -/
inductive WriteIs : fictionet_engine_http1.Write → WriteState → Prop
  | ready : WriteIs .Ready .ready
  | ended : WriteIs .Ended .ended
  | body {w : fictionet_engine_http1.Sending} {sw : HttpSpec.Sending} :
      w.number.val = sw.exchange.number → w.left.map (·.val) = leftOf sw.kind sw.count →
      w.waiting.map (·.val) = sw.waiting → w.content_allowed = sw.contentAllowed →
      w.expects = expects100 sw.exchange.request → w.sent = decide (0 < sw.count) →
      w.close.to_close = closeDelimited sw.kind → w.close.closing = sw.closing →
      WriteIs (.Body w) (.body sw)

/-- A hand-over that waits for the request's body to be sent. -/
def HandoffIs (h : Option fictionet_engine_http1.Handoff) (g : Option HttpSpec.Handoff) : Prop :=
  match h, g with
  | none, none => True
  | some h, some (.upgrade _ _) => h.tunnel = false
  | some h, some (.tunnel _) => h.tunnel = true
  | _, _ => False

/-- The engine's protocol state is the engine spec's state `c`, whose two
queues the machine keeps apart. -/
structure Core (s : Engine B H K C HEAD LINES PENDING USER WIRE) (c : State) : Prop where
  server : c.server = s.server
  read : ReadIs s.server s.read c.read
  write : WriteIs s.write c.write
  pending : Pending s c.pending
  nextNumber : c.nextNumber = s.next_number.val
  stopRequests : c.stopRequests = s.requests.stop_requests
  processLimit : c.processLimit = s.process_limit.map (·.val)
  stopProcessing : c.stopProcessing = s.requests.stop_processing
  peer11 : c.peer11 = s.connection.peer11
  peerEnded : c.peerEnded = s.connection.peer_ended
  live : c.live = s.connection.live
  handoff : c.handoff.isSome = s.handed
  pendingHandoff : HandoffIs s.pending_handoff c.pendingHandoff
  now : c.now = s.now.val
  lastActivity : c.lastActivity = s.last_activity.val
  transport : c.transport = []
  user : c.user = []
  recoveryGate : c.recoveryGate = s.requests.recovery_gate
  abandoned : c.abandoned.map (·.number) = (s.abandoned.map (·.val)).toList
  lastCompleteClosed : c.lastCompleteClosed = s.history.last_complete_closed
  pipelined : c.pipelined = s.history.pipelined

/-! ## The shell -/

/-- A queued write. -/
def entryOf (W : World B H K C) : Wire B → Entry
  | .Octets o content => .octets (spanOf W o) content
  | .Finish => .finish
  | .Close => .close

def belowOf : fictionet_engine_http1.Below → Below
  | .Open => .open
  | .Ended why => .ended (endOf why)
  | .Failed => .failed

/-- The content the decoder reported and the application queue had no room
for: the octets of the held segment its span names. -/
def carryOf (W : World B H K C) (s : Engine B H K C HEAD LINES PENDING USER WIRE) : Octets :=
  match s.carry, s.segment with
  | some span, some held => ((octetsOf W.view held.bytes).take span.end.val).drop span.start.val
  | _, _ => []

/-- The translated engine `s` stands for the machine state `a`.

* `setup`, `fit`: the machine is set up for what the engine was built with,
  and that is a configuration `Http1::new` accepts.
* `sound`: the engine flags an overrun only for a stream that broke its contract
  (a range into a held slot or over the agreed sizes), which has failed.
* `core`: the protocol state.
* `ups`, `downs`: the two queues hold the machine's events and writes, the
  write being given (`front`) first; the octet and head counts are theirs.
* `held` to `started`: the reader.
* `reading`, `writing`: the codec's two states. -/
structure Rel (W : World B H K C) (X : Codec K C ε HEAD LINES)
    (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε) : Prop where
  setup : a.setup = setupOf X PENDING USER WIRE (s.config, s.server, s.encoder.knowledge, s.clock)
  fit : Fit PENDING USER WIRE s.config
  sound : s.overrun = true → a.reader.below = .failed
  core : Core s a.core
  ups : ∃ evs, QueueProofs.Holds s.user evs ∧ evs.map (upOf W) = a.ups
  downs : ∃ ws, QueueProofs.Holds s.wire ws ∧ (s.front.toList ++ ws).map (entryOf W) = a.downs ∧
    (s.front = none → ws = [])
  userOctets : s.user_octets.val = userOctets a
  wireOctets : s.wire_octets.val = wireOctets a
  parked : s.parked.val = parked a
  held : a.reader.held = s.segment.map (fun h => ⟨spanOf W h.bytes, h.at.val⟩)
  carry : a.reader.carry = carryOf W s
  carried : s.carry.isSome = true ↔ a.reader.carry ≠ []
  below : a.reader.below = belowOf s.below
  settled : a.reader.settled = s.reading.settled
  again : a.reader.again = s.reading.again
  started : a.reader.started = s.reading.started
  reading : X.Reading s.decoder s.server a.reader
  writing : X.Writing s.encoder a.writing

/-- The relation over the engine's items: the item trace is ghost. -/
def RelOver (W : World B H K C) (X : Codec K C ε HEAD LINES)
    (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Over B H ε) : Prop :=
  Rel W X s a.1

end Http1Machine
