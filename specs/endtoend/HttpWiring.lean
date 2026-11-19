import HttpDriver
import HttpTcp
import Http1Reference.Config
import Http1Reference.Encoder

namespace EndToEnd.Http
open HttpSpec.Interface Composition

/-- The physical and socket seams of the configured IPv4/TCP listener. Packet
    FIFOs preserve datagram boundaries. Byte FIFOs permit independent cuts. -/
inductive Lane where
  | captured
  | transmitted (ep : Side)
  | fromIp (ep : Side)
  | fromLink (ep : Side)
  | fromMedium (ep : Side)
  | fromFrame (ep : Side)
  | toTcp (ep : Side)
  | release (ep : Side)
  | toStream (ep : Side) (id : Nat)
  | toSocket (ep : Side) (id : Nat)
  deriving DecidableEq

inductive Item where
  | packet (bytes : Bytes)
  | incoming (i : TcpSpec.Incoming)
  | outgoing (o : TcpSpec.Outgoing)
  | delivery (d : IpSpec.Delivery)
  | octet (b : UInt8)
  /-- TCP reported the peer's FIN after the octets before it (RFC 9293 §3.10.7.4). -/
  | finished
  /-- TCP reported the connection reset or failed (RFC 9293 §3.10.7.3, §3.10.8). -/
  | failed

abbrev Queues := Lane → List Item
def emptyQueues : Queues := fun _ => []

inductive Transfer where
  | put (lane : Lane) (items : List Item)
  | offer (lane : Lane) (items retained : List Item)
  | consume (lane : Lane) (matchesItem : Item → Prop)
  | check (law : Prop)

def Transfer.allowed (q : Queues) : Transfer → Prop
  | .put .. => True
  | .offer k items retained => items <+: q k ∧ retained <:+ items
  | .consume k good => ∃ x xs, q k = x :: xs ∧ good x
  | .check law => law

def Transfer.apply (q : Queues) : Transfer → Queues
  | .put k xs => Function.update q k (q k ++ xs)
  | .offer k xs suffix => Function.update q k (suffix ++ (q k).drop xs.length)
  | .consume k _ => Function.update q k ((q k).drop 1)
  | .check _ => q

def ValidTransfers (q : Queues) : List Transfer → Queues → Prop
  | [], t => t = q
  | a :: rest, t => a.allowed q ∧ ValidTransfers (a.apply q) rest t

def ipv4Envelope (receiver : Side) (wire : Bytes) : Option Bytes := do
  let .ok f := Link.Eth.decode wire | none
  guard (f.dst.toList == Transport.mac receiver)
  let .typed 2048 packet := f.payload | none
  return IpSpec.datagram4 packet

def endpoint : Nat → Option Side | 0 => some .agent | 1 => some .server | _ => none

def ipOutput (ep : Side) : IpSpec.Output → List Transfer
  | .deliver d =>
    if d.ipv6 || d.protocol != 6 then [] else
    [.put (.release ep) [.delivery d]] ++
    match TcpProtoSpec.decode (network d) d.payload with
    | .error _ => []
    | .ok seg => [.put (.toTcp ep) [.incoming (incoming d seg)]]
  | _ => []

def encodedSegment (req : IpSpec.Send) (o : TcpSpec.Outgoing) : Prop :=
  ∃ src dst : UInt32, o.pair.localSocket.address = .v4 src ∧ o.pair.remoteSocket.address = .v4 dst ∧
    req.source = TcpProtoSpec.beBytes 4 src.toNat ∧ req.destination = TcpProtoSpec.beBytes 4 dst.toNat ∧
    ∃ seg, TcpProtoSpec.decode (.ipv4 src.toBitVec dst.toBitVec) req.payload = .ok seg ∧
      seg = { o.segment.toProto with header := { o.segment.toProto.header with
        checksum := seg.header.checksum, dataOffset := seg.header.dataOffset } }

def ipInput (ep : Side) : IpSpec.Message → List Transfer
  | .packet4 p _ => [.offer (.fromFrame ep) [.packet (IpSpec.datagram4 p)] []]
  | .releaseDelivery d => if d.ipv6 || d.protocol != 6 then [] else
      [.offer (.release ep) [.delivery d] []]
  | .send req => if req.ipv6 || req.protocol != 6 then [] else
      [.consume (.transmitted ep) (fun | .outgoing s => encodedSegment req s | _ => False)]
  | _ => []

/-- Administrative TCP steps in this fixed profile exclude a second
    unobserved write, packet reception or FIFO drain. -/
def LocalTcp (src : TcpSpec.IssSource) (s t : TcpSpec.Host) : Prop :=
  (∃ id bind active cfg iss ch, t = s.open id bind active cfg iss ch ∧
    TcpSpec.HostStep src s t) ∨
  (∃ id e iss ch, TcpSpec.commandEvent e = true ∧ (∀ span urgent, e ≠ TcpSpec.Event.write span urgent) ∧
    t = s.command id e iss ch ∧ TcpSpec.HostStep src s t) ∨
  (∃ ms, t = { s with
      now := s.now + ms
      listeners := s.listeners.map (fun l => { l with tcb := TcpSpec.advance l.tcb (s.now + ms) }) }) ∨
  (∃ c last, c ∈ s.connections ∧ t = s.collect { c with engine := last } ∧ TcpSpec.HostStep src s t)

/-- An error for `id`. -/
def errorFor (id : Nat) : Nat × TcpSpec.Effect → Bool
  | (n, .error _) => n == id
  | _ => false

/-- TCP refused a write on `id`: the call added an error for `id` to the
    results the host holds for applications. TCP accepts a write by taking
    its range, with no answer. -/
def refusedWrite (id : Nat) (before after : TcpSpec.Host) : Bool :=
  decide (((userItems before).filter (errorFor id)).length <
    ((userItems after).filter (errorFor id)).length)

/-! ## The ends of a byte stream -/

/-- RFC 9293 §3.10.7.4 and §3.10.7.3: what the stream receives on a TCP
socket, as items of the socket's ordered queue. Octets are the octets TCP
delivered. A clean end is TCP's report that the peer's FIN arrived after all
those octets. A failure is TCP's report that the connection
was reset or failed; it fails the reading side, the writing side, or
both. TCP has no truncated end: that is a TLS notion (RFC 8446 §6.1), so on
this stack it has no TCP origin and no items. -/
def arrivalItems : ByteStream.Service.Arrival → Option (List Item)
  | .data r => some (r.bytes.map Item.octet)
  | .ended .normal => some [.finished]
  | .ended .truncated => none
  | .readFailed _ | .writeFailed _ | .failed _ => some [.failed]

/-- Passing a write transfers the offered range only when TCP took it. A
    refusal retains that range, including when it is offered again.
    Agent-originated frames may also be supplied by its raw capture boundary.
    TCP's reports of the peer's FIN and of a reset go into the same queue as
    the octets it delivered, and every stream arrival takes its own items from
    that queue, so an end or a failure has a TCP origin and follows the octets
    before it. -/
def transfers (iss : Side → TcpSpec.IssSource) (before after : Side → TcpSpec.Host) : Call → List Transfer
  | .ingress frames => [.put .captured ((frames.filterMap (ipv4Envelope .server)).map Item.packet)]
  | .network ⟨.step _ port bs, .stepped out⟩ =>
    match endpoint port with
    | none => [.check (bs = [])]
    | some ep => [.offer (if ep = .agent then .captured else .fromLink ep)
        (bs.map Item.packet) (out.refused.map Item.packet)]
  | .network ⟨.next port, .pulled (some d)⟩ =>
    match endpoint port with | none => [] | some ep => [.put (.fromMedium ep) [.packet d.bytes]]
  | .receiveFrame ep frame =>
    match ipv4Envelope ep frame with
    | none => []
    | some ip => [.offer (.fromMedium ep) [.packet ip] [], .put (.fromFrame ep) [.packet ip]]
  | .tcp ep (.step s t) => [.check (LocalTcp (iss ep) s t)]
  | .tcp ep (.transmit (some (.send o))) => [.put (.transmitted ep) [.outgoing o]]
  | .tcp ep (.receive i _) => [.offer (.toTcp ep) [.incoming i] []]
  | .tcp ep (.read (some (id,.data r))) => [.put (.toStream ep id) (r.bytes.map Item.octet)]
  | .tcp ep (.read (some (id,.endOfStream))) => [.put (.toStream ep id) [.finished]]
  | .tcp ep (.read (some (id,.reset))) => [.put (.toStream ep id) [.failed]]
  | .tcp ep (.write id span _) =>
    let refused := refusedWrite id (before ep) (after ep)
    [.offer (.toSocket ep id) (span.bytes.map Item.octet)
      (if refused then span.bytes.map Item.octet else [])]
  | .stream ep id (.receive a) (.received accepted) =>
    match arrivalItems a with
    | none => [.check False]
    | some items => [.offer (.toStream ep id) items (if accepted then [] else items)]
  | .stream ep id .transmit (.wire (some (.data r))) => [.put (.toSocket ep id) (r.bytes.map Item.octet)]
  | .ip ep i outputs sent => ipInput ep i ++ outputs.flatMap (ipOutput ep) ++
      [.put (.fromIp ep) (sent.map fun f => Item.packet f.bytes)]
  | .link ep (.send4 p) out =>
    [.offer (.fromIp ep) [.packet p.bytes] (if out = some .busy then [.packet p.bytes] else [])] ++
    (match ep, out with | .server, some (.ipv4 _ q) => [.put (.fromLink .server) [.packet q.bytes]] | _, _ => [])
  | .link .server _ (some (.ipv4 _ p)) => [.put (.fromLink .server) [.packet p.bytes]]
  | _ => []

/-- An end or a failure reaches a stream only as the next item TCP reported
for that socket: no such item, no arrival, and no octet TCP delivered before
it can be overtaken. -/
theorem arrival_needs_report {iss : Side → TcpSpec.IssSource} {before after : Side → TcpSpec.Host}
    {ep : Side} {id : Nat} {a : ByteStream.Service.Arrival} {x : Item} {accepted : Bool} {q t : Queues}
    (single : arrivalItems a = some [x])
    (valid : ValidTransfers q (transfers iss before after
      (.stream ep id (.receive a) (.received accepted))) t) :
    ∃ rest, q (.toStream ep id) = x :: rest := by
  simp only [transfers, single, ValidTransfers, Transfer.allowed] at valid
  obtain ⟨⟨⟨rest, eq⟩, -⟩, -⟩ := valid
  exact ⟨rest, eq.symm⟩

/-- A clean end needs TCP's report of the peer's FIN at the head of the queue. -/
theorem end_needs_fin {iss : Side → TcpSpec.IssSource} {before after : Side → TcpSpec.Host}
    {ep : Side} {id : Nat} {accepted : Bool} {q t : Queues}
    (valid : ValidTransfers q (transfers iss before after
      (.stream ep id (.receive (.ended .normal)) (.received accepted))) t) :
    ∃ rest, q (.toStream ep id) = .finished :: rest :=
  arrival_needs_report rfl valid

/-- With nothing from TCP, a clean end has no origin. -/
theorem end_without_fin {iss : Side → TcpSpec.IssSource} {before after : Side → TcpSpec.Host}
    {ep : Side} {id : Nat} {accepted : Bool} {t : Queues} :
    ¬ ValidTransfers emptyQueues (transfers iss before after
      (.stream ep id (.receive (.ended .normal)) (.received accepted))) t := by
  intro valid
  obtain ⟨rest, eq⟩ := end_needs_fin valid
  cases eq

/-- A clean end cannot overtake an octet TCP delivered before the FIN. -/
theorem end_after_octets {iss : Side → TcpSpec.IssSource} {before after : Side → TcpSpec.Host}
    {ep : Side} {id : Nat} {accepted : Bool} {q t : Queues} {b : UInt8} {more : List Item}
    (queued : q (.toStream ep id) = .octet b :: more) :
    ¬ ValidTransfers q (transfers iss before after
      (.stream ep id (.receive (.ended .normal)) (.received accepted))) t := by
  intro valid
  obtain ⟨rest, eq⟩ := end_needs_fin valid
  rw [queued] at eq
  cases eq

/-- A failure needs TCP's report that the connection was reset. -/
theorem failure_needs_reset {iss : Side → TcpSpec.IssSource} {before after : Side → TcpSpec.Host}
    {ep : Side} {id : Nat} {why : ByteStream.Service.Failure} {accepted : Bool} {q t : Queues}
    (valid : ValidTransfers q (transfers iss before after
      (.stream ep id (.receive (.failed why)) (.received accepted))) t) :
    ∃ rest, q (.toStream ep id) = .failed :: rest :=
  arrival_needs_report rfl valid

/-- TCP has no truncated end, so a stream on it never receives one. -/
theorem truncated_refused {iss : Side → TcpSpec.IssSource} {before after : Side → TcpSpec.Host}
    {ep : Side} {id : Nat} {accepted : Bool} {q t : Queues} :
    ¬ ValidTransfers q (transfers iss before after
      (.stream ep id (.receive (.ended .truncated)) (.received accepted))) t := by
  intro valid
  simp only [transfers, arrivalItems, ValidTransfers, Transfer.allowed] at valid
  exact valid.1

/-- TCP's report of the peer's FIN, then the stream's clean end, is a valid
sequence from empty queues. -/
theorem fin_then_end {iss : Side → TcpSpec.IssSource} {before after : Side → TcpSpec.Host}
    {ep : Side} {id : Nat} :
    ∃ m t, ValidTransfers emptyQueues
        (transfers iss before after (.tcp ep (.read (some (id, .endOfStream))))) m ∧
      ValidTransfers m (transfers iss before after
        (.stream ep id (.receive (.ended .normal)) (.received true))) t := by
  refine ⟨Function.update emptyQueues (.toStream ep id) [.finished],
    Function.update (Function.update emptyQueues (.toStream ep id) [.finished]) (.toStream ep id) [],
    ?_, ?_⟩
  · simp [transfers, ValidTransfers, Transfer.allowed, Transfer.apply, emptyQueues]
  · simp [transfers, arrivalItems, ValidTransfers, Transfer.allowed, Transfer.apply]

open Http1Spec.Ref (refDec refEnc EncState)

/-- Between two observed calls the decoder can advance to the next message
    only after all reported inputs have been consumed, retaining its suffix. -/
inductive Restart (cfg : Http1Spec.Interface.DecoderConfig) (s : HttpSpec.State) : Wire → Wire → Prop where
  | stay (w) : Restart cfg s w w
  | next {w side rest} : w.side = some side → w.taken ≠ [] →
      (refDec.read cfg side w.input w.conn).stop = some (.next rest) →
      CodecFeeds cfg refDec s.server w.side w.input w.conn w.taken →
      Restart cfg s w { w with input := rest, taken := [] }

def decoderStep (cfg : Http1Spec.Interface.DecoderConfig) (ep : Side) (id : Nat)
    (s : HttpSpec.State) (w : Wire) (c : Call) (z : Wire) : Prop :=
  ∃ u, Restart cfg s w u ∧ match c with
  | .stream p n .pull (.event (some (.data r))) => if p = ep ∧ n = id then
      u.conn = .open ∧ z = { u with input := u.input ++ r.bytes } else z = u
  | .stream p n .pull (.event (some (.ended why))) => if p = ep ∧ n = id then
      u.conn = .open ∧ z = { u with conn := HttpSpec.ByteStream.connectionEnd why } else z = u
  | .stream p n .pull (.event (some (.readFailed _))) | .stream p n .pull (.event (some (.failed _))) =>
      if p = ep ∧ n = id then z = { u with conn := .closedWithError } else z = u
  | .http p n i _ => if p = ep ∧ n = id ∧ fromBelow i = true then
      Offered cfg refDec s u i ∧ z = { u with side := u.sideIn s, taken := u.taken ++ [i] } else z = u
  | _ => z = u

/-- Encoded octets are fixed by a successful reference codec call for the
    drained head, content or trailers. Bodies keep the encoder continuation
    from the preceding head. The deployed writer must agree on the wire. -/
inductive Encoded : Option EncState → HttpSpec.TransportOut → Bytes → Option EncState → Prop where
  | request {ctx r k b w} : refEnc.request ctx r k = some (b,w) → Encoded none (.writeRequest r k) b w
  | response {ctx r k closes b w} : refEnc.response ctx r k closes = some (b,w) →
      Encoded none (.writeResponse r k) b w
  | content {s d b t} : refEnc.content s d = some (b,t) → Encoded (some s) (.data d) b (some t)
  | finish {s ts b} : refEnc.finish s ts = some b → Encoded (some s) (.finish ts) b none
  | halfClose {s} : Encoded s .halfClose [] none
  | close {s} : Encoded s .close [] none

structure CodecBuffers where
  read : Wire := ⟨[], .open, none, []⟩
  producing : Option EncState := none
  encoder : Option EncState := none
  waiting : Bytes := []

def encoderStep (ep : Side) (id : Nat) (b : CodecBuffers) (c : Call) (z : CodecBuffers) : Prop :=
  let unchanged := z.encoder = b.encoder ∧ z.waiting = b.waiting
  match c with
  | .http p n .drainTransport (.transport (some out)) => if p = ep ∧ n = id then
      ∃ wire, Encoded b.encoder out wire z.encoder ∧ z.waiting = b.waiting ++ wire else unchanged
  | .stream p n (.submit (.write range)) (.submitted accepted) => if p = ep ∧ n = id then
      (range.bytes <+: b.waiting ∧ z.encoder = b.encoder ∧
        z.waiting = if accepted then b.waiting.drop range.bytes.length else b.waiting) ∨
      (ep = .agent ∧ b.waiting = [] ∧ unchanged) else unchanged
  | _ => unchanged

structure Buffers where
  queues : Queues := emptyQueues
  codec : Side → Nat → CodecBuffers := fun _ _ => {}

structure BoundaryState where
  buffers : Buffers
  tcp : Side → TcpSpec.Host
  http : Side → Nat → HttpSpec.State

def Boundaries (iss : Side → TcpSpec.IssSource) (cfg : Side → Http1Spec.Interface.DecoderConfig)
    (httpCfg : Side → HttpSpec.Config) (facts : Side → HttpSpec.ApplicationFacts) (sf : Side → SendFacts)
    (s : BoundaryState) (e : Event) (t : BoundaryState) : Prop :=
  ValidTransfers s.buffers.queues (transfers iss s.tcp t.tcp e.call) t.buffers.queues ∧
  ∀ ep id, decoderStep (cfg ep) ep id (s.http ep id) (s.buffers.codec ep id).read e.call
    (t.buffers.codec ep id).read ∧ encoderStep ep id (s.buffers.codec ep id) e.call (t.buffers.codec ep id) ∧
    match httpObs ep id e.call with
    | none => (t.buffers.codec ep id).producing = (s.buffers.codec ep id).producing
    | some (i,_) => ∃ outs, NewWrites (s.http ep id) (t.http ep id) outs ∧
        Encodes (httpCfg ep) (facts ep) (sf ep) refEnc (s.http ep id) (commandWait i)
          (s.buffers.codec ep id).producing outs (t.buffers.codec ep id).producing

def Joined (iss : Side → TcpSpec.IssSource) (cfg : Side → Http1Spec.Interface.DecoderConfig)
    (httpCfg : Side → HttpSpec.Config) (facts : Side → HttpSpec.ApplicationFacts) (sf : Side → SendFacts)
    (x : BoundaryState) (e : Event) (y : BoundaryState) : Prop :=
  Boundaries iss cfg httpCfg facts sf x e y ∧ ∀ ep,
    (match tcpObs ep e.call with
      | none => y.tcp ep = x.tcp ep
      | some c => TcpCalled (iss ep) (x.tcp ep) c (y.tcp ep)) ∧
    ∀ id, match httpObs ep id e.call with
      | none => y.http ep id = x.http ep id
      | some (i,o) => HttpSpec.Transition (httpCfg ep) (facts ep) (x.http ep id) i o (y.http ep id)

def Coupled (iss : Side → TcpSpec.IssSource) (cfg : Side → Http1Spec.Interface.DecoderConfig)
    (httpCfg : Side → HttpSpec.Config) (facts : Side → HttpSpec.ApplicationFacts) (h : List Event) : Prop :=
  (∀ ep, Http1Spec.Interface.CodecObligations refDec (cfg ep) (ep == .server) refEnc) ∧
  ∃ sf s t, s.buffers = {} ∧ (∀ ep, InitialHost (s.tcp ep)) ∧
    (∀ ep id, s.http ep id = HttpSpec.initial (ep == .server)) ∧ Path
      (Joined iss cfg httpCfg facts sf) s h t

end EndToEnd.Http
