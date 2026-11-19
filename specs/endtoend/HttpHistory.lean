import Recorder
import OrderedComposition
import Http1EngineSpec
import Http1Shared
import LinkEngineSpec
import TcpEngineSpec.Agreement

/-! The analogous release target for one connected HTTP/1 client/server pair.
The link model handles frames; IP routes datagrams; TCP and the byte-stream
provider deliver ordered bytes to the HTTP codec. A listener, route table,
address assignments, TCP ISS source, monotone clock, application facts and
link choices come from setup or the trusted driver. The agent supplies frames.
All four relations below are the RFC engine relations with no Observed hook. -/

namespace EndToEnd.Http
open Composition

inductive Side where | agent | server
  deriving DecidableEq

/-! ## The ISS a host step draws

RFC 9293 section 3.4.1: the host's steps take the ISS they draw as an
argument, fresh for the pair it opens (`OpenFresh`, `CommandFresh`,
`ReceiveFresh`: equal on the wire to the source's ISS for that pair and
clock) and in its cycle `[2^32, 2^33)`. The drivers here draw it from the
endpoint's ISS source: the source's value at the step's clock, lifted into
the cycle. -/

/-- The value in `[2^32, 2^33)` with the wire residue of `x`. -/
def cycleIss (x : Int) : Int := 2 ^ 32 + x % 2 ^ 32

theorem cycleIss_cycle (x : Int) : 2 ^ 32 ≤ cycleIss x ∧ cycleIss x < 2 ^ 33 := by
  unfold cycleIss; omega

theorem cycleIss_wire (x : Int) : TcpSpec.wireSeq (cycleIss x) = TcpSpec.wireSeq x := by
  have m : ((TcpSpec.modulus : Nat) : Int) = 2 ^ 32 := rfl
  unfold cycleIss TcpSpec.wireSeq
  rw [m]
  congr 2
  omega

/-- The ISS an active OPEN on `b` draws: the source's for the pair it
resolves, at the host's clock. -/
def openIss (src : TcpSpec.IssSource) (h : TcpSpec.Host) (b : TcpSpec.Binding) : Int :=
  match b.remote with
  | none => 2 ^ 32
  | some remote =>
    match b.address.or (h.ip.source remote.address) with
    | none => 2 ^ 32
    | some localAddress => cycleIss ((src.forPair ⟨⟨localAddress, b.port⟩, remote⟩).at h.now)

theorem openIss_cycle (src : TcpSpec.IssSource) (h : TcpSpec.Host) (b : TcpSpec.Binding) :
    2 ^ 32 ≤ openIss src h b ∧ openIss src h b < 2 ^ 33 := by
  unfold openIss
  split
  · norm_num
  · split
    · norm_num
    · exact cycleIss_cycle _

theorem openIss_fresh (src : TcpSpec.IssSource) (h : TcpSpec.Host) (b : TcpSpec.Binding)
    (active : Bool) : h.OpenFresh src b active (openIss src h b) := by
  intro remote localAddress _ hr hl
  simp only [openIss, hr, hl]
  exact cycleIss_wire _

/-- The ISS a command on `id` draws: a SEND on a listener opens actively. -/
def commandIss (src : TcpSpec.IssSource) (h : TcpSpec.Host) (id : Nat) : Int :=
  match h.listeners.find? (fun l => l.name == id) with
  | some l => openIss src h l.binding
  | none => 2 ^ 32

theorem commandIss_cycle (src : TcpSpec.IssSource) (h : TcpSpec.Host) (id : Nat) :
    2 ^ 32 ≤ commandIss src h id ∧ commandIss src h id < 2 ^ 33 := by
  unfold commandIss
  split
  · exact openIss_cycle _ _ _
  · norm_num

theorem commandIss_fresh (src : TcpSpec.IssSource) (h : TcpSpec.Host) (id : Nat)
    (e : TcpSpec.Event) : h.CommandFresh src id e (commandIss src h id) := by
  intro l _ hl _
  simp only [commandIss, hl]
  exact openIss_fresh _ _ _ _

/-- The ISS a received segment draws, at the clock of the connection it
reaches (the host's when it reaches none). -/
def receiveIss (src : TcpSpec.IssSource) (h : TcpSpec.Host) (i : TcpSpec.Incoming) : Int :=
  cycleIss ((src.forPair i.pair).at
    (match h.connectionFor i with | some c => c.engine.tcb.now | none => h.now))

theorem receiveIss_fresh (src : TcpSpec.IssSource) (h : TcpSpec.Host) (i : TcpSpec.Incoming) :
    h.ReceiveFresh src i (receiveIss src h i) :=
  cycleIss_wire _

/-! ## Draining the host

RFC 9293 section 3.9: the host holds each connection's outputs in that
connection's queues and a removed source's leftovers in pending queues.
The drivers here take the next output in one fixed order: the oldest
pending queue first, then the first connection with output. Each take is a
host step (`drainIpPending`, `drainIp`, and the same for the user); with
nothing queued there is nothing to take and the host is unchanged. -/

/-- The next output to IP, and the host without it. -/
def nextIp (h : TcpSpec.Host) : Option TcpSpec.IpOutput × TcpSpec.Host :=
  match h.ipPending with
  | q :: _ => (q.queue.head?, { h with ipPending := TcpSpec.dropPendingIpAt h.ipPending 0 })
  | [] =>
    match h.connections.find? (fun c => !c.engine.ipQueue.isEmpty) with
    | some c => (c.engine.ipQueue.head?,
        h.mapConnection c.name (fun e => { e with ipQueue := e.ipQueue.drop 1 }))
    | none => (none, h)

/-- The next result for an application, with its connection's name, and
the host without it. -/
def nextUser (h : TcpSpec.Host) : Option (Nat × TcpSpec.Effect) × TcpSpec.Host :=
  match h.userPending with
  | q :: _ => (q.head?, { h with userPending := TcpSpec.dropHeadAt h.userPending 0 })
  | [] =>
    match h.connections.find? (fun c => !c.engine.userQueue.isEmpty) with
    | some c => (c.engine.userQueue.head?.map (c.name, ·),
        h.mapConnection c.name (fun e => { e with userQueue := e.userQueue.drop 1 }))
    | none => (none, h)

/-- Every result for an application the host holds. -/
def userItems (h : TcpSpec.Host) : List (Nat × TcpSpec.Effect) :=
  h.userPending.flatten ++ h.connections.flatMap (fun c => c.engine.userQueue.map (c.name, ·))

theorem nextIp_step (src : TcpSpec.IssSource) (h : TcpSpec.Host) :
    TcpSpec.HostStep src h (nextIp h).2 ∨ (nextIp h).2 = h := by
  cases hp : h.ipPending with
  | cons q rest =>
    have s := TcpSpec.HostStep.drainIpPending (src := src) h 0 (by rw [hp]; simp)
    rw [hp] at s
    left; simpa only [nextIp, hp] using s
  | nil =>
    cases hc : h.connections.find? (fun c => !c.engine.ipQueue.isEmpty) with
    | some c =>
      left; simpa only [nextIp, hp, hc] using
        TcpSpec.HostStep.drainIp (src := src) h c (List.mem_of_find?_eq_some hc)
    | none => right; simp only [nextIp, hp, hc]

theorem nextUser_step (src : TcpSpec.IssSource) (h : TcpSpec.Host) :
    TcpSpec.HostStep src h (nextUser h).2 ∨ (nextUser h).2 = h := by
  cases hp : h.userPending with
  | cons q rest =>
    have s := TcpSpec.HostStep.drainUserPending (src := src) h 0 (by rw [hp]; simp)
    rw [hp] at s
    left; simpa only [nextUser, hp] using s
  | nil =>
    cases hc : h.connections.find? (fun c => !c.engine.userQueue.isEmpty) with
    | some c =>
      left; simpa only [nextUser, hp, hc] using
        TcpSpec.HostStep.drainUser (src := src) h c (List.mem_of_find?_eq_some hc)
    | none => right; simp only [nextUser, hp, hc]

inductive TcpCall where
  | step (before after : TcpSpec.Host)
  | receive (input : TcpSpec.Incoming) (choice : TcpSpec.Choice)
  | write (id : Nat) (span : ByteStream.Service.Range) (choice : TcpSpec.Choice)
  | transmit (result : Option TcpSpec.IpOutput)
  | read (result : Option (Nat × TcpSpec.Effect))

def TcpCalled (iss : TcpSpec.IssSource) (s : TcpSpec.Host) : TcpCall → TcpSpec.Host → Prop
  | .step before after, t => before = s ∧ after = t ∧ TcpSpec.HostStep iss s t
  | .receive input choice, t =>
    TcpSpec.HostChoice s choice ∧ t = s.receive input (receiveIss iss s input) choice
  | .write id span choice, t =>
    t = s.command id (.write span false) (commandIss iss s id) choice ∧ TcpSpec.HostStep iss s t
  | .transmit result, t => nextIp s = (result, t)
  | .read result, t => nextUser s = (result, t)

/-- Every TCP call is a host step, except a drain with nothing queued,
which leaves the host as it is (the host's queues are per connection, so
an empty take is no host transition). -/
theorem tcp_called_step {iss s c t} (h : TcpCalled iss s c t) :
    TcpSpec.HostStep iss s t ∨ t = s := by
  cases c with
  | step a b => exact .inl h.2.2
  | receive i choice =>
    rw [h.2]
    exact .inl (TcpSpec.HostStep.receive s i _ choice h.1 (receiveIss_fresh iss s i)
      (cycleIss_cycle _))
  | write id span choice => exact .inl h.2
  | transmit result =>
    have e := congrArg Prod.snd h
    simp only at e
    rw [← e]; exact nextIp_step iss s
  | read result =>
    have e := congrArg Prod.snd h
    simp only at e
    rw [← e]; exact nextUser_step iss s

inductive Call where
  | ingress (frames : List Bytes)
  | network (e : NetworkSpec.VisibleEntry)
  | writeExternal (port : Nat) (bytes : Bytes)
  | link (side : Side) (input : LinkEngineSpec.Action) (output : Option LinkEngineSpec.Output)
  | receiveFrame (side : Side) (wire : Bytes)
  | ip (side : Side) (input : IpSpec.Message) (received : List IpSpec.Output) (sent : List IpSpec.Frame)
  | tcp (side : Side) (call : TcpCall)
  | stream (side : Side) (connection : Nat) (action : ByteStream.Service.Input) (result : ByteStream.Service.Output)
  | http (side : Side) (connection : Nat) (input : HttpSpec.Input) (output : HttpSpec.Observation)

structure Event where
  time : Nat
  call : Call

inductive Entry where
  | attempt (time : Nat) (frame : Bytes)
  | request (time connection number : Nat) (head : HttpSpec.Request)

def capture (e : Event) : List Entry :=
  match e.call with
  | .ingress frames => frames.map (.attempt e.time)
  | .http .server id .drainUser (.user (some (.requestHead n r))) => [.request e.time id n r]
  | _ => []

def project {T : Type} (h : List Event) (f : Call → Option T) :=
  h.filterMap fun e => f e.call

/-- The lower-layer state paths at one endpoint, and the HTTP calls (including
empty pulls and ordered application and codec observations) from connection
creation. Receive and read labels bind TCP bytes to the host transition.
Other host operations record their before and after states. -/
structure EndpointRun (side : Side) (ipCfg : IpSpec.Config) (iss : TcpSpec.IssSource)
    (httpCfg : HttpSpec.Config) (facts : HttpSpec.ApplicationFacts) (h : List Event) : Prop where
  link : ∃ s t, LinkEngineSpec.Initial s ∧
    Path (fun x (p : LinkEngineSpec.Action × Option LinkEngineSpec.Output) y =>
      LinkEngineSpec.Transition x p.1 p.2 y) s
      (project h fun | .link ep i o => if ep = side then some (i,o) else none | _ => none) t
  ip : ∃ s t, IpSpec.Initial ipCfg s ∧ Path
      (fun x (p : IpSpec.Message × List IpSpec.Output × List IpSpec.Frame) y => IpSpec.Transition ipCfg x p.1 y ∧
        p.2 = (y.received.drop x.received.length, y.transmitted.drop x.transmitted.length)) s
      (project h fun | .ip ep i os fs => if ep = side then some (i, os, fs) else none | _ => none) t
  tcp : ∃ start last : TcpSpec.Host, start.now = 0 ∧ start.listeners = [] ∧ start.connections = [] ∧
    start.ipPending = [] ∧ start.userPending = [] ∧ TcpSpec.SourceSound start ∧
    (start.quietUntil = none ∨ start.quietUntil = some 120) ∧
    Path (TcpCalled iss) start
      (project h fun | .tcp ep c => if ep = side then some c else none | _ => none) last
  http : ∀ id, ∃ t, Path (fun x (p : HttpSpec.Input × HttpSpec.Observation) y =>
    HttpSpec.Transition httpCfg facts x p.1 p.2 y) (HttpSpec.initial (side == .server))
    (project h fun | .http ep n i o => if ep = side ∧ n = id then some (i,o) else none | _ => none) t

def edgeHistory (h : List Event) : History := ⟨h.filterMap (fun e => match e.call with
  | .ingress bs => some ⟨e.time, .ingress bs⟩
  | .network c => some ⟨e.time, .network c⟩
  | .writeExternal p b => some ⟨e.time, .writeExternal p b⟩
  | _ => none), []⟩

def StreamRun (h : List Event) : Prop :=
  ∀ (ep : Side) (id : Nat), ∃ (cfg : ByteStream.Service.Config), ∃ t, cfg.send.Valid ∧ cfg.recv.Valid ∧
    Path (fun x (p : ByteStream.Service.Input × ByteStream.Service.Output) y =>
      ByteStream.Service.call cfg x p.1 = (p.2, y)) {}
      (project h fun | .stream side n i o => if side = ep ∧ n = id then some (i,o) else none | _ => none) t

/-- A short HTTP head fits in one TCP segment in this control. The packet
medium carries IP datagrams. The link adapter exposes the Ethernet frame
whose decoded body supplies those IP bytes; Ethernet padding stays outside
the TCP checksum and HTTP body. -/
structure Leg (src dst : UInt32) (srcPort dstPort : UInt16) where
  frame : Bytes
  eth : Link.Eth.Frame
  packet : Bytes
  delivery : IpSpec.Delivery
  input : TcpSpec.Incoming
  choice : TcpSpec.Choice
  connection : Nat
  backing : Nat
  ordinal : Nat
  ethernet : Link.Eth.decode frame = .ok eth ∧ eth.payload = .typed Link.Eth.etherTypeIPv4 packet
  ipv4 : IpSpec.WellFormed4 packet ∧ FictionetSpec.Ip.v4Protocol packet = 6 ∧
    FictionetSpec.Ip.v4FragmentOffset packet = 0 ∧ FictionetSpec.Ip.v4MF packet = false
  pair : input.source = .v4 src ∧ input.destination = .v4 dst ∧
    IpSpec.source4 packet = TcpProtoSpec.beBytes 4 src.toNat ∧ IpSpec.destination4 packet = TcpProtoSpec.beBytes 4 dst.toNat ∧
    input.arrival.segment.header.srcPort = srcPort ∧ input.arrival.segment.header.dstPort = dstPort
  delivered : delivery.protocol = 6 ∧ delivery.payload = IpSpec.payload4 packet ∧
    delivery.source = TcpProtoSpec.beBytes 4 src.toNat ∧ delivery.destination = TcpProtoSpec.beBytes 4 dst.toNat
  tcp : TcpProtoSpec.decode (.ipv4 src.toBitVec dst.toBitVec) delivery.payload =
    .ok input.arrival.segment.toProto

def Leg.calls (l : Leg src dst sp dp) (ep : Side) (source port : Nat) : List Call :=
  let data := l.input.arrival.segment.data
  [.network ⟨.next port, .pulled (some ⟨source, l.ordinal, IpSpec.datagram4 l.packet⟩)⟩, .receiveFrame ep l.frame,
    .ip ep (.packet4 l.packet .unicast) [.deliver l.delivery] [], .tcp ep (.receive l.input l.choice),
    .tcp ep (.read (some (l.connection, .data ⟨data, data.length⟩))),
    .stream ep l.connection (.receive (.data ⟨data, l.backing⟩)) (.received true),
    .stream ep l.connection .pull (.event (some (.data ⟨data, l.backing⟩)))]

/-- A request and its reply have reversed addresses and ports. Both witnesses
    bind the frames to the IPv4 delivery and decoded TCP payload. -/
structure RoundTrip (port : UInt16) where
  query : Leg 0xc0000207 0xc0000235 port 80
  reply : Leg 0xc0000235 0xc0000207 80 port

def RoundTrip.onConnection (r : RoundTrip port) (id : Nat) : Prop :=
  r.query.connection = id ∧ r.reply.connection = id

def Leg.data (leg : Leg a b p q) := leg.input.arrival.segment.data

def RoundTrip.success (r : RoundTrip port) (request : HttpSpec.Request) (response : HttpSpec.Response) :
    List Call :=
  let id := r.query.connection
  [.ingress [r.query.frame]] ++ r.query.calls .server 0 1 ++
  [.http .server id (.requestHead request .none) .silent,
   .http .server id .drainUser (.user (some (.requestHead 0 request))),
   .http .server id .drainUser (.user (some (.endMessage 0 [])))] ++ r.reply.calls .agent 1 0 ++
  [.http .agent id (.responseHead response (.length 0)) .silent,
   .http .agent id .drainUser (.user (some (.responseHead 0 response 200))),
   .http .agent id .drainUser (.user (some (.endMessage 0 [])))]

def RoundTrip.rejection (r : RoundTrip port) (err : HttpSpec.Response) : List Call :=
  let id := r.query.connection
  [.ingress [r.query.frame]] ++ r.query.calls .server 0 1 ++
  [.http .server id (.rejectedHead .malformed (HttpSpec.bytes "GET")) .silent,
   .http .server id .drive .silent,
   .http .server id .drainTransport (.transport (some (.writeResponse err (.length 0)))),
   .http .server id .drainTransport (.transport (some .halfClose))] ++ r.reply.calls .agent 1 0

def requests (h : List Event) := project h fun
  | .http .server id .drainUser (.user (some (.requestHead n r))) => some (id, n, r)
  | _ => none

/-- All three exchanges occur in one history. The error closes the first
    connection. The repeated GET uses a new connection and request number 0.
    The history can also contain handshake, ACK, empty poll and close work. -/
def Controls (codec : Side → Http1Spec.Interface.DecoderConfig) (h : List Event) : Prop :=
  ∃ (first bad : RoundTrip 50000) (again : RoundTrip 50001)
    (req : HttpSpec.Request) (resp err : HttpSpec.Response),
    first.onConnection 0 ∧ bad.onConnection 0 ∧ again.onConnection 1 ∧
    req.method = HttpSpec.bytes "GET" ∧ resp.status = 200 ∧ err.status = 400 ∧
    Http1Spec.Interface.RequestHeadOk (codec .server) first.query.data .open req .none ∧
    Http1Spec.Interface.ResponseHeadOk (codec .agent) req.method req.headers first.reply.data resp (.length 0) ∧
    bad.query.data = HttpSpec.bytes "GET / HTTP/1.1\r\n Host: a\r\n\r\n" ∧
    bad.reply.data = HttpSpec.bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n" ∧
    again.query.data = first.query.data ∧ again.reply.data = first.reply.data ∧
    requests h = [(0,0,req), (1,0,req)] ∧
    (first.success req resp ++ bad.rejection err ++ again.success req resp ++ [Call.ingress [[]]]).Sublist
      (h.map Event.call)

end EndToEnd.Http
