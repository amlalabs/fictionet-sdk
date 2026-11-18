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

inductive TcpCall where
  | step (before after : TcpSpec.Host)
  | receive (input : TcpSpec.Incoming) (choice : TcpSpec.Choice)
  | write (id : Nat) (span : ByteStream.Service.Range) (choice : TcpSpec.Choice)
  | transmit (result : Option TcpSpec.IpOutput)
  | read (result : Option (Nat × TcpSpec.Effect))

def TcpCalled (iss : TcpSpec.IssSource) (s : TcpSpec.Host) : TcpCall → TcpSpec.Host → Prop
  | .step before after, t => before = s ∧ after = t ∧ TcpSpec.HostStep iss s t
  | .receive input choice, t => TcpSpec.HostChoice s choice ∧ t = s.receive input iss choice
  | .write id span choice, t => t = s.command id (.write span false) iss choice ∧ TcpSpec.HostStep iss s t
  | .transmit result, t => s.ipQueue.head? = result ∧ t = { s with ipQueue := s.ipQueue.drop 1 }
  | .read result, t => s.userQueue.head? = result ∧ t = { s with userQueue := s.userQueue.drop 1 }

theorem tcp_called_step {iss s c t} (h : TcpCalled iss s c t) : TcpSpec.HostStep iss s t := by
  cases c with
  | step a b => exact h.2.2
  | receive i choice => exact h.2 ▸ TcpSpec.HostStep.receive s i choice h.1
  | write id span choice => exact h.2
  | transmit result => exact h.2 ▸ TcpSpec.HostStep.drainIp s
  | read result => exact h.2 ▸ TcpSpec.HostStep.drainUser s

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
    start.ipQueue = [] ∧ start.userQueue = [] ∧ TcpSpec.SourceSound start ∧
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
