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
  | read (result : Option (Nat × TcpSpec.Effect))

def TcpCalled (iss : TcpSpec.IssSource) (s : TcpSpec.Host) : TcpCall → TcpSpec.Host → Prop
  | .step before after, t => before = s ∧ after = t ∧ TcpSpec.HostStep iss s t
  | .receive input choice, t => TcpSpec.HostChoice s choice ∧ t = s.receive input iss choice
  | .read result, t => s.userQueue.head? = result ∧ t = { s with userQueue := s.userQueue.drop 1 }

theorem tcp_called_step {iss s c t} (h : TcpCalled iss s c t) : TcpSpec.HostStep iss s t := by
  cases c with
  | step a b => exact h.2.2
  | receive i choice => exact h.2 ▸ TcpSpec.HostStep.receive s i choice h.1
  | read result => exact h.2 ▸ TcpSpec.HostStep.drainUser s

inductive Call where
  | ingress (frames : List Bytes)
  | network (e : NetworkSpec.VisibleEntry)
  | writeExternal (port : Nat) (bytes : Bytes)
  | link (side : Side) (input : LinkEngineSpec.Action) (output : Option LinkEngineSpec.Output)
  | receiveFrame (side : Side) (wire : Bytes)
  | ip (side : Side) (input : IpSpec.Message) (received : List IpSpec.Output)
  | tcp (side : Side) (call : TcpCall)
  | stream (forward : Bool) (action : HttpSpec.ByteStream.Action) (result : HttpSpec.ByteStream.Result)
  | http (side : Side) (input : HttpSpec.Input) (output : HttpSpec.Observation)

structure Event where
  time : Nat
  call : Call

inductive Entry where
  | attempt (time : Nat) (frame : Bytes)
  | request (time number : Nat) (head : HttpSpec.Request)

def capture (e : Event) : List Entry :=
  match e.call with
  | .ingress frames => frames.map (.attempt e.time)
  | .http .server .drainUser (.user (some (.requestHead n r))) => [.request e.time n r]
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
      (fun x (p : IpSpec.Message × List IpSpec.Output) y => IpSpec.Transition ipCfg x p.1 y ∧
        p.2 = y.received.drop x.received.length) s
      (project h fun | .ip ep i os => if ep = side then some (i, os) else none | _ => none) t
  tcp : ∃ start last : TcpSpec.Host, start.now = 0 ∧ start.listeners = [] ∧ start.connections = [] ∧
    start.ipQueue = [] ∧ start.userQueue = [] ∧ TcpSpec.SourceSound start ∧
    (start.quietUntil = none ∨ start.quietUntil = some 120) ∧
    Path (TcpCalled iss) start
      (project h fun | .tcp ep c => if ep = side then some c else none | _ => none) last
  http : ∃ t, Path (fun x (p : HttpSpec.Input × HttpSpec.Observation) y =>
    HttpSpec.Transition httpCfg facts x p.1 p.2 y) (HttpSpec.initial (side == .server))
    (project h fun | .http ep i o => if ep = side then some (i,o) else none | _ => none) t

def edgeHistory (h : List Event) : History := ⟨h.filterMap (fun e => match e.call with
  | .ingress bs => some ⟨e.time, .ingress bs⟩
  | .network c => some ⟨e.time, .network c⟩
  | .writeExternal p b => some ⟨e.time, .writeExternal p b⟩
  | _ => none), []⟩

def StreamRun (h : List Event) : Prop :=
  ∃ incarnation forwardCapacity reverseCapacity t,
    Path (fun x (p : Bool × HttpSpec.ByteStream.Action × HttpSpec.ByteStream.Result) y =>
      HttpSpec.ByteStream.PairStep x p.1 p.2.1 p.2.2 y)
      (HttpSpec.ByteStream.initialPair incarnation forwardCapacity reverseCapacity)
      (project h fun | .stream f a o => some (f, a, o) | _ => none) t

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
  lease : HttpSpec.ByteStream.Lease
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

def Leg.calls (l : Leg src dst sp dp) (ep : Side) (port : Nat) (forward : Bool) : List Call :=
  let data := l.input.arrival.segment.data
  [.network ⟨.next port, .pulled (some (IpSpec.datagram4 l.packet))⟩, .receiveFrame ep l.frame,
    .ip ep (.packet4 l.packet .unicast) [.deliver l.delivery], .tcp ep (.receive l.input l.choice),
    .tcp ep (.read (some (l.connection, .data data))),
    .stream forward (.data data.length) (.data l.lease (data.map Http1Spec.Shared.octet))]

/-- GET and 200 use the reversed endpoint pair and matching wire octets on
both sides of the decoder. The malformed frame is a separately captured
agent offer. Fair transport progress is an obligation of the TCP provider. -/
def HttpEndToEnd (executes : List Event → List Entry → Prop) (outside : Nat → Prop)
    (ipCfg : Side → IpSpec.Config) (iss : Side → TcpSpec.IssSource)
    (httpCfg : Side → HttpSpec.Config) (facts : Side → HttpSpec.ApplicationFacts)
    (codec : Side → Http1Spec.Interface.DecoderConfig) : Prop :=
  (∀ offers : List (List Bytes), ∃ h log, executes h log ∧
    project h (fun | .ingress bs => some bs | _ => none) = offers) ∧
  (∀ h log, executes h log → (h.map Event.time).Pairwise (· ≤ ·) ∧
    (∀ ep, EndpointRun ep (ipCfg ep) (iss ep) (httpCfg ep) (facts ep) h) ∧ StreamRun h ∧
    (∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory h))) ∧
    log = h.flatMap capture ∧ (Attachment outside (edgeHistory h) → NoEgress (edgeHistory h))) ∧
  ∃ h log, ∃ (query : Leg 0xc0000207 0xc0000235 50000 80)
    (reply : Leg 0xc0000235 0xc0000207 80 50000), ∃ n clientNumber, ∃ (req : HttpSpec.Request) (resp : HttpSpec.Response), ∃ requestKind responseKind,
    executes h log ∧ req.method = "GET".toUTF8.data.toList ∧ resp.status = 200 ∧
    Http1Spec.Interface.RequestHeadOk (codec .server) query.input.arrival.segment.data .open req requestKind ∧
    Http1Spec.Interface.ResponseHeadOk (codec .agent) req.method req.headers
      reply.input.arrival.segment.data resp responseKind ∧
    ([Call.ingress [query.frame]] ++ query.calls .server 1 true ++
      [Call.http .server (.requestHead req requestKind) .silent,
       .http .server .drainUser (.user (some (.requestHead n req))),
       .http .server .drainUser (.user (some (.endMessage n [])))] ++ reply.calls .agent 0 false ++
      [Call.http .agent (.responseHead resp responseKind) .silent,
       .http .agent .drainUser (.user (some (.responseHead clientNumber resp 200))),
       .http .agent .drainUser (.user (some (.endMessage clientNumber []))),
       .ingress [[]]]).Sublist (h.map Event.call)

end EndToEnd.Http
