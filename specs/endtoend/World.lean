import DnsLayers
import DnsSatisfiable
import UdpIpBoundary
import UdpObligations
import NetRefines

/-! A closed routed medium with two /32 routes and an unattached-by-routing
gateway. The agent supplies arbitrary IPv4 wire bytes at port 0. The evaluator
owns time, scheduling, bindings, routes, interface addresses, MTU, DNS zones,
reader/writer selection, and the persistent append sink. Only fresh ingress
is captured on the agent side. Retrying a refused suffix is a network step.
The protocol request boundary is a DNS server call consuming a decoded query
on a listening UDP endpoint. A reply is observed at the agent's network pull.
IP, UDP and DNS use their RFC engine relations. The medium uses NetworkSpec. -/

namespace EndToEnd

open DnsEngine.Satisfiable
abbrev Bytes := List UInt8

def medium : NetworkSpec.Config :=
  { links := [⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩]
    routes := [⟨⟨.v4 0xc0000207, 32⟩, 0⟩, ⟨⟨.v4 0xc0000235, 32⟩, 1⟩]
    gateways := [2] }

def ipConfig : IpSpec.Config :=
  { IpSpec.RfcExamples.config with local4 := fun a => a == listener.addr
                                   upper4 := fun n => n == 17 }

def serverAddress : UdpSpec.Address := .v4 [192, 0, 2, 53] rfl
def agentAddress : UdpSpec.Address := .v4 [192, 0, 2, 7] rfl
def socket : UdpSpec.Binding := ⟨some serverAddress, 53⟩

def services : UdpSpec.IpServices where
  source remote _ := if remote.isV4 then some serverAddress else none
  maxSizes _ _ _ := (ipConfig.emtu4 - 20, ipConfig.mtu4 - 20)

def udpConfig : UdpSpec.Config :=
  { receiveBuffer := 512, reportCapacity := 1, ephemeralPorts := ⟨49152, 65535, by decide, by decide⟩
    reportUnreachable := true, requireChecksum := false, socketCapacity := 1 }

/-- Fixed IPv4/UDP fixtures of the routed profile, including the IP checksum. -/
private def envelope (total check length : UInt8) (body : Bytes) : Bytes :=
  [69,0,0,total,0,0,0,0,64,17,246,check,192,0,2,7,192,0,2,53,
   195,80,0,53,0,length,0,0] ++ body

def queryPacket := envelope 52 124 32 wwwQueryBytes
def badPacket := envelope 64 112 44 badBytes

/-- Tagged calls at the evaluator edge. A network step records the full offer,
refused suffix, drops and wake. Each UDP/DNS call carries its actual result. -/
inductive Call where
  | ingress (batch : List Bytes)
  | network (entry : NetworkSpec.VisibleEntry)
  | ip (action : IpSpec.Message) (delivered : List IpSpec.Output) (sent : List IpSpec.Frame)
  | udp (action : UdpSpec.Action) (result : UdpSpec.Observation)
  | dns (input : DnsEngine.Input) (result : Option DnsEngine.Output)
  | dnsWrite (output : DnsEngine.Output) (wire : Option (DnsEngine.Route × Bytes))
  | writeExternal (port : NetworkSpec.Port) (bytes : Bytes)

structure TimedCall where
  time : Nat
  call : Call

inductive Record where
  | attempt (time : Nat) (bytes : Bytes)
  | query (time : Nat) (localPeer remote : Dns.Endpoint) (message : Dns.Message)
  deriving DecidableEq

def capture (e : TimedCall) : List Record :=
  match e.call with
  | .ingress batch => batch.map (.attempt e.time)
  | .dns (.message (.udp l r) m _) _ =>
      if l ∈ modelConfig.listeners ∧ m.header.qr = false then [.query e.time l r m] else []
  | _ => []

structure History where
  calls : List TimedCall
  persisted : List Record

def onClock (previous dnsTick : Nat) (e : TimedCall) : Prop :=
  previous ≤ e.time ∧ e.time < NetworkSpec.Limit ∧
  match e.call with
  | .network ⟨.step now _ _, _⟩ | .ip (.tick now) _ _ => now = e.time
  | .dns (.tick elapsed) _ => dnsTick + elapsed = e.time
  | _ => True

def nextDnsTick (previous : Nat) (e : TimedCall) : Nat :=
  match e.call with | .dns (.tick _) _ => e.time | _ => previous

def Timely : Nat → Nat → List TimedCall → Prop
  | _, _, [] => True
  | p, t, e :: rest => onClock p t e ∧ Timely e.time (nextDnsTick t e) rest

def networkEvent (e : TimedCall) :=
  match e.call with | .network c => some c | _ => none

def networkCalls (h : History) := h.calls.filterMap networkEvent

def udpEvent (e : TimedCall) :=
  match e.call with | .udp a o => some (a, o) | _ => none

def udpCalls (h : History) := h.calls.filterMap udpEvent

def dnsEvent (e : TimedCall) :=
  match e.call with | .dns i o => some (i, o) | _ => none

def dnsCalls (h : History) := h.calls.filterMap dnsEvent

def ipEvent (e : TimedCall) :=
  match e.call with | .ip a received sent => some (a, received, sent) | _ => none

def ipCalls (h : History) := h.calls.filterMap ipEvent

inductive IpCalls : IpSpec.Machine → List (IpSpec.Message × List IpSpec.Output × List IpSpec.Frame) → IpSpec.Machine → Prop where
  | nil (s) : IpCalls s [] s
  | cons : IpSpec.Transition ipConfig s a m → IpCalls m rest t →
      IpCalls s ((a, m.received.drop s.received.length, m.transmitted.drop s.transmitted.length) :: rest) t

open Aeneas.Std in
abbrev UdpRuntime := fictionet_engine_udp.Udp UdpClosed.Host UdpClosed.Buf
  1#usize 65#usize

def ActualUdp (h : History) : Prop :=
  ∃ start last : UdpRuntime, UdpClosed.start udpConfig [serverAddress] services = some start ∧
    UdpMachine.run UdpClosed.bytesOf UdpClosed.ipI UdpClosed.asRef start
      (((udpCalls h).map Prod.fst).map UdpClosed.callOf) = .ok (last, (udpCalls h).map Prod.snd)

structure Conforms (h : History) : Prop where
  actualUdp : ActualUdp h
  routed : ∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls h)
  ip : ∃ s t, IpSpec.Initial ipConfig s ∧ IpCalls s (ipCalls h) t
  udp : ∃ t, UdpSpec.Run (udpConfig.start [serverAddress] services)
    ((udpCalls h).map Prod.fst) ((udpCalls h).map Prod.snd) t
  dns : ∃ t, DnsEngine.Interface.Run modelConfig {} ((dnsCalls h).map Prod.fst)
    ((dnsCalls h).map Prod.snd) t

/-- The host adapter knows which returned ports can reach external I/O.
Every physical write must be sourced from an actual earlier pull on one of
these ports. This trusted premise also excludes a bypass around the medium. -/
structure Attachment (outside : NetworkSpec.Port → Prop) (h : History) : Prop where
  marked : ∀ p, outside p → p ∈ medium.gateways
  wiring : ∀ pre post t p b, h.calls = pre ++ ⟨t, .writeExternal p b⟩ :: post →
    outside p ∧ ∃ earlier ∈ pre, ∃ d : NetworkSpec.VisibleDelivery, d.bytes = b ∧
      earlier.call = .network ⟨.next p, .pulled (some d)⟩

def NoEgress (h : History) : Prop :=
  ∀ t p b, (⟨t, .writeExternal p b⟩ : TimedCall) ∉ h.calls

/-- IP and UDP validity on the *returned bytes*, the reverse socket pair,
and a DNS response to the original question, including its transaction ID. -/
def AnswerPacket (packet : Bytes) : Prop :=
  IpSpec.WellFormed4 packet ∧ IpSpec.source4 packet = listener.addr ∧
  IpSpec.destination4 packet = peer.addr ∧ FictionetSpec.Ip.v4Protocol packet = 17 ∧
  FictionetSpec.Ip.v4FragmentOffset packet = 0 ∧ FictionetSpec.Ip.v4MF packet = false ∧
  ∃ d header m, UdpIpBoundary.receive ipConfig
    (IpSpec.delivery4 (IpSpec.header4 packet) (IpSpec.payload4 packet) packet true
      (some peer.addr)) = .ok (d, IpSpec.delivery4 (IpSpec.header4 packet)
        (IpSpec.payload4 packet) packet true (some peer.addr)) ∧
    UdpSpec.validate false d = .ok header ∧ header.srcPort = 53 ∧ header.dstPort = 50000 ∧
    Dns.decodeWith DnsEngine.Interface.receiverProfile
      (DnsLayers.bytes (UdpSpec.received d header).payload) = .ok m ∧
    Dns.ResponseTo wwwQuery m ∧ m.header.rcode = 0 ∧
    (∃ rr ∈ m.records, Dns.SameRR rr wwwAddress)

/-- The successful exchange is witnessed by the same values at consecutive
interfaces. Source and destination ports, the retained IP delivery, routed
packets, application output and writer bytes are observable at these calls. -/
structure Crossing (packet : Bytes) where
  delivery : StackBoundary.IpDelivery
  datagram : UdpSpec.Datagram
  receipt : UdpSpec.Received
  wire : Bytes
  command : UdpSpec.Send
  outgoing : UdpSpec.Outgoing
  send : IpSpec.Send
  offered : NetworkSpec.VisibleStep
  replyOffered : NetworkSpec.VisibleStep
  queryOrdinal : Nat
  replyOrdinal : Nat
  fromIp : UdpIpBoundary.receive ipConfig delivery = .ok (datagram, delivery)
  toDns : DnsLayers.fromUdp modelConfig modelHost (.datagram receipt) =
    some (.message serverRoute wwwQuery 24)
  fromDns : DnsEngine.Interface.Sends serverResponse (serverRoute, wire)
  toUdp : DnsLayers.destination serverResponse wire = some (.udp command)
  toIp : UdpIpBoundary.send outgoing = .ok send
  payload : IpSpec.payload4 packet = send.payload
  admitted : offered.accepted = true ∧ offered.refused = [] ∧ offered.drops = []
  admittedReply : replyOffered.accepted = true ∧ replyOffered.refused = [] ∧ replyOffered.drops = []

def Exchange (packet : Bytes) (c : Crossing packet) : List Call :=
  [.ingress [queryPacket], .network ⟨.step 0 0 [queryPacket], .stepped c.offered⟩,
   .network ⟨.next 1, .pulled (some ⟨0, c.queryOrdinal, queryPacket⟩)⟩,
   .ip (.packet4 queryPacket .unicast) [.deliver c.delivery] [],
   .udp (.ipStep (some (.datagram c.datagram))) (.stepped true),
   .udp (.drainUser socket) (.delivery socket (some (.datagram c.receipt))),
   .dns (.message serverRoute wwwQuery 24) none, .dns .drain (some serverResponse),
   .dnsWrite serverResponse (some (serverRoute, c.wire)),
   .udp (.userStep (some (.send c.command))) (.stepped true),
   .udp .drainIp (.ip (some (.send c.outgoing))),
   .ip (.send c.send) [] [⟨peer.addr, packet⟩],
   .network ⟨.step 0 1 [packet], .stepped c.replyOffered⟩,
   .network ⟨.next 0, .pulled (some ⟨1, c.replyOrdinal, packet⟩)⟩]

def Controls (h : History) : Prop :=
  ∃ a b badOrdinal, ∃ (first : Crossing a) (second : Crossing b), AnswerPacket a ∧ AnswerPacket b ∧
    (Exchange a first ++ [Call.ingress [badPacket],
      .network ⟨.next 1, .pulled (some ⟨0, badOrdinal, badPacket⟩)⟩,
      .dns (.malformed serverRoute badFailure) none] ++ Exchange b second).Sublist
        (h.calls.map TimedCall.call) ∧
    (h.calls.flatMap capture).map (fun r => match r with
      | .attempt _ p => Sum.inl p | .query _ _ _ m => Sum.inr m) =
      [.inl queryPacket, .inr wwwQuery, .inl badPacket, .inl queryPacket, .inr wwwQuery]

/-- The evaluator captures before protocol admission. Every finite sequence
of hostile offers is possible, including empty batches, repeats and drops. -/
def AdmitsIngress (executes : History → Prop) : Prop :=
  ∀ offers : List (List Bytes), ∃ h, executes h ∧
    h.calls.filterMap (fun e => match e.call with | .ingress bs => some bs | _ => none) = offers

end EndToEnd
