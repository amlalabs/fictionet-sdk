import TcpEngineSpec
import TcpEngineSpec.Interfaces
import IpEngineSpec
import UdpIpAgreement
import Machine
/-!
# The IP/transport seam: the agreement between IP and the transports above it

Spec-done check 3 ("interface agreement with the neighboring layers") for
the boundary between the IP engine spec (`IpSpec`) and the transports above
it: the TCP host (`TcpSpec.Host`) and UDP (`UdpSpec`). Unit A1 of the
full-stack plan (`crm/ideas/full-stack-proof-plan-fable-20261119.md`, "TCP
host to IP" and "UDP at the IP boundary"). The seam is the machine
`IpTransport` (crate `engines/ip-transport`, unit X1).

1. **The mismatches** that rule out a pair of total functions between IP
   and TCP (`Mismatch`): a delivery's context must be freed by name, IP
   gives octets where the host takes a decoded segment, and IP answers its
   service questions from its state where the host reads a view. Also:
   IP's path keys include the ECN bits, and TCP's advice has no TOS.
2. **The seam's spec**: one state and one transition relation
   (`Seam.transition`), with two faces as core's pipe has two
   (`Seam.tcpSpec`, `Seam.udpSpec`, each a `Machines.Spec` built with
   `Spec.ofTransitions`), their `Laws` and `Progress`. One handle rule: a
   delivery to TCP is released in the step that takes it; a delivery to UDP
   is held until UDP's verdict, a Port Unreachable request or a release.
   The seam decides nothing an RFC gives to TCP, UDP or IP.
3. **What the seam means** (TCP face first), as invariants of every
   reachable state: every delivery is freed exactly once or held for UDP's
   verdict, by its own message (`released`, `released_tcp`); every segment
   given up is the strict decode of a delivery taken, with IP's addresses
   and the checksum verified (`decoded`); every TCP send given down is the
   encoding of the host's send, one for one, in order (`sent`).
-/
open Aeneas.Std
open Machines

namespace TcpIpAgreement

open IpSpec (Delivery)

/-! ## Octets and TCP's addresses -/

/-- The number whose base-256 digits are the octets, most significant first. -/
def beNat (l : List UInt8) : Nat := l.foldl (fun n b => n * 256 + b.toNat) 0

/-- RFC 9293 section 3.1: an address IP read, as TCP's address of the
datagram's family. IPv4 addresses are 4 octets (RFC 791 3.1), IPv6 16
(RFC 8200 3); any other width is no address. -/
def address (ipv6 : Bool) (bytes : List UInt8) : Option TcpSpec.Address :=
  if ipv6 then
    if bytes.length = 16 then some (.v6 ⟨beNat bytes % 2 ^ 128, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
    else none
  else if bytes.length = 4 then some (.v4 (beNat bytes).toUInt32) else none

/-- A TCP address as the octets IP carries, most significant first. -/
def octets : TcpSpec.Address → List UInt8
  | .v4 a => TcpProtoSpec.beBytes 4 a.toNat
  | .v6 a => TcpProtoSpec.beBytes 16 a.val

/-- RFC 9293 section 3.1: the IP layer under a segment, with the addresses
its pseudo-header uses. -/
def network (ipv6 : Bool) (source destination : List UInt8) : TcpProtoSpec.Network :=
  if ipv6 then .ipv6 (BitVec.ofNat 128 (beNat source)) (BitVec.ofNat 128 (beNat destination))
  else .ipv4 (BitVec.ofNat 32 (beNat source)) (BitVec.ofNat 32 (beNat destination))

/-- The network of a connection's sends: its family is the remote's. -/
def pairNetwork (p : TcpSpec.SocketPair) : TcpProtoSpec.Network :=
  network p.remoteSocket.address.isV6 (octets p.localSocket.address)
    (octets p.remoteSocket.address)

/-- RFC 3168 section 5: the ECN field is the two low bits of the IPv4 TOS
octet and of the IPv6 Traffic Class (RFC 8200 3: Traffic Class is the low
four bits of octet 0 and the high four bits of octet 1). CE is 11. -/
def ce (d : Delivery) : Bool :=
  if d.ipv6 then FictionetSpec.Ip.byteAt d.header 1 / 16 % 4 == 3
  else FictionetSpec.Ip.byteAt d.header 1 % 4 == 3

/-! ## What the seam carries -/

/-- What the seam gives the TCP host: the host's three IP inputs
(`HostStep.receive`, `HostStep.icmp`, `HostStep.pathMtu`; the Rust host's
`IpInput`). -/
inductive Up where
  | segment (i : TcpSpec.Incoming)
  | icmp (pair : TcpSpec.SocketPair) (error : TcpSpec.IcmpError)
  | pathMtu (pair : TcpSpec.SocketPair) (mtu : Nat)

/-- RFC 9293 sections 3.1 and 3.9.2.3: the host's input for a delivered
segment. The specific destination differs from the header's destination
exactly when the datagram went to a broadcast or multicast address (RFC
1122 3.2.1.3, `IpSpec.SpecDest`), which TCP must know to refuse a SYN (RFC
1122 4.2.3.10). IP has already discarded every datagram from a source that
is not a single host (`IpSpec.Addressed4`: `validSource4`). -/
def incoming (d : Delivery) (seg : TcpProtoSpec.Segment) : Option TcpSpec.Incoming := do
  let source ← address d.ipv6 d.source
  let destination ← address d.ipv6 d.destination
  some ⟨source, destination,
    { segment := TcpSpec.Segment.ofProto seg
      broadcastDestination := d.specDest != some d.destination
      ce := ce d }⟩

/-- A delivery to TCP, decoded: the strict decode of its payload over the
pseudo-header of the addresses IP read (RFC 9293 3.1, MUST-2 and MUST-3).
A segment that does not decode, or that is not TCP's, gives nothing. -/
def segmentOf (d : Delivery) : Option TcpSpec.Incoming :=
  if d.protocol = 6 then
    match TcpProtoSpec.decode (network d.ipv6 d.source d.destination) d.payload with
    | .ok seg => incoming d seg
    | .error _ => none
  else none

/-- RFC 9293 section 3.9.2.2 and RFC 1122 4.2.3.9: the type, code and Next-Hop
MTU of an ICMP error for TCP, as received (RFC 792, RFC 1191 4, RFC 4443 3).
Messages that are not errors give nothing. -/
def icmpError : IpSpec.IcmpMessage → Option TcpSpec.IcmpError
  | .v4 (.destinationUnreachable c m _) =>
      some { ipv6 := false, type := 3, code := c.toNat, mtu := m.map BitVec.toNat }
  | .v4 (.sourceQuench c _) => some { ipv6 := false, type := 4, code := c.toNat }
  | .v4 (.redirect c _ _) => some { ipv6 := false, type := 5, code := c.toNat }
  | .v4 (.timeExceeded c _) => some { ipv6 := false, type := 11, code := c.toNat }
  | .v4 (.parameterProblem c _ _) => some { ipv6 := false, type := 12, code := c.toNat }
  | .v6 (.destinationUnreachable c _) => some { ipv6 := true, type := 1, code := c.toNat }
  | .v6 (.packetTooBig m _) => some { ipv6 := true, type := 2, code := 0, mtu := some m.toNat }
  | .v6 (.timeExceeded c _) => some { ipv6 := true, type := 3, code := c.toNat }
  | .v6 (.parameterProblem c _ _) => some { ipv6 := true, type := 4, code := c.toNat }
  | .v6 (.otherError t c _) => some { ipv6 := true, type := t.toNat, code := c.toNat }
  | _ => none

/-- RFC 9293 section 3.9.2.2: the connection an ICMP error is about, read
from the quotation: the quoted datagram is one this host sent, so its
source is the local socket and its destination the remote one; the first
four quoted transport octets are the two ports (RFC 792: "64 bits of
Original Data Datagram"). -/
def quotedPair (e : IpSpec.TransportError) : Option TcpSpec.SocketPair := do
  let v := e.control.ipv6
  let h := e.originalHeader
  let source ← address v (if v then IpSpec.source6 h else IpSpec.source4 h)
  let destination ← address v (if v then IpSpec.destination6 h else IpSpec.destination4 h)
  if e.quoted.length < 4 then none
  else some ⟨⟨source, (TcpProtoSpec.be16At e.quoted 0).toUInt16⟩,
    ⟨destination, (TcpProtoSpec.be16At e.quoted 2).toUInt16⟩⟩

/-- An ICMP error for TCP, as the host's input. -/
def errorOf (e : IpSpec.TransportError) : Option Up :=
  if e.protocol = 6 then
    match quotedPair e, icmpError e.message with
    | some pair, some error => some (.icmp pair error)
    | _, _ => none
  else none

/-- RFC 1191 6.2 and RFC 8201 5.2: a new Path MTU goes to every
packetization layer on the path. The seam knows the connections that sent
on it. -/
def pathFan (pairs : List TcpSpec.SocketPair) (ipv6 : Bool) (source destination : List UInt8)
    (mtu : Nat) : List Up :=
  (pairs.filter (fun p => some p.localSocket.address == address ipv6 source &&
    some p.remoteSocket.address == address ipv6 destination)).map (Up.pathMtu · mtu)

/-- RFC 9293 section 3.9.2 and RFC 1122 3.4 SEND: a connection's segment as
IP's send request, with the per-connection settings (RFC 9293 3.9.1.9 and
RFC 2474 3: the DS field's six high bits; RFC 3168 5: the ECN field). The
payload is the encoded segment. -/
def ipSend (o : TcpSpec.Outgoing) (bytes : List UInt8) : IpSpec.Send where
  ipv6 := o.pair.remoteSocket.address.isV6
  source := octets o.pair.localSocket.address
  destination := octets o.pair.remoteSocket.address
  protocol := 6
  tos := o.diffserv.toNat % 64 * 4 + o.ecn % 4
  hopLimit := some o.ttl.toNat
  dontFragment := o.dontFragment
  options := []
  payload := bytes

/-- A send IP took is the encoding of the host's segment: TCP's codec
(`TcpProtoSpec.Encodes`: strict decode, reserved bits zero, the checksum
over the pair's pseudo-header). -/
def SendOf (o : TcpSpec.Outgoing) (r : IpSpec.Send) : Prop :=
  r = ipSend o r.payload ∧ TcpProtoSpec.Encodes (pairNetwork o.pair) o.segment.toProto r.payload


/-! ## UDP's face -/

/-- UDP's verdict on a datagram it took, beside its other requests: a
Port Unreachable request (`UdpSpec.IpOutput.portUnreachable`) or a release.
The release is the output U1 adds to the UDP engine (A1's decision (U-a));
when it lands, `UdpDown` is `UdpSpec.IpOutput`. -/
inductive UdpDown where
  | out (o : UdpSpec.IpOutput)
  | release

/-- RFC 2131 4.1 and RFC 1122 3.2.1.3: a UDP send from the IPv4 zero
address is a host initializing its address. UDP gives that source only
through `UdpSpec.sendInitialization` (the DHCP client's broadcast); an
ordinary send has a local source. So the seam reads the initialization bit
from the source, as `UdpIpBoundary.sendInitialization` attaches it. -/
def initializingOf (o : UdpSpec.Outgoing) : Bool :=
  o.source.isV4 && UdpIpAgreement.bytesOf o.source == [0, 0, 0, 0]

/-- RFC 1122 3.4 ADVISE_DELIVPROB, as UDP passes it on (RFC 1122 4.1.4). -/
def udpAdvice (a : UdpSpec.Advice) : IpSpec.Message :=
  .advise (!a.localAddress.isV4) a.positive (a.localAddress.octets.map UdpSpec.toU)
    (a.remote.octets.map UdpSpec.toU) a.tos.val

/-- RFC 1122 4.1.3.1 and 3.4: the Port Unreachable request for a held
delivery names the very packet IP delivered (`Transition.portUnreachable4`
and `6` check it against the held context). The link cast is unicast:
`Mismatch.addressed_unicast`. -/
def portUnreachable (d : Delivery) : IpSpec.Message :=
  if d.ipv6 then .portUnreachable6 d.invoking false else .portUnreachable4 d.invoking .unicast

/-- A message that frees delivery `d` in IP: its release, or the Port
Unreachable request for it. -/
def Frees (d : Delivery) (m : IpSpec.Message) : Prop :=
  m = .releaseDelivery d ∨ m = portUnreachable d

/-! ## The seam's spec -/

namespace Seam

/-- The seam's state: what it took and gave on each side, what it holds for
each neighbor, the UDP deliveries waiting on UDP's verdict, oldest first,
and the connections that have sent through it. `freed` is the deliveries
whose freeing message it has queued, in that order (proof state: nothing
reads it). -/
structure State where
  below : List IpSpec.Output
  down : List IpSpec.Message
  tcpUp : List Up
  tcpAbove : List TcpSpec.IpOutput
  udpUp : List UdpSpec.IpInput
  udpAbove : List UdpDown
  tcpUps : List Up
  udpUps : List UdpSpec.IpInput
  downs : List IpSpec.Message
  held : List Delivery
  freed : List Delivery
  pairs : List TcpSpec.SocketPair

def empty : State := ⟨[], [], [], [], [], [], [], [], [], [], [], []⟩

def State.allTcpUp (a : State) : List Up := a.tcpUp ++ a.tcpUps
def State.allDown (a : State) : List IpSpec.Message := a.down ++ a.downs

def deliveryOf : IpSpec.Output → Option Delivery
  | .deliver d => some d
  | _ => none

def segmentUp : Up → Option TcpSpec.Incoming
  | .segment i => some i
  | _ => none

/-- The messages that free a delivery. -/
def freeing : IpSpec.Message → Bool
  | .releaseDelivery _ | .portUnreachable4 _ _ | .portUnreachable6 _ _ => true
  | _ => false

def tcpSendOf : IpSpec.Message → Option IpSpec.Send
  | .send r => if r.protocol = 6 then some r else none
  | _ => none

def outgoingOf : TcpSpec.IpOutput → Option TcpSpec.Outgoing
  | .send o => some o
  | _ => none

/-- A delivery, once the seam has recorded taking it. To UDP (17): passed
up as UDP's datagram (`UdpIpAgreement.datagramOf`) and held for UDP's
verdict; one UDP cannot take (no specific destination, a bad address width,
past 65535 octets) is released. Any other: released at once, and if it is
TCP's and decodes, passed up. TCP answers a segment for no connection with a
reset (RFC 9293 3.10.7.1), never with Port Unreachable, and a segment that
does not decode is discarded (MUST-3), so nothing waits on the host. -/
def deliver (cfg : IpSpec.Config) (a : State) (d : Delivery) : State :=
  if d.protocol = 17 then
    match UdpIpAgreement.datagramOf cfg d with
    | some p => { a with udpUps := a.udpUps ++ [.datagram p], held := a.held ++ [d] }
    | none => { a with downs := a.downs ++ [.releaseDelivery d], freed := a.freed ++ [d] }
  else
    { a with downs := a.downs ++ [.releaseDelivery d], freed := a.freed ++ [d]
             tcpUps := a.tcpUps ++ (segmentOf d).toList.map Up.segment }

/-- A step on one of IP's outputs. ICMP errors go to the quoted protocol
(`errorOf` for TCP, `UdpIpAgreement.errorOf` for UDP, which passes only
errors about a datagram from one of UDP's `addresses`); Path MTU changes to
TCP (UDP has no path input). IP's other outputs (answers to queries the seam
never asks, ICMP for other users, refusals) are no transport's. -/
def fromBelow (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) (a : State) :
    IpSpec.Output → State
  | .deliver d => deliver cfg { a with below := a.below ++ [.deliver d] } d
  | .transportError e =>
    { a with below := a.below ++ [.transportError e]
             tcpUps := a.tcpUps ++ (errorOf e).toList
             udpUps := a.udpUps ++ ((UdpIpAgreement.errorOf addresses e).map .icmp).toList }
  | .pathMtuChanged v src dst tos mtu =>
    { a with below := a.below ++ [.pathMtuChanged v src dst tos mtu]
             tcpUps := a.tcpUps ++ pathFan a.pairs v src dst mtu }
  | o => { a with below := a.below ++ [o] }

/-- A step on one of the TCP host's IP requests. -/
inductive FromTcp (a : State) : TcpSpec.IpOutput → State → Prop
  /-- A segment goes down as IP's send of its encoding. -/
  | send (o : TcpSpec.Outgoing) (bytes : List UInt8)
      (encodes : TcpProtoSpec.Encodes (pairNetwork o.pair) o.segment.toProto bytes) :
      FromTcp a (.send o)
        { a with tcpAbove := a.tcpAbove ++ [.send o]
                 downs := a.downs ++ [.send (ipSend o bytes)]
                 pairs := if o.pair ∈ a.pairs then a.pairs else a.pairs ++ [o.pair] }
  /-- RFC 1122 3.4 ADVISE_DELIVPROB, negative (RFC 1122 4.2.3.5, R1). The
  host's request has no TOS (`Mismatch.advice_misses_route`). -/
  | negativeAdvice (pair : TcpSpec.SocketPair) :
      FromTcp a (.negativeAdvice pair)
        { a with tcpAbove := a.tcpAbove ++ [.negativeAdvice pair]
                 downs := a.downs ++ [.advise pair.remoteSocket.address.isV6 false
                   (octets pair.localSocket.address) (octets pair.remoteSocket.address) 0] }
  /-- No IP message corresponds: IP probes only on `Message.probe` with a size. -/
  | discoverPath (pair : TcpSpec.SocketPair) :
      FromTcp a (.discoverPath pair) { a with tcpAbove := a.tcpAbove ++ [.discoverPath pair] }
  /-- No IP message corresponds: `probeSucceeded` needs the probe's size. -/
  | pathAck (pair : TcpSpec.SocketPair) (ack : TcpSpec.Seq) :
      FromTcp a (.pathAck pair ack) { a with tcpAbove := a.tcpAbove ++ [.pathAck pair ack] }

/-- UDP's verdict: free the oldest held delivery with `m`. UDP gives its
verdicts in the order it took the datagrams. -/
def verdictOn (a : State) (m : Delivery → IpSpec.Message) : State :=
  match a.held with
  | d :: rest => { a with downs := a.downs ++ [m d], freed := a.freed ++ [d], held := rest }
  | [] => a

/-- UDP's datagram as IP's send (`UdpIpAgreement.ipSend`, total: the
Identification UDP may name has no field in IP's send, decision (U-b)). -/
def udpSend (a : State) (o : UdpSpec.Outgoing) : State :=
  { a with downs := a.downs ++ [.send (UdpIpAgreement.ipSend o (initializingOf o))] }

def respond (a : State) : UdpDown → State
  | .out (.send o) => udpSend a o
  | .out (.advise adv) => { a with downs := a.downs ++ [udpAdvice adv] }
  | .out (.portUnreachable _) => verdictOn a portUnreachable
  | .release => verdictOn a .releaseDelivery

/-- A step on one of UDP's requests. -/
def fromUdp (a : State) (w : UdpDown) : State :=
  respond { a with udpAbove := a.udpAbove ++ [w] } w

/-- Every input of the seam: from IP, from the TCP host, from UDP. -/
abbrev Input := IpSpec.Output ⊕ (TcpSpec.IpOutput ⊕ UdpDown)

/-- The seam's transitions, for IP's configuration and UDP's addresses (the
view both are built from); replies stay in its queues. -/
def transition (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) (a : State)
    (input : Input) (out : List Unit) (a' : State) : Prop :=
  out = [] ∧ match input with
    | .inl o => a' = fromBelow cfg addresses a o
    | .inr (.inl w) => FromTcp a w a'
    | .inr (.inr w) => a' = fromUdp a w

/-- The seam has no timers. -/
def tick (a : State) (_ : U64) (did : Bool) (a' : State) : Prop := did = false ∧ a' = a

def natRank : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

def tcpOut : Outlet State Up where
  K := Nat
  rank := natRank
  measure a := a.tcpUps.length
  give a o a' := o = a.tcpUps.head? ∧
    a' = { a with tcpUp := a.tcpUp ++ a.tcpUps.head?.toList, tcpUps := a.tcpUps.drop 1 }
  holds a := a.tcpUps ≠ []
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    cases h : a.tcpUps with
    | nil => simp [h] at e
    | cons y ys => show ((y :: ys).drop 1).length < _; simp
  some_holds := by
    rintro a _ x ⟨e, -⟩ h
    simp [h] at e
  none_same := by
    rintro a _ ⟨e, rfl⟩
    cases h : a.tcpUps with
    | nil => exact ⟨fun hh => hh rfl, by cases a; cases h; simp⟩
    | cons y ys => simp [h] at e

def udpOut : Outlet State UdpSpec.IpInput where
  K := Nat
  rank := natRank
  measure a := a.udpUps.length
  give a o a' := o = a.udpUps.head? ∧
    a' = { a with udpUp := a.udpUp ++ a.udpUps.head?.toList, udpUps := a.udpUps.drop 1 }
  holds a := a.udpUps ≠ []
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    cases h : a.udpUps with
    | nil => simp [h] at e
    | cons y ys => show ((y :: ys).drop 1).length < _; simp
  some_holds := by
    rintro a _ x ⟨e, -⟩ h
    simp [h] at e
  none_same := by
    rintro a _ ⟨e, rfl⟩
    cases h : a.udpUps with
    | nil => exact ⟨fun hh => hh rfl, by cases a; cases h; simp⟩
    | cons y ys => simp [h] at e

def downOut : Outlet State IpSpec.Message where
  K := Nat
  rank := natRank
  measure a := a.downs.length
  give a o a' := o = a.downs.head? ∧
    a' = { a with down := a.down ++ a.downs.head?.toList, downs := a.downs.drop 1 }
  holds a := a.downs ≠ []
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    cases h : a.downs with
    | nil => simp [h] at e
    | cons y ys => show ((y :: ys).drop 1).length < _; simp
  some_holds := by
    rintro a _ x ⟨e, -⟩ h
    simp [h] at e
  none_same := by
    rintro a _ ⟨e, rfl⟩
    cases h : a.downs with
    | nil => exact ⟨fun hh => hh rfl, by cases a; cases h; simp⟩
    | cons y ys => simp [h] at e

/-- Everything the seam gives IP: a TCP or UDP send, a release, a Port
Unreachable request, or advice. -/
def DownKind : IpSpec.Message → Prop
  | .send r => r.protocol = 6 ∨ r.protocol = 17
  | .releaseDelivery _ | .portUnreachable4 _ _ | .portUnreachable6 _ _ | .advise .. => True
  | _ => False

/-- What the seam means, over everything it took and gave or holds to give.
* The handle rule: the deliveries it freed and those it holds for UDP's
  verdict are, as a multiset, exactly the deliveries it took; each freed
  one has its own freeing message, one for one, in order; it holds only
  UDP's.
* TCP: the segments it gave up are, in order, the decodes of the
  deliveries it took; the TCP sends it gave down are, one for one, the
  encodings of the host's sends.
* Every message for IP is one the seam may give. -/
def Inv (a : State) : Prop :=
  (a.freed ++ a.held).Perm (a.below.filterMap deliveryOf) ∧
  List.Forall₂ Frees a.freed (a.allDown.filter freeing) ∧
  (∀ d ∈ a.held, d.protocol = 17) ∧
  a.allTcpUp.filterMap segmentUp = (a.below.filterMap deliveryOf).filterMap segmentOf ∧
  List.Forall₂ SendOf (a.tcpAbove.filterMap outgoingOf) (a.allDown.filterMap tcpSendOf) ∧
  ∀ m ∈ a.allDown, DownKind m

/-! ### Every step keeps the invariant -/

theorem forall₂_append {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    {xs' : List α} {ys' : List β} (h : List.Forall₂ R xs ys) (h' : List.Forall₂ R xs' ys') :
    List.Forall₂ R (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact h'
  | cons r _ ih => exact .cons r ih

theorem filterMap_none_of {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = none) : xs.filterMap f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [h.1, ih h.2]

theorem segmentUp_fan (pairs : List TcpSpec.SocketPair) (v : Bool) (s d : List UInt8) (m : Nat) :
    (pathFan pairs v s d m).filterMap segmentUp = [] := by
  apply filterMap_none_of
  intro x hx
  simp only [pathFan, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

theorem segmentUp_error (e : IpSpec.TransportError) :
    (errorOf e).toList.filterMap segmentUp = [] := by
  unfold errorOf
  split
  · split <;> rfl
  · rfl

theorem frees_freeing {d : Delivery} {m : IpSpec.Message} (h : Frees d m) :
    freeing m = true ∧ tcpSendOf m = none ∧ DownKind m := by
  rcases h with rfl | rfl
  · exact ⟨rfl, rfl, trivial⟩
  · unfold portUnreachable
    split <;> exact ⟨rfl, rfl, trivial⟩

theorem segmentOf_udp {d : Delivery} (h : d.protocol = 17) : segmentOf d = none := by
  simp [segmentOf, h]

/-- One step keeps the invariant when it takes outputs `bs` from IP (whose
deliveries are `ds`), frees `fs` with the messages among `ms` it queues for
IP, holds only what it held or UDP's, gives the host `ts` (the decodes of
`ds`), and queues the host's sends `os` as the TCP sends among `ms`. -/
theorem inv_of {a a' : State} (i : Inv a) {bs : List IpSpec.Output} {ds fs : List Delivery}
    {ms : List IpSpec.Message} {ts : List Up} {os : List TcpSpec.Outgoing}
    (hb : a'.below = a.below ++ bs) (hds : bs.filterMap deliveryOf = ds)
    (hp : (a'.freed ++ a'.held).Perm (a.freed ++ a.held ++ ds))
    (hf : a'.freed = a.freed ++ fs) (ha : a'.allDown = a.allDown ++ ms)
    (hfr : List.Forall₂ Frees fs (ms.filter freeing))
    (hh : ∀ d ∈ a'.held, d ∈ a.held ∨ d.protocol = 17)
    (ht : a'.allTcpUp = a.allTcpUp ++ ts) (hts : ts.filterMap segmentUp = ds.filterMap segmentOf)
    (hs : a'.tcpAbove.filterMap outgoingOf = a.tcpAbove.filterMap outgoingOf ++ os)
    (hos : List.Forall₂ SendOf os (ms.filterMap tcpSendOf))
    (hk : ∀ m ∈ ms, DownKind m) : Inv a' := by
  obtain ⟨perm, frees, held, dec, snd, kinds⟩ := i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb, List.filterMap_append, hds]
    exact hp.trans (perm.append_right ds)
  · rw [hf, ha, List.filter_append]
    exact forall₂_append frees hfr
  · intro d hd
    rcases hh d hd with h | h
    · exact held d h
    · exact h
  · rw [ht, hb, List.filterMap_append, List.filterMap_append, List.filterMap_append, dec, hds, hts]
  · rw [hs, ha, List.filterMap_append]
    exact forall₂_append snd hos
  · rw [ha]
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact kinds m h
    · exact hk m h

/-- An output of IP that is no delivery and gives no transport anything. -/
theorem inv_record {a : State} (o : IpSpec.Output) (h : deliveryOf o = none) (i : Inv a) :
    Inv { a with below := a.below ++ [o] } :=
  inv_of i (bs := [o]) (ds := []) (fs := []) (ms := []) (ts := []) (os := []) rfl
    (by simp [h]) (by simp) (by simp) (by simp [State.allDown]) .nil (fun _ hx => .inl hx)
    (by simp [State.allTcpUp]) rfl (by simp) .nil (by simp)

theorem inv_fromBelow (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {a : State} (o : IpSpec.Output) (i : Inv a) :
    Inv (fromBelow cfg addresses a o) := by
  cases o
  case deliver d =>
    have hds : [IpSpec.Output.deliver d].filterMap deliveryOf = [d] := rfl
    have swap : (a.freed ++ [d] ++ a.held).Perm (a.freed ++ a.held ++ [d]) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    show Inv (deliver cfg { a with below := a.below ++ [IpSpec.Output.deliver d] } d)
    unfold deliver
    split
    · rename_i udp
      have none : ([d] : List Delivery).filterMap segmentOf = [] := by simp [segmentOf_udp udp]
      split
      · refine inv_of i (bs := [.deliver d]) (fs := []) (ms := []) (ts := []) (os := []) rfl hds
          (by simp) (by simp) (by simp [State.allDown]) .nil ?_ (by simp [State.allTcpUp])
          none.symm (by simp) .nil (by simp)
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact .inl hx
        · exact .inr udp
      · exact inv_of i (bs := [.deliver d]) (fs := [d]) (ms := [.releaseDelivery d]) (ts := [])
          (os := []) rfl hds swap rfl (by simp [State.allDown]) (.cons (.inl rfl) .nil)
          (fun _ hx => .inl hx) (by simp [State.allTcpUp]) none.symm (by simp) .nil
          (by simp [DownKind])
    · refine inv_of i (bs := [.deliver d]) (fs := [d]) (ms := [.releaseDelivery d])
        (ts := (segmentOf d).toList.map Up.segment) (os := []) rfl hds swap rfl
        (by simp [State.allDown]) (.cons (.inl rfl) .nil) (fun _ hx => .inl hx)
        (by simp [State.allTcpUp]) ?_ (by simp) .nil (by simp [DownKind])
      cases h : segmentOf d <;> simp [h, segmentUp]
  case transportError e =>
    show Inv { a with below := a.below ++ [IpSpec.Output.transportError e]
                      tcpUps := a.tcpUps ++ (errorOf e).toList
                      udpUps := a.udpUps ++
                        ((UdpIpAgreement.errorOf addresses e).map .icmp).toList }
    exact inv_of i (bs := [.transportError e]) (ds := []) (fs := []) (ms := [])
      (ts := (errorOf e).toList) (os := []) rfl rfl (by simp) (by simp) (by simp [State.allDown])
      .nil (fun _ hx => .inl hx) (by simp [State.allTcpUp]) (segmentUp_error e) (by simp) .nil
      (by simp)
  case pathMtuChanged v src dst tos mtu =>
    show Inv { a with below := a.below ++ [IpSpec.Output.pathMtuChanged v src dst tos mtu]
                      tcpUps := a.tcpUps ++ pathFan a.pairs v src dst mtu }
    exact inv_of i (bs := [.pathMtuChanged v src dst tos mtu]) (ds := []) (fs := []) (ms := [])
      (ts := pathFan a.pairs v src dst mtu) (os := []) rfl rfl (by simp) (by simp)
      (by simp [State.allDown]) .nil (fun _ hx => .inl hx) (by simp [State.allTcpUp])
      (segmentUp_fan _ _ _ _ _) (by simp) .nil (by simp)
  all_goals exact inv_record _ rfl i

theorem inv_fromTcp {a a' : State} {w : TcpSpec.IpOutput} (h : FromTcp a w a') (i : Inv a) :
    Inv a' := by
  cases h with
  | send o bytes encodes =>
    have e : [IpSpec.Message.send (ipSend o bytes)].filterMap tcpSendOf = [ipSend o bytes] := by
      simp [tcpSendOf, ipSend]
    refine inv_of i (bs := []) (ds := []) (fs := []) (ms := [.send (ipSend o bytes)]) (ts := [])
      (os := [o]) (by simp) rfl (by simp) (by simp) (by simp [State.allDown]) .nil
      (fun _ hx => .inl hx) (by simp [State.allTcpUp]) rfl (by simp [outgoingOf]) ?_
      (by simp [DownKind, ipSend])
    rw [e]
    exact .cons ⟨rfl, encodes⟩ .nil
  | negativeAdvice pair =>
    exact inv_of i (bs := []) (ds := []) (fs := []) (ts := []) (os := [])
      (ms := [.advise pair.remoteSocket.address.isV6 false (octets pair.localSocket.address)
        (octets pair.remoteSocket.address) 0])
      (by simp) rfl (by simp) (by simp) (by simp [State.allDown]) .nil (fun _ hx => .inl hx)
      (by simp [State.allTcpUp]) rfl (by simp [outgoingOf]) .nil (by simp [DownKind])
  | discoverPath pair =>
    exact inv_of i (bs := []) (ds := []) (fs := []) (ms := []) (ts := []) (os := [])
      (by simp) rfl (by simp) (by simp) (by simp [State.allDown]) .nil (fun _ hx => .inl hx)
      (by simp [State.allTcpUp]) rfl (by simp [outgoingOf]) .nil (by simp)
  | pathAck pair ack =>
    exact inv_of i (bs := []) (ds := []) (fs := []) (ms := []) (ts := []) (os := [])
      (by simp) rfl (by simp) (by simp) (by simp [State.allDown]) .nil (fun _ hx => .inl hx)
      (by simp [State.allTcpUp]) rfl (by simp [outgoingOf]) .nil (by simp)

theorem udp_send_protocol (o : UdpSpec.Outgoing) (b : Bool) :
    (UdpIpAgreement.ipSend o b).protocol = 17 := rfl

/-- A verdict frees the oldest held delivery with its own message. -/
theorem inv_verdictOn {a : State} (m : Delivery → IpSpec.Message) (fm : ∀ d, Frees d (m d))
    (i : Inv a) : Inv (verdictOn a m) := by
  unfold verdictOn
  cases e : a.held with
  | nil => exact i
  | cons d rest =>
    obtain ⟨f, t, k⟩ := frees_freeing (fm d)
    refine inv_of i (bs := []) (ds := []) (fs := [d]) (ms := [m d]) (ts := []) (os := [])
      (by simp) rfl ?_ rfl (by simp [State.allDown]) ?_ ?_ (by simp [State.allTcpUp]) rfl
      (by simp) ?_ (by simp [k])
    · show (a.freed ++ [d] ++ rest).Perm (a.freed ++ a.held ++ [])
      rw [e]
      simp
    · rw [List.filter_cons_of_pos f]
      exact .cons (fm d) .nil
    · intro x hx
      left
      rw [e]
      exact List.mem_cons_of_mem _ hx
    · rw [List.filterMap_cons_none t]
      exact .nil

theorem inv_respond {a : State} (w : UdpDown) (i : Inv a) : Inv (respond a w) := by
  cases w with
  | release => exact inv_verdictOn IpSpec.Message.releaseDelivery (fun _ => .inl rfl) i
  | out o =>
    cases o with
    | portUnreachable p => exact inv_verdictOn portUnreachable (fun _ => .inr rfl) i
    | advise adv =>
      show Inv { a with downs := a.downs ++ [udpAdvice adv] }
      exact inv_of i (bs := []) (ds := []) (fs := []) (ms := [udpAdvice adv]) (ts := []) (os := [])
        (by simp) rfl (by simp) (by simp) (by simp [State.allDown]) .nil (fun _ hx => .inl hx)
        (by simp [State.allTcpUp]) rfl (by simp) .nil (by simp [udpAdvice, DownKind])
    | send o =>
      let r := UdpIpAgreement.ipSend o (initializingOf o)
      show Inv { a with downs := a.downs ++ [.send r] }
      have p17 : r.protocol = 17 := udp_send_protocol o _
      have t : [IpSpec.Message.send r].filterMap tcpSendOf = [] := by simp [tcpSendOf, p17]
      refine inv_of i (bs := []) (ds := []) (fs := []) (ms := [.send r]) (ts := []) (os := [])
        (by simp) rfl (by simp) (by simp) (by simp [State.allDown]) .nil (fun _ hx => .inl hx)
        (by simp [State.allTcpUp]) rfl (by simp) ?_ (by simp [DownKind, p17])
      rw [t]
      exact .nil

theorem inv_fromUdp {a : State} (w : UdpDown) (i : Inv a) : Inv (fromUdp a w) :=
  inv_respond w (show Inv { a with udpAbove := a.udpAbove ++ [w] } from i)

theorem inv_transition (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {a a' : State} {x : Input} {out : List Unit}
    (h : transition cfg addresses a x out a') (i : Inv a) : Inv a' := by
  obtain ⟨-, h⟩ := h
  cases x with
  | inl o => subst h; exact inv_fromBelow cfg addresses o i
  | inr x =>
    cases x with
    | inl w => exact inv_fromTcp h i
    | inr w => subst h; exact inv_fromUdp w i

theorem takes_inv (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {In : Type} {input : U64 → In → Input}
    {room : State → Prop} {now : U64} {a a' : State} {xs : List In} {did : Bool}
    (h : Spec.Takes (transition cfg addresses) input room tick now a xs did a') (i : Inv a) : Inv a' := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; exact i
  | take _ step _ ih => exact ih (inv_transition cfg addresses step i)

theorem inv_giveTcp {a a' : State} {o : Option Up} (h : tcpOut.give a o a') (i : Inv a) :
    Inv a' := by
  obtain ⟨-, rfl⟩ := h
  obtain ⟨perm, frees, held, dec, snd, kinds⟩ := i
  refine ⟨perm, frees, held, ?_, snd, kinds⟩
  cases e : a.tcpUps <;> simpa [State.allTcpUp, e] using dec

theorem inv_giveUdp {a a' : State} {o : Option UdpSpec.IpInput} (h : udpOut.give a o a')
    (i : Inv a) : Inv a' := by
  obtain ⟨-, rfl⟩ := h
  exact i

theorem inv_giveDown {a a' : State} {o : Option IpSpec.Message} (h : downOut.give a o a')
    (i : Inv a) : Inv a' := by
  obtain ⟨-, rfl⟩ := h
  obtain ⟨perm, frees, held, dec, snd, kinds⟩ := i
  cases e : a.downs <;> exact ⟨perm, by simpa [State.allDown, e] using frees, held, dec,
    by simpa [State.allDown, e] using snd, by simpa [State.allDown, e] using kinds⟩

/-! ### The two faces

Each face is one `Machines.Spec` over the same state and transitions, as
core's pipe gives `First` and `Second`: IP below, and one transport above.
The TCP face takes the host's requests and gives the host's inputs; the UDP
face takes UDP's and gives UDP's. A face takes from below only when its
transport's outlet and IP's are empty, and from above only when IP's is. -/

def tcpTrace (a : State) : Trace IpSpec.Output Up TcpSpec.IpOutput IpSpec.Message :=
  ⟨a.below, a.tcpUp, a.tcpAbove, a.down⟩

def udpTrace (a : State) : Trace IpSpec.Output UdpSpec.IpInput UdpDown IpSpec.Message :=
  ⟨a.below, a.udpUp, a.udpAbove, a.down⟩

/-- UDP's face: what the seam gave UDP and holds for it is, in order, what
`UdpIpAgreement.upOf` makes of the outputs it took from IP. -/
def UdpUp (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) (a : State) : Prop :=
  a.udpUp ++ a.udpUps = a.below.filterMap (UdpIpAgreement.upOf cfg addresses)

/-- The invariant both faces keep. -/
def SpecInv (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) (a : State) : Prop :=
  Inv a ∧ UdpUp cfg addresses a

def tcpSpec (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) :
    Spec State IpSpec.Output Up TcpSpec.IpOutput IpSpec.Message :=
  Spec.ofTransitions (transition cfg addresses) (fun _ => Sum.inl) (fun _ w => .inr (.inl w)) tick
    (· = empty) (SpecInv cfg addresses) (fun a => a.tcpUps = [] ∧ a.downs = [])
    (fun a => a.downs = []) (fun _ => none) (fun _ => False) tcpOut downOut tcpTrace
    (fun _ => True) (fun _ => True) (fun _ => True) (fun tr => ∀ m ∈ tr, DownKind m)

/-- UDP's face. It assumes of IP what A3's `up_fit` needs: every delivery is
one IP gave by its rules (`UdpIpAgreement.IpGives`). -/
def udpSpec (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) :
    Spec State IpSpec.Output UdpSpec.IpInput UdpDown IpSpec.Message :=
  Spec.ofTransitions (transition cfg addresses) (fun _ => Sum.inl) (fun _ w => .inr (.inr w)) tick
    (· = empty) (SpecInv cfg addresses) (fun a => a.udpUps = [] ∧ a.downs = [])
    (fun a => a.downs = []) (fun _ => none) (fun _ => False) udpOut downOut udpTrace
    (fun tr => ∀ o ∈ tr, UdpIpAgreement.IpGives cfg o) (fun _ => True) (fun _ => True)
    (fun tr => ∀ m ∈ tr, DownKind m)

/-- The fields both faces' traces read. -/
def Keeps (a' a : State) : Prop :=
  a'.down = a.down ∧ a'.tcpUp = a.tcpUp ∧ a'.udpUp = a.udpUp

theorem deliver_fields (cfg : IpSpec.Config) (b : State) (d : Delivery) :
    (deliver cfg b d).below = b.below ∧ Keeps (deliver cfg b d) b ∧
    (deliver cfg b d).tcpAbove = b.tcpAbove ∧ (deliver cfg b d).udpAbove = b.udpAbove := by
  unfold deliver
  split
  · split <;> exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem below_trace (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) (a : State) (o : IpSpec.Output) :
    (fromBelow cfg addresses a o).below = a.below ++ [o] ∧ Keeps (fromBelow cfg addresses a o) a ∧
    (fromBelow cfg addresses a o).tcpAbove = a.tcpAbove ∧ (fromBelow cfg addresses a o).udpAbove = a.udpAbove := by
  cases o
  case deliver d => exact deliver_fields cfg { a with below := a.below ++ [.deliver d] } d
  all_goals exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem tcp_trace {a a' : State} {w : TcpSpec.IpOutput} (h : FromTcp a w a') :
    a'.below = a.below ∧ Keeps a' a ∧ a'.tcpAbove = a.tcpAbove ++ [w] ∧
    a'.udpAbove = a.udpAbove := by
  cases h <;> exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem verdictOn_fields (b : State) (m : Delivery → IpSpec.Message) :
    (verdictOn b m).below = b.below ∧ Keeps (verdictOn b m) b ∧
    (verdictOn b m).tcpAbove = b.tcpAbove ∧ (verdictOn b m).udpAbove = b.udpAbove := by
  unfold verdictOn
  cases b.held <;> exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem respond_fields (b : State) (w : UdpDown) :
    (respond b w).below = b.below ∧ Keeps (respond b w) b ∧
    (respond b w).tcpAbove = b.tcpAbove ∧ (respond b w).udpAbove = b.udpAbove := by
  cases w with
  | release => exact verdictOn_fields b _
  | out o =>
    cases o with
    | portUnreachable _ => exact verdictOn_fields b _
    | advise _ => exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    | send o =>
      exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem udp_trace (a : State) (w : UdpDown) :
    (fromUdp a w).below = a.below ∧ Keeps (fromUdp a w) a ∧
    (fromUdp a w).tcpAbove = a.tcpAbove ∧ (fromUdp a w).udpAbove = a.udpAbove ++ [w] :=
  respond_fields { a with udpAbove := a.udpAbove ++ [w] } w

theorem takeBelow_fields (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {room : State → Prop} {now : U64} {a a' : State}
    {xs : List IpSpec.Output} {did : Bool}
    (h : Spec.Takes (transition cfg addresses) (fun _ => Sum.inl) room tick now a xs did a') :
    a'.below = a.below ++ xs ∧ Keeps a' a ∧ a'.tcpAbove = a.tcpAbove ∧
    a'.udpAbove = a.udpAbove := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; exact ⟨by simp, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  | @take a a₁ a' x xs did _ step _ ih =>
    obtain ⟨-, rfl⟩ := step
    obtain ⟨b, ⟨d, tu, uu⟩, ta, ua⟩ := below_trace cfg addresses a x
    obtain ⟨b', ⟨d', tu', uu'⟩, ta', ua'⟩ := ih
    exact ⟨by rw [b', b]; simp, ⟨by rw [d', d], by rw [tu', tu], by rw [uu', uu]⟩,
      by rw [ta', ta], by rw [ua', ua]⟩

theorem takeTcp_fields (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {room : State → Prop} {now : U64} {a a' : State}
    {ws : List TcpSpec.IpOutput} {did : Bool}
    (h : Spec.Takes (transition cfg addresses) (fun _ w => .inr (.inl w)) room tick now a ws did a') :
    a'.below = a.below ∧ Keeps a' a ∧ a'.tcpAbove = a.tcpAbove ++ ws ∧
    a'.udpAbove = a.udpAbove := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; exact ⟨rfl, ⟨rfl, rfl, rfl⟩, by simp, rfl⟩
  | @take a a₁ a' x xs did _ step _ ih =>
    obtain ⟨-, step⟩ := step
    obtain ⟨b, ⟨d, tu, uu⟩, ta, ua⟩ := tcp_trace step
    obtain ⟨b', ⟨d', tu', uu'⟩, ta', ua'⟩ := ih
    exact ⟨by rw [b', b], ⟨by rw [d', d], by rw [tu', tu], by rw [uu', uu]⟩,
      by rw [ta', ta]; simp, by rw [ua', ua]⟩

theorem takeUdp_fields (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {room : State → Prop} {now : U64} {a a' : State}
    {ws : List UdpDown} {did : Bool}
    (h : Spec.Takes (transition cfg addresses) (fun _ w => .inr (.inr w)) room tick now a ws did a') :
    a'.below = a.below ∧ Keeps a' a ∧ a'.tcpAbove = a.tcpAbove ∧
    a'.udpAbove = a.udpAbove ++ ws := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, by simp⟩
  | @take a a₁ a' x xs did _ step _ ih =>
    obtain ⟨-, rfl⟩ := step
    obtain ⟨b, ⟨d, tu, uu⟩, ta, ua⟩ := udp_trace a x
    obtain ⟨b', ⟨d', tu', uu'⟩, ta', ua'⟩ := ih
    exact ⟨by rw [b', b], ⟨by rw [d', d], by rw [tu', tu], by rw [uu', uu]⟩,
      by rw [ta', ta], by rw [ua', ua]; simp⟩

theorem empty_inv : Inv empty :=
  ⟨.nil, .nil, by simp [empty], rfl, .nil, by simp [empty, State.allDown]⟩

/-! ### UDP's face keeps `UdpUp` -/

theorem filterMap_snoc {α β : Type} (f : α → Option β) (l : List α) (x : α) :
    (l ++ [x]).filterMap f = l.filterMap f ++ (f x).toList := by
  cases h : f x <;> simp [h]

theorem datagramOf_other {cfg : IpSpec.Config} {d : Delivery} (h : ¬ d.protocol = 17) :
    UdpIpAgreement.datagramOf cfg d = none := by
  simp [UdpIpAgreement.datagramOf, h]

theorem udpUps_below (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) (a : State)
    (o : IpSpec.Output) :
    (fromBelow cfg addresses a o).udpUps =
      a.udpUps ++ (UdpIpAgreement.upOf cfg addresses o).toList := by
  cases o
  case deliver d =>
    show (deliver cfg { a with below := a.below ++ [IpSpec.Output.deliver d] } d).udpUps = _
    unfold deliver
    split
    · split
      · rename_i p hp
        simp [UdpIpAgreement.upOf, hp]
      · rename_i hp
        simp [UdpIpAgreement.upOf, hp]
    · rename_i h17
      simp [UdpIpAgreement.upOf, datagramOf_other h17]
  case transportError e => rfl
  all_goals exact (List.append_nil _).symm

theorem udpUp_below (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {a : State}
    (o : IpSpec.Output) (h : UdpUp cfg addresses a) :
    UdpUp cfg addresses (fromBelow cfg addresses a o) := by
  obtain ⟨b, ⟨-, -, uu⟩, -, -⟩ := below_trace cfg addresses a o
  unfold UdpUp at *
  rw [b, uu, udpUps_below, ← List.append_assoc, h, filterMap_snoc]

theorem udpUp_fromTcp {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    {w : TcpSpec.IpOutput} (step : FromTcp a w a') (h : UdpUp cfg addresses a) :
    UdpUp cfg addresses a' := by
  cases step <;> exact h

theorem udpUps_respond (b : State) (w : UdpDown) : (respond b w).udpUps = b.udpUps := by
  cases w with
  | release =>
    show (verdictOn b _).udpUps = _
    unfold verdictOn
    cases b.held <;> rfl
  | out o =>
    cases o with
    | portUnreachable _ =>
      show (verdictOn b _).udpUps = _
      unfold verdictOn
      cases b.held <;> rfl
    | advise _ => rfl
    | send _ => rfl

theorem udpUp_fromUdp {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a : State}
    (w : UdpDown) (h : UdpUp cfg addresses a) : UdpUp cfg addresses (fromUdp a w) := by
  obtain ⟨b, ⟨-, -, uu⟩, -, -⟩ := udp_trace a w
  unfold UdpUp at *
  rw [b, uu, show (fromUdp a w).udpUps = a.udpUps from udpUps_respond _ w]
  exact h

theorem udpUp_transition (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {a a' : State}
    {x : Input} {out : List Unit} (h : transition cfg addresses a x out a')
    (u : UdpUp cfg addresses a) : UdpUp cfg addresses a' := by
  obtain ⟨-, h⟩ := h
  cases x with
  | inl o => subst h; exact udpUp_below cfg addresses o u
  | inr x =>
    cases x with
    | inl w => exact udpUp_fromTcp h u
    | inr w => subst h; exact udpUp_fromUdp w u

theorem takes_udpUp (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {In : Type}
    {input : U64 → In → Input} {room : State → Prop} {now : U64} {a a' : State} {xs : List In}
    {did : Bool} (h : Spec.Takes (transition cfg addresses) input room tick now a xs did a')
    (u : UdpUp cfg addresses a) : UdpUp cfg addresses a' := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; exact u
  | take _ step _ ih => exact ih (udpUp_transition cfg addresses step u)

theorem udpUp_giveTcp {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    {o : Option Up} (h : tcpOut.give a o a') (u : UdpUp cfg addresses a) :
    UdpUp cfg addresses a' := by
  obtain ⟨-, rfl⟩ := h
  exact u

theorem udpUp_giveDown {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    {o : Option IpSpec.Message} (h : downOut.give a o a') (u : UdpUp cfg addresses a) :
    UdpUp cfg addresses a' := by
  obtain ⟨-, rfl⟩ := h
  exact u

theorem udpUp_giveUdp {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    {o : Option UdpSpec.IpInput} (h : udpOut.give a o a') (u : UdpUp cfg addresses a) :
    UdpUp cfg addresses a' := by
  obtain ⟨-, rfl⟩ := h
  unfold UdpUp at *
  show a.udpUp ++ a.udpUps.head?.toList ++ a.udpUps.drop 1 = _
  rw [← u]
  cases a.udpUps <;> simp

theorem tcp_laws (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) :
    (tcpSpec cfg addresses).Laws where
  init_trace h := by subst h; rfl
  takeBelow {a _ xs _ a'} h := by
    obtain ⟨b, ⟨d, tu, -⟩, ta, -⟩ := takeBelow_fields cfg addresses h
    show tcpTrace a' = { tcpTrace a with below := (tcpTrace a).below ++ xs }
    unfold tcpTrace
    rw [b, d, tu, ta]
  takeAbove {a _ ws _ a'} h := by
    obtain ⟨b, ⟨d, tu, -⟩, ta, -⟩ := takeTcp_fields cfg addresses h
    show tcpTrace a' = { tcpTrace a with above := (tcpTrace a).above ++ ws }
    unfold tcpTrace
    rw [b, d, tu, ta]
  giveUp := by
    rintro a o a' ⟨rfl, rfl⟩
    rfl
  giveDown := by
    rintro a o a' ⟨rfl, rfl⟩
    rfl
  inv_init h := by subst h; exact ⟨empty_inv, rfl⟩
  inv_takeBelow i h := ⟨takes_inv cfg addresses h i.1, takes_udpUp cfg addresses h i.2⟩
  inv_takeAbove i h := ⟨takes_inv cfg addresses h i.1, takes_udpUp cfg addresses h i.2⟩
  inv_giveUp i h := ⟨inv_giveTcp h i.1, udpUp_giveTcp h i.2⟩
  inv_giveDown i h := ⟨inv_giveDown h i.1, udpUp_giveDown h i.2⟩
  guarantees := by
    rintro a i
    exact ⟨trivial, fun m hm => i.1.2.2.2.2.2 m (List.mem_append_left _ hm)⟩

theorem udp_laws (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) :
    (udpSpec cfg addresses).Laws where
  init_trace h := by subst h; rfl
  takeBelow {a _ xs _ a'} h := by
    obtain ⟨b, ⟨d, -, uu⟩, -, ua⟩ := takeBelow_fields cfg addresses h
    show udpTrace a' = { udpTrace a with below := (udpTrace a).below ++ xs }
    unfold udpTrace
    rw [b, d, uu, ua]
  takeAbove {a _ ws _ a'} h := by
    obtain ⟨b, ⟨d, -, uu⟩, -, ua⟩ := takeUdp_fields cfg addresses h
    show udpTrace a' = { udpTrace a with above := (udpTrace a).above ++ ws }
    unfold udpTrace
    rw [b, d, uu, ua]
  giveUp := by
    rintro a o a' ⟨rfl, rfl⟩
    rfl
  giveDown := by
    rintro a o a' ⟨rfl, rfl⟩
    rfl
  inv_init h := by subst h; exact ⟨empty_inv, rfl⟩
  inv_takeBelow i h := ⟨takes_inv cfg addresses h i.1, takes_udpUp cfg addresses h i.2⟩
  inv_takeAbove i h := ⟨takes_inv cfg addresses h i.1, takes_udpUp cfg addresses h i.2⟩
  inv_giveUp i h := ⟨inv_giveUdp h i.1, udpUp_giveUdp h i.2⟩
  inv_giveDown i h := ⟨inv_giveDown h i.1, udpUp_giveDown h i.2⟩
  guarantees := by
    rintro a i
    exact ⟨trivial, fun m hm => i.1.2.2.2.2.2 m (List.mem_append_left _ hm)⟩

/-- UDP's face meets UDP's assumption (A3's `UdpTakes`, by A3's `up_fit`):
in a state the face's invariant holds, when every output taken from IP is
one IP gave by its rules, each input the seam gave UDP or holds for it is
one UDP takes. -/
theorem udp_up_takes {cfg : IpSpec.Config} {addresses : List UdpSpec.Address}
    {ip : UdpSpec.IpServices} (v : UdpIpAgreement.View cfg addresses ip) {a : State}
    (u : UdpUp cfg addresses a) (gives : ∀ o ∈ a.below, UdpIpAgreement.IpGives cfg o) :
    ∀ i ∈ a.udpUp ++ a.udpUps, UdpIpAgreement.UdpTakes addresses i := by
  intro i hi
  rw [u] at hi
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.mp hi
  exact UdpIpAgreement.up_fit v (gives o ho) e

#print axioms udp_up_takes

/-! ### Progress -/

theorem tcp_progress (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) : (tcpSpec cfg addresses).Progress where
  quietBelow h := by
    obtain ⟨nil, -, rfl⟩ := Spec.Takes.quiet h
    exact ⟨nil, Spec.Same.refl _ _⟩
  quietAbove h := by
    obtain ⟨nil, -, rfl⟩ := Spec.Takes.quiet h
    exact ⟨nil, Spec.Same.refl _ _⟩
  worksBelow _ due _ := due.elim
  worksAbove _ due _ := due.elim
  idleBelow _ h := by
    obtain ⟨d, -⟩ := Spec.Takes.idle h
    cases d
  idleAbove _ h := by
    obtain ⟨d, -⟩ := Spec.Takes.idle h
    cases d
  blocked := by
    intro a _ full
    rcases full with h | h
    · by_cases u : a.tcpUps = []
      · exact Or.inr (Or.inl (fun e => h ⟨u, e⟩))
      · exact Or.inl u
    · exact Or.inr (Or.inl h)
  live _ h := h

theorem udp_progress (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) : (udpSpec cfg addresses).Progress where
  quietBelow h := by
    obtain ⟨nil, -, rfl⟩ := Spec.Takes.quiet h
    exact ⟨nil, Spec.Same.refl _ _⟩
  quietAbove h := by
    obtain ⟨nil, -, rfl⟩ := Spec.Takes.quiet h
    exact ⟨nil, Spec.Same.refl _ _⟩
  worksBelow _ due _ := due.elim
  worksAbove _ due _ := due.elim
  idleBelow _ h := by
    obtain ⟨d, -⟩ := Spec.Takes.idle h
    cases d
  idleAbove _ h := by
    obtain ⟨d, -⟩ := Spec.Takes.idle h
    cases d
  blocked := by
    intro a _ full
    rcases full with h | h
    · by_cases u : a.udpUps = []
      · exact Or.inr (Or.inl (fun e => h ⟨u, e⟩))
      · exact Or.inl u
    · exact Or.inr (Or.inl h)
  live _ h := h

/-! ### What the seam means (TCP face) -/

/-- Every reachable state keeps the invariant. -/
theorem run_inv (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) {a a' : State} (start : (tcpSpec cfg addresses).init a)
    (r : (tcpSpec cfg addresses).Run a a') : Inv a' :=
  ((tcp_laws cfg addresses).run_inv ((tcp_laws cfg addresses).inv_init start) r).1

/-- `released`: each delivery the seam took is freed exactly once or still
held for UDP's verdict (as a multiset, the two together are the deliveries
it took), each freed one by its own release or Port Unreachable message,
one for one and in order; only UDP's are ever held. So a delivery to TCP
is released, once, in the step that took it. -/
theorem released {a : State} (i : Inv a) :
    (a.freed ++ a.held).Perm (a.below.filterMap deliveryOf) ∧
    List.Forall₂ Frees a.freed (a.allDown.filter freeing) ∧
    ∀ d ∈ a.held, d.protocol = 17 :=
  ⟨i.1, i.2.1, i.2.2.1⟩

theorem released_tcp {a : State} (i : Inv a) {d : Delivery}
    (taken : d ∈ a.below.filterMap deliveryOf) (tcp : d.protocol = 6) : d ∈ a.freed := by
  have := i.1.symm.subset taken
  rcases List.mem_append.mp this with h | h
  · exact h
  · have := i.2.2.1 d h
    omega

/-- `decoded`: every segment the seam gives the host is the strict decode
of the payload of a delivery to protocol 6 it took from IP, over the
pseudo-header of the addresses IP read, so its checksum passed (MUST-3),
and the host's addresses are those addresses. -/
theorem decoded {a : State} (i : Inv a) {inc : TcpSpec.Incoming}
    (given : .segment inc ∈ a.allTcpUp) :
    ∃ d ∈ a.below.filterMap deliveryOf, d.protocol = 6 ∧
      ∃ seg, TcpProtoSpec.decode (network d.ipv6 d.source d.destination) d.payload = .ok seg ∧
        TcpProtoSpec.Received (network d.ipv6 d.source d.destination) d.payload (.accept seg) ∧
        address d.ipv6 d.source = some inc.source ∧
        address d.ipv6 d.destination = some inc.destination ∧
        inc.arrival.segment.toProto = seg := by
  have mem : inc ∈ a.allTcpUp.filterMap segmentUp := List.mem_filterMap.mpr ⟨_, given, rfl⟩
  rw [i.2.2.2.1] at mem
  obtain ⟨d, hd, e⟩ := List.mem_filterMap.mp mem
  refine ⟨d, hd, ?_⟩
  unfold segmentOf at e
  split at e
  · rename_i proto
    refine ⟨proto, ?_⟩
    split at e
    · rename_i seg dec
      refine ⟨seg, dec, TcpProtoSpec.decode_received dec, ?_⟩
      unfold incoming at e
      cases hs : address d.ipv6 d.source with
      | none => simp [hs] at e
      | some src =>
        cases hd' : address d.ipv6 d.destination with
        | none => simp [hs, hd'] at e
        | some dst =>
          simp only [hs, hd'] at e
          obtain rfl := Option.some.inj e
          exact ⟨rfl, rfl, TcpSpec.Segment.toProto_ofProto seg⟩
    · cases e
  · cases e

/-- `sent`: the TCP sends the seam gave IP and holds for it are, one for
one and in order, the encodings of the segments the host gave it, with the
host's addresses, settings and protocol 6. -/
theorem sent {a : State} (i : Inv a) :
    List.Forall₂ SendOf (a.tcpAbove.filterMap outgoingOf) (a.allDown.filterMap tcpSendOf) :=
  i.2.2.2.2.1

#print axioms tcp_laws
#print axioms udp_laws
#print axioms tcp_progress
#print axioms udp_progress
#print axioms released_tcp
#print axioms decoded
#print axioms sent

end Seam

/-! ## The mismatches

Each is a fact about the two specs as they stand. Together they are why the
boundary is a machine (the seam) and not a pair of functions. -/

namespace Mismatch

open IpSpec

/-- 1. IP keeps each delivery's context until the transport names it
(`Machine.deliver`, `Machine.delivered`) and frees it only by naming it: a
`releaseDelivery` step needs the very delivery among those held. -/
theorem release_names {cfg : Config} {s s' : Machine} {d : Delivery}
    (h : Transition cfg s (.releaseDelivery d) s') : d ∈ s.delivered := by
  cases h with
  | releaseDelivery => rename_i context; exact List.mem_of_getElem? context

/-- 1. The host's input does not carry the delivery: two deliveries IP
keeps apart (different invoking packets, different reportability) give the
host the same input. -/
theorem input_forgets (d : Delivery) (q : List UInt8) (b : Bool) :
    TcpIpAgreement.segmentOf { d with invoking := q, reportable := b } =
      TcpIpAgreement.segmentOf d := rfl

/-- 1. So no stateless map from the host's input to IP's messages frees the
right delivery: holding only `d`, IP has no step that releases `d'`, for
any `d'` other than `d`, although the host saw the same input for both. -/
theorem stateless_release_fails (cfg : Config) (s s' : Machine) (d d' : Delivery)
    (holding : s.delivered = [d]) (other : d' ≠ d) :
    ¬ Transition cfg s (.releaseDelivery d') s' := by
  intro h
  have := release_names h
  rw [holding, List.mem_singleton] at this
  exact other this

/-- 2. IP gives octets; the host takes a decoded segment, and its input
type has no case for octets that do not decode. An empty TCP payload is
one IP delivers (IP does not read the transport header) and is no segment
under any network: the receive contract accepts no segment for it. -/
theorem octets_not_segment (net : TcpProtoSpec.Network) (seg : TcpProtoSpec.Segment) :
    ¬ TcpProtoSpec.Received net [] (.accept seg) := by
  rintro ⟨short, -⟩
  simp [TcpProtoSpec.fixedHeaderLen] at short

theorem empty_payload_dropped (d : Delivery) (empty : d.payload = []) :
    TcpIpAgreement.segmentOf d = none := by
  unfold TcpIpAgreement.segmentOf
  split
  · rw [empty]
    rfl
  · rfl

/-- 3. IP answers GET_MAXSIZES (RFC 1122 3.4) from its state: the same
question gets different answers before and after IP learns a Path MTU
(RFC 1191). The host reads a view, `TcpSpec.IpServices`, whose answers
depend only on their arguments; only the notices the host takes can carry
what IP learned. -/
theorem sizes_from_state (cfg : Config) (s : Machine) (l r : List UInt8) (t : Nat)
    (none_known : s.pathMtu = []) (large : 100 < cfg.mtu4) :
    maxSizes cfg s l r t false ≠
      maxSizes cfg { s with pathMtu := [⟨false, l, r, t, 100, none, none, none, none⟩] }
        l r t false := by
  simp only [maxSizes, emtuS4, Machine.knownMtu, none_known, Bool.false_eq_true, ↓reduceIte]
  simp only [List.find?_nil, Option.map_none, List.find?_cons, PathMtu.on, routeTos,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Option.map_some]
  intro h
  injection h with _ h
  split at h <;> omega

/-- 4. IP keys its Path MTU estimates (and its routes) on the whole TOS
octet (`PathMtu.on`, `Route.on`, `routeTos`), ECN bits included. RFC 3168 5
takes the two low bits for ECN, and TCP marks only new data ECT (RFC 3168
6.1.5: not pure ACKs or retransmissions), so one connection's sends land on
two paths: an estimate learned for its data is not used for its ACKs. -/
theorem ecn_splits_paths (e : PathMtu) (src dst : List UInt8) :
    (e.on false src dst 0 && e.on false src dst 2) = false := by
  unfold PathMtu.on routeTos
  by_cases h : e.tos = 0 <;> simp [h]

/-- 5. RFC 1122 3.4 ADVISE_DELIVPROB names the TOS; the host's
`IpOutput.negativeAdvice` carries only the pair, so the seam has none to
give. For a connection whose sends carry a nonzero TOS, IP finds no route
for the advice and does nothing (`Transition.adviseDirect`). -/
theorem advice_misses_route (s : Machine) (r g : List UInt8)
    (routes : s.routes = [{ ipv6 := false, destination := r, tos := 4, gateway := g }]) :
    s.route false r 0 = none := by
  simp [Machine.route, routes, Route.on, routeTos]

/-- Not a mismatch: `Transition.portUnreachable4` takes a link cast that
`IpDelivery` does not carry, but its only use is `Addressed4`, whose link
clause binds only a link broadcast. A packet IP delivered passed it with its
real cast, so it passes as unicast; the report is gated by the delivery's
`reportable`, which IP computed from the real cast (`mayReport4`). -/
theorem addressed_unicast {cfg : Config} {p : List UInt8} {b : LinkCast}
    (h : Addressed4 cfg p b) : Addressed4 cfg p .unicast :=
  ⟨h.1, h.2.1, fun e => nomatch e⟩

#print axioms release_names
#print axioms addressed_unicast
#print axioms stateless_release_fails
#print axioms octets_not_segment
#print axioms empty_payload_dropped
#print axioms sizes_from_state
#print axioms ecn_splits_paths
#print axioms advice_misses_route

end Mismatch

/-! ## Refusals and the host's view of IP -/

namespace View

open IpSpec

/-- `never_refused` does not hold as the specs stand. With IPv4 Path MTU
Discovery on, IP sends nothing larger than 576 octets without the receiver's
permission (`Sendable4`, RFC 1191 3.1: "a host must not send datagrams larger
than 576 octets unless it has permission from the receiver. For TCP
connections, this means that a host must not send datagrams larger than 40
octets plus the Maximum Segment Size (MSS) sent by its peer"). That permission
is `Send.receiverLimit`. The host's `Outgoing` carries no peer MSS, so the
seam has none to give, and TCP sets Don't Fragment on every send. So every
IPv4 segment over 556 octets is refused, whatever the peer's MSS: IP's only
step on it is `Transition.refuse`. -/
theorem tcp_send_refused {cfg : Config} {s s' : Machine} {o : TcpSpec.Outgoing}
    {bytes : List UInt8} (v4 : o.pair.remoteSocket.address.isV6 = false)
    (df : o.dontFragment = true) (discover : cfg.discover4 = true) (large : 556 < bytes.length) :
    Transition cfg s (.send (ipSend o bytes)) (s.emit (.refused (ipSend o bytes))) ∧
    (Transition cfg s (.send (ipSend o bytes)) s' → s' = s.emit (.refused (ipSend o bytes))) := by
  have no4 : ∀ m, ¬ Sendable4 cfg m (ipSend o bytes) := by
    intro m ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, disc, -⟩ := ok
    have := disc discover
    have e : (ipSend o bytes).receiverLimit = none := rfl
    have eo : (ipSend o bytes).options = [] := rfl
    have ep : (ipSend o bytes).payload = bytes := rfl
    rw [e, eo, ep] at this
    simp at this
    omega
  have no6 : ∀ m, ¬ Sendable6 cfg m (ipSend o bytes) := by
    intro m ok
    have := ok.1
    simp [ipSend, v4] at this
  have nf4 : ¬ Fragmentable4 cfg s (ipSend o bytes) := fun h => by
    have := h.2.1
    simp [ipSend, df] at this
  have nf6 : ¬ Fragmentable6 cfg s (ipSend o bytes) := fun h => by
    have := h.1
    simp [ipSend, v4] at this
  refine ⟨.refuse s _ ⟨no4 s, no6 s⟩ nf4 nf6, fun h => ?_⟩
  cases h with
  | send4 => exact absurd ‹Sendable4 _ _ _› (no4 s)
  | send6 => exact absurd ‹Sendable6 _ _ _› (no6 s)
  | sendFragments4 =>
    have := ‹(ipSend o bytes).dontFragment = false›
    simp [ipSend, df] at this
  | sendFragments6 =>
    have := ‹(ipSend o bytes).ipv6 = true›
    simp [ipSend, v4] at this
  | refuse => rfl

/-- `view_agrees`, for the answers IP gives from its configuration alone.
RFC 1122 3.4 GET_SRCADDR: in every state IP may answer `sourceFor` with
exactly the addresses `SourceChoice` allows, and nothing else, so a view
that gives one of them agrees in every reachable state. RFC 1122 3.4
GET_MAXSIZES: the receive size (MMS_R) is the same in every state. The send
size (MMS_S) is not (`Mismatch.sizes_from_state`): the view agrees there
only together with the Path MTU notices the host has taken. -/
theorem view_agrees_static (cfg : Config) :
    (∀ (s : Machine) r t v o, SourceChoice cfg v o →
      Transition cfg s (.sourceFor r t v) (s.emit (.source o))) ∧
    (∀ {s s' : Machine} {r t v}, Transition cfg s (.sourceFor r t v) s' →
      ∃ o, SourceChoice cfg v o ∧ s' = s.emit (.source o)) ∧
    (∀ (s s' : Machine) l r t v, ∃ m,
      (∃ x, maxSizes cfg s l r t v = .sizes m x) ∧ (∃ x, maxSizes cfg s' l r t v = .sizes m x)) := by
  refine ⟨fun s r t v o ok => .sourceFor s r t v o ok, fun h => ?_, fun s s' l r t v => ?_⟩
  · cases h with
    | sourceFor _ _ _ o ok => exact ⟨o, ok, rfl⟩
  · unfold maxSizes
    split
    · exact ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem octets_length4 (a : TcpSpec.Address) (h : a.isV6 = false) : (octets a).length = 4 := by
  cases a <;> simp_all [octets, TcpProtoSpec.beBytes, TcpSpec.Address.isV6]

/-- `never_refused`, with the refusals that remain as hypotheses. Every
clause of `Sendable4` the seam's request meets by its making (protocol 6, a
TOS within the octet, no IP options, address widths) is proved; what is
left is what IP may refuse a TCP send for (RFC 1122 3.4, "SEND ... may
return an error"): a source IP does not own (3.2.1.3), a destination that
is this network or loopback, a TTL of zero (3.2.1.7), a datagram larger
than IP's current EMTU_S for the path (3.3.3; DF is set, RFC 1191 6.4),
under discovery one larger than the receiver allows (RFC 1191 3.1:
`receiverLimit`, which the seam can give only once the host's `Outgoing`
carries it, `tcp_send_refused`), and no route. Given these, the send is
`Sendable4`, so IP's `refuse` rule, which needs `¬ Sendable4`, cannot
apply. -/
theorem never_refused {cfg : Config} (valid : cfg.Valid) {s : Machine} {o : TcpSpec.Outgoing}
    {bytes : List UInt8} (lv4 : o.pair.localSocket.address.isV6 = false)
    (rv4 : o.pair.remoteSocket.address.isV6 = false)
    (own : cfg.local4 (octets o.pair.localSocket.address) = true)
    (destination : thisNetwork4 (octets o.pair.remoteSocket.address) = false ∧
      loopback4 (octets o.pair.remoteSocket.address) = false)
    (ttl : 0 < o.ttl.toNat)
    (size : 20 + bytes.length ≤
      min (emtuS4 cfg s (octets o.pair.localSocket.address) (octets o.pair.remoteSocket.address)
        (ipSend o bytes).tos) 65535)
    (assured : cfg.discover4 = true → 20 + bytes.length ≤ (ipSend o bytes).receiverLimit.getD 576)
    (routable : Routable cfg s false (octets o.pair.localSocket.address)
      (octets o.pair.remoteSocket.address) (ipSend o bytes).tos) :
    Sendable4 cfg s (ipSend o bytes) := by
  have e_opt : (ipSend o bytes).options = [] := rfl
  have e_v6 : (ipSend o bytes).ipv6 = o.pair.remoteSocket.address.isV6 := rfl
  have e_src : (ipSend o bytes).source = octets o.pair.localSocket.address := rfl
  have e_dst : (ipSend o bytes).destination = octets o.pair.remoteSocket.address := rfl
  have e_proto : (ipSend o bytes).protocol = 6 := rfl
  have e_hop : (ipSend o bytes).hopLimit = some o.ttl.toNat := rfl
  have e_pay : (ipSend o bytes).payload = bytes := rfl
  have empty : wireOptions4 s (ipSend o bytes) = [] := by
    simp [wireOptions4, originOptions4, paddedOptions4, e_opt, stampArea]
  have opts : SendOptions4 s (ipSend o bytes) := by
    refine ⟨by rw [empty, e_opt]; rfl, ?_, ?_⟩
    · intro e
      rw [empty]
      simp [FictionetSpec.Ip.Ipv4OptionsError, FictionetSpec.Ip.frameIpv4Options]
    · intro x member
      simp [empty, FictionetSpec.Ip.frameIpv4Options] at member
  have tos : (ipSend o bytes).tos ≤ 255 := by
    show o.diffserv.toNat % 64 * 4 + o.ecn % 4 ≤ 255
    omega
  have hop : ∀ v, (ipSend o bytes).hopLimit = some v → 0 < v ∧ v ≤ 255 := by
    intro v hv
    rw [e_hop, Option.some.injEq] at hv
    subst hv
    exact ⟨ttl, by have := o.ttl.toNat_lt; omega⟩
  refine ⟨e_v6.trans rv4, by rw [e_src]; exact octets_length4 _ lv4,
    by rw [e_dst]; exact octets_length4 _ rv4, by rw [e_src, own]; rfl,
    by rw [e_src]; exact UdpIpAgreement.validSource4_own valid own,
    fun h => absurd (e_proto.symm.trans h) (by decide), by rw [e_dst]; exact destination.1,
    by rw [e_dst]; exact destination.2, hop, tos, by rw [e_proto]; decide,
    by rw [e_opt]; decide, opts, fun h => by rw [e_opt] at h; simp [optionList] at h,
    by rw [e_opt]; simp [optionList], ?_, ?_, routable⟩
  · rw [e_opt, e_pay, e_src, e_dst]
    simpa using size
  · intro d
    rw [e_opt, e_pay]
    simpa using assured d

#print axioms tcp_send_refused
#print axioms view_agrees_static
#print axioms never_refused

end View

end TcpIpAgreement
