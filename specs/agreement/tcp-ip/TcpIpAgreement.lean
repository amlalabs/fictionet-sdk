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
