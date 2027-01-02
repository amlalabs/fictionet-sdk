import Udp.Spec.Host.Arrival
import Udp.Spec.Host.Bind
import Udp.Spec.Host.Calls
import Udp.Spec.Host.Icmp

section

/-!
# UDP host behavior, written from the RFC text alone

`UdpProtoSpec` states what one UDP datagram is on the wire, what a receiver
may do with one, and which octets a sender may produce. This file and those in
`Host/` state the rest of what the RFCs require of a host's UDP. Each rule
quotes the RFC sentence it states, copied from the RFC text.

* `Host/Address.lean`, `Host/ReceivePort.lean`: addresses and the port table.
* `Host/Arrival.lean`: what becomes of a datagram from IP, its options, TTL and
  TOS, and when UDP may ask IP for an ICMP Port Unreachable.
* `Host/Icmp.lean`: ICMP errors.
* `Host/Send.lean`: what an application sends, with the source address, the
  options, TTL and TOS.
* `Host/Calls.lean`: the IP/transport interface calls.
* `Host/Bind.lean`: how a receive port is created.
* This file: an index of all these rules, what an application receives, the
  notices of a path's size, and the steps of the host.

The host is described by what crosses its two interfaces: what IP hands up
(an `Arrival`, an `IcmpError`), what an application asks (a `SendRequest`,
a `Query`, a bind), and what UDP gives in return (an `ArrivalResult`, an
`IcmpResult`, a `SendOutcome`, a `Reply`, a `BindOutcome`). For each, an
`...Allowed` relation states every outcome the RFCs allow, and an
`...Recommended` relation adds the SHOULDs.

## MUST and MUST NOT index

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| 768 Fields | Destination Port has a meaning within the context of a destination address: a datagram goes to the receive port of its destination port at its destination address | `ReceivePort.Receives`, `ArrivalAllowed` |
| 768 Fields; 1122 4.1.3.4, 4.1.3.6; 8200 8.1 | A datagram given to an application is one the wire rules accept, with that meaning | `ArrivalAllowed` (`Udp.Receive`) |
| 1122 4.1.3.2 | Pass every received IP option to the application, unchanged | `ArrivalAllowed` (`deliver`) |
| 1122 4.1.3.2; 4.1.4 | The application gives the IP options, TTL and TOS of a send; UDP passes them to IP unchanged | `SendRequest`, `SendAllowed` (`sent`) |
| 1122 4.1.3.3; 6633 5; 4443 2.4 (a), (d) | Pass every ICMP error from IP to the application that sent the reported datagram, whole; silently discard ICMP Source Quench | `IcmpError`, `sourceQuench`, `IcmpAllowed` |
| 6936 4 item 10 | Act on an ICMPv6 message about a zero-checksum datagram only after checking that this node sent it; discard it when the check fails | `IcmpActOk`, `IcmpAllowed` (`Udp.IcmpActAllowed`) |
| 1122 4.1.3.4 | Silently discard a datagram whose checksum is nonzero and invalid: no delivery and no ICMP message | `ArrivalAllowed` (`unclaimed` needs an acceptable datagram) |
| 1122 4.1.3.5 | Pass the specific-destination address up | `ArrivalAllowed` (`Udp.Delivered.specificDestination`, `Udp.SpecificDestinationValid`) |
| 1122 4.1.3.5 | The application can name the source address of a send or leave it unspecified | `SendRequest.source`, `SendAllowed` |
| 1122 4.1.3.6; 3.2.1.3; 4291 2.5.3, 2.7 | Discard a datagram from an invalid source, by UDP or by IP | `addressInvalidAsSource`, `SourceFacts`, `InvalidSource`, `Arrival.ctx` |
| 1122 4.1.3.6; 3.2.1.3 | The source of a sent datagram is one of the host's addresses, not a broadcast or multicast address, except during an initialization procedure | `SourceOk`, `SendAllowed`, `SourceAnswerOk` |
| 1122 4.1.4; 3.4 | The full IP/transport interface: GET_SRCADDR, GET_MAXSIZES, ADVISE_DELIVPROB, RECV_ICMP, with IP's answers | `Query`, `Reply`, `QueryAllowed`, `IcmpAllowed` |
| 1122 4.1.3.5 (summary table) | "Applic layer can specify Local IP addr", "Applic layer specify wild Local IP addr" | `ReceivePort.address`, `BindRequest`, `BindAllowed`, `SendRequest.source` |
| 6056 2.2, 3.5 | A request that names no port gets an ephemeral port that gives unique five-tuples, selected by the host's algorithm, or ERROR | `BindRequest.port`, `BindAllowed`, `BindRefusal.noEphemeralPort`, `ReceivePort.Unique` (`Udp.Ephemeral.SelectsFor`) |
| 6056 5 | "Systems that support numerous applications resulting in large lists of unavailable ports, or that use the IANA Registered Ports without modification, MUST NOT use Algorithm 1." | `BindAllowed` (`Udp.Ephemeral.Facts.Permitted`) |
| 768 User Interface; 1122 4.1.1, 4.1.3.2, 4.1.3.5; 8085 5 | An acceptable datagram that a receive port takes is delivered to one, with its options and specific destination, unless that port's receive buffer overflows: it still holds data the application has not received | `ArrivalAllowed` (`lost` needs `State.Waiting`) |
| 768 User Interface; 1122 4.1.4, 3.4 RECV | Receive operations on the receive ports return the data octets UDP gave them, with what RECV returns | `ReceiveAllowed`, `Step` |
| 768 User Interface; 8085 5 | The receive ports change only by the application creating or closing one | `Step` |
| 1122 3.3.3 | Without local fragmentation, no datagram larger than MMS_S is sent | `SendFacts.mmsS`, `SendAllowed` |
| 1122 3.2.2; 4443 2.4 (e) | No ICMP error for a datagram to a broadcast or multicast address, sent as a link-layer broadcast, or from a source that is not a single host | `IcmpErrorForbidden`, `ArrivalAllowed` (`unclaimed`) |
| 1191 6.2; 8201 5.2; 1122 4.1.3.3 | The packetization layers must be notified about decreases in the PMTU: a Packet Too Big or Fragmentation Needed about a datagram a receive port sent reaches that port as an ICMP error; sends are bounded by IP's MMS_S, which follows the PMTU, and a larger send fails with IP's error indication; GET_MAXSIZES gives IP's MMS_S | `PathTooBig`, `IcmpAllowed`, `too_big_reaches_sender`, `SendFacts.mmsS`, `Step` (`sendError`), `QueryAllowed` |
| 6936 4 item 4 | IPv6 nodes MUST provide a per-datagram method to require a UDP checksum at any time | `SendRequest.requireChecksum`, `sendCtx`, `Udp.MayOmitChecksum` |
| 1122 4.1.4; 1122 3.4; 791 3.3 | The application interface to UDP MUST provide the full services of the IP/transport interface, including `SEND => result` error indications | `SendErrorResult`, `Step` (`sendError`) |

## SHOULD and MAY index

| RFC section | Recommendation or option | Definition stating it |
| --- | --- | --- |
| 1122 4.1.3.1 | SHOULD send ICMP Port Unreachable for a datagram to a port with no receiver | `ArrivalRecommended` |
| 1122 4.1.3.5 | SHOULD communicate the chosen source address to the application | `SendRecommended` |
| 1122 4.1.4 | MAY pass the received TOS up | `ArrivalAllowed` (`deliver`, `tos`) |
| 6633 8 | SHOULD log a discarded Source Quench as a security fault | `IcmpRecommended` |
| 8085 5.1 | A receiver SHOULD NOT bind to port zero | `BindRecommended`, `BindRefusal.portZero` |
| 6056 3.2, 3.3 | The whole range 1024-65535; ports of local services left out; only those registered ports left out; an obfuscating algorithm | `Udp.Ephemeral.Facts.Recommended` |
| 6056 2.2 | check_suitable_port may also refuse a port in use, or one on the host's list | `ReceivePort.InUse` (`Udp.Ephemeral.SuitableCheck`) |
| 8200 8.1; 6936 4 items 8, 9 | Log a discarded IPv6 zero checksum apart from the standard log | `ArrivalRecommended` (`Udp.ReceiveRecommended`) |
| 8085 5.1 | A sender SHOULD NOT use source port zero | `SendRecommended` (`Udp.EncodesRecommended`) |
| 8085 5 | A datagram may be lost at the destination when the receive buffer overflows | `ArrivalAllowed` (`lost`, `State.Waiting`) |
| 8085 5, 5.1 | A receive port may filter on the one remote address and port the application names | `ReceivePort.remote`, `ReceivePort.FromRemote` |
| 1191 3; 8201 4 | Hosts may detect increases in the PMTU | `ProbeResult`, `Step` (`probeDue`) |
## Left out, with the reason

* RFC 1122 4.1.3.1, "UDP well-known ports follow the same rules as TCP
  well-known ports; see Section 4.2.2.1 below." Section 4.2.2.1 states no
  requirement: “DISCUSSION: TCP reserves port numbers in the range 0-255
  for "well-known" ports, used to access services that are standardized
  across the Internet. The remainder of the port space can be freely
  allocated to application processes.” (RFC 1122 4.2.2.1).
* The 3.2.2 cases that cannot reach UDP: "an ICMP error message" (RFC 1122
  3.2.2; UDP receives none as a datagram) and "a non-initial fragment" (RFC
  1122 3.2.2; IP hands UDP reassembled datagrams, RFC 1122 3.2.1.4). ICMP
  rate limits (RFC 1122 3.2.2, RFC 4443 2.4 (f)) are IP's: IP sends the
  message.
* Sentences addressed to applications, not to UDP: "A request/response
  application that uses UDP should use a source address for the response that
  is the same as the specific destination address of the request" (RFC 1122
  4.1.3.5 DISCUSSION). RFC 8085 3.2 (path MTU, which GET_MAXSIZES serves);
  RFC 8085 3.1.7 (ECN, which the received TOS serves); RFC 8085 5.1 on
  source port randomization ("UDP applications should follow the same
  technique").
* The ICMP error that IP finds no UDP datagram in (RFC 4443 2.4 (d): "In
  cases where it is not possible to retrieve the upper-layer protocol type
  from the ICMPv6 message, the ICMPv6 message is silently dropped after any
  IPv6-layer processing"): it never reaches UDP.
-/

namespace Udp.Host

/-! ## Receive operations (RFC 768 User Interface, RFC 1122 4.1.4 and 3.4 RECV) -/

/-- Every outcome the RFCs allow for a receive operation on receive port `p`:
a datagram held for `p`, or nothing when none is held. RFC 768 User Interface:
"receive operations on the receive ports that return the data octets and an
indication of source port and source address". RFC 1122 4.1.4: "The
application interface to UDP MUST provide the full services of the
IP/transport interface described in Section 3.4 of this document." Its
receive is RFC 1122 3.4's "RECV(BufPTR, prot => result, src, dst, SpecDest,
TOS, len, opt)": a held datagram carries its source and destination and
specific destination (`Udp.Delivered`), its options and, when UDP passes it,
its TOS (`Held`). A datagram goes to the application only as the result of a
receive operation. The RFCs fix no order among the held datagrams (RFC 8085
5: "UDP-based applications need to be robust to reordering and delay").
`held'` is what stays held. -/
def ReceiveAllowed (held : List Held) (p : ReceivePort) : Option Held → List Held → Prop
  | some h, held' => ∃ pre post, held = pre ++ h :: post ∧ h.port = p ∧ held' = pre ++ post
  | none, held' => (∀ h ∈ held, h.port ≠ p) ∧ held' = held

/-! ## Path MTU notices from IP (RFC 1191 3, 6.2; RFC 8201 4, 5.2) -/

/-- The effective destination address for PMTU lookup when an IPv6 Routing
header has nonzero Segments Left (RFC 8201 5.2).

RFC 8201 5.2: "If Segments Left is greater than zero, the destination address
is the last address (Address[n]) in the Routing header." -/
def effectiveDestination (f : SendFacts) (dst : Address) : Address :=
  match dst with
  | .v4 _ _ => dst
  | .v6 d hd =>
      if 0 < f.routeSegmentsLeft then
        match f.route.getLast? with
        | some last => .v6 last.val last.property
        | none => .v6 d hd
      else .v6 d hd

/-- What UDP does with IP's notice that a path's estimate may be probed for
a larger one.
"Hosts MAY detect increases in Path MTU" (RFC 1191 3);
"Nodes may detect increases in PMTU" (RFC 8201 4);
RFC 8201 5.4: "A packetization layer (e.g., TCP) must use the PMTU for the
path(s) in use by a connection".
UDP holds no connection and sends no datagram of its own, so it may either
pass the notice to the application (`notified`) or let the probe go
(`declined`). -/
inductive ProbeResult where
  | notified (n : PathNotice)
  | declined

/-! ## The host across events

The host's state that the rules read is its receive ports, what is held for
them, and the count of sends handed to IP whose
error indication has not been consumed (`State`). Only the application changes
the receive ports: creating a receive port adds it (RFC 768 User Interface:
"the creation of new receive ports"), and closing one removes it. RFC 8085 5:
"One application may close a socket or terminate, followed in time by another
application receiving on the same port. This later application may then receive
packets intended for the first application that were delayed in the network." A
closed port holds nothing more, and a datagram can again arrive "addressed to a
UDP port for which there is no pending LISTEN call" (RFC 1122 4.1.3.1). A
delivery adds to what is held for its port; a receive operation takes one held
datagram. Each event's facts from IP and the application (`ReceiveSettings`,
the host's addresses, `TunnelPorts`, `SendFacts`, `HostView`, the host's facts
for selecting ephemeral ports) come with the event. `Message` is the semantic
ICMP type of the errors IP hands up (`IcmpError`). -/

/-- What UDP does when IP answers a SEND with an error indication.

"The application interface to UDP MUST provide the full services of the
IP/transport interface described in Section 3.4 of this document." (RFC 1122
4.1.4).
"SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt
     => result )
where the parameters are defined in RFC-791." (RFC 1122 3.4).
RFC 791 3.3: "result = response OK = datagram sent ok Error = error in
arguments or local network error".

* `passedUp reason`: UDP passes IP's SEND refusal indication up to the
  application. -/
inductive SendErrorResult where
  | passedUp (reason : StackBoundary.SendRefusal)

/-- What became of a call about the bootstrap permission: the receive port
holds it (`permitted`), was not given it (`refused`), or no longer holds it
(`ended`). -/
inductive BootstrapResult where
  | permitted
  | refused
  | ended

/-- What happens at UDP's two interfaces. -/
inductive Event (Message : Type) where
  | arrival (s : ReceiveSettings) (a : Arrival)
  | acquiredArrival (s : ReceiveSettings) (a : Arrival)
  | icmp (hostAddresses : List Address) (sendTunnelPorts : TunnelPorts) (e : IcmpError Message)
  | send (f : SendFacts) (req : SendRequest)
  | query (host : HostView) (q : Query)
  | bind (hostAddresses : List Address) (f : Ephemeral.Facts) (d : Ephemeral.Draw)
      (req : BindRequest) (maxPorts : Option Nat := none)
  | close (p : ReceivePort)
  | receive (p : ReceivePort) (bufCap : Option Nat := none)
  | probeDue (n : PathNotice)
  | sendError (reason : StackBoundary.SendRefusal)
  | permitBootstrap (p : ReceivePort)
  | endBootstrap (p : ReceivePort)

/-- What UDP gives back for an event. -/
inductive Result (Message : Type) where
  | arrival (r : ArrivalResult)
  | icmp (r : IcmpResult Message)
  | send (r : SendOutcome)
  | reply (r : Reply)
  | bind (r : BindOutcome)
  | closed
  | received (r : Option Held)
  | receiveTooSmall (needed : Nat)
  | probe (r : ProbeResult)
  | sendError (r : SendErrorResult)
  | bootstrap (r : BootstrapResult)

/-- The state after an arrival's outcome: a delivered datagram is held for its
receive port. -/
def State.afterArrival (st : State) : ArrivalResult → State
  | .deliver p d o t => { st with held := st.held ++ [⟨p, d, o, t⟩] }
  | _ => st

/-- One step of the host: from state `st`, event `e` gets result `r` and
leaves state `st'`.

RFC 1122 4.1.4: "For example, GET_MAXSIZES() can be used to learn the effective
maximum UDP maximum datagram size for a particular {interface,remote host,TOS}
triplet." Accordingly, `.query host q` gives IP's answer (`QueryAllowed`),
which follows the PMTU, and a send is bounded by IP's MMS_S (`SendFacts.mmsS`).
UDP learns of a decreased PMTU as IP's Packet Too Big or Fragmentation Needed
error about a datagram it sent, which goes up to the sending receive port
(`IcmpAllowed`, `too_big_reaches_sender`), or as IP's error indication for a
SEND larger than the PMTU (`sendError`) (RFC 1191 6.2; RFC 8201 5.2). -/
def Step {Message : Type} (st : State) : Event Message → Result Message → State → Prop
  | .arrival s a, .arrival r, st' => ArrivalAllowed st s a r ∧ st' = st.afterArrival r
  | .acquiredArrival s a, .arrival r, st' =>
      AcquiredArrivalAllowed st s a r ∧ st' = st.afterArrival r
  | .icmp h tp e, .icmp r, st' => IcmpAllowed st.ports h tp e r ∧ st' = st
  | .send f req, .send r, st' =>
      SendAllowed f req r ∧
      st' = match r with
        | .sent _ _ => { st with sent := st.sent + 1 }
        | .refused _ => st
  | .query host q, .reply r, st' => QueryAllowed host q r ∧ st' = st
  | .bind h f d req mp, .bind r, st' => BindAllowed h st.ports f d req mp r ∧
      st' = { st with ports := match r with
        | .bound p => p :: st.ports
        | .refused _ => st.ports }
  | .close p, .closed, st' =>
      st' = { st with ports := st.ports.erase p, held := st.held.filter (fun h => h.port != p),
                      bootstrap := st.bootstrap.filter (fun q => q != p) }
  | .receive p _, .received r, st' =>
      ∃ held', ReceiveAllowed st.held p r held' ∧ st' = { st with held := held' }
  | .receive p (some cap), .receiveTooSmall needed, st' =>
      (∃ h ∈ st.held, h.port = p ∧ needed = h.datagram.data.length + h.options.length ∧
        cap < needed) ∧ st' = st
  | .probeDue n, .probe (.notified n'), st' => n' = n ∧ st' = st
  | .probeDue _, .probe .declined, st' => st' = st
  | .sendError reason, .sendError (.passedUp reason'), st' =>
      0 < st.sent ∧ reason' = reason ∧ st' = { st with sent := st.sent - 1 }
  | .permitBootstrap p, .bootstrap .permitted, st' =>
      p ∈ st.ports ∧ BootstrapBinding st.ports p ∧
        st' = { st with bootstrap := p :: st.bootstrap.filter (fun q => q != p) }
  | .permitBootstrap _, .bootstrap .refused, st' => st' = st
  | .endBootstrap p, .bootstrap .ended, st' =>
      st' = { st with bootstrap := st.bootstrap.filter (fun q => q != p) }
  | _, _, _ => False

/-- The ICMP error reports a decreased PMTU: ICMPv4 Destination Unreachable,
code 4, "fragmentation needed and DF set" (RFC 792; RFC 1191 4), or ICMPv6
Packet Too Big, type 2 (RFC 4443 3.2; RFC 8201 4). -/
def PathTooBig {Message : Type} (e : IcmpError Message) : Prop :=
  if e.isV4 then e.type = 3 ∧ e.control.bytes.getD 1 0 = 4 else e.type = 2

end Udp.Host

end
