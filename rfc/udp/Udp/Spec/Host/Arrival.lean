import StackBoundary
import Udp.Spec.Host.ReceivePort

namespace Udp.Host

/-! ## What IP hands up: a datagram (RFC 1122 3.4 RECV) -/

/-- A datagram IP hands up: the shared boundary record
`StackBoundary.Received` (the RECV parameters, `StackBoundary.Datagram`, and
what IP knows of the addresses, `StackBoundary.AddressFacts`), over IP's
addresses as octets. It is the record `rfc/ip` hands its transports
(`FictionetSpec.Ip.Host.Received`).

RFC 1122 3.4: "RECV(BufPTR, prot => result, src, dst, SpecDest, TOS, len,
opt) ... SpecDest = specific-destination address of datagram (defined in
Section 3.2.1.3) ... The result parameter dst contains the datagram's
destination address. Since this may be a broadcast or multicast address, the
SpecDest parameter (not shown in RFC-791) MUST be passed. The parameter opt
contains all the IP options received in the datagram; these MUST also be
passed to the transport layer."

* `source`, `destination`: src and dst of the IP header (RFC 768 IP
  Interface: "The UDP module must be able to determine the source and
  destination internet addresses and the protocol field from the internet
  header"). `Arrival.addrs` reads them as the pseudo-header's.
* `specificDestination`: SpecDest, none when the arrival interface has no
  address (`Udp.SpecificDestinationValid`). `interfaceAddresses`: the
  addresses of the physical interface it arrived on, "an IP address assigned
  to the physical interface on which the datagram arrived" (RFC 1122
  3.2.1.3).
* `tos`, `options`: TOS and opt. `bytes`: the UDP datagram, the IP payload
  after any IPv6 extension headers.
* `sourceDirectedBroadcast`, `fromOutside`, `sourceAnycast`: IP's facts
  about the source (`Arrival.sourceFacts`).
* `directedBroadcast`: IP's verdict that the destination is a directed
  broadcast, which needs the masks.
* `link`: how the link frame carrying it was addressed (`linkBroadcast`).
`replyAllowed`, IP's own verdict on RFC 1122 3.2.2, is not read: UDP's rules
state that section themselves (`IcmpErrorForbidden`). -/
abbrev Arrival := StackBoundary.Received Bytes UInt8 (Option Bytes)

/-- IP's facts about the source of a datagram it hands up. -/
def Arrival.sourceFacts (a : Arrival) : SourceFacts :=
  { directedBroadcast := a.sourceDirectedBroadcast, fromOutside := a.fromOutside,
    anycast := a.sourceAnycast }

/-- The datagram came as a link-layer broadcast or multicast (RFC 1122 3.2.2;
RFC 4443 2.4 (e.4), (e.5)). -/
def Arrival.linkBroadcast (a : Arrival) : Bool := a.link != .unicast

/-- The source and destination of one IP header, as the pseudo-header takes
them: two 32-bit IPv4 addresses (RFC 768; RFC 791 3.1) or two 128-bit IPv6
addresses (RFC 8200 3, 8.1). One IP header has one version, so a datagram IP
hands up has one of the two. -/
def ipAddrsOf (src dst : Bytes) : Option IpAddrs :=
  if h : src.length = 4 ∧ dst.length = 4 then some (.v4 src dst h.1 h.2)
  else if h : src.length = 16 ∧ dst.length = 16 then some (.v6 src dst h.1 h.2)
  else none

/-- The source and destination of the datagram's IP header (`ipAddrsOf`). -/
def Arrival.addrs (a : Arrival) : Option IpAddrs := ipAddrsOf a.source a.destination

/-- The receive settings an application can choose.
* `refuseNoChecksum`: RFC 1122 4.1.3.4: "An application MAY optionally be
  able to control whether UDP datagrams without checksums should be
  discarded or passed to the application."
* `tunnelPorts`: the ports enabled to receive a zero IPv6 checksum (RFC 6936
  section 4, item 6).
* `receiveBuffer`: the receive buffer capacity of each receive port, in octets of
  received IP options plus UDP data (`none` for an unbounded buffer). When
  configured to at least the RFC minimum (`minReceiveBuffer`), a single
  arriving datagram whose options plus data exceed that capacity overflows
  even an empty receive buffer (`ReceiveSettings.ExceedsBuffer`, RFC 768
  Introduction, RFC 1122 3.3.2, RFC 8200 5, RFC 8085 5). -/
structure ReceiveSettings where
  refuseNoChecksum : Bool := false
  tunnelPorts : TunnelPorts := noTunnelPorts
  receiveBuffer : ReceivePort → Option Nat := fun _ => none

/-- The wire rules' receive context for an arrival, with `addrs` the source
and destination of its IP header (`Arrival.addrs`). The source is invalid by
the whole of RFC 1122 3.2.1.3 (`InvalidSource`), whichever layer finds it: a
datagram IP already discarded never arrives, so UDP's rule covers what is
left. -/
def Arrival.ctxAt (a : Arrival) (s : ReceiveSettings) (addrs : IpAddrs) : RecvCtx :=
  { addrs,
    sourceInvalid := InvalidSource a.sourceFacts (srcOf addrs),
    refuseNoChecksum := s.refuseNoChecksum,
    tunnelPorts := s.tunnelPorts,
    specificDestination := a.specificDestination,
    interfaceAddresses := a.interfaceAddresses,
    destinationIsBroadcast := a.directedBroadcast }

/-- The wire rules' receive context for an arrival (`Arrival.ctxAt`), from
the addresses of its IP header; none when the two are not of one IP version,
which no IP header has. -/
def Arrival.ctx (a : Arrival) (s : ReceiveSettings) : Option RecvCtx := a.addrs.map (a.ctxAt s)

/-- The source "does not define a single host" ("e.g., a zero address, a
loopback address, a broadcast address, a multicast address, or a Class E
address", RFC 1122 3.2.2; "A packet whose source address does not uniquely
identify a single node -- e.g., the IPv6 Unspecified Address, an IPv6
multicast address, or an address known by the ICMP message originator to be
an IPv6 anycast address", RFC 4443 2.4 (e.6)).

For IPv4, `{ 0, <Host-number> }` (`0.x.y.z`, first octet 0) is also forbidden
as a destination address of any reply/ICMP message:
RFC 1122 3.2.1.3 (b):
"(b)  { 0, <Host-number> }
      Specified host on this network.  It MUST NOT be sent, except as a
      source address as part of an initialization procedure by which the
      host learns its full IP address." -/
def NotSingleHost (f : SourceFacts) (a : Address) : Prop :=
  match a with
  | .v4 .. =>
      a.zero = true ∨ a.octets.head? = some 0 ∨ a.loopback = true ∨
        a.limitedBroadcast = true ∨ f.directedBroadcast = true ∨
        a.multicast = true ∨ a.classE = true
  | .v6 .. => a.zero = true ∨ a.multicast = true ∨ f.anycast = true

/-- An ICMP error must not be sent about this datagram.

RFC 1122 3.2.2: "An ICMP error message MUST NOT be sent as the result of
receiving: * an ICMP error message, or * a datagram destined to an IP
broadcast or IP multicast address, or * a datagram sent as a link-layer
broadcast, or * a non-initial fragment, or * a datagram whose source address
does not define a single host -- e.g., a zero address, a loopback address, a
broadcast address, a multicast address, or a Class E address. NOTE: THESE
RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT ELSEWHERE IN THIS DOCUMENT
FOR SENDING ICMP ERROR MESSAGES."

RFC 4443 2.4: "(e) An ICMPv6 error message MUST NOT be originated as a result of
    receiving the following:

    (e.1) An ICMPv6 error message.

    (e.2) An ICMPv6 redirect message [IPv6-DISC].

    (e.3) A packet destined to an IPv6 multicast address.  (There are
          two exceptions to this rule: (1) the Packet Too Big Message
          (Section 3.2) to allow Path MTU discovery to work for IPv6
          multicast, and (2) the Parameter Problem Message, Code 2
          (Section 3.4) reporting an unrecognized IPv6 option (see
          Section 4.2 of [IPv6]) that has the Option Type highest-
          order two bits set to 10).

    (e.4) A packet sent as a link-layer multicast (the exceptions
          from e.3 apply to this case, too).

    (e.5) A packet sent as a link-layer broadcast (the exceptions
          from e.3 apply to this case, too).

    (e.6) A packet whose source address does not uniquely identify a
          single node -- e.g., the IPv6 Unspecified Address, an IPv6
          multicast address, or an address known by the ICMP message
          originator to be an IPv6 anycast address."

Packet Too Big and Parameter Problem code 2 are the exceptions relevant to
multicast and broadcast. Port Unreachable is excluded from those exceptions. -/
def IcmpErrorForbidden (a : Arrival) (addrs : IpAddrs) : Prop :=
  (dstOf addrs).groupAddress = true ∨ a.directedBroadcast = true ∨
    a.linkBroadcast = true ∨ NotSingleHost a.sourceFacts (srcOf addrs)

/-- A datagram UDP gave a receive port, with its IP options and, if UDP
passes it, its TOS, that the application has not yet taken with a receive
operation (RFC 768 User Interface: "receive operations on the receive ports
that return the data octets and an indication of source port and source
address"). -/
structure Held where
  port : ReceivePort
  datagram : Delivered
  options : Bytes
  tos : Option UInt8

/-- IP's notice about a path a datagram of this host used: its source,
destination, TOS (zero for IPv6) and the PMTU estimate, the shared boundary
record `PathNotice` (`crates/interfaces/datagrams`).

"In general, the IP layer should associate each PMTU value that it has learned
with a specific path.  A path is identified by a source address, a
destination address and an IP type-of-service." (RFC 1191 6.2).
RFC 8201 5.2: "When a Packet Too Big message is received, the node determines
which path the message applies to based on the contents of the Packet Too Big
message.  For example, if the destination address is used as the local
representation of a path, the destination address from the original packet
would be used to determine which path the message applies to." -/
structure PathNotice where
  source : Address
  destination : Address
  tos : Nat
  mtu : Nat
  deriving DecidableEq

/-- The host's state that the rules read: its receive ports, the datagrams
held for them that the application has not yet received (oldest first), the
count of sends handed to IP whose error indication has not been consumed
(RFC 1122 3.4), and the receive ports that hold the permission to send from
the unspecified address while the host acquires its address (`bootstrap`,
RFC 1122 3.2.1.3 (a); given and taken back by the application's calls,
`Event.permitBootstrap` and `Event.endBootstrap`). -/
structure State where
  ports : List ReceivePort
  held : List Held := []
  sent : Nat := 0
  bootstrap : List ReceivePort := []

/-- A receive port of port `port` holds the bootstrap permission: what a send
from that port reads as `SendFacts.bootstrap`. -/
def State.Boots (st : State) (port : Nat) : Bool := st.bootstrap.any (fun p => p.port == port)

/-- The receive port holds a datagram the application has not received. -/
def State.Waiting (st : State) (p : ReceivePort) : Prop := ∃ h ∈ st.held, h.port = p

/-- What UDP does with a datagram IP handed up.
* `deliver port d options tos`: give `d` to the application at `port`, with
  the IP options and, if UDP passes it, the TOS; it is held for the
  application's next receive operation on `port`.
* `lost port d`: `port` takes `d`, and `d` is lost because the port's receive
  buffer overflows.
* `reject e logged zeroLogged`: discard it under a wire rule (`Udp.Outcome`).
* `unclaimed portUnreachable`: no receive port takes it; `portUnreachable`
  when UDP asks IP to send ICMP Port Unreachable (RFC 1122 3.4 SEND_ICMP:
  "The transport layer MUST be able to send certain ICMP messages: Port
  Unreachable or any of the query-type messages"). -/
inductive ArrivalResult where
  | deliver (port : ReceivePort) (d : Delivered) (options : Bytes) (tos : Option UInt8)
  | lost (port : ReceivePort) (d : Delivered)
  | reject (e : RecvError) (logged zeroLogged : Bool)
  | unclaimed (portUnreachable : Bool)

/-- Minimum UDP receive buffer capacity in octets of IP options plus UDP
data so an empty receive buffer never drops a mandatory minimum-size
datagram:
* IPv4: `548 = 576 - 20 - 8` octets.
  RFC 1122 3.3.2: “We designate the largest datagram size that can be
  reassembled by EMTU_R ("Effective MTU to receive"); this is sometimes
  called the "reassembly buffer size".  EMTU_R MUST be greater than or
  equal to 576, SHOULD be either configurable or indefinite, and SHOULD be
  greater than or equal to the MTU of the connected network(s).”
* IPv6: `1452 = 1500 - 40 - 8` octets.
  RFC 8200 5: "A node must be able to accept a fragmented packet that,
  after reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets." -/
def minReceiveBuffer (isV4 : Bool) : Nat := if isV4 then 548 else 1452

/-- An arriving datagram exceeds the configured per-socket receive buffer
capacity (`s.receiveBuffer p = some cap`), with `cap` at least the RFC minimum
for its IP family (`minReceiveBuffer`), so even an empty receive buffer of
`cap` octets overflows on this single datagram.

"The protocol is transaction oriented, and delivery and duplicate protection
are not guaranteed." (RFC 768 Introduction).
RFC 8085 5: "It can also occur at the destination, where receive calls fail
to return all the data that was sent when the application issues them too
infrequently (i.e., such that the receive buffer overflows)."

When `s.receiveBuffer p = none`, this is `False` and a receive buffer
overflows only when it holds an unconsumed datagram (`State.Waiting`).
When `cap < minReceiveBuffer`, this is `False`: a host cannot drop
mandatory minimum-size datagrams into an empty receive buffer by configuring
an undersized buffer. -/
def ReceiveSettings.ExceedsBuffer (s : ReceiveSettings) (p : ReceivePort) (a : Arrival) (d : Delivered) : Prop :=
  match s.receiveBuffer p with
  | none => False
  | some cap =>
      let isV4 := match d.addrs with | .v4 .. => true | .v6 .. => false
      minReceiveBuffer isV4 ≤ cap ∧ cap < a.options.length + d.data.length

/-- Every outcome the RFCs allow for an arrival, given the host's state and
the settings.

* Delivery: the wire rules accept the datagram with meaning `d` (RFC 768;
  RFC 1122 4.1.3.4, 4.1.3.5, 4.1.3.6; RFC 8200 8.1); a receive port takes it
  (RFC 768 Fields); the options are the received ones, "UDP MUST pass any IP
  option that it receives from the IP layer transparently to the application
  layer" (RFC 1122 4.1.3.2); the TOS, when passed, is the received one, "UDP
  MAY pass the received TOS up to the application layer" (RFC 1122 4.1.4).
* Rejection: a discard the wire rules allow. A datagram "received with a
  checksum that is non-zero and invalid, UDP MUST silently discard" (RFC 1122
  4.1.3.4): it gets only a rejection, never an ICMP message.
* Unclaimed: the datagram is acceptable and no receive port takes it; Port
  Unreachable only where RFC 1122 3.2.2 and RFC 4443 2.4 (e) allow an ICMP
  error. A receive port that filters on a remote the application named does
  not take a datagram from another remote (`ReceivePort.FromRemote`, RFC 8085
  5 and 5.1).
* Lost: the datagram is acceptable, a receive port takes it, and that port's
  receive buffer overflows: it still holds a datagram the application has not
  received (`State.Waiting`). RFC 8085 5: "UDP provides no flow-control,
  i.e., the sender at any given time does not know whether the receiver is
  able to handle incoming transmissions. This is another reason why UDP-based
  applications need to be robust in the presence of packet loss. This loss
  can also occur within the sending host, when an application sends data
  faster than the line rate of the outbound network interface. It can also
  occur at the destination, where receive calls fail to return all the data
  that was sent when the application issues them too infrequently (i.e., such
  that the receive buffer overflows)." No RFC gives the size of the receive
  buffer, so a buffer overflows only when it holds data the receive calls
  have not returned; an empty one takes the datagram. The loss within the
  sending host is at the outbound interface, below UDP's SEND to IP.

There is no other outcome, and no other loss. An acceptable datagram that a
receive port with an empty receive buffer takes is delivered to a receive port
that takes it:

RFC 1122 4.1.1: "UDP is almost a null protocol; the only services it provides
over IP are checksumming of data and multiplexing by port number."

RFC 1122 4.1.3.2: "UDP MUST pass any IP option that it receives from the IP
layer transparently to the application layer."

RFC 1122 4.1.3.5: "When a UDP datagram is received, its specific-destination
address MUST be passed up to the application layer."

The delivery that is not guaranteed is that of the IP datagram service UDP
gives applications access to ("delivery and duplicate protection are not
guaranteed", RFC 768 Introduction; "non-guaranteed datagram delivery -- and
gives applications direct access to the datagram service of the IP layer",
RFC 1122 4.1.1): a datagram IP never hands up is no arrival here.

Each is stated in `ctx`, the wire rules' context for the datagram's IP header
(`ArrivalAllowed`). -/
def ArrivalAllowedIn (st : State) (s : ReceiveSettings) (ctx : RecvCtx) (a : Arrival) :
    ArrivalResult → Prop
  | .deliver p d options tos =>
      Receive ctx a.bytes (.accept d) ∧ p ∈ st.ports ∧ p.Receives d ∧
        options = a.options ∧ (tos = none ∨ tos = some a.tos)
  | .lost p d =>
      Receive ctx a.bytes (.accept d) ∧ p ∈ st.ports ∧ p.Receives d ∧
        (st.Waiting p ∨ s.ExceedsBuffer p a d)
  | .reject e logged zeroLogged => Receive ctx a.bytes (.reject e logged zeroLogged)
  | .unclaimed portUnreachable =>
      (∃ d, Receive ctx a.bytes (.accept d) ∧ ∀ p ∈ st.ports, ¬ p.Receives d) ∧
        (portUnreachable = true → ¬ IcmpErrorForbidden a ctx.addrs)

/-- Every outcome the RFCs allow for an arrival (`ArrivalAllowedIn`), in the
context of the datagram's IP header (`Arrival.ctx`). -/
def ArrivalAllowed (st : State) (s : ReceiveSettings) (a : Arrival) (r : ArrivalResult) : Prop :=
  ∃ ctx, a.ctx s = some ctx ∧ ArrivalAllowedIn st s ctx a r

/-- Every outcome allowed for a unicast IP took only for the host's address
acquisition (`rfc/ip`'s `Ipv4AcquiringTakes`): a datagram not destined for
the host, which RFC 2131 4.1 has a server send "to the client's hardware
address and 'yiaddr' address" before the client holds that address. The
arrival rules apply with the receive ports that hold the bootstrap permission
(`State.bootstrap`) as the only ones: it goes to such a port of its port, or
to none, and never asks for a Port Unreachable (RFC 1122 3.2.1.3: "A host
MUST silently discard an incoming datagram that is not destined for the
host"). -/
def AcquiredArrivalAllowed (st : State) (s : ReceiveSettings) (a : Arrival)
    (r : ArrivalResult) : Prop :=
  ArrivalAllowed { st with ports := st.bootstrap } s a r ∧ r ≠ .unclaimed true

/-- The allowed outcomes with the SHOULDs added.
* "If a datagram arrives addressed to a UDP port for which there is no
  pending LISTEN call, UDP SHOULD send an ICMP Port Unreachable message."
  (RFC 1122 4.1.3.1).
* RFC 8200 8.1 and RFC 6936 section 4, items 8 and 9: the zero-checksum
  logging of `Udp.ReceiveRecommended`. -/
def ArrivalRecommended (st : State) (s : ReceiveSettings) (a : Arrival)
    (r : ArrivalResult) : Prop :=
  ∃ ctx, a.ctx s = some ctx ∧ ArrivalAllowedIn st s ctx a r ∧
  match r with
  | .reject e logged zeroLogged =>
      ReceiveRecommended ctx a.bytes (.reject e logged zeroLogged)
  | .unclaimed portUnreachable => ¬ IcmpErrorForbidden a ctx.addrs → portUnreachable = true
  | _ => True

end Udp.Host
