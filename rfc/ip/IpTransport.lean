import IpHostRules
import IpPmtu
import StackBoundary

/-!
# What IP hands its transports: RECV (RFC 791 3.3, RFC 1122 3.4)

RFC 791 3.3 and RFC 1122 3.4 describe the interface between IP and the
transport layer as procedure calls. This file states the receive call:
which received datagrams IP hands up, to which protocol, and with which
parameters.

RFC 1122 3.4:
```
      *    Receive Datagram

                RECV(BufPTR, prot
                     => result, src, dst, SpecDest, TOS, len, opt)

           All the parameters are defined in RFC-791, except for:

                SpecDest = specific-destination address of datagram
                            (defined in Section 3.2.1.3)

           The result parameter dst contains the datagram's destination
           address.  Since this may be a broadcast or multicast address,
           the SpecDest parameter (not shown in RFC-791) MUST be passed.
           The parameter opt contains all the IP options received in the
           datagram; these MUST also be passed to the transport layer.
```

RFC 791 3.3:
```
  When a datagram arrives at the internet protocol module from the local
  network, either there is a pending RECV call from the user addressed
  or there is not.  In the first case, the pending call is satisfied by
  passing the information from the datagram to the user.  In the second
  case, the user addressed is notified of a pending datagram.  If the
  user addressed does not exist, an ICMP error message is returned to
  the sender, and the data is discarded.
```

What crosses is the shared boundary records `StackBoundary.Datagram` and
`StackBoundary.AddressFacts`, over IP's octet addresses (`Received`). Its fields are the RECV parameters and
the facts about the datagram's addresses that need the host's masks, the
arrival interface or the host's anycast list, which only IP has (RFC 1122
3.2.1.3; RFC 4443 2.4 (e)).

| RFC section | Rule | Definition |
| --- | --- | --- |
| 791 3.3; 1122 3.4 | A datagram the host accepts is passed to the user its protocol field names, with src, dst, TOS, len and opt | `Recv4`, `Recv6` (`transport`) |
| 1122 3.4, 3.2.1.3 | SpecDest MUST be passed | `received4`, `received6`, `SpecDest` |
| 1122 3.4, 3.2.1.8 | The received options MUST be passed to the transport | `passedOptions4`, `extensionHeaders6` |
| 1122 3.2.1.6 | The received TOS SHOULD be passed up | `received4`, `received6` (`tos`) |
| 791 3.3 | A datagram for a protocol the host does not have is not passed to any user | `Recv4`, `Recv6` (`none`) |

The Timestamp option is left as received: "Implementation of originating
and processing the Timestamp option is OPTIONAL" (RFC 1122 3.2.1.8 (e)), and
these rules are those of a host that does not process it. A host that does
adds a timestamp before passing the option up (`Ipv4DestinationOptions`).

Fragments are not handed up: the IP layer hands UDP reassembled datagrams
(RFC 1122 3.3.2: "The IP layer MUST implement reassembly of IP
datagrams"). `Recv4` is stated on a whole datagram, one that arrived whole or
the result of reassembly (`reassembled4`); `Recv6` likewise on a packet with no
Fragment header.
-/

namespace FictionetSpec.Ip.Host

open FictionetSpec.Ip (byteAt slice v4Ihl v4Tos v4Protocol v4MF v4FragmentOffset RawOption
  frameIpv4Options)

/-! ## The record IP hands up -/

/- RFC text (verbatim):
RFC 1122 3.4:
  RECV(BufPTR, prot
       => result, src, dst, SpecDest, TOS, len, opt)
-/
/-- What IP hands a transport with a received datagram: the shared boundary
record `StackBoundary.Received`, the RECV parameters (`StackBoundary.Datagram`)
and what IP knows of the addresses from the host's masks and the arrival
interface (`StackBoundary.AddressFacts`), over IP's addresses as octets. The specific
destination is optional: "a host with no address yet (one still learning it)
has none to give" (`SpecDest`). -/
abbrev Received := StackBoundary.Received (List UInt8) UInt8 (Option (List UInt8))

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Receive ICMP Message

            RECV_ICMP(BufPTR ) -> result, src, dst, len, opt

            (Parameters defined in RFC-791).

       The IP layer MUST pass certain ICMP messages up to the
       appropriate transport-layer routine.  This function could be
       considered to be a special case of the RECV() call, of
       course; we describe it separately for clarity.

       For an ICMP error message, the data that is passed up MUST
       include the original Internet header plus all the octets of
       the original message that are included in the ICMP message.
       This data will be used by the transport layer to locate the
       connection state information, if any.
-/
/-- What IP hands a transport with an ICMP error: the shared boundary record,
carrying the ICMP message's envelope, the protocol of the quoted datagram, the
quoted original header, every quoted octet after it, and the message as ICMP
reads it. -/
abbrev Error := StackBoundary.TransportError IcmpMessage

/-- What IP passes up toward its transports: the shared boundary record
`StackBoundary.Upward`, the demux's. A received datagram goes to the transport
its protocol field names with record `d` (`transport`); an ICMP error goes to
the transport of the protocol named in its quoted original header with record
`e` (`error`), RECV_ICMP below; or nothing goes up (`none`). -/
abbrev Upward := StackBoundary.Upward Received Error

/-- Every octet string of length `n`. -/
def octetLists : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 => ((List.range 256).map UInt8.ofNat).flatMap fun x => (octetLists n).map (x :: ·)

theorem mem_octetLists : ∀ (n : Nat) (a : List UInt8), a.length = n → a ∈ octetLists n
  | 0, a, h => by simp [List.length_eq_zero_iff.mp h, octetLists]
  | n + 1, x :: rest, h => by
    simp only [octetLists, List.mem_flatMap, List.mem_map]
    exact ⟨x, ⟨x.toNat, List.mem_range.mpr x.toNat_lt, UInt8.ofNat_toNat⟩,
      rest, mem_octetLists n rest (by simpa using h), rfl⟩

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  For most purposes, a datagram addressed to a broadcast or
  multicast destination is processed as if it had been
  addressed to one of the host's IP addresses; we use the term
  "specific-destination address" for the equivalent local IP
  address of the host.  The specific-destination address is
  defined to be the destination address in the IP header
  unless the header contains a broadcast or multicast address,
  in which case the specific-destination is an IP address
  assigned to the physical interface on which the datagram
  arrived.
-/
/-- The addresses "assigned to the physical interface on which the datagram
arrived" (RFC 1122 3.2.1.3): each of the host's own addresses of the family,
and no other. The host has one interface (`HostConfig.local4`). -/
def InterfaceAddresses (cfg : HostConfig) (ipv6 : Bool) (l : List (List UInt8)) : Prop :=
  ∀ a, a ∈ l ↔ (if ipv6 then cfg.own6 a else cfg.local4 a) = true

/-! ## IPv4 -/

/- RFC text (verbatim):
RFC 791 3.2:
  The fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).
-/
/-- An unfragmented datagram: "an unfragmented datagram has all zero
fragmentation information (MF = 0, fragment offset = 0)" (RFC 791 3.2). -/
def Whole4 (p : List UInt8) : Prop := v4MF p = false ∧ v4FragmentOffset p = 0

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  All IP options (except NOP or END-OF-LIST) received in
  datagrams MUST be passed to the transport layer (or to ICMP
  processing when the datagram is an ICMP message).  The IP
  and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.

RFC 1122 3.2.1.8:
  (e)  Timestamp Option

       Implementation of originating and processing the
       Timestamp option is OPTIONAL.  If it is implemented,
       the following rules apply:
-/
/-- A whole datagram the host accepts for local delivery: well formed
(`WellFormed4`), addressed to the host from a valid source (`Addressed4`), and
with sound options and no incomplete source route (`Clean4 p timestamps`).
`timestamps` reflects whether this host implements processing of the optional
IPv4 Timestamp option (RFC 1122 3.2.1.8 (e)); when `false`, Timestamp
overflow/room checks are ignored per RFC 1122 3.2.1.8. These are the premises
under which the protocol spec's `Ipv4HostDelivery` allows delivery
(`hostDelivery4_accept`). -/
def Accepted4 (cfg : HostConfig) (p : List UInt8) (link : LinkCast)
    (timestamps : Bool := true) : Prop :=
  WellFormed4 p ∧ Whole4 p ∧ Addressed4 cfg p link ∧ Clean4 p timestamps

/-- A framed option's octets as received: the type octet, then for a
type-length-value option the length octet and the data (RFC 791 3.1: "Case 2:
An option-type octet, an option-length octet, and the actual option-data
octets"). -/
def rawOctets : RawOption → List UInt8
  | .single t => [UInt8.ofNat t]
  | .tlv t len data => UInt8.ofNat t :: UInt8.ofNat len :: data

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  All IP options (except NOP or END-OF-LIST) received in
  datagrams MUST be passed to the transport layer (or to ICMP
  processing when the datagram is an ICMP message).  The IP
  and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.

RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).
-/
/-- The options IP passes to the transport: every received option except No
Operation (1) and End of Option List (0), in order, each as received. -/
def passedOptions4 (p : List UInt8) : List UInt8 :=
  ((frameIpv4Options 20 ((header4 p).drop 20)).items.filter
    (fun i => match i.2 with
      | .single _ => false
      | .tlv .. => true)).flatMap (fun i => rawOctets i.2)

/- RFC text (verbatim):
RFC 1122 3.2.1.6:
  The IP layer MUST provide a means for the transport layer to
  set the TOS field of every datagram that is sent; the
  default is all zero bits.  The IP layer SHOULD pass received
  TOS values up to the transport layer.
-/
/-- The record IP hands up for an accepted IPv4 datagram `p` that arrived with
link classification `link`, given its specific destination `spec` and the
interface's addresses `interfaces`. Every other field is fixed by the
datagram:
* `source`, `destination`: the header's (RFC 791 3.1, RECV src, dst);
* `bytes`: the data, from the end of the header up to Total Length (RECV
  BufPTR, len; `payload4`);
* `options`: `passedOptions4` (RECV opt, RFC 1122 3.2.1.8);
* `tos`: the received Type of Service (RFC 1122 3.2.1.6);
* `replyAllowed`: an ICMP error may be sent about it (`mayReport4`, RFC 1122
  3.2.2);
* `directedBroadcast`: the destination is a broadcast address of a connected
  network or the 0 form of the limited broadcast (`HostConfig.broadcast4`,
  `zero4`; RFC 1122 3.2.1.3 (d)-(f), 3.3.6), which needs the masks;
* `link`: how the frame was addressed (RFC 1122 3.2.2, 3.3.6);
* `sourceDirectedBroadcast`: the source is such a broadcast address;
* `fromOutside`: it arrived from the network;
* `sourceAnycast`: IPv4 has no anycast addresses. -/
def received4 (cfg : HostConfig) (p : List UInt8) (link : LinkCast) (spec : Option (List UInt8))
    (interfaces : List (List UInt8)) : Received where
  source := source4 p
  destination := destination4 p
  specificDestination := spec
  bytes := payload4 p
  options := passedOptions4 p
  tos := UInt8.ofNat (v4Tos p)
  replyAllowed := mayReport4 cfg p link
  directedBroadcast := cfg.broadcast4 (destination4 p) || zero4 (destination4 p)
  interfaceAddresses := interfaces
  link := link
  sourceDirectedBroadcast := cfg.broadcast4 (source4 p)
  fromOutside := true
  sourceAnycast := false


/- RFC text (verbatim):
RFC 791 3.3:
  When a datagram arrives at the internet protocol module from the local
  network, either there is a pending RECV call from the user addressed
  or there is not.  In the first case, the pending call is satisfied by
  passing the information from the datagram to the user.  In the second
  case, the user addressed is notified of a pending datagram.  If the
  user addressed does not exist, an ICMP error message is returned to
  the sender, and the data is discarded.

RFC 1122 3.4:
  The result parameter dst contains the datagram's destination
  address.  Since this may be a broadcast or multicast address,
  the SpecDest parameter (not shown in RFC-791) MUST be passed.
  The parameter opt contains all the IP options received in the
  datagram; these MUST also be passed to the transport layer.
-/
/-- RECV for a whole IPv4 datagram `p` that arrived with link classification
`link`. A datagram the host accepts (`Accepted4`) for a transport the host
has (`HostConfig.upper4`, which ICMP, protocol 1, is not: ICMP messages go to
IP's own ICMP processing) is passed to that transport, and to no other, with
the record `received4`: its specific destination is one `SpecDest` allows
and its interface addresses are the host's (`InterfaceAddresses`). Every
other datagram is passed to no transport: one the host does not accept is
discarded (`Ipv4HostDelivery`), and one for a protocol the host does not
have is discarded, "the user addressed does not exist" (RFC 791 3.3). -/
def Recv4 (cfg : HostConfig) (p : List UInt8) (link : LinkCast) (u : Upward)
    (timestamps : Bool := true) : Prop :=
  match u with
  | .transport protocol d =>
      Accepted4 cfg p link timestamps ∧ protocol = v4Protocol p ∧ protocol ≠ 1 ∧
        cfg.upper4 protocol = true ∧
        ∃ spec interfaces, SpecDest cfg false (destination4 p) spec ∧
          InterfaceAddresses cfg false interfaces ∧ d = received4 cfg p link spec interfaces
  | .error .. => False
  | .none => ¬ (Accepted4 cfg p link timestamps ∧ v4Protocol p ≠ 1 ∧ cfg.upper4 (v4Protocol p) = true)

/-- A whole UDP datagram the link delivered to this interface while it is
acquiring an IPv4 address, before the offered address belongs to the host. -/
def AcceptedAcquiring4 (cfg : HostConfig) (acquiring : Bool) (p : List UInt8)
    (link : LinkCast) (timestamps : Bool) : Prop :=
  let addresses : Ipv4HostConfig := {
    ownAddress := fun a => cfg.local4 (natBytes 4 a.toNat) = true
    directedBroadcast := fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true
    memberOf := fun a => cfg.groups4 (natBytes 4 a.toNat) = true }
  WellFormed4 p ∧ Clean4 p timestamps ∧
    ∃ d, ipv4Meaning p false timestamps = some d ∧
      Ipv4AcquiringTakes addresses acquiring (decide (link = .unicast)) d

/-- The host delivers an acquisition datagram only to UDP. It has no local
specific destination yet and cannot receive an ICMP error in reply. -/
def Recv4WithAcquiring (cfg : HostConfig) (acquiring : Bool) (p : List UInt8)
    (link : LinkCast) (u : Upward) (timestamps : Bool) : Prop :=
  let acquisition := AcceptedAcquiring4 cfg acquiring p link timestamps ∧ cfg.upper4 17 = true
  match u with
  | .transport protocol d => Recv4 cfg p link u timestamps ∨
      (acquisition ∧ protocol = 17 ∧ ∃ interfaces,
        InterfaceAddresses cfg false interfaces ∧
          d = { received4 cfg p link none interfaces with replyAllowed := false })
  | .none => Recv4 cfg p link u timestamps ∧ ¬ acquisition
  | .error .. => False

theorem recv4WithAcquiring_disabled (cfg : HostConfig) (p : List UInt8)
    (link : LinkCast) (u : Upward) (timestamps : Bool) :
    Recv4WithAcquiring cfg false p link u timestamps ↔ Recv4 cfg p link u timestamps := by
  have disabled : ¬ AcceptedAcquiring4 cfg false p link timestamps := by
    rintro ⟨_, _, d, _, allowed⟩
    exact Bool.false_ne_true allowed.1
  cases u <;> simp [Recv4WithAcquiring, Recv4, disabled]

/-! ## IPv6 -/

/-- The end of the packet: the IPv6 header and its payload (RFC 8200 3,
Payload Length; `payloadLength6`). Octets past it are link padding. -/
def limit6 (p : List UInt8) : Nat := 40 + payloadLength6 p

/- RFC text (verbatim):
RFC 8200 4:
  At the destination node, normal demultiplexing on the Next Header
  field of the IPv6 header invokes the module to process the first
  extension header, or the upper-layer header if no extension header is
  present.
-/
/-- A packet the node accepts for an upper layer: well formed (`WellFormed6`),
addressed to the node (`Addressed6`), and whose extension headers, processed
in order (`walkFrom`), lead to the upper-layer header of `protocol` at
`position`. A packet with a Fragment header is reassembled first (RFC 8200
4.5); the walk of the reassembled packet has none. -/
def Accepted6 (cfg : HostConfig) (p : List UInt8) (protocol position : Nat) : Prop :=
  WellFormed6 p ∧ Addressed6 cfg p ∧
    walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .upper protocol position

/- RFC text (verbatim):
RFC 8200 4:
  The contents and semantics of each extension header
  determine whether or not to proceed to the next header.
-/
/-- The extension headers between the IPv6 header and the upper-layer header
at `position`: what IPv6 has for RECV's opt. -/
def extensionHeaders6 (p : List UInt8) (position : Nat) : List UInt8 := slice p 40 (position - 40)

/-- The record IPv6 hands up for an accepted packet `p` whose upper-layer
header is at `position`, that arrived as a link-layer multicast or broadcast
(`linkGroup`) or not:
* `bytes`: the upper-layer data up to the end of the packet;
* `options`: the extension headers before it (`extensionHeaders6`);
* `tos`: the Traffic Class;
* `replyAllowed`: `mayReport6`, for an error that is not one of RFC 4443 2.4
  (e.3)'s exceptions;
* `link`: `multicast` for a link-layer multicast or broadcast (IPv6 treats
  link multicast and link broadcast alike, `StackBoundary.IpInput`);
* `sourceAnycast`: the source is an address the node knows to be anycast
  (`HostConfig.anycast6`, RFC 4443 2.4 (e.6));
* IPv6 has no broadcast addresses, so neither broadcast fact holds. -/
def received6 (cfg : HostConfig) (p : List UInt8) (position : Nat) (linkGroup : Bool)
    (spec : Option (List UInt8)) (interfaces : List (List UInt8)) : Received where
  source := source6 p
  destination := destination6 p
  specificDestination := spec
  bytes := slice p position (limit6 p - position)
  options := extensionHeaders6 p position
  tos := UInt8.ofNat (trafficClass6 p)
  replyAllowed := mayReport6 cfg p (limit6 p) linkGroup false
  directedBroadcast := false
  interfaceAddresses := interfaces
  link := if linkGroup then .multicast else .unicast
  sourceDirectedBroadcast := false
  fromOutside := true
  sourceAnycast := cfg.anycast6 (source6 p)

/-- RECV for an IPv6 packet `p` with no Fragment header that arrived as a
link-layer multicast or broadcast (`linkGroup`) or not. A packet the node
accepts for an upper-layer protocol the node has (`HostConfig.upper6`; not
ICMPv6, 58, which is IP's own, nor ESP and AH, 50 and 51, which IPsec opens
first) is passed to that protocol with the record `received6`. Every other
packet is passed to no transport. -/
def Recv6 (cfg : HostConfig) (p : List UInt8) (linkGroup : Bool) : Upward → Prop
  | .transport protocol d =>
      ∃ position, Accepted6 cfg p protocol position ∧ protocol ≠ 58 ∧ protocol ≠ 50 ∧
        protocol ≠ 51 ∧ cfg.upper6 protocol = true ∧
        ∃ spec interfaces, SpecDest cfg true (destination6 p) spec ∧
          InterfaceAddresses cfg true interfaces ∧
          d = received6 cfg p position linkGroup spec interfaces
  | .error .. => False
  | .none => ¬ ∃ protocol position, Accepted6 cfg p protocol position ∧ protocol ≠ 58 ∧
      protocol ≠ 50 ∧ protocol ≠ 51 ∧ cfg.upper6 protocol = true

/-! ## RECV_ICMP: errors passed to the transport (RFC 1122 3.2.2, 3.4; RFC 4443 2.4) -/


/-- The envelope of a received IPv4 ICMP message: its IP source, destination,
TTL and header with options, its specific destination and the ICMP message
octets. -/
def control4 (p : List UInt8) (spec : Option (List UInt8)) : Control :=
  ⟨false, source4 p, destination4 p, FictionetSpec.Ip.v4Ttl p, false, header4 p, spec, payload4 p⟩

/- RFC text (verbatim):
RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.

RFC 1122 3.2.2.4:
  An incoming Time Exceeded message MUST be passed to the
  transport layer.

RFC 1122 3.2.2.5:
  A host SHOULD generate Parameter Problem messages.  An
  incoming Parameter Problem message MUST be passed to the
  transport layer, and it MAY be reported to the user.
-/
/-- The quote of an IPv4 ICMP error message that goes to the transport:
Destination Unreachable, Time Exceeded and Parameter Problem. Source Quench is
never valid at a host (`ValidIcmp`; RFC 6633 8: hosts "MUST silently discard
received ICMP Source Quench packets"), and Redirect goes to routing. -/
def errorQuote4 : FictionetSpec.Ip.Icmp4Message → Option (List UInt8)
  | .destinationUnreachable _ _ q => some q
  | .timeExceeded _ q => some q
  | .parameterProblem _ _ q => some q
  | _ => none

/- RFC text (verbatim):
RFC 1122 3.2.2:
  In those cases where the Internet layer is required to pass an
  ICMP error message to the transport layer, the IP protocol
  number MUST be extracted from the original header and used to
  select the appropriate transport protocol entity to handle the
  error.
-/
/-- The record IP hands up for an IPv4 ICMP error with quote `q`: the quoted
original header is IHL words of `q` (RFC 791 3.1), and every quoted octet
after it follows. -/
def error4 (p : List UInt8) (spec : Option (List UInt8)) (q : List UInt8) : Error :=
  ⟨control4 p spec, v4Protocol q, q.take (v4Ihl q * 4), q.drop (v4Ihl q * 4),
    .v4 (icmp4Message (payload4 p))⟩

/-- A valid ICMP message the host accepts: a whole IPv4 datagram the host
accepts (`Accepted4 cfg p link timestamps`), of protocol 1, whose ICMP message
is valid (`ValidIcmp`). -/
def IcmpAccepted4 (cfg : HostConfig) (p : List UInt8) (link : LinkCast)
    (timestamps : Bool := true) : Prop :=
  Accepted4 cfg p link timestamps ∧ v4Protocol p = 1 ∧ ∀ spec, ValidIcmp (control4 p spec)


/-- RECV_ICMP for a whole IPv4 datagram `p`. An accepted, valid ICMP error
message of a type passed to the transport whose quote qualifies for delivery
(`FictionetSpec.Ip.deliveredQuotedProtocol4`), goes to that transport and no
other, with the record `error4`. Every other message goes to no transport. It goes to IP's own
ICMP processing, or "In cases where it is not possible to retrieve the
upper-layer protocol" it is dropped. -/
def RecvIcmp4 (cfg : HostConfig) (p : List UInt8) (link : LinkCast) (u : Upward)
    (timestamps : Bool := true) : Prop :=
  match u with
  | .transport .. => False
  | .error protocol e =>
      IcmpAccepted4 cfg p link timestamps ∧ cfg.upper4 protocol = true ∧
        ∃ q, errorQuote4 (icmp4Message (payload4 p)) = some q ∧
          FictionetSpec.Ip.deliveredQuotedProtocol4 q = some protocol ∧
          ∃ spec, SpecDest cfg false (destination4 p) spec ∧ e = error4 p spec q
  | .none => ¬ (IcmpAccepted4 cfg p link timestamps ∧ ∃ q protocol,
      errorQuote4 (icmp4Message (payload4 p)) = some q ∧
        FictionetSpec.Ip.deliveredQuotedProtocol4 q = some protocol ∧ cfg.upper4 protocol = true)

/-- The envelope of a received ICMPv6 message whose ICMPv6 header is at
`position`: the headers before it and the message up to the end of the
packet. `hadFragmentHeader` records whether the packet arrived with an IPv6
Fragment header (RFC 6980 5), which defaults to `hasFragmentHeader6 p` for
unfragmented arrivals and is passed as `true` after IPv6 reassembly (since
`rebuildEcn6` strips the Fragment header). -/
def control6 (p : List UInt8) (position : Nat) (spec : Option (List UInt8))
    (hadFragmentHeader : Bool := hasFragmentHeader6 p) : Control :=
  ⟨true, source6 p, destination6 p, FictionetSpec.Ip.v6HopLimit p, hadFragmentHeader,
    p.take position, spec, slice p position (limit6 p - position)⟩

/- RFC text (verbatim):
RFC 4443 2.4:
  (a) If an ICMPv6 error message of unknown type is received at its
      destination, it MUST be passed to the upper-layer process that
      originated the packet that caused the error, where this can be
      identified (see Section 2.4, (d)).

RFC 4443 2.4:
  (d) In cases where the internet-layer protocol is required to pass an
      ICMPv6 error message to the upper-layer process, the upper-layer
      protocol type is extracted from the original packet (contained in
      the body of the ICMPv6 error message) and used to select the
      appropriate upper-layer process to handle the error.

      In cases where it is not possible to retrieve the upper-layer
      protocol type from the ICMPv6 message, the ICMPv6 message is
      silently dropped after any IPv6-layer processing.  One example of
      such a case is an ICMPv6 message with an unusually large amount
      of extension headers that does not have the upper-layer protocol
      type due to truncation of the original packet to meet the minimum
      IPv6 MTU [IPv6] limit.  Another example is an ICMPv6 message with
      an ESP extension header for which it is not possible to decrypt
      the original packet due to either truncation or the
      unavailability of the state necessary to decrypt the packet.
-/
/-- The invoking packet an ICMPv6 error carries: Destination Unreachable,
Packet Too Big, Time Exceeded and Parameter Problem (RFC 4443 3), and an
error of unknown type, whose invoking packet starts at octet 8 like every
error format's (RFC 4443 2.4 (a)). -/
def errorQuote6 : FictionetSpec.Ip.Icmp6Message → Option (List UInt8)
  | .destinationUnreachable _ q => some q
  | .packetTooBig _ q => some q
  | .timeExceeded _ q => some q
  | .parameterProblem _ _ q => some q
  | .otherError _ _ b => some (b.drop 4)
  | _ => none

/-- The record IPv6 hands up for an ICMPv6 error whose invoking packet `q` has
its upper-layer header at `upper` octets after its IPv6 header: the original
header is the IPv6 header and its extension headers, and the octets after it
follow. -/
def error6 (p : List UInt8) (position : Nat) (spec : Option (List UInt8)) (q : List UInt8)
    (protocol upper : Nat) (hadFragmentHeader : Bool := hasFragmentHeader6 p) : Error :=
  ⟨control6 p position spec hadFragmentHeader, protocol, q.take (40 + upper), q.drop (40 + upper),
    .v6 (icmp6Message (slice p position (limit6 p - position)))⟩

/-- RECV_ICMP for an IPv6 packet `p` (either unfragmented or reassembled,
with `hadFragmentHeader` recording whether a Fragment header was present for
RFC 6980 5). An accepted, valid ICMPv6 error message whose invoking packet
names an upper-layer protocol (`FictionetSpec.Ip.chainUpperAt`, RFC 4443 2.4
(d)) the node has and qualifies for delivery goes to that protocol and no other, with the record
`error6`. -/
def RecvIcmp6 (cfg : HostConfig) (p : List UInt8) (u : Upward)
    (hadFragmentHeader : Bool := hasFragmentHeader6 p) : Prop :=
  match u with
  | .transport .. => False
  | .error protocol e =>
      ∃ position, Accepted6 cfg p 58 position ∧
        (∀ spec, ValidIcmp (control6 p position spec hadFragmentHeader)) ∧ cfg.upper6 protocol = true ∧
        ∃ q upper, errorQuote6 (icmp6Message (slice p position (limit6 p - position))) = some q ∧
          40 ≤ q.length ∧ FictionetSpec.Ip.v6Version q = 6 ∧
          FictionetSpec.Ip.chainUpperAt (FictionetSpec.Ip.v6NextHeader q) 0 (q.drop 40) =
            some (protocol, upper) ∧
          FictionetSpec.Ip.quotedTransportEligible q protocol (40 + upper) = true ∧
          ∃ spec, SpecDest cfg true (destination6 p) spec ∧
            e = error6 p position spec q protocol upper hadFragmentHeader
  | .none => ¬ ∃ position q protocol upper, Accepted6 cfg p 58 position ∧
      (∀ spec, ValidIcmp (control6 p position spec hadFragmentHeader)) ∧ cfg.upper6 protocol = true ∧
      errorQuote6 (icmp6Message (slice p position (limit6 p - position))) = some q ∧
      40 ≤ q.length ∧ FictionetSpec.Ip.v6Version q = 6 ∧
      FictionetSpec.Ip.chainUpperAt (FictionetSpec.Ip.v6NextHeader q) 0 (q.drop 40) =
        some (protocol, upper) ∧
      FictionetSpec.Ip.quotedTransportEligible q protocol (40 + upper) = true

/-! ## The rules can be met, and only by passing the datagram up -/

/-- Under a valid configuration the interface's addresses are a finite set:
there is a list of them (`HostConfig.Valid.local4`, `own6`: every address has
the length of its family). -/
theorem interfaceAddresses_exist (cfg : HostConfig) (valid : cfg.Valid) (ipv6 : Bool) :
    ∃ l, InterfaceAddresses cfg ipv6 l := by
  refine ⟨(octetLists (if ipv6 then 16 else 4)).filter
    (fun a => if ipv6 then cfg.own6 a else cfg.local4 a), fun a => ?_⟩
  simp only [List.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨mem_octetLists _ a ?_, h⟩⟩
  cases ipv6
  · exact (valid.local4 a h).1
  · exact (valid.own6 a h).1

open Classical in
/-- A specific destination `SpecDest` allows exists for every destination. -/
theorem specDest_exists (cfg : HostConfig) (ipv6 : Bool) (destination : List UInt8) :
    ∃ spec, SpecDest cfg ipv6 destination spec := by
  cases ipv6
  · by_cases g : (broadcastTo4 cfg destination || multicast4 destination) = true
    · by_cases h : ∃ a, cfg.local4 a = true
      · obtain ⟨a, ha⟩ := h
        refine ⟨some a, ?_⟩
        simp only [SpecDest, Bool.false_eq_true, ↓reduceIte, g]
        exact ⟨fun b hb => by cases hb; exact ha, fun hn => nomatch hn⟩
      · refine ⟨none, ?_⟩
        simp only [SpecDest, Bool.false_eq_true, ↓reduceIte, g, reduceCtorEq, false_imp_iff,
          implies_true, true_and, forall_const]
        intro a
        cases e : cfg.local4 a
        · rfl
        · exact absurd ⟨a, e⟩ h
    · refine ⟨some destination, ?_⟩
      simp only [SpecDest, Bool.false_eq_true, ↓reduceIte, g]
  · exact ⟨some destination, by simp only [SpecDest, ↓reduceIte]⟩

open Classical in
/-- RECV is never stuck: under a valid configuration every whole IPv4 datagram
has an allowed outcome. -/
theorem recv4_total (cfg : HostConfig) (valid : cfg.Valid) (p : List UInt8) (link : LinkCast) :
    ∃ u, Recv4 cfg p link u := by
  by_cases h : Accepted4 cfg p link ∧ v4Protocol p ≠ 1 ∧ cfg.upper4 (v4Protocol p) = true
  · obtain ⟨spec, hs⟩ := specDest_exists cfg false (destination4 p)
    obtain ⟨l, hl⟩ := interfaceAddresses_exist cfg valid false
    exact ⟨.transport _ (received4 cfg p link spec l), h.1, rfl, h.2.1, h.2.2, spec, l, hs, hl, rfl⟩
  · exact ⟨.none, h⟩

open Classical in
/-- The same for IPv6. -/
theorem recv6_total (cfg : HostConfig) (valid : cfg.Valid) (p : List UInt8) (linkGroup : Bool) :
    ∃ u, Recv6 cfg p linkGroup u := by
  by_cases h : ∃ protocol position, Accepted6 cfg p protocol position ∧ protocol ≠ 58 ∧
      protocol ≠ 50 ∧ protocol ≠ 51 ∧ cfg.upper6 protocol = true
  · obtain ⟨protocol, position, ha, h58, h50, h51, hu⟩ := h
    obtain ⟨spec, hs⟩ := specDest_exists cfg true (destination6 p)
    obtain ⟨l, hl⟩ := interfaceAddresses_exist cfg valid true
    exact ⟨.transport protocol (received6 cfg p position linkGroup spec l),
      position, ha, h58, h50, h51, hu, spec, l, hs, hl, rfl⟩
  · exact ⟨.none, h⟩

/-- The datagram goes up to its protocol only: a transport outcome names the
datagram's protocol. -/
theorem recv4_protocol {cfg : HostConfig} {p : List UInt8} {link : LinkCast} {protocol : Nat}
    {d : Received} (h : Recv4 cfg p link (.transport protocol d)) : protocol = v4Protocol p :=
  h.2.1

/-- What IP hands up is what the protocol spec's host contract delivers:
every IPv4 datagram passed to a transport is one `Ipv4HostDelivery` allows
delivering, and the record's addresses are its header's. -/
theorem recv4_hostDelivery {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {protocol : Nat} {d : Received} (h : Recv4 cfg p link (.transport protocol d)) :
    ∃ dg, FictionetSpec.Ip.ipv4Meaning p = some dg ∧
      FictionetSpec.Ip.Ipv4HostDelivery (hostAddresses cfg) true (link == .broadcast) dg true ∧
      dg.header.src = addr4 d.source ∧ dg.header.dst = addr4 d.destination := by
  obtain ⟨⟨ok, _, addressed, clean⟩, _, _, _, spec, l, _, _, rfl⟩ := h
  obtain ⟨dg, opts, meaning, _, _, dst, src⟩ := meaning4 p ok clean.1
  obtain ⟨dg', meaning', delivery⟩ := hostDelivery4_accept cfg p link ok addressed clean
  have same : dg' = dg := Option.some.inj (meaning'.symm.trans meaning)
  subst same
  exact ⟨dg', meaning, delivery, src, dst⟩

/-! ## A host that meets the rules, and the host that never passes anything up -/

namespace Witness

/-- 2001:db8::2, a documentation address (RFC 3849). -/
def ex6 : List UInt8 := [0x20, 0x01, 0x0d, 0xb8] ++ List.replicate 11 0 ++ [2]

/-- The all-nodes groups and the solicited-node group of `ex6` (RFC 4291 2.8). -/
def exGroups6 (a : List UInt8) : Bool :=
  a == [255, 1] ++ List.replicate 13 0 ++ [1] || a == [255, 2] ++ List.replicate 13 0 ++ [1] ||
    a == [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ ex6.drop 13

/-- A host on 192.0.2.0/24 with address 192.0.2.2 and 2001:db8::2, running
UDP (17) and TCP (6) over both families, with no gateways. -/
def exampleHost : HostConfig where
  local4 := (· == [192, 0, 2, 2])
  broadcast4 := (· == [192, 0, 2, 255])
  groups4 := fun _ => false
  own6 := (· == ex6)
  anycast6 := fun _ => false
  groups6 := exGroups6
  upper4 := fun n => n == 17 || n == 6
  upper6 := fun n => n == 17 || n == 6
  upperHeader := fun n => if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0
  knownOption6 := fun _ => false
  mask4 := fun _ => 0xFFFFFF00
  onLink6 := fun _ => false
  gateways4 := []
  gateways6 := []
  mtu4 := 1500
  mtu6 := 1500
  emtu4 := 1500
  emtu6 := 1500
  timeout4 := 60000
  mdl := 120000
  defaultTtl := 64
  defaultHopLimit := 64
  unreachable6 := true
  discover4 := false
  discover6 := false

theorem exampleHost_valid : exampleHost.Valid where
  mtu4 := by decide
  mtu6 := by decide
  pmtuPath6 := fun _ h => h
  emtu4 := by decide
  emtu6 := by decide
  timeout4 := by decide
  gateways := by simp [exampleHost]
  mdl := by decide
  ttl := by decide
  hopLimit := by decide
  icmpHeader := rfl
  udpHeader := rfl
  tcpHeader := rfl
  local4 := fun a h => by
    have e : a = [192, 0, 2, 2] := beq_iff_eq.mp h
    subst e; decide
  own6 := fun a h => by
    have e : a = ex6 := beq_iff_eq.mp h
    subst e; decide
  source6 := ⟨ex6, by decide⟩
  oldMtu := fun current total headerOctets floor => legacyMtu_valid current total headerOctets floor
  oldMtuDescends := fun current total headerOctets above =>
    legacyMtu_lt current total headerOctets above
  allNodes6 := by decide
  solicitedNodes6 := fun a h _ => by
    have e : a = ex6 := beq_iff_eq.mp h
    subst e; decide

/-- A UDP datagram from 192.0.2.1 port 5000 to 192.0.2.2 port 53 carrying
"hi", with no UDP checksum (RFC 768: "An all zero transmitted checksum value
means that the transmitter generated no checksum"). -/
def udpExample : List UInt8 := [0x13, 0x88, 0x00, 0x35, 0x00, 0x0a, 0x00, 0x00, 0x68, 0x69]

/-- The IPv4 datagram carrying it: IHL 5, Total Length 30, TTL 64, protocol
17, header checksum filled in (RFC 791 3.1). -/
def ipv4Example : List UInt8 :=
  FictionetSpec.Ip.withChecksum
    [0x45, 0, 0, 30, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ udpExample

theorem ipv4Example_accepted : Accepted4 exampleHost ipv4Example .unicast := by
  unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 FictionetSpec.Ip.ChecksumVerifies
  unfold ipv4Example
  decide +kernel

/-- The record IP hands UDP for the example: specific destination 192.0.2.2,
the host's one interface address. -/
def ipv4ExampleReceived : Received :=
  received4 exampleHost ipv4Example .unicast (some [192, 0, 2, 2]) [[192, 0, 2, 2]]

theorem exampleHost_interfaces4 : InterfaceAddresses exampleHost false [[192, 0, 2, 2]] := by
  intro a
  simp only [List.mem_singleton, Bool.false_eq_true, ↓reduceIte, exampleHost, beq_iff_eq]

/-- The rules can be met by passing the datagram up: RECV gives the example to
UDP with `ipv4ExampleReceived`. -/
theorem ipv4Example_passed :
    Recv4 exampleHost ipv4Example .unicast (.transport 17 ipv4ExampleReceived) := by
  refine ⟨ipv4Example_accepted, by unfold ipv4Example; decide +kernel, by decide, rfl,
    some [192, 0, 2, 2], [[192, 0, 2, 2]], ?_, exampleHost_interfaces4, rfl⟩
  unfold SpecDest
  have : (broadcastTo4 exampleHost (destination4 ipv4Example) ||
      multicast4 (destination4 ipv4Example)) = false := by unfold ipv4Example; decide +kernel
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  unfold ipv4Example; decide +kernel

/-- The host that never passes a datagram up breaks RECV (RFC 791 3.3: "the
pending call is satisfied by passing the information from the datagram to the
user"). -/
theorem nothing4_breaks : ¬ Recv4 exampleHost ipv4Example .unicast .none := by
  intro h
  exact h ⟨ipv4Example_accepted, by unfold ipv4Example; decide +kernel, rfl⟩

private def quotedIpv4WithOptions (p : UInt8) (n : Nat) : List UInt8 :=
  [0x46, 0, 0, 44, 0, 0, 0, 0, 64, p] ++ List.replicate (14 + n) 0

theorem icmp4_tcp_quote_counts_octets_after_ip_options :
    FictionetSpec.Ip.quotedProtocol (quotedIpv4WithOptions 6 7) = some 6 ∧
    FictionetSpec.Ip.deliveredQuotedProtocol4 (quotedIpv4WithOptions 6 7) = none ∧
    FictionetSpec.Ip.deliveredQuotedProtocol4 (quotedIpv4WithOptions 6 8) = some 6 ∧
    FictionetSpec.Ip.deliveredQuotedProtocol4 (quotedIpv4WithOptions 17 7) = some 17 := by
  decide +kernel

private def quotedIpv6WithOptions (p : UInt8) (n : Nat) : List UInt8 :=
  [0x60] ++ List.replicate 39 0 ++ [p] ++ List.replicate (7 + n) 0

theorem icmp6_tcp_quote_counts_octets_after_extensions :
    FictionetSpec.Ip.invokingProtocol (quotedIpv6WithOptions 6 7) = some 6 ∧
    FictionetSpec.Ip.deliveredQuotedProtocol6 (quotedIpv6WithOptions 6 7) = none ∧
    FictionetSpec.Ip.deliveredQuotedProtocol6 (quotedIpv6WithOptions 6 8) = some 6 ∧
    FictionetSpec.Ip.deliveredQuotedProtocol6 (quotedIpv6WithOptions 17 7) = some 17 := by
  decide +kernel

end Witness

end FictionetSpec.Ip.Host
