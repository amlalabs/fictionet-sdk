import StackBoundary
import Udp.Spec.Host.ReceivePort

namespace Udp.Host

/-! ## What IP hands up: an ICMP error (RFC 1122 3.4 RECV_ICMP, 4.1.3.3) -/

/-- An ICMP error IP hands up about a UDP datagram: the shared boundary
record `StackBoundary.TransportError`. `Message` is the semantic ICMP type,
which the ICMP protocol owns; UDP reads the octets.

RFC 1122 3.4: "RECV_ICMP(BufPTR ) -> result, src, dst, len, opt ... For an
ICMP error message, the data that is passed up MUST include the original
Internet header plus all the octets of the original message that are
included in the ICMP message. This data will be used by the transport layer
to locate the connection state information, if any."

* `control`: the ICMP message's own IP source, destination and header (with
  its options), and the ICMP message octets: type, code, checksum, then the
  four octets after the checksum (RFC 792; RFC 4443 2.1).
* `originalHeader`: the quoted original Internet header.
* `quoted`: every quoted octet of the original UDP datagram, header first. -/
abbrev IcmpError (Message : Type) := StackBoundary.TransportError Message

/-- The source and destination of a quoted original header: octets 12 to 19
of an IPv4 header (RFC 791 3.1, "Source Address: 32 bits", "Destination
Address: 32 bits"), octets 8 to 39 of an IPv6 header (RFC 8200 3); none when
the header is shorter. -/
def quotedAddrs (v4 : Bool) (h : Bytes) : Option IpAddrs :=
  if v4 then
    if hl : 20 ≤ h.length then
      some (.v4 ((h.drop 12).take 4) ((h.drop 16).take 4) (by simp; omega) (by simp; omega))
    else none
  else if hl : 40 ≤ h.length then
    some (.v6 ((h.drop 8).take 16) ((h.drop 24).take 16) (by simp; omega) (by simp; omega))
  else none

/-- ICMP Source Quench: type 4 in ICMPv4 (RFC 792). ICMPv6 has no Source
Quench (RFC 6633 2: "ICMPv6 [RFC4443] does not specify a Source Quench
message"); its type 4 is Parameter Problem (RFC 4443 3.4). -/
def sourceQuench (v4 : Bool) (type : UInt8) : Bool := v4 && type == 4

section Icmp

variable {Message : Type}

/-- The error came in ICMPv4 (RFC 792), about an IPv4 datagram, rather than
in ICMPv6 (RFC 4443), about an IPv6 packet. -/
def IcmpError.isV4 (e : IcmpError Message) : Bool := !e.control.ipv6

/-- The ICMP Type field, the message's first octet (RFC 792; RFC 4443 2.1). -/
def IcmpError.type (e : IcmpError Message) : UInt8 := e.control.bytes.getD 0 0

/-- The source and destination of the reported datagram, read from the
quoted original header. -/
def IcmpError.original (e : IcmpError Message) : Option IpAddrs :=
  quotedAddrs e.isV4 e.originalHeader

/-- The ports of the reported datagram, from its quoted UDP header (RFC 768
Format); none when fewer than four octets are quoted. -/
def IcmpError.ports (e : IcmpError Message) : Option (Nat × Nat) :=
  match e.quoted with
  | a :: b :: c :: d :: _ => some (be16 a b, be16 c d)
  | _ => none

/-- The reported datagram had a zero Checksum field (RFC 768: "An all zero
transmitted checksum value means that the transmitter generated no checksum").
When fewer than 8 UDP octets are quoted, the Checksum field is not present in
the quote, so ordinary non-tunnel ports can still receive the ICMP error by
port identification (RFC 1122 4.1.3.3; RFC 4443 2.4 (a)) without falsely
triggering RFC 6936 section 4, item 10. -/
def IcmpError.zeroChecksum (e : IcmpError Message) : Bool :=
  match e.quoted with
  | _ :: _ :: _ :: _ :: _ :: _ :: x :: y :: _ => x == 0 && y == 0
  | _ => false

/-- The receive port sent the reported datagram: the original IP header's
protocol is UDP (17), the quoted Source Port is its port, the original source
is one of this host's addresses and matches the port's bound local address
(when specified), and when the receive port filters on a remote address and
port, the quoted destination matches that remote.

"the IP protocol number MUST be extracted from the original header and used to
select the appropriate transport protocol entity to handle the error." (RFC
1122 3.2.2).
"UDP MUST pass to the application layer all ICMP error messages that it
receives from the IP layer." (RFC 1122 4.1.3.3).
"When a host sends a UDP datagram, the source address MUST be (one of) the IP
address(es) of the host." (RFC 1122 4.1.3.6).
RFC 4443 2.4 (a): an error "MUST be passed to the upper-layer process that
originated the packet that caused the error, where this can be identified".
RFC 8085 5: a connected/filtered UDP socket communicates with its specified
remote address and port. -/
def ReceivePort.Sent (hostAddresses : List Address) (p : ReceivePort) (e : IcmpError Message) :
    Prop :=
  e.protocol = protocolNumber.toNat ∧
  ∃ sp dp q, e.ports = some (sp, dp) ∧ p.port = sp ∧ e.original = some q ∧
    q.src ∈ hostAddresses.map Address.octets ∧
    (p.address = none ∨ p.address.map Address.octets = some q.src) ∧
    (match p.remote with
     | none => True
     | some (ra, rp) => ra.octets = q.dst ∧ rp = dp)

end Icmp

/-- What UDP does with an ICMP error: pass it up whole to a receive port, or
discard it (`logged`: the discard was logged). -/
inductive IcmpResult (Message : Type) where
  | passedUp (port : ReceivePort) (e : IcmpError Message)
  | discarded (logged : Bool)

/-- The host may act on the ICMP error: RFC 6936's check passes.

RFC 6936 section 4, item 3:
"3.   IPv6 nodes MUST provide a way for the application/protocol to indicate
      the set of ports that will be enabled to send datagrams with a zero UDP
      checksum.  This may be implemented by enabling a transport mode using a
      socket API call when the socket is established, or by a similar
      mechanism.  It may also be implemented by enabling the method for a
      pre-assigned static port used by a specific tunnel protocol."
"10.  IPv6 nodes that receive ICMPv6 messages that refer to packets
      with a zero UDP checksum MUST provide appropriate checks
      concerning the consistency of the reported packet to verify that
      the reported packet actually originated from the node, before
      acting upon the information (e.g., validating the address and
      port numbers in the ICMPv6 message body)." (RFC 6936 section 4, item
      10).
"UDP MUST pass to the application layer all ICMP error messages that it
receives from the IP layer." (RFC 1122 4.1.3.3).
RFC 4443 2.4 (a): "If an ICMPv6 error message of unknown type is received at
its destination, it MUST be passed to the upper-layer process that originated
the packet that caused the error, where this can be identified (see Section
2.4, (d))."

Passing the error to the application is acting on it. The check reads the
reported packet's addresses from the quoted original header
(`IcmpError.original`) and ports from the quoted UDP header (`IcmpError.ports`),
and for IPv6 zero-checksum (or `< 8`-octet) quotes verifies that the quoted
source is one of this host's addresses, that a receive port actually sent the
quoted packet (`ReceivePort.Sent`), and that zero-checksum transmission was
enabled either on that source port or on the quoted destination port (matching
`MayOmitChecksum`'s pre-assigned static destination-port tunnel enablement). -/
def IcmpActOk {Message : Type} (ports : List ReceivePort) (hostAddresses : List Address)
    (sendTunnelPorts : TunnelPorts) (e : IcmpError Message) : Prop :=
  match e.original, e.ports with
  | some q, some (sp, dp) =>
    IcmpActAllowed ⟨q, sp, dp⟩ e.zeroChecksum (hostAddresses.map Address.octets)
      (fun port => ∃ p ∈ ports, p.Sent hostAddresses e ∧ p.port = port ∧
        (TunnelEnabled sendTunnelPorts port ∨ TunnelEnabled sendTunnelPorts dp)) true
  | _, _ => False

/-- Every outcome the RFCs allow for an ICMP error.

RFC 1122 4.1.3.3: "UDP MUST pass to the application layer all ICMP error
messages that it receives from the IP layer. Conceptually at least, this may
be accomplished with an upcall to the ERROR_REPORT routine (see Section
4.2.4.1). DISCUSSION: Note that ICMP error messages resulting from sending a
UDP datagram are received asynchronously. A UDP-based application that wants
to receive ICMP error messages is responsible for maintaining the state
necessary to demultiplex these messages when they arrive; for example, the
application may keep a pending receive operation for this purpose."

RFC 4443 2.4 (a), for ICMPv6: an error "MUST be passed to the upper-layer
process that originated the packet that caused the error, where this can be
identified".

RFC 6633 5: "UDP endpoints MUST silently discard received ICMP Source Quench
messages."

RFC 6936 section 4, item 10: "IPv6 nodes that receive ICMPv6 messages that
refer to packets with a zero UDP checksum MUST provide appropriate checks
concerning the consistency of the reported packet to verify that the
reported packet actually originated from the node, before acting upon the
information" (`IcmpActOk`).

So every error but Source Quench goes up, whole, to the receive port that
sent the reported datagram. It is discarded only when it is a Source Quench,
when no receive port sent that datagram, or when it is an ICMPv6 message about
a zero-checksum (or truncated `< 8`-octet) packet that fails RFC 6936's check:
a message that fails the check is one the node may not act upon, so it is not
passed up. `hostAddresses` are the host's addresses and `sendTunnelPorts` are
the ports enabled for zero-checksum IPv6 transmission. -/
def IcmpAllowed {Message : Type} (ports : List ReceivePort) (hostAddresses : List Address)
    (sendTunnelPorts : TunnelPorts) (e : IcmpError Message) : IcmpResult Message → Prop
  | .passedUp p e' =>
      e' = e ∧ sourceQuench e.isV4 e.type = false ∧ p ∈ ports ∧ p.Sent hostAddresses e ∧
        IcmpActOk ports hostAddresses sendTunnelPorts e
  | .discarded _ =>
      sourceQuench e.isV4 e.type = true ∨ (∀ p ∈ ports, ¬ p.Sent hostAddresses e) ∨
        ¬ IcmpActOk ports hostAddresses sendTunnelPorts e

/-- RFC 6633 8: "Hosts, security gateways, and firewalls MUST silently discard
received ICMP Source Quench packets and SHOULD log such drops as a security
fault with at least minimal details (IP Source Address, IP Destination
Address, ICMP message type, and date/time the packet was seen)." -/
def IcmpRecommended {Message : Type} (ports : List ReceivePort) (hostAddresses : List Address)
    (sendTunnelPorts : TunnelPorts) (e : IcmpError Message) (r : IcmpResult Message) : Prop :=
  IcmpAllowed ports hostAddresses sendTunnelPorts e r ∧
  ∀ logged, r = .discarded logged → sourceQuench e.isV4 e.type = true → logged = true

end Udp.Host
