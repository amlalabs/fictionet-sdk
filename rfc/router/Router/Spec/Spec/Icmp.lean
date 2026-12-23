import Router.Spec.Spec.Config

section

namespace FictionetSpec.Router

open FictionetSpec.Ip

/-! ## The router's own addresses, as `rfc/ip` reads them -/

/- RFC text (verbatim):
RFC 1812 4.3.2.4:
   Except where this document specifies otherwise, the IP source address
   in an ICMP message originated by the router MUST be one of the IP
   addresses associated with the physical interface over which the ICMP
   message is transmitted.  If the interface has no IP addresses
   associated with it, the router's router-id (see Section [5.2.5]) is
   used instead.

RFC 1812 4.2.2.11:
   o A router MUST receive and process normally any packets sent to a
      multicast destination address that the router has asked to
      receive.
-/
/-- The router's IPv4 addressing: its one address is the router-id; it knows
no directed broadcast address, having no attached prefix; its groups are the
ones it joined. -/
def host4 (cfg : Config) : Ipv4HostConfig where
  ownAddress a := a = cfg.routerId
  directedBroadcast _ := False
  memberOf a := a ∈ cfg.groups4

/- RFC text (verbatim):
RFC 1812 4.3.2.7:
   An ICMP error message MUST NOT be sent as the result of receiving:

RFC 1812 5.2.7.2:
   Routers MUST NOT generate a Redirect Message unless all the following
   conditions are met:

   o The packet is being forwarded out the same physical interface that
      it was received from,

   o The IP source address in the packet is on the same Logical IP
      (sub)network as the next-hop IP address, and

   o The packet does not contain an IP source route option.
-/
/-- What `rfc/ip`'s ICMP error rules know of this router: it is a router; no
address is a directed broadcast it knows; its addressing (`host4`); its only
upper layer is ICMP; the network a packet arrived from has no address in it
(unnumbered interfaces have no logical subnet, so no Redirect can meet RFC 1812
5.2.7.2); and it requires no option. -/
def ctx4 (cfg : Config) : Icmp4ErrorContext where
  isRouter := true
  srcIsBroadcast _ := False
  host := host4 cfg
  supportsProtocol p := p == 1
  arrivalNetwork _ := False
  requiredOptionAbsent _ := False

/- RFC text (verbatim):
RFC 4291 2.8:
   A router is required to recognize all addresses that a host is
   required to recognize, plus the following addresses as identifying
   itself:

      o The Subnet-Router Anycast addresses for all interfaces for which
        it is configured to act as a router.

      o All other Anycast addresses with which the router has been
        configured.

      o The All-Routers multicast addresses defined in Section 2.7.1.

RFC 4291 2.7.1:
      All Routers Addresses:   FF01:0:0:0:0:0:0:2
                               FF02:0:0:0:0:0:0:2
                               FF05:0:0:0:0:0:0:2
-/
/-- The All-Routers multicast addresses. -/
def allRouters : List (BitVec 128) :=
  [BitVec.ofNat 128 (0xff01 * 2 ^ 112 + 2), BitVec.ofNat 128 (0xff02 * 2 ^ 112 + 2),
   BitVec.ofNat 128 (0xff05 * 2 ^ 112 + 2)]

/- RFC text (verbatim):
RFC 4291 2.8:
   A host is required to recognize the following addresses as
   identifying itself:

      o Its required Link-Local address for each interface.

      o Any additional Unicast and Anycast addresses that have been
        configured for the node's interfaces (manually or
        automatically).

RFC 4291 2.1:
      A unicast address or a set of unicast addresses may be assigned to
      multiple physical interfaces if the implementation treats the
      multiple physical interfaces as one interface when presenting it
      to the internet layer.
-/
/-- The router's IPv6 addresses for a packet that arrived on `port`: the
IPv6 address (on every interface) and each interface's link-local address;
no anycast address (unnumbered interfaces have no subnet, so no Subnet-Router
anycast address, and none is configured); the groups it joined and the
All-Routers addresses. No port is a loopback interface: each leads to another
node. -/
def nodeAddrs (cfg : Config) (port : Nat) : Ipv6NodeAddresses where
  ownUnicast a := a = cfg.address6 ∨ ∃ pc ∈ cfg.ports, pc.linkLocal6 = a
  ownUnicastOnIface a := a = cfg.address6 ∨ (cfg.port port).map (·.linkLocal6) = some a
  ownAnycast _ := False
  memberOf a := a ∈ allRouters ∨ a ∈ cfg.groups6
  loopback := False

/- RFC text (verbatim):
RFC 1812 3.2:
   (4) The classification of the packet's destination physical address
        as a Link Layer unicast, broadcast, or multicast [4.3.2],
        [5.3.4].
-/
/-- The arrival as `rfc/ip`'s ICMP rules read it. The octets are the datagram
up to Total Length (all of them when fewer arrived, and the header when Total
Length is shorter than it); no directed broadcast is known. -/
def arr4 (a : Arrival) : Ipv4Arrival :=
  ⟨a.octets.take (max (v4TotalLength a.octets) (v4HeaderLen a.octets)), a.link, false⟩

/- RFC text (verbatim):
RFC 4443 2.4:
       (e.4) A packet sent as a link-layer multicast (the exceptions
             from e.3 apply to this case, too).

       (e.5) A packet sent as a link-layer broadcast (the exceptions
             from e.3 apply to this case, too).
-/
/-- The arrival as `rfc/ip`'s ICMPv6 rules read it; the router knows no
anycast address. -/
def arr6 (a : Arrival) : Ipv6Arrival := ⟨a.octets, a.link != .unicast, false, false⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (the packets of a list on one port).
-/
def onPort (p : Nat) (ws : List (Nat × Bytes)) : List Bytes := (ws.filter (·.1 == p)).map (·.2)

/- RFC text (verbatim):
RFC 1812 5.3.6:
  When a router receives a packet beyond its storage capacity it must
  (by definition, not by decree) discard it or some other packet or
  packets.
-/
/-- Every port's storage can take the packets `wires` puts on it, as it is. -/
def Fits (cfg : Config) (st : State) (wires : List (Nat × Bytes)) : Prop :=
  ∀ p < cfg.ports.length, ∀ pc, cfg.port p = some pc →
    (st.waiting p).length + (onPort p wires).length ≤ pc.storage

/-! ## Sending what the router originates -/

/- RFC text (verbatim):
RFC 1812 4.2.2.11:
   When a router originates any datagram, the IP source address MUST be
   one of its own IP addresses (but not a broadcast or multicast
   address).  The only exception is during initialization.

RFC 1812 4.3.2.2:
   When originating an ICMP message, the router MUST initialize the TTL.
   The TTL for ICMP responses must not be taken from the packet that
   triggered the response.

RFC 1812 4.2.2.3:
   The IP header contains two reserved bits: one in the Type of Service
   byte and the other in the Flags field.  A router MUST NOT set either
   of these bits to one in datagrams originated by the router.

RFC 1812 4.2.2.7:
   Fragmentation, as described in [INTERNET:1], MUST be supported by a
   router.

RFC 6864 4.3:
  >> Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
     values within one MDL for a given source address/destination
     address/protocol tuple.

RFC 1812 5.3.6:
  When a router receives a packet beyond its storage capacity it must
  (by definition, not by decree) discard it or some other packet or
  packets.
-/
/-- The router sends datagram `out` it originates as the packets `wires`:
its memory has room; `out` has the router-id as source, the configured TTL
and the reserved TOS bit clear (the reserved flag is clear by `Ipv4Encodes`);
it leaves by a port the routing rules allow for its destination, whole when
it fits the link MTU and fragmented otherwise (`Ipv4Fragmentation`); and its
Identification is not repeated
(`Ipv4IdentificationUnique`). -/
def Sends4 (cfg : Config) (st : State) (a : Arrival) (out : Ipv4Datagram)
    (wires : List (Nat × Bytes)) : Prop :=
  a.memoryRoom = true ∧ out.header.src = cfg.routerId ∧ out.header.ttl.toNat = cfg.ttl ∧
  out.header.tos.toNat % 2 = 0 ∧
  Ipv4IdentificationUnique cfg.lifetime (st.sent4 ++ [(a.time, out)]) ∧
  ∃ p pc, NextHop4 cfg out.header.dst p ∧ cfg.port p = some pc ∧
    if out.header.totalLength.toNat ≤ pc.mtu then
      ∃ b, Ipv4Encodes out b ∧ wires = [(p, b)]
    else
      ∃ fs bs, Ipv4Fragmentation pc.mtu out fs ∧ List.Forall₂ Ipv4Encodes fs bs ∧
        wires = bs.map (p, ·)

/- RFC text (verbatim):
RFC 4291 2.5.6:
  Routers must not forward any packets with Link-Local source or
  destination addresses to other links.

RFC 4443 2.2:
  If the node has more than one unicast
  address, it MUST choose the Source Address of the message as follows:

  (a) If the message is a response to a message sent to one of the
      node's unicast addresses, the Source Address of the reply MUST be
      that same address.

RFC 4443 4.2:
  The source address of an Echo Reply sent in response to a unicast
  Echo Request message MUST be the same as the destination address of
  that Echo Request message.

RFC 8200 4.5:
  For every packet that is to be fragmented, the source node generates
  an Identification value.  The Identification must be different than
  that of any other fragmented packet sent recently* with the same
  Source Address and Destination Address.

RFC 8200 4.5:
  In order to send a packet that is too large to fit in the MTU of the
  path to its destination, a source node may divide the packet into
  fragments and send each fragment as a separate packet, to be
  reassembled at the receiver.
-/
/-- The router sends IPv6 packet `out` it originates as `wires`: memory has
room; it leaves by a port whose route covers its destination, the arrival
port when its destination is link-local, with the IPv6 address as source or
that port's link-local address when the destination is link-local or when
replying on the arrival port to a packet addressed to that port's link-local
address; it goes
whole when it fits the link MTU (`ident = none`), and otherwise fragmented
at the source with an Identification not used recently (`Ipv6Split`,
`Ipv6Fragmentation`, `Ipv6IdentificationUnique`). -/
def Sends6 (cfg : Config) (st : State) (a : Arrival) (out : Bytes) (ident : Option (BitVec 32))
    (wires : List (Nat × Bytes)) : Prop :=
  let src := BitVec.ofNat 128 (v6Src out)
  let dst := BitVec.ofNat 128 (v6Dst out)
  a.memoryRoom = true ∧
  ∃ p pc, cfg.port p = some pc ∧
    (if v6IsLinkLocal dst.toNat then p = a.port else p ∈ nextHops6 cfg dst) ∧
    (if v6IsLinkLocal dst.toNat then (src = pc.linkLocal6 ∨ src = cfg.address6)
     else src = cfg.address6 ∨ (p = a.port ∧ v6Dst a.octets = pc.linkLocal6.toNat ∧ src = pc.linkLocal6)) ∧
    match ident with
    | none => out.length ≤ pc.mtu ∧ wires = [(p, out)]
    | some i =>
      pc.mtu < out.length ∧
      Ipv6IdentificationUnique cfg.lifetime (st.sent6 ++ [(a.time, src, dst, i, out)]) ∧
      ∃ upperLen parts pkts, Ipv6Split cfg.v6 upperLen out parts ∧
        Ipv6Fragmentation pc.mtu i parts pkts ∧ wires = pkts.map (p, ·)

/-! ## Which ICMP errors may be sent, and when one must be -/

/- RFC text (verbatim):
RFC 1812 5.2.2:
   If the packet passes the second and third tests, the IP header length
   field is at least 4, and both the IP total length field and the
   packet length reported by the Link Layer are at least 16 then,
   despite the above rule, the router MAY respond with an ICMP Parameter
   Problem message, whose pointer points at the IP header length field
   (if it failed the fourth test) or the IP total length field (if it
   failed the fifth test).

RFC 1812 5.2.2:
   Additionally, the router SHOULD verify that the packet length
   reported by the Link Layer is at least as large as the IP total
   length recorded in the packet's IP header.  If it appears that the
   packet has been truncated, the packet MUST be discarded, the error
   SHOULD be logged, and the router SHOULD respond with an ICMP
   Parameter Problem message whose pointer points at the IP total length
   field.

RFC 1812 5.2.2:
   Finally, if the destination address in the IP header is not one of
   the addresses of the router, the router SHOULD verify that the packet
   does not contain a Strict Source and Record Route option.  If a
   packet fails this test (if it contains a strict source route option),
   the router SHOULD log the error and SHOULD respond with an ICMP
   Parameter Problem error with the pointer pointing at the offending
   packet's IP destination address.
-/
/-- Why the router sends an ICMP error: a cause `rfc/ip` states
(`Icmp4Cause`), or one of the two Parameter Problems RFC 1812 5.2.2 adds,
which `rfc/ip`'s causes do not carry: a packet the link truncated below Total
Length (pointer 2, at Total Length), and a strict source route in a packet not
addressed to the router (pointer 16, at the Destination Address). -/
inductive Cause4 where
  | rfc (c : Icmp4Cause)
  | truncated
  | strictNotOurs
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.2.2:
   (1) The packet length reported by the Link Layer must be large enough
        to hold the minimum length legal IP datagram (20 bytes).

   (2) The IP checksum must be correct.

   (3) The IP version number must be 4.  If the version number is not 4
        then the packet may be another version of IP, such as IPng or
        ST-II.

   (4) The IP header length field must be large enough to hold the
        minimum length legal IP datagram (20 bytes = 5 words).

   (5) The IP total length field must be large enough to hold the IP
        datagram header, whose length is specified in the IP header
        length field.
-/
/-- The five tests of RFC 1812 5.2.2: the link's length holds 20 octets,
version 4, header length at least five words, the whole header present with
a correct checksum (`V4HeaderTrusted`), and Total Length holds the header. -/
def Passes5 (b : Bytes) : Prop := V4HeaderTrusted b ∧ v4HeaderLen b ≤ v4TotalLength b

/- RFC text (verbatim):
RFC 1812 5.2.2:
   Additionally, the router SHOULD verify that the packet length
   reported by the Link Layer is at least as large as the IP total
   length recorded in the packet's IP header.  If it appears that the
   packet has been truncated, the packet MUST be discarded, the error
   SHOULD be logged, and the router SHOULD respond with an ICMP
   Parameter Problem message whose pointer points at the IP total length
   field.
-/
/-- The packet passed the five tests, but the link delivered fewer octets
than Total Length. -/
def Truncated4 (b : Bytes) : Prop := Passes5 b ∧ b.length < v4TotalLength b

/- RFC text (verbatim):
RFC 1812 4.3.2.3:
   The
   returned IP header (and user data) MUST be identical to that which
   was received, except that the router is not required to undo any
   modifications to the IP header that are normally performed in
   forwarding that were performed before the error was detected (e.g.,
   decrementing the TTL, or updating options).

RFC 1812 4.3.2.7:
   An ICMP error message MUST NOT be sent as the result of receiving:

   o An ICMP error message, or

   o A packet which fails the IP header validation tests described in
      Section [5.2.2] (except where that section specifically permits
      the sending of an ICMP error message), or

   o A packet destined to an IP broadcast or IP multicast address, or

   o A packet sent as a Link Layer broadcast or multicast, or

   o A packet whose source address has a network prefix of zero or is an
      invalid source address (as defined in Section [5.3.7]), or

   o Any fragment of a datagram other then the first fragment (i.e., a
      packet for which the fragment offset in the IP header is nonzero).
-/
/-- An ICMP error for the two RFC 1812 5.2.2 Parameter Problems that `rfc/ip`
has no cause for: everything `Icmp4ErrorResponse` requires besides the cause
(the header passed the five tests, the RFC 1812 4.3.2.7 restrictions do not
forbid it, the router's source, the host send rules, a whole datagram, the
encodings, the destination is the offending source, the quote), with the
message Parameter Problem code 0 at `pointer`. `envelope4_response` shows it
is `Icmp4ErrorResponse`'s envelope. -/
def Envelope4 (cfg : Config) (a : Arrival) (pointer : Nat) (out : Ipv4Datagram)
    (x : Icmp4Message) : Prop :=
  let orig := (arr4 a).octets
  Passes5 orig ∧
  ¬ Icmp4ErrorSuppressed true (fun _ => False) (arr4 a) ∧
  out.header.src = cfg.routerId ∧
  Ipv4HostMaySend (host4 cfg) false true false out ∧
  Ipv4Whole out ∧ (∃ b, Ipv4Encodes out b) ∧
  out.header.protocol.toNat = 1 ∧ out.header.dst = BitVec.ofNat 32 (v4Src orig) ∧
  Icmp4Encodes x out.payload ∧
  ∃ q, x = .parameterProblem 0 (BitVec.ofNat 8 pointer) q ∧ Icmp4Quote orig q

/- RFC text (verbatim):
RFC 1812 5.2.2:
   Additionally, the router SHOULD verify that the packet length
   reported by the Link Layer is at least as large as the IP total
   length recorded in the packet's IP header.  If it appears that the
   packet has been truncated, the packet MUST be discarded, the error
   SHOULD be logged, and the router SHOULD respond with an ICMP
   Parameter Problem message whose pointer points at the IP total length
   field.

RFC 1812 5.2.2:
   Finally, if the destination address in the IP header is not one of
   the addresses of the router, the router SHOULD verify that the packet
   does not contain a Strict Source and Record Route option.  If a
   packet fails this test (if it contains a strict source route option),
   the router SHOULD log the error and SHOULD respond with an ICMP
   Parameter Problem error with the pointer pointing at the offending
   packet's IP destination address.
-/
/-- The ICMP error `out`, carrying `x`, that the router may send for arrival
`a` and cause `c`: `rfc/ip`'s `Icmp4ErrorResponse` for its causes, and the
envelope with the RFC 1812 5.2.2 conditions for the two others. -/
def RouterIcmp4 (cfg : Config) (a : Arrival) (c : Cause4) (out : Ipv4Datagram)
    (x : Icmp4Message) : Prop :=
  let b := a.octets
  match c with
  | .rfc c => Icmp4ErrorResponse (ctx4 cfg) (arr4 a) c out x
  | .truncated => Truncated4 b ∧ Envelope4 cfg a 2 out x
  | .strictNotOurs =>
    (∃ d, ipv4Meaning b = some d ∧ d.header.dst ≠ cfg.routerId ∧
      ∃ ptr route, Ipv4Option.strictSourceRoute ptr route ∈ d.header.options) ∧
    Envelope4 cfg a 16 out x

/- RFC text (verbatim):
RFC 1812 4.3.2.5:
   ICMP error messages SHOULD have their TOS bits set to the same value
   as the TOS bits in the packet that provoked the sending of the ICMP
   error message, unless setting them to that value would cause the ICMP
   error message to be immediately discarded because it could not be
   routed to its destination.  Otherwise, ICMP error messages MUST be
   sent with a normal (i.e., zero) TOS.

RFC 1812 4.2.2.4:
   The Type-of-Service byte in the IP header is divided into three
   sections: the Precedence field (high-order 3 bits), a field that is
   customarily called Type of Service or TOS (next 4 bits), and a
   reserved bit (the low order bit).
-/
/-- The TOS bits of an ICMP error: the provoking packet's, or zero. -/
def ErrorTos4 (orig : Bytes) (out : Ipv4Datagram) : Prop :=
  out.header.tos.toNat / 2 % 16 = v4Tos orig / 2 % 16 ∨ out.header.tos.toNat / 2 % 16 = 0

/- RFC text (verbatim):
RFC 1812 4.3.2.7:
   NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
   ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.

RFC 1812 4.3.2.8:
   A router
   SHOULD also be able to limit the rate at which it sends other sorts
   of ICMP error messages (Destination Unreachable, Redirect, Time
   Exceeded, Parameter Problem).
-/
/-- The router originates an ICMP error for one of `causes` about arrival
`a` and sends it as `wires`: the message `rfc/ip` and RFC 1812 allow for the
cause (`RouterIcmp4`, which carries the RFC 1812 4.3.2.7 restrictions), the
TOS rule, the sending rules, and room in the rate limit. -/
def Error4 (cfg : Config) (st : State) (a : Arrival) (causes : Cause4 → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  ∃ c out x, o = .error4 out ∧ causes c ∧ RouterIcmp4 cfg a c out x ∧
    ErrorTos4 (arr4 a).octets out ∧ Sends4 cfg st a out wires ∧ RateAllows cfg st.errors a.time

/- RFC text (verbatim):
RFC 1812 5.2.2:
   the router MAY respond with an ICMP Parameter
   Problem message
-/
/-- The router may send one of these errors, or nothing. -/
def MayReport4 (cfg : Config) (st : State) (a : Arrival) (causes : Cause4 → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  (o = .nothing ∧ wires = []) ∨ Error4 cfg st a causes o wires

/- RFC text (verbatim):
RFC 1812 5.3.1:
   If the TTL is reduced to zero (or less), the packet MUST be
   discarded, and if the destination is not a multicast address the
   router MUST send an ICMP Time Exceeded message, Code 0 (TTL Exceeded
   in Transit) message to the source.
-/
/-- The router must send one of these errors: it sends nothing only when no
error the rules allow can be sent, because the RFC 1812 4.3.2.7 restrictions
forbid it, the rate limit is spent, memory or the outgoing storage has no
room, or no route leads to the source. -/
def MustReport4 (cfg : Config) (st : State) (a : Arrival) (causes : Cause4 → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  MayReport4 cfg st a causes o wires ∧
  (o = .nothing → ¬ ∃ o' wires', Error4 cfg st a causes o' wires' ∧ Fits cfg st wires')

/- RFC text (verbatim):
RFC 4443 2.4:
   (e) An ICMPv6 error message MUST NOT be originated as a result of
       receiving the following:

RFC 4443 2.4:
   (f) Finally, in order to limit the bandwidth and forwarding costs
       incurred by originating ICMPv6 error messages, an IPv6 node MUST
       limit the rate of ICMPv6 error messages it originates.
-/
/-- The router originates an ICMPv6 error for one of `causes` and sends it:
`rfc/ip`'s `Icmp6ErrorResponse` (which carries the RFC 4443 2.4(e)
restrictions, the source rule of 2.2 and the quote of 2.4(c)), whole, with
room in the rate limit. -/
def Error6 (cfg : Config) (st : State) (a : Arrival) (causes : Icmp6Cause → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  ∃ c out x, o = .error6 out ∧ causes c ∧
    Icmp6ErrorResponse cfg.v6 (nodeAddrs cfg a.port) (arr6 a) c out x ∧
    Sends6 cfg st a out none wires ∧ RateAllows cfg st.errors a.time

/- RFC text (verbatim):
RFC 4443 3.1:
  A Destination Unreachable message SHOULD be generated by a router, or
  by the IPv6 layer in the originating node, in response to a packet
  that cannot be delivered to its destination address for reasons other
  than congestion.
-/
def MayReport6 (cfg : Config) (st : State) (a : Arrival) (causes : Icmp6Cause → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  (o = .nothing ∧ wires = []) ∨ Error6 cfg st a causes o wires

/- RFC text (verbatim):
RFC 4443 3.3:
  If a router receives a packet with a Hop Limit of zero, or if a
  router decrements a packet's Hop Limit to zero, it MUST discard the
  packet and originate an ICMPv6 Time Exceeded message with Code 0 to
  the source of the packet.

RFC 4443 2.4:
  NOTE: THE RESTRICTIONS UNDER (e) AND (f) ABOVE TAKE PRECEDENCE OVER
  ANY REQUIREMENT ELSEWHERE IN THIS DOCUMENT FOR ORIGINATING ICMP ERROR
  MESSAGES.
-/
def MustReport6 (cfg : Config) (st : State) (a : Arrival) (causes : Icmp6Cause → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  MayReport6 cfg st a causes o wires ∧
  (o = .nothing → ¬ ∃ o' wires', Error6 cfg st a causes o' wires' ∧ Fits cfg st wires')

/-! ## IPv4: header validation -/

/- RFC text (verbatim):
RFC 1812 4.2.2.3:
   A router
   MUST NOT drop (refuse to receive or forward) a packet merely because
   one or more of these reserved bits has a non-zero value; i.e., the
   router MUST NOT check the values of thes bits.

RFC 1812 5.2.4.1:
   It is an error for more than one source route option to appear in a
   datagram.  If it receives such a datagram, it SHOULD discard the
   packet and reply with an ICMP Parameter Problem message whose pointer
   points at the beginning of the second source route option.

RFC 1812 4.3.3.5:
   A router MUST generate a Parameter Problem message for any error not
   specifically covered by another ICMP message.

RFC 791 3.2:
  That
  is, it must be careful to send well-formed datagrams, but must accept
  any datagram that it can interpret (e.g., not object to technical
  errors where the meaning is still clear).
-/
/-- The may-reject errors of `rfc/ip` (`Ipv4Error.mandatory = false`) a
router may discard a packet for. Not the reserved flag: RFC 1812 4.2.2.3 and
5.2.5 forbid dropping for it. Not a misaligned fragment: RFC 791 3.2's
alignment is a duty of the fragmenter, a router does not reassemble what it
forwards (5.2.6), and `rfc/ip` defines no Parameter Problem for it, which RFC
1812 4.3.3.5 would require with the discard; RFC 791 3.2 asks the receiver
to accept what it can interpret. The others (a repeated option, two source
routes, nonzero padding) report Parameter Problem with their pointer. -/
def RouterMayDiscardFor : Ipv4Error → Bool
  | .optionDuplicate _ | .twoSourceRoutes _ | .nonzeroPadding _ => true
  | _ => false

/- RFC text (verbatim):
RFC 1812 5.2.2:
   Before a router can process any IP packet, it MUST perform a the
   following basic validity checks on the packet's IP header to ensure
   that the header is meaningful.  If the packet fails any of the
   following tests, it MUST be silently discarded, and the error SHOULD
   be logged.

RFC 792 Parameter Problem Message:
  If the gateway or host processing a datagram finds a problem with
  the header parameters such that it cannot complete processing the
  datagram it must discard the datagram.
-/
/-- The header is bad enough that the router must discard the packet: it
fails the five tests, it was truncated, it breaks a must-reject rule of
`rfc/ip`, or (never, for a header that breaks no must-reject rule) it has no
meaning. -/
def Header4Bad (b : Bytes) : Prop :=
  ¬ Passes5 b ∨ Truncated4 b ∨ (∃ e, Ipv4HasError b e ∧ e.mandatory = true) ∨ ipv4Meaning b = none

/- RFC text (verbatim):
RFC 1812 5.2.4.1:
   If it receives such a datagram, it SHOULD discard the
   packet and reply with an ICMP Parameter Problem message whose pointer
   points at the beginning of the second source route option.
-/
/-- The router may discard the packet for its header. -/
def Header4Discard (b : Bytes) : Prop :=
  Header4Bad b ∨ ∃ e, Ipv4HasError b e ∧ RouterMayDiscardFor e = true

/- RFC text (verbatim):
RFC 1812 5.2.2:
   If the packet passes the second and third tests, the IP header length
   field is at least 4, and both the IP total length field and the
   packet length reported by the Link Layer are at least 16 then,
   despite the above rule, the router MAY respond with an ICMP Parameter
   Problem message, whose pointer points at the IP header length field
   (if it failed the fourth test) or the IP total length field (if it
   failed the fifth test).
-/
/-- The errors a router may send for a packet that fails validation: the
Parameter Problem for header length four or for Total Length short of the
header (`rfc/ip`'s causes, whose conditions are RFC 1812 5.2.2's), and the
one for truncation. -/
def Validation4Causes : Cause4 → Prop
  | .rfc (.headerError .badIhl) | .rfc (.headerError .badTotalLength) | .truncated => True
  | _ => False

/- RFC text (verbatim):
RFC 1812 4.3.3.5:
   A router MUST generate a Parameter Problem message for any error not
   specifically covered by another ICMP message.  The IP header field or
   IP option including the byte indicated by the pointer field MUST be
   included unchanged in the IP header returned with this ICMP message.
-/
/-- The Parameter Problems for the header errors the router may discard a
packet with valid basic fields for. -/
def HeaderCauses4 (b : Bytes) : Cause4 → Prop
  | .rfc (.headerError e) => Ipv4HasError b e ∧ (e.mandatory = true ∨ RouterMayDiscardFor e = true)
  | _ => False

/-! ## IPv4: the local delivery decision -/

/- RFC text (verbatim):
RFC 1812 5.2.3:
   o An unexpired source route option is one whose pointer value does
      not point past the last entry in the source route.  If the packet
      contains an unexpired source route option, the pointer in the
      option is advanced until either the pointer does point past the
      last address in the option or else the next address is not one of
      the router's own addresses.  In the latter (normal) case, the
      packet is forwarded (and not delivered locally) regardless of the
      rules below.

RFC 1812 5.2.4.1:
   If:

   o the destination address in the IP header is one of the addresses of
      the router,

   o the packet contains a Source Route Option, and

   o the pointer in the Source Route Option does not point past the end
      of the option,

   then the next IP Destination Address is the address pointed at by the
   pointer in that option.
-/
/-- Advancing a source route at router `me` (RFC 1812 5.2.3, 5.2.4.1): while
the destination is the router's and the pointer does not point past the
route, `rfc/ip`'s `SourceRouteStep` takes the next address as the
destination and records `me` (the router-id, the address of the unnumbered
outgoing interface, 4.2.2.2). It stops when the pointer points past the
route or the destination is not the router's. -/
inductive SourceRouteAdvance (me : BitVec 32) :
    BitVec 32 → Nat → List (BitVec 32) → BitVec 32 → Nat → List (BitVec 32) → Prop where
  | stop {dst : BitVec 32} {ptr : Nat} {route : List (BitVec 32)} :
      (dst ≠ me ∨ routeLen route < ptr) → SourceRouteAdvance me dst ptr route dst ptr route
  | step {ptr ptr' ptr'' : Nat} {route route' route'' : List (BitVec 32)}
      {dst' dst'' : BitVec 32} :
      ptr ≤ routeLen route → SourceRouteStep me ptr route me dst' ptr' route' →
      SourceRouteAdvance me dst' ptr' route' dst'' ptr'' route'' →
      SourceRouteAdvance me me ptr route dst'' ptr'' route''

/- RFC text (verbatim):
RFC 1812 5.2.4.1:
   A router MUST use the IP Destination Address, not the Ultimate
   Destination Address (the last address in the source route option),
   when determining how to handle a packet.
-/
/-- The first source route option, with its position in the options. A
datagram with more than one is in error (5.2.4.1), and "the effect on routing
of multiple Source Route options is implementation-specific" (RFC 1122
3.2.1.8(c)); the router follows the first. -/
def firstSourceRoute (os : List Ipv4Option) : Option (Nat × Ipv4Option) :=
  match os.findIdx? Ipv4Option.isSourceRoute with
  | some i => (os[i]?).map (i, ·)
  | none => none

/- RFC text (verbatim):
RFC 1812 5.2.3:
   o The packet is delivered locally and not considered for forwarding
      in the following cases:

      - The packet's destination address exactly matches one of the
         router's IP addresses,

      - The packet's destination address is a limited broadcast address
         ({-1, -1}), or

      - The packet's destination is an IP multicast address which is
         never forwarded (such as 224.0.0.1 or 224.0.0.2) and (at least)
         one of the logical interfaces associated with the physical
         interface on which the packet arrived is a member of the
         destination multicast group.

RFC 1812 5.2.3:
   o The packet is passed to the forwarder in all other cases.

RFC 1812 4.2.3.1:
   (2) SHOULD silently discard on receipt (i.e., do not even deliver to
        applications in the router) any packet addressed to 0.0.0.0 or {
        <Network-prefix>, 0 }.  If these packets are not silently
        discarded, they MUST be treated as IP broadcasts (see Section
        [5.3.5]).

RFC 1812 5.3.5.1:
   Limited broadcasts MUST NOT be forwarded.  Limited broadcasts MUST
   NOT be discarded.

RFC 1812 5.3.10:
   A router
   that forwards IP multicast packets is called a multicast router.
-/
/-- Where the local delivery decision sends a datagram. -/
inductive Class4 where
  /-- Delivered to the router. -/
  | local
  /-- Passed to the forwarder, with the IP Destination Address to route on,
  the source route option after advancing it (with its position), and whether
  the destination came from the source route. -/
  | forward (dst : BitVec 32) (sr : Option (Nat × Ipv4Option)) (fromRoute : Bool)
  /-- IP multicast for a group the router has not joined: this router is no
  multicast router, so it neither forwards nor delivers it. -/
  | otherGroup
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.2.3:
   A router MUST determine which of the these three cases
   applies using the following rules.

RFC 1812 5.3.5:
   o 0.0.0.0 is an obsolete form of the limited broadcast address
-/
/-- The local delivery decision of RFC 1812 5.2.3 for this router. Its only
address is the router-id; it knows no directed broadcast (no attached
prefix), so the hybrid cases of directed broadcasts do not arise; 0.0.0.0,
when not discarded, is a limited broadcast; it forwards no multicast, so a
multicast datagram is delivered when it joined the group and goes nowhere
otherwise. A datagram addressed to the router with an unexpired source route
is forwarded to the address the advanced route names, unless the route ends
at the router. -/
def Classify4 (cfg : Config) (d : Ipv4Datagram) : Class4 → Prop
  | .local =>
    (d.header.dst = cfg.routerId ∧
      ∀ i s, firstSourceRoute d.header.options = some (i, s) →
        ∀ ptr route, (s = .looseSourceRoute ptr route ∨ s = .strictSourceRoute ptr route) →
          ∃ ptr' route', SourceRouteAdvance cfg.routerId cfg.routerId ptr route cfg.routerId ptr' route') ∨
    v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
    (v4IsMulticast d.header.dst ∧ d.header.dst ∈ cfg.groups4)
  | .forward dst sr fromRoute =>
    (d.header.dst ≠ cfg.routerId ∧ ¬ v4IsLimitedBroadcast d.header.dst ∧
      ¬ v4IsZeroBroadcast d.header.dst ∧ ¬ v4IsMulticast d.header.dst ∧
      dst = d.header.dst ∧ sr = firstSourceRoute d.header.options ∧ fromRoute = false) ∨
    (d.header.dst = cfg.routerId ∧ dst ≠ cfg.routerId ∧ fromRoute = true ∧
      ∃ i ptr route ptr' route',
        (firstSourceRoute d.header.options = some (i, .looseSourceRoute ptr route) ∧
          SourceRouteAdvance cfg.routerId cfg.routerId ptr route dst ptr' route' ∧
          sr = some (i, .looseSourceRoute ptr' route')) ∨
        (firstSourceRoute d.header.options = some (i, .strictSourceRoute ptr route) ∧
          SourceRouteAdvance cfg.routerId cfg.routerId ptr route dst ptr' route' ∧
          sr = some (i, .strictSourceRoute ptr' route')))
  | .otherGroup => v4IsMulticast d.header.dst ∧ d.header.dst ∉ cfg.groups4


end FictionetSpec.Router

end
