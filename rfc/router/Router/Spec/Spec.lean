import Router.Spec.Spec.Icmp

section

namespace FictionetSpec.Router

open FictionetSpec.Ip

/-! ## IPv4: forwarding -/

/- RFC text (verbatim):
RFC 1812 5.3.7:
   An IP source address is invalid if it is a special IP address, as
   defined in 4.2.2.11 or 5.3.7, or is not a unicast address.

   An IP destination address is invalid if it is among those defined as
   illegal destinations in 4.2.3.1, or is a Class E address (except
   255.255.255.255).

RFC 1812 5.3.7:
   A router SHOULD NOT forward any packet that has an invalid IP source
   address or a source address on network 0.  A router SHOULD NOT
   forward, except over a loopback interface, any packet that has a
   source address on network 127.

RFC 1812 5.3.7:
   A router SHOULD NOT forward any packet that has an invalid IP
   destination address or a destination address on network 0.  A router
   SHOULD NOT forward, except over a loopback interface, any packet that
   has a destination address on network 127.
-/
/-- A martian (RFC 1812 5.3.7): a source on network 0 or 127, a limited
broadcast, multicast or Class E source (4.2.2.11's special addresses, and
those that are not unicast; the router knows no directed broadcast); a
destination on network 0 or 127, or Class E. -/
def Martian4 (d : Ipv4Datagram) (dst : BitVec 32) : Prop :=
  let s := d.header.src
  v4IsThisNetwork s ∨ v4IsLoopback s ∨ v4IsLimitedBroadcast s ∨ v4IsMulticast s ∨ v4IsClassE s ∨
  v4IsThisNetwork dst ∨ v4IsLoopback dst ∨ v4IsClassE dst

/- RFC text (verbatim):
RFC 1812 5.3.13.1:
   Unrecognized IP options in forwarded
   packets MUST be passed through unchanged.

RFC 1812 5.3.13.3:
   If the Stream Identifier option is present
   in a packet forwarded by the router, the option MUST be ignored and
   passed through unchanged.

RFC 1812 5.3.13.5:
   Routers MUST support the Record Route option in forwarded packets.

RFC 1812 5.3.13.6:
   Routers MUST support the timestamp option in forwarded packets.  A
   timestamp value MUST follow the rules given [INTRO:2].

   If the flags field = 3 (timestamp and prespecified address), the
   router MUST add its timestamp if the next prespecified address
   matches any of the router's IP addresses.

RFC 1812 5.3.13:
   No requirement listed below should be construed
   as requiring a router to insert its address into an option that has
   no remaining slot to insert it into.

RFC 1812 4.2.2.2:
   When a router inserts its address into such an
   option, it MUST use the IP address of the logical interface on which
   the packet is being sent.  Where this rule cannot be obeyed because
   the output interface has no IP address (i.e., is an unnumbered
   interface), the router MUST instead insert its router-id.
-/
/-- The options of a forwarded datagram, position by position (RFC 1812
5.3.13; the steps are `rfc/ip`'s): the source route followed (at position
`i` of `sr`) becomes the advanced one; Record Route records the router-id
(`RecordRouteStep`) unless the switch passes it through; Timestamp is stamped
(`TimestampStep`, with a time that follows RFC 1122 3.2.2.8, `StandardTime`,
`TimestampValue`) unless the switch passes flags 0 and 1 through; every other
option, recognized or not, is unchanged. -/
def RouterForwardedOptions (sw : Switches) (me : BitVec 32) (stamp : Option Nat)
    (clockMs : Nat) (sr : Option (Nat × Ipv4Option)) (before after : List Ipv4Option) : Prop :=
  before.length = after.length ∧
  ∀ (i : Nat) (op op' : Ipv4Option), before[i]? = some op → after[i]? = some op' →
    match sr with
    | some (k, s) =>
      if i = k then op' = s
      else RouterOptionStep sw me stamp clockMs op op'
    | none => RouterOptionStep sw me stamp clockMs op op'
where
  /-- One option that is not the source route being followed. -/
  RouterOptionStep (sw : Switches) (me : BitVec 32) (stamp : Option Nat) (clockMs : Nat)
      (op op' : Ipv4Option) : Prop :=
    match op with
    | .recordRoute ptr route =>
      if sw.recordRouteIgnore then op' = op
      else ∃ ptr' route', op' = .recordRoute ptr' route' ∧ RecordRouteStep ptr route me ptr' route'
    | .timestamp ptr oflw flag area =>
      if sw.timestampIgnore ∧ (flag = 0 ∨ flag = 1) then op' = op
      else ∃ ptr' oflw' area' ts, op' = .timestamp ptr' oflw' flag area' ∧
        StandardTime clockMs stamp ∧ TimestampValue stamp ts ∧
        TimestampStep ptr oflw flag area me ts ptr' oflw' area'
    | _ => op' = op

/- RFC text (verbatim):
RFC 791 3.1:
  If the timestamp data area is already full (the pointer exceeds
  the length) the datagram is forwarded without inserting the
  timestamp, but the overflow count is incremented by one.

RFC 791 3.1:
  If there is some room but not enough room for a full timestamp
  to be inserted, or the overflow count itself overflows, the
  original datagram is considered to be in error and is discarded.
  In either case an ICMP parameter problem message may be sent to
  the source host [3].
-/
/-- A Timestamp option the router processes is full and its overflow count
is already 15, so incrementing it overflows and the datagram is in error. -/
def TimestampOverflows (sw : Switches) (d : Ipv4Datagram) : Prop :=
  ∃ ptr oflw flag area, Ipv4Option.timestamp ptr oflw flag area ∈ d.header.options ∧
    ¬ (sw.timestampIgnore ∧ (flag = 0 ∨ flag = 1)) ∧ area.length + 4 < ptr ∧ oflw.toNat = 15

/- RFC text (verbatim):
RFC 791 3.2:
  Checksum

  The internet header checksum is recomputed if the internet header is
  changed.  For example, a reduction of the time to live, additions or
  changes to internet options, or due to fragmentation.

RFC 1812 5.2.5:
     Routers MUST ignore and MUST pass through unchanged the values of
     these reserved bits.  If a router fragments a packet, it MUST copy
     these bits into each fragment.

RFC 1812 5.2.1:
   (4) More generally, when a packet is delivered locally to the router,
        its IP header MUST NOT be modified in any way (except that a
        router may be required to insert a timestamp into any Timestamp
        options in the IP header).
-/
/-- The datagram the forwarder sends: the received one with the TTL
decreased (`Ipv4TtlForward`, no residence time known), the IP Destination
Address, the processed options (`RouterForwardedOptions`) and a new checksum;
every other field and the data unchanged (the TOS octet and the reserved
flag included). -/
def Forwarded4 (cfg : Config) (dec : Decision) (d : Ipv4Datagram) (dst : BitVec 32)
    (sr : Option (Nat × Ipv4Option)) (d' : Ipv4Datagram) : Prop :=
  Ipv4TtlForward none d d' ∧
  RouterForwardedOptions cfg.switches cfg.routerId dec.stamp dec.clockMs sr d.header.options
    d'.header.options ∧
  d'.payload = d.payload ∧
  d'.header = { d.header with dst := dst, ttl := d'.header.ttl, options := d'.header.options,
                              checksum := d'.header.checksum }

/- RFC text (verbatim):
RFC 791 3.1:
  Header Checksum:  16 bits

  A checksum on the header only.  Since some header fields change
  (e.g., time to live), this is recomputed and verified at each point
  that the internet header is processed.
-/
/-- `b` with its header checksum recomputed. -/
def rechecksum4 (b : Bytes) : Bytes :=
  withChecksum (b.take (v4HeaderLen b)) 10 ++ b.drop (v4HeaderLen b)

/- RFC text (verbatim):
RFC 1812 5.2.5:
     If a router fragments a packet, it MUST copy
     these bits into each fragment.
-/
/-- The octets `b` with the reserved flag set to `r` and the checksum
recomputed. -/
def withReserved (r : Bool) (b : Bytes) : Bytes :=
  if r then rechecksum4 (overwrite b 6 [b.getD 6 0 ||| 128]) else b

/- RFC text (verbatim):
RFC 1812 5.2.1.2:
   (9) The forwarder performs any necessary IP fragmentation, as
        described in Section [4.2.2.7].  Since this step occurs after
        outbound interface selection (step 5), all fragments of the same
        datagram will be transmitted out the same interface.

RFC 1812 5.2.6:
   A router MUST NOT reassemble any datagram before forwarding it.

RFC 1812 5.2.5:
     If a router fragments a packet, it MUST copy
     these bits into each fragment.
-/
/-- The octets the forwarder puts on port `p` for the forwarded datagram
`d'`: when it fits the link MTU, one packet that means `d'` exactly, whose
checksum is the one RFC 791 defines; otherwise, when DF is clear, the
fragments `rfc/ip`'s `Ipv4Fragmentation` allows, each with the received
reserved flag copied in. -/
def Out4 (cfg : Config) (p : Nat) (d' : Ipv4Datagram) (wires : List (Nat × Bytes)) : Prop :=
  ∃ pc, cfg.port p = some pc ∧
    if d'.header.totalLength.toNat ≤ pc.mtu then
      ∃ w, wires = [(p, w)] ∧ ipv4Meaning w = some d' ∧ w.length = v4TotalLength w ∧
        w.take (v4HeaderLen w) = withChecksum (w.take (v4HeaderLen w)) 10
    else
      d'.header.df = false ∧
      ∃ fs bs, Ipv4Fragmentation pc.mtu { d' with header := { d'.header with reservedFlag := false } } fs ∧
        List.Forall₂ Ipv4Encodes fs bs ∧ wires = bs.map (fun w => (p, withReserved d'.header.reservedFlag w))

/- RFC text (verbatim):
RFC 791 3.1:
  Fragment Offset:  13 bits

    This field indicates where in the datagram this fragment belongs.

    The fragment offset is measured in units of 8 octets (64 bits).  The
    first fragment has offset zero.

RFC 791 3.2:
  (3)  NFB <- (MTU-IHL*4)/8;
  (4)  Attach the first NFB*8 data octets;

RFC 791 3.2:
             FO <- OFO + NFB;  MF <- OMF;  Recompute Checksum;
-/
/-- RFC 791's procedure would give a part of `d'` a Fragment Offset past 8,191,
the greatest its 13 bits hold. While what is left after `n` parts of NFB blocks
exceeds the MTU, another is cut off and the rest starts NFB blocks later. Every
part's header is as long as that of `d'`: No Operation may stand for an option
that is not copied.

`Ipv4Fragmentation` alone would allow more: it takes smaller parts too, and some
of these datagrams have such parts with an offset each. A router need not look
for them. -/
def PartHasNoOffset (mtu : Nat) (d' : Ipv4Datagram) : Prop :=
  let nfb := (mtu - d'.header.ihl.toNat * 4) / 8
  ∃ n, mtu + n * (nfb * 8) < d'.header.totalLength.toNat ∧
    8191 < d'.header.fragmentOffset.toNat + (n + 1) * nfb

/- RFC text (verbatim):
RFC 1812 5.2.1.2:
   (6) The forwarder verifies that forwarding the packet is permitted.
        The source and destination addresses should be valid, as
        described in Section [5.3.7] and Section [5.3.4] If the router
        supports administrative constraints on forwarding, such as those
        described in Section [5.3.9], those constraints must be
        satisfied.

   (7) The forwarder decrements (by at least one) and checks the
        packet's TTL, as described in Section [5.3.1].

RFC 1812 5.3.4:
   A router MUST NOT forward any packet that the router received as a
   Link Layer broadcast, unless it is directed to an IP Multicast
   address.  In this latter case, one would presume that link layer
   broadcast was used due to the lack of an effective multicast service.

   A router MUST NOT forward any packet which the router received as a
   Link Layer multicast unless the packet's destination address is an IP
   multicast address.

RFC 1812 5.3.8:
   If this
   filtering is enabled, the router MUST silently discard a packet if
   the interface on which the packet was received is not the interface
   on which a packet would be forwarded to reach the address contained
   in the source address.

RFC 1812 4.3.3.1:
   If a router cannot forward a packet because it has no routes at all
   (including no default route) to the destination specified in the
   packet, then the router MUST generate a Destination Unreachable, Code
   0 (Network Unreachable) ICMP message.

RFC 1812 5.2.4.3:
     If, after application of the pruning rules, the set of routes is
     empty (i.e., no routes were found), the packet MUST be discarded
     and an appropriate ICMP error generated (ICMP Bad Source Route if
     the IP Destination Address came from a source route option;
     otherwise, whichever of ICMP Destination Host Unreachable or
     Destination Network Unreachable is appropriate, as described in
     Section [4.3.3.1]).

RFC 1812 5.2.4.3:
      If the packet contains an SSRR, the router MUST discard the packet
      and reply with an ICMP Bad Source Route error.

RFC 1812 5.3.1:
   When a router forwards a packet, it MUST reduce the TTL by at least
   one.  If it holds a packet for more than one second, it MAY decrement
   the TTL by one for each second.

   If the TTL is reduced to zero (or less), the packet MUST be
   discarded, and if the destination is not a multicast address the
   router MUST send an ICMP Time Exceeded message, Code 0 (TTL Exceeded
   in Transit) message to the source.  Note that a router MUST NOT
   discard an IP unicast or broadcast packet with a non-zero TTL merely
   because it can predict that another router on the path to the
   packet's final destination will decrement the TTL to zero.

RFC 1812 5.2.7.3:
   A router MUST generate a Time Exceeded message Code 0 (In Transit)
   when it discards a packet due to an expired TTL field.

RFC 1191 4:
  When a router is unable to forward a datagram because it exceeds the
  MTU of the next-hop network and its Don't Fragment bit is set, the
  router is required to return an ICMP Destination Unreachable message
  to the source of the datagram, with the Code indicating
  "fragmentation needed and DF set".

RFC 1812 5.3.13.4:
   A router MAY implement a configuration option that, when
   enabled, causes all source-routed packets to be discarded.

RFC 1812 5.2.7.1:
   13 = Communication Administratively Prohibited - generated if a
        router cannot forward a packet due to administrative filtering;
-/
/-- What the forwarder may do with valid datagram `d` from arrival `a`, sent
on toward IP Destination Address `dst` with source route `sr` (`fromRoute`
when `dst` came from it). Each discard has its condition; forwarding needs
none of the conditions that require a discard to hold. A discard for
congestion is decided by `Arrives`, which knows the storage.

* `.address`: received as a link-layer broadcast or multicast (5.3.4), a
  martian with the checks on (5.3.7), or failing source validation when it is
  enabled (5.3.8). Silent, but for a martian, which may be answered with code
  13 (administrative filtering).
* `.sourceRoute`: the discard-all switch with a source route (5.3.13.4), with
  code 5 or 13 allowed; a strict source route in a packet not addressed to the
  router (5.2.2, a SHOULD), with its Parameter Problem allowed; a strict source
  route whose next address is not adjacent (5.2.4.3), with Bad Source Route
  required.
* `.noRoute`: no port at all for `dst`, with Destination Unreachable code 0
  required, Bad Source Route instead when `dst` came from a source route.
* `.ttl`: the TTL expires (`Ipv4TtlExpires`), with Time Exceeded required.
* `.header`: a processed Timestamp option overflows, with its Parameter
  Problem required (4.3.3.5).
* `.tooBig`: the forwarded datagram exceeds the link MTU, either with DF set,
  with code 4 carrying that MTU required, or with DF clear and a part that
  would have no Fragment Offset (`PartHasNoOffset`). The second is silent.
* `.forward`: none of those, a port the routing rules allow, the datagram as
  `Forwarded4` makes it, put on that port as `Out4` says. -/
def Forward4 (cfg : Config) (st : State) (a : Arrival) (d : Ipv4Datagram) (dst : BitVec 32)
    (sr : Option (Nat × Ipv4Option)) (fromRoute : Bool) (dec : Decision)
    (p : Nat) (wires : List (Nat × Bytes)) : Prop :=
  let sw := cfg.switches
  let linkGroup := a.link != .unicast
  let srcBad := sw.sourceValidation = true ∧ ¬ NextHop4 cfg d.header.src a.port
  let groupDst := v4IsLimitedBroadcast dst ∨ v4IsZeroBroadcast dst ∨ v4IsMulticast dst
  let martian := sw.martianChecks = true ∧ Martian4 d dst
  let srPresent := (firstSourceRoute d.header.options).isSome
  let strictNotAdjacent := (∃ i ptr route, sr = some (i, .strictSourceRoute ptr route)) ∧
    adjacent4 cfg dst = []
  let noRoute := nextHops4 cfg dst = []
  let expired := Ipv4TtlExpires none d
  let overflow := TimestampOverflows sw d
  let none' := dec.origin = .nothing ∧ dec.originated = []
  match dec.fate with
  | .discard .address =>
    (linkGroup = true ∧ none') ∨ (srcBad ∧ none') ∨ (groupDst ∧ none') ∨
    (martian ∧ MayReport4 cfg st a (· = .rfc .commProhibited) dec.origin dec.originated)
  | .discard .sourceRoute =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧
    ((sw.sourceRouteDiscard = true ∧ srPresent = true ∧
      MayReport4 cfg st a (fun c => c = .rfc .sourceRouteFailed ∨ c = .rfc .commProhibited)
        dec.origin dec.originated) ∨
     (d.header.dst ≠ cfg.routerId ∧ (∃ ptr route, Ipv4Option.strictSourceRoute ptr route ∈ d.header.options) ∧
      MayReport4 cfg st a (· = .strictNotOurs) dec.origin dec.originated) ∨
     (strictNotAdjacent ∧ MustReport4 cfg st a (· = .rfc .sourceRouteFailed) dec.origin dec.originated))
  | .discard .noRoute =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧ noRoute ∧
    MustReport4 cfg st a (· = .rfc (if fromRoute then .sourceRouteFailed else .netUnreachable))
      dec.origin dec.originated
  | .discard .ttl =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧ expired ∧
    MustReport4 cfg st a (fun c => ∃ k, c = .rfc (.ttlExpired k)) dec.origin dec.originated
  | .discard .header =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧ overflow ∧
    MustReport4 cfg st a (· = .rfc .timestampOverflow) dec.origin dec.originated
  | .discard .tooBig =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧
    ∃ d' pc, Forwarded4 cfg dec d dst sr d' ∧ NextHop4 cfg dst p ∧ cfg.port p = some pc ∧
      pc.mtu < d'.header.totalLength.toNat ∧
      ((d.header.df = true ∧
        MustReport4 cfg st a (· = .rfc (.fragNeeded pc.mtu)) dec.origin dec.originated) ∨
       (d.header.df = false ∧ PartHasNoOffset pc.mtu d' ∧ none'))
  | .forward =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧
    ¬ (sw.sourceRouteDiscard = true ∧ srPresent = true) ∧
    ¬ strictNotAdjacent ∧ ¬ noRoute ∧ ¬ expired ∧ ¬ overflow ∧ none' ∧
    NextHop4 cfg dst p ∧ ∃ d', Forwarded4 cfg dec d dst sr d' ∧ Out4 cfg p d' wires
  | _ => False

/-! ## IPv4: delivery to the router -/

/- RFC text (verbatim):
RFC 1812 4.2.2.11:
         Incoming datagrams with a source address of { 0, 0 } which are
         received for local delivery (see Section [5.2.3]), MUST be
         accepted if the router implements the associated protocol and
         that protocol clearly defines appropriate action to be taken.
         Otherwise, a router MUST silently discard any locally-delivered
         datagram whose source address is { 0, 0 }.

RFC 1812 4.2.2.11:
   A router MUST silently discard any received datagram containing an IP
   source address that is invalid by the rules of this section.

RFC 1812 5.3.4:
   A router SHOULD silently discard a packet that is received via a Link
   Layer broadcast but does not specify an IP multicast or IP broadcast
   destination address.

RFC 1812 4.2.3.1:
   (2) SHOULD silently discard on receipt (i.e., do not even deliver to
        applications in the router) any packet addressed to 0.0.0.0 or {
        <Network-prefix>, 0 }.

RFC 1812 4.3.3.6:
   A router MUST implement an ICMP Echo server function that receives
   Echo Requests sent to the router, and sends corresponding Echo
   Replies.  A router MUST be prepared to receive, reassemble and echo
   an ICMP Echo Request datagram at least as the maximum of 576 and the
   MTUs of all the connected networks.

   The Echo server function MAY choose not to respond to ICMP echo
   requests addressed to IP broadcast or IP multicast addresses.

RFC 1812 4.3.3.6:
   The IP source address in an ICMP Echo Reply MUST be the same as the
   specific-destination address of the corresponding ICMP Echo Request
   message.

   Data received in an ICMP Echo Request MUST be entirely included in
   the resulting Echo Reply.

RFC 1812 4.3.3.6:
   If a Source Route option is received in an ICMP Echo Request, the
   return route MUST be reversed and used as a Source Route option for
   the Echo Reply message, unless the router is aware of policy that
   would prevent the delivery of the message.

RFC 1812 4.3.2.5:
   An ICMP reply message MUST have its IP Precedence field set to the
   same value as the IP Precedence field in the ICMP request that
   provoked the reply.

RFC 1812 4.2.2.11:
   The term specific-destination address means the equivalent local IP
   address of the host.  The specific-destination address is defined to
   be the destination address in the IP header unless the header
   contains a broadcast or multicast address, in which case the
   specific-destination is an IP address assigned to the physical
   interface on which the datagram arrived.
-/
/-- A whole ICMP Echo Request (protocol 1, offset zero, no more fragments):
the Echo server answers it; a fragment goes to reassembly first, which is
`rfc/ip`'s host rules. -/
def EchoRequest4 (d : Ipv4Datagram) : Prop :=
  d.header.protocol.toNat = 1 ∧ Ipv4Whole d ∧ ChecksumVerifies d.payload ∧
    ∃ c id sq data, icmp4Meaning d.payload = some (.echo c id sq data)

/- RFC text (verbatim):
RFC 1812 4.3.3.6:
   A router MUST implement an ICMP Echo server function that receives
   Echo Requests sent to the router, and sends corresponding Echo
   Replies.
-/
/-- An Echo Reply to `d` sent as `wires`: `rfc/ip`'s `EchoReplyFor` with the
router-id as the specific destination (an unnumbered interface has no other
address) and the full data (the router fragments, 4.2.2.7), the request's
precedence, and the sending rules. -/
def Reply4 (cfg : Config) (st : State) (a : Arrival) (d : Ipv4Datagram) (o : Originated)
    (wires : List (Nat × Bytes)) : Prop :=
  ∃ out, o = .reply4 out ∧ EchoReplyFor cfg.routerId none d out ∧
    out.header.tos.toNat / 32 = d.header.tos.toNat / 32 ∧ Sends4 cfg st a out wires

/- RFC text (verbatim):
RFC 1122 3.2.2.1:
  A host SHOULD generate Destination Unreachable messages with
  code:

  2 (Protocol Unreachable), when the designated transport
  protocol is not supported; or
-/
/-- What the router may do with datagram `d` delivered to it: `.deliver`,
answering a whole Echo Request with the Echo Reply (required, except to a
broadcast or multicast destination) and allowed to answer another protocol
with Protocol Unreachable; or `.discard .address`, silently, when the source
is invalid or {0, 0} (required: delivery is then not allowed), when it came
as a link-layer broadcast to an address that is not broadcast or multicast,
or when it is for 0.0.0.0. -/
def Local4 (cfg : Config) (st : State) (a : Arrival) (d : Ipv4Datagram) (dec : Decision) : Prop :=
  let src := d.header.src
  let dst := d.header.dst
  let badSource := Ipv4SourceInvalid (host4 cfg) true src ∨ src.toNat = 0
  let groupDst := v4IsLimitedBroadcast dst ∨ v4IsZeroBroadcast dst ∨ v4IsMulticast dst
  match dec.fate with
  | .deliver =>
    ¬ badSource ∧
    (EchoRequest4 d → Reply4 cfg st a d dec.origin dec.originated ∨
      (dec.origin = .nothing ∧ dec.originated = [] ∧
        (groupDst ∨ ¬ ∃ o w, Reply4 cfg st a d o w ∧ Fits cfg st w))) ∧
    (¬ EchoRequest4 d →
      (d.header.protocol.toNat = 1 → dec.origin = .nothing ∧ dec.originated = []) ∧
      (d.header.protocol.toNat ≠ 1 → MayReport4 cfg st a (· = .rfc .protocolUnreachable) dec.origin dec.originated))
  | .discard .address =>
    (badSource ∨ (a.link = .broadcast ∧ ¬ groupDst) ∨ v4IsZeroBroadcast dst) ∧
    dec.origin = .nothing ∧ dec.originated = []
  | _ => False

/- RFC text (verbatim):
RFC 1812 5.2.1:
   (1) A router MUST verify the IP header, as described in section
        [5.2.2], before performing any actions based on the contents of
        the header.  This allows the router to detect and discard bad
        packets before the expenditure of other resources.

RFC 1812 5.2.1:
   (3) The router cannot check and decrement the TTL before checking
        whether the packet should be delivered to the router itself, for
        reasons mentioned in Section [4.2.2.9].

RFC 1812 4.2.2.9:
   Note in particular that a router MUST NOT check the TTL of a packet
   except when forwarding it.

RFC 1812 4.2.2.9:
   A router MUST NOT discard a datagram just because it was received
   with TTL equal to zero or one; if it is to the router and otherwise
   valid, the router MUST attempt to receive it.
-/
/-- The IPv4 rules for arrival `a` (`a.octets` with version 4): a header the
router may discard is discarded, with the errors RFC 1812 5.2.2 allows for
one that fails validation and the Parameter Problem RFC 1812 4.3.3.5
requires for any other header error; a valid datagram goes where the local
delivery decision sends it: to `Local4`, to `Forward4` on a port `p`
(`congestion` and evictions are `Arrives`'s), or, for a group the router has
not joined, nowhere (silently, RFC 1812 4.3.2.7: no error about IP
multicast). `p` and `wires` are the port and packets the forwarder chose. -/
def Ipv4Rules (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) : Prop :=
  let b := a.octets
  (dec.fate = .discard .header ∧ Header4Discard b ∧
    (Passes5 b ∧ ¬ Truncated4 b → MustReport4 cfg st a (HeaderCauses4 b) dec.origin dec.originated) ∧
    (¬ (Passes5 b ∧ ¬ Truncated4 b) → MayReport4 cfg st a Validation4Causes dec.origin dec.originated)) ∨
  (¬ Header4Bad b ∧ ∃ d, ipv4Meaning b = some d ∧
    ((Classify4 cfg d .local ∧ Local4 cfg st a d dec) ∨
     (∃ dst sr fromRoute, Classify4 cfg d (.forward dst sr fromRoute) ∧
       Forward4 cfg st a d dst sr fromRoute dec p wires) ∨
     (Classify4 cfg d .otherGroup ∧ dec.fate = .discard .address ∧
       dec.origin = .nothing ∧ dec.originated = [])))

/-! ## IPv6 -/

/- RFC text (verbatim):
RFC 4291 2.5.6:
  Routers must not forward any packets with Link-Local source or
  destination addresses to other links.

RFC 4443 3.1:
  One specific case in which a Destination Unreachable message is sent
  with a code 3 is in response to a packet received by a router from a
  point-to-point link, destined to an address within a subnet assigned
  to that same link (other than one of the receiving router's own
  addresses).  In such a case, the packet MUST NOT be forwarded back
  onto the arrival link.
-/
/-- The outgoing link `p` for a packet that arrived on `arrival`, as `rfc/ip`
reads it: its MTU; each port is a link of its own, so leaving by another port
leaves the link (scope 2) and the interface (scope 1), while the router's
links form one zone for every larger scope; every link is point-to-point,
with no subnet assigned (the interfaces are unnumbered); the router's own
addresses. -/
def outLink6 (cfg : Config) (arrival p : Nat) (pc : PortConfig) : Ipv6OutLink where
  mtu := pc.mtu
  leavesZone s := s == 1 || (s == 2 && p != arrival)
  arrivalPointToPoint := true
  sameAsArrival := p == arrival
  destinationOnArrivalSubnet _ := false
  ownAddress a := a == cfg.address6 || cfg.ports.any (·.linkLocal6 == a)

/- RFC text (verbatim):
RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.

RFC 8200 4.2:
  10 - discard the packet and, regardless of whether or not the
       packet's Destination Address was a multicast address, send an
       ICMP Parameter Problem, Code 2, message to the packet's
       Source Address, pointing to the unrecognized Option Type.

RFC 4443 3.4:
  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
/-- The report for discarding `b` with header error `e`: required when
`rfc/ip`'s `Ipv6Error.AllowedReport` does not allow silence, allowed
otherwise when the error has a Parameter Problem. -/
def HeaderReport6 (cfg : Config) (st : State) (a : Arrival) (e : Ipv6Error) (dec : Decision) : Prop :=
  let mc := v6IsMulticast (v6Dst a.octets)
  (e.AllowedReport mc .silent →
    (dec.origin = .nothing ∧ dec.originated = []) ∨
    (e.AllowedReport mc e.report ∧ Error6 cfg st a (· = .headerError e) dec.origin dec.originated)) ∧
  (¬ e.AllowedReport mc .silent → MustReport6 cfg st a (· = .headerError e) dec.origin dec.originated)

/- RFC text (verbatim):
RFC 4443 4.1:
  Every node MUST implement an ICMPv6 Echo responder function that
  receives Echo Requests and originates corresponding Echo Replies.

RFC 4443 4.2:
  An Echo Reply SHOULD be sent in response to an Echo Request message
  sent to an IPv6 multicast or anycast address.

RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.
-/
/-- What the router may do with IPv6 packet `b` addressed to it: discard it
for a must-reject error, with the report `HeaderReport6` gives; discard it
when its source breaks a sender rule (`Ipv6HostDelivery`); or deliver it,
answering an ICMPv6 Echo Request with the Echo Reply (`Icmp6EchoReplyFor`,
required except to a multicast destination). -/
def Local6 (cfg : Config) (st : State) (a : Arrival) (dec : Decision) : Prop :=
  let b := a.octets
  let n := nodeAddrs cfg a.port
  let src := BitVec.ofNat 128 (v6Src b)
  let dst := BitVec.ofNat 128 (v6Dst b)
  let echo := ∃ p, ipv6Meaning cfg.v6 b = some p ∧ (∃ off, p.tail = .upper nhIcmpv6 off) ∧
    Icmp6ChecksumVerifies src dst p.body ∧
    ∃ c id sq data, icmp6Meaning p.body = some (.echoRequest c id sq data)
  let reply := fun (o : Originated) (w : List (Nat × Bytes)) => ∃ p out ident,
    ipv6Meaning cfg.v6 b = some p ∧ o = .reply6 out ident ∧
    Icmp6EchoReplyFor cfg.v6 n src dst p.body out ∧ Sends6 cfg st a out ident w
  match dec.fate with
  | .discard .header => ∃ e, Ipv6HasError cfg.v6 b e ∧ e.mandatory = true ∧ HeaderReport6 cfg st a e dec
  | .discard .address =>
    (∃ p, ipv6Meaning cfg.v6 b = some p ∧ Ipv6HostDelivery n true p.header false) ∧
    dec.origin = .nothing ∧ dec.originated = []
  | .deliver =>
    ¬ Ipv6MustReject cfg.v6 b ∧ ¬ Ipv6SourceInvalid true src ∧
    (echo → reply dec.origin dec.originated ∨
      (dec.origin = .nothing ∧ dec.originated = [] ∧
        (v6IsMulticast dst.toNat = true ∨ ¬ ∃ o w, reply o w ∧ Fits cfg st w))) ∧
    (¬ echo → dec.origin = .nothing ∧ dec.originated = [])
  | _ => False

/- RFC text (verbatim):
RFC 4443 3.1:
  A Destination Unreachable message SHOULD be generated by a router, or
  by the IPv6 layer in the originating node, in response to a packet
  that cannot be delivered to its destination address for reasons other
  than congestion.

RFC 4443 3.1:
  If the reason for the failure to deliver is that the destination is
  beyond the scope of the source address, the Code field is set to 2.

RFC 4443 3.2:
  A Packet Too Big MUST be sent by a router in response to a packet
  that it cannot forward because the packet is larger than the MTU of
  the outgoing link.

RFC 4443 3.3:
  If a router receives a packet with a Hop Limit of zero, or if a
  router decrements a packet's Hop Limit to zero, it MUST discard the
  packet and originate an ICMPv6 Time Exceeded message with Code 0 to
  the source of the packet.

RFC 8200 4.2:
  10 - discard the packet and, regardless of whether or not the
       packet's Destination Address was a multicast address, send an
       ICMP Parameter Problem, Code 2, message to the packet's
       Source Address, pointing to the unrecognized Option Type.

RFC 4443 2.4:
  (e.3) A packet destined to an IPv6 multicast address.  (There are
        two exceptions to this rule: (1) the Packet Too Big Message
        (Section 3.2) to allow Path MTU discovery to work for IPv6
        multicast, and (2) the Parameter Problem Message, Code 2
        (Section 3.4) reporting an unrecognized IPv6 option (see
        Section 4.2 of [IPv6]) that has the Option Type highest-
        order two bits set to 10).

RFC 4291 2.7:
  Interface-Local scope spans only a single interface on a node
  and is useful only for loopback transmission of multicast.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.
-/
/-- What the router may do with IPv6 packet `b` it does not deliver to
itself, on port `p`: `rfc/ip`'s `Ipv6Forward` decides the outcome on the
outgoing link (Hop Limit, size, header errors in what a transit router reads,
the RFC 4291 address rules) and the reports follow it: Time Exceeded and
Packet Too Big required, header errors as `HeaderReport6` says, code 2 for a
link-local source sent beyond its link and code 3 allowed. Multicast is not
forwarded (no multicast routing), though multicast packets with transit
Hop-by-Hop header errors are still reported per RFC 8200 4.2 and RFC 4443
2.4(e.3). A packet to a group of scope 0 or 1 is dropped in silence, whatever
its headers hold: of scope 0 "it must be silently dropped" (RFC 4291 2.7), and one
of scope 1 from another node must be discarded by RFC Editor erratum 3480 on that
section (Verified). With no route, the packet is discarded, Destination Unreachable code 0 allowed. -/
def Forward6 (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) : Prop :=
  let b := a.octets
  let dst := BitVec.ofNat 128 (v6Dst b)
  let none' := dec.origin = .nothing ∧ dec.originated = []
  let transitErrs := ipv6TransitErrors cfg.v6 cfg.inspectHopByHop b
  if dst.toNat = v6Unspecified ∨ dst.toNat = v6Loopback ∨
     (v6IsMulticast dst.toNat = true ∧
       (v6MulticastScope dst.toNat = 0 ∨ v6MulticastScope dst.toNat = 1)) then
    dec.fate = .discard .address ∧ none'
  else if transitErrs ≠ [] then
    dec.fate = .discard .header ∧ ∃ e ∈ transitErrs, HeaderReport6 cfg st a e dec
  else if v6IsMulticast dst.toNat = true ∨ v6IsLinkLocal dst.toNat = true then
    dec.fate = .discard .address ∧ none'
  else if nextHops6 cfg dst = [] then
    dec.fate = .discard .noRoute ∧
      MayReport6 cfg st a
        (if v6IsLinkLocal (v6Src b) = true then (· = .beyondScope) else (· = .noRoute))
        dec.origin dec.originated
  else
    p ∈ nextHops6 cfg dst ∧ ∃ pc, cfg.port p = some pc ∧
      let link := outLink6 cfg a.port p pc
      match dec.fate with
      | .forward => ∃ out, Ipv6Forward cfg.v6 cfg.inspectHopByHop link b (.forward out) ∧
          wires = [(p, out)] ∧ none'
      | .discard .ttl => Ipv6Forward cfg.v6 cfg.inspectHopByHop link b .timeExceeded ∧
          MustReport6 cfg st a (· = .hopLimitExceeded) dec.origin dec.originated
      | .discard .tooBig => Ipv6Forward cfg.v6 cfg.inspectHopByHop link b (.packetTooBig pc.mtu) ∧
          MustReport6 cfg st a (· = .tooBig pc.mtu) dec.origin dec.originated
      | .discard .header => ∃ e, Ipv6Forward cfg.v6 cfg.inspectHopByHop link b (.headerError e) ∧
          HeaderReport6 cfg st a e dec
      | .discard .address =>
        (Ipv6Forward cfg.v6 cfg.inspectHopByHop link b .addressUnreachable ∧
          MayReport6 cfg st a (· = .addressUnreachable) dec.origin dec.originated) ∨
        (Ipv6Forward cfg.v6 cfg.inspectHopByHop link b .discard ∧
          MayReport6 cfg st a (fun c => c = .beyondScope ∧ v6IsLinkLocal (v6Src b) = true ∧
            v6IsLinkLocal (v6Dst b) = false ∧ p ≠ a.port) dec.origin dec.originated)
      | _ => False

/- RFC text (verbatim):
RFC 8200 4:
  Extension headers (except for the Hop-by-Hop Options header) are not
  processed, inserted, or deleted by any node along a packet's delivery
  path, until the packet reaches the node (or each of the set of nodes,
  in the case of multicast) identified in the Destination Address field
  of the IPv6 header.
-/
/-- The IPv6 rules for arrival `a` (`a.octets` with version 6): a packet too
short for the IPv6 header is discarded silently (`rfc/ip`'s `truncated`
reports nothing); one for the router (`Ipv6DestinedForNode`) goes to
`Local6`; the others to `Forward6`. -/
def Ipv6Rules (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) : Prop :=
  let b := a.octets
  let mine := Ipv6DestinedForNode (nodeAddrs cfg a.port) true (BitVec.ofNat 128 (v6Dst b))
  (b.length < 40 ∧ dec.fate = .discard .header ∧ dec.origin = .nothing ∧ dec.originated = []) ∨
  (40 ≤ b.length ∧ mine ∧ Local6 cfg st a dec) ∨
  (40 ≤ b.length ∧ ¬ mine ∧ Forward6 cfg st a dec p wires)

/-! ## One arrival and one handover -/

/- RFC text (verbatim):
RFC 1812 5.2.2:
   (3) The IP version number must be 4.  If the version number is not 4
        then the packet may be another version of IP, such as IPng or
        ST-II.

RFC 1812 5.2.2:
   These rules (and this entire document) apply only to version 4 of the
   Internet Protocol.  These rules should not be construed as
   prohibiting routers from supporting other versions of IP.
   Furthermore, if a router can truly classify a packet as being some
   other version of IP then it ought not treat that packet as an error
   packet within the context of this memo.
-/
/-- The rules for the arrival before storage: IPv4 by RFC 1812, IPv6 by RFC
8200 and RFC 4443, and any other version (or no octets) silently discarded
as failing RFC 1812 5.2.2's third test. `p` and `wires` are where the
forwarder would put the packet. -/
def Decides (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) : Prop :=
  let b := a.octets
  if b ≠ [] ∧ v4Version b = 4 then Ipv4Rules cfg st a dec p wires
  else if b ≠ [] ∧ v6Version b = 6 then Ipv6Rules cfg st a dec p wires
  else dec.fate = .discard .header ∧ dec.origin = .nothing ∧ dec.originated = []

/- RFC text (verbatim):
RFC 1812 5.3.6:
  When a router receives a packet beyond its storage capacity it must
  (by definition, not by decree) discard it or some other packet or
  packets.  Which packet to discard is the subject of much study but,
  unfortunately, little agreement so far.

RFC 1812 5.3.6:
  A router MAY discard the packet it has just received; this is the
  simplest but not the best policy.

RFC 4443 3.1:
  (An ICMPv6 message MUST NOT be generated if a
  packet is dropped due to congestion.)

RFC 1812 5.3.6:
  As described in Section [4.3.3.3], this document recommends that a
  router SHOULD NOT send a Source Quench to the sender of the packet
  that it is discarding.
-/
/-- One arrival, by the rules (RFC 1812, RFC 8200, RFC 4443):

* the port is one of the router's and time does not run back;
* the decision is one `Decides` allows, with the forwarder's port `p` and
  packets `wires`; a forward puts exactly `wires` on storage, and a
  `.congestion` discard is allowed only when the forwarder would forward
  (`Decides` allows `.forward` with the same `p` and `wires`) and port `p`'s
  storage cannot take them, and it originates nothing (no Source Quench, RFC
  6633 3; no ICMPv6, RFC 4443 3.1);
* every packet put on storage is on a port; packets taken out of storage
  (`evicted`) are waiting there, and only on a port whose storage could not
  take what this arrival puts on it ("discard it or some other packet");
  afterwards every port's storage holds at most its capacity;
* the state after: each port's storage less what was taken out, then what
  was put on, in order; the time of an originated error recorded; the
  originated datagram recorded with its time. -/
def Arrives (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (st' : State) : Prop :=
  a.port < cfg.ports.length ∧ (∀ t ∈ st.errors, t ≤ a.time) ∧
  (∀ x ∈ st.sent4, x.1 ≤ a.time) ∧ (∀ x ∈ st.sent6, x.1 ≤ a.time) ∧
  (∃ p wires,
    ((dec.fate ≠ .discard .congestion ∧ Decides cfg st a dec p wires) ∨
     (dec.fate = .discard .congestion ∧ Decides cfg st a { dec with fate := .forward } p wires ∧
      dec.origin = .nothing ∧ dec.originated = [] ∧
      ∃ pc, cfg.port p = some pc ∧ pc.storage < (st.waiting p).length + wires.length)) ∧
    dec.forwarded = (if dec.fate = .forward then wires else [])) ∧
  (∀ w ∈ dec.outputs, w.1 < cfg.ports.length) ∧
  (∀ p < cfg.ports.length, ∃ pc, cfg.port p = some pc ∧
    (onPort p dec.evicted).Subperm (st.waiting p) ∧
    (onPort p dec.evicted ≠ [] → pc.storage < (st.waiting p).length + (onPort p dec.outputs).length) ∧
    (st'.waiting p).length ≤ pc.storage) ∧
  (∀ w ∈ dec.evicted, w.1 < cfg.ports.length) ∧
  st'.queues.length = st.queues.length ∧
  (∀ p < cfg.ports.length,
    st'.waiting p = (st.waiting p).diff (onPort p dec.evicted) ++ onPort p dec.outputs) ∧
  st'.errors = (match dec.origin with
    | .error4 _ | .error6 _ => st.errors ++ [a.time]
    | _ => st.errors) ∧
  st'.sent4 = (match dec.origin with
    | .error4 out | .reply4 out => st.sent4 ++ [(a.time, out)]
    | _ => st.sent4) ∧
  st'.sent6 = (match dec.origin with
    | .reply6 out (some i) =>
      st.sent6 ++ [(a.time, BitVec.ofNat 128 (v6Src out), BitVec.ofNat 128 (v6Dst out), i, out)]
    | _ => st.sent6)

/- RFC text (verbatim):
RFC 1812 5.3.3.1:
   Precedence-ordered queue service means that when a packet is selected
   for output on a (logical) link, the packet of highest precedence that
   has been queued for that link is sent.
-/
/-- A neighbor takes packet `w` from port `p`'s storage. The RFCs fix no
order of service for a router without precedence-ordered queue service (a
SHOULD, 5.3.3.1), so any waiting packet may go; it leaves storage. -/
def Hands (cfg : Config) (st : State) (p : Nat) (w : Bytes) (st' : State) : Prop :=
  p < cfg.ports.length ∧ w ∈ st.waiting p ∧
  st'.queues.length = st.queues.length ∧
  (∀ q < cfg.ports.length, st'.waiting q = if q = p then (st.waiting p).erase w else st.waiting q) ∧
  st'.errors = st.errors ∧ st'.sent4 = st.sent4 ∧ st'.sent6 = st.sent6

end FictionetSpec.Router

end
