import StackBoundary
import Udp.Spec.Host.ReceivePort
import Udp.Spec.OptionLength

namespace Udp.Host

/-! ## Sending (RFC 768 User Interface, RFC 1122 3.4 SEND, 4.1.3, 4.1.4) -/

/-- A send an application asks for.

RFC 768 User Interface: "an operation that allows a datagram to be sent,
specifying the data, source and destination ports and addresses to be sent."

* `srcPort`: RFC 768 Fields: "Source Port is an optional field, when
  meaningful, it indicates the port of the sending process ... If not used,
  a value of zero is inserted."
* `source`: RFC 1122 4.1.3.5: "An application program MUST be able to
  specify the IP source address to be used for sending a UDP datagram or to
  leave it unspecified (in which case the networking software will choose an
  appropriate source address)."
* `options`: RFC 1122 4.1.3.2: "An application MUST be able to specify IP
  options to be sent in its UDP datagrams".
* `ttl`, `tos`: RFC 1122 4.1.4: "An application-layer program MUST be able
  to set the TTL and TOS values as well as IP options for sending a UDP
  datagram". `none` leaves IP's default.
* `dfMode`: "The application interface to UDP MUST provide the full
  services of the IP/transport interface described in Section 3.4 of this
  document." (RFC 1122 4.1.4). RFC 1122 3.4: "SEND(src, dst, prot, TOS, TTL,
  BufPTR, len, Id, DF, opt => result )". The default `.Want` sets DF unless
  the IPv4 path estimate is locked at the floor.
* `checksumOff`: RFC 1122 4.1.3.4: "An application MAY optionally be able to
  control whether a UDP checksum will be generated, but it MUST default to
  checksumming on."
* `requireChecksum`: per-datagram override requiring a calculated UDP checksum
  even on a port enabled for IPv6 zero-checksum mode.
  RFC 6936 section 4, item 4:
  "4.   IPv6 nodes MUST provide a method to allow an application/
        protocol to indicate that a particular UDP datagram is required to be
        sent with a UDP checksum.  This needs to be allowed by the operating
        system at any time (e.g., to send keepalive datagrams), not just when
        a socket is established in zero checksum mode."
* `receiverLimit`: explicit receiver reassembly assurance from the application,
  or `none` to keep IP's conservative limit (576 octets IPv4 / 1500 octets
  IPv6).
  "A host doing PMTU Discovery must obey the rule that it not send IP
  datagrams larger than 576 octets unless it has permission from the
  receiver." (RFC 1191 3.1).
  RFC 8200 5: "An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should not send
  packets larger than 1500 octets unless it has assurance that the destination
  is capable of reassembling packets of that larger size." -/
structure SendRequest where
  srcPort : Nat
  source : Option Address := none
  destination : Address
  dstPort : Nat
  data : Bytes
  options : Bytes := []
  ttl : Option UInt8 := none
  tos : Option UInt8 := none
  dfMode : StackBoundary.DfMode := .Want
  checksumOff : Bool := false
  requireChecksum : Bool := false
  receiverLimit : Option Nat := none

/-- The size of a queue of datagrams: how many it can hold, and how many octets of data and of IP options with it. -/
structure QueueSize where
  datagrams : Nat
  octets : Nat

/-- A queue of datagrams that wait for the network interface (RFC 8085 section 5), with the octets of each of them, its
IP options included. -/
structure SendQueue extends QueueSize where
  waiting : List Nat := []

/-- The queue has no room for a datagram of `len` octets, IP options included: as many wait as it can hold, or the
datagram is longer than the whole queue, or some wait and the octets they leave are fewer than twice `len`. The RFCs say
nothing of a queue's memory. A datagram has to lie in one piece, and a ring has its free octets in two, at its end and at
its front. In a ring of 10 octets that took 3 and then 4, and sent the 3, each piece has 3: a datagram of 4 finds no
place, though 6 octets are free. Where twice `len` are free, one of two pieces holds the datagram. So a queue takes all
that fits it when none waits, and with some waiting whatever leaves them that much. -/
def SendQueue.Full (queue : SendQueue) (len : Nat) : Prop :=
  queue.datagrams ≤ queue.waiting.length ∨ queue.octets < len ∨
    (queue.waiting ≠ [] ∧ queue.octets < queue.waiting.sum + 2 * len)

/-- The facts a send depends on that are not in the request.
* `hostAddresses`: the host's own IP addresses (RFC 1122 4.1.3.6).
* `bootstrap`: the sending binding holds the permission to send from the
  unspecified address while the host acquires its address, which the
  application gives a binding of its own (`BootstrapBinding`), and it is the
  permission the send was made under: one that ended since and was given
  again is another, and does not hold for it. Off unless given; it names no
  port. A send is part of "an initialization procedure
  by which the host learns its own IP address" (RFC 1122 3.2.1.3 (a)) when
  it goes under that permission (`InitializationSend`).
* `ownsSourcePort`: the source port is the sending process's (RFC 768
  Fields), or zero.
* `chosenSource`: IP's GET_SRCADDR for the destination and TOS (RFC 1122
  3.3.4.3: "If the application does not specify it, the transport layer must
  ask the IP layer to perform the conceptual mapping").
* `route`: the IPv6 Routing header addresses IP puts on the send (RFC 8200
  4.4, 8.1); `routeSegmentsLeft`: its `Segments Left` field (defaulting to
  `route.length`).
* `tunnelPorts`, `receiverTunnelPorts`: the zero-checksum port settings of
  RFC 6936 (`Udp.SendCtx`).
* `mmsS`: GET_MAXSIZES's MMS_S for the source, destination and TOS;
  `localFragmentation`: IP fragments outgoing datagrams (RFC 1122 3.3.3).
  IP's MMS_S follows the PMTU of the path (RFC 1191 6.1; RFC 8201 5.2), so a
  send is bounded by the current PMTU. -/
structure SendFacts where
  hostAddresses : List Address
  bootstrap : Bool := false
  ownsSourcePort : Bool
  chosenSource : Option Address
  route : List Ipv6Address := []
  routeSegmentsLeft : Nat := route.length
  tunnelPorts : TunnelPorts := noTunnelPorts
  receiverTunnelPorts : TunnelPorts := noTunnelPorts
  mmsS : Nat
  localFragmentation : Bool := false
  /-- The queues that the datagram may wait in for the network interface (RFC 8085 section 5); `none` when they have
  no limit. -/
  sendQueues : Option (List SendQueue) := none
  /-- Optional maximum outbound IP option octets the IP SEND interface carries
  (`none` for full RFC 791 / RFC 8200 option support). -/
  maxOptions : Option Nat := none

/-- What UDP gives IP: the shared boundary record `StackBoundary.IpSend`.
RFC 1122 3.4 "SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt =>
result ) where the parameters are defined in RFC-791. Passing an Id
parameter is optional". `payload` is the UDP datagram; `hopLimit` is TTL. -/
abbrev IpSend := StackBoundary.IpSend

/-- The send names `src` and `dst` as its addresses: their octets, and the
IP version of the destination (RFC 768, IP Interface; RFC 8200 8.1). -/
def IpSend.Addressed (o : IpSend) (src dst : Address) : Prop :=
  o.ipv6 = !dst.isV4 ∧ o.source = src.octets ∧ o.destination = dst.octets

/-- RFC 1122 3.2.1.6: "The IP layer MUST provide a means for the transport
layer to set the TOS field of every datagram that is sent; the default is
all zero bits." The TOS UDP gives IP: the application's, or the default
when the application leaves it. -/
def sendTos (tos : Option UInt8) : Nat := (tos.map UInt8.toNat).getD 0

/-- RFC 1122 3.2.1.3 (a), RFC 2131 4.1: a send is part of the host's address
initialization exactly when the sending binding holds the permission
(`bootstrap`), it goes from 0.0.0.0, and to the limited broadcast address
255.255.255.255 ("The client broadcasts a DHCPDISCOVER message on its local
physical subnet", RFC 2131 3.1). The permission is the one the datagram
was sent under: a send made under a permission that has since ended (the
application ended it, or closed the receive port that held it) is no part of
the procedure, and a later permission on the same port does not make it
one, so it never goes from 0.0.0.0 (`SendFacts.bootstrap`). No port enters
into it. -/
def InitializationSend (f : SendFacts) (src dst : Address) : Bool :=
  f.bootstrap && src.isV4 && src.zero && dst.limitedBroadcast

/-- A valid source for a send.

RFC 1122 4.1.3.6: "When a host sends a UDP datagram, the source address MUST
be (one of) the IP address(es) of the host."

RFC 1122 3.2.1.3: "When a host sends any datagram, the IP source address MUST
be one of its own IP addresses (but not a broadcast or multicast address)."
And the exceptions:
"(a)  { 0, 0 }
      This host on this network.  MUST NOT be sent, except as a source
      address as part of an initialization procedure by which the host
      learns its own IP address."
"(b)  { 0, <Host-number> }
      Specified host on this network.  It MUST NOT be sent, except as a
      source address as part of an initialization procedure by which the
      host learns its full IP address."

RFC 4291 2.5.2 (The Unspecified Address):
"The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It must never
be assigned to any node.  It indicates the absence of an address.  One example
of its use is in the Source Address field of any IPv6 packets sent by an
initializing host before it has learned its own address."

Outside initialization, the source must be one of `f.hostAddresses`, neither a
group address nor the unspecified address. During initialization
(`InitializationSend`) the IPv4 unspecified address 0.0.0.0 is permitted, to
the limited broadcast address: this host's initialization procedure, DHCP's
acquisition, sends that way (RFC 2131 4.1: "DHCP messages broadcast by a
client prior to that client obtaining its IP address must have the source
address field in the IP header set to 0"). Strengthened: before, `::` and an
IPv4 `{ 0, <Host-number> }` source were permitted during initialization too,
to any destination. -/
def SourceOk (f : SendFacts) (a dst : Address) : Prop :=
  (a ∈ f.hostAddresses ∧ a.groupAddress = false ∧ a.zero = false) ∨
    InitializationSend f a dst = true

/-- RFC 1122 3.2.1.3 (a), RFC 2131 4.1: the binding `p` may hold the
permission to send from the unspecified address while the host acquires its
address: it is bound to a port, to every IPv4 address (no address, or
0.0.0.0) and to no remote, and no other receive port of `ports` holds its
port, so what it sends and takes for the acquisition is its own. -/
def BootstrapBinding (ports : List ReceivePort) (p : ReceivePort) : Prop :=
  p.port ≠ 0 ∧ (p.address = none ∨ (∃ a, p.address = some a ∧ a.isV4 = true ∧ a.zero = true)) ∧
    p.remote = none ∧ ∀ q ∈ ports, q ≠ p → q.port ≠ p.port

/-- GET_SRCADDR's answer is one of the host's addresses, of the remote's
family (RFC 1122 4.1.3.6 and 3.3.4.3). Stated over any address type, so the
rule reads the same for every representation of addresses. -/
def SourceAnswerOk {A : Type} (sameFamily : A → A → Bool) (hostAddresses : List A)
    (remote answer : A) : Prop :=
  answer ∈ hostAddresses ∧ sameFamily answer remote = true

/-- The IP options that go with a send: the application's, and behind them the padding of an IPv4 header
(`paddedOptionLen`). -/
def optionOctets (req : SendRequest) : Bytes :=
  req.options ++ List.replicate (paddedOptionLen req.destination.isV4 req.options.length - req.options.length) 0

/-- The octets that a send takes up in a queue: its IP options with their padding, and its data. -/
def queuedLen (req : SendRequest) : Nat :=
  paddedOptionLen req.destination.isV4 req.options.length + req.data.length

/-- Octet length of an IPv6 Routing header added by IP for `route` (8-octet
fixed header plus 16 octets per 128-bit address), or 0 for IPv4 or an empty
route.

"Each extension header is an integer multiple of 8 octets long, in order to
retain 8-octet alignment for subsequent headers." (RFC 8200 4).
RFC 8085 3.2: "To determine an appropriate UDP payload size, applications MUST
subtract the size of the IP header (which includes any IPv4 optional headers or
IPv6 extension headers) as well as the length of the UDP header (8 bytes) from
the PMTU size." -/
def routingHeaderLen (v4 : Bool) (route : List Ipv6Address) : Nat :=
  if v4 || route.isEmpty then 0 else 8 + 16 * route.length

/-- Effective IP option / extension-header octet overhead for a send: IPv4
options padded to a 32-bit boundary plus any IPv6 Routing header added by IP. -/
def effectiveOptionLen (f : SendFacts) (req : SendRequest) : Nat :=
  paddedOptionLen req.destination.isV4 req.options.length +
    routingHeaderLen req.destination.isV4 f.route

/-- The send's datagram fits: header plus data fit the UDP Length field and
the IP length field (`lengthLimit`, accounting for 32-bit-padded IPv4 options
and any IPv6 Routing header), IPv4 options fit the 4-bit IHL field (at most
40 octets), and, without local fragmentation or when the application requires DF
(`req.dfMode = .Do`), header plus data plus effective option/extension
length fit MMS_S.

RFC 791 3.1 (Internet Header Format):
"IHL:  4 bits
  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5."
"The internet header padding is used to ensure that the internet header ends
on a 32 bit boundary.  The padding is zero."
With a 4-bit IHL the maximum IPv4 header length is 15 × 4 = 60 octets, leaving
at most 40 octets for IPv4 options beyond the 20-octet fixed header.

RFC 1122 3.3.3: "A host that does not implement local fragmentation MUST
ensure that the transport layer (for TCP) or the application layer (for UDP)
obtains MMS_S from the IP layer and does not send a datagram exceeding MMS_S
in size." "Note that <IP header size> in this equation will be 20, unless
the IP reserves space to insert IP options for its own purposes in addition
to any options inserted by the transport layer."

RFC 1191 6.2: "In this approach, when an attempt is made to SEND a datagram
with the DF bit set, and the datagram is larger than the PMTU estimate, the
SEND function should fail and return a suitable error indication."

RFC 8085 3.2: "To determine an appropriate UDP payload size, applications MUST
subtract the size of the IP header (which includes any IPv4 optional headers or
IPv6 extension headers) as well as the length of the UDP header (8 bytes) from
the PMTU size." -/
def SendFits (f : SendFacts) (req : SendRequest) : Prop :=
  let optLen := effectiveOptionLen f req
  (Datagram.mk req.srcPort req.dstPort req.data).Fits ∧
    (req.destination.isV4 = true → req.options.length ≤ 40) ∧
    headerLen + req.data.length ≤ lengthLimit req.destination.isV4 optLen ∧
    ((f.localFragmentation = false ∨ req.dfMode = .Do) →
      headerLen + req.data.length + optLen ≤ f.mmsS)

/-- Why UDP may refuse a send: sending it would break the rule named. No RFC
requires UDP to send a datagram that breaks one of these rules, and none
gives another reason to refuse.

An application's request to send without a checksum is no reason: a datagram
with its checksum computed breaks no rule, over IPv4 or IPv6. RFC 8200 8.1:
"whenever originating a UDP packet, an IPv6 node must compute a UDP
checksum". RFC 6936 section 4, item 1: "An IPv6 sending node MAY use a
calculated RFC 2460 checksum for all datagrams that it sends." Over IPv4 the
application's control is a MAY (RFC 1122 4.1.3.4: "An application MAY
optionally be able to control whether a UDP checksum will be generated").
* `doesNotFit`: not `SendFits` (RFC 768 Fields, RFC 791 3.1, RFC 8200 3,
  RFC 1122 3.3.3).
* `sourceNotLocal`: the named source is not `SourceOk` (RFC 1122 4.1.3.6).
* `noSourceAddress`: the source is unspecified and IP has none for the
  destination (RFC 1122 3.3.4.3).
* `familyMismatch`: the source and destination are not of one IP version,
  so there is no pseudo-header (RFC 768, RFC 8200 8.1).
* `portNotSenders`: the source port is not the sending process's (RFC 768
  Fields: it "indicates the port of the sending process").
* `bufferFull`: each queue that the datagram may wait in has no room for its
  IP options, padded to 32-bit words, and its data (`SendQueue.Full`). That
  one has room is enough to take it, whatever waits there or in another.
  RFC 8085 5: "This loss can also occur within the sending host, when an
  application sends data faster than the line rate of the outbound network
  interface."
* `optionsUnsupported`: the request names outbound IP options exceeding the
  configured IP SEND interface option limit (`SendFacts.maxOptions`). -/
inductive SendRefusal where
  | doesNotFit
  | sourceNotLocal
  | noSourceAddress
  | familyMismatch
  | portNotSenders
  | bufferFull
  | optionsUnsupported
  deriving DecidableEq

/-- The source a send uses: the named one, or IP's choice. -/
def sendSource (f : SendFacts) (req : SendRequest) : Option Address :=
  match req.source with
  | some a => some a
  | none => f.chosenSource

/-- The wire rules' send context for a send from `src`. -/
def sendCtx (f : SendFacts) (req : SendRequest) (addrs : IpAddrs) : SendCtx :=
  { addrs, checksumOff := req.checksumOff, route := f.route,
    routeSegmentsLeft := f.routeSegmentsLeft, tunnelPorts := f.tunnelPorts,
    receiverTunnelPorts := f.receiverTunnelPorts, requireChecksum := req.requireChecksum, options := optionOctets req }

/-- What UDP does with a send: give IP `o`, reporting `reportedSource` to the
application, or refuse it. -/
inductive SendOutcome where
  | sent (o : IpSend) (reportedSource : Option Address)
  | refused (r : SendRefusal)

/-- The refusal's rule applies to this send. -/
def RefusalAllowed (f : SendFacts) (req : SendRequest) : SendRefusal → Prop
  | .doesNotFit => ¬ SendFits f req
  | .sourceNotLocal => ∃ a, req.source = some a ∧ ¬ SourceOk f a req.destination
  | .noSourceAddress => req.source = none ∧ f.chosenSource = none
  | .familyMismatch => ∃ a, sendSource f req = some a ∧ a.sameFamily req.destination = false
  | .portNotSenders => f.ownsSourcePort = false
  | .bufferFull =>
      ∃ queues, f.sendQueues = some queues ∧ ∀ queue ∈ queues, queue.Full (queuedLen req)
  | .optionsUnsupported => ∃ m, f.maxOptions = some m ∧ m < req.options.length

/-- Every outcome the RFCs allow for a send.

A sent datagram:
* goes to the destination the application named, as protocol 17 (RFC 768
  Protocol Number: "This is protocol 17 (21 octal) when used in the Internet
  Protocol");
* carries the application's options (with the padding of an IPv4 header behind
  them, `optionOctets`), TTL, TOS, and DF flag unchanged, and the
  initialization flag of the send (`InitializationSend`):
  "UDP MUST pass these options to the IP layer." (RFC 1122 4.1.3.2).
  "The application interface to UDP MUST provide the full services of the
  IP/transport interface described in Section 3.4 of this document." (RFC
  1122 4.1.4). "An application-layer program MUST be able to set the TTL and
  TOS values as well as IP options for sending a UDP datagram, and these
  values must be passed transparently to the IP layer." (RFC 1122 4.1.4).
  "SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt => result ) where
  the parameters are defined in RFC-791." (RFC 1122 3.4).
  RFC 1122 3.2.1.6: "the default is all zero bits."
* uses `sendSource f req` — the source the application named, or IP's
  `GET_SRCADDR` choice (`f.chosenSource`) when unspecified — and that source
  is valid (`SourceOk`). When `reportedSource` is given, it equals that source.
  "An application program MUST be able to specify the IP source address to be
  used for sending a UDP datagram or to leave it unspecified (in which case
  the networking software will choose an appropriate source address).  There
  SHOULD be a way to communicate the chosen source address up to the
  application layer" (RFC 1122 4.1.3.5).
  RFC 1122 3.3.4.3: "If the application does not specify it, the transport
  layer must ask the IP layer to perform the conceptual mapping".
* is from a source port of the sending process (RFC 768 Fields);
* is an encoding the wire rules allow for its addresses (`Udp.Encodes`);
* fits (`SendFits`, RFC 791 3.1, RFC 1122 3.3.3).

* carries `o.receiverLimit = req.receiverLimit` (UDP never fabricates receiver
  reassembly assurance beyond what the application supplied):
  "A host doing PMTU Discovery must obey the rule that it not send IP
  datagrams larger than 576 octets unless it has permission from the
  receiver." (RFC 1191 3.1).
  RFC 8200 5: "An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should not send
  packets larger than 1500 octets unless it has assurance that the destination
  is capable of reassembling packets of that larger size."

A refused send has a reason the RFCs give (`RefusalAllowed`). -/
def SendAllowed (f : SendFacts) (req : SendRequest) : SendOutcome → Prop
  | .sent o reported =>
      ∃ src, o.Addressed src req.destination ∧
        o.protocol = protocolNumber.toNat ∧ o.options = optionOctets req ∧
        o.hopLimit = req.ttl.map UInt8.toNat ∧ o.tos = sendTos req.tos ∧
        o.dfMode = req.dfMode ∧
        o.initializing = InitializationSend f src req.destination ∧
        o.receiverLimit = req.receiverLimit ∧
        sendSource f req = some src ∧ (∀ a, reported = some a → a = src) ∧
        SourceOk f src req.destination ∧ f.ownsSourcePort = true ∧
        SendFits f req ∧
        ∃ addrs, ipAddrs src req.destination = some addrs ∧
          Encodes (sendCtx f req addrs) ⟨req.srcPort, req.dstPort, req.data⟩ o.payload
  | .refused r => RefusalAllowed f req r

/-- The allowed outcomes with the SHOULDs added.
* "There SHOULD be a way to communicate the chosen source address up to the
  application layer (e.g, so that the application can later receive a reply
  datagram only from the corresponding interface)." (RFC 1122 4.1.3.5).
* RFC 8085 5.1: "A UDP sender SHOULD NOT use a source port value of zero"
  (`Udp.EncodesRecommended`). -/
def SendRecommended (f : SendFacts) (req : SendRequest) (r : SendOutcome) : Prop :=
  SendAllowed f req r ∧
  ∀ o reported, r = .sent o reported → ∃ src, o.Addressed src req.destination ∧
    reported = some src ∧ ∃ addrs, ipAddrs src req.destination = some addrs ∧
      EncodesRecommended (sendCtx f req addrs) ⟨req.srcPort, req.dstPort, req.data⟩ o.payload

end Udp.Host
