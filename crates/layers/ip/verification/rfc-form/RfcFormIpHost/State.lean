import CoreProofs.Lemmas.StorageGrows
import Ip.Spec.Identification6
import RfcFormIpHost.Pmtu4
import Ip.Spec.Routing

/-! Verbatim RFC quotes live in `RfcFormIpHost/StateRfcQuotes.lean`. -/

/-! # `rfc/ip` read as core's `Rfc`, for a whole host

`RfcFormIp.lean` reads the host rules of `rfc/ip` for a datagram that goes up, a transport's IPv4
SEND, advice and the host's own path changes. A host does more at IP's sides, and `rfc/ip` says what
of each; this file reads those rules too, as they are, over one state, so that every item a host's
IP takes or gives is an input or output of an event the RFC allows:

* a whole IPv4 datagram that is not an ICMP message the host accepts goes up by `Recv4` (RFC 791
  3.3, RFC 1122 3.4), an IPv6 packet by `Recv6` (RFC 8200 4), as in `RfcFormIp`;
* a malformed IPv6 packet addressed to this node may be answered by a Parameter Problem as
  `Icmp6RejectionReport` allows (RFC 8200 4, 4.2, 4.4, 4.5; RFC 4443 2.4 (e), (f));
* an accepted ICMP message is passed to the transport its quote names by `RecvIcmp4` and `RecvIcmp6`
  (RECV_ICMP, RFC 1122 3.2.2, 3.4; RFC 4443 2.4 (d)), answered by `Icmp4AllowedAction` (RFC 792, RFC
  1122 3.2.2.x) and `Icmp6AllowedAction` (RFC 4443 4.1, 4.2; RFC 8201 4), and updates PMTU estimates
  (`TooBigReceived4`, `TooBigReceived6`; RFC 1191 3, RFC 8201 4) and Redirect routes
  (`RedirectReceived4`, RFC 1122 3.2.2.2, keyed on the quoted datagram's source, destination and
  TOS);
* a datagram IP passed up that the transports hand back (carrying its original link-layer cast so
  link broadcast/multicast restrictions cannot be bypassed, RFC 1122 3.2.2, RFC 4443 2.4
  (e.4)-(e.5)) may be answered with Destination Unreachable or Parameter Problem only as
  `Icmp4ErrorResponse` and `Icmp6ReportFor` allow;
* a transport's SEND of an IPv4 datagram is sent or refused by `Ipv4Send`, its frames by
  `HandsLink4`, its SEND result by `SendResultUp4`, and its Identification uniqueness by
  `Ipv4IdentificationUniqueEach` (RFC 6864); of an IPv6 packet, by `Ipv6Built` (`Ipv6Encodes` +
  `Ipv6NodeMaySend`), `HandsLink6`, `SendResultUp6`, `Ipv6DontFragmentHonored`, and
  `Ipv6NdNoFragment` (RFC 6980 5). A SEND whose octets the transport has not written (`SendRequest`:
  its parameters and its length) is refused (`send4Refused`, `send6Refused`), or refused by the link
  below before the octets are written, a local-network error IP passes up with the exact length and
  TOS of the built datagram (`send4Unsent`, `send6Unsent`), no longer than the link MTU, only as
  those rules allow for every payload of that length;
* an ICMP error IP passed up that no transport takes is handed back and answered by nothing
  (`errorBack`, RFC 1122 3.2.2);
* an ICMP message the host decided to send leaves later, to a first hop of its path (`out`:
  `FirstHop`, `CacheAfterSend`, within both the link MTU and `sendLimit`, RFC 791 3.2, RFC 8201 1),
  or is dropped if the link below refuses it (`outUnsent`, RFC 1122 3.2.2), or, an ICMPv6 message
  longer than its path allows after a Packet Too Big lowered the path's PMTU, is dropped
  (`outTooBig`, RFC 8201 4, 5.4); a fragment that is dropped takes the rest of its datagram with it;
* reassembly (`frag4`, `completeReasm4`, `expireReasm4`, `frag6`, `completeReasm6`, `expireReasm6`;
  RFC 1122 3.3.2, RFC 8200 4.5, RFC 5722 4); when every reassembly resource is in use, a new
  datagram takes the place of the oldest one (`State.keep`);
* a held reassembled packet let go without being handed up (`releaseHeld`): a Packet Too Big in it
  still lowers its path (`HeldReleased`, RFC 8201 4);
* advice, a link failure and the host's own path changes as in `RfcFormIp`;
* a transport's report of a path it validated (`pathTooBig`, `PathReported`; RFC 1191 5 and 7, RFC
  8201 4, RFC 5927 4.1), and the aging of learned estimates (`age`, `Aged`; RFC 1191 6.3, RFC 8201
  5.3);
* the link's parameters (`linkMtu`): the IPv6 link MTU follows the `LinkMTU` the link hands up (RFC
  4861 6.3.4, at least 1280 octets, RFC 8200 5), and every IPv6 send bound, the first-hop PMTU
  estimate and the Packet Too Big estimate use it (`State.cfg6`); the default router it names is
  IP's when none is configured (RFC 4861 6.3.6);
* the link's reports on the configured IPv6 addresses (`linkAddress`): IP holds a configured address
  once the link reports it unique and not once it reports it a duplicate or invalid (RFC 4862 5.4,
  5.4.5, 2), the preferred ones before those the link reports deprecated (RFC 4862 5.5.4), and
  chooses its IPv6 sources among them by RFC 6724 5, Rule 3 avoiding the deprecated ones
  (`Six.Source6`). When the addresses IP holds or its default router change, the host's
  configuration is the one for the new addresses and router (`Hosts.now`), the IPv6 route cache
  entries are dropped so each destination's first hop is determined again (RFC 4861 5.3, 6.3.5), and
  each owed ICMPv6 message from an address IP no longer holds is dropped while the others go to the
  first hop the new configuration gives (`Revalidated6`).

The clock (`Rfc.time`) is in **milliseconds** everywhere (`IncreaseAllowed`, `PmtuRaised`,
`PathForgotten`, `Ipv4IdentificationUniqueEach`, reassembly timeouts). Where `rfc/ip`'s
`Icmp6RateLimited` counts origination times in seconds, timestamps are converted consistently
(`t / 1000`). -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- A configured IPv6 address as the link's reports leave it: its octets and
prefix length (`cidr`), whether the link last reported it unique (`assigned`,
RFC 4862 5.4, 5.4.5), whether it last reported it deprecated, its preferred
lifetime over (`deprecated`, RFC 4862 5.5.4), and not preferred again since
(RFC 4862 5.5.3 e)), and whether it last reported it a duplicate (`duplicate`,
RFC 4862 5.4.5), and not unique or invalid since. -/
structure SixEntry where
  cidr : List UInt8 × Nat
  assigned : Bool
  deprecated : Bool
  duplicate : Bool
  deriving DecidableEq

/-- The host's IPv6 addresses and default router as the link's reports leave them (RFC 4862 5.4,
5.4.5, 5.5.4; RFC 4861 6.3.6):
* `configured`: the configured addresses with their prefix lengths, in the order configured, each
  with whether the link last reported it unique, deprecated, or a duplicate (`SixEntry`);
* `held`: the addresses IP holds: those configured that the link reported unique, the preferred ones
  before the deprecated ones, each in the order configured (before any change, the ones the host was
  started with);
* `gateway`: the configured default router, if any;
* `router`: the default router the link last named (`StackBoundary.LinkParameters`), if any. -/
structure Six where
  configured : List SixEntry
  held : List (List UInt8 × Nat)
  gateway : Option (List UInt8)
  router : Option (List UInt8)
  deriving DecidableEq

/-- The default router IP uses: the configured one, else the one the link
named (RFC 4861 6.3.6). -/
def Six.defaultRouter (v : Six) : Option (List UInt8) :=
  match v.gateway with
  | some g => some g
  | none => v.router

/-- The configured addresses the link reported unique: the preferred ones,
then the deprecated ones (RFC 4862 5.5.4), each in the order configured. -/
def Six.assigned (v : Six) : List (List UInt8 × Nat) :=
  ((v.configured.filter (fun e => e.assigned && !e.deprecated)) ++
    (v.configured.filter (fun e => e.assigned && e.deprecated))).map (·.cidr)

/-- The configured addresses the link last reported to be duplicates (RFC 4862 5.4.5). -/
def Six.duplicates (v : Six) : List (BitVec 128) :=
  (v.configured.filter (·.duplicate)).map fun e => addr6 e.cidr.1

/-- Every configured entry for the address `a` marked unique (`b`) or not, and
a duplicate (`d`) or not. -/
def Six.mark (v : Six) (a : List UInt8) (b d : Bool) : Six :=
  { v with configured := v.configured.map fun e =>
      if e.cidr.1 = a then { e with assigned := b, duplicate := d } else e }

/-- Every configured entry for the address `a` marked deprecated (`b`) or
preferred. -/
def Six.deprecate (v : Six) (a : List UInt8) (b : Bool) : Six :=
  { v with configured := v.configured.map fun e => if e.cidr.1 = a then { e with deprecated := b } else e }

/-- What a report of the link says of the configured addresses: `assigned` marks the address unique
and not a duplicate ("Once an address is determined to be unique, it may be assigned to an
interface", RFC 4862 5.4); `duplicate` marks it not unique and a duplicate ("MUST NOT be assigned
to an interface", RFC 4862 5.4.5); `invalid` marks it neither unique nor a duplicate ("an address
that is not assigned to any interface", RFC 4862 2); `deprecated` marks it deprecated ("A preferred
address becomes deprecated when its preferred lifetime expires", RFC 4862 5.5.4) and `preferred`
marks it preferred again (RFC 4862 5.5.3 e)), neither changing whether it is unique or a duplicate. -/
def Six.report (v : Six) : StackBoundary.AddressReport → Six
  | .assigned a => v.mark a true false
  | .duplicate a _ => v.mark a false true
  | .invalid a => v.mark a false false
  | .deprecated a => v.deprecate a true
  | .preferred a => v.deprecate a false

/-- Whether the link reported the configured address `a` deprecated, and not
preferred again since (RFC 4862 5.5.4). -/
def Six.deprecatedAddress (v : Six) (a : List UInt8) : Bool :=
  v.configured.any fun e => decide (e.cidr.1 = a) && e.deprecated

/-- The candidate source addresses of the host (RFC 6724 4): the addresses it
holds, each with its prefix length and whether it is deprecated. -/
def Six.candidates6 (v : Six) : List Ip6Candidate :=
  v.held.map fun c => ⟨addr6 c.1, c.2, v.deprecatedAddress c.1⟩

/-- The IPv6 source address the host chooses for `dst` (`res`, none when it
holds no valid candidate): RFC 6724 5's choice over the addresses it holds,
Rule 3 avoiding the deprecated ones (`Rfc6724SourceSelect6`). -/
def Six.Source6 (v : Six) (dst : BitVec 128) (res : Option (BitVec 128)) : Prop :=
  Rfc6724SourceSelect6 v.candidates6 dst res

/-- The host's state as `rfc/ip` reads it:
* `paths`: routing cache and PMTU state (`HostPaths`),
* `owed`: ICMP messages decided and not yet sent, in order: at most `ring` of them, and past those the Time Exceeded of
  reassemblies that ended while no place was free (`State.waiting`),
* `errors6`: origination timestamps of ICMPv6 errors in milliseconds (RFC 4443 2.4 (f)),
* `sent4`: recent IPv4 datagrams sent, each with its time in milliseconds and the
  maximum datagram lifetime in force when it was sent (RFC 6864),
* `sent6`: `(source, destination)` pairs of IPv6 packets sent (RFC 8201 4 PTB validation),
* `sent6Frag`: recent fragmented IPv6 packets sent with timestamps and Identification (RFC 8200 4.5),
* `reasm`: active reassembly buffers (RFC 1122 3.3.2, RFC 8200 4.5), in the order their first
  fragments came,
* `slots`: how many datagrams the host reassembles at once, its reassembly
  resources (RFC 791 3.2 "allocate reassembly resources"), fixed for the run,
* `ring`: how many ICMP messages it keeps owed before it answers no more, its reply ring, fixed
  for the run.

The host implements no IPsec (RFC 4301): it keeps no Security Association, so
an ESP or AH datagram is one with no valid SA and is discarded (RFC 4303 3.4.2,
RFC 4302 3.4.2). -/
structure State where
  paths : HostPaths
  owed : List StackBoundary.Frame
  errors6 : List Nat
  sent4 : List (Nat × Nat × Ipv4Datagram)
  sent6 : List (List UInt8 × List UInt8)
  sent6Frag : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)
  reasm : List (Key × Reassembly)
  slots : Nat
  ring : Nat
  /-- Key of the completed reassembly slot currently held for the upper layer
  (`Arrival::Held`), if any. Set when `frag4`/`frag6` finishes a slot put into
  `Held`, and cleared when the slot is delivered (`completeReasm*`), dropped
  (`dropReasm*`), expired (`expireReasm*`), or released by the caller
  (`.releaseHeld now k`). -/
  held : Option Key := none
  /-- Whether an application is acquiring this interface’s IPv4 address. -/
  acquiring4 : Bool := false
  /-- IPv4 path MTUs learned for transport size queries in this configuration. -/
  pmtu4 : Pmtu4Cache := Pmtu4Cache.empty 61
  /-- Places available for learned IPv6 path MTUs. -/
  pmtu6Slots : Nat := 61
  /-- The current IPv6 link MTU before applying any path limit. -/
  linkMtu6 : Option Nat := none
  /-- Octets of IPv4 payload backed by one configured reassembly slot. When the
  backing storage is unspecified, the host configuration supplies EMTU_R. -/
  reassembly_data4 : Option Nat := none
  /-- When the host last aged its learned estimates (`Ev.age`). The rules on routes read it as the host's clock. -/
  aged : Nat := 0
  /-- The IPv6 addresses and default router as the link's reports leave them. -/
  six : Six := ⟨[], [], none, none⟩
  /-- Whether the link loops the host's own transmissions back to it, as last
  set (`Ev.setLoopback`). -/
  loopback : Bool := false
  /-- The IPv4 reassembly timeout in milliseconds for reassemblies that start
  now, as last set (`Ev.setReassemblyTimeout`). -/
  timeout4 : Nat := 0
  /-- Whether `any_ip` is on, as last set (`Ev.setAnyIp`): the host then takes
  as its own the addresses a static route points at one of its addresses for
  (`AnyIpAccepts4`, `AnyIpAccepts6`; Linux: `ip route add local`). -/
  anyIp : Bool := false
  /-- The IPv4 default gateway, as last set (`Ev.setGateway4`): the one entry of
  RFC 1122 3.3.1.2's list of default gateways, or none. -/
  gateway4 : Option (List UInt8) := none
  /-- For each message that the host lost to its memory, the request that was refused (`Loses`). -/
  refused : List Machines.Storage.Refusal := []

/-- IPv6 uses the effective link MTU and the configured cache buckets. -/
def State.cfg6 (cfg : HostConfig) (q : State) : HostConfig :=
  { cfg.withLinkMtu6 q.linkMtu6 with
    pmtuPath6 := if q.pmtu6Slots = 61 then cfg.pmtuPath6 else pmtuPath6For q.pmtu6Slots }

/-- The frame is the last of its datagram, or the whole of it: no more fragments follow (RFC 791 3.1, RFC 8200 4.5). In an IPv6
fragment of this host the Fragment header comes first. -/
def endsMessage (f : StackBoundary.Frame) : Bool :=
  if byteAt f.bytes 0 / 16 = 6 then !(decide (v6NextHeader f.bytes = 44) && fragMore f.bytes 40) else !v4MF f.bytes

/-- How many messages are owed: one that goes in fragments is one message. -/
def State.messages (q : State) : Nat := (q.owed.filter endsMessage).length

/-- How many messages are owed past the ring. Each is the Time Exceeded of a reassembly that ended while the ring was full:
"If this timeout expires, the partially-reassembled datagram MUST be discarded and an ICMP Time Exceeded message sent to the source
host (if fragment zero has been received)" (RFC 1122 3.3.2). It is not lost, and keeps one of the `slots` places till it is among the
first `ring`. -/
def State.waiting (q : State) : Nat := q.messages - q.ring

/-- How many of the `slots` places are taken: by a reassembly, or by a message that waits. -/
def State.taken (q : State) : Nat := q.reasm.length + q.waiting

/-- A host starts with its paths' initial state, nothing owed, no error or
packet sent, no open reassembly, no held reassembled unit, and `any_ip` off, with room to
reassemble at least one datagram ("The IP layer MUST implement reassembly of IP
datagrams", RFC 1122 3.3.2) and to owe at least one ICMP message (an Echo
Reply, RFC 1122 3.2.2.6). -/
def State.Initial (q : State) : Prop :=
  q.paths.Initial ∧ q.owed = [] ∧ q.errors6 = [] ∧ q.sent4 = [] ∧ q.sent6 = [] ∧
    q.sent6Frag = [] ∧ q.reasm = [] ∧ q.held = none ∧ 1 ≤ q.slots ∧ 1 ≤ q.ring ∧ q.acquiring4 = false ∧ q.anyIp = false ∧
    q.pmtu4 = Pmtu4Cache.empty q.pmtu4.count ∧
    q.linkMtu6 = none

/-- Why the transports hand a datagram back: no transport takes its protocol
("the user addressed does not exist", RFC 791 3.3; "the designated transport
protocol is not supported", RFC 1122 3.2.2.1), or the transport has no
port for it (RFC 1122 4.1.3.1). -/
inductive HandBack where | noTransport | noPort
  deriving DecidableEq

/-- What IP takes from below: a link-layer arrival/failure, a SEND refusal
from the link below, the link's notice that it could not resolve a next
hop (`StackBoundary.AddressUnreachable`, RFC 4861 7.2.2; `silent` when the lookup had no answer, and not when the link ended it), the link's
parameters (`StackBoundary.LinkParameters`, RFC 4861 6.3.2, 6.3.6), or what
became of an IPv6 address (`StackBoundary.AddressReport`, RFC 4862 5.4). -/
inductive Below where
  | input (i : StackBoundary.IpInput (List UInt8))
  | unsent (why : StackBoundary.SendRefusal)
  | unreachable (nextHop : List UInt8) (silent : Bool)
  | linkParameters (l : StackBoundary.LinkParameters)
  | linkAddress (r : StackBoundary.AddressReport)

/-- What IP hands up: a received datagram or ICMP error for a transport, a
SEND refusal (RFC 791 3.3, RFC 1122 3.4), or the sizes `GET_MAXSIZES` answers. -/
inductive Up where
  | upward (u : Upward)
  | refused (why : StackBoundary.SendRefusal)
  | maxSizes (mmsR mmsS : Nat)
  /-- A transport's path report (`FromTransport.pathTooBig`) was taken. -/
  | pathTaken
  /-- A reassembly timeout the stack set (`FromTransport.setReassemblyTimeout`)
  is one the host does not take (`HostConfig.timeoutOk`); it keeps the one it
  had. -/
  | timeoutRefused

/-- What a transport reports of a path after it took a Fragmentation Needed
or Packet Too Big as about a datagram it sent (RFC 5927 4.1): the family, the
quoted datagram's destination, the MTU reported (IPv4's Next-Hop MTU, zero
from a router before RFC 1191; IPv6's MTU), and for IPv4 the quoted datagram's
Total Length and header length (RFC 1191 5). -/
structure PathReport where
  ipv6 : Bool
  destination : List UInt8
  mtu : Nat
  total : Nat
  header : Nat

/-- IP may build a datagram that carries these options. -/
def OptionsSendable (options : List UInt8) : Prop :=
  ∃ cfg clockMs req d, req.options = options ∧ Ipv4Built cfg clockMs req d

/-- A Timestamp option in which nothing is recorded yet takes the time of no host: "there is some room but not enough
room for a full timestamp to be inserted, or the overflow count itself overflows" (RFC 791 3.1). -/
def TimeWithoutRoom (options : List UInt8) : Prop :=
  ∃ supplied overflow flag area, requestOptions4 options = some supplied ∧ .timestamp 5 overflow flag area ∈ supplied ∧
    ∀ me time pointer overflow' area', ¬ TimestampStep 5 overflow flag area me time pointer overflow' area'

/-- How many octets of options IP takes from `octets` when a request says `count`: as many, if a header holds them
(at most 40, in 32-bit words, RFC 791 3.1) and they are there. Else there are none, and `octets` go as they are. -/
def optionsLength (count : Nat) (octets : List UInt8) : Nat :=
  if count % 4 = 0 ∧ count ≤ 40 ∧ count ≤ octets.length then count else 0

open Classical in
/-- The options that IP takes from `front`, the first octets of a transport's unit. IP asks for IPv4 options that a
datagram may carry; in place of others it writes zeros, the End of Option List (RFC 791 3.1), so the header is whole.
Toward IPv6 `front` stands as it is (`Step`, `send6Refused`). -/
noncomputable def optionsTaken (ipv6 : Bool) (front : List UInt8) : List UInt8 :=
  if ipv6 = true ∨ OptionsSendable front then front else List.replicate front.length 0

/-- A transport's SEND whose datagram IP was not handed: every parameter of
RFC 1122 3.4's `SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt)`
but the octets at `BufPTR`, which the transport writes only once IP takes
the SEND; `length` is `len`. The octets of `opt` are the first
`optionLength` of these, and count in `length`. -/
structure SendRequest where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  protocol : Nat
  tos : Nat
  hopLimit : Option Nat
  dfMode : StackBoundary.DfMode
  optionLength : Nat
  length : Nat
  receiverLimit : Option Nat := none
  initializing : Bool := false

/-- The SEND `req` asks for, with `octets` at its buffer. -/
noncomputable def SendRequest.send (req : SendRequest) (octets : List UInt8) : Send where
  ipv6 := req.ipv6
  source := req.source
  destination := req.destination
  protocol := req.protocol
  tos := req.tos
  hopLimit := req.hopLimit
  dfMode := req.dfMode
  options := optionsTaken req.ipv6 (octets.take (optionsLength req.optionLength octets))
  payload := octets.drop (optionsLength req.optionLength octets)
  receiverLimit := req.receiverLimit
  initializing := req.initializing

/-- A Redirect a host followed, taken out while its addresses or routes change:
the path of the datagram it quoted, the gateway it named, and the gateway in
whose place it stood (`RouteEntry.insteadOf`), or none when it stood no more (RFC
1122 3.2.2.2: a Redirect counts from "the current first-hop gateway for the
specified destination"). -/
structure TakenRedirect where
  key : PathKey
  gateway : List UInt8
  before : Option (List UInt8)

/-- What the transports hand IP: a SEND, a SEND whose octets are not written (`SendRequest`),
advice, a datagram IP passed up (its octets and its link-layer cast as IP delivered them) handed
back, an ICMP error IP passed up handed back (its quoted protocol and the error as IP passed it up),
a probe notice IP passed up handed back (its protocol, and the path's source, destination, TOS and
estimate), a `GET_MAXSIZES` query (RFC 1122 3.4), or a caller release of a held reassembled unit
without taking it (`Holds::release(now, None)`, `LayerRfc.HeldThen.drop`). -/
inductive FromTransport where
  | send (req : Send)
  | request (req : SendRequest)
  | advice (sense : Advice) (k : PathKey)
  | handBack (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack)
  | errorBack (protocol : Nat) (e : Error)
  | probeBack (protocol : Nat) (source destination : List UInt8) (tos mtu : Nat)
  | maxSizes (k : PathKey)
  | setAcquiring4 (acquiring : Bool)
  /-- The stack sets whether the link loops the host's own transmissions back. -/
  | setLoopback (loopback : Bool)
  /-- The stack sets the IPv4 reassembly timeout in milliseconds. -/
  | setReassemblyTimeout (ms : Nat)
  /-- The stack turns `any_ip` on or off. -/
  | setAnyIp (on : Bool)
  /-- The stack sets the IPv4 default gateway, or none (RFC 1122 3.3.1.6: "A list
  of default gateways" "MUST be configurable"), with the Redirect it took out
before it changed the addresses or routes, if any. -/
  | setGateway4 (gateway : Option (List UInt8)) (learned : Option TakenRedirect)
  | releaseHeld
  /-- A transport took an ICMP error as about a datagram it sent, and hands
  its path report back (RFC 5927 4.1; Linux `tcp_v4_mtu_reduced`). -/
  | pathTooBig (r : PathReport)

/-- What IP hands down to the link: a frame, or a frame request the link
refused before octets were written. -/
inductive Down where
  | frame (f : StackBoundary.Frame)
  | request (nextHop : List UInt8) (bytes tos : Nat)

/-- What RFC 1122 and RFC 4443 leave to the host and the host fixes once:
whether it implements ICMP Timestamp (RFC 1122 3.2.2.8, MAY; a fixed node
setting, `Icmp4AllowedAction`), whether it implements processing of the IPv4
Timestamp option (RFC 1122 3.2.1.8 (e), OPTIONAL; defaults to `timestamps`),
which ICMPv6 types it hands to a protocol that defines them (RFC 4443 2.4 (b)),
and the parameters of its ICMPv6 error rate limit (RFC 4443 2.4 (f), MUST). -/
structure Choices where
  timestamps : Bool
  timestampOption : Bool := timestamps
  recognizes6 : Nat → Bool
  burst : Nat
  perSecond : Nat
  /-- Whether the node fragments an IPv4 Echo Reply longer than its path. One that does not
  truncates it (RFC 1122 3.2.2.6: "if sending the Echo Reply requires intentional fragmentation
  that is not implemented, the datagram MUST be truncated"). -/
  fragments4 : Bool := true
  /-- Whether the node fragments outgoing ICMPv6 Echo Replies exceeding the
  path limit (RFC 4443 4.2, RFC 8201 1). -/
  fragments6 : Bool := true
  /-- Whether exact duplicate IPv6 fragments are discarded as overlaps
  (RFC 5722 4, `IpProtoSpec.Ipv6Overlap true`). -/
  dropDuplicates6 : Bool := false
  /-- Whether a partial IPv4 fragment overlap discards the datagram. -/
  dropPartialOverlap4 : Bool := false
  /-- Whether the node accepts IPv6 jumbograms exceeding 2^32 - 1 octets
  (RFC 2675 2, optional). -/
  jumbograms6 : Bool := true
  /-- Whether the host discards either IPv4 source-route option on ingress. -/
  rejectSourceRoute4 : Bool := false
  /-- Granularity in milliseconds of the ICMPv6 error rate-limit tick
  (default 1000 ms = 1 second; 100 ms with `perSecond := 1` enforces the
  same 10 errors/s rate at 100 ms token-bucket resolution, RFC 4443 2.4 (f)). -/
  tickMs : Nat := 1000
  /-- Whether path MTU feedback requires a transport's validation, with the
  exception of IPv6 Packet Too Big messages quoting a local Echo Reply. -/
  restrictPmtuToTransportOrEchoReply : Bool := false
  /-- Whether a transport's validated IPv6 report that does not lower the
  path's estimate leaves the path's record and its time as they are (Linux
  `__ip6_rt_update_pmtu`), rather than restarting the record's time (RFC 8201
  4: no increase within five minutes of a Packet Too Big). -/
  pmtuLowerOnly6 : Bool := false
  /-- The host's own limit, no RFC's (DEVIATIONS, Some IPv6 fragments are discarded in silence): the
  last octet of a packet at which its Fragment header may start for the host to take the fragment.
  With `none` the header may start anywhere. -/
  lastFragmentHeader6 : Option Nat := none
  /-- The host's own limit (DEVIATIONS, The host keeps one IPv4 Redirect): a Redirect the host follows takes the
  place of every other IPv4 entry of the route cache, and an entry whose gateway the link gave up goes, with no
  list of failed gateways. Without it the host keeps as many entries as it likes (RFC 1122 3.3.1.3). -/
  oneRedirect4 : Bool := false

/-- The host profile's decision for IPv4 source-route options. -/
def SourceRouteAllowed4 (ch : Choices) (p : List UInt8) : Prop :=
  if ch.rejectSourceRoute4 then (options4 p).any sourceRoute = false else True

/-- The IPv4 path a datagram's octets name: its source, destination and
Type of Service (`sendKey`'s key for a SEND). -/
def key4 (b : List UInt8) : PathKey := ⟨false, source4 b, destination4 b, FictionetSpec.Ip.v4Tos b⟩

/-- The IPv4 path an `Ipv4Datagram` names: its source, destination and TOS. -/
def key4Datagram (d : Ipv4Datagram) : PathKey :=
  ⟨false, natBytes 4 d.header.src.toNat, natBytes 4 d.header.dst.toNat, d.header.tos.toNat⟩

/-- The IPv6 path a packet's octets name (`HandsLink6`'s key). -/
def key6 (b : List UInt8) : PathKey := ⟨true, source6 b, destination6 b, trafficClass6 b⟩

/-- The frame `f` carries the IPv4 datagram `d`: its octets encode `d` and its
TOS is `d`'s (RFC 1122 2.4, `HandsLink4`). The next hop is checked when it
leaves (`Step.out`). -/
def Carries4 (d : Ipv4Datagram) (f : StackBoundary.Frame) : Prop :=
  Ipv4Encodes d f.bytes ∧ f.tos = d.header.tos.toNat

/-- One or more frames carrying an IPv4 ICMP reply or error datagram `out`
within effective path limit `limit`: either a single frame `[f]` fitting
`limit`, or (when `out` exceeds `limit`, e.g., on a 68-octet minimum-MTU link
or reduced-PMTU path) a valid RFC 791 3.2 fragmentation (`Ipv4Fragmentation`)
into frames each fitting `limit`. -/
def Carries4Reply (limit : Nat) (out : Ipv4Datagram) (fs : List StackBoundary.Frame) : Prop :=
  (∃ f, fs = [f] ∧ Carries4 out f ∧ f.bytes.length ≤ limit) ∨
  (limit < out.header.totalLength.toNat ∧
    ∃ dgs : List Ipv4Datagram,
      FictionetSpec.Ip.Ipv4Fragmentation limit out dgs ∧
      fs.length = dgs.length ∧
      ∀ p ∈ dgs.zip fs, Carries4 p.1 p.2 ∧ p.2.bytes.length ≤ limit)

/-- The context of IPv4 ICMP errors at this host (`Icmp4ErrorContext`): a
host, the broadcasts of its connected networks and of the Link-Local prefix, its addresses, and the
transport protocols it supports, `supports`. -/
def errorContext4 (cfg : HostConfig) (supports : Nat → Bool) : Icmp4ErrorContext where
  isRouter := false
  srcIsBroadcast a := (cfg.broadcast4 (natBytes 4 a.toNat) || linkLocalBroadcast4 (natBytes 4 a.toNat)) = true
  host := hostAddresses cfg
  supportsProtocol := supports
  arrivalNetwork a := cfg.onNet4 (natBytes 4 a.toNat) = true
  requiredOptionAbsent _ := False

/-- The routing state after a Redirect (`RedirectReceived4`, RFC 1122 3.2.2.2). In a host that keeps one Redirect no
IPv4 entry but its own is left once the host follows it. -/
def RedirectKept4 (cfg : HostConfig) (ch : Choices) (st : HostPaths) (sender : List UInt8) (k : PathKey)
    (g : List UInt8) (st' : HostPaths) : Prop :=
  RedirectReceived4 cfg st sender k g st' ∧
    (ch.oneRedirect4 = true → RedirectAcceptable4 cfg st sender k g →
      ∀ e ∈ st'.routes, e.key.ipv6 = false → st'.route k = some e)

/-- How an accepted IPv4 ICMP message `p` is answered at millisecond time `now`
(`Icmp4AllowedAction` with this host's addresses, routes, its fixed choices and the outbound reply
path's effective send limit — never the reversed inbound
key `key4 p`; it originates no Echo of its own), and what the answer leaves: an Echo or Timestamp
Reply owed as `owe` (whole or fragmented within the outbound limit via `Carries4Reply`), a
Redirect's route change (`RedirectKept4`, keyed by the quoted datagram's source, destination and TOS, RFC 1122
3.2.2.2), a Datagram Too Big PMTU reduction (`TooBigReceived4`, RFC 1191 3), or nothing. A message
`rfc/ip` does not accept (`ValidIcmp`) is discarded.

`cache` holds the path MTUs that the host learned. They bound a reply as they bound a send (`sendLimit4`): "it MUST reduce
its estimate of the PMTU for the relevant path" (RFC 1191 3). An estimate whose time has passed bounds it until the host
forgets it (`Aged`).

`longest` is the most octets of data in a datagram that the host receives (MMS_R, RFC 1122 3.3.2). A request with more data gets a
reply or none, if it is longer than the link's MTU too: no RFC has a host take such a datagram (rfc/ip/DEVIATIONS.md). -/
def Answer4 (cfg : HostConfig) (ch : Choices) (now : Nat) (st : HostPaths) (cache : Pmtu4Cache)
    (longest : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (act : Icmp4Action) (owe : List StackBoundary.Frame)
    (st' : HostPaths) : Prop :=
  (IcmpAccepted4 cfg p link ch.timestampOption →
    ∃ d, ipv4Meaning p false ch.timestampOption = some d ∧
      ((∀ e, ¬ FictionetSpec.Ip.Icmp4HasError d.payload e) →
        ∃ x spec, icmp4Meaning d.payload = some x ∧
          SpecDest cfg false (destination4 p) spec ∧
          let qSrc := match x with
            | .redirect _ _ q => source4 q
            | _ => spec.getD []
          let qTos := match x with
            | .redirect _ _ q => FictionetSpec.Ip.v4Tos q
            | _ => 0
          let replyKey : PathKey := match act with
            | .reply out => key4Datagram out
            | _ => ⟨false, spec.getD [], source4 p, FictionetSpec.Ip.v4Tos p⟩
          let limit := st.sendLimit cfg replyKey
          let replyLimit := min cfg.mtu4 (if cfg.discover4 then limit else cache.limit limit (addr4 replyKey.destination))
          ∃ rAt tAt rc tc,
            let emtuS := if ch.fragments4 then none else some replyLimit
            Icmp4AllowedAction (hostAddresses cfg)
              (fun g => cfg.onNet4 (natBytes 4 g.toNat) = true)
              (fun dst gw => FirstHop cfg st ⟨false, qSrc, natBytes 4 dst.toNat, qTos⟩ (natBytes 4 gw.toNat))
              (addr4 (spec.getD [])) emtuS rAt tAt rc tc ch.timestamps []
              d x act ∧
            match act with
            | .reply out =>
                (Carries4Reply replyLimit out owe ∨
                 (owe = [] ∧ ((¬ ∃ hop, FirstHop cfg st (key4Datagram out) hop) ∨
                   (cfg.mtu4 < FictionetSpec.Ip.v4TotalLength p ∧ longest < (payload4 p).length)))) ∧
                st' = st
            | .updateRoute dst g _ => owe = [] ∧
                let k : PathKey := ⟨false, qSrc, natBytes 4 dst.toNat, qTos⟩
                RedirectKept4 cfg ch st (source4 p) k (natBytes 4 g.toNat) st'
            | .toTransport _ (.destinationUnreachable c nextMtu q) =>
                owe = [] ∧
                if c.toNat = 4 ∧ !ch.restrictPmtuToTransportOrEchoReply then
                  TooBigReceived4 cfg st now (key4 q) ((nextMtu.map BitVec.toNat).getD 0)
                    (FictionetSpec.Ip.v4TotalLength q) (FictionetSpec.Ip.v4HeaderLen q) st'
                else st' = st
            | _ => owe = [] ∧ st' = st) ∧
      ((∃ e, FictionetSpec.Ip.Icmp4HasError d.payload e) → act = .discard ∧ owe = [] ∧ st' = st)) ∧
  (¬ IcmpAccepted4 cfg p link ch.timestampOption → act = .discard ∧ owe = [] ∧ st' = st)

/-- One or more frames carrying an IPv6 Echo Reply `out` within path limit
`limit`: either a single frame `[f]` fitting `limit` (`ident = none`), or a
valid RFC 8200 4.5 / RFC 7112 5 source fragmentation of `out` (`Ipv6Split` +
`Ipv6Fragmentation`, `ident = some i`) into frames fitting `limit` (for RFC 4443
4.2, the Echo Reply can be larger than the Path MTU and therefore may need to
be fragmented by the originating node). -/
def Carries6Reply (cfg : HostConfig) (limit : Nat) (out : List UInt8)
    (fs : List StackBoundary.Frame) (ident : Option (BitVec 32)) : Prop :=
  (ident = none ∧ ∃ f, fs = [f] ∧ f.bytes = out ∧ f.bytes.length ≤ limit ∧ f.tos = trafficClass6 out) ∨
  (∃ (i : BitVec 32) (upperLen : Nat) (parts : Ipv6Parts) (pkts : List FictionetSpec.Ip.Bytes),
    ident = some i ∧
    Ipv6Split (protocolConfig6 cfg) upperLen out parts ∧
    Ipv6Fragmentation limit i parts pkts ∧
    fs.length = pkts.length ∧
    ∀ p ∈ pkts.zip fs, p.2.bytes = p.1 ∧ p.2.tos = trafficClass6 p.1)

/-- A host with no configured IPv6 buckets keeps no learned path estimate. -/
def cachedTooBig6 (cacheSlots : Nat) (cfg : HostConfig) (st : HostPaths) (now : Nat)
    (k : PathKey) (reported : Nat) (sent : Bool) (next : HostPaths) : Prop :=
  if cacheSlots = 0 then next = st else TooBigReceived6 cfg st now k reported sent next

/-- The IPv6 path a transport's report names, by its destination; its record
is kept under the bucket the destination picks (`State.cfg6`). -/
def reportKey6 (r : PathReport) : PathKey := ⟨true, [], r.destination, 0⟩

/-- Whether an IPv4 address is a unicast one a path can lead to: not on
"this network" (0/8), not loopback (127/8), not multicast or reserved
(224/3) (RFC 1122 3.2.1.3), and not 169.254.255.255, "the broadcast address for
the Link-Local prefix" (RFC 3927 2.6.2). -/
def unicast4 (d : BitVec 32) : Prop :=
  d.toNat / 2 ^ 24 ≠ 0 ∧ d.toNat / 2 ^ 24 ≠ 127 ∧ d.toNat / 2 ^ 28 < 14 ∧ d ≠ 0xA9FEFFFF#32

instance (d : BitVec 32) : Decidable (unicast4 d) := by unfold unicast4; infer_instance

/-- A transport's validated report `r`, taken at `now` by the host in state
`q`, leaves the paths `paths` and the IPv4 cache `cache`. IPv4 (RFC 1191 5,
7): a report of a path to a unicast destination lowers that destination's
bucket as `Pmtu4Cache.learn` does, and restarts its time
(`Pmtu4Cache.learnAt`, RFC 1191 3); any other changes nothing. IPv6 (RFC 8201
4): the path's estimate is lowered as `TooBigReceived6` asks for a packet this
node sent (a report below 1280 octets is discarded there); with
`pmtuLowerOnly6`, a report that does not lower the estimate changes nothing. -/
def PathReported (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat) (r : PathReport)
    (paths : HostPaths) (cache : Pmtu4Cache) : Prop :=
  if r.ipv6 then
    cache = q.pmtu4 ∧
      if ch.pmtuLowerOnly6 = true ∧ q.paths.estimate (q.cfg6 cfg) (reportKey6 r) ≤ r.mtu then
        paths = q.paths
      else cachedTooBig6 q.pmtu6Slots (q.cfg6 cfg) q.paths now (reportKey6 r) r.mtu true paths
  else
    paths = q.paths ∧
      cache = if unicast4 (addr4 r.destination) then
        q.pmtu4.learnAt cfg.mtu4 (addr4 r.destination) r.mtu r.total r.header now else q.pmtu4

/-- The state after the host ages its learned estimates at `now` (RFC 1191
6.3, RFC 8201 5.3): the IPv4 buckets `keep4` rejects are emptied, and the
IPv6 records `keep6` rejects are dropped, each only once its path may
increase (`Ipv4PmtuIncreaseAllowed`: five minutes after its last Datagram
Too Big, RFC 1191 3; `Ipv6PmtuIncreaseAllowed`: five minutes after its last
Packet Too Big, RFC 8201 4). The state records when (`aged`); nothing else
changes. -/
def Aged (q : State) (now : Nat) (keep4 : Nat → Bool) (keep6 : PathEntry → Bool)
    (q' : State) : Prop :=
  (∀ i, keep4 i = false → (q.pmtu4.entry i).isSome = true →
    Ipv4PmtuIncreaseAllowed now (q.pmtu4.tooBigAt i) none) ∧
  (∀ e ∈ q.paths.paths, keep6 e = false →
    e.key.ipv6 = true ∧ Ipv6PmtuIncreaseAllowed now e.tooBigAt) ∧
  q' = { q with pmtu4 := q.pmtu4.keep keep4,
                paths := { q.paths with paths := q.paths.paths.filter keep6 },
                aged := now }

/-- An ineligible transport quote can still contain an IPv6 header and path. -/
def discardPaths6 (cfg : HostConfig) (st : HostPaths) (now : Nat)
    (sent : List (List UInt8 × List UInt8)) (refused : Bool) (message : Icmp6Message)
    (next : HostPaths) (cacheSlots : Nat := 61) : Prop :=
  match message with
  | .packetTooBig mtu q =>
      if refused = false ∧ invokingProtocol q ≠ none then
        cachedTooBig6 cacheSlots cfg st now (key6 q) mtu.toNat
          (decide ((source6 q, destination6 q) ∈ sent)) next
      else next = st
  | _ => next = st

/-- The quote has a currently held source and reaches the Echo Reply header
directly or after a Fragment header at offset zero. No send history is read. -/
def localEchoReplyQuote6 (heldSource : List UInt8 → Bool) (q : List UInt8) : Bool :=
  decide (FictionetSpec.Ip.v6Version q = 6) && heldSource (source6 q) &&
    (if v6NextHeader q = 44 then
      decide (56 ≤ q.length ∧ 16 ≤ v6PayloadLength q ∧ byteAt q 40 = 58 ∧ fragOffset q 40 = 0 ∧
        byteAt q 48 = 129 ∧ byteAt q 49 = 0)
    else
      decide (48 ≤ q.length ∧ 8 ≤ v6PayloadLength q ∧ v6NextHeader q = 58 ∧
        byteAt q 40 = 129 ∧ byteAt q 41 = 0))

/-- IP applies a qualifying Echo Reply report to the existing IPv6 cache.
A report at or above the current estimate leaves the entry and its time alone. -/
def echoReplyTooBigPaths6 (cfg : HostConfig) (st : HostPaths) (now : Nat)
    (heldSource : List UInt8 → Bool) (message : Icmp6Message) (next : HostPaths)
    (cacheSlots : Nat) : Prop :=
  match message with
  | .packetTooBig mtu q =>
      if localEchoReplyQuote6 heldSource q = true ∧
          ipv6MinMtu ≤ mtu.toNat ∧ mtu.toNat < st.estimate cfg (key6 q) then
        cachedTooBig6 cacheSlots cfg st now (key6 q) mtu.toNat true next
      else next = st
  | _ => next = st

/-- The octets of data a reassembly has room for: the slot's, or what the host says it can receive, and no more than the
65,535 octets Payload Length can say (RFC 8200 4.5). -/
def room6 (cfg : HostConfig) (q : State) : Nat := min (q.reassembly_data4.getD (cfg.emtu6 - 40)) 65535

/-- How an accepted ICMPv6 message is answered at millisecond time `now` (`Icmp6AllowedAction` with
this node's addresses, fixed choices, and RFC 6980 5 `hadFragmentHeader`, which defaults to
`hasFragmentHeader6 p` and is passed as `true` for reassembled packets; a Packet Too Big reporting
less than 1280 octets is discarded, and a Packet Too Big quoting nothing this node sent in `sent6`
may be refused, RFC 8201 4), any Echo Reply owed (whole or source-fragmented within
`min cfg.mtu6 (st.sendLimit cfg (key6 out))`, with the RFC 8200 4.5 bound on using an Identification again), and any
Packet Too Big PMTU reduction (`TooBigReceived6`, RFC 8201 4). With transport validation required,
IP must still lower an enabled path estimate for a qualifying Echo Reply quote
(`echoReplyTooBigPaths6`), including when the report was reassembled. Reports quoting
ICMPv6 stay at IP in that profile. A message that fails
`Icmp6HasError` (truncated, bad checksum, or undefined Echo code, RFC 4443 2.3 and 4) is discarded.

`room` is the most octets of data in a packet that the host receives (`room6`). A request with more gets a reply or none, if the
packet is longer than the link's MTU too: "the node must be able to accept packets as large as that link's MTU" (RFC 8200 5), and
no longer ones. -/
def Answer6 (cfg : HostConfig) (ch : Choices) (now : Nat) (st : HostPaths)
    (sent6 : List (List UInt8 × List UInt8))
    (sent6Frag : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes))
    (room : Nat) (p : List UInt8) (position : Nat)
    (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes))
    (st' : HostPaths) (hadFragmentHeader : Bool := hasFragmentHeader6 p)
    (cacheSlots : Nat := 61) (heldSource : List UInt8 → Bool) : Prop :=
  let m := slice p position (limit6 p - position)
  ((∀ e, ¬ FictionetSpec.Ip.Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) m e) →
    ∃ x refused, FictionetSpec.Ip.icmp6Meaning m = some x ∧
      (refused = true → ∃ mtu q, x = .packetTooBig mtu q ∧
        (mtu.toNat < FictionetSpec.Ip.ipv6MinMtu ∨ (source6 q, destination6 q) ∉ sent6)) ∧
      (if ch.restrictPmtuToTransportOrEchoReply &&
          (match x with
           | .packetTooBig _ q => deliveredQuotedProtocol6 q == some 58
           | _ => false) then
        act = .discard
      else
        Icmp6AllowedAction (protocolConfig6 cfg) ch.recognizes6 refused (nodeAddresses cfg)
          (addr6 (source6 p)) (addr6 (destination6 p)) m x act false hadFragmentHeader) ∧
      match act with
      | .reply out =>
          ((∃ ident, Carries6Reply cfg (min cfg.mtu6 (st.sendLimit cfg (key6 out))) out owe ident ∧
            sent6Frag' = sent6Frag ++
              (match ident with
               | none => []
               | some i => [(now, addr6 (source6 out), addr6 (destination6 out), i, out)]) ∧
            (ident.isSome → Ipv6IdentificationCounted cfg.mdl sent6Frag')) ∨
           (owe = [] ∧ sent6Frag' = sent6Frag ∧
            ((¬ ∃ hop, FirstHop cfg st (key6 out) hop) ∨
             (ch.fragments6 = false ∧ min cfg.mtu6 (st.sendLimit cfg (key6 out)) < out.length) ∨
             (cfg.mtu6 < limit6 p ∧ room < m.length)))) ∧
            st' = st
      | .toUpperLayer _ (.packetTooBig mtu q) =>
          owe = [] ∧ sent6Frag' = sent6Frag ∧
          if ch.restrictPmtuToTransportOrEchoReply then st' = st
          else cachedTooBig6 cacheSlots cfg st now (key6 q) mtu.toNat
            (decide ((source6 q, destination6 q) ∈ sent6)) st'
      | .discard =>
          owe = [] ∧ sent6Frag' = sent6Frag ∧
          if ch.restrictPmtuToTransportOrEchoReply then
            echoReplyTooBigPaths6 cfg st now heldSource x st' cacheSlots
          else discardPaths6 cfg st now sent6 refused x st' cacheSlots
      | _ => owe = [] ∧ sent6Frag' = sent6Frag ∧ st' = st) ∧
  ((∃ e, FictionetSpec.Ip.Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) m e) →
    act = .discard ∧ owe = [] ∧ sent6Frag' = sent6Frag ∧ st' = st)

/-- The IPv6 answer to a rejected packet `p` addressed to this node that failed
with error `e` at millisecond time `now`, after errors sent at millisecond
times `past`: what `Icmp6RejectionReport` allows (RFC 8200 4, 4.2, 4.4, 4.5;
RFC 4443 2.4), converting timestamps to seconds for `Icmp6RateLimited`. -/
def Reject6 (cfg : HostConfig) (ch : Choices) (now : Nat) (past : List Nat) (p : List UInt8)
    (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame) : Prop :=
  Addressed6 cfg p ∧
  ∃ report, Icmp6RejectionReport (protocolConfig6 cfg) (nodeAddresses cfg)
    ⟨p, group, cfg.anycast6 (source6 p), false⟩ e ch.burst ch.perSecond (now / ch.tickMs)
    (past.map (· / ch.tickMs)) report ∧
    match report, owe with
    | none, none => True
    | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
    | _, _ => False

/-- The error `out` is the error `full` about `orig`, its quote cut to what a datagram of `limit` octets holds. Only when
`limit` is too small for the least quote: "Every ICMP error message includes the Internet header and at least the first 8 data
octets" (RFC 1122 3.2.2). Then the datagram is as long as `limit`: the 20 octets of its header, the 8 of the message, and the
longest quote that fits, under a checksum of its own. Linux cuts so (`__icmp_send`; rfc/ip/DEVIATIONS.md). That `full` has no
options is no rule of RFC 1122: it limits the departure to the errors this stack sends. -/
def QuoteCut (limit : Nat) (orig : List UInt8) (full out : Ipv4Datagram) : Prop :=
  limit < 28 + min orig.length (v4HeaderLen orig + 8) ∧ full.header.options = [] ∧
  out.payload = withChecksum (full.payload.take (limit - 20)) 2 ∧
  out.header = { full.header with totalLength := BitVec.ofNat 16 limit, checksum := out.header.checksum }

/-- The IPv4 answer to a datagram `p` handed back for `why`: empty, or a
Protocol or Port Unreachable `Icmp4ErrorResponse` allows (RFC 1122 3.2.2
forbids one for a broadcast, a link broadcast, an ICMP error, a source that
is not one host), carried whole or fragmented within the outbound path's effective limit
(`Carries4Reply`), or with its quote cut to that limit when even the least quote does not fit
(`QuoteCut`). The transports above have the datagram's protocol exactly when `why` is not
`noTransport`. The offending datagram is read as `Ipv4Arrival.octets` states it: "as received, up
to Total Length" (`datagram4`, as `rfc/ip`'s own RECV builds its error context). -/
def HandBack4 (cfg : HostConfig) (st : HostPaths) (p : List UInt8) (link : StackBoundary.LinkCast)
    (why : HandBack) (owe : List StackBoundary.Frame) : Prop :=
  owe = [] ∨
  ∃ full out x,
    let limit := min cfg.mtu4 (st.sendLimit cfg (key4Datagram full))
    (out = full ∨ QuoteCut limit (datagram4 p) full out) ∧ Carries4Reply limit out owe ∧
    Icmp4ErrorResponse (errorContext4 cfg (fun n => decide (n ≠ v4Protocol p ∨ why ≠ .noTransport)))
      ⟨datagram4 p, link, broadcastTo4 cfg (destination4 p)⟩
      (match why with
        | .noTransport => Icmp4Cause.protocolUnreachable
        | .noPort => Icmp4Cause.portUnreachable) full x

/-- The IPv6 answer to a packet `p` handed back for `why` at millisecond time
`now`, after errors sent at millisecond times `past`: what `Icmp6ReportFor`
allows with this node's rate limit (in seconds), a Port Unreachable (RFC 4443
3.1), or for no transport a Parameter Problem, unrecognized Next Header (RFC
8200 4), the packet's upper-layer protocol then being one the node does not
recognize. -/
def HandBack6 (cfg : HostConfig) (ch : Choices) (now : Nat) (past : List Nat) (p : List UInt8)
    (group : Bool) (why : HandBack) (owe : Option StackBoundary.Frame) : Prop :=
  ∃ protocol position, Accepted6 cfg p protocol position ∧
    let cfg' := match why with
      | .noTransport => { cfg with upper6 := fun n => decide (n ≠ protocol) && cfg.upper6 n }
      | .noPort => cfg
    ∃ cause report, (why = .noPort → cause = Icmp6Cause.portUnreachable) ∧
      (why = .noTransport → ∃ ptr, cause = Icmp6Cause.headerError (.nextHeaderUnrecognized ptr)) ∧
      Icmp6ReportFor (protocolConfig6 cfg') (nodeAddresses cfg)
        ⟨p, group, cfg.anycast6 (source6 p), false⟩
        cause False ch.burst ch.perSecond (now / ch.tickMs) (past.map (· / ch.tickMs)) report ∧
      match report, owe with
      | none, none => True
      | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
      | _, _ => False

/-- An IPv6 packet a SEND `req` makes: `Ipv6Built` (enforcing `Ipv6Encodes`
and `Ipv6NodeMaySend`, RFC 8200 3, RFC 4291 2.5.2, 2.5.3, 2.7). -/
abbrev Sends6 (cfg : HostConfig) (req : Send) (f : StackBoundary.Frame) : Prop :=
  Ipv6Built cfg req f

/-- The IPv6 packet `full` rebuilt from the reassembly `r` is an accepted
ICMPv6 Packet Too Big reporting `mtu` about the invoking packet `q0`: the
reassembly was not abandoned and is not too long, the packet is addressed to
this node with an ICMPv6 upper layer, and the message has no error (the
conditions under which `completeReasmIcmp6` reads it and its `Answer6`
applies `TooBigReceived6`). -/
def HeldTooBig6 (cfg : HostConfig) (r : Reassembly) (full : List UInt8) (mtu : BitVec 32)
    (q0 : List UInt8) : Prop :=
  r.abandoned = false ∧ ¬ r.TooLong ∧
  ∃ position, Accepted6 cfg full 58 position ∧
    (∀ e, ¬ FictionetSpec.Ip.Icmp6HasError (addr6 (source6 full)) (addr6 (destination6 full))
      (slice full position (limit6 full - position)) e) ∧
    FictionetSpec.Ip.icmp6Meaning (slice full position (limit6 full - position)) =
      some (.packetTooBig mtu q0)

/-- The paths after the held finished reassembly `k` (fragments `r`, `n`
octets after its first fragment `z`) is let go at millisecond time `now`
without being handed up (`releaseHeld`). The node received the packet whether
or not a transport takes it, so an IPv6 packet rebuilt from the reassembly
that is an accepted Packet Too Big changes the paths as `TooBigReceived6`
says, as when it is handed up (`completeReasmIcmp6`, RFC 8201 4: "When a node
receives a Packet Too Big message, it must reduce its estimate of the PMTU for
the relevant path"); any other packet leaves them. -/
def HeldReleased (cfg : HostConfig) (q : State) (now : Nat) (k : Key) (r : Reassembly) (n : Nat)
    (z : Zero) (paths : HostPaths) : Prop :=
  match k with
  | .v6 .. =>
      ∃ body code, Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        ((∃ mtu q0, HeldTooBig6 cfg r (rebuildEcn6 z body code) mtu q0 ∧
            cachedTooBig6 q.pmtu6Slots cfg q.paths now (key6 q0) mtu.toNat
              (decide ((source6 q0, destination6 q0) ∈ q.sent6)) paths) ∨
         ((¬ ∃ mtu q0, HeldTooBig6 cfg r (rebuildEcn6 z body code) mtu q0) ∧ paths = q.paths))
  | .v4 .. => paths = q.paths

/-- A released IPv4 ICMP datagram uses its reassembled bytes and actual link cast
for the path observation. Other released datagrams preserve the cache. -/
def HeldReleasedCache4 (cfg : HostConfig) (timestamps : Bool) (q : State) (now : Nat) (k : Key)
    (r : Reassembly) (n : Nat) (z : Zero) (packet4 : Option (List UInt8 × StackBoundary.LinkCast))
    (cache : Pmtu4Cache) : Prop :=
  match k, packet4 with
  | .v6 .., none => cache = q.pmtu4
  | .v4 .., none => FictionetSpec.Ip.v4Protocol z.header ≠ 1 ∧ cache = q.pmtu4
  | .v4 .., some (full, link) =>
      (∃ body code, Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = reassembledEcn4 z.header n code ++ body) ∧
      (link != .unicast) = z.linkGroup ∧
      let eligible := Accepted4 cfg full link timestamps ∧ FictionetSpec.Ip.v4Protocol full = 1
      (eligible → cache = q.pmtu4.observeIcmp cfg now full link) ∧ (¬ eligible → cache = q.pmtu4)
  | .v6 .., some _ => False

/-- A message that the host does not send because its memory refused the octets it asked for, by what the message is about. -/
inductive Lost where
  /-- The answer to the packet `b`. -/
  | answer (b : Below)
  /-- The error at `now` for the datagram `p` that a transport handed back. -/
  | handedBack (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack)
  /-- The answer to the datagram that the reassembly `k` made. -/
  | completed (k : Key)
  /-- The Time Exceeded of the reassembly `k`, which ended at `now`. -/
  | ended (now : Nat) (k : Key)

/-- What happens at IP's sides. -/
inductive Ev where
  /-- The memory refused `no`, the octets for one message. This message is lost, and nothing else (`Loses`). -/
  | refused (lost : Lost) (no : Machines.Storage.Refusal)
  | recv4 (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
  | recv6 (p : List UInt8) (group : Bool) (out : Upward)
  | reject6 (now : Nat) (p : List UInt8) (group : Bool) (e : Ipv6Error)
      (owe : Option StackBoundary.Frame)
  | icmp4 (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
      (act : Icmp4Action) (owe : List StackBoundary.Frame)
  | icmp6 (now : Nat) (p : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action)
      (owe : List StackBoundary.Frame)
  | handBack4 (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack)
      (owe : List StackBoundary.Frame)
  | handBack6 (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack)
      (owe : Option StackBoundary.Frame)
  | send4 (now clockMs : Nat) (req : Send) (r : Ipv4SendResult) (frames : List StackBoundary.Frame)
      (u : StackBoundary.SendResult)
  /-- A SEND whose octets are not written, which the link refused before they
  were (a local network error, RFC 791 3.3). -/
  | send4Unsent (now clockMs : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal)
      (nextHop : List UInt8) (bytes tos : Nat)
  /-- A SEND whose octets are not written, which IP refuses for `why`. -/
  | send4Refused (now clockMs : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal)
  | send6 (now : Nat) (req : Send) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult)
  /-- The IPv6 form of `send4Unsent`. -/
  | send6Unsent (now : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal)
      (nextHop : List UInt8) (bytes tos : Nat)
  /-- The IPv6 form of `send4Refused`. -/
  | send6Refused (req : SendRequest) (why : StackBoundary.SendRefusal)
  /-- An ICMP error IP passed up for the transport of `protocol` is handed
  back: no transport takes it. Nothing answers it (RFC 1122 3.2.2: no ICMP
  error message is sent as the result of receiving one). -/
  | errorBack (protocol : Nat) (e : Error)
  | out (now : Nat) (f : StackBoundary.Frame)
  | outUnsent (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
  /-- The first ICMPv6 message owed is longer than its path or link now
  allows, a Packet Too Big having lowered the path's PMTU, or the link a
  smaller link MTU (RFC 4861 6.3.4), since it was decided: it is dropped, not
  sent (RFC 8201 4, 5.4). -/
  | outTooBig (now : Nat) (f : StackBoundary.Frame)
  | frag4 (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
  /-- An IPv4 fragment is discarded, and the reassembly of its datagram ends with it: it overlaps the stored octets in part, or it
  carries no data. -/
  | discardOverlap4 (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
  | completeReasm4 (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
  | completeReasmIcmp4 (now : Nat) (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast)
      (out : Upward) (act : Icmp4Action) (owe : List StackBoundary.Frame)
  | dropReasm4 (k : Key)
  | expireReasm4 (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
  | frag6 (now : Nat) (p : List UInt8) (group : Bool) (position field : Nat)
  | completeReasm6 (k : Key) (full : List UInt8) (group : Bool) (out : Upward)
  | completeReasmIcmp6 (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (out : Upward)
      (act : Icmp6Action) (owe : List StackBoundary.Frame)
  /-- The packet `full` that a reassembly makes has a Fragment header of its own, at `position`: it is kept as a fragment, as if it
  had come whole. RFC 8200 4.1: "IPv6 nodes must accept and attempt to process extension headers in any order and occurring any
  number of times in the same packet". -/
  | completeReasmFrag6 (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (position field : Nat)
  | completeReasmReject6 (now : Nat) (k : Key) (full : List UInt8) (group : Bool)
      (e : Ipv6Error) (owe : Option StackBoundary.Frame)
  | dropReasm6 (k : Key)
  /-- Caller released the currently held completed reassembled datagram via
  `Holds::release(now, None)` without taking it via `Takes::held`
  (`LayerRfc.HeldThen.drop`). Takes `FromTransport.releaseHeld` from above
  (matching `LayerRfc.Calls.Ev.released` via `RfcFormIpReading.ipReading.released`)
  and requires `q.held = some k`, so a completed datagram can never be dropped
  silently without an upper release, nor can one release drop any other slot.
  In a composed stack, `LayerJoin.chain_arrive` immediately invokes
  `LayerJoin.chain_held` (`layer.held_through`) on `Arrival::Held`, and
  `LayerRfc.Reach.release` / `LayerRfc.Reach.heldRefused` ensure no reachable
  state remains in an unreleased `Held` state. At millisecond time `now`, the
  paths and the IPv4 cache follow the same observations as delivered notices. -/
  | releaseHeld (now : Nat) (k : Key) (packet4 : Option (List UInt8 × StackBoundary.LinkCast) := none)
  | expireReasm6 (now : Nat) (k : Key) (owe : Option StackBoundary.Frame)
  | advice (sense : Advice) (k : PathKey)
  | linkFailure (f : StackBoundary.LinkFailure)
  /-- The link could not resolve `nextHop` (RFC 4861 7.2.2): the ICMP
  messages owed to it can never leave and are dropped, and the IPv4 route
  cache entries through it go, or the router counts as failed (RFC 1122
  3.3.1.4, `NextHopUnresolved`). -/
  | linkUnreachable (nextHop : List UInt8) (silent : Bool)
  | raise (now : Nat) (k : PathKey) (pmtu : Nat)
  | forget (now : Nat) (k : PathKey)
  | maxSizes (k : PathKey) (mmsR mmsS : Nat)
  | linkMtu (l : StackBoundary.LinkParameters)
  /-- The link reported what became of an IPv6 address (RFC 4862 5.4, 5.4.5). -/
  | linkAddress (r : StackBoundary.AddressReport)
  | setAcquiring4 (acquiring : Bool)
  /-- The stack set whether the link loops the host's own transmissions back. -/
  | setLoopback (loopback : Bool)
  /-- The stack asked to set the IPv4 reassembly timeout to `ms` milliseconds;
  `ok` is whether the host takes it (`HostConfig.timeoutOk`; RFC 1122 3.3.2:
  "There MUST be a reassembly timeout"). A refused timeout leaves the host as
  it was. -/
  | setReassemblyTimeout (ms : Nat) (ok : Bool)
  /-- `any_ip` was turned on or off. This host has no static route
  (`AnyIpAccepts4`, `AnyIpAccepts6` take nothing with none, on or off), so it
  takes the same datagrams and may send from the same addresses as before, and
  every message owed stays owed to its hop. -/
  | setAnyIp (on : Bool)
  /-- The IPv4 default gateway became `gateway`, or none (RFC 1122 3.3.1.6). The
  route cache and the messages owed follow it (`HostStep`); of a Redirect
  `learned` handed in, taken out before the addresses or routes changed, what
  stands is put back. -/
  | setGateway4 (gateway : Option (List UInt8)) (learned : Option TakenRedirect)
  /-- At `now`, a transport's validated report `r` of a path (`PathReported`)
  changes that path's estimate. -/
  | pathTooBig (now : Nat) (r : PathReport)
  /-- At `now`, the host ages its learned estimates (RFC 1191 6.3, RFC 8201
  5.3): the IPv4 buckets `keep4` rejects and the IPv6 records `keep6` rejects
  are forgotten, so their paths are back at the first-hop MTU (`Aged`). -/
  | age (now : Nat) (keep4 : Nat → Bool) (keep6 : PathEntry → Bool)

/-- The request that the memory refused, where the event is the loss of a message. -/
def Ev.refusal : Ev → Option Machines.Storage.Refusal
  | .refused _ no => some no
  | _ => none

end FictionetSpec.Ip.Host.Whole
