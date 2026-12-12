import RfcRefines
import Ip.Facts.Transport
import Ip.Facts.HostPaths

/-! # `rfc/ip` read as core's `Rfc`, for a whole host

`RfcFormIp.lean` reads the host rules of `rfc/ip` for a datagram that goes
up, a transport's IPv4 SEND, advice and the host's own path changes. A host
does more at IP's sides, and `rfc/ip` says what of each; this file reads
those rules too, as they are, over one state, so that every item a host's IP
takes or gives is an input or output of an event the RFC allows:

* a whole IPv4 datagram that is not an ICMP message the host accepts goes up
  by `Recv4` (RFC 791 3.3, RFC 1122 3.4), an IPv6 packet by `Recv6` (RFC 8200
  4), as in `RfcFormIp`;
* a malformed IPv6 packet addressed to this node may be answered by a
  Parameter Problem as `Icmp6RejectionReport` allows (RFC 8200 4, 4.2, 4.4,
  4.5; RFC 4443 2.4 (e), (f));
* an accepted ICMP message is passed to the transport its quote names by
  `RecvIcmp4` and `RecvIcmp6` (RECV_ICMP, RFC 1122 3.2.2, 3.4; RFC 4443 2.4
  (d)), answered by `Icmp4AllowedAction` (RFC 792, RFC 1122 3.2.2.x) and
  `Icmp6AllowedAction` (RFC 4443 4.1, 4.2; RFC 8201 4), and updates PMTU
  estimates (`TooBigReceived4`, `TooBigReceived6`; RFC 1191 3, RFC 8201 4)
  and Redirect routes (`RedirectReceived4`, RFC 1122 3.2.2.2, keyed on the
  quoted datagram's source, destination and TOS);
* a datagram IP passed up that the transports hand back (carrying its
  original link-layer cast so link broadcast/multicast restrictions cannot
  be bypassed, RFC 1122 3.2.2, RFC 4443 2.4 (e.4)-(e.5)) may be answered
  with Destination Unreachable or Parameter Problem only as
  `Icmp4ErrorResponse` and `Icmp6ReportFor` allow;
* a transport's SEND of an IPv4 datagram is sent or refused by `Ipv4Send`,
  its frames by `HandsLink4`, its SEND result by `SendResultUp4`, and its
  Identification uniqueness by `Ipv4IdentificationUnique` (RFC 6864); of an
  IPv6 packet, by `Ipv6Built` (`Ipv6Encodes` + `Ipv6NodeMaySend`),
  `HandsLink6`, `SendResultUp6`, `Ipv6DontFragmentHonored`, and
  `Ipv6NdNoFragment` (RFC 6980 5). When the link below refuses a SEND, IP
  passes that local-network error up (`send4Unsent`, `send6Unsent`) with the
  exact length and TOS of the built datagram;
* an ICMP message the host decided to send leaves later, to a first hop of
  its path (`out`: `FirstHop`, `CacheAfterSend`, within both the link MTU
  and `sendLimit`, RFC 791 3.2, RFC 8201 1), or is dropped if the link below
  refuses it (`outUnsent`, RFC 1122 3.2.2), or, an ICMPv6 message longer than
  its path allows after a Packet Too Big lowered the path's PMTU, is dropped
  (`outTooBig`, RFC 8201 4, 5.4);
* reassembly (`frag4`, `completeReasm4`, `expireReasm4`, `frag6`,
  `completeReasm6`, `expireReasm6`; RFC 1122 3.3.2, RFC 8200 4.5, RFC 5722 4),
  and, when every reassembly resource is in use, a new datagram taking the
  place of the unfinished one begun earliest (`evictReasm4`, `evictReasm6`);
* a held reassembled packet let go without being handed up (`releaseHeld`):
  a Packet Too Big in it still lowers its path (`HeldReleased`, RFC 8201 4);
* advice, a link failure and the host's own path changes as in `RfcFormIp`;
* a transport's report of a path it validated (`pathTooBig`, `PathReported`;
  RFC 1191 5 and 7, RFC 8201 4, RFC 5927 4.1), and the aging of learned
  estimates (`age`, `Aged`; RFC 1191 6.3, RFC 8201 5.3);
* the link's parameters (`linkMtu`): the IPv6 link MTU follows the `LinkMTU`
  the link hands up (RFC 4861 6.3.4, at least 1280 octets, RFC 8200 5), and
  every IPv6 send bound, the first-hop PMTU estimate and the Packet Too Big
  estimate use it (`State.cfg6`).

The clock (`Rfc.time`) is in **milliseconds** everywhere (`IncreaseAllowed`,
`PmtuRaised`, `PathForgotten`, `Ipv4IdentificationUnique`, reassembly
timeouts). Where `rfc/ip`'s `Icmp6RateLimited` counts origination times in
seconds, timestamps are converted consistently (`t / 1000`). -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The IPv4 path cache's configured buckets, their destination tags, and
when each bucket's estimate last got a Datagram Too Big (RFC 1191 3: no
increase "less than 5 minutes after a Datagram Too Big message has been
received for the given destination"). -/
structure Pmtu4Cache where
  count : Nat
  entry : Nat → Option (BitVec 32 × Nat)
  tooBigAt : Nat → Option Nat := fun _ => none
  floorHeldAt : Nat → Bool := fun _ => false

/-- A cache that has no learned path MTUs yet. -/
def Pmtu4Cache.empty (count : Nat) : Pmtu4Cache := { count, entry := fun _ => none }

/-- The bucket selected by an IPv4 destination. -/
def Pmtu4Cache.slot (cache : Pmtu4Cache) (destination : BitVec 32) : Nat :=
  destination.toNat % cache.count

/-- Use a cached MTU only for the destination that occupies the bucket. -/
def Pmtu4Cache.limit (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32) : Nat :=
  if cache.count = 0 then link else
    match cache.entry (cache.slot destination) with
    | some (tag, mtu) => if tag = destination then min link mtu else link
    | none => link

/-- The floor lock belongs to the destination currently occupying the selected bucket. -/
def Pmtu4Cache.floorHeld (cache : Pmtu4Cache) (destination : BitVec 32) : Bool :=
  let i := cache.slot destination
  decide (cache.count ≠ 0) && (cache.entry i).any (fun e => e.1 == destination) && cache.floorHeldAt i

/-- The value installed by a low report is capped by the current estimate. -/
def Pmtu4Cache.candidate (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (mtu : Nat) : Nat :=
  if mtu < 552 then min (cache.limit link destination) 552 else mtu

/-- Install an estimate or lock the current estimate. An equal report does not clear a lock. -/
def Pmtu4Cache.lower (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (mtu : Nat) : Pmtu4Cache :=
  let current := cache.limit link destination
  let candidate := cache.candidate link destination mtu
  if cache.count ≠ 0 ∧ (candidate < current ∨ (candidate = current ∧ mtu < 552)) then
    { cache with
      entry := fun i => if i = cache.slot destination then some (destination, candidate) else cache.entry i
      floorHeldAt := fun i => if i = cache.slot destination then decide (mtu < 552) else cache.floorHeldAt i }
  else cache

/-- The abstract key for an IPv6 PMTU bucket. -/
def pmtuSlotKey6 (slot : Nat) : PathKey :=
  ⟨true, [], if slot < 256 then [UInt8.ofNat slot] else natBytes 16 slot, 0⟩

/-- The IPv6 path key selected by the cache's configured bucket count. -/
def pmtuPath6For (count : Nat) (k : PathKey) : PathKey :=
  pmtuSlotKey6 (beNat k.destination 0 16 % count)

/-- Learn from the parsed fields of a validated Fragmentation Needed quote
(RFC 1191 sections 3 and 5). A zero report uses the first plateau below the
corrected quoted length and replaces the slot only when that estimate is lower. -/
def Pmtu4Cache.learn (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (reported total header : Nat) : Pmtu4Cache :=
  if total ≤ 68 ∨ total ≤ header then cache
  else if reported = 0 then
    let corrected := if cache.limit link destination ≤ total then total - header else total
    let mtu := ([32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296].find?
      (fun p => p < corrected)).getD 68
    cache.lower link destination mtu
  else if reported < total then cache.lower link destination (max 68 reported) else cache

/-- The MTU a validated Fragmentation Needed quote names for its destination
(RFC 1191 5, 7), as `learn` reads it: the Next-Hop MTU, at least 68, when
below the quoted Total Length; from a router that reports none, the first
plateau below the corrected quoted length; nothing from a quote with no
data or a report not below the quoted length. -/
def Pmtu4Cache.named (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (reported total header : Nat) : Option Nat :=
  if total ≤ 68 ∨ total ≤ header then none
  else if reported = 0 then
    let corrected := if cache.limit link destination ≤ total then total - header else total
    some (([32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296].find?
      (fun p => p < corrected)).getD 68)
  else if reported < total then some (max 68 reported) else none

/-- A report reaches the current estimate unless it would clear a held floor at the same value. -/
def Pmtu4Cache.reaches (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32) (mtu : Nat) : Bool :=
  let candidate := cache.candidate link destination mtu
  let current := cache.limit link destination
  decide (candidate ≤ current) && !(decide (552 ≤ mtu ∧ candidate = current) && cache.floorHeld destination)

/-- `learn` at `now`, keeping when the destination's estimate was last affected by a
Datagram Too Big, including an equal report consistent with the current floor lock. -/
def Pmtu4Cache.learnAt (cache : Pmtu4Cache) (link : Nat) (destination : BitVec 32)
    (reported total header now : Nat) : Pmtu4Cache :=
  let learned := cache.learn link destination reported total header
  let named := cache.named link destination reported total header
  let at_ := fun i =>
    if cache.count ≠ 0 ∧ i = cache.slot destination ∧
        (learned.entry i).any (fun e => e.1 == destination) = true ∧
          named.any (cache.reaches link destination) = true
    then some now else cache.tooBigAt i
  { learned with tooBigAt := at_ }

/-- The cache with the buckets `keep` rejects emptied: those estimates are
forgotten, and their destinations are back at the link's MTU (RFC 1191 6.3). -/
def Pmtu4Cache.keep (cache : Pmtu4Cache) (keep : Nat → Bool) : Pmtu4Cache :=
  { cache with
    entry := fun i => if keep i then cache.entry i else none
    floorHeldAt := fun i => keep i && cache.floorHeldAt i }

/-- Apply the IPv4 maximum-size rule with the learned ceiling for this query.
The configuration used by other steps is unchanged. -/
def MaxSizesWithPmtu4 (cfg : HostConfig) (paths : HostPaths) (cache : Pmtu4Cache)
    (k : PathKey) (mmsR mmsS : Nat) : Prop :=
  MaxSizes4 { cfg with mtu4 := cache.limit (paths.sendLimit cfg k) (addr4 k.destination),
                       discover4 := false } paths k false mmsR mmsS

/-- Send admission uses the observed IPv4 PMTU when the host does not probe. -/
def sendLimit4 (cfg : HostConfig) (paths : HostPaths) (cache : Pmtu4Cache) (req : Send) : Nat :=
  let limit := paths.sendLimit cfg (sendKey req)
  if cfg.discover4 then limit else cache.limit limit (addr4 req.destination)

/-- Admission uses the size at the header check. At emission, an expired
IPv4 estimate may be forgotten under the same timer rule as `Aged`.
A refusal emits no header and uses the ordinary refusal rule. -/
def SendAtCachedLimit4 (cfg : HostConfig) (paths : HostPaths) (cache : Pmtu4Cache)
    (now clockMs : Nat) (req : Send) (r : Ipv4SendResult) (paths' : HostPaths) : Prop :=
  let mtu := sendLimit4 cfg paths cache req
  match r with
  | .sent hop wire =>
    ∃ keep4, (∀ i, keep4 i = false → (cache.entry i).isSome = true →
        Ipv4PmtuIncreaseAllowed now (cache.tooBigAt i) none) ∧
      Ipv4SendAtLimit cfg paths now clockMs req mtu
        ((cache.keep keep4).floorHeld (addr4 req.destination)) (.sent hop wire) paths'
  | other => Ipv4SendAtLimit cfg paths now clockMs req mtu
      (paths.floorHeld (sendKey req)) other paths'

/-- A verified Fragmentation Needed quote can update the path to the
quoted destination. Other ICMP messages leave the transport size cache alone. -/
def Pmtu4Cache.observeIcmp (cache : Pmtu4Cache) (cfg : HostConfig) (now : Nat)
    (packet : List UInt8) (link : StackBoundary.LinkCast) : Pmtu4Cache :=
  let recipient := destination4 packet
  let message := payload4 packet
  let quote := message.drop 8
  let remote := addr4 (destination4 quote)
  if cfg.local4 recipient = true ∧ link ≠ .broadcast ∧
      Wire.onesSum (FictionetSpec.Ip.toWire message) = 65535 ∧
      FictionetSpec.Ip.icmpType message = 3 ∧ FictionetSpec.Ip.icmpCode message = 4 ∧
      (quotedProtocol4 quote).isSome = true ∧ source4 quote = recipient ∧
      remote.toNat / 2 ^ 24 ≠ 0 ∧ remote.toNat / 2 ^ 24 ≠ 127 ∧ remote.toNat / 2 ^ 28 < 14 then
    cache.learnAt cfg.mtu4 remote (FictionetSpec.Ip.be16 message 6)
      (FictionetSpec.Ip.v4TotalLength quote) (FictionetSpec.Ip.v4HeaderLen quote) now
  else cache

/-- The host's state as `rfc/ip` reads it:
* `paths`: routing cache and PMTU state (`HostPaths`),
* `owed`: ICMP messages decided and not yet sent, in order,
* `errors6`: origination timestamps of ICMPv6 errors in milliseconds (RFC 4443 2.4 (f)),
* `sent4`: recent IPv4 datagrams sent with timestamps in milliseconds (RFC 6864),
* `sent6`: `(source, destination)` pairs of IPv6 packets sent (RFC 8201 4 PTB validation),
* `sent6Frag`: recent fragmented IPv6 packets sent with timestamps and Identification (RFC 8200 4.5),
* `reasm`: active reassembly buffers (RFC 1122 3.3.2, RFC 8200 4.5),
* `slots`: how many datagrams the host reassembles at once, its reassembly
  resources (RFC 791 3.2 "allocate reassembly resources"), fixed for the run,
* `ring`: how many ICMP messages it keeps owed at once, its reply ring, fixed
  for the run.

The host implements no IPsec (RFC 4301): it keeps no Security Association, so
an ESP or AH datagram is one with no valid SA and is discarded (RFC 4303 3.4.2,
RFC 4302 3.4.2). -/
structure State where
  paths : HostPaths
  owed : List StackBoundary.Frame
  errors6 : List Nat
  sent4 : List (Nat × Ipv4Datagram)
  sent6 : List (List UInt8 × List UInt8)
  sent6Frag : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)
  reasm : List (Key × Reassembly)
  slots : Nat
  ring : Nat
  /-- Key of the completed reassembly slot currently held for the upper layer
  (`Arrival::Held`), if any. Set when `frag4`/`frag6` (or `evictReasm4`/`evictReasm6`) finishes a slot put into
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
  /-- When the host last aged its learned estimates (`Ev.age`); no rule reads it. -/
  aged : Nat := 0

/-- IPv6 uses the effective link MTU and the configured cache buckets. -/
def State.cfg6 (cfg : HostConfig) (q : State) : HostConfig :=
  { cfg.withLinkMtu6 q.linkMtu6 with
    pmtuPath6 := if q.pmtu6Slots = 61 then cfg.pmtuPath6 else pmtuPath6For q.pmtu6Slots }

/-- A host starts with its paths' initial state, nothing owed, no error or
packet sent, no open reassembly, and no held reassembled unit, with room to
reassemble at least one datagram ("The IP layer MUST implement reassembly of IP
datagrams", RFC 1122 3.3.2) and to owe at least one ICMP message (an Echo
Reply, RFC 1122 3.2.2.6). -/
def State.Initial (q : State) : Prop :=
  q.paths.Initial ∧ q.owed = [] ∧ q.errors6 = [] ∧ q.sent4 = [] ∧ q.sent6 = [] ∧
    q.sent6Frag = [] ∧ q.reasm = [] ∧ q.held = none ∧ 1 ≤ q.slots ∧ 1 ≤ q.ring ∧ q.acquiring4 = false ∧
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
hop (`StackBoundary.AddressUnreachable`, RFC 4861 7.2.2), or the link's
parameters (`StackBoundary.LinkParameters`, RFC 4861 6.3.2). -/
inductive Below where
  | input (i : StackBoundary.IpInput (List UInt8))
  | unsent (why : StackBoundary.SendRefusal)
  | unreachable (nextHop : List UInt8)
  | linkParameters (l : StackBoundary.LinkParameters)

/-- What IP hands up: a received datagram or ICMP error for a transport, a
SEND refusal (RFC 791 3.3, RFC 1122 3.4), or the sizes `GET_MAXSIZES` answers. -/
inductive Up where
  | upward (u : Upward)
  | refused (why : StackBoundary.SendRefusal)
  | maxSizes (mmsR mmsS : Nat)
  /-- A transport's path report (`FromTransport.pathTooBig`) was taken. -/
  | pathTaken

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

/-- What the transports hand IP: a SEND, advice, a datagram IP passed up
(its octets and its link-layer cast as IP delivered them) handed back, a
`GET_MAXSIZES` query (RFC 1122 3.4), or a caller release of a held reassembled
unit without taking it (`Holds::release(now, None)`, `LayerRfc.HeldThen.drop`). -/
inductive FromTransport where
  | send (req : Send)
  | advice (sense : Advice) (k : PathKey)
  | handBack (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack)
  | maxSizes (k : PathKey)
  | setAcquiring4 (acquiring : Bool)
  | releaseHeld
  /-- A transport took an ICMP error as about a datagram it sent, and hands
  its path report back (RFC 5927 4.1; Linux `tcp_v4_mtu_reduced`). -/
  | pathTooBig (r : PathReport)

/-- What IP hands down to the link: a frame, or a frame request the link
refused before octets were written. -/
inductive Down where
  | frame (f : StackBoundary.Frame)
  | request (nextHop : List UInt8) (bytes tos : Nat)

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  (e)  Timestamp Option

       Implementation of originating and processing the
       Timestamp option is OPTIONAL.  If it is implemented,
       the following rules apply:

RFC 1122 3.2.2.8:
  A host MAY implement Timestamp and Timestamp Reply.  If they are
  implemented, the following rules MUST be followed.
-/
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
  /-- Whether path MTU estimates change only on transport-validated feedback
  rather than unconditionally when Fragmentation Needed or Packet Too Big
  arrives or a held reassembly is released. -/
  transportValidatedPmtu : Bool := false
  /-- Whether a transport's validated IPv6 report that does not lower the
  path's estimate leaves the path's record and its time as they are (Linux
  `__ip6_rt_update_pmtu`), rather than restarting the record's time (RFC 8201
  4: no increase within five minutes of a Packet Too Big). -/
  pmtuLowerOnly6 : Bool := false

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

/- RFC text (verbatim):
RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near future.
  The host may either reduce the size of the datagrams it is sending
  along the path, or cease setting the Don't Fragment bit in the headers
  of those datagrams.

RFC 1122 3.2.2.6:
  Every host MUST implement an ICMP Echo server function that receives
  Echo Requests and sends corresponding Echo Replies.
-/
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
host, the broadcasts of its connected networks, its addresses, and the
transport protocols it supports, `supports`. -/
def errorContext4 (cfg : HostConfig) (supports : Nat → Bool) : Icmp4ErrorContext where
  isRouter := false
  srcIsBroadcast a := cfg.broadcast4 (natBytes 4 a.toNat) = true
  host := hostAddresses cfg
  supportsProtocol := supports
  arrivalNetwork a := ∃ l, cfg.local4 l = true ∧ sameNet4 cfg l (natBytes 4 a.toNat) = true
  requiredOptionAbsent _ := False

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  The IP and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.

RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near future.
  The host may either reduce the size of the datagrams it is sending
  along the path, or cease setting the Don't Fragment bit in the headers
  of those datagrams.
-/
/-- How an accepted IPv4 ICMP message `p` is answered at millisecond time `now`
(`Icmp4AllowedAction` with this host's addresses, routes, its fixed choices and
the outbound reply path's effective send limit `min cfg.mtu4 (st.sendLimit cfg
replyKey)` — never the reversed inbound key `key4 p`; it originates no Echo of
its own), and what the answer leaves: an Echo or Timestamp Reply owed as `owe`
(whole or fragmented within the outbound limit via `Carries4Reply`), a
Redirect's route change (keyed by the quoted datagram's source, destination
and TOS, RFC 1122 3.2.2.2), a Datagram Too Big PMTU reduction
(`TooBigReceived4`, RFC 1191 3), or nothing. A message `rfc/ip` does not accept
(`ValidIcmp`) is discarded. -/
def Answer4 (cfg : HostConfig) (ch : Choices) (now : Nat) (st : HostPaths) (p : List UInt8)
    (link : StackBoundary.LinkCast) (act : Icmp4Action) (owe : List StackBoundary.Frame)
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
          let replyLimit := min cfg.mtu4 (st.sendLimit cfg replyKey)
          ∃ (fragReply : Bool), ∃ rAt tAt rc tc,
            let emtuS := if fragReply then none else some replyLimit
            Icmp4AllowedAction (hostAddresses cfg)
              (fun g => ∃ l, cfg.local4 l = true ∧ sameNet4 cfg l (natBytes 4 g.toNat) = true)
              (fun dst gw => FirstHop cfg st ⟨false, qSrc, natBytes 4 dst.toNat, qTos⟩ (natBytes 4 gw.toNat))
              (addr4 (spec.getD [])) emtuS rAt tAt rc tc ch.timestamps []
              d x act ∧
            match act with
            | .reply out =>
                ((Carries4Reply replyLimit out owe ∧
                  (fragReply = true → replyLimit < out.header.totalLength.toNat)) ∨
                 (owe = [] ∧ ¬ ∃ hop, FirstHop cfg st (key4Datagram out) hop)) ∧
                st' = st
            | .updateRoute dst g _ => owe = [] ∧
                let k : PathKey := ⟨false, qSrc, natBytes 4 dst.toNat, qTos⟩
                RedirectReceived4 cfg st (source4 p) k (natBytes 4 g.toNat) st'
            | .toTransport _ (.destinationUnreachable c nextMtu q) =>
                owe = [] ∧
                if c.toNat = 4 ∧ !ch.transportValidatedPmtu then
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

/- RFC text (verbatim):
RFC 6980 5:
  Nodes MUST silently ignore the following Neighbor Discovery and
  SEcure Neighbor Discovery messages if the packets carrying them
  include an IPv6 Fragmentation Header:

  o  Neighbor Solicitation

  o  Neighbor Advertisement

  o  Router Solicitation

  o  Router Advertisement

  o  Redirect

  o  Certification Path Solicitation
-/
/-- A host with no configured IPv6 buckets keeps no learned path estimate. -/
def cachedTooBig6 (cacheSlots : Nat) (cfg : HostConfig) (st : HostPaths) (now : Nat)
    (k : PathKey) (reported : Nat) (sent : Bool) (next : HostPaths) : Prop :=
  if cacheSlots = 0 then next = st else TooBigReceived6 cfg st now k reported sent next

/-- The IPv6 path a transport's report names, by its destination; its record
is kept under the bucket the destination picks (`State.cfg6`). -/
def reportKey6 (r : PathReport) : PathKey := ⟨true, [], r.destination, 0⟩

/-- Whether an IPv4 address is a unicast one a path can lead to: not on
"this network" (0/8), not loopback (127/8), not multicast or reserved
(224/3) (RFC 1122 3.2.1.3). -/
def unicast4 (d : BitVec 32) : Prop :=
  d.toNat / 2 ^ 24 ≠ 0 ∧ d.toNat / 2 ^ 24 ≠ 127 ∧ d.toNat / 2 ^ 28 < 14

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

/-- How an accepted ICMPv6 message is answered at millisecond time `now`
(`Icmp6AllowedAction` with this node's addresses, fixed choices, and RFC 6980 5
`hadFragmentHeader`, which defaults to `hasFragmentHeader6 p` and is passed as
`true` for reassembled packets; a Packet Too Big reporting less than 1280
octets is discarded, and a Packet Too Big quoting nothing this node sent in
`sent6` may be refused, RFC 8201 4), any Echo Reply owed (whole or
source-fragmented within `min cfg.mtu6 (st.sendLimit cfg (key6 out))`, with
RFC 8200 4.5 Identification uniqueness), and any Packet Too Big PMTU reduction
(`TooBigReceived6`, RFC 8201 4). A message that fails `Icmp6HasError`
(truncated, bad checksum, or undefined Echo code, RFC 4443 2.3 and 4) is
discarded. -/
def Answer6 (cfg : HostConfig) (ch : Choices) (now : Nat) (st : HostPaths)
    (sent6 : List (List UInt8 × List UInt8))
    (sent6Frag : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes))
    (p : List UInt8) (position : Nat)
    (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes))
    (st' : HostPaths) (hadFragmentHeader : Bool := hasFragmentHeader6 p)
    (cacheSlots : Nat := 61) : Prop :=
  let m := slice p position (limit6 p - position)
  ((∀ e, ¬ FictionetSpec.Ip.Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) m e) →
    ∃ x refused, FictionetSpec.Ip.icmp6Meaning m = some x ∧
      (refused = true → ∃ mtu q, x = .packetTooBig mtu q ∧
        (mtu.toNat < FictionetSpec.Ip.ipv6MinMtu ∨ (source6 q, destination6 q) ∉ sent6)) ∧
      Icmp6AllowedAction (protocolConfig6 cfg) ch.recognizes6 refused (nodeAddresses cfg)
        (addr6 (source6 p)) (addr6 (destination6 p)) m x act false hadFragmentHeader ∧
      match act with
      | .reply out =>
          ((∃ ident, Carries6Reply cfg (min cfg.mtu6 (st.sendLimit cfg (key6 out))) out owe ident ∧
            sent6Frag' = sent6Frag ++
              (match ident with
               | none => []
               | some i => [(now, addr6 (source6 out), addr6 (destination6 out), i, out)]) ∧
            (ident.isSome → Ipv6IdentificationUnique cfg.mdl sent6Frag')) ∨
           (owe = [] ∧ sent6Frag' = sent6Frag ∧
            ((¬ ∃ hop, FirstHop cfg st (key6 out) hop) ∨
             (ch.fragments6 = false ∧ min cfg.mtu6 (st.sendLimit cfg (key6 out)) < out.length)))) ∧
            st' = st
      | .toUpperLayer _ (.packetTooBig mtu q) =>
          owe = [] ∧ sent6Frag' = sent6Frag ∧
          if ch.transportValidatedPmtu then st' = st
          else cachedTooBig6 cacheSlots cfg st now (key6 q) mtu.toNat
            (decide ((source6 q, destination6 q) ∈ sent6)) st'
      | .discard =>
          owe = [] ∧ sent6Frag' = sent6Frag ∧
          if ch.transportValidatedPmtu then st' = st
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

/-- The IPv4 answer to a datagram `p` handed back for `why`: empty, or a
Protocol or Port Unreachable `Icmp4ErrorResponse` allows (RFC 1122 3.2.2
forbids one for a broadcast, a link broadcast, an ICMP error, a source that
is not one host), carried whole or fragmented within the outbound path's
effective limit (`Carries4Reply`). The transports above have the datagram's
protocol exactly when `why` is not `noTransport`. The offending datagram is
read as `Ipv4Arrival.octets` states it: "as received, up to Total Length"
(`datagram4`, as `rfc/ip`'s own RECV builds its error context). -/
def HandBack4 (cfg : HostConfig) (st : HostPaths) (p : List UInt8) (link : StackBoundary.LinkCast)
    (why : HandBack) (owe : List StackBoundary.Frame) : Prop :=
  owe = [] ∨
  ∃ out x,
    Carries4Reply (min cfg.mtu4 (st.sendLimit cfg (key4Datagram out))) out owe ∧
    Icmp4ErrorResponse (errorContext4 cfg (fun n => decide (n ≠ v4Protocol p ∨ why ≠ .noTransport)))
      ⟨datagram4 p, link, broadcastTo4 cfg (destination4 p)⟩
      (match why with
        | .noTransport => Icmp4Cause.protocolUnreachable
        | .noPort => Icmp4Cause.portUnreachable) out x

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

/- RFC text (verbatim):
RFC 8201 4:
  When a node receives a Packet Too Big message, it must reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  MTU field in the message.
-/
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

/-- What happens at IP's sides. -/
inductive Ev where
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
  | send4Unsent (now clockMs : Nat) (req : Send) (why : StackBoundary.SendRefusal)
      (nextHop : List UInt8) (bytes tos : Nat)
  | send6 (now : Nat) (req : Send) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult)
  | send6Unsent (now : Nat) (req : Send) (why : StackBoundary.SendRefusal)
      (nextHop : List UInt8) (bytes tos : Nat)
  | out (now : Nat) (f : StackBoundary.Frame)
  | outUnsent (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
  /-- The first ICMPv6 message owed is longer than its path or link now
  allows, a Packet Too Big having lowered the path's PMTU, or the link a
  smaller link MTU (RFC 4861 6.3.4), since it was decided: it is dropped, not
  sent (RFC 8201 4, 5.4). -/
  | outTooBig (now : Nat) (f : StackBoundary.Frame)
  | frag4 (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
  | discardOverlap4 (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
  | completeReasm4 (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
  | completeReasmIcmp4 (now : Nat) (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast)
      (out : Upward) (act : Icmp4Action) (owe : List StackBoundary.Frame)
  | dropReasm4 (k : Key)
  /-- A fragment `p` would start a new datagram while every reassembly
  resource is in use: the unfinished reassembly whose first fragment arrived
  earliest, `old`, is discarded, and the new datagram's takes its place. -/
  | evictReasm4 (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (old : Key)
  | expireReasm4 (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
  | frag6 (now : Nat) (p : List UInt8) (group : Bool) (position field : Nat)
  | completeReasm6 (k : Key) (full : List UInt8) (group : Bool) (out : Upward)
  | completeReasmIcmp6 (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (out : Upward)
      (act : Icmp6Action) (owe : List StackBoundary.Frame)
  | completeReasmReject6 (now : Nat) (k : Key) (full : List UInt8) (group : Bool)
      (e : Ipv6Error) (owe : Option StackBoundary.Frame)
  | dropReasm6 (k : Key)
  /-- The IPv6 form of `evictReasm4`. -/
  | evictReasm6 (now : Nat) (p : List UInt8) (group : Bool) (position field : Nat) (old : Key)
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
  messages owed to it can never leave and are dropped. -/
  | linkUnreachable (nextHop : List UInt8)
  | raise (now : Nat) (k : PathKey) (pmtu : Nat)
  | forget (now : Nat) (k : PathKey)
  | maxSizes (k : PathKey) (mmsR mmsS : Nat)
  | linkMtu (l : StackBoundary.LinkParameters)
  | setAcquiring4 (acquiring : Bool)
  /-- At `now`, a transport's validated report `r` of a path (`PathReported`)
  changes that path's estimate. -/
  | pathTooBig (now : Nat) (r : PathReport)
  /-- At `now`, the host ages its learned estimates (RFC 1191 6.3, RFC 8201
  5.3): the IPv4 buckets `keep4` rejects and the IPv6 records `keep6` rejects
  are forgotten, so their paths are back at the first-hop MTU (`Aged`). -/
  | age (now : Nat) (keep4 : Nat → Bool) (keep6 : PathEntry → Bool)

/-- The path an owed ICMP message's octets name: IPv6 or IPv4 by its version. -/
def frameKey (f : StackBoundary.Frame) : PathKey :=
  if decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) then key6 f.bytes
  else key4 f.bytes

/- RFC text (verbatim):
RFC 1122 3.2.2.2:
  A host receiving a Redirect message MUST update its routing
  information accordingly.
-/
/-- The messages owed after the host's routes changed to `st`: the same
messages in the same order, each going to its old next hop or to a first hop
of its path in `st`. A Redirect moves the messages already owed on its path to
the new gateway (RFC 1122 3.2.2.2); `out` checks the hop again when one
leaves. -/
def Rerouted (cfg : HostConfig) (st : HostPaths) (owed owed' : List StackBoundary.Frame) : Prop :=
  List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧
    (f'.nextHop = f.nextHop ∨ FirstHop cfg st (frameKey f) f'.nextHop)) owed owed'

/-- The owed messages after one more decided: `owe` at the back. -/
def State.owe (q : State) (paths : HostPaths) (owe : Option StackBoundary.Frame) : State :=
  { q with paths := paths, owed := q.owed ++ owe.toList }

/- RFC text (verbatim):
RFC 1122 3.3.2:
  The IP layer MUST implement reassembly of IP datagrams.
-/
/-- An IPv4 fragment `frag4` can take: well formed, with sound options, to
this host from a valid source, and not a whole datagram. -/
def Frag4Input (cfg : HostConfig) (p : List UInt8) (link : StackBoundary.LinkCast)
    (timestamps : Bool) : Prop :=
  WellFormed4 p ∧ Clean4 p timestamps ∧ Addressed4 cfg p link ∧ ¬ Whole4 p

/-- Whether a completed IPv4 datagram fits its backed payload capacity and
the IPv4 Total Length field. A configuration without a concrete arena uses EMTU_R. -/
def FitsReassembly4 (cfg : HostConfig) (arena : Option Nat) (header payload : Nat) : Prop :=
  match arena with
  | none => header + payload ≤ limit4 cfg
  | some capacity => payload ≤ capacity ∧ header + payload ≤ 65535

/-- Why the fragment data cannot fit in a reassembly slot. -/
def BeyondReassemblyData4 (cfg : HostConfig) (arena : Option Nat) (payload : Nat) : Prop :=
  match arena with
  | none => limit4 cfg < 20 + payload
  | some capacity => capacity < payload

/-- EMTU_R (RFC 1122 3.3.2) of a host whose reassembly slot backs `arena`
octets of payload: the data a slot reassembles, or the payload the link
carries whole when that is more, plus the 20-octet header. A configuration
without a concrete arena supplies EMTU_R itself. -/
def emtu4Of (cfg : HostConfig) (arena : Option Nat) : Nat :=
  match arena with
  | none => cfg.emtu4
  | some capacity => max capacity (cfg.mtu4 - 20) + 20

/- RFC text (verbatim):
RFC 1122 3.3.2:
  We designate the largest datagram size that can be reassembled
  by EMTU_R ("Effective MTU to receive"); this is sometimes
  called the "reassembly buffer size".  EMTU_R MUST be greater
  than or equal to 576, SHOULD be either configurable or
  indefinite, and SHOULD be greater than or equal to the MTU of
  the connected network(s).

RFC 791 3.2:
  If no other fragment with this buffer identifier is on hand then
  reassembly resources are allocated.  The reassembly resources
  consist of a data buffer, a header buffer, a fragment block bit
  table, a total data length field, and a timer.

RFC 791 3.2:
  fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).  If an internet datagram is fragmented, its data portion must be
  broken on 8 octet boundaries.
-/
/-- Why an IPv4 fragment `frag4` could take may be discarded instead, the only
reasons: it is not a multiple of 8 octets though more follow (`Aligned`); the
datagram it belongs to would exceed the host's reassembly capacity; or it would start a new
datagram while every reassembly resource of the host is in use and no unfinished
reassembly is there to give up for it (`evictReasm4`), as when the host has none. -/
def FragDrop4 (cfg : HostConfig) (q : State) (p : List UInt8) : Prop :=
  ¬ Aligned (piece4 p) ∨
  BeyondReassemblyData4 cfg q.reassembly_data4 (piece4 p).finish ∨
  ((∀ r, (Host.key4 p, r) ∉ q.reasm) ∧ q.slots ≤ q.reasm.length ∧
    ∀ e ∈ q.reasm, ∃ n z, Finished e.2 n z)

/- RFC text (verbatim):
RFC 791 3.2:
  If no other fragment with this buffer identifier is on hand then
  reassembly resources are allocated.  The reassembly resources
  consist of a data buffer, a header buffer, a fragment block bit
  table, a total data length field, and a timer.

RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- `old` names the unfinished reassembly whose first fragment arrived earliest: the
one a new datagram takes the place of when every reassembly resource is in use
(`evictReasm4`, `evictReasm6`). The RFCs bound how long a partial datagram is kept,
not how many are kept at once; which one gives way is the host's (the earliest). -/
def OldestUnfinished (q : State) (old : Key) : Prop :=
  ∃ r, (old, r) ∈ q.reasm ∧ (¬ ∃ n z, Finished r n z) ∧
    ∀ e ∈ q.reasm, (¬ ∃ n z, Finished e.2 n z) → r.first ≤ e.2.first

/- RFC text (verbatim):
RFC 1122 3.3.2:
  The IP layer MUST implement reassembly of IP datagrams.

RFC 8200 4:
  Therefore, extension headers must be processed strictly in the order
  they appear in the packet; a receiver must not, for example, scan
  through a packet looking for a particular kind of extension header and
  process that header prior to processing all preceding ones.

RFC 8200 4.5:
  The Fragment header is identified by a Next Header value of 44 in the
  immediately preceding header

RFC 8200 4.5:
  At the destination, fragment packets are reassembled into their
  original, unfragmented form, as illustrated:

RFC 3168 5.3:
  In other words, if any fragment of an IP packet to be reassembled has
  the CE codepoint set, then one of two actions MUST be taken:

  * Set the CE codepoint on the reassembled packet.  However, this MUST
    NOT occur if any of the other fragments contributing to this
    reassembly carries the Not-ECT codepoint.

RFC 8201 4:
  If a node receives a Packet Too Big message reporting a next-hop MTU
  that is less than the IPv6 minimum link MTU, it must discard it.  A
  node must not reduce its estimate of the Path MTU below the IPv6
  minimum link MTU on receipt of a Packet Too Big message.

RFC 4861 7.2.2:
  If no Neighbor Advertisement is received after MAX_MULTICAST_SOLICIT
  solicitations, address resolution has failed.  The sender MUST return
  ICMP destination unreachable indications with code 3 (Address
  Unreachable) for each packet queued awaiting address resolution.

RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

  *    an ICMP error message, or
RFC 8201 4:
  After receiving a Packet Too Big message, a node must attempt to
  avoid eliciting more such messages in the near future.  The node must
  reduce the size of the packets it is sending along the path.

RFC 8201 5.4:
  A packetization layer (e.g., TCP) must use the PMTU for the path(s)
  in use by a connection; it should not send segments that would result
  in packets larger than the PMTU, except to probe during PMTU
  Discovery (this probe packet must not be fragmented to the PMTU).
-/
/-- A saved offset-zero fragment whose source was filtered or whose reply
cannot be sent needs no reassembly timeout error. -/
def expireReasm4QuoteSilent (cfg : HostConfig) (paths : HostPaths) (z : Zero) : Prop :=
  (FictionetSpec.Ip.Icmp4ErrorSuppressed false
      (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩ ∨
    (cfg.rejectOwnSource4 = true ∧ cfg.local4 (source4 z.invoking) = true)) ∨
  (hostAddresses cfg).directedBroadcast (addr4 (destination4 z.header)) ∨
  (∀ out x, Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out x →
      ¬ ∃ hop, FirstHop cfg paths (key4Datagram out) hop)

/-- One event, over the state, by the rules of `rfc/ip`. A next hop the link
could not resolve (`linkUnreachable`) takes with it the ICMP messages owed to
it: they are this host's own replies and errors, so the indication RFC 4861
7.2.2 asks for has no one to go to. -/
def Step (cfg : HostConfig) (ch : Choices) (q : State) : Ev → State → Prop
  | .recv4 p link out, q' =>
      ((SourceRouteAllowed4 ch p ∧
        Recv4WithAcquiring cfg q.acquiring4 p link out ch.timestampOption ∧
        ¬ (FictionetSpec.Ip.v4Protocol p = 1 ∧ Accepted4 cfg p link ch.timestampOption) ∧
        (Frag4Input cfg p link ch.timestampOption → FragDrop4 cfg q p)) ∨
        (¬ SourceRouteAllowed4 ch p ∧ out = .none)) ∧ q' = q
  | .recv6 p group out, q' =>
      ((Recv6 cfg p group out ∧ ¬ ∃ position, Accepted6 cfg p 58 position) ∨
        (ch.jumbograms6 = false ∧ out = .none ∧ 2 ^ 32 ≤ limit6 p)) ∧ q' = q
  | .reject6 now p group e owe, q' =>
      (Reject6 cfg ch now q.errors6 p group e owe ∨
        (owe = none ∧ Addressed6 cfg p ∧
          ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
           (∃ f, Reject6 cfg ch now q.errors6 p group e (some f) ∧
             ¬ ∃ hop, FirstHop cfg q.paths (key6 f.bytes) hop)))) ∧
        q' = { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList }
  | .icmp4 now p link out act owe, q' =>
      FictionetSpec.Ip.v4Protocol p = 1 ∧
        (Accepted4 cfg p link ch.timestampOption ∧ SourceRouteAllowed4 ch p) ∧
        RecvIcmp4 cfg p link out ch.timestampOption ∧
        ∃ paths owed', Answer4 cfg ch now q.paths p link act owe paths ∧
          Rerouted cfg paths q.owed owed' ∧
          q' = { q with paths := paths, owed := owed' ++ owe,
                        pmtu4 := if ch.transportValidatedPmtu then q.pmtu4 else q.pmtu4.observeIcmp cfg now p link }
  | .icmp6 now p _ out act owe, q' =>
      (match act with
       | .toUpperLayer _ _ => RecvIcmp6 cfg p out
       | _ => out = .none) ∧
      ∃ position paths sent6Frag', Accepted6 cfg p 58 position ∧
        Answer6 (q.cfg6 cfg) ch now q.paths q.sent6 q.sent6Frag p position act owe sent6Frag' paths (cacheSlots := q.pmtu6Slots) ∧
        q' = { q with paths := paths, owed := q.owed ++ owe, sent6Frag := sent6Frag' }
  | .handBack4 _ p link why owe, q' =>
      HandBack4 cfg q.paths p link why owe ∧ q' = { q with owed := q.owed ++ owe }
  | .handBack6 now p link why owe, q' =>
      (HandBack6 cfg ch now q.errors6 p (link != .unicast) why owe ∨
        (owe = none ∧
          ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
           (∃ f, HandBack6 cfg ch now q.errors6 p (link != .unicast) why (some f) ∧
             ¬ ∃ hop, FirstHop cfg q.paths (key6 f.bytes) hop)))) ∧
        q' = { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList }
  | .send4 now clockMs req r frames u, q' =>
      r ≠ .localError ∧
        ∃ paths, SendAtCachedLimit4 cfg q.paths q.pmtu4 now clockMs req r paths ∧
          HandsLink4 cfg r frames ∧
          SendResultUp4 cfg q.paths clockMs req r u ∧
          let added := match r with
            | .sent _ (d0 :: _) => [(now, d0)]
            | _ => []
          let sent4' := q.sent4 ++ added
          Ipv4IdentificationUnique cfg.mdl sent4' ∧
          q' = { q with paths := paths, sent4 := sent4' }
  | .send4Unsent now clockMs req _ nextHop bytes tos, q' =>
        Ipv4Send cfg q.paths now clockMs req .localError q.paths ∧
        SendResultUp4 cfg q.paths clockMs req .localError (.refused .localNetwork) ∧
        FirstHop cfg q.paths (sendKey req) nextHop ∧
        (∃ d, Ipv4Built cfg clockMs req d ∧ bytes = d.header.totalLength.toNat ∧ tos = req.tos) ∧
        q' = q
  | .send6 now req frames u, q' =>
      req.ipv6 = true ∧ u ≠ .refused .localNetwork ∧
        SendResultUp6 (q.cfg6 cfg) q.paths req frames u ∧
        Ipv6DontFragmentHonored req frames u ∧ Ipv6NdNoFragment req frames ∧
        ∃ paths sent6Frag',
          ((frames = [] ∧ paths = q.paths ∧ sent6Frag' = q.sent6Frag) ∨
           (∃ f, frames = [f] ∧ Sends6 cfg req f ∧ HandsLink6 (q.cfg6 cfg) q.paths now f paths ∧
             sent6Frag' = q.sent6Frag) ∨
           (req.dontFragment = false ∧ neighborMessage6 req = false ∧
             ∃ (f0 : StackBoundary.Frame) (ident : BitVec 32) (upperLen : Nat)
               (parts : Ipv6Parts) (pkts : List FictionetSpec.Ip.Bytes),
               Sends6 cfg req f0 ∧
               Ipv6Split (protocolConfig6 cfg) upperLen f0.bytes parts ∧
               Ipv6Fragmentation (min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (sendKey req)))
                 ident parts pkts ∧
               frames.length = pkts.length ∧
               (∀ p ∈ pkts.zip frames, p.2.bytes = p.1 ∧ p.2.tos = trafficClass6 p.1 ∧
                 HandsLink6 (q.cfg6 cfg) q.paths now p.2 paths) ∧
               sent6Frag' = q.sent6Frag ++
                 [(now, addr6 req.source, addr6 req.destination, ident, f0.bytes)] ∧
               Ipv6IdentificationUnique cfg.mdl sent6Frag')) ∧
          let added := frames.map (fun f => (source6 f.bytes, destination6 f.bytes))
          q' = { q with paths := paths, sent6 := q.sent6 ++ added, sent6Frag := sent6Frag' }
  | .send6Unsent _ req _ nextHop bytes tos, q' =>
      req.ipv6 = true ∧
        SendResultUp6 (q.cfg6 cfg) q.paths req [] (.refused .localNetwork) ∧
        Ipv6DontFragmentHonored req [] (.refused .localNetwork) ∧
        FirstHop cfg q.paths (sendKey req) nextHop ∧
        (∃ f, Ipv6Built cfg req f ∧ bytes = f.bytes.length ∧ tos = req.tos) ∧
        q' = q
  | .out now f, q' =>
      ∃ rest paths, q.owed = f :: rest ∧
        let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
        let k := if is6 then key6 f.bytes else key4 f.bytes
        f.bytes.length ≤ (if is6 then (q.cfg6 cfg).mtu6 else cfg.mtu4) ∧
        f.bytes.length ≤ q.paths.sendLimit (q.cfg6 cfg) k ∧
        FirstHop cfg q.paths k f.nextHop ∧ CacheAfterSend cfg q.paths k f.nextHop paths ∧
        if is6 then
          q' = { q with owed := rest, paths := paths,
                        sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
        else
          ∃ d, ipv4Meaning f.bytes false ch.timestampOption = some d ∧
            let added := if d.header.fragmentOffset.toNat = 0 then [(now, d)] else []
            let sent4' := q.sent4 ++ added
            Ipv4IdentificationUnique cfg.mdl sent4' ∧
            q' = { q with owed := rest, paths := paths, sent4 := sent4' }
  | .outUnsent f _, q' =>
        ∃ rest, q.owed = f :: rest ∧
          let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
          let k := if is6 then key6 f.bytes else key4 f.bytes
          FirstHop cfg q.paths k f.nextHop ∧ q' = { q with owed := rest }
  | .outTooBig _ f, q' =>
        ∃ rest, q.owed = f :: rest ∧
          decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) = true ∧
          min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (key6 f.bytes)) < f.bytes.length ∧
          q' = { q with owed := rest }
  | .frag4 now p link, q' =>
      q.held = none ∧
      WellFormed4 p ∧ (Clean4 p ch.timestampOption ∧ SourceRouteAllowed4 ch p) ∧ Addressed4 cfg p link ∧ ¬ Whole4 p ∧
        let k := Host.key4 p
        let g := piece4 p
        Aligned g ∧
        let z := zeroIf4 cfg p link g
        let rest := q.reasm.filter (fun e => decide (e.1 ≠ k))
        ∃ r',
          (((∀ r, (k, r) ∉ q.reasm) ∧
            r' = { first := now, fragments := [g], last := if g.more then none else some g.finish,
                   zero := z, abandoned := false }) ∨
           (∃ r, (k, r) ∈ q.reasm ∧ now < r.first + timeout cfg k ∧
            (ch.dropPartialOverlap4 = true → ¬ g.PartialOverlap r.fragments) ∧
            r' = { r with fragments := r.fragments ++ [g],
                          last := if g.more then r.last else some g.finish,
                          zero := match r.zero with | some z0 => some z0 | none => z })) ∧
        (((¬ ∃ n z', Finished r' n z') ∧ q' = { q with reasm := rest ++ [(k, r')] }) ∨
         ((∃ n z', Finished r' n z') ∧
          q' = { q with reasm := rest ++ [(k, r')], held := some k }))
  | .discardOverlap4 now p link, q' =>
      q.held = none ∧ ch.dropPartialOverlap4 = true ∧ Frag4Input cfg p link ch.timestampOption ∧
        SourceRouteAllowed4 ch p ∧
        let g := piece4 p
        let k := Host.key4 p
        Aligned g ∧
        ∃ r, (k, r) ∈ q.reasm ∧ now < r.first + timeout cfg k ∧
          g.PartialOverlap r.fragments ∧
          q' = { q with reasm := q.reasm.filter (fun entry => decide (entry.1 ≠ k)) }
  | .evictReasm4 now p link old, q' =>
      q.held = none ∧
      WellFormed4 p ∧ (Clean4 p ch.timestampOption ∧ SourceRouteAllowed4 ch p) ∧ Addressed4 cfg p link ∧ ¬ Whole4 p ∧
        let k := Host.key4 p
        let g := piece4 p
        Aligned g ∧
        let z := zeroIf4 cfg p link g
        (∀ r, (k, r) ∉ q.reasm) ∧ q.slots ≤ q.reasm.length ∧ OldestUnfinished q old ∧
        let rest := q.reasm.filter (fun e => decide (e.1 ≠ old))
        let r' : Reassembly := { first := now, fragments := [g], last := if g.more then none else some g.finish,
                                 zero := z, abandoned := false }
        (((¬ ∃ n z', Finished r' n z') ∧ q' = { q with reasm := rest ++ [(k, r')] }) ∨
         ((∃ n z', Finished r' n z') ∧
          q' = { q with reasm := rest ++ [(k, r')], held := some k }))
  | .completeReasm4 k full link out, q' =>
      ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d pr i, k = .v4 s d pr i) ∧
        Finished r n z ∧ FitsReassembly4 cfg q.reassembly_data4 z.header.length n ∧
        Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = reassembledEcn4 z.header n code ++ body ∧
        (link != .unicast) = z.linkGroup ∧
        Recv4 cfg full link out ch.timestampOption ∧
        ¬ (FictionetSpec.Ip.v4Protocol full = 1 ∧ Accepted4 cfg full link ch.timestampOption) ∧
        q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                      held := if q.held = some k then none else q.held }
  | .completeReasmIcmp4 now k full link out act owe, q' =>
      ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d pr i, k = .v4 s d pr i) ∧
        Finished r n z ∧ FitsReassembly4 cfg q.reassembly_data4 z.header.length n ∧
        Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = reassembledEcn4 z.header n code ++ body ∧
        (link != .unicast) = z.linkGroup ∧
        FictionetSpec.Ip.v4Protocol full = 1 ∧ Accepted4 cfg full link ch.timestampOption ∧
        RecvIcmp4 cfg full link out ch.timestampOption ∧
        ∃ paths owed', Answer4 cfg ch now q.paths full link act owe paths ∧
          Rerouted cfg paths q.owed owed' ∧
          q' = { q with paths := paths, owed := owed' ++ owe,
                        pmtu4 := if ch.transportValidatedPmtu then q.pmtu4 else q.pmtu4.observeIcmp cfg now full link,
                        reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                        held := if q.held = some k then none else q.held }
  | .dropReasm4 k, q' =>
      ∃ r, (k, r) ∈ q.reasm ∧ (∃ s d pr i, k = .v4 s d pr i) ∧
        ((∃ n z, Finished r n z ∧
            (¬ FitsReassembly4 cfg q.reassembly_data4 z.header.length n ∨
             (q.ring ≤ q.owed.length ∧ FitsReassembly4 cfg q.reassembly_data4 z.header.length n ∧
              ∃ body code, Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
                FictionetSpec.Ip.v4Protocol (reassembledEcn4 z.header n code ++ body) = 1))) ∨
         (¬ ∃ code, ReassemblyEcn r.fragments code) ∨
         (∃ g ∈ r.fragments, ∃ n, r.last = some n ∧ n < g.finish) ∨
         (∃ f ∈ r.fragments, f.more = false ∧ ∃ g ∈ r.fragments, f.finish < g.finish)) ∧
        q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                      held := if q.held = some k then none else q.held }
  | .expireReasm4 now k owe, q' =>
      ∃ r, (k, r) ∈ q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.first + timeout cfg k ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ q.ring ≤ q.owed.length ∨
            ∃ z, r.zero = some z ∧
              expireReasm4QuoteSilent cfg q.paths z)) ∨
         (owe ≠ [] ∧ ∃ z out x, r.zero = some z ∧ r.abandoned = false ∧
            Carries4Reply (min cfg.mtu4 (q.paths.sendLimit cfg (key4Datagram out))) out owe ∧
            Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                broadcastTo4 cfg (destination4 z.header)⟩
              .reassemblyTimeout out x)) ∧
        q' = { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
                      held := if q.held = some k then none else q.held }
  | .frag6 now p group position field, q' =>
      q.held = none ∧
      WellFormed6 p ∧ Addressed6 cfg p ∧
        walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field ∧
        Queueable cfg p (limit6 p) position ∧
        let k := Key.v6 (source6 p) (destination6 p) (fragId p position)
        let g := piece6 p (limit6 p) position
        let z := zeroIf6 cfg p (limit6 p) position field group g
        let rest := q.reasm.filter (fun e => decide (e.1 ≠ k))
        ∃ r',
          (((∀ r, (k, r) ∉ q.reasm) ∧
            r' = { first := now, fragments := [g], last := if g.more then none else some g.finish,
                   zero := z, abandoned := false }) ∨
           (∃ r, (k, r) ∈ q.reasm ∧ now < r.first + timeout cfg k ∧
            let bad := r.abandoned = true ∨ ∃ h ∈ r.fragments, Overlap g h ∧ (ch.dropDuplicates6 = true ∨ ¬ SameFragment g h)
            (bad ∧ r' = { r with abandoned := true }) ∨
            (¬ bad ∧ r' = { r with fragments := r.fragments ++ [g],
                                   last := if g.more then r.last else some g.finish,
                                   zero := match r.zero with | some z0 => some z0 | none => z }))) ∧
        (((¬ ∃ n z', Finished r' n z') ∧ q' = { q with reasm := rest ++ [(k, r')] }) ∨
         ((∃ n z', Finished r' n z') ∧
          q' = { q with reasm := rest ++ [(k, r')], held := some k }))
  | .evictReasm6 now p group position field old, q' =>
      q.held = none ∧
      WellFormed6 p ∧ Addressed6 cfg p ∧
        walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field ∧
        Queueable cfg p (limit6 p) position ∧
        let k := Key.v6 (source6 p) (destination6 p) (fragId p position)
        let g := piece6 p (limit6 p) position
        let z := zeroIf6 cfg p (limit6 p) position field group g
        (∀ r, (k, r) ∉ q.reasm) ∧ q.slots ≤ q.reasm.length ∧ OldestUnfinished q old ∧
        let rest := q.reasm.filter (fun e => decide (e.1 ≠ old))
        let r' : Reassembly := { first := now, fragments := [g], last := if g.more then none else some g.finish,
                                 zero := z, abandoned := false }
        (((¬ ∃ n z', Finished r' n z') ∧ q' = { q with reasm := rest ++ [(k, r')] }) ∨
         ((∃ n z', Finished r' n z') ∧
          q' = { q with reasm := rest ++ [(k, r')], held := some k }))
  | .completeReasm6 k full group out, q' =>
      ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        r.abandoned = false ∧ ¬ r.TooLong ∧
        Finished r n z ∧ Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = rebuildEcn6 z body code ∧ group = z.linkGroup ∧
        Recv6 cfg full group out ∧
        (¬ ∃ position, Accepted6 cfg full 58 position) ∧
        q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                      held := if q.held = some k then none else q.held }
  | .completeReasmIcmp6 now k full group out act owe, q' =>
      ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        r.abandoned = false ∧ ¬ r.TooLong ∧
        Finished r n z ∧ Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = rebuildEcn6 z body code ∧ group = z.linkGroup ∧
        (match act with
         | .toUpperLayer _ _ => RecvIcmp6 cfg full out true
         | _ => out = .none) ∧
        ∃ position paths sent6Frag', Accepted6 cfg full 58 position ∧
          Answer6 (q.cfg6 cfg) ch now q.paths q.sent6 q.sent6Frag full position act owe sent6Frag' paths true q.pmtu6Slots ∧
          q' = { q with paths := paths, owed := q.owed ++ owe, sent6Frag := sent6Frag',
                        reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                        held := if q.held = some k then none else q.held }
  | .completeReasmReject6 now k full group e owe, q' =>
      ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        r.abandoned = false ∧ ¬ r.TooLong ∧
        Finished r n z ∧ Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = rebuildEcn6 z body code ∧ group = z.linkGroup ∧
        (Reject6 cfg ch now q.errors6 full group e owe ∨
          (owe = none ∧ Addressed6 cfg full ∧
            ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
             (∃ f, Reject6 cfg ch now q.errors6 full group e (some f) ∧
               ¬ ∃ hop, FirstHop cfg q.paths (key6 f.bytes) hop)))) ∧
        q' = { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
          errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList,
          held := if q.held = some k then none else q.held }
  | .dropReasm6 k, q' =>
      ∃ r, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        ((∃ n z, Finished r n z ∧
            ((ch.jumbograms6 = false ∧ z.header.length - 40 + n > 65535) ∨
             (q.ring ≤ q.owed.length ∧ ∃ body code, Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
                let full := rebuildEcn6 z body code
                (∃ pos, Accepted6 cfg full 58 pos) ∨
                (∃ e, FictionetSpec.Ip.Ipv6HasError (protocolConfig6 cfg) full e)))) ∨
         (¬ ∃ code, ReassemblyEcn r.fragments code) ∨
         (∃ f ∈ r.fragments, f.more = false ∧ ∃ g ∈ r.fragments, f.finish < g.finish)) ∧
        q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                      held := if q.held = some k then none else q.held }
  | .releaseHeld now k packet4, q' =>
      q.held = some k ∧
      ∃ r n z paths cache4, (k, r) ∈ q.reasm ∧ Finished r n z ∧
        (if ch.transportValidatedPmtu then paths = q.paths
         else HeldReleased (q.cfg6 cfg) q now k r n z paths) ∧
        (if ch.transportValidatedPmtu then cache4 = q.pmtu4
         else HeldReleasedCache4 cfg ch.timestampOption q now k r n z packet4 cache4) ∧
        q' = { q with paths := paths, reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                      pmtu4 := cache4, held := none }
  | .expireReasm6 now k owe, q' =>
      ∃ r, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        r.first + timeout cfg k ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        (match owe with
          | none => True
          | some f => ∃ z report out x, r.zero = some z ∧ r.abandoned = false ∧
              Icmp6ReportFor (protocolConfig6 cfg) (nodeAddresses cfg)
                ⟨z.invoking, z.linkGroup, cfg.anycast6 (source6 z.header), false⟩
                .reassemblyTimeout False ch.burst ch.perSecond (now / ch.tickMs)
                (q.errors6.map (· / ch.tickMs)) report ∧
              report = some (out, x) ∧ f.bytes = out ∧ f.tos = trafficClass6 out) ∧
        q' = { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
          errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList,
          held := if q.held = some k then none else q.held }
  | .advice sense k, q' => ∃ paths, AdviceReceived cfg q.paths sense k paths ∧ q' = { q with paths := paths }
  | .linkFailure f, q' => ∃ paths, LinkFailureReceived q.paths f paths ∧ q' = { q with paths := paths }
  | .linkUnreachable nh, q' =>
      q' = { q with owed := q.owed.filter (fun f => decide (f.nextHop ≠ nh)) }
  | .raise now k pmtu, q' => ∃ paths, PmtuRaised (q.cfg6 cfg) q.paths now k pmtu paths ∧ q' = { q with paths := paths }
  | .forget now k, q' => ∃ paths, PathForgotten cfg q.paths now k paths ∧ q' = { q with paths := paths }
  | .maxSizes k mmsR mmsS, q' =>
      MaxSizesWithPmtu4 { cfg with emtu4 := emtu4Of cfg q.reassembly_data4 } q.paths q.pmtu4 k mmsR mmsS ∧
        q' = q
  | .setAcquiring4 acquiring, q' => q' = { q with acquiring4 := acquiring }
  | .linkMtu l, q' => q' = { q with linkMtu6 := linkMtuAfter cfg.mtu6 q.linkMtu6 l }
  | .pathTooBig now r, q' =>
      ∃ paths cache, PathReported cfg ch q now r paths cache ∧
        q' = { q with paths := paths, pmtu4 := cache }
  | .age now keep4 keep6, q' => Aged q now keep4 keep6 q'

/-- Control-only inputs for IP: only ICMPv4 packets, accepted ICMPv6 packets, or
malformed IPv6 packets that may trigger an ICMPv6 Parameter Problem. Valid
upper-layer TCP/UDP datagrams NEVER satisfy `controlOnly` and are therefore
always taken even when IP's outbound ICMP reply ring is full. -/
def controlOnly (cfg : HostConfig) (_ : List Ev) : Below → Prop
  | .input (.ipv4 p _) => FictionetSpec.Ip.v4Protocol p = 1
  | .input (.ipv6 p _) =>
      (∃ pos, Accepted6 cfg p 58 pos) ∨
      (∃ e, FictionetSpec.Ip.Ipv6HasError (protocolConfig6 cfg) p e)
  | _ => False

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.
-/
/-- A reassembly in `q` is past its deadline at `t`: still incomplete, though
its timeout ran out before `t` (`first + timeout < t`). The host had to end it
by then (`expireReasm4`, `expireReasm6`). -/
def State.Overdue (cfg : HostConfig) (q : State) (t : Nat) : Prop :=
  ∃ k r, (k, r) ∈ q.reasm ∧ (¬ ∃ n z, Finished r n z) ∧ r.first + timeout cfg k < t

/-- No timed event of the log happened while a reassembly was past its
deadline: every deadline was kept. Once one is missed the log can never be
finished, the way the link's `missedDeadline` latch works
(`RfcFormLinkCalls`), here read off the log instead of kept in the state. -/
def OnTimeLog (cfg : HostConfig) (ch : Choices) (time : Ev → Option Nat) (log : List Ev) : Prop :=
  ∀ pre e post q t, log = pre ++ e :: post → Rfc.Runs State.Initial (Step cfg ch) pre q →
    time e = some t → ¬ q.Overdue cfg t

/-- The host rules of `rfc/ip` as core reads an RFC spec, for a whole host.
Below is what the link hands IP (an arrival/failure, or a SEND refusal),
above what the transports hand it, up a datagram, ICMP error, SEND refusal or
sizes for a transport, down a frame or frame request to the link. A log is
finished when nothing is owed, no reassembly is open or held, and every
reassembly deadline was kept (`OnTimeLog`). -/
def whole (cfg : HostConfig) (ch : Choices) : Rfc Ev Below Up FromTransport Down :=
  let base := Rfc.ofSteps State.Initial (Step cfg ch) (fun q => q.owed = [] ∧ q.reasm = [] ∧ q.held = none)
      (fun
        | .recv4 p link _ | .icmp4 _ p link .. | .frag4 _ p link | .discardOverlap4 _ p link
        | .evictReasm4 _ p link _ => [.input (.ipv4 p link)]
        | .recv6 p group _ | .reject6 _ p group .. | .icmp6 _ p group .. | .frag6 _ p group ..
        | .evictReasm6 _ p group .. => [.input (.ipv6 p group)]
        | .linkFailure f => [.input (.failure f)]
        | .linkUnreachable nh => [.unreachable nh]
        | .linkMtu l => [.linkParameters l]
        | .send4Unsent _ _ _ why .. | .send6Unsent _ _ why .. | .outUnsent _ why => [.unsent why]
        | _ => [])
      (fun
        | .send4 _ _ req .. | .send4Unsent _ _ req .. | .send6 _ req .. | .send6Unsent _ req .. =>
            [.send req]
        | .advice sense k => [.advice sense k]
        | .handBack4 _ p link why _ | .handBack6 _ p link why _ => [.handBack p link why]
        | .maxSizes k _ _ => [.maxSizes k]
        | .setAcquiring4 acquiring => [.setAcquiring4 acquiring]
        | .releaseHeld .. => [.releaseHeld]
        | .pathTooBig _ r => [.pathTooBig r]
        | _ => [])
      (fun
        | .recv4 _ _ out | .recv6 _ _ out | .icmp4 _ _ _ out .. | .icmp6 _ _ _ out ..
        | .completeReasm4 _ _ _ out | .completeReasmIcmp4 _ _ _ _ out ..
        | .completeReasm6 _ _ _ out | .completeReasmIcmp6 _ _ _ _ out .. =>
            match out with
            | .none => []
            | o => [.upward o]
        | .send4 _ _ _ _ _ (.refused why) | .send6 _ _ _ (.refused why) => [.refused why]
        | .send4Unsent _ _ _ why .. | .send6Unsent _ _ why .. => [.refused why]
        | .maxSizes _ mmsR mmsS => [.maxSizes mmsR mmsS]
        | .pathTooBig .. => [.pathTaken]
        | _ => [])
      (fun
        | .send4 _ _ _ _ frames _ | .send6 _ _ frames _ => frames.map .frame
        | .send4Unsent _ _ _ _ nh bytes tos | .send6Unsent _ _ _ nh bytes tos => [.request nh bytes tos]
        | .out _ f => [.frame f]
        | .outUnsent f _ => [.request f.nextHop f.bytes.length f.tos]
        | _ => [])
      (fun
        | .reject6 now .. | .icmp4 now .. | .icmp6 now .. | .handBack4 now .. | .handBack6 now ..
        | .send4 now _ _ (.sent _ _) _ _ | .send6 now _ (_ :: _) _
        | .out now .. | .outTooBig now .. | .frag4 now .. | .discardOverlap4 now ..
        | .evictReasm4 now .. | .evictReasm6 now ..
        | .completeReasmIcmp4 now .. | .expireReasm4 now ..
        | .frag6 now .. | .completeReasmIcmp6 now .. | .completeReasmReject6 now ..
        | .expireReasm6 now .. | .releaseHeld now .. | .raise now .. | .forget now ..
        | .pathTooBig now .. | .age now .. => some now
        | _ => none)
  { base with
    Finished := fun log => base.Finished log ∧ OnTimeLog cfg ch base.time log
    controlOnly := controlOnly cfg }

end FictionetSpec.Ip.Host.Whole
