import RfcFormIpHost.State

/-! # Transitions and observations of the IP host -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The path an owed ICMP message's octets name: IPv6 or IPv4 by its version. -/
def frameKey (f : StackBoundary.Frame) : PathKey :=
  if decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) then key6 f.bytes
  else key4 f.bytes

/-- The frame `f` is a fragment, and not the first of its datagram. Where one stands first among the messages owed, its datagram has
begun to leave: a fragment that can't go takes the rest of its datagram with it (`outUnsent`, `outTooBig`). -/
def laterFragment (f : StackBoundary.Frame) : Bool :=
  if (frameKey f).ipv6 then v6NextHeader f.bytes == 44 && fragOffset f.bytes 40 != 0 else v4FragmentOffset f.bytes != 0

/-- The frame `f` is a whole message, and no fragment of one. -/
def wholeMessage (f : StackBoundary.Frame) : Bool := endsMessage f && !laterFragment f

/-- The fragments of one datagram stand one behind the other among the messages `owed`, for one path and by one next hop. -/
def SameWay (owed : List StackBoundary.Frame) : Prop :=
  owed.IsChain fun f g => laterFragment g = true → frameKey g = frameKey f ∧ g.nextHop = f.nextHop

/-- `check` takes the messages `owed` to `owed'`: with `true` the rest of a datagram that has begun to leave, which stands in front,
and with `false` all behind it. -/
def EachOwed (check : Bool → List StackBoundary.Frame → List StackBoundary.Frame → Prop) (owed owed' : List StackBoundary.Frame) :
    Prop :=
  SameWay owed ∧ ∃ rest others, check true (owed.takeWhile laterFragment) rest ∧ check false (owed.dropWhile laterFragment) others ∧
      owed' = rest ++ others

/-- `hop` is where the owed frame `f` goes, `first` being the first hops of its path now. "The IP layer chooses the correct next hop
for each datagram it sends" (RFC 1122 3.3.1), and not for each fragment: the rest of a datagram that has `begun` to leave keeps the
hop it has, that of the fragment before it (`SameWay`), whatever the routes, the gateway or the addresses are now. Linux keeps the
route of the datagram for its fragments (`ip_do_fragment`, net/ipv4/ip_output.c). It goes nowhere when that hop is a router's
address, not the destination of `f`, and is a broadcast address of the host `cfg` now: that router is gone (`LinkBroadcastLegal`).
-/
def OwedHop (cfg : HostConfig) (first : List UInt8 → Prop) (begun : Bool) (f : StackBoundary.Frame) (hop : List UInt8) : Prop :=
  if begun then hop = f.nextHop ∧ LinkBroadcastLegal cfg (frameKey f) hop else first hop

/- RFC text (verbatim):
RFC 1122 3.2.2.2:
  A host receiving a Redirect message MUST update its routing
  information accordingly.
-/
/-- The messages owed after the host's routes changed to `st`: the same
messages in the same order, each going to its old next hop or to a first hop
of its path in `st`, and the rest of a datagram that has begun to leave, which
stands in front, to its old one. A Redirect moves the messages already owed on
its path to the new gateway (RFC 1122 3.2.2.2); `out` checks the hop again when
one leaves. -/
def Rerouted (cfg : HostConfig) (st : HostPaths) (owed owed' : List StackBoundary.Frame) : Prop :=
  ∃ others, owed' = owed.takeWhile laterFragment ++ others ∧
    List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧
      (f'.nextHop = f.nextHop ∨ FirstHop cfg st (frameKey f) f'.nextHop)) (owed.dropWhile laterFragment) others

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
carries whole when that is more, plus the 20-octet header, and no more than
the 65,535 octets Total Length can say (RFC 791 3.1). A configuration
without a concrete arena supplies EMTU_R itself. -/
def emtu4Of (cfg : HostConfig) (arena : Option Nat) : Nat :=
  match arena with
  | none => cfg.emtu4
  | some capacity => min (max capacity (cfg.mtu4 - 20) + 20) 65535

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
/- Linux net/ipv4/inet_fragment.c, inet_frag_find (verbatim):
	if (!high_thresh || frag_mem_limit(fqdir) > high_thresh)
		return NULL;
-/
/-- No fragment of the datagram `k` was kept, and there is no place to begin: every place is taken, by a reassembly or by a Time
Exceeded that waits for the ring (`State.waiting`), one at least by the latter. Only while such a message cannot go into the ring
does nothing give way to a new datagram, as in Linux. Once none waits, the oldest reassembly gives way again (`State.keep`). -/
def Unplaced (q : State) (k : Key) : Prop := (q.waiting ≠ 0 ∧ q.slots ≤ q.taken) ∧ ∀ r, (k, r) ∉ q.reasm

/- Linux net/ipv4/ip_fragment.c, ip_frag_queue (verbatim):
	if (end == offset)
		goto discard_qp;
-/
/-- Why an IPv4 fragment to this host may be discarded and change nothing, the
only reasons: it is not a multiple of 8 octets though more follow (`Aligned`),
the datagram it belongs to would exceed the host's reassembly capacity, it is
the first of its datagram and every place is taken while a message waits (`Unplaced`),
or it carries no data, as Linux discards one (`end == offset`), and no other
fragment of its datagram is on hand. If one is, the reassembly ends
(`discardOverlap4`). -/
def FragDrop4 (cfg : HostConfig) (q : State) (p : List UInt8) : Prop :=
  ¬ Aligned (piece4 p) ∨
  BeyondReassemblyData4 cfg q.reassembly_data4 (piece4 p).finish ∨ Unplaced q (Host.key4 p) ∨
  (piece4 p).bytes = [] ∧ ∀ r, (Host.key4 p, r) ∉ q.reasm

/-- An IPv6 fragment `frag6` can take, its Fragment header at `position`: well formed, to this host
from a valid source, its headers sound up to there, and not a whole packet. -/
def Frag6Input (cfg : HostConfig) (p : List UInt8) (position : Nat) : Prop :=
  WellFormed6 p ∧ Addressed6 cfg p ∧
    (∃ field, walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field) ∧
    Queueable cfg p (limit6 p) position

/- RFC text (verbatim):
RFC 8200 5:
  IPv6 requires that every link in the Internet have an MTU of 1280
  octets or greater.

RFC 8200 5:
  A node must be able to accept a fragmented packet that, after
  reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets.
-/
/- Linux net/ipv6/reassembly.c, ip6_frag_queue (verbatim):
	if (end == offset)
		goto discard_fq;
-/
/-- Why an IPv6 fragment `frag6` could take may be discarded instead, the only reasons:
* it carries no data, as Linux discards one (`end == offset`);
* its packet, reassembled, is larger than the 1500 octets every node accepts (RFC 8200 5);
* the link's MTU is below 1280, and IPv6 does not run there (RFC 8200 5);
* its Fragment header starts past the host's own limit (`Choices.lastFragmentHeader6`), if it has one;
* every place is taken while a message waits (`Unplaced`). -/
def FragDrop6 (cfg : HostConfig) (ch : Choices) (q : State) (p : List UInt8) (position : Nat) : Prop :=
  (piece6 p (limit6 p) position).bytes = [] ∨
    1500 < position + (piece6 p (limit6 p) position).finish ∨ cfg.mtu6 < 1280 ∨
    (∃ last, ch.lastFragmentHeader6 = some last ∧ last < position) ∨
    Unplaced q (.v6 (source6 p) (destination6 p) (fragId p position))

/-- An ICMP message `m` Linux sends no error about: too short to hold its type,
or of a type `linuxIcmpError4` holds of (types 1 to 7, 9 to 12, or 19 and up;
`__icmp_send`, native `is_icmp_error`). RFC 1122 3.2.2 names only types 3, 4,
5, 11 and 12 (`icmp4IsErrorType`); the rest is DEVIATIONS, No Time Exceeded
goes about an ICMP message Linux counts as an error. -/
def icmp4NoErrorAbout (m : List UInt8) : Bool :=
  decide (m.length = 0) || linuxIcmpError4 (byteAt m 0)

/-- The first fragment `z` carries an ICMP message `icmp4NoErrorAbout` holds of. -/
def zeroNoErrorAbout4 (z : Zero) : Prop :=
  FictionetSpec.Ip.v4Protocol z.invoking = 1 ∧
    icmp4NoErrorAbout (z.invoking.drop (v4HeaderLen z.invoking)) = true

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
cannot be sent needs no reassembly timeout error. Besides RFC 1122 3.2.2's
cases and a directed broadcast, Linux's: an ICMP message `icmp4NoErrorAbout`
holds of (native `timed_out`: protocol ICMP and `is_icmp_error`). -/
def expireReasm4QuoteSilent (cfg : HostConfig) (paths : HostPaths) (z : Zero) : Prop :=
  (FictionetSpec.Ip.Icmp4ErrorSuppressed false
      (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩ ∨
    (cfg.rejectOwnSource4 = true ∧ cfg.local4 (source4 z.invoking) = true)) ∨
  (hostAddresses cfg).directedBroadcast (addr4 (destination4 z.header)) ∨
  zeroNoErrorAbout4 z ∨
  (∀ out x, Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out x →
      ¬ ∃ hop, FirstHop cfg paths (key4Datagram out) hop)

/-- The reassemblies there are once a fragment of the datagram `k` was kept and its reassembly is `r`, in the order they began. A
datagram that has a place keeps it. A new one comes last, and when every place is taken the first is given up for it: the oldest, whose
first fragment came before those of the others. Nothing is sent about that one. It is incomplete, as `frag4` and `Queued6` keep a
fragment only while no complete datagram is held. The RFCs say how long a partial datagram is kept, not how many are kept at once: which
one gives way is the host's. -/
def State.keep (q : State) (k : Key) (r : Reassembly) : List (Key × Reassembly) :=
  if q.reasm.any fun e => decide (e.1 = k) then q.reasm.map fun e => if e.1 = k then (k, r) else e
  else (if q.slots ≤ q.reasm.length then q.reasm.tail else q.reasm) ++ [(k, r)]

/-- The fragment `p`, its Fragment header at `position`, is kept: it opens a reassembly or joins the one of its datagram, and a
reassembly it finishes is held (RFC 8200 4.5). With every place taken it opens one only when none is past its deadline: those end first,
as their timeout asks (`expireReasm4`, `expireReasm6`). It opens none when every place is taken while a message waits (`Unplaced`). -/
def Queued6 (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat) (p : List UInt8) (group : Bool) (position field : Nat)
    (q' : State) : Prop :=
  q.held = none ∧
  WellFormed6 p ∧ Addressed6 cfg p ∧
    walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field ∧
    Queueable cfg p (limit6 p) position ∧
    let k := Key.v6 (source6 p) (destination6 p) (fragId p position)
    let g := piece6 p (limit6 p) position
    let z := zeroIf6 cfg p (limit6 p) position field group g
    ∃ r',
      (((∀ r, (k, r) ∉ q.reasm) ∧ ((q.waiting = 0 ∨ q.taken < q.slots) ∧ (q.slots ≤ q.reasm.length → ∀ e ∈ q.reasm, now < e.2.deadline)) ∧
        r' = { first := now, deadline := now + timeout cfg k, fragments := [g], last := if g.more then none else some g.finish,
               zero := z, abandoned := false }) ∨
       (∃ r, (k, r) ∈ q.reasm ∧ now < r.deadline ∧
        let bad := r.abandoned = true ∨ ∃ h ∈ r.fragments, Overlap g h ∧ (ch.dropDuplicates6 = true ∨ ¬ SameFragment g h)
        (bad ∧ r' = { r with abandoned := true }) ∨
        (¬ bad ∧ r' = { r with fragments := r.fragments ++ [g],
                               last := if g.more then r.last else some g.finish,
                               zero := match r.zero with | some z0 => some z0 | none => z }))) ∧
    (((¬ ∃ n z', Finished r' n z') ∧ q' = { q with reasm := q.keep k r' }) ∨
     ((∃ n z', Finished r' n z') ∧ q' = { q with reasm := q.keep k r', held := some k }))

/-- One event, over the state, by the rules of `rfc/ip`. A next hop the link
could not resolve (`linkUnreachable`) takes with it the ICMP messages owed to
it: they are this host's own replies and errors, so the indication RFC 4861
7.2.2 asks for has no one to go to. An IPv4 route through it is forgotten, or it
counts as failed (`NextHopUnresolved`); a host that keeps one Redirect forgets it. -/
def Step (cfg : HostConfig) (ch : Choices) (q : State) : Ev → State → Prop
  | .recv4 p link out, q' =>
      ((SourceRouteAllowed4 ch p ∧
        Recv4WithAcquiring cfg q.acquiring4 p link out ch.timestampOption ∧
        ¬ (FictionetSpec.Ip.v4Protocol p = 1 ∧ Accepted4 cfg p link ch.timestampOption) ∧
        (Frag4Input cfg p link ch.timestampOption → FragDrop4 cfg q p)) ∨
        (¬ SourceRouteAllowed4 ch p ∧ out = .none)) ∧ q' = q
  | .recv6 p group out, q' =>
      ((Recv6 cfg p group out ∧ (¬ ∃ position, Accepted6 cfg p 58 position) ∧
          ∀ position, Frag6Input cfg p position → FragDrop6 cfg ch q p position) ∨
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
        ∃ paths owed', Answer4 cfg ch now q.paths q.pmtu4 (emtu4Of cfg q.reassembly_data4 - 20) p link act owe paths ∧
          Rerouted cfg paths q.owed owed' ∧
          q' = { q with paths := paths, owed := owed' ++ owe,
                        pmtu4 := if ch.restrictPmtuToTransportOrEchoReply then q.pmtu4 else q.pmtu4.observeIcmp cfg now p link }
  | .icmp6 now p _ out act owe, q' =>
      (match act with
       | .toUpperLayer _ _ => RecvIcmp6 cfg p out
       | _ => out = .none) ∧
      ∃ position paths sent6Frag', Accepted6 cfg p 58 position ∧
        Answer6 (q.cfg6 cfg) ch now q.paths q.sent6 q.sent6Frag (room6 cfg q) p position act owe sent6Frag' paths
          (cacheSlots := q.pmtu6Slots) (heldSource := fun src => q.six.held.any (fun a => src == a.1)) ∧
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
            | .sent _ (d0 :: _) => [(now, cfg.mdl, d0)]
            | _ => []
          let sent4' := q.sent4 ++ added
          Ipv4IdentificationUniqueEach sent4' ∧
          q' = { q with paths := paths, sent4 := sent4' }
  | .send4Unsent now clockMs req _ nextHop bytes tos, q' =>
        (∀ payload : List UInt8, payload.length = req.length →
          let req := req.send payload
          Ipv4Send cfg q.paths now clockMs req .localError q.paths ∧
          SendResultUp4 cfg q.paths clockMs req .localError (.refused .localNetwork) ∧
          FirstHop cfg q.paths (sendKey req) nextHop ∧
          (∃ d, Ipv4Built cfg clockMs req d ∧ bytes = d.header.totalLength.toNat ∧ tos = req.tos)) ∧
        bytes ≤ cfg.mtu4 ∧ q' = q
  | .send4Refused now clockMs req why, q' =>
        (∀ payload : List UInt8, payload.length = req.length →
          let req := req.send payload
          SendAtCachedLimit4 cfg q.paths q.pmtu4 now clockMs req .refused q.paths ∧
          SendResultUp4 cfg q.paths clockMs req .refused (.refused why)) ∧
        Ipv4IdentificationUniqueEach q.sent4 ∧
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
               Ipv6IdentificationCounted cfg.mdl sent6Frag')) ∧
          let added := frames.map (fun f => (source6 f.bytes, destination6 f.bytes))
          q' = { q with paths := paths, sent6 := q.sent6 ++ added, sent6Frag := sent6Frag' }
  | .send6Unsent _ req _ nextHop bytes tos, q' =>
      (∀ payload : List UInt8, payload.length = req.length →
        let req := req.send payload
        req.ipv6 = true ∧
          SendResultUp6 (q.cfg6 cfg) q.paths req [] (.refused .localNetwork) ∧
          Ipv6DontFragmentHonored req [] (.refused .localNetwork) ∧
          FirstHop cfg q.paths (sendKey req) nextHop ∧
          (∃ f, Ipv6Built cfg req f ∧ bytes = f.bytes.length ∧ tos = req.tos)) ∧
        bytes ≤ (q.cfg6 cfg).mtu6 ∧ q' = q
  | .send6Refused req why, q' =>
      -- The options of a request are those of RFC 791, and no IPv6 packet has them.
      ((req.ipv6 = true ∧ req.optionLength ≠ 0 ∧ why = .arguments) ∨
        ∀ payload : List UInt8, payload.length = req.length →
          let req := req.send payload
          req.ipv6 = true ∧ why ≠ .localNetwork ∧
            SendResultUp6 (q.cfg6 cfg) q.paths req [] (.refused why) ∧
            Ipv6DontFragmentHonored req [] (.refused why) ∧ Ipv6NdNoFragment req []) ∧
        q' = q
  | .errorBack _ _, q' => q' = q
  | .out now f, q' =>
      ∃ rest paths, q.owed = f :: rest ∧
        let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
        let k := if is6 then key6 f.bytes else key4 f.bytes
        f.bytes.length ≤ (if is6 then (q.cfg6 cfg).mtu6 else cfg.mtu4) ∧
        f.bytes.length ≤ q.paths.sendLimit (q.cfg6 cfg) k ∧
        OwedHop cfg (FirstHop cfg q.paths k) (laterFragment f) f f.nextHop ∧ SameWay q.owed ∧
        (if laterFragment f then paths = q.paths else CacheAfterSend cfg q.paths k f.nextHop paths) ∧
        if is6 then
          q' = { q with owed := rest, paths := paths,
                        sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
        else
          ∃ d, ipv4Meaning f.bytes false ch.timestampOption = some d ∧
            let added := if d.header.fragmentOffset.toNat = 0 then [(now, cfg.mdl, d)] else []
            let sent4' := q.sent4 ++ added
            Ipv4IdentificationUniqueEach sent4' ∧
            q' = { q with owed := rest, paths := paths, sent4 := sent4' }
  | .outUnsent f _, q' =>
        ∃ rest, q.owed = f :: rest ∧
          let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
          let k := if is6 then key6 f.bytes else key4 f.bytes
          OwedHop cfg (FirstHop cfg q.paths k) (laterFragment f) f f.nextHop ∧ q' = { q with owed := rest.dropWhile laterFragment }
  | .outTooBig _ f, q' =>
        ∃ rest, q.owed = f :: rest ∧
          decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) = true ∧
          min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (key6 f.bytes)) < f.bytes.length ∧
          q' = { q with owed := rest.dropWhile laterFragment }
  | .frag4 now p link, q' =>
      q.held = none ∧
      WellFormed4 p ∧ (Clean4 p ch.timestampOption ∧ SourceRouteAllowed4 ch p) ∧ Addressed4 cfg p link ∧ ¬ Whole4 p ∧
        let k := Host.key4 p
        let g := piece4 p
        (Aligned g ∧ g.bytes ≠ []) ∧
        let z := zeroIf4 cfg p link g
        ∃ r',
          (((∀ r, (k, r) ∉ q.reasm) ∧ ((q.waiting = 0 ∨ q.taken < q.slots) ∧ (q.slots ≤ q.reasm.length → ∀ e ∈ q.reasm, now < e.2.deadline)) ∧
            r' = { first := now, deadline := now + timeout cfg k, fragments := [g], last := if g.more then none else some g.finish,
                   zero := z, abandoned := false }) ∨
           (∃ r, (k, r) ∈ q.reasm ∧ now < r.deadline ∧
            (ch.dropPartialOverlap4 = true → ¬ g.PartialOverlap r.fragments) ∧
            r' = { r with fragments := r.fragments ++ [g],
                          last := if g.more then r.last else some g.finish,
                          zero := match r.zero with | some z0 => some z0 | none => z })) ∧
        (((¬ ∃ n z', Finished r' n z') ∧ q' = { q with reasm := q.keep k r' }) ∨
         ((∃ n z', Finished r' n z') ∧ q' = { q with reasm := q.keep k r', held := some k }))
  | .discardOverlap4 now p link, q' =>
      q.held = none ∧ Frag4Input cfg p link ch.timestampOption ∧
        SourceRouteAllowed4 ch p ∧
        let g := piece4 p
        let k := Host.key4 p
        Aligned g ∧
        ∃ r, (k, r) ∈ q.reasm ∧ now < r.deadline ∧
          (g.bytes = [] ∨ ch.dropPartialOverlap4 = true ∧ g.PartialOverlap r.fragments) ∧
          q' = { q with reasm := q.reasm.filter (fun entry => decide (entry.1 ≠ k)) }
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
        ∃ paths owed', Answer4 cfg ch now q.paths q.pmtu4 (emtu4Of cfg q.reassembly_data4 - 20) full link act owe paths ∧
          Rerouted cfg paths q.owed owed' ∧
          q' = { q with paths := paths, owed := owed' ++ owe,
                        pmtu4 := if ch.restrictPmtuToTransportOrEchoReply then q.pmtu4 else q.pmtu4.observeIcmp cfg now full link,
                        reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                        held := if q.held = some k then none else q.held }
  | .dropReasm4 k, q' =>
      ∃ r, (k, r) ∈ q.reasm ∧ (∃ s d pr i, k = .v4 s d pr i) ∧
        ((∃ n z, Finished r n z ∧
            (¬ FitsReassembly4 cfg q.reassembly_data4 z.header.length n ∨
             (q.ring ≤ q.messages ∧ FitsReassembly4 cfg q.reassembly_data4 z.header.length n ∧
              ∃ body code, Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
                let full := reassembledEcn4 z.header n code ++ body
                FictionetSpec.Ip.v4Protocol full = 1 ∧ byteAt (payload4 full) 0 = 8))) ∨
         (¬ ∃ code, ReassemblyEcn r.fragments code) ∨
         (∃ g ∈ r.fragments, ∃ n, r.last = some n ∧ n < g.finish) ∨
         (∃ f ∈ r.fragments, f.more = false ∧ ∃ g ∈ r.fragments, f.finish < g.finish)) ∧
        q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                      held := if q.held = some k then none else q.held }
  | .expireReasm4 now k owe, q' =>
      ∃ r, (k, r) ∈ q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨
            ∃ z, r.zero = some z ∧
              expireReasm4QuoteSilent cfg q.paths z)) ∨
         (owe ≠ [] ∧ ∃ z full out x, r.zero = some z ∧ r.abandoned = false ∧ ¬ zeroNoErrorAbout4 z ∧
            let limit := min cfg.mtu4 (q.paths.sendLimit cfg (key4Datagram full))
            (out = full ∨ QuoteCut limit z.invoking full out) ∧ Carries4Reply limit out owe ∧
            Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                broadcastTo4 cfg (destination4 z.header)⟩
              .reassemblyTimeout full x)) ∧
        q' = { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
                      held := if q.held = some k then none else q.held }
  | .frag6 now p group position field, q' => Queued6 cfg ch q now p group position field q'
  | .completeReasm6 k full group out, q' =>
      ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        r.abandoned = false ∧ ¬ r.TooLong ∧
        Finished r n z ∧ Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = rebuildEcn6 z body code ∧ group = z.linkGroup ∧
        Recv6 cfg full group out ∧
        (¬ ∃ position, Accepted6 cfg full 58 position) ∧
        (∀ position, Frag6Input cfg full position →
          FragDrop6 cfg ch { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } full position) ∧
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
          Answer6 (q.cfg6 cfg) ch now q.paths q.sent6 q.sent6Frag (room6 cfg q) full position act owe sent6Frag' paths true q.pmtu6Slots
            (heldSource := fun src => q.six.held.any (fun a => src == a.1)) ∧
          q' = { q with paths := paths, owed := q.owed ++ owe, sent6Frag := sent6Frag',
                        reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                        held := if q.held = some k then none else q.held }
  | .completeReasmFrag6 now k full group position field, q' =>
      ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        r.abandoned = false ∧ ¬ r.TooLong ∧
        Finished r n z ∧ Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        full = rebuildEcn6 z body code ∧ group = z.linkGroup ∧
        Queued6 cfg ch { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                                held := if q.held = some k then none else q.held }
          now full group position field q'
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
             (q.ring ≤ q.messages ∧ ∃ body code, Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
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
        (if ch.restrictPmtuToTransportOrEchoReply then paths = q.paths
         else HeldReleased (q.cfg6 cfg) q now k r n z paths) ∧
        (if ch.restrictPmtuToTransportOrEchoReply then cache4 = q.pmtu4
         else HeldReleasedCache4 cfg ch.timestampOption q now k r n z packet4 cache4) ∧
        q' = { q with paths := paths, reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                      pmtu4 := cache4, held := none }
  | .expireReasm6 now k owe, q' =>
      ∃ r, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧
        r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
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
  | .linkUnreachable nh _, q' =>
      SameWay q.owed ∧ ∃ paths, (NextHopUnresolved q.paths nh paths ∧ (ch.oneRedirect4 = true → paths.failed = q.paths.failed)) ∧
        q' = { q with owed := q.owed.filter (fun f => decide (f.nextHop ≠ nh)), paths := paths }
  | .raise now k pmtu, q' => ∃ paths, PmtuRaised (q.cfg6 cfg) q.paths now k pmtu paths ∧ q' = { q with paths := paths }
  | .forget now k, q' => ∃ paths, PathForgotten cfg q.paths now k paths ∧ q' = { q with paths := paths }
  | .maxSizes k mmsR mmsS, q' =>
      MaxSizesWithPmtu4 { cfg with emtu4 := emtu4Of cfg q.reassembly_data4 } q.paths q.pmtu4 k mmsR mmsS ∧
        q' = q
  | .setAcquiring4 acquiring, q' => q' = { q with acquiring4 := acquiring }
  | .setLoopback loopback, q' => q' = { q with loopback := loopback }
  | .setReassemblyTimeout ms ok, q' =>
      ok = cfg.timeoutOk ms ∧
        ((cfg.timeoutOk ms = true ∧ q' = { q with timeout4 := ms }) ∨
          (cfg.timeoutOk ms = false ∧ q' = q))
  | .setAnyIp on, q' => q' = { q with anyIp := on }
  | .setGateway4 .., q' => q' = q
  | .linkMtu l, q' => q' = { q with linkMtu6 := linkMtuAfter cfg.mtu6 q.linkMtu6 l }
  | .linkAddress _, q' => q' = q
  | .pathTooBig now r, q' =>
      ∃ paths cache, PathReported cfg ch q now r paths cache ∧
        q' = { q with paths := paths, pmtu4 := cache }
  | .age now keep4 keep6, q' => Aged q now keep4 keep6 q'
  | .refused .., _ => False

/-- The configuration of a host whose IPv6 addresses and default router follow
the link (`Six`) and whose IPv4 default gateway, loopback setting and IPv4
reassembly timeout are set by calls (`Ev.setGateway4`, `Ev.setLoopback`,
`Ev.setReassemblyTimeout`): the configuration for each list of IPv6 addresses,
IPv6 default router, IPv4 default gateway, loopback setting and timeout in
milliseconds (`hostAt`), and the addresses and router, the gateway, the loopback
setting and the timeout configured at the start (`six₀`, `gateway4₀`,
`loopback₀`, `timeout4₀`). `slots₀` is how many datagrams the host reassembles at
once: which reassembly a full table gives up depends on it (`State.keep`), so a
log is read with the host's own number. -/
structure Hosts where
  hostAt : List (List UInt8 × Nat) → Option (List UInt8) → Option (List UInt8) → Bool → Nat →
    HostConfig
  six₀ : Six
  gateway4₀ : Option (List UInt8)
  loopback₀ : Bool
  timeout4₀ : Nat
  slots₀ : Nat
  /-- The memory of its messages may grow, and then may refuse to. -/
  grows₀ : Prop := False

/-- The IPv6 address `a` is on the network of `cidr`. -/
def onPrefix6 (a : List UInt8) (cidr : List UInt8 × Nat) : Bool :=
  beNat a 0 16 / 2 ^ (128 - cidr.2) == beNat cidr.1 0 16 / 2 ^ (128 - cidr.2)

/-- The host's configuration for the addresses it holds, the default router and
IPv4 default gateway it uses, and the loopback setting and reassembly timeout it
has now. The network of a configured IPv6 address is on the link whether or not the address passed its test: "The
on-link determination is separate from the address assignment" (RFC 5942 1), and the Prefix List is filled also by
"manual configuration" (4 (1)). -/
def Hosts.now (H : Hosts) (q : State) : HostConfig :=
  let host := H.hostAt q.six.held q.six.defaultRouter q.gateway4 q.loopback q.timeout4
  { host with onLink6 := fun a => host.onLink6 a || q.six.configured.any fun e => onPrefix6 a e.cidr }

/-- The host starts with the configured IPv6 addresses and default router, IPv4
default gateway, loopback setting and reassembly timeout, and with its number of
reassembly places. -/
def Hosts.Start (H : Hosts) (q : State) : Prop :=
  q.six = H.six₀ ∧ q.gateway4 = H.gateway4₀ ∧ q.loopback = H.loopback₀ ∧ q.timeout4 = H.timeout4₀ ∧
    q.slots = H.slots₀

/-- A frame IP owes, from a source it may still send from: an address it holds,
or, for an MLDv2 report, the unspecified address (RFC 3810 5.2.13: "the
unspecified address (::)" before an address is assigned; RFC 3810 5.2.14: to
ff02::16, "to which all MLDv2-capable multicast routers listen"). A tentative or duplicate address
is not "assigned to an interface" (RFC 4862 5.4, 5.4.5). -/
def SourceHeld6 (cfg : HostConfig) (b : List UInt8) : Prop :=
  cfg.own6 (source6 b) = true ∨
    (source6 b = List.replicate 16 0 ∧
      destination6 b = ([255, 2] : List UInt8) ++ List.replicate 13 0 ++ [22])

/-- The owed messages after the addresses or default router changed, under the
configuration `cfg` and paths `st` they now have: an IPv4 one stays as it is;
an IPv6 one from a source IP still holds goes to a first hop of its path
(`FirstHop`, RFC 4861 5.2), as `OwedHop` says, and any other is dropped. -/
inductive Revalidated6 (cfg : HostConfig) (st : HostPaths) (begun : Bool) :
    List StackBoundary.Frame → List StackBoundary.Frame → Prop where
  | nil : Revalidated6 cfg st begun [] []
  | keep4 {f : StackBoundary.Frame} {rest rest'} (v4 : f.nextHop.length = 4)
      (tail : Revalidated6 cfg st begun rest rest') :
      Revalidated6 cfg st begun (f :: rest) (f :: rest')
  | keep6 {f : StackBoundary.Frame} {rest rest'} {hop : List UInt8} (v6 : f.nextHop.length ≠ 4)
      (packet : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6)
      (held : SourceHeld6 cfg f.bytes) (first : OwedHop cfg (FirstHop cfg st (key6 f.bytes)) begun f hop)
      (tail : Revalidated6 cfg st begun rest rest') :
      Revalidated6 cfg st begun (f :: rest) ({ f with nextHop := hop } :: rest')
  | drop6 {f : StackBoundary.Frame} {rest rest'} (v6 : f.nextHop.length ≠ 4)
      (gone : ¬ (40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6) ∨ ¬ SourceHeld6 cfg f.bytes ∨
        ¬ ∃ hop, OwedHop cfg (FirstHop cfg st (key6 f.bytes)) begun f hop)
      (tail : Revalidated6 cfg st begun rest rest') :
      Revalidated6 cfg st begun (f :: rest) rest'

/-- The host after its IPv6 addresses or default router became those of `v`:
it holds the configured addresses the link reported unique, its IPv6 route
cache entries are dropped so each destination's first hop is determined again
(RFC 4861 6.3.5: "the node MUST update the Destination Cache in such a way that
all entries using the router perform next-hop determination again"),
and its owed messages are revalidated under the new configuration
(`Revalidated6`). -/
def Reconfigured (H : Hosts) (q : State) (v : Six) (q' : State) : Prop :=
  let v' := { v with held := v.assigned }
  let paths' := { q.paths with routes := q.paths.routes.filter (fun e => !e.key.ipv6) }
  ∃ owed', EachOwed (Revalidated6 (H.now { q with six := v' }) paths') q.owed owed' ∧
    q' = { q with six := v', paths := paths', owed := owed' }

/-- An IPv4 frame IP owes, from a source it may still send from: an address it
holds, or, for an IGMP message, the unspecified address (Linux `igmp_send_report`
with no address on the interface). -/
def SourceHeld4 (cfg : HostConfig) (b : List UInt8) : Prop :=
  cfg.local4 (source4 b) = true ∨
    (source4 b = List.replicate 4 0 ∧ FictionetSpec.Ip.v4Protocol b = 2)

/-- The owed messages after the IPv4 default gateway changed, under the
configuration `cfg` and paths `st` they now have: an IPv6 one stays as it is; an
IPv4 one from a source IP still holds goes to a first hop of its path
(`FirstHop`, RFC 1122 3.3.1.1, 3.3.1.2), as `OwedHop` says, and any other is dropped. -/
inductive Revalidated4 (cfg : HostConfig) (st : HostPaths) (begun : Bool) :
    List StackBoundary.Frame → List StackBoundary.Frame → Prop where
  | nil : Revalidated4 cfg st begun [] []
  | keep6 {f : StackBoundary.Frame} {rest rest'} (v6 : f.nextHop.length ≠ 4)
      (tail : Revalidated4 cfg st begun rest rest') :
      Revalidated4 cfg st begun (f :: rest) (f :: rest')
  | keep4 {f : StackBoundary.Frame} {rest rest'} {hop : List UInt8} (v4 : f.nextHop.length = 4)
      (held : SourceHeld4 cfg f.bytes) (first : OwedHop cfg (FirstHop cfg st (key4 f.bytes)) begun f hop)
      (tail : Revalidated4 cfg st begun rest rest') :
      Revalidated4 cfg st begun (f :: rest) ({ f with nextHop := hop } :: rest')
  | drop4 {f : StackBoundary.Frame} {rest rest'} (v4 : f.nextHop.length = 4)
      (gone : ¬ SourceHeld4 cfg f.bytes ∨ ¬ ∃ hop, OwedHop cfg (FirstHop cfg st (key4 f.bytes)) begun f hop)
      (tail : Revalidated4 cfg st begun rest rest') :
      Revalidated4 cfg st begun (f :: rest) rest'

/-- The route cache entries left when the IPv4 default gateway becomes `gateway`:
every IPv6 one; and an IPv4 one, a Redirect's among them, when the gateway is the
one the host had and the entry's source is an address it holds. A Redirect came
from "the current first-hop gateway" (RFC 1122 3.2.2.2) and is about a datagram
through it, so with another gateway each path picks its first hop again (RFC
1122 3.3.1.2). -/
def routesUnder (cfg : HostConfig) (same : Bool) (routes : List RouteEntry) : List RouteEntry :=
  routes.filter fun e => e.key.ipv6 || (same && cfg.local4 e.key.source)

/-- The Redirect `r` still stands under the configuration `cfg` and the paths `st`,
which hold no IPv4 route cache entry: its source is an address the host holds
(RFC 1122 3.2.1.3), its gateway is on a connected network (RFC 1122 3.2.2.2),
no broadcast address (RFC 1122 3.3.6) and not an address of the host itself,
and its path is off the connected networks and has, without it, the gateway in
whose place it stood before (RFC 1122 3.2.2.2). -/
structure TakenRedirect.Stands (cfg : HostConfig) (st : HostPaths) (r : TakenRedirect) : Prop where
  held : cfg.local4 r.key.source = true
  connected : cfg.onNet4 r.gateway = true
  noBroadcast : linkBroadcastHop cfg false r.gateway = false
  notHeld : cfg.local4 r.gateway = false
  remote : direct cfg false r.key.source r.key.destination = false
  sameHop : ∃ hop, r.before = some hop ∧ FirstHop cfg st r.key hop

/-- The route cache once the IPv4 default gateway is `gateway`, under the
configuration `cfg` it gives. With no Redirect handed in, the entries follow the
gateway (`routesUnder`). With one, the IPv4 entries were of the routes and
addresses before, and only that Redirect's own is left, exactly when it stands.
The IPv6 entries stay. -/
def RoutesSet4 (cfg : HostConfig) (q : State) (gateway : Option (List UInt8))
    (learned : Option TakenRedirect) (routes : List RouteEntry) : Prop :=
  match learned with
  | none => routes = routesUnder cfg (decide (gateway = q.gateway4)) q.paths.routes
  | some r =>
      let six := q.paths.routes.filter fun e => e.key.ipv6
      (r.Stands cfg { q.paths with routes := six } ∧ routes = ⟨r.key, r.gateway, r.before⟩ :: six) ∨
        (¬ r.Stands cfg { q.paths with routes := six } ∧ routes = six)

/-- The host after its IPv4 default gateway became `gateway`: its IPv4 route cache
entries follow (`RoutesSet4`), and its owed messages are revalidated under the
new configuration (`Revalidated4`). A datagram the link already took is not IP's
any more, and stays with the link. -/
def GatewaySet4 (H : Hosts) (q : State) (gateway : Option (List UInt8))
    (learned : Option TakenRedirect) (q' : State) : Prop :=
  let cfg := H.now { q with gateway4 := gateway }
  ∃ routes owed', RoutesSet4 cfg q gateway learned routes ∧
    EachOwed (Revalidated4 cfg { q.paths with routes := routes }) q.owed owed' ∧
    q' = { q with gateway4 := gateway, paths := { q.paths with routes := routes }, owed := owed' }

/-- What IP may leave untaken while its queue of ICMP replies is full. Of IPv4 only an Echo
Request the host would answer: a whole datagram to one of its addresses, whose message of at
least 8 octets has a good checksum. An Echo Request left this way is not offered again: it
gets no reply. Of IPv6, accepted ICMPv6 packets, or
malformed IPv6 packets that may trigger an ICMPv6 Parameter Problem. Valid
upper-layer TCP/UDP datagrams NEVER satisfy `controlOnly` and are therefore
always taken even when IP's outbound ICMP reply ring is full. -/
def controlOnly (cfg : HostConfig) (_ : List Ev) : Below → Prop
  | .input (.ipv4 p _) => Whole4 p ∧ v4Protocol p = 1 ∧ 8 ≤ (payload4 p).length ∧
      ChecksumVerifies (payload4 p) ∧ byteAt (payload4 p) 0 = 8 ∧ cfg.local4 (destination4 p) = true
  | .input (.ipv6 p _) =>
      (∃ pos, Accepted6 cfg p 58 pos) ∨
      (∃ e, FictionetSpec.Ip.Ipv6HasError (protocolConfig6 cfg) p e)
  | _ => False

/-- The host as if every place of its ring were taken. -/
def State.full (q : State) : State := { q with ring := min q.ring q.messages }

/-- The memory may be asked for a message of at most `octets` octets: with the messages owed, all of them whole, it is longer than
four IPv4 errors of 576 octets. So much room is there from the start beside what is kept for each Time Exceeded. -/
def State.Asks (q : State) (octets : Nat) : Prop :=
  (∃ f ∈ q.owed, wholeMessage f = false) ∨ 4 * 576 < (q.owed.map (·.bytes.length)).sum + octets

/-- The octets of the longest reply: the data of a reassembly slot behind the longest header. -/
def State.longest (q : State) : Nat := q.reassembly_data4.getD 65535 + 40

/-- The octets kept free for the Time Exceeded of each of the `slots`. -/
def State.kept (q : State) : Nat := q.slots * min q.longest 1280

/-- How much a host may ask its memory for at once, where it has `no.had` octets and needs `octets` more beside those in use: enough
for them, or twice as many as it has, and never more than hold the longest messages in all places. -/
def State.MayAsk (q : State) (octets : Nat) (no : Machines.Storage.Refusal) : Prop :=
  no.asked ≤ min (q.ring * q.longest + q.kept) (max (no.had + octets) (2 * no.had))

/-- The octets of an arrival. -/
def Below.octets : Below → Nat
  | .input (.ipv4 p _) | .input (.ipv6 p _) => p.length
  | _ => 0

/-- The octets of the longest error about the packet `p`, which quotes it behind at most 48 octets of headers: the "ICMP datagram SHOULD
contain as much of the original datagram as possible without the length of the ICMP datagram exceeding 576 bytes" (RFC 1812
4.3.2.3), and an ICMPv6 error is no longer than the least IPv6 MTU (RFC 4443 2.4 (c)). -/
def longestError (p : List UInt8) : Nat := min (p.length + 48) (if byteAt p 0 / 16 = 4 then 576 else 1280)

/-- What a message changes whose octets the memory refused with `no`. Only that message is lost, the request was one the host may
make for it (`State.MayAsk`), and it is on record (`State.refused`).
* The answer to a packet, or the error for a datagram handed back: nothing changes, as with a full ring.
* The answer to a reassembled datagram: the datagram is let go, as with a full ring (`dropReasm4`, `dropReasm6`).
* The Time Exceeded of a reassembly past its deadline: the reassembly ends. A message about a packet leaves the octets of `slots`
  Time Exceeded messages free, so one can be lost only behind as many messages. RFC 1122 3.3.2 asks for it, so
  `rfc/ip/DEVIATIONS.md` names this loss. -/
def Loses (cfg : HostConfig) (ch : Choices) (q : State) (no : Machines.Storage.Refusal) : Lost → State → Prop
  | .answer b, q' => controlOnly cfg [] b ∧ q.Asks (b.octets + 48) ∧ q.MayAsk (q.kept + (b.octets + 48)) no ∧
      q' = { q with refused := q.refused ++ [no] }
  | .handedBack _ p .., q' => q.Asks (longestError p) ∧ q.MayAsk (q.kept + longestError p) no ∧
      q' = { q with refused := q.refused ++ [no] }
  | .completed k, q' =>
      let after := { q' with ring := q.full.ring, refused := q.refused }
      (Step cfg ch q.full (.dropReasm4 k) after ∨ Step cfg ch q.full (.dropReasm6 k) after) ∧ q'.ring = q.ring ∧
        (∃ r n z, (k, r) ∈ q.reasm ∧ Finished r n z ∧ q.Asks (z.header.length + n + 48) ∧
          q.MayAsk (q.kept + (z.header.length + n + 48)) no) ∧ q'.refused = q.refused ++ [no]
  | .ended now k, q' =>
      q.slots ≤ q.messages ∧
        (∃ r z, (k, r) ∈ q.reasm ∧ r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧ r.zero = some z ∧ r.abandoned = false ∧
          q.MayAsk (z.invoking.length + 48) no) ∧
        q' = { q with reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)), held := if q.held = some k then none else q.held,
                      refused := q.refused ++ [no] }

/-- The host rules of `Step` under the configuration the host has now
(`Hosts.now`), with the link's notices changing its IPv6 addresses and
default router:
* `linkMtu l`: the IPv6 link MTU as `Step`'s rule says; and when the default
  router the link names is not the one it last named, the host is
  reconfigured for it (`Reconfigured`);
* `linkAddress r`: when the report changes what the link last reported of a
  configured address (`Six.report`), the host is reconfigured; otherwise
  nothing changes.
And `setGateway4 g learned` sets its IPv4 default gateway (`GatewaySet4`). Only a host whose memory grows loses a message to
it (`refused`). -/
def HostStep (H : Hosts) (ch : Choices) (q : State) : Ev → State → Prop
  | .linkMtu l, q' =>
      let q₁ := { q with linkMtu6 := linkMtuAfter (H.now q).mtu6 q.linkMtu6 l }
      (l.router = q.six.router ∧ q' = q₁) ∨
        (l.router ≠ q.six.router ∧ Reconfigured H q₁ { q.six with router := l.router } q')
  | .linkAddress r, q' =>
      ((q.six.report r).configured = q.six.configured ∧ q' = q) ∨
        ((q.six.report r).configured ≠ q.six.configured ∧ Reconfigured H q (q.six.report r) q')
  | .setGateway4 g learned, q' => GatewaySet4 H q g learned q'
  | .refused lost no, q' => H.grows₀ ∧ Loses (H.now q) ch q no lost q'
  | e, q' => Step (H.now q) ch q e q'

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
its deadline passed before `t` (`deadline < t`). The host had to end it
by then (`expireReasm4`, `expireReasm6`). -/
def State.Overdue (q : State) (t : Nat) : Prop :=
  ∃ k r, (k, r) ∈ q.reasm ∧ (¬ ∃ n z, Finished r n z) ∧ r.deadline < t

/-- No timed event of the log happened while a reassembly was past its
deadline: every deadline was kept. Once one is missed the log can never be
finished, the way the link's `missedDeadline` latch works
(`RfcFormLinkCalls`), here read off the log instead of kept in the state. -/
def OnTimeLog (H : Hosts) (ch : Choices) (time : Ev → Option Nat) (log : List Ev) : Prop :=
  ∀ pre e post q t, log = pre ++ e :: post →
    Rfc.Runs (fun q₀ => State.Initial q₀ ∧ H.Start q₀) (HostStep H ch) pre q →
    time e = some t → ¬ q.Overdue t

/-- The host rules of `rfc/ip` as core reads an RFC spec, for a whole host.
Below is what the link hands IP (an arrival/failure, or a SEND refusal),
above what the transports hand it, up a datagram, ICMP error, SEND refusal or
sizes for a transport, down a frame or frame request to the link. A log is
finished when nothing is owed, no reassembly is open or held, and every
reassembly deadline was kept (`OnTimeLog`). The host starts with the IPv6
addresses and default router configured (`Hosts.six₀`), and its rules are
those of the configuration it has at each step (`HostStep`). -/
def whole (H : Hosts) (ch : Choices) : Rfc Ev Below Up FromTransport Down :=
  let base := Rfc.ofSteps (fun q => State.Initial q ∧ H.Start q) (HostStep H ch)
      (fun q => q.owed = [] ∧ q.reasm = [] ∧ q.held = none)
      (fun
        | .recv4 p link _ | .icmp4 _ p link .. | .frag4 _ p link | .discardOverlap4 _ p link => [.input (.ipv4 p link)]
        | .recv6 p group _ | .reject6 _ p group .. | .icmp6 _ p group .. | .frag6 _ p group .. => [.input (.ipv6 p group)]
        | .refused (.answer b) _ => [b]
        | .linkFailure f => [.input (.failure f)]
        | .linkUnreachable nh silent => [.unreachable nh silent]
        | .linkMtu l => [.linkParameters l]
        | .linkAddress r => [.linkAddress r]
        | .send4Unsent _ _ _ why .. | .send6Unsent _ _ why .. | .outUnsent _ why => [.unsent why]
        | _ => [])
      (fun
        | .send4 _ _ req .. | .send6 _ req .. => [.send req]
        | .send4Unsent _ _ req .. | .send4Refused _ _ req _ | .send6Unsent _ req .. | .send6Refused req _ =>
            [.request req]
        | .advice sense k => [.advice sense k]
        | .handBack4 _ p link why _ | .handBack6 _ p link why _ | .refused (.handedBack _ p link why) _ => [.handBack p link why]
        | .errorBack protocol e => [.errorBack protocol e]
        | .maxSizes k _ _ => [.maxSizes k]
        | .setAcquiring4 acquiring => [.setAcquiring4 acquiring]
        | .setLoopback loopback => [.setLoopback loopback]
        | .setReassemblyTimeout ms _ => [.setReassemblyTimeout ms]
        | .setAnyIp on => [.setAnyIp on]
        | .setGateway4 g learned => [.setGateway4 g learned]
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
        | .send4Refused _ _ _ why | .send6Refused _ why => [.refused why]
        | .maxSizes _ mmsR mmsS => [.maxSizes mmsR mmsS]
        | .pathTooBig .. => [.pathTaken]
        | .setReassemblyTimeout _ false => [.timeoutRefused]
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
        | .completeReasmIcmp4 now .. | .expireReasm4 now ..
        | .frag6 now .. | .completeReasmIcmp6 now .. | .completeReasmFrag6 now .. | .completeReasmReject6 now ..
        | .expireReasm6 now .. | .releaseHeld now .. | .raise now .. | .forget now ..
        | .pathTooBig now .. | .age now .. | .refused (.handedBack now ..) _ | .refused (.ended now _) _ => some now
        | _ => none)
  { base with
    Finished := fun log => base.Finished log ∧ OnTimeLog H ch base.time log
    controlOnly := fun log b => ∀ q, Rfc.Runs (fun q₀ => State.Initial q₀ ∧ H.Start q₀)
      (HostStep H ch) log q → controlOnly (H.now q) log b }

end FictionetSpec.Ip.Host.Whole
