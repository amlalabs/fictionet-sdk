import StackProofs.Acceptance.ControlOwed
import StackProofs.Acceptance.Tells
import StackProofs.Acceptance.Inside

/-! # What may go has gone

RFC 9293 sets no time for a SYN of an OPEN, for data that the window lets go, or for a FIN. So a
stack that never sent any of them would miss no deadline. `NothingLeft` says what must be true
after a poll that sends:

* the SYN of each connection the program dialled is among the frames that went out after the dial,
  with the sequence number of that connection (`SynGone`, read from the octets of the frames; RFC
  9293 3.10.1: "A SYN segment of the form <SEQ=ISS><CTL=SYN> is sent"), or went inside the host if the
  remote address is its own (`SynInside`), and it went again each time
  RFC 6298 asks while nothing comes back (`SynAgain`);
* a connection that has nothing in flight has no data that RFC 9293 3.8.6.2.1 lets go, no FIN to
  send and no SYN+ACK to send (3.10.4; 3.10.7.2). The data rules are "Send data: (1) if a
  maximum-sized segment can be sent, i.e., if: min(D,U) >= Eff.snd.MSS; (2) or if the data is
  pushed and all queued data can be sent now, i.e., if: [SND.NXT = SND.UNA and] PUSHed and D <= U;
  (3) or if at least a fraction Fs of the maximum window can be sent, i.e., if: [SND.NXT = SND.UNA
  and] min(D,U) >= Fs * Max(SND.WND)", where "Fs is a fraction whose recommended value is 1/2";
* the first octets the program sent on a connection it dialled are among those frames, once the peer's
  answer to the SYN came and let them go (`StreamGone`, read from the octets of the frames), or went inside the host if
  the remote address has become its own;
* no reset, no queued datagram, no ARP reply and no Neighbor Advertisement is left, and no message
  of IP.

What is left has its own reason: the host does not hold the source any more, has no first hop to
the destination, waits for the link address of that very hop, or the device refused a frame in the very
call (`Step.noRoom`). The frames go in the order the stack has them, and the one refused ends the poll: what
stands behind it may stay until the next one, also a packet to an address of the host, which needs no
device, and a shorter frame that the device would have taken. No RFC
asks for the shorter one to go first, and Linux does the same: a driver
with no room stops the queue as a whole ("Stop upper layers calling the device hard_start_xmit routine. Used
for flow control when transmit resources are unavailable", `netif_stop_queue`, include/linux/netdevice.h,
v6.12), and `sch_direct_xmit` (net/sched/sch_generic.c) then puts the packet back and sends no other. A poll
in which the device refused nothing has no such reason, whatever room the device had. Nor has one after a poll
in which it refused a frame: the refusal counts in its own poll alone (`WrongRefusal.lean`), and never for the
answer of `poll_at` (`WakesFor`).

What the transports have to send may also stay when 64 of their packets went inside the host in the very poll (`InsideFull`). The
poll ends there, so a packet for another host may stay too. The next poll is due at once (`WakesFor.now`).

These are duties of one poll. That what waits goes in the end is not said, and it is not so under one
condition of the program and its network, which no answer of the device is: the device takes one frame a
poll, and IP owes a message at every poll, as when the program joins or leaves a group before each. IP's
messages go before those of the transports, and one UDP datagram had not gone after 5,000 polls.
In the same way IP's other messages wait behind the reports of groups. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- The retransmission timeout, in whole milliseconds, that a host has after a measurement. It rounds up: SRTT and RTTVAR
get three more binary digits with each measurement, so no host keeps them for ever without rounding, and one that rounded
down would send early. "There is no requirement for the clock granularity G used for computing RTT measurements and the
different state variables" (RFC 6298 4). A microsecond is allowed for what the two gather; none while SRTT and
4 * RTTVAR are whole, since then neither was ever rounded. -/
def measuredRto (p : RtoProfile) (srtt rttvar : Rat) : Rat :=
  let exact := srtt + max p.granularity (4 * rttvar)
  p.bound (if srtt.den = 1 ∧ (4 * rttvar).den = 1 then exact else (exact + 1 / 1000).ceil)

/-- The retransmission timeout of a host that has it in whole milliseconds, after the log. It is the host's own that is
doubled: "The host MUST set RTO <- RTO * 2" (RFC 6298 section 5, rule (5.5)). -/
def wholeRto (p : RtoProfile) (a : Agreed) (tr : List (Entry fictionet_interface_datagrams.IcmpMessage)) : Rat :=
  (prefixes tr).foldl (fun whole pe =>
    let before := rtoAfter p a pe.1
    let after := rtoAfter p a (pe.1 ++ [pe.2])
    if before.backoffs < after.backoffs then p.cap.elim (2 * whole) (min (2 * whole))
    else match pe.2, after.estimate with
      | .rtt .., some (srtt, rttvar) => measuredRto p srtt rttvar
      | _, _ => if after.rto = before.rto then whole else after.rto) p.initial

/-- The segment `x` is an ECN-Echo for which TCP would halve a window that is one segment already, as `EceTimerOk` of
`rfc/tcp` reads it: "the sending TCP MUST reset the retransmit timer on receiving the ECN-Echo packet when the congestion
window is one" (RFC 3168 6.1.2). -/
def EchoAtOne (a : Agreed) (before : List (Entry fictionet_interface_datagrams.IcmpMessage)) (x : Rx) : Prop :=
  x.d.action = .process ∧ x.seg.header.flags.ece = true ∧ ecnMayMark (proj before) = true ∧
    reducedThisWindow a before = false ∧ ∃ w, congestionNow before = some w ∧ w.cwnd ≤ w.smss

/-- `x` is such an echo and the first of its window of data: "TCP should not react to congestion indications more than once
every window of data" (RFC 3168 6.1.2), and the peer repeats the echo "until it receives a CWR packet" (RFC 3168 6.1.3). So since every
earlier one new data went, and all that had gone by then is acknowledged. The segments say that, whatever the host has on
record of its window. -/
def EchoAtOneSegment (a : Agreed) (before : List (Entry fictionet_interface_datagrams.IcmpMessage)) (x : Rx) : Prop :=
  EchoAtOne a before x ∧ ∀ j y m, before[j]? = some (.received y m) → EchoAtOne a (before.take j) y →
    sentNew a (before.take j) < sentNew a before ∧ sentNew a (before.take j) ≤ ackedStreamOffset a (proj before)

/-- At `now` the retransmission timer that an ECN-Echo at a window of one segment started has not run out: "The sending TCP will
then be able to send a new packet only when the retransmit timer expires" (RFC 3168 6.1.2). An ACK that comes later makes this no
longer: of all the data in flight, it turns the timer off (RFC 6298 5.2). -/
def EcnHeld (a : Agreed) (log : List (Entry fictionet_interface_datagrams.IcmpMessage)) (now : Nat) : Prop :=
  ∃ i x m, log[i]? = some (.received x m) ∧ EchoAtOneSegment a (log.take i) x ∧
    (now : Rat) < x.t + wholeRto tcpEndpointConfig.rto a (log.take (reactionEnd log i)) + 2 ∧
    ∀ (k t : Nat), i < k → log[k]?.bind Entry.ecnHoldExpiry? = some t →
      (t : Rat) < x.t + rtoAtReaction tcpEndpointConfig.rto a log i

/-- One octet more in this millisecond would make 2^31 with one value of the timestamp clock, which "MUST tick at least
once for each 2^31 bytes sent" (RFC 7323 5.4). Here it ticks once a millisecond. -/
def AwaitsTick (a : Agreed) (log : List (Entry fictionet_interface_datagrams.IcmpMessage)) (now : Nat) : Prop :=
  a.tsOk = true ∧ 2 ^ 31 ≤ (((txs (proj log)).filter (·.t = now)).map (·.seg.data.length)).sum + 1

/-! ## What the records say may wait -/

noncomputable section

variable (o : Offsets) (s : Settings) (r : Records) (g : Program) (noRoom : Prop)

/-- Link's state, as its record gives it. -/
def LinkNow (P : LinkHost → Prop) : Prop :=
  ∃ q, Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) r.linkLog q ∧ P q

/-- Link waits for the address of the next hop `hop`. -/
def LinkWaits (hop : List UInt8) : Prop := LinkNow s r fun q => Resolving q.state hop

/-- Link said, after the first `since` events of its record, that nobody answered for `hop`. On bare
IP no hop is asked for. -/
def Unanswered (since : Nat) (hop : List UInt8) : Prop :=
  s.medium = .Ethernet ∧ ∃ e ∈ r.linkLog.drop since, ∃ silent, .unreachable hop silent ∈ (linkRules s).up e

/-- The ARP requests that went for `hop`, with their times, in the lookup that is open or ended last without an answer. Those before
Link said that nobody answers, and till that ran out, are not among them, as in `ArpRetriesExhausted` of Link's rules. -/
def requests4 (q : _root_.Link.Calls.State) (hop : List UInt8) : List (List UInt8 × Nat) :=
  let since := ((q.failed4.find? (·.1 == hop)).map Prod.snd).getD 0
  q.arp.unanswered.filter fun x => decide (x.1 = hop ∧ since ≤ x.2)

/-- How many they are. -/
def tries (q : _root_.Link.Calls.State) (hop : List UInt8) : Nat := (requests4 q hop).length

/-- The lookup of `b` before failed less than three seconds ago, as long as Link remembers a failure (`failedUntil`), and
less than the time of one lookup ago, three solicitations RetransTimer apart (RFC 4861 10, MAX_MULTICAST_SOLICIT), with no
change of RetransTimer since. In that time one place sees no second failure, so a link that keeps the last failure of each
place knows of all these. With a RetransTimer of a second or more it is the three seconds. -/
def FailedBefore (n : _root_.Link.Calls.NdState) (b : _root_.Link.Nd.Ip6) (now : Nat) : Prop :=
  ∃ til, n.failedUntil b = some til ∧ now < til ∧ now + 3000 < til + 3 * n.vars.retransTimer ∧ n.retransChangedAt + 3000 ≤ til

/-- Link made the entry of `hop` less than RetransTimer ago and has not asked for it, since more than eight others lost their
place that it asked for in that time. "Note that all Neighbor Solicitations are rate-limited on a per-neighbor basis. A node
MUST NOT send Neighbor Solicitations to the same neighbor more frequently than once every RetransTimer milliseconds" (RFC 4861
7.3.3): a neighbor that Link never asked for need not wait, but Link has room for the times of eight that lost their place
(see the section on neighbor cache eviction in `rfc/link/DEVIATIONS.md`), and beyond them it does not know which one `hop` is. -/
def Forgot6 (n : _root_.Link.Calls.NdState) (now : Nat) (hop : List UInt8) : Prop :=
  ∃ a : _root_.Link.Nd.Ip6, a.toList = hop ∧ (∃ e, n.cache a = some e ∧ e.reach = .incomplete) ∧ n.sent a = 0 ∧
    now < n.since a + n.vars.retransTimer ∧
    ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ a ∉ others ∧ 8 < others.length ∧
      ∀ b ∈ others, ∃ t ∈ n.lost b, now < t + n.vars.retransTimer

/-- Every one of the `places` of the Neighbor Cache is kept from a send to `hop` at the time `now`: by a neighbor that Link solicited
no more than three times, the last time less than RetransTimer ago, or by a router of the Default Router List. That time may
be before the neighbor lost its place and got one again: its lookup is open, and Link may not solicit it yet ("Retransmissions
MUST be rate-limited to at most one solicitation per neighbor every RetransTimer milliseconds", RFC 4861 7.2.2). A neighbor whose
time Link does not know (`Forgot6`) keeps its place too. `LeftBehind` says what a lookup may not take a place from. A neighbor
whose lookup before failed (`FailedBefore`) keeps a place by its next one only from a neighbor that failed too, for as long
as Link remembers that (`CoolingDown`): else hosts that are silent, looked up again and again, keep a live one out for ever. Such a
neighbor also waits for one that answers (REACHABLE, DELAY or PROBE) and has no failure that Link remembers: else it takes
that place before the packets that waited for the answer go: "care must be taken to ensure that sufficient space is always
present to hold the working set of active entries" (RFC 4861 5.3). For a listed router there is always a place. -/
def Full6 (places : Nat) (n : _root_.Link.Calls.NdState) (now : Nat) (hop : List UInt8) : Prop :=
  ∃ a : _root_.Link.Nd.Ip6, a.toList = hop ∧ n.cache a = none ∧ n.routers a = none ∧
    ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ places ≤ others.length ∧ ∀ b ∈ others, ∃ e, n.cache b = some e ∧
      ((n.routers b).isSome = true ∨ e.reach = .incomplete ∧ n.sent b ≤ 3 ∧
        (0 < n.sent b ∧ now < n.since b + n.vars.retransTimer ∨ (∃ t ∈ (n.nsTimes b).getLast?, now < t + n.vars.retransTimer) ∨
          Forgot6 n now b.toList) ∧
        (FailedBefore n b now → n.CoolingDown a now) ∨
        (e.reach = .reachable ∨ e.reach = .delay ∨ e.reach = .probe) ∧ n.CoolingDown a now ∧ ¬ n.CoolingDown b now)

/-- No request for the link address of `hop` may go at the time `now`, and Link has no pair for it. Of IPv4: "A mechanism to
prevent ARP flooding (repeatedly sending an ARP Request for the same IP address, at a high rate) MUST be included. The
recommended maximum rate is 1 per second per destination" (RFC 1122 2.3.2.1). Link asked for `hop` less than a second ago. Or
every place of its table (`rfc/link/DEVIATIONS.md`, "Bounded ARP table") is kept by another address that
it asked for less than a second ago, in a lookup of no more than three requests. RFC 1122 has no number; three is that of
RFC 4861 10, MAX_MULTICAST_SOLICIT, and of Linux (`NEIGH_VAR_MCAST_PROBES`, net/ipv4/arp.c, v6.12).

Of IPv6 (`Full6`): each place of the Neighbor Cache is kept by the lookup of another neighbor, or by a listed router,
and no send ends a lookup for its own: "If no Neighbor Advertisement is received after MAX_MULTICAST_SOLICIT
solicitations, address resolution has failed" (RFC 4861 7.2.2), and not before. -/
def NoRequestYet (now : Nat) (hop : List UInt8) : Prop :=
  (hop.length = 4 ∧ LinkNow s r fun q =>
    let asked := (q.state.arp.asked.filter fun x => now < x.2 + 1000).map Prod.fst
    (∀ entry ∈ q.state.arp.table, entry.1.spa = hop → entry.2.merged + s.link.station.timeout ≤ now) ∧
      (hop ∈ asked ∨ s.neighbours ≤ (asked.filter fun a => a ≠ hop ∧ tries q.state a ≤ 3 ∧ ¬ q.state.failed4.any fun x => x.1 = a ∧ now < x.2).eraseDups.length)) ∨
  s.medium = .Ethernet ∧ LinkNow s r fun q => Full6 s.neighbours6 q.state.nd now hop ∨ Forgot6 q.state.nd now hop

/-- The path's own next hop has no link address yet. -/
def WaitsForHop (now : Nat) (path : PathKey) : Prop :=
  ∃ hop, GoesTo s r now path hop ∧ (LinkWaits s r hop ∨ NoRequestYet s r now hop)

/-- Why a packet of this path is not sent now. To an address of the host itself a packet needs no hop, and waits for none. -/
inductive Held (now : Nat) (path : PathKey) : Prop where
  | source (no : NotHeld s r path.source)
  | noHop (leaves : ¬ StaysHere s r now path.destination) (no : ¬ ∃ hop, GoesTo s r now path hop)
  | waits (no : WaitsForHop s r now path)
  | refused (no : noRoom)

/-- The type of service octet of the packets of `nm`, but for the two bits that are ECN's: "The Differentiated Services
field includes the 6-bit Differentiated Services Codepoint (DSCP) value" (RFC 9293 3.9.1.9). No SYN has one of those set
alone ("A host MUST NOT set ECT on SYN or SYN-ACK packets", RFC 3168 6.1.1). -/
def serviceNow (nm : TcpName) : Nat :=
  (settingNow (userCalls r.tcpEvents) nm (fun | .Tos v => some v | _ => none) 0#u8).val / 4 * 4

/-- The path of the connection a program dialled. -/
def Dial.path (d : Dial) : PathKey :=
  pathOf (RfcFormIpReading.ipAddrOf d.source) (RfcFormIpReading.ipAddrOf d.remote.address)
    (serviceNow r d.nm)

/-- `x` went, and the time to send it again has not come: "When the retransmission timer expires, do the following: (5.4)
Retransmit the earliest segment that has not been acknowledged by the TCP receiver" (RFC 6298 5). -/
def WaitsForTimer (a : Agreed) (log : List (Entry fictionet_interface_datagrams.IcmpMessage)) (x : Tx) (more : SendMore)
    (now : Nat) : Prop :=
  ∃ before after, log = before ++ .sent x more :: after ∧ 0 < x.seg.segLen ∧ (∀ t, .timerExpired t ∉ after) ∧
    (now : Rat) < x.t + wholeRto tcpEndpointConfig.rto a log + 1

/-- IP refused the segment `x` of `d` because `hop`, the next hop of its path, did not answer: a SEND on that path is on IP's
record as refused for that hop. TCP has the segment as sent and lost. -/
def RefusedFor (d : Dial) (hop : List UInt8) (x : Tx) : Prop :=
  (∃ e ∈ r.ipLog, ∃ req bytes tos, .request req ∈ (ipRules s).above e ∧ req.source = (d.path r).source ∧
    req.destination = (d.path r).destination ∧ .request hop bytes tos ∈ (ipRules s).down e ∧
    .refused .localNetwork ∈ (ipRules s).up e) ∧
  ∃ pair more, .unsentSeg (tcpNameId d.nm) pair x more (.refused .localNetwork) true ∈ TcpLayerTopJoin.project r.tcpLog

/-- A segment lost for `hop` waits for its timer. -/
def LostBelow (now : Nat) (d : Dial) (hop : List UInt8) : Prop :=
  ConnectionNow o s r d.nm fun c log => ∃ x more, WaitsForTimer c.agreed (entries log) x more now ∧ RefusedFor s r d hop x

/-- Why a segment of `d` is not among the frames that went out, by what the program knows of its addresses
and of the frames. -/
inductive Unsent (addressing : iface.Addressing) (clock : Int) (d : Dial) : Prop where
  | source (gone : ¬ HoldsNow addressing d.source)
  /-- Duplicate Address Detection has not ended for the IPv6 source, or found a duplicate. -/
  | tentative (no : Tentative s r addressing d.source)
  | noRoute (far : ¬ OnNetworkFrom addressing d.source d.remote.address)
      (leaves : ¬ StaysHere s r (msOf clock) (d.path r).destination) (no : ¬ ∃ hop, GoesTo s r (msOf clock) (d.path r) hop)
  /-- The host asked for the link address of the next hop, on the device, and waits for the answer
  or had none since the dial. -/
  | asked (hop : List UInt8) (goes : GoesTo s r (msOf clock) (d.path r) hop)
      (went : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop) (no : LinkWaits s r hop ∨ Unanswered s r d.link hop)
  /-- Link may not ask for the next hop yet. -/
  | spaced (hop : List UInt8) (goes : GoesTo s r (msOf clock) (d.path r) hop) (no : NoRequestYet s r (msOf clock) hop)
  /-- The host asked for the link address of a next hop, on the device, and had no answer, and a segment is lost for it. -/
  | lost (hop : List UInt8) (went : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop) (no : Unanswered s r 0 hop)
      (waits : LostBelow o s r (msOf clock) d hop)
  | refused (no : noRoom)

/-- What ends the connection of `d` without a frame of the peer: nobody answered for the hop its packets went to, three
minutes passed (RFC 9293 3.8.3: "R2 for a SYN segment MUST be set large enough to provide retransmission of the segment
for at least 3 minutes"), or the time that the program itself had set for the connection when it ended: "If data is not
successfully delivered to the destination within the timeout period, the TCP endpoint will abort the connection" (RFC 9293
3.9.1.1). -/
def EndedAlone (clock : Int) (d : Dial) : Prop :=
  (∃ hop seen at_, GoesTo s { r with ipLog := r.ipLog.take seen } at_ (d.path r) hop ∧ msOf d.now ≤ at_ ∧ at_ ≤ msOf clock ∧
    Unanswered s r d.link hop) ∨ d.now + 180000000 ≤ clock ∨
    ∃ wait, g.timeout d.handle = some wait ∧ d.now + ClockEnd.micros wait ≤ clock

abbrev TcpEntries := List (Entry fictionet_interface_datagrams.IcmpMessage)

/-- At `now` R2 is reached for the segment at `y`, and no answer came to a window probe. Then `R2Ok` of `rfc/tcp` lets nothing
with `y` go again, and the connection closes when the timer next expires: "When the number of transmissions of the same segment
reaches a threshold R2 greater than R1, close the connection" (RFC 9293 3.8.3 (c)). An expiry that should have closed it is no
such reason. Nor is R2 one for the first SYN,ACK after a SYN that crossed ours, which `R2Ok` always lets go. -/
def StoppedByR2 (a : Agreed) (log : TcpEntries) (y : UInt32) (now : Nat) : Prop :=
  outstanding (sndState a (proj log)) y = true ∧ probesAnswered a (proj log) = false ∧
    ¬ (phase a (proj log) = .synReceived ∧ (sndState a (proj log)).iss = some y ∧ (ourSyns (proj log)).any (·.isSynAck) = false) ∧
    (∃ r2, (thresholds tcpEndpointConfig a log y).2 = some r2 ∧ reached a log y now r2 = true) ∧
    NoPendingR2Timeout tcpEndpointConfig a log

/-- Three minutes passed and R2 has stopped the oldest segment of `d`. The connection closes when its timer next expires. -/
def Stopped (clock : Int) (d : Dial) : Prop :=
  d.now + 180000000 ≤ clock ∧ ConnectionNow o s r d.nm fun c log =>
    ∃ y, earliestRtoPosition c.agreed (entries log) = some y ∧ StoppedByR2 c.agreed (entries log) y (msOf clock)

/-- Something may have come for `d` since the dial: a frame, or a packet of the other end inside the host. The remote address may
have become the host's own, and then a socket of this host may be the other end. -/
def MayHaveCome (d : Dial) : Prop := g.got.length ≠ d.got ∨ WentInside s r d (ComesBack · d.toFlow)

/-- Why the SYN of `d` is not among the frames that went out, or did not go again. -/
inductive NoSyn (addressing : iface.Addressing) (clock : Int) (d : Dial) : Prop where
  /-- TCP's record ends the connection, and there is a cause: a frame, or a packet of the other end inside the host, came since the
  dial, nobody answered for a hop since, three minutes passed (RFC 9293 3.8.3: "R2 for a SYN segment MUST be set
  large enough to provide retransmission of the segment for at least 3 minutes"), or the time the
  program itself had set for the connection when it ended. -/
  | over (over : Over o s r d.nm) (cause : MayHaveCome s r g d ∨ (∃ hop, Unanswered s r d.link hop) ∨
      d.now + 180000000 ≤ clock ∨ ∃ wait, g.timeout d.handle = some wait ∧ d.now + ClockEnd.micros wait ≤ clock) :
      NoSyn addressing clock d
  | stopped (no : Stopped o s r clock d) : NoSyn addressing clock d
  /-- The SYN was lost for a hop that did not answer, and an answer came that acknowledges it: "If SND.UNA > ISS (our SYN has
  been ACKed), change the connection state to ESTABLISHED" (RFC 9293 3.10.7.3). The number alone decides, so an answer that the
  other end sent for another SYN will do. It does not go again. -/
  | acknowledged (hop : List UInt8) (went : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop) (no : Unanswered s r 0 hop) (syn : Tx)
      (is : syn.seg.header.flags.syn = true) (lost : RefusedFor s r d hop syn) (came : MayHaveCome s r g d)
      (acked : ConnectionNow o s r d.nm fun c log => established c.agreed (proj (entries log)) = true) :
      NoSyn addressing clock d
  | unsent (why : Unsent o s r g noRoom addressing clock d) : NoSyn addressing clock d

/-- A SYN of `d` with this sequence number went inside the host. -/
def SynInside (d : Dial) (seq : Nat) : Prop := WentInside s r d fun packet => CarriesSyn .Ip packet d.toFlow seq

/-- The SYN of this very connection went, after the dial: it has the connection's own ISS. -/
def SynGone (addressing : iface.Addressing) (clock : Int) (d : Dial) : Prop :=
  (∃ seq, ((∃ at_ window, SynOf s.medium g d at_ seq window) ∨ SynInside s r d seq) ∧ ConnectionNow o s r d.nm fun _ log =>
    ∃ syn ∈ ourSyns (proj (entries log)), syn.header.seq.toNat = seq) ∨ NoSyn o s r g noRoom addressing clock d

open Classical in
/-- When the SYNs of `d` went, in frames and inside the host. -/
def synTimes (d : Dial) : List Int :=
  ((g.sent.drop d.sent).filter fun sent => ∃ seq, CarriesSyn s.medium sent.2 d.toFlow seq).map Prod.fst ++
    ((r.ipLog.filter (SendsInside s d fun packet => ∃ seq, CarriesSyn .Ip packet d.toFlow seq)).filterMap
      (ipNativeRoutedTime s.ip)).map fun ms => 1000 * (ms : Int)

/-- The timer of the SYN that went at `last` runs longer, since it expired while a SYN could not go: "The host MUST set RTO <-
RTO * 2" at each expiry (RFC 6298 section 5, rule (5.5)). A timeout is a second longer than all before it together, so this one is no longer than
the time from the dial to `last` and a second. -/
def BackedOff (clock last : Int) (d : Dial) : Prop :=
  clock < last + (last - max d.now 0) + 1000 * (1000 + 1) ∧
    ConnectionNow o s r d.nm fun c log => ∃ x more, x.seg.header.flags.syn = true ∧
      WaitsForTimer c.agreed (entries log) x more (msOf clock)

/-- The SYN goes again while nothing comes back: a second after the first, then after twice the time
each round ("Until a round-trip time (RTT) measurement has been made ... the sender SHOULD set RTO <-
1 second", "The host MUST set RTO <- RTO * 2 ("back off the timer")", RFC 6298 2.1, 5.5). On bare IP,
where no hop is asked for.

The remote address may be the host's own, or become so. Then the SYN goes inside the host, and what comes back comes there. -/
def SynAgain (addressing : iface.Addressing) (clock : Int) (d : Dial) : Prop :=
  s.medium = .Ip → g.got.length = d.got → ¬ WentInside s r d (ComesBack · d.toFlow) → ∀ last, (synTimes s r g d).max? = some last →
    clock < max last 0 + 1000 * (1000 * 2 ^ ((synTimes s r g d).length - 1) + 1) ∨ BackedOff o s r clock (max last 0) d ∨
      NoSyn o s r g noRoom addressing clock d

/-- Once the answer to the SYN of `d` came with an open window, and nothing else came from the other end, the first octets that
the program sent on the connection are among the frames that went out after the dial, or went inside the host: the
remote address may have become its own since the answer. Then a socket of this host may be the other end, and a packet of it that
comes inside counts as a frame does: it may be a reset. With nothing in flight
the rules below always let some go: all of them, or as many as the window or a segment takes. The answer
had no MSS option, so "TCP implementations MUST assume a default send MSS of 536 (576 - 40) for IPv4" (RFC 9293 3.7.1). -/
def StreamGone (addressing : iface.Addressing) (clock : Int) (d : Dial) : Prop :=
  ∀ window, g.answered d.handle = some window → 0 < window → g.gave d.handle ≠ [] → (g.got.drop d.got).length = 1 →
    ¬ WentInside s r d (ComesBack · d.toFlow) →
    (∃ syn ∈ g.sent.drop d.sent, ∃ seq, CarriesSyn s.medium syn.2 d.toFlow seq ∧
      let first medium frame := CarriesFirst medium frame d.toFlow ((seq + 1) % 2 ^ 32) (g.gave d.handle)
      (∃ data ∈ g.sent.drop d.sent, first s.medium data.2) ∨ WentInside s r d (first .Ip)) ∨
    (Over o s r d.nm ∧ EndedAlone s r g clock d) ∨ Stopped o s r clock d ∨ Unsent o s r g noRoom addressing clock d

/-- The user closed the connection. -/
def closed (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : Bool :=
  (entries log).any fun
    | .user _ .close => true
    | _ => false

/-- A connection may send at once, when nothing of it is in flight and its peer let it send `window`:
data by one of the three rules above, or the FIN after the data. SendMSS stands for Eff.snd.MSS in
rule (1): it is never smaller. -/
inductive MaySend (c : Inc fictionet_interface_datagrams.IcmpMessage)
    (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) (mss window : Nat) : Prop where
  | data (waits : 0 < queued c.agreed (entries log))
      (rule : mss ≤ min (queued c.agreed (entries log)) window ∨ queued c.agreed (entries log) ≤ window ∨
        (sndState c.agreed (proj (entries log))).maxWnd ≤ 2 * min (queued c.agreed (entries log)) window) :
      MaySend c log mss window
  | fin (none_ : queued c.agreed (entries log) = 0) (room : 0 < window) (asked : closed log = true)
      (unsent : ourFinSeq (proj (entries log)) = none) : MaySend c log mss window

/-- The window that a segment may fill now. "The initial transmission MUST be within the window announced by the most recent
<ACK>" (RFC 7323 2.4). An old segment can acknowledge data and leave SND.WND as it was (RFC 9293 3.10.7.4); when no window
the peer ever announced reaches past SND.UNA, there is none. -/
def announced (a : Agreed) (p : List Event) (window : Nat) : Nat :=
  if (maxOfferedEdge a p).all fun edge => lt32 (sndState a p).una edge then window else 0

/-- The connection has something its rules let go at once: a SYN+ACK, or what `MaySend` says. -/
def MayGo (c : Inc fictionet_interface_datagrams.IcmpMessage)
    (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : Prop :=
  let trace := proj (entries log)
  let snd := sndState c.agreed trace
  ended trace = false ∧
    ((phase c.agreed trace = .synReceived ∧ ourSyns trace = []) ∨
      (established c.agreed trace = true ∧ snd.una = snd.nxt ∧
        ∃ net base window, network c.pair = some net ∧ ¬ sendHeld net c.agreed trace ∧
          peerAckWindow c.agreed trace = some (base, window) ∧
          MaySend c log (sendMssNow net.version c.agreed trace) (announced c.agreed trace window)))

/-- An address of TCP's rules, by its octets. -/
def wireOf : TcpProtoSpec.HostForm.Address → List UInt8
  | .v4 a => FictionetSpec.Ip.natBytes 4 a.toNat
  | .v6 a => FictionetSpec.Ip.natBytes 16 a.toNat

/-- The path of the connection `nm`. -/
def connectionPath (nm : TcpName) (c : Inc fictionet_interface_datagrams.IcmpMessage) : PathKey :=
  pathOf (wireOf c.pair.localSocket.address) (wireOf c.pair.remoteSocket.address)
    (serviceNow r nm)

/-- The ends of a reset that waits: ours, then the peer's. -/
def endsOf : QueuedReply → List UInt8 × List UInt8
  | .reply a _ _ _ => (wireOf a.destination, wireOf a.source)
  | .conn source destination _ _ => (wireOf source, wireOf destination)

/-- The type of service a reset that waits is sent with: that of its connection, or
the one the reply has. It is part of its path. -/
def serviceOf : QueuedReply → Nat
  | .reply _ diffserv _ _ => 4 * diffserv
  | .conn _ _ _ more => 4 * more.diffserv

open Classical in
/-- `from_` is the address the datagram `d` goes from: the one it names, or, where it leaves that to the host, one the host may
choose for its destination: "the networking software MUST choose a source address" (RFC 1122 3.3.4.2). By the permission it goes
from 0.0.0.0. -/
def GoesFrom (addressing : iface.Addressing) (d : Datagram) (from_ : addresses.Address) : Prop :=
  if Unspecified d.source ∧ d.permitted = false then SourceFor s r addressing d.to_.remote.address (some from_)
  else from_ = d.source

/-- The datagram `d` goes from an IPv4 source that the host has only through `any_ip`, and its own next hop has no link address
yet. The hop is the one IP's rules give from such a source (`takenFrom4`): it has no mask, so every address on a network of the
host is reached without a router. RFC 1122 3.3.1.1 (b) compares the destination with a source the host holds; Linux looks up the
destination (`fib_lookup` in `ip_route_output_key_hash_rcu`, net/ipv4/route.c, v6.12). -/
def WaitsByAnyIp (now : Nat) (d : Datagram) : Prop :=
  isV6 d.source = false ∧ NotHeld s r (RfcFormIpReading.ipAddrOf d.source) ∧ ∃ hop,
    (IpNow s r fun st => ¬ st.Keeps s.ip (s.medium = .Ip) now (RfcFormIpReading.ipAddrOf d.to_.remote.address) ∧
      ∃ (clock : U64) (source destination : U32), clock.val = now ∧ source.val = valueOf d.source ∧
      destination.val = valueOf d.to_.remote.address ∧ st.takes4 clock source = true ∧
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig s.ip) (st.takenFrom4 clock source destination)) st.tried4
        st.routes6 st.q.paths now
        (pathOf (RfcFormIpReading.ipAddrOf d.source) (RfcFormIpReading.ipAddrOf d.to_.remote.address) 0) hop) ∧
    (LinkWaits s r hop ∨ NoRequestYet s r now hop)

/-- The host has the source `source`, or one to choose when that was left to it. -/
def HasSource (source : List UInt8) : Prop :=
  ¬ NotHeld s r source ∨ (∀ octet ∈ source, octet = 0) ∧
    (source.length = 16 → IpNow s r fun st => ∃ a : List UInt8, a.length = 16 ∧ (st.hostConfig s.ip).own6 a = true)

/-- Whose packet it is: the SYN of a dial, the next segment of a connection, a reset like `q`, or the datagram with this number. -/
inductive Sender where
  | syn (d : Dial)
  | connection (nm : TcpName)
  | reset (q : QueuedReply)
  | datagram (number : Nat)

/-- A packet of `who` that could go now, had it the link address of its next hop, may go first to `hop`. There can be more than
one: of two default routers, or of two IPv6 routes of one prefix length, the RFCs leave it to the host which it takes (RFC 4191 3.2
has the preference as the only "tie-breaker"). -/
inductive Wants (addressing : iface.Addressing) (now : Nat) (hop : List UInt8) : Sender → Prop where
  /-- The RFC's reading of a record lets a fresh connection with no event follow one that is over (`Follows`). No program
  asked for that one: a dial has begun, with the program's OPEN. -/
  | syn (d : Dial) (dialled : d ∈ g.dials) (from_ : HasSource s r (d.path r).source) (goes : GoesTo s r now (d.path r) hop)
      (none_ : ConnectionNow o s r d.nm fun c log => (phase c.agreed (proj (entries log)) ≠ .start ∨ activeOpen log = true) ∧
        ended (proj (entries log)) = false ∧ ourSyns (proj (entries log)) = []) : Wants addressing now hop (.syn d)
  | segment (nm : TcpName) (may : ConnectionNow o s r nm fun c log => MayGo c log ∧
      ¬ (0 < queued c.agreed (entries log) ∧ AwaitsTick c.agreed (entries log) now) ∧ ¬ EcnHeld c.agreed (entries log) now ∧
      HasSource s r (connectionPath r nm c).source ∧ GoesTo s r now (connectionPath r nm c) hop) :
      Wants addressing now hop (.connection nm)
  | reset (st : _) (q : QueuedReply) (rest : List QueuedReply) (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st)
      (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) (from_ : HasSource s r (endsOf q).1)
      (goes : GoesTo s r now (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) hop) : Wants addressing now hop (.reset q)
  /-- Its source is the one it goes from (`GoesFrom`). Where the host may choose among several, `hop` is the first hop from each. -/
  | datagram (slot : _) (x : _) (rest : _) (first : waiting r slot = x :: rest)
      (from_ : ∃ a, GoesFrom s r addressing x.2 a ∧ HasSource s r (RfcFormIpReading.ipAddrOf a))
      (goes : ∀ a, GoesFrom s r addressing x.2 a → HasSource s r (RfcFormIpReading.ipAddrOf a) → GoesTo s r now
        (pathOf (RfcFormIpReading.ipAddrOf a) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0) hop) :
      Wants addressing now hop (.datagram x.1)

/-- A message that came in that poll was from `x`, or a Redirect that names it. -/
def HeardOf (more : Records) (x : _root_.Link.Nd.Ip6) : Prop :=
  ∃ b f t ip icmp body os disable declined router,
    .rule (.nd b f t ip icmp (.accept body os) disable declined router) ∈ more.linkLog ∧
      (ip.src = x ∨ ∃ destination, body = .redirect x destination)

/-- `before` ends with a Redirect from the neighbor `a` that names `x`, and `x` had no entry when it came. A host takes a Redirect
only from "the current first-hop router" (RFC 4861 8.1), so it is read before the place of `a` can go to `x`. -/
def RedirectedBy (before : List LinkEvent) (a x : _root_.Link.Nd.Ip6) : Prop :=
  ∃ earlier b f t ip icmp destination os disable declined router,
    before = earlier ++ [.rule (.nd b f t ip icmp (.accept (.redirect x destination) os) disable declined router)] ∧ ip.src = a ∧
      LinkNow s { r with linkLog := r.linkLog ++ earlier } fun q => q.state.nd.cache x = none

/-- In the poll that adds `more` to `r`, Link gave the place of the neighbor `a`, whose link address it had, to a lookup. A place
that goes to a neighbor for a message that came (`HeardOf`), and that had none, is no such one: it may go before anything can be
sent. Nor is the place of `a` that goes to the target of its own Redirect (`RedirectedBy`). -/
def GaveUp (more : Records) (a : _root_.Link.Nd.Ip6) : Prop :=
  ∃ before e after, more.linkLog = before ++ .rule e :: after ∧
    LinkNow s { r with linkLog := r.linkLog ++ before } fun q =>
      (∃ entry, q.state.nd.cache a = some entry ∧ entry.reach ≠ .incomplete) ∧
      ∃ t, e = .collect t a ∨ ∃ claim, e = .evict t claim a ∧
        ∀ x, claim = .peer x ∨ claim = .router x → HeardOf more x → q.state.nd.cache x ≠ none ∧ ¬ RedirectedBy s r before a x

/-- A packet went to the neighbor `a` in that poll. -/
def SentTo (more : Records) (a : _root_.Link.Nd.Ip6) : Prop := ∃ t f asked wire, .rule (.send6 t f a asked wire) ∈ more.linkLog

/-- A packet of `who` went in that poll. The SYN and the datagram that `Wants` names have not gone. Two resets can be equal, so
for them it is any packet to `a`. -/
def Went (more : Records) (a : _root_.Link.Nd.Ip6) : Sender → Prop
  | .syn _ | .datagram _ => False
  | .reset _ => SentTo more a
  | .connection nm => ∃ m n, m < n ∧ ConnectionNow o s r nm (fun _ log => (txs (proj (entries log))).length = m) ∧
      ConnectionNow o s (r.and more) nm fun _ log => (txs (proj (entries log))).length = n

/-- Link gave up the place of `a` in the poll, `who` had a packet for `a` before it and has one after it, and none went. "Once
address resolution completes, the node transmits any queued packets" (RFC 4861 7.2.2). `Full6` alone would let the packet wait,
for `a` may not be solicited again yet. A packet that may go by another hop too may wait for that one. -/
structure LeftBehind (more : Records) (addressing : iface.Addressing) (now : Nat) (a : _root_.Link.Nd.Ip6) (who : Sender) : Prop where
  gave : GaveUp s r more a
  before : Wants o s r g addressing now a.toList who
  still : Wants o s (r.and more) g addressing now a.toList who
  noOther : ∀ hop, Wants o s (r.and more) g addressing now hop who → hop = a.toList
  none_ : ¬ Went o s r more a who

/-- Nothing that may go is left, at the time `clock`; with `noRoom`, the device refused a frame, and with `full`, the
poll sent all it has to inside the host (`InsideFull`), which excuses only what the transports have to send. -/
structure NothingLeft (full : Prop) (addressing : iface.Addressing) (clock : Int) : Prop where
  syns : ∀ d ∈ g.dials, SynGone o s r g (noRoom ∨ full) addressing clock d ∧ SynAgain o s r g (noRoom ∨ full) addressing clock d
  stream : ∀ d ∈ g.dials, StreamGone o s r g (noRoom ∨ full) addressing clock d
  connections : ∀ nm, ¬ ConnectionNow o s r nm fun c log => MayGo c log ∧
    ¬ (0 < queued c.agreed (entries log) ∧ AwaitsTick c.agreed (entries log) (msOf clock)) ∧
    ¬ EcnHeld c.agreed (entries log) (msOf clock) ∧ ¬ Held s r (noRoom ∨ full) (msOf clock) (connectionPath r nm c)
  /-- Resets leave in order: the first one left cannot go. -/
  resets : ∀ st, owedState (TcpLayerTopJoin.project r.tcpLog) = some st →
    ∀ q rest, st.replies ++ st.aborts.map Prod.snd = q :: rest →
      Held s r (noRoom ∨ full) (msOf clock) (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q))
  /-- So do the datagrams of a socket. One waits while its source is under test, or every IPv6
  address of the interface when the source was left to it. One from an IPv4 source that the host has only
  through `any_ip` waits for the hop from there (`WaitsByAnyIp`). One whose source the host lost is
  refused, and does not wait. It is a duty of one poll: under the condition at the head of this file (one frame a poll, and
  IP owes a message at every poll) a datagram may wait for ever. -/
  datagrams : ∀ slot x rest, waiting r slot = x :: rest →
    (∃ from_, GoesFrom s r addressing x.2 from_ ∧ WaitsForHop s r (msOf clock)
        (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0)) ∨
      (noRoom ∨ full) ∨ Tentative s r addressing x.2.source ∨
      (isV6 x.2.source = true ∧ Unspecified x.2.source ∧ (heldBy addressing true) ≠ [] ∧
        ∀ c ∈ heldBy addressing true, NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1)) ∨
      WaitsByAnyIp s r (msOf clock) x.2
  /-- And the messages of IP. None of them stays inside the host. The rest of a datagram that has begun to leave waits for the hop
  of the fragments before it, also when the host holds the address itself by now (`frameDestinations`). -/
  messages : IpNow s r fun st => ∀ f rest, st.q.owed = f :: rest →
    ((∀ address ∈ frameDestinations f, ¬ st.Keeps s.ip (s.medium = .Ip) (msOf clock) address) ∧
      (LinkWaits s r f.nextHop ∨ NoRequestYet s r (msOf clock) f.nextHop)) ∨ noRoom
  /-- And the reports of groups. They go to the group itself, so none waits for a station. -/
  reports : IpNow s r fun st => st.due = [] ∨ noRoom
  /-- No ARP reply and no Neighbor Advertisement is owed. -/
  answers : LinkNow s r fun q => (q.state.arp.owed = [] ∨ noRoom) ∧ (q.state.nd.owedNa = [] ∨ noRoom)

end

end StackAccept
