import RfcFormTcp
import TcpProtoSpec.Lookup
import TcpProtoSpec.Cookie
import AddressesRoutes
import Ip.Facts.HostPaths

/-! # `rfc/tcp` read as core's `Rfc`, for a whole host

`TcpProtoSpec.form` (`RfcFormTcp.lean`) reads one TCP part: one
connection's incarnations, over one fixed `Network`. A host holds many
connection records, and `rfc/tcp` states what happens between them: which
record an arriving segment reaches (`Lookup.Dispatch`), what a segment no
connection takes is answered with (`ClosedOk`, §3.10.7.1), what a record in
LISTEN does with one (`ListenOk`, §3.10.7.2), and what a passive OPEN may do
to the records already there (`HostOpenOk`, MUST-41 and MUST-42). This file
reads these together with every record's connection logs.

The host's events (`HostEv`):

* `conn nm x`: an event of the connection record named `nm` (an event of
  the connection form, `Ev`), with the socket pair it is for when it takes
  or gives a segment, and for an OPEN what the OPEN names.
* `closed`: a segment processed in CLOSED, with its reply.
* `listen`: a segment a record in LISTEN took and ignored or answered with
  a reset. It is the record's, but no connection's: a connection is "defined
  by a pair of sockets" (RFC 9293 §3.4.1), and a record in LISTEN has none
  until the SYN it takes fills it in ("If the listen was not fully specified
  (i.e., the remote socket was not fully specified), then the unspecified
  fields should be filled in now", RFC 9293 §3.10.7.2; "a passive OPEN will
  await an incoming connection request to any local IP address and then bind
  the local IP address of the connection to the particular address that is
  used", RFC 9293 §3.9.1.1). So it never enters the record's connection log,
  whose ports (`ConnectionPortsOk`) and local address (MUST-45,
  `LocalAddressOk`) are the connection's. Only the segment a record in
  LISTEN takes to open a connection is an event of that record: "A
  connection starts; its log begins with this segment"
  (`ListenOutcome.opens`).
* `ignored`: a segment the address rules discard before any record sees
  it (`Lookup.Went.ignored`).
* `discarded`: octets IP handed TCP that are not a segment, dropped before
  any record sees them (`Received net bs (.drop e)`, MUST-3).
* `refused`: a passive OPEN that returned an error (`HostEntry.refused`).

`Allowed` (`HostReads`): each record's events are read as connection logs,
each checked by `rfc/tcp`'s endpoint rules (`EndpointTrace`) for the pair it
is for, as `TcpProtoSpec.form` reads them (`RecReads`); every arriving
segment went where `Lookup.Dispatch` says, given the records the host held
at that point of the log (`held`); every CLOSED reply meets `ClosedOk` (in
`Dispatch`); every LISTEN outcome meets `ListenOk`; and the host's OPEN log
meets `HostOpenOk`; and a record in TIME-WAIT ends early only to hand a SYN
to a record in LISTEN (`HandOffsOk`). `Finished`: every record's connection logs are finished
as the connection form says (`EndpointFinished`).

A record's connection logs need not all be for one pair. A record in LISTEN
has no remote socket until a SYN fills it in (§3.10.7.2: "If the listen was
not fully specified (i.e., the remote socket was not fully specified), then
the unspecified fields should be filled in now"), and a connection from a
passive OPEN may return to LISTEN (§3.10.7.4: "If this connection was
initiated with a passive OPEN (i.e., came from the LISTEN state), then
return this connection to LISTEN state and return") and be filled in again
by a SYN from another socket. So each connection log of a record carries its
own pair (`Inc`), kept from one log to the next except by a log that starts
afresh or in LISTEN and has events of its own (`PairsLinked`). With one pair for all of a record's events, the
record's reading is the connection form's (`record_iff_form`,
`record_finished_iff`), and so is a host of one record
(`allowed_one_record_iff`, `finished_one_record_iff`).

* Below: a segment from IP with its source and destination addresses, and
  what else IP hands a record (`FromIp`).
* Above: an OPEN, with what it names, and the other calls on a record.
* Up: the name an OPEN returned, what TCP tells a record's application, and
  a refused passive OPEN.
* Down: a record's segments and advice to IP, from its local address to its
  remote one, and the host's resets for segments no connection took.
-/

/- RFC 9293 §3.9.1.1, verbatim:

     A local connection name will be returned to the user by the TCP
     implementation.  The local connection name can then be used as a
     shorthand term for the connection defined by the <local socket,
     remote socket> pair.
-/

/- RFC 9293 §3.9.2, verbatim:

     Any lower-level protocol will have to provide the source address,
     destination address, and protocol fields, and some way to determine
     the "TCP length", both to provide the functional equivalent service
     of IP and to be used in the TCP checksum.
-/

open Machines

namespace TcpProtoSpec

variable {Message : Type}

/-- The event takes or gives a segment, an ICMP error, or advice for its path:
what goes below or down with the addresses of its pair, and a segment
rebuilt from a SYN cookie, which is of its pair too. -/
def Ev.addressed : Ev Message → Bool
  | .entry (.sent ..) | .entry (.received ..) | .entry (.icmp ..) | .entry (.negativeAdvice _) => true
  | .dropped .. | .reset .. => true
  | .rebuilt (.sent ..) | .rebuilt (.received ..) => true
  | _ => false

/-- The local port, remote port and local address of the segment the event
takes or gives: of a segment sent, of one received, and as the header reads
of octets dropped or reset. -/
def Ev.ends : Ev Message → Option (UInt16 × UInt16 × AddressesRoutes.Address)
  | .entry (.sent x m) | .rebuilt (.sent x m) =>
    some (x.seg.header.srcPort, x.seg.header.dstPort, m.localAddress)
  | .entry (.received x m) | .rebuilt (.received x m) =>
    some (x.seg.header.dstPort, x.seg.header.srcPort, m.localAddress)
  | .dropped _ s _ | .reset _ s _ =>
    some ((parseHeader s.bytes).dstPort, (parseHeader s.bytes).srcPort, s.ip.localAddress)
  | _ => none

/-- The OPEN call of the event: an OPEN carried out or refused. -/
def Ev.openCall : Ev Message → Option UserCall
  | .entry (.user _ c) | .entry (.refused _ c _) =>
    match c with
    | .openActive .. | .openPassive .. => some c
    | _ => none
  | _ => none

/-- The event is an OPEN carried out: it returns a local connection name. -/
def Ev.isOpen : Ev Message → Bool
  | .entry (.user _ (.openActive ..)) | .entry (.user _ (.openPassive ..)) => true
  | _ => false

namespace HostForm

open Lookup

/-- An IP address: 32 bits for IPv4, 128 for IPv6 (the shared
`AddressesRoutes.Address`). -/
abbrev Address := AddressesRoutes.Address

/-- The IP layer of a socket pair: its local address is the `Network`'s
source (`Network.localAddress`), its remote address the destination. None
when the two addresses are of different IP versions. -/
def network (p : Pair Address) : Option Network :=
  match p.localSocket.address, p.remoteSocket.address with
  | .v4 l, .v4 r => some (.ipv4 l r)
  | .v6 l, .v6 r => some (.ipv6 l r)
  | _, _ => none

open FictionetSpec.Ip.Host in
/-- RFC 8201 §§5.2 and 5.4. Given a validated reduction and its resulting
current IP state, an ordinary TCP send on the same IPv6 path uses the new
limit. IP's path representation decides which flows share the estimate.
The transport protocol of the packet that prompted the feedback is immaterial
to this read of the path limit. -/
def Ipv6PathMtuSendOk (cfg : HostConfig) (before after : HostPaths) (now : Nat)
    (observed : PathKey) (reported : Nat) (net : Network) (trafficClass : Nat)
    (localConfig : LocalConfig) (prior : List Event) (x : Tx) : Prop :=
  match net with
  | .ipv4 .. => True
  | .ipv6 src dst =>
    let path : PathKey :=
      ⟨true, FictionetSpec.Ip.natBytes 16 src.toNat, FictionetSpec.Ip.natBytes 16 dst.toNat, trafficClass⟩
    observed.ipv6 = true → observed.destination = path.destination →
      pmtuKey cfg observed = pmtuKey cfg path →
      TooBigReceived6 cfg before now observed reported true after →
      after.estimate cfg observed < before.estimate cfg observed →
      now ≤ x.t → x.pathProbeLimit = none →
      let limit := after.sendLimit cfg path - 40
      mmsSFor localConfig prior x ≤ limit ∧ x.bytes.length + x.loc.ipOptionSize ≤ limit

/-- What an OPEN names beside its `UserCall` (RFC 9293 §3.9.1.1, "OPEN
(local port, remote socket, active/passive ...)"): an active OPEN its local
port and remote socket; a passive OPEN what it awaits (`Lookup.Awaits`). -/
inductive Opens where
  | active (localPort : UInt16) (remote : Socket Address)
  | passive (l : Awaits Address)

/-- An event of a connection record: the connection form's event, the
pair it is for when it takes or gives a segment, and what an OPEN names. -/
structure Tagged (Message : Type) where
  pair : Option (Pair Address)
  opens : Option Opens
  ev : Ev Message

/-- A segment that arrived and that no record logged: its addresses, its
octets with IP's facts, and the segment they decode as. -/
structure Arriving where
  source : Address
  destination : Address
  s : SegmentIn
  seg : Segment

/-- What IP handed up with it. -/
def Arriving.arrival (a : Arriving) : Arrival :=
  ⟨a.seg, a.s.facts.broadcastDestination, a.s.facts.sourceValid, a.s.facts.more, a.s.facts.ce,
    a.s.facts.returnRoute, unspecifiedSource a.source⟩

/-- The pair it arrived for: its destination is the local socket. -/
def Arriving.pair (a : Arriving) : Pair Address :=
  ⟨⟨a.destination, a.seg.header.dstPort⟩, ⟨a.source, a.seg.header.srcPort⟩⟩

/-- Its octets are the segment: `Received` accepts them over the IP layer
of its addresses. -/
def Arriving.Accepted (a : Arriving) : Prop :=
  ∃ net, network a.pair = some net ∧ Received net a.s.bytes (.accept a.seg)

/-- A reply the host sends for it: octets that are the segment over the
same IP layer (`Encodes`). -/
def ReplyOk (a : Arriving) : Option (Segment × Bytes) → Prop
  | none => True
  | some (r, bs) => ∃ net, network a.pair = some net ∧ Encodes net r bs

/-- The LISTEN outcome of a reply or none. -/
def outcome : Option (Segment × Bytes) → ListenOutcome
  | none => .ignore
  | some (r, _) => .reply r

/-- An event of the host. -/
inductive HostEv (Message : Type) where
  /-- An event of the connection record `nm`. -/
  | conn (nm : Nat) (x : Tagged Message)
  /-- A segment processed in CLOSED, with the reply, if any (§3.10.7.1). -/
  | closed (t : Nat) (a : Arriving) (reply : Option (Segment × Bytes))
  /-- A segment the record `nm` in LISTEN took, ignored or answered with
  the reply (§3.10.7.2). -/
  | listen (t : Nat) (nm : Nat) (a : Arriving) (reply : Option (Segment × Bytes))
  /-- A segment the address rules discard before any record sees it. -/
  | ignored (t : Nat) (a : Arriving)
  /-- Octets dropped before any record saw them, for the error they have. -/
  | discarded (t : Nat) (source destination : Address) (s : SegmentIn) (e : DecodeError)
  /-- A passive OPEN that returned an error. -/
  | refused (t : Nat) (l : Awaits Address) (localAddress : Option Address) (why : OpenRefusal)
  /-- A <SYN> for a port a live connection keeps, with no TCB and no record
  in LISTEN: answered with a cookie <SYN,ACK> and no record (RFC 4987 §3.6). -/
  | cookie (t : Nat) (a : Arriving) (reply : Segment × Bytes)
  /-- An <ACK> that confirms a cookie while no record is in LISTEN: dropped
  with no reply. -/
  | cookieHeld (t : Nat) (a : Arriving)

/-- What IP hands the host. -/
inductive Below (Message : Type) where
  /-- A segment, with its source and destination addresses. -/
  | segment (source destination : Address) (s : SegmentIn)
  /-- What else IP hands the record `nm`. -/
  | conn (nm : Nat) (x : FromIp Message)

/-- What the application asks of the host. -/
inductive Above where
  /-- An OPEN: it names no record; the host returns one. -/
  | opens (o : Opens) (c : UserAsk)
  /-- Another call, on the record `nm`. -/
  | call (nm : Nat) (c : UserAsk)

/-- What the host tells the application. -/
inductive Up where
  /-- The local connection name an OPEN returned. -/
  | named (nm : Nat)
  /-- What TCP tells the application of the record `nm`. -/
  | user (nm : Nat) (u : ToUser)
  /-- A passive OPEN returned an error. -/
  | openRefused (why : OpenRefusal)

/-- What the host gives IP. -/
inductive Down where
  /-- A record's segment or advice, with its source and destination
  addresses. -/
  | conn (source destination : Address) (d : ToIp)
  /-- A reset the host sends for a segment no connection took, with its
  source and destination addresses. -/
  | reply (source destination : Address) (bytes : Bytes)

def Tagged.below (nm : Nat) (x : Tagged Message) : List (Below Message) :=
  x.ev.below.flatMap fun b => match b, x.pair with
    | .segment s, some p => [.segment p.remoteSocket.address p.localSocket.address s]
    | .segment _, none => []
    | b, _ => [.conn nm b]

def Tagged.above (nm : Nat) (x : Tagged Message) : List Above :=
  x.ev.above.map fun c => match x.opens with
    | some o => .opens o c
    | none => .call nm c

def Tagged.up (nm : Nat) (x : Tagged Message) : List Up :=
  (if x.ev.isOpen then [.named nm] else []) ++ x.ev.up.map (.user nm)

def Tagged.down (x : Tagged Message) : List Down :=
  match x.pair with
  | some p => x.ev.down.map (.conn p.localSocket.address p.remoteSocket.address)
  | none => []

def HostEv.below : HostEv Message → List (Below Message)
  | .conn nm x => x.below nm
  | .closed _ a _ | .listen _ _ a _ | .ignored _ a => [.segment a.source a.destination a.s]
  | .cookie _ a _ | .cookieHeld _ a => [.segment a.source a.destination a.s]
  | .discarded _ src dst s _ => [.segment src dst s]
  | .refused .. => []

def HostEv.above : HostEv Message → List Above
  | .conn nm x => x.above nm
  | .refused _ l la _ => [.opens (.passive l) (.openPassive la)]
  | _ => []

def HostEv.up : HostEv Message → List Up
  | .conn nm x => x.up nm
  | .refused _ _ _ why => [.openRefused why]
  | _ => []

def HostEv.down : HostEv Message → List Down
  | .conn _ x => x.down
  | .closed _ a r | .listen _ _ a r =>
    match r with
    | some (_, bs) => [.reply a.destination a.source bs]
    | none => []
  | .cookie _ a (_, bs) => [.reply a.destination a.source bs]
  | _ => []

def HostEv.time : HostEv Message → Option Nat
  | .conn _ x => x.ev.time
  | .closed t .. | .listen t .. | .ignored t _ | .discarded t .. | .refused t ..
  | .cookie t .. | .cookieHeld t _ => some t

/-! ## A record's connection logs -/

/-- What an OPEN names fits the pair of its connection log: an active OPEN
its local port and remote socket; a passive OPEN's local address is the one
its `UserCall` gives. An event that is no OPEN names nothing. -/
def OpensOk (p : Pair Address) : Option Opens → Option UserCall → Prop
  | none, none => True
  | some (.active port remote), some (.openActive ..) =>
    p.localSocket.port = port ∧ p.remoteSocket = remote
  | some (.passive l), some (.openPassive la) => la = l.address
  | _, _ => False

/-- An event fits the pair `p`: a segment it takes or gives is for the
pair's ports ("A connection is defined by a pair of sockets", RFC 9293 §3.4.1;
"A pair of sockets uniquely identifies each connection", RFC 793 §1.5) and its local address, and what an OPEN names fits. -/
def Fits (p : Pair Address) (x : Tagged Message) : Prop :=
  (∀ lp rp la, x.ev.ends = some (lp, rp, la) →
    lp = p.localSocket.port ∧ rp = p.remoteSocket.port ∧
      la = p.localSocket.address) ∧
  OpensOk p x.opens x.ev.openCall

/-- An event of a connection log for `p`: the pair it names, if any, is
`p`; one that takes or gives a segment names it; and it fits `p`. -/
def TagOk (p : Pair Address) (x : Tagged Message) : Prop :=
  (∀ q, x.pair = some q → q = p) ∧ (x.ev.addressed = true → x.pair = some p) ∧ Fits p x

/-- A receive tag reads the segment's destination and source sockets. -/
theorem TagOk.received {Message : Type} {rx : Rx} {more : RecvMore} {pair : Pair Address}
    (localPort : rx.seg.header.dstPort = pair.localSocket.port)
    (remotePort : rx.seg.header.srcPort = pair.remoteSocket.port)
    (localAddress : more.localAddress = pair.localSocket.address) :
    TagOk pair (⟨some pair, none, .entry (.received rx more)⟩ : Tagged Message) := by
  unfold TagOk Fits
  refine ⟨fun q named => (Option.some.inj named).symm, fun _ => rfl, ?_, trivial⟩
  intro lp rp la address
  simp only [Ev.ends, localPort, remotePort, localAddress, Option.some.injEq, Prod.mk.injEq] at address
  obtain ⟨rfl, rfl, rfl⟩ := address
  exact ⟨rfl, rfl, rfl⟩

/-- One connection log of a record (`Conn`), and the pair it is for. -/
structure Inc (Message : Type) extends Conn Message where
  pair : Pair Address

/-- The connection log the `k`-th of the record's own events is in. -/
def incAt : List (Inc Message) → Nat → Option (Inc Message)
  | [], _ => none
  | c :: rest, k => if k < c.own.length then some c else incAt rest (k - c.own.length)

/-- The connection log a record is in after its first `k` own events, and
that log so far. At the end of one log the record is in the next, which
starts where the one before ended (`Follows`). -/
def current : List (Inc Message) → Nat → Option (Inc Message × List (Ev Message))
  | [], _ => none
  | [c], k => some (c, c.carried ++ c.own.take k)
  | c :: d :: rest, k =>
    if k < c.own.length then some (c, c.carried ++ c.own.take k)
    else current (d :: rest) (k - c.own.length)

/-- Each log keeps the pair of the one before, except one that starts
afresh or in LISTEN with events of its own: those may be for another pair. -/
def PairsLinked : List (Inc Message) → Prop
  | c :: d :: rest =>
    (d.pair = c.pair ∨ ((d.start = .listen ∨ d.start = .fresh) ∧ d.own ≠ [])) ∧
      PairsLinked (d :: rest)
  | _ => True

/-- `ReopenOkUntimed` of each reopened log and the log before it, over the IP
layer of their pair, as `Reopens`. -/
def IncReopens {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) :
    List (Inc Message) → Prop
  | b :: c :: rest =>
    (c.start = .reopened → ∀ net, network b.pair = some net →
      ReopenOkUntimed cfgOf secret net tolPpm b.agreed b.proto c.agreed c.proto
        (proj (entries (resumedOwn (rest.map Inc.toConn))))) ∧
      IncReopens cfgOf secret tolPpm (c :: rest)
  | _ => True

/-- A connection log is correct for its pair: the events it adds meet
`Ev.Ok` and it meets the untimed endpoint rules (`EndpointTraceUntimed`), both
over the IP layer of its pair, with `reopened := c.start.isReopened` and
`cookie` whether it has entries rebuilt from a SYN cookie.
The 500 ms ACK deadline (`AckDeadlinesOk`, MUST-40) is enforced in
`Inc.Finished` / `form.Finished`. -/
def Inc.Ok {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (c : Inc Message)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) : Prop :=
  ∃ net, network c.pair = some net ∧ (∀ e ∈ c.own, e.Ok net) ∧
    EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log) c.start.isReopened
      staleOffer handedOff (c.own.any Ev.isRebuilt)

/-- A connection log is finished for its pair (`EndpointFinished`), with
`reopened := c.start.isReopened` and `cookie` as in `Inc.Ok`. -/
def Inc.Finished {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (c : Inc Message)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) : Prop :=
  ∃ net, network c.pair = some net ∧
    EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log) c.start.isReopened
      staleOffer handedOff (c.own.any Ev.isRebuilt)

/-- A record's events `log` read as the connection logs `cs`, as `Reads`
reads a part's: the first starts fresh, each later one follows the one
before, the reopened ones meet `ReopenOk`, the record's events are the
logs' own events in order, each for the pair of its log, and every log is
correct for its pair. -/
def RecReads {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (log : List (Tagged Message)) (cs : List (Inc Message))
    (staleOffer : Inc Message → Nat → List (Option Bool) := fun _ _ => [])
    (handedOff : Inc Message → Bool := fun _ => false) : Prop :=
  (∃ c rest, cs = c :: rest ∧ c.start = .fresh ∧ c.carried = []) ∧
  Linked none (cs.map Inc.toConn) ∧ PairsLinked cs ∧ IncReopens cfgOf secret tolPpm cs ∧
  (∀ c, cs.getLast? = some c → ended c.proto = true →
    nextStart c.toConn = .fresh ∨ nextStart c.toConn = .listen) ∧
  log.map Tagged.ev = (cs.map fun c => c.own).flatten ∧
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) (log.map Tagged.ev) ∧
  (∀ k x, log[k]? = some x → ∃ c, incAt cs k = some c ∧ TagOk c.pair x) ∧
  ∀ c ∈ cs, c.Ok cfgOf secret tolPpm cfg (staleOffer c) (handedOff c)

theorem RecReads.ownEvents {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff) :
    log.map Tagged.ev = (cs.map fun c => c.own).flatten := by
  obtain ⟨_, _, _, _, _, events, _, _, _⟩ := reads
  exact events

/-- Read the incarnation and its tag at an existing position in the record. -/
theorem RecReads.tagAt {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff)
    {i : Nat} {tag : Tagged Message} (found : log[i]? = some tag) :
    ∃ c, incAt cs i = some c ∧ TagOk c.pair tag := by
  obtain ⟨start, linked, pairs, reopens, last, events, times, tags, valid⟩ := reads
  exact tags i tag found

theorem RecReads.linked {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff) :
    Linked none (cs.map Inc.toConn) :=
  reads.2.1

theorem RecReads.incOk {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff)
    (c : Inc Message) (member : c ∈ cs) :
    c.Ok cfgOf secret tolPpm cfg (staleOffer c) (handedOff c) := by
  obtain ⟨_, _, _, _, _, _, _, _, allOk⟩ := reads
  exact allOk c member

/-- `P` holds of every log not superseded, as `AllLive`. -/
def IncLive (P : Inc Message → Prop) : List (Inc Message) → Prop
  | [] => True
  | c :: rest => (¬ Superseded (rest.map Inc.toConn) → P c) ∧ IncLive P rest

/-! ## The records a host holds -/

/-- The records named in the log. -/
def names : List (HostEv Message) → List Nat
  | [] => []
  | .conn nm _ :: rest => nm :: names rest
  | _ :: rest => names rest

theorem mem_names_of_conn_mem {nm : Nat} {x : Tagged Message} {l : List (HostEv Message)}
    (h : HostEv.conn nm x ∈ l) : nm ∈ names l := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · simp [names]
    · cases e <;> simp [names, ih hr]

/-- The events of the record `nm`. -/
def subLog (nm : Nat) : List (HostEv Message) → List (Tagged Message)
  | [] => []
  | .conn n x :: rest => if n = nm then x :: subLog nm rest else subLog nm rest
  | _ :: rest => subLog nm rest

/-- What the latest passive OPEN of the record awaits. -/
def awaitsAt (nm : Nat) (pre : List (HostEv Message)) : Option (Awaits Address) :=
  ((subLog nm pre).filterMap fun x =>
    if x.ev.isOpen then
      match x.opens with
      | some (.passive l) => some l
      | _ => none
    else none).getLast?

theorem awaitsAt_eq_of_subLog {nm : Nat} {before after : List (HostEv Message)}
    (same : subLog nm before = subLog nm after) : awaitsAt nm before = awaitsAt nm after := by
  unfold awaitsAt
  rw [same]

/-- The connection log's latest OPEN is passive (aligned with
`TcpProtoSpec.listening`: an active OPEN on a LISTEN record transitions it
out of listening immediately, RFC 9293 §3.10.1). -/
def listens (l : List (Ev Message)) : Bool :=
  lastCall (entries l) (fun c => match c with
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none) == some true

/- RFC 9293 §3.10.1, verbatim:

   *  Create a new transmission control block (TCB) to hold connection
      state information.  Fill in local socket identifier, remote
      socket, Diffserv field, security/compartment, and user timeout
      information.  Note that some parts of the remote socket may be
      unspecified in a passive OPEN and are to be filled in by the
      parameters of the incoming SYN segment.
-/

/-- Whether the most recent OPEN call in `l` was an active OPEN (RFC 9293
§3.10.1: active OPEN creates the TCB with its 4-tuple immediately, before
the initial SYN is emitted). -/
def activeOpen (l : List (Ev Message)) : Bool :=
  lastCall (entries l) (fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none) == some true

/-- What a record holds after its first `k` own events: a TCB of its pair
when its connection log has not ended and either is past `Phase.start` or was
created by an active OPEN (RFC 9293 §3.10.1); a record in LISTEN that awaits
`aw` when its log is a passive OPEN's that has not ended and is in LISTEN;
else nothing. -/
def stateOf (cs : List (Inc Message)) (k : Nat) (aw : Option (Awaits Address)) :
    Records Address :=
  match current cs k with
  | none => ⟨[], []⟩
  | some (c, l) =>
    if ended (proj (entries l)) then ⟨[], []⟩
    else if phase c.agreed (proj (entries l)) == .start then
      if listens l then
        match aw with
        | some w => ⟨[], [w]⟩
        | none => ⟨[], []⟩
      else if activeOpen l then ⟨[c.pair], []⟩
      else ⟨[], []⟩
    else ⟨[c.pair], []⟩

/-- What the record `nm` holds after the events `pre`, its events read as
`cs nm`. -/
def recordAt (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) :
    Records Address :=
  stateOf (cs nm) (subLog nm pre).length (awaitsAt nm pre)

theorem recordAt_eq (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) :
    recordAt cs pre nm = stateOf (cs nm) (subLog nm pre).length (awaitsAt nm pre) := rfl

/-- The records the host holds after the events `pre` (`Lookup.Records`). -/
def held (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) : Records Address :=
  ⟨(names pre).flatMap fun nm => (recordAt cs pre nm).tcbs,
    (names pre).flatMap fun nm => (recordAt cs pre nm).listening⟩

theorem held_eq (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) :
    held cs pre =
      ⟨(names pre).flatMap fun nm => (recordAt cs pre nm).tcbs,
        (names pre).flatMap fun nm => (recordAt cs pre nm).listening⟩ := rfl

/-- The host holds the same connections when the reading of each named record agrees. -/
theorem held_eq_of_recordAt {cs cs' : Nat → List (Inc Message)} {log : List (HostEv Message)}
    (same : ∀ nm ∈ names log, recordAt cs' log nm = recordAt cs log nm) :
    held cs' log = held cs log := by
  rw [held_eq, held_eq]
  congr 1
  · apply List.flatMap_congr
    intro nm named
    rw [same nm named]
  · apply List.flatMap_congr
    intro nm named
    rw [same nm named]

/-- The application released the connection's name (`RELEASE`). -/
def releasedIn (l : List (Ev Message)) : Bool :=
  (entries l).any fun e => match e with
    | .user _ .release => true
    | _ => false

/-- What the record `nm`'s latest passive OPEN awaited, while a connection
it accepted is open: past LISTEN, not ended, opened passively, and not
released. A connection in TIME-WAIT keeps it too. -/
def keptAt (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) :
    List (Awaits Address) :=
  match current (cs nm) (subLog nm pre).length, awaitsAt nm pre with
  | some (c, l), some w =>
    if !ended (proj (entries l)) && phase c.agreed (proj (entries l)) != .start &&
        openedPassively (entries l) && !releasedIn l then [w] else []
  | _, _ => []

/-- The ports and addresses the host keeps after the events `pre`: what
each record's passive OPEN awaited, while a connection it accepted is open
(`keptAt`). -/
def kept (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) : List (Awaits Address) :=
  (names pre).eraseDups.flatMap (keptAt cs pre)

/-- The record `nm` is where the segment went: the TCB of the pair, or the
record in LISTEN that awaits it. -/
def Holds (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) :
    Went Address → Prop
  | .tcb p => (recordAt cs pre nm).tcbs = [p]
  | .listen l => (recordAt cs pre nm).listening = [l]
  | _ => False

/-- The pair a segment a record received arrived for: the addresses of the
record's pair and the segment's ports. -/
def pairOf (p : Pair Address) (x : Rx) : Pair Address :=
  ⟨⟨p.localSocket.address, x.seg.header.dstPort⟩, ⟨p.remoteSocket.address, x.seg.header.srcPort⟩⟩

/-- A segment a record in LISTEN took into its connection log opens the
connection: it is processed, with the outcome `opens` of `ListenOk` ("A
connection starts; its log begins with this segment"). A segment the record
ignores or answers with a reset is no connection's (RFC 9293 §3.4.1: "A
connection is defined by a pair of sockets"; the pair is filled in by the
SYN it takes, §3.10.7.2) and is the host's `listen` event, and a SYN the
address rules silence is the host's `ignored` event (MUST-57, MUST-63). -/
def ListenLogged (tsForNew : Bool) (x : Rx) (dropSynFin : Bool := false) : Prop :=
  x.d.action = .process ∧ ListenOk tsForNew x.arrival .opens dropSynFin

/-- The listener setting of the record `nm` after the events `pre`: whether
the <SYN,ACK> its connection log would send to a new <SYN> carrying the
Timestamps option carries it too, as read from the calls before that SYN. -/
def tsForNewAt (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) : Bool :=
  match current (cs nm) (subLog nm pre).length with
  | some (c, log) => timestampOfferNow c.agreed (entries log)
  | none => false

theorem tsForNewAt_eq (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) :
    tsForNewAt cs pre nm =
      match current (cs nm) (subLog nm pre).length with
      | some (c, log) => timestampOfferNow c.agreed (entries log)
      | none => false := rfl

/-- Live listener record identifiers in `pre` awaiting `pair`. -/
def matchingListeners (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (pair : Pair Address) : List Nat :=
  (names pre).eraseDups.filter fun nm =>
    (recordAt cs pre nm).listening.any (·.takes pair)

/-- Deterministic selection of the minimum record identifier. -/
def pickMin : List Nat → Option Nat
  | [] => none
  | nm :: rest =>
    match pickMin rest with
    | none => some nm
    | some best => some (min nm best)

/-- The exact matching live listener selected in row order (lowest `nm`, matching
native `listener_for` via `tcpNameId` row-major encoding). -/
def firstMatchingListener (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) (pair : Pair Address) : Option Nat :=
  pickMin (matchingListeners cs pre pair)

/-- Index in `evs` of the `.entry` producing `entryIdx` in `entries evs`. -/
def evIdxOfEntry : List (Ev Message) → Nat → Option Nat
  | [], _ => none
  | .entry _ :: _, 0 => some 0
  | .entry _ :: rest, k + 1 => (evIdxOfEntry rest k).map (· + 1)
  | .rebuilt _ :: _, 0 => some 0
  | .rebuilt _ :: rest, k + 1 => (evIdxOfEntry rest k).map (· + 1)
  | .dropped .. :: rest, k => (evIdxOfEntry rest k).map (· + 1)
  | .reset .. :: _, 0 => none
  | .reset .. :: rest, k + 1 => (evIdxOfEntry rest k).map (· + 1)

/-- Index in `log` of the `subIdx`-th `.conn nm _` event. -/
def hostIdxOfSub (nm : Nat) : List (HostEv Message) → Nat → Option Nat
  | [], _ => none
  | .conn n _ :: rest, 0 =>
    if n = nm then some 0 else (hostIdxOfSub nm rest 0).map (· + 1)
  | .conn n _ :: rest, k + 1 =>
    if n = nm then (hostIdxOfSub nm rest k).map (· + 1)
    else (hostIdxOfSub nm rest (k + 1)).map (· + 1)
  | .closed .. :: rest, k | .listen .. :: rest, k
  | .ignored .. :: rest, k | .discarded .. :: rest, k | .refused .. :: rest, k
  | .cookie .. :: rest, k | .cookieHeld .. :: rest, k =>
    (hostIdxOfSub nm rest k).map (· + 1)

/-- Total prior `own` lengths for every occurrence of `c` in `cs`. -/
noncomputable def incPriorLens (cs : List (Inc Message)) (c : Inc Message) : List Nat :=
  let rec go (acc : Nat) : List (Inc Message) → List Nat
    | [] => []
    | d :: rest =>
      haveI := Classical.propDecidable
      if c = d then acc :: go (acc + d.own.length) rest
      else go (acc + d.own.length) rest
  go 0 cs

/-- For an incarnation of `nm` beginning at own-event offset `prior`, the
Timestamps offer of the first matching live listener at the moment entry
`entryIdx` arrives in `log` (`none` when falling back to the TIME-WAIT row). -/
def hostOfferAtOffset (log : List (HostEv Message))
    (cs : Nat → List (Inc Message)) (nm prior : Nat) (c : Inc Message) (entryIdx : Nat) :
    Option Bool :=
  let carriedLen := (entries c.carried).length
  if entryIdx < carriedLen then none
  else
    match evIdxOfEntry c.own (entryIdx - carriedLen) with
    | none => none
    | some ownEvIdx =>
      match hostIdxOfSub nm log (prior + ownEvIdx) with
      | none => none
      | some hIdx =>
        let pre := log.take hIdx
        (firstMatchingListener cs pre c.pair).map (tsForNewAt cs pre)

/-- Host-supplied RFC 6191 Timestamps offer observation for `isTwSynDrop`
arrivals in incarnation `c` of record `nm`, tied to the exact matching listener
(`firstMatchingListener`, `tsForNewAt`) before the arrival (with `none` falling
back to the TIME-WAIT row's own pre-arrival setting). -/
noncomputable def hostStaleOffer (log : List (HostEv Message))
    (cs : Nat → List (Inc Message)) (nm : Nat) (c : Inc Message) (entryIdx : Nat) :
    List (Option Bool) :=
  (incPriorLens (cs nm) c).map fun prior =>
    hostOfferAtOffset log cs nm prior c entryIdx

/-- The two adjacent host events and the exact listener prefix for a completed handoff. -/
structure HostHandoffAtOffset (log : List (HostEv Message)) (cs : Nat → List (Inc Message))
    (nm prior : Nat) (c : Inc Message) where
  index : Nat
  previousName : Nat
  close : Tagged Message
  time : Nat
  previous : Inc Message
  previousLog : List (Ev Message)
  recipient : Tagged Message
  syn : Rx
  more : RecvMore
  ownIndex : Nat
  different : previousName ≠ nm
  hasRecipient : index + 1 < log.length
  atClose : log[index]? = some (.conn previousName close)
  closes : close.ev = .entry (.wire (.closed time .handOff))
  previousCurrent :
    current (cs previousName) (subLog previousName (log.take index)).length = some (previous, previousLog)
  selects : firstMatchingListener cs (log.take index) previous.pair = some nm
  atRecipient : log[index + 1]? = some (.conn nm recipient)
  receives : recipient.ev = .entry (.received syn more)
  recipientPair : recipient.pair = some previous.pair
  connectionPair : c.pair = previous.pair
  sameTime : syn.t = time
  processes : syn.d.action = .process
  eligible : twSynMayReopen syn.d.timestampOffer previous.agreed (proj (entries previousLog)) syn.seg = true
  offset : (subLog nm (log.take (index + 1))).length = prior + ownIndex
  ownBound : ownIndex < c.own.length
  ownEvent : c.own[ownIndex]? = some recipient.ev
  listenLog : List (Ev Message)
  listenerCurrent : current (cs nm) (prior + ownIndex) = some (c, listenLog)
  listenerLive : ended (proj (entries listenLog)) = false
  listenerStart : phase c.agreed (proj (entries listenLog)) = .start
  listenerPassivelyOpen : listens listenLog = true

/-- A completed handoff opens the recipient incarnation at this own-event offset. -/
noncomputable def hostHandedOffAtOffset (log : List (HostEv Message))
    (cs : Nat → List (Inc Message)) (nm prior : Nat) (c : Inc Message) : Bool :=
  haveI := Classical.propDecidable
  decide (Nonempty (HostHandoffAtOffset log cs nm prior c))

theorem hostHandedOffAtOffset_receipt {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm prior : Nat} {c : Inc Message} :
    hostHandedOffAtOffset log cs nm prior c = true ↔ Nonempty (HostHandoffAtOffset log cs nm prior c) := by
  simp only [hostHandedOffAtOffset, decide_eq_true_eq]

theorem HostHandoffAtOffset.initialSyn {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm prior : Nat} {c : Inc Message}
    (receipt : HostHandoffAtOffset log cs nm prior c) : receipt.syn.seg.isInitialSyn = true := by
  have eligible := receipt.eligible
  simp only [twSynMayReopen, Bool.and_eq_true] at eligible
  obtain ⟨⟨⟨_, initial⟩, _⟩, _⟩ := eligible
  exact initial

/-- Host-supplied TIME-WAIT hand-off observation for incarnation `c` of record `nm`.
Every occurrence of `c` in `cs nm` (at least one) must be opened by a completed
`HandOffsOk` pair at its opening offset, ensuring neither a later incarnation nor
a subsequent `.received` event can borrow the exemption. -/
noncomputable def hostHandedOff (log : List (HostEv Message))
    (cs : Nat → List (Inc Message)) (nm : Nat) (c : Inc Message) : Bool :=
  (incPriorLens (cs nm) c) != [] &&
    (incPriorLens (cs nm) c).all fun prior => hostHandedOffAtOffset log cs nm prior c

/- RFC 9293 §3.9.2.2, verbatim:

   3.9.2.2.  ICMP Messages

      TCP implementations MUST act on an ICMP error message passed up from
      the IP layer, directing it to the connection that created the error
      (MUST-54).  The necessary demultiplexing information can be found in
      the IP header contained within the ICMP message.

      This applies to ICMPv6 in addition to IPv4 ICMP.
-/

/-- The 4-tuple `<local socket, remote socket>` of the outgoing TCP segment
quoted inside an ICMP error message (RFC 9293 §3.9.2.2 MUST-54): source and
destination IP addresses from the quoted original IP header (`e.originalHeader`:
bytes 12..19 for IPv4 per RFC 791 §3.1, bytes 8..39 for IPv6 per RFC 8200 §3),
and source and destination TCP ports from the quoted TCP header (`e.quoted`:
bytes 0..3 per RFC 9293 §3.1). Demultiplexing requires the ICMP type and code,
the quoted TCP ports and sequence number, and matching outer and quoted IP families. -/
def icmpQuotedPair (e : IcmpError Message) : Option (Pair Address) :=
  if 2 ≤ e.control.bytes.length ∧ 8 ≤ e.quoted.length ∧
      e.ipv6 = decide (byteAt e.originalHeader 0 / 16 = 6) then
    let srcPort := UInt16.ofNat (be16At e.quoted 0)
    let dstPort := UInt16.ofNat (be16At e.quoted 2)
    let addrs? : Option (Address × Address) :=
      if e.ipv6 then
        if 40 ≤ e.originalHeader.length then
          match AddressesRoutes.decodeAddress true (((e.originalHeader.drop 8).take 16).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)),
                AddressesRoutes.decodeAddress true (((e.originalHeader.drop 24).take 16).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) with
          | some src, some dst => some (src, dst)
          | _, _ => none
        else none
      else
        if 20 ≤ e.originalHeader.length then
          match AddressesRoutes.decodeAddress false (((e.originalHeader.drop 12).take 4).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)),
                AddressesRoutes.decodeAddress false (((e.originalHeader.drop 16).take 4).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) with
          | some src, some dst => some (src, dst)
          | _, _ => none
        else none
    addrs?.map fun (src, dst) => ⟨⟨src, srcPort⟩, ⟨dst, dstPort⟩⟩
  else none

/-- Ending a connection on a hard ICMP error requires the actual preceding
error of that record, its complete quote, and an in-flight sequence. IPv4
Fragmentation Needed is handled as path feedback. The record goes back to
LISTEN (`passive`) when the connection was opened by a passive OPEN and
the user has not called CLOSE (RFC 9293 §3.10.4: in SYN-RECEIVED the FIN is
queued, so the user has let the connection go). Any other connection ends:
one opened actively or reopened from TIME-WAIT, and one the user closed. -/
def HardIcmpCloseOk (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (nm t : Nat) (passive : Bool) : Prop :=
  ∃ tag e c evs,
    (subLog nm pre).getLast? = some tag ∧ tag.ev = .entry (.icmp t e) ∧
    current (cs nm) (subLog nm pre).length = some (c, evs) ∧
    e.protocol = 6 ∧ icmpQuotedPair e = some c.pair ∧ e.hard = true ∧
    (e.ipv6 = true ∨ e.code ≠ 4) ∧ e.seqInFlight c.agreed (proj (entries evs)) = true ∧
    (openedPassively (entries evs) && !closeRequestedIn (proj (entries evs))) = passive ∧
    CloseOk c.agreed (proj (entries evs)) t (.hardIcmp passive)

/-- The host rules of one event after the events `pre`: a segment a record
received went there by `Lookup.Dispatch`, and if it went to a record in
LISTEN what the record did meets `ListenOk` (`ListenLogged`); an ICMP error
delivered to a record quotes a TCP packet whose 4-tuple matches a live TCB
held by that record (RFC 9293 §3.9.2.2 MUST-54); octets a record dropped or
reset went to the TCB of their pair; a segment processed in CLOSED went there
by `Dispatch`, with the reply `ClosedOk` allows; a segment a record in LISTEN
ignored or answered went there by `Dispatch`, with an outcome `ListenOk`
allows; a segment discarded at ingress is one `Dispatch` lets the host
discard; octets dropped before any record have the error (`Received`); a
refused passive OPEN gives the local address it awaits. -/
def EvOk (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (ev : HostEv Message) (dropSynFin : Bool := false)
    (cookies : Option Cookie.Keyed := none) : Prop :=
  match ev with
  | .conn nm x =>
    match x.ev, x.pair with
    | .entry (.received r _), some p =>
      ∃ w, Dispatch (held cs pre) (pairOf p r) r.arrival w ∧ Holds cs pre nm w ∧
        ∀ l, w = .listen l → ListenLogged (tsForNewAt cs pre nm) r dropSynFin
    | .entry (.icmp _ e), _ =>
      ∃ p, e.protocol = 6 ∧ icmpQuotedPair e = some p ∧ Holds cs pre nm (.tcb p) ∧
        (∀ q, x.pair = some q → q = p)
    | .entry (.wire (.closed t (.hardIcmp passive))), _ =>
      HardIcmpCloseOk cs pre nm t passive
    | .dropped .., some p | .reset .., some p => Holds cs pre nm (.tcb p)
    | _, _ => True
  | .closed _ a reply =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧ ReplyOk a reply ∧
      Dispatch (held cs pre) a.pair a.arrival (.closed (reply.map Prod.fst))
  | .listen _ nm a reply =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧ ReplyOk a reply ∧
      ∃ l, Dispatch (held cs pre) a.pair a.arrival (.listen l) ∧ Holds cs pre nm (.listen l) ∧
        ListenOk (tsForNewAt cs pre nm) a.arrival (outcome reply) dropSynFin
  | .ignored _ a =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧ Dispatch (held cs pre) a.pair a.arrival .ignored
  | .discarded _ src dst s e =>
    s.ip.localAddress = dst ∧
      ∃ net, network ⟨⟨dst, (parseHeader s.bytes).dstPort⟩, ⟨src, (parseHeader s.bytes).srcPort⟩⟩ =
        some net ∧ Received net s.bytes (.drop e)
  | .refused _ l la _ => la = l.address
  | .cookie t a reply =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧ ReplyOk a (some reply) ∧
      discardsIngress a.arrival = false ∧ a.pair ∉ (held cs pre).tcbs ∧
      (∀ l ∈ (held cs pre).listening, ¬ l.takes a.pair) ∧
      (∃ k ∈ kept cs pre, k.takes a.pair) ∧
      ∃ k net, cookies = some k ∧ network a.pair = some net ∧
        Cookie.SynAckOk k.tag net k.mmsR t a.seg reply.1
  | .cookieHeld t a =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧
      discardsIngress a.arrival = false ∧ a.pair ∉ (held cs pre).tcbs ∧
      (∀ l ∈ (held cs pre).listening, ¬ l.takes a.pair) ∧
      (∃ k ∈ kept cs pre, k.takes a.pair) ∧
      ∃ k net, cookies = some k ∧ network a.pair = some net ∧
        (Cookie.confirms k.tag net t a.seg).isSome

/-- A group destination permits the host to discard a decoded segment
before any record sees it. -/
theorem evOk_ignored_group (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (t : Nat) (a : Arriving) (localAddress : a.s.ip.localAddress = a.destination)
    (accepted : a.Accepted) (group : a.s.facts.broadcastDestination = true) :
    EvOk cs pre (.ignored t a) :=
  ⟨localAddress, accepted, dispatch_discard_group _ _ _ group⟩

/-- Per-incarnation host OPEN rules (RFC 9293 §3.9.1.1 MUST-41, MUST-42):
* MUST-41: a passive OPEN starts a new record with no earlier event.
* MUST-42: a `.portInUse` refusal at index `i` is justified by some record
  whose *current* incarnation at `log.take i` is live, bound to `l.port`
  (either listening on `l.port` or a live TCB on `l.port`), and not in
  `SYN-SENT` or `SYN-RECEIVED`. -/
def IncHostOpenOk (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) : Prop :=
  (∀ (i : Nat) (nm : Nat) (x : Tagged Message), log[i]? = some (HostEv.conn nm x) →
    (∃ (t : Nat) (la : Option AddressesRoutes.Address),
      x.ev = Ev.entry (Entry.user t (UserCall.openPassive la))) →
    ∀ j < i, ∀ (x' : Tagged Message), log[j]? ≠ some (HostEv.conn nm x')) ∧
  (∀ (i : Nat) (t : Nat) (l : Lookup.Awaits AddressesRoutes.Address)
      (la : Option AddressesRoutes.Address),
    log[i]? = some (HostEv.refused t l la OpenRefusal.portInUse) →
    let pre := log.take i
    ∃ nm ∈ names pre, ∃ c evs,
      current (cs nm) (subLog nm pre).length = some (c, evs) ∧
      ended (proj (entries evs)) = false ∧
      phase c.agreed (proj (entries evs)) ≠ .synSent ∧
      phase c.agreed (proj (entries evs)) ≠ .synReceived ∧
      ((phase c.agreed (proj (entries evs)) = .start ∧ listens evs = true ∧
          ∃ aw, awaitsAt nm pre = some aw ∧ aw.port = l.port) ∨
       (phase c.agreed (proj (entries evs)) ≠ .start ∧ c.pair.localSocket.port = l.port)))

/- RFC 793 §1.5, verbatim:

    A pair of sockets uniquely identifies each connection.
    That is, a socket may be simultaneously used in multiple
    connections.
-/

/- RFC 9293 §3.10.1, verbatim:

   SYN-SENT STATE

   SYN-RECEIVED STATE

   ESTABLISHED STATE

   FIN-WAIT-1 STATE

   FIN-WAIT-2 STATE

   CLOSE-WAIT STATE

   CLOSING STATE

   LAST-ACK STATE

   TIME-WAIT STATE

   *  Return "error: connection already exists".
-/

/-- A passive incarnation that ends toward LISTEN (`nextStart c.toConn =
.listen`: a reset or the timeout in SYN-RECEIVED, or a hard ICMP error) is
followed by the record's next incarnation, in LISTEN, whether or not another
record listens on its port. RFC 9293 §3.10.7.4: "return this connection to
LISTEN state and return".

RFC 793 §2.7 allows "several pending passive OPENs (recorded in TCBs) with
the same local socket". -/
def ToListenOk (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) : Prop :=
  ∀ nm ∈ names log, ∀ idx c,
    (cs nm)[idx]? = some c →
    ended c.proto = true →
    nextStart c.toConn = .listen →
    ∃ d, (cs nm)[idx + 1]? = some d ∧ d.start = .listen

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
  However, it MAY accept a new SYN from the remote TCP endpoint to
  reopen the connection directly from TIME-WAIT state (MAY-2), if it:

  (1)  assigns its initial sequence number for the new connection to be
       larger than the largest sequence number it used on the previous
       connection incarnation, and

  (2)  returns to TIME-WAIT state if the SYN turns out to be an old
       duplicate.
-/

/-- The hand-off from TIME-WAIT (RFC 9293 §3.6.1 MAY-2, RFC 6191 §2, RFC 1122
§4.2.2.13; `CloseCause.handOff`): a record in TIME-WAIT ends with `.handOff`
only to hand a <SYN> that may reopen its connection to a record in LISTEN.

* When it ends, a record in LISTEN awaits its pair.
* The host's next event is another record taking a <SYN> for that pair at
  the same time, which `Lookup.Dispatch` sends to LISTEN (the TCB has ended),
  and which may reopen the TIME-WAIT connection for a new incarnation with
  that record's Timestamps offer (`twSynMayReopen`).
* MAY-2 condition (1): the new connection's ISS is larger than the largest
  sequence number the TIME-WAIT connection used (`ReopenIsnOk`).

MAY-2 condition (2) is given up (`CloseOk`): the TIME-WAIT record has
ended, and the new connection returns to LISTEN if the SYN turns out to be
an old duplicate (§3.10.7.4). -/
def HandOffsOk (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) : Prop :=
  ∀ i nm x t, log[i]? = some (.conn nm x) → x.ev = .entry (.wire (.closed t .handOff)) →
    ∃ c evs, current (cs nm) (subLog nm (log.take i)).length = some (c, evs) ∧
      (∃ l ∈ (held cs (log.take i)).listening, l.takes c.pair) ∧
      (i + 1 < log.length →
        ∃ nm' y r m, nm' ≠ nm ∧ log[i + 1]? = some (.conn nm' y) ∧
          y.ev = .entry (.received r m) ∧ y.pair = some c.pair ∧ r.t = t ∧
          twSynMayReopen r.d.timestampOffer c.agreed (proj (entries evs)) r.seg = true ∧
          ∀ c', incAt (cs nm') (subLog nm' (log.take (i + 1))).length = some c' →
            ∀ iss, (sndState c'.agreed c'.proto).iss = some iss →
              ReopenIsnOk c.agreed (proj (entries evs)) iss)

/-- A record's connection starts from a cookie only this way (RFC 4987 §3.6):
three events of one record in a row at one time, for one pair: the rebuilt
<SYN>, the rebuilt <SYN,ACK>, and the <ACK> itself. Before them the pair has
no TCB and the record is in LISTEN awaiting it; the <ACK> confirms a cookie;
the rebuilt segments are the ones the <ACK> determines. The rebuilt <SYN>
arrives as the <ACK> did: the same arrival (IP's address verdicts, CE, the
return route) with the rebuilt segment, at the same local address. A rebuilt
event occurs nowhere else. -/
def CookieOpensOk (cookies : Option Cookie.Tag) (log : List (HostEv Message))
    (cs : Nat → List (Inc Message)) : Prop :=
  (∀ i nm x r m, log[i]? = some (.conn nm x) → x.ev = .rebuilt (.received r m) →
    ∃ p tag net s sm y my peerMss localMss l,
      cookies = some tag ∧ network p = some net ∧ x.pair = some p ∧
      log[i + 1]? = some (.conn nm ⟨some p, none, .rebuilt (.sent s sm)⟩) ∧
      log[i + 2]? = some (.conn nm ⟨some p, none, .entry (.received y my)⟩) ∧
      r.t = y.t ∧ s.t = y.t ∧
      Cookie.confirms tag net y.t y.seg = some peerMss ∧
      p ∉ (held cs (log.take i)).tcbs ∧
      Holds cs (log.take i) nm (.listen l) ∧ l.takes p ∧
      r.seg = Cookie.rebuiltSyn net y.seg peerMss ∧ r.d.action = .process ∧
      ListenOk false r.arrival .opens ∧
      s.seg = Cookie.rebuiltSynAck net y.seg localMss ∧
      r.arrival = { y.arrival with segment := r.seg } ∧ m = my) ∧
  (∀ i nm x e, log[i]? = some (.conn nm x) → x.ev = .rebuilt e →
    (∃ r m, e = .received r m) ∨
    (∃ s sm, e = .sent s sm ∧ 0 < i ∧
      ∃ x' r m, log[i - 1]? = some (.conn nm x') ∧ x'.ev = .rebuilt (.received r m)))

/-- The host rules of the log: every event's after the events before it,
per-incarnation MUST-41/MUST-42 OPEN rules (`IncHostOpenOk`), 4-tuple
uniqueness across distinct live connection records (RFC 793 §2.7; RFC 9293
§3.3.1, §3.10.1), including active OPEN collision checks using either `x.pair`
or the record's incarnation pair so `x.pair = none` cannot skip the check,
the return to LISTEN of a passive incarnation that ends toward it
(`ToListenOk`), host-wide non-decreasing timestamps, and the TIME-WAIT
hand-off (`HandOffsOk`). Several records may listen on one port and address. -/
def HostRules (log : List (HostEv Message)) (cs : Nat → List (Inc Message))
    (dropSynFin : Bool := false) (cookies : Option Cookie.Keyed := none) : Prop :=
  (∀ i e, log[i]? = some e → EvOk cs (log.take i) e dropSynFin cookies) ∧
  IncHostOpenOk log cs ∧
  (∀ i nm₁ nm₂ p, nm₁ ≠ nm₂ →
    p ∈ (recordAt cs (log.take i) nm₁).tcbs →
    p ∉ (recordAt cs (log.take i) nm₂).tcbs) ∧
  (∀ i nm x t l b r p, log[i]? = some (.conn nm x) →
    x.ev = .entry (.user t (.openActive l b r)) →
    (x.pair = some p ∨
      ∃ c, incAt (cs nm) (subLog nm (log.take i)).length = some c ∧ c.pair = p) →
    ∀ nm', nm' ≠ nm → p ∉ (recordAt cs (log.take i) nm').tcbs) ∧
  ToListenOk log cs ∧
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) log ∧
  HandOffsOk log cs ∧
  CookieOpensOk (cookies.map Cookie.Keyed.tag) log cs

theorem HostRules.handOffsOk {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {dropSynFin : Bool} {cookies : Option Cookie.Keyed}
    (rules : HostRules log cs dropSynFin cookies) : HandOffsOk log cs := by
  obtain ⟨_, _, _, _, _, _, handoffs, _⟩ := rules
  exact handoffs

theorem HostRules.cookieOpensOk {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {dropSynFin : Bool} {cookies : Option Cookie.Keyed}
    (rules : HostRules log cs dropSynFin cookies) :
    CookieOpensOk (cookies.map Cookie.Keyed.tag) log cs := by
  obtain ⟨_, _, _, _, _, _, _, opens⟩ := rules
  exact opens

/-- Without a cookie tag no cookie <SYN,ACK> is sent. -/
theorem evOk_cookie_none (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (t : Nat) (a : Arriving) (reply : Segment × Bytes) (dropSynFin : Bool) :
    ¬ EvOk cs pre (.cookie t a reply) dropSynFin none := by
  rintro ⟨-, -, -, -, -, -, -, k, net, none_eq, -⟩
  cases none_eq

/-- Without a cookie tag no <ACK> is held as a cookie confirmation. -/
theorem evOk_cookieHeld_none (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (t : Nat) (a : Arriving) (dropSynFin : Bool) :
    ¬ EvOk cs pre (.cookieHeld t a) dropSynFin none := by
  rintro ⟨-, -, -, -, -, -, k, net, none_eq, -⟩
  cases none_eq

/-- Without a cookie tag no record has a rebuilt entry. -/
theorem cookieOpensOk_none_iff (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) :
    CookieOpensOk none log cs ↔
      ∀ (i nm : Nat) (x : Tagged Message) (e : Entry Message),
        log[i]? = some (HostEv.conn nm x) → x.ev ≠ Ev.rebuilt e := by
  constructor
  · rintro ⟨opens, elsewhere⟩ i nm x e at_i rebuilt
    have received_none : ∀ (j : Nat) (y : Tagged Message) (r : Rx) (m : RecvMore),
        log[j]? = some (HostEv.conn nm y) → y.ev ≠ Ev.rebuilt (.received r m) := by
      intro j y r m at_j is_rebuilt
      obtain ⟨_, _, _, _, _, _, _, _, _, _, none_eq, _⟩ := opens j nm y r m at_j is_rebuilt
      cases none_eq
    rcases elsewhere i nm x e at_i rebuilt with ⟨r, m, rfl⟩ | ⟨s, sm, rfl, _, x', r, m, before, is_received⟩
    · exact received_none i x r m at_i rebuilt
    · exact received_none (i - 1) x' r m before is_received
  · intro none_rebuilt
    exact ⟨fun i nm x r m at_i rebuilt => absurd rebuilt (none_rebuilt i nm x _ at_i),
      fun i nm x e at_i rebuilt => absurd rebuilt (none_rebuilt i nm x e at_i)⟩

/-- The host's events `log` read with each record's events as the
connection logs `cs nm`, with host-supplied RFC 6191 Timestamps offer
observations (`hostStaleOffer`) tied to the exact first matching live listener
(`firstMatchingListener`, `tsForNewAt`) and host-supplied TIME-WAIT hand-off
observations (`hostHandedOff`) derived from completed `HandOffsOk` pairs. -/
def HostReads {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (log : List (HostEv Message)) (cs : Nat → List (Inc Message))
    (cookies : Option Cookie.Tag := none) : Prop :=
  (∀ nm ∈ names log, RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm)
    (hostStaleOffer log cs nm) (hostHandedOff log cs nm)) ∧
    HostRules log cs (cfgOf secret).dropListenSynFin
      (cookies.map fun tag => ⟨tag, (cfgOf secret).mmsR⟩)

/-- `rfc/tcp` as core reads an RFC spec, for a whole TCP host: the endpoint
rules of every record's connection logs, and the host rules between them.
`cookies` is the keyed tag of a host that answers SYNs with SYN cookies
(RFC 4987 §3.6); with `none` no cookie event and no rebuilt entry is
allowed. -/
def form {Secret : Type} (Message : Type) (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (cookies : Option Cookie.Tag := none) :
    Rfc (HostEv Message) (Below Message) Up Above Down where
  Allowed log := ∃ cs, HostReads cfgOf secret tolPpm cfg log cs cookies
  Finished log := ∃ cs, HostReads cfgOf secret tolPpm cfg log cs cookies ∧
    (∀ nm ∈ names log, ∀ c ∈ cs nm, AckDeadlinesOk c.agreed c.proto) ∧
    ∀ nm ∈ names log, IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c
      (hostStaleOffer log cs nm c) (hostHandedOff log cs nm c)) (cs nm)
  below := HostEv.below
  above := HostEv.above
  up := HostEv.up
  down := HostEv.down
  time := HostEv.time

/- RFC 9293 §3.9.2, verbatim:

  When received options are passed up to TCP from the IP layer, a TCP
  implementation MUST ignore options that it does not understand (MUST-
  50).
-/

/-- The IP options passed up on any incoming segment event of the host
(`.conn` `.received`/`.dropped`/`.reset`, `.closed`, `.listen`, `.ignored`,
or `.discarded`). -/
def HostEv.ipOptions? : HostEv Message → Option (List (Nat × Bytes))
  | .conn _ x => x.ev.ipOptions?
  | .closed _ a _ | .listen _ _ a _ | .ignored _ a => some a.s.ip.ipOptions
  | .cookie _ a _ | .cookieHeld _ a => some a.s.ip.ipOptions
  | .discarded _ _ _ s _ => some s.ip.ipOptions
  | .refused .. => none

/-- Replace the IP options on an incoming segment event of the host. -/
def HostEv.setIpOptions (opts : List (Nat × Bytes)) : HostEv Message → HostEv Message
  | .conn nm x => .conn nm { x with ev := x.ev.setIpOptions opts }
  | .closed t a r => .closed t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } r
  | .listen t nm a r => .listen t nm { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } r
  | .ignored t a => .ignored t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } }
  | .cookie t a r => .cookie t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } r
  | .cookieHeld t a =>
    .cookieHeld t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } }
  | .discarded t src dst s e => .discarded t src dst { s with ip := { s.ip with ipOptions := opts } } e
  | e => e

/-- MUST-50 safety hyperproperty on whole-host logs: changing, adding, or
removing IP options TCP does not understand on any incoming segment
(across `.conn`, `.closed`, `.listen`, `.ignored`, and `.discarded`) leaves
a host log the implementation can produce. -/
def HostIpOptionsIgnored (runs : List (HostEv Message) → Prop) : Prop :=
  ∀ log i ev old opts, runs log → log[i]? = some ev → ev.ipOptions? = some old →
    opts.filter ipOptionUnderstood = old.filter ipOptionUnderstood →
    runs (log.set i (ev.setIpOptions opts))

/-! ## Facts -/

section Facts

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- A finished log is an allowed one. -/
theorem form_finished_allowed {log : List (HostEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Finished log) :
    (form Message cfgOf secret tolPpm cfg).Allowed log := by
  obtain ⟨cs, r, -⟩ := h
  exact ⟨cs, r⟩

/-- The empty log is allowed: a host that has done nothing holds no record. -/
theorem form_allowed_nil {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies).Allowed [] :=
  ⟨fun _ => [], ⟨fun _ h => by simp [names] at h, ⟨fun _ _ h => by simp at h,
    ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩,
    fun _ _ _ _ _ h => by simp [recordAt, stateOf, current] at h,
    fun _ _ _ _ _ _ _ _ h => by simp at h,
    fun _ h => by simp [names] at h,
    List.Pairwise.nil,
    fun _ _ _ _ h => by simp at h,
    fun _ _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩⟩⟩

/-- The empty log is finished. -/
theorem form_finished_nil {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies).Finished [] := by
  obtain ⟨cs, h⟩ := (form_allowed_nil :
    (form Message cfgOf secret tolPpm cfg cookies).Allowed [])
  exact ⟨cs, h, fun _ hn => by simp [names] at hn, fun _ hn => by simp [names] at hn⟩

theorem foldl_own_length_eq (cs : List (Inc Message)) (init : Nat) :
    cs.foldl (fun acc x => acc + x.own.length) init =
      init + (cs.map fun x => x.own).flatten.length := by
  induction cs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.length_append]
    rw [ih]
    omega

theorem foldl_own_length_pos_of_ended {cs : List (Inc Message)} {idx : Nat} {c : Inc Message}
    (hfirst : ∃ c0 rest, cs = c0 :: rest ∧ c0.start = .fresh ∧ c0.carried = [])
    (hlink : Linked none (cs.map Inc.toConn))
    (hget : cs[idx]? = some c) (hend : ended c.proto = true) :
    1 ≤ (cs.take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 := by
  rw [foldl_own_length_eq, Nat.zero_add]
  by_contra h0
  have hz : ((cs.take (idx + 1)).map fun x => x.own).flatten.length = 0 := by omega
  have hall_nil : ∀ x ∈ cs.take (idx + 1), x.own = [] := by
    intro x hx
    have hflat : ((cs.take (idx + 1)).map fun y => y.own).flatten = [] :=
      List.eq_nil_of_length_eq_zero hz
    have hmem : x.own ∈ (cs.take (idx + 1)).map fun y => y.own := List.mem_map_of_mem hx
    by_contra hne
    obtain ⟨a, l, hxl⟩ := List.exists_cons_of_ne_nil hne
    have : a ∈ ((cs.take (idx + 1)).map fun y => y.own).flatten :=
      List.mem_flatten.mpr ⟨x.own, hmem, by rw [hxl]; exact List.mem_cons_self⟩
    rw [hflat] at this; cases this
  obtain ⟨c0, rest, rfl, -, hcar0⟩ := hfirst
  have hc0_own : c0.own = [] := hall_nil c0 (by simp)
  have hc0_proto : c0.proto = [] := by
    unfold Conn.proto Conn.log; rw [hcar0, hc0_own]; rfl
  cases idx with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; rw [hc0_proto] at hend; cases hend
  | succ j =>
    cases rest with
    | nil => simp at hget
    | cons d r =>
      have h1 := hlink.1.1
      rw [show c0.toConn.proto = c0.proto from rfl, hc0_proto] at h1
      cases h1

theorem ended_nil : ended ([] : List Event) = false := rfl

theorem incAt_of_mem : ∀ (cs : List (Inc Message)) (c : Inc Message), c ∈ cs → c.own ≠ [] →
    ∃ k, k < ((cs.map fun c => c.own).flatten).length ∧ incAt cs k = some c
  | [], _, h, _ => by cases h
  | d :: rest, c, h, hne => by
    rcases List.mem_cons.mp h with rfl | hr
    · have hpos := List.length_pos_of_ne_nil hne
      refine ⟨0, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.length_append]
        omega
      · simp [incAt, hpos]
    · obtain ⟨k, hk, hi⟩ := incAt_of_mem rest c hr hne
      refine ⟨d.own.length + k, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.length_append]
        omega
      · simp only [incAt]
        have hn : ¬ (d.own.length + k < d.own.length) := by omega
        simp only [hn, ↓reduceIte, Nat.add_sub_cancel_left]
        exact hi

theorem incAt_lt : ∀ (cs : List (Inc Message)) (k : Nat),
    k < ((cs.map fun c => c.own).flatten).length → ∃ c, incAt cs k = some c
  | [], _, h => by simp at h
  | d :: rest, k, h => by
    simp only [incAt]
    by_cases hk : k < d.own.length
    · exact ⟨d, by simp only [hk, ↓reduceIte]⟩
    · simp only [hk, ↓reduceIte]
      apply incAt_lt rest
      simp only [List.map_cons, List.flatten_cons, List.length_append] at h
      omega

theorem incAt_mem : ∀ (cs : List (Inc Message)) (k : Nat) (c : Inc Message),
    incAt cs k = some c → c ∈ cs
  | [], _, _, h => by simp [incAt] at h
  | d :: rest, k, c, h => by
    simp only [incAt] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (incAt_mem rest _ c h)

/-- Along linked logs, every log is for the first log's pair when every
log with events of its own is. -/
theorem pairs_eq (p : Pair Address) : ∀ (cs : List (Inc Message)) (c : Inc Message),
    PairsLinked (c :: cs) → c.pair = p → (∀ d ∈ cs, d.own ≠ [] → d.pair = p) →
      ∀ d ∈ c :: cs, d.pair = p
  | [], c, _, hc, _, d, hd => by
    rw [List.mem_singleton] at hd
    rw [hd]
    exact hc
  | e :: rest, c, hl, hc, hown, d, hd => by
    have hep : e.pair = p := by
      rcases hl.1 with h | ⟨-, hne⟩
      · rw [h, hc]
      · exact hown e List.mem_cons_self hne
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact hc
    · exact pairs_eq p rest e hl.2 hep
        (fun d hd hne => hown d (List.mem_cons_of_mem _ hd) hne) d hd'

theorem pairsLinked_of_eq (p : Pair Address) : ∀ (cs : List (Inc Message)),
    (∀ c ∈ cs, c.pair = p) → PairsLinked cs
  | [], _ => trivial
  | [_], _ => trivial
  | c :: d :: rest, h =>
    ⟨Or.inl (by rw [h d (by simp), h c (by simp)]),
      pairsLinked_of_eq p (d :: rest) (fun e he => h e (List.mem_cons_of_mem _ he))⟩

theorem reopens_of_inc {p : Pair Address} {net : Network} (hnet : network p = some net) :
    ∀ (cs : List (Inc Message)), (∀ c ∈ cs, c.pair = p) → IncReopens cfgOf secret tolPpm cs →
      Reopens cfgOf secret net tolPpm (cs.map Inc.toConn)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | b :: c :: rest, hp, h =>
    ⟨fun hs => h.1 hs net (by rw [hp b (by simp)]; exact hnet),
      reopens_of_inc hnet (c :: rest) (fun d hd => hp d (List.mem_cons_of_mem _ hd)) h.2⟩

theorem incReopens_of {p : Pair Address} {net : Network} (hnet : network p = some net) :
    ∀ (cs : List (Inc Message)), (∀ c ∈ cs, c.pair = p) →
      Reopens cfgOf secret net tolPpm (cs.map Inc.toConn) → IncReopens cfgOf secret tolPpm cs
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | b :: c :: rest, hp, h =>
    ⟨fun hs n hn => by
      rw [hp b (by simp), hnet] at hn
      cases hn
      exact h.1 hs,
      incReopens_of hnet (c :: rest) (fun d hd => hp d (List.mem_cons_of_mem _ hd)) h.2⟩

theorem own_flatten (cs : List (Inc Message)) :
    ((cs.map Inc.toConn).map Conn.own).flatten = (cs.map fun c => c.own).flatten := by
  rw [List.map_map]
  rfl

/-- A record's reading, with one pair `p` named by all its events, gives
the connection form's reading over `p`'s IP layer, with the same logs: all
its logs are for `p`, and its events fit `p`. -/
theorem reads_of_recReads {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {p : Pair Address} {net : Network} (hnet : network p = some net) (hne : tl ≠ [])
    (hp : ∀ x ∈ tl, x.pair = some p) (h : RecReads cfgOf secret tolPpm cfg tl cs) :
    (∀ c ∈ cs, c.pair = p) ∧
      Reads cfgOf secret net tolPpm cfg (tl.map Tagged.ev) (cs.map Inc.toConn) ∧
      ∀ x ∈ tl, Fits p x := by
  obtain ⟨⟨c, rest, rfl, fresh, carried⟩, linked, pl, reopens, hlast, hlog, htime, tags, oks⟩ := h
  have hlen : tl.length = (((c :: rest).map fun c => c.own).flatten).length := by
    rw [← hlog, List.length_map]
  have hown : ∀ d ∈ c :: rest, d.own ≠ [] → d.pair = p := by
    intro d hd hne'
    obtain ⟨k, hk, hi⟩ := incAt_of_mem _ d hd hne'
    have hk' : k < tl.length := by rw [hlen]; exact hk
    have hx : tl[k]? = some tl[k] := List.getElem?_eq_getElem hk'
    obtain ⟨d', hd', tok⟩ := tags k tl[k] hx
    rw [hi] at hd'
    cases hd'
    exact (tok.1 p (hp tl[k] (List.getElem_mem hk'))).symm
  have hc : c.pair = p := by
    by_cases hcn : c.own = []
    · exfalso
      cases rest with
      | nil =>
        have h0 : tl = [] := by simpa [hcn] using hlog
        exact hne h0
      | cons d rest =>
        have hend := linked.1.1
        simp only [Conn.proto, Conn.log, carried, hcn, List.append_nil] at hend
        have h0 : proj (entries ([] : List (Ev Message))) = [] := rfl
        rw [h0, ended_nil] at hend
        cases hend
    · exact hown c List.mem_cons_self hcn
  have hall := pairs_eq p rest c pl hc (fun d hd hne' => hown d (List.mem_cons_of_mem _ hd) hne')
  have hnetOf : ∀ d ∈ c :: rest, ∀ n, network d.pair = some n → n = net := by
    intro d hd n hn
    rw [hall d hd, hnet] at hn
    exact (Option.some.inj hn).symm
  refine ⟨hall, ⟨⟨c.toConn, rest.map Inc.toConn, rfl, fresh, carried⟩, linked,
    reopens_of_inc hnet _ hall reopens, ?_, ?_, htime, ?_, ?_⟩, ?_⟩
  · intro d hd hend
    rw [List.getLast?_map] at hd
    cases hl : (c :: rest).getLast? with
    | none => rw [hl] at hd; cases hd
    | some c0 =>
      rw [hl] at hd
      obtain rfl := Option.some.inj hd
      exact hlast c0 hl hend
  · rw [hlog, own_flatten]
  · intro e he
    rw [hlog] at he
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    obtain ⟨n, hn, hok, -⟩ := oks d hd
    rw [← hnetOf d hd n hn]
    exact hok e hel
  · intro c' hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨n, hn, -, htr⟩ := oks d hd
    rw [← hnetOf d hd n hn]
    exact htr
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨d, hd, tok⟩ := tags k tl[k] (List.getElem?_eq_getElem hk)
    rw [← hall d (incAt_mem _ k d hd)]
    exact tok.2.2

/-- Conversely, connection logs all for `p` that the connection form reads
over `p`'s IP layer are a record's reading, when its events name `p` and
fit it. -/
theorem recReads_of_reads {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {p : Pair Address} {net : Network} (hnet : network p = some net)
    (hp : ∀ x ∈ tl, x.pair = some p) (hall : ∀ c ∈ cs, c.pair = p)
    (h : Reads cfgOf secret net tolPpm cfg (tl.map Tagged.ev) (cs.map Inc.toConn))
    (fits : ∀ x ∈ tl, Fits p x) : RecReads cfgOf secret tolPpm cfg tl cs := by
  obtain ⟨⟨c, rest, hcs, fresh, carried⟩, linked, reopens, hlast, hlog, htime, okLog, traces⟩ := h
  rw [own_flatten] at hlog
  have first : ∃ c rest, cs = c :: rest ∧ c.start = .fresh ∧ c.carried = [] := by
    cases cs with
    | nil => simp at hcs
    | cons c' rest' =>
      simp only [List.map_cons, List.cons.injEq] at hcs
      obtain ⟨rfl, -⟩ := hcs
      exact ⟨c', rest', rfl, fresh, carried⟩
  refine ⟨first, linked, pairsLinked_of_eq p cs hall, incReopens_of hnet cs hall reopens, ?_, hlog,
    htime, ?_, ?_⟩
  · intro d hd hend
    exact hlast d.toConn (by rw [List.getLast?_map, hd]; rfl) hend
  · intro k x hx
    have hxm : x ∈ tl := List.mem_of_getElem? hx
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hx
    have hk' : k < ((cs.map fun c => c.own).flatten).length := by
      rw [← hlog, List.length_map]
      exact hk
    obtain ⟨d, hd⟩ := incAt_lt cs k hk'
    refine ⟨d, hd, ?_⟩
    rw [hall d (incAt_mem cs k d hd)]
    exact ⟨fun q hq => by rw [hp x hxm] at hq; exact (Option.some.inj hq).symm,
      fun _ => hp x hxm, fits x hxm⟩
  · intro d hd
    refine ⟨net, by rw [hall d hd]; exact hnet, fun e he => okLog e ?_,
      traces d.toConn (List.mem_map_of_mem hd)⟩
    rw [hlog]
    exact List.mem_flatten.mpr ⟨d.own, List.mem_map_of_mem hd, he⟩

/-- A record's events read as connection logs for one pair `p`: the
connection logs for `p` the connection form reads over `p`'s IP layer. -/
def incsOf (p : Pair Address) (cs : List (Conn Message)) : List (Inc Message) :=
  cs.map fun c => ⟨c, p⟩

theorem incsOf_toConn (p : Pair Address) (cs : List (Conn Message)) :
    (incsOf p cs).map Inc.toConn = cs := by
  unfold incsOf
  rw [List.map_map]
  exact List.map_id cs

theorem incsOf_pair (p : Pair Address) (cs : List (Conn Message)) :
    ∀ c ∈ incsOf p cs, c.pair = p := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
  rfl

/-- A record whose events all name one pair `p` is read as the connection
form reads its events over `p`'s IP layer, both ways: nothing of the
endpoint rules is left out or added, and the record adds only that its
events fit `p`. -/
theorem record_iff_form {tl : List (Tagged Message)} {p : Pair Address} {net : Network}
    (hnet : network p = some net) (hne : tl ≠ []) (hp : ∀ x ∈ tl, x.pair = some p) :
    (∃ cs, RecReads cfgOf secret tolPpm cfg tl cs) ↔
      (TcpProtoSpec.form Message cfgOf secret net tolPpm cfg).Allowed (tl.map Tagged.ev) ∧
        ∀ x ∈ tl, Fits p x := by
  constructor
  · rintro ⟨cs, h⟩
    obtain ⟨-, r, f⟩ := reads_of_recReads hnet hne hp h
    exact ⟨⟨_, r⟩, f⟩
  · rintro ⟨⟨cs, r⟩, f⟩
    refine ⟨incsOf p cs, recReads_of_reads hnet hp (incsOf_pair p cs) ?_ f⟩
    rw [incsOf_toConn]
    exact r

theorem incLive_iff {p : Pair Address} {net : Network} (hnet : network p = some net) :
    ∀ (cs : List (Inc Message)), (∀ c ∈ cs, c.pair = p) →
      (IncLive (Inc.Finished cfgOf secret tolPpm cfg) cs ↔
        AllLive (fun c => EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log)
          c.start.isReopened (cookie := c.own.any Ev.isRebuilt))
          (cs.map Inc.toConn))
  | [], _ => Iff.rfl
  | c :: rest, hp => by
    have hc : Inc.Finished cfgOf secret tolPpm cfg c ↔
        EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log)
          c.start.isReopened (cookie := c.own.any Ev.isRebuilt) := by
      constructor
      · rintro ⟨n, hn, h⟩
        rw [hp c List.mem_cons_self, hnet] at hn
        cases hn
        exact h
      · intro h
        exact ⟨net, by rw [hp c List.mem_cons_self]; exact hnet, h⟩
    have ih := incLive_iff hnet rest (fun d hd => hp d (List.mem_cons_of_mem _ hd))
    simp only [IncLive, List.map_cons, AllLive, hc, ih]

/-- The same for finished logs. -/
theorem record_finished_iff {tl : List (Tagged Message)} {p : Pair Address} {net : Network}
    (hnet : network p = some net) (hne : tl ≠ []) (hp : ∀ x ∈ tl, x.pair = some p) :
    (∃ cs, RecReads cfgOf secret tolPpm cfg tl cs ∧
        (∀ c ∈ cs, AckDeadlinesOk c.agreed c.proto) ∧
        IncLive (Inc.Finished cfgOf secret tolPpm cfg) cs) ↔
      (TcpProtoSpec.form Message cfgOf secret net tolPpm cfg).Finished (tl.map Tagged.ev) ∧
        ∀ x ∈ tl, Fits p x := by
  constructor
  · rintro ⟨cs, h, hack, live⟩
    obtain ⟨hall, r, f⟩ := reads_of_recReads hnet hne hp h
    refine ⟨⟨_, r, ?_, (incLive_iff hnet cs hall).mp live⟩, f⟩
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hack d hd
  · rintro ⟨⟨cs, r, hack, live⟩, f⟩
    refine ⟨incsOf p cs, recReads_of_reads hnet hp (incsOf_pair p cs) ?_ f, ?_, ?_⟩
    · rw [incsOf_toConn]
      exact r
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact hack d hd
    · rw [incLive_iff hnet _ (incsOf_pair p cs), incsOf_toConn]
      exact live

/-! ## A host of one record -/

theorem names_conn (nm : Nat) : ∀ tl : List (Tagged Message),
    names (tl.map (HostEv.conn nm)) = tl.map fun _ => nm
  | [] => rfl
  | _ :: rest => by simp [names, names_conn nm rest]

theorem subLog_conn (nm : Nat) : ∀ tl : List (Tagged Message),
    subLog nm (tl.map (HostEv.conn nm)) = tl
  | [] => rfl
  | x :: rest => by simp [subLog, subLog_conn nm rest]

theorem mem_names_conn {nm n : Nat} {tl : List (Tagged Message)} (hne : tl ≠ []) :
    n ∈ names (tl.map (HostEv.conn nm)) ↔ n = nm := by
  rw [names_conn]
  constructor
  · intro h
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
    rfl
  · rintro rfl
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil tl hne
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-! ## Nothing of the endpoint rules is lost -/

theorem subLog_ne_nil {nm : Nat} : ∀ (log : List (HostEv Message)), nm ∈ names log →
    subLog nm log ≠ []
  | [], h => by simp [names] at h
  | .conn n x :: rest, h => by
    simp only [subLog]
    by_cases hn : n = nm
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hr : nm ∈ names rest := by
        simp only [names] at h
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hn
        · exact h
      exact subLog_ne_nil rest hr
  | .closed .. :: rest, h | .listen .. :: rest, h | .ignored .. :: rest, h
  | .discarded .. :: rest, h | .refused .. :: rest, h
  | .cookie .. :: rest, h | .cookieHeld .. :: rest, h => by
    simp only [names] at h
    simp only [subLog]
    exact subLog_ne_nil rest h

theorem pickMin_mem : ∀ (xs : List Nat) (m : Nat),
    pickMin xs = some m → m ∈ xs
  | [], _, h => by simp [pickMin] at h
  | x :: rest, m, h => by
    simp only [pickMin] at h
    cases hb : pickMin rest with
    | none =>
      rw [hb] at h; cases h; exact List.mem_cons_self
    | some best =>
      rw [hb] at h; simp only [Option.some.injEq] at h
      subst h
      by_cases hle : x ≤ best
      · simp [hle]
      · have hmin : min x best = best := Nat.min_eq_right (Nat.le_of_not_ge hle)
        rw [hmin]
        exact List.mem_cons_of_mem _ (pickMin_mem rest best hb)

theorem pickMin_le : ∀ (xs : List Nat) (m : Nat),
    pickMin xs = some m → ∀ y ∈ xs, m ≤ y
  | [], _, h, _, hy => by cases hy
  | x :: rest, m, h, y, hy => by
    simp only [pickMin] at h
    cases hb : pickMin rest with
    | none =>
      rw [hb] at h; simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact Nat.le_refl _
      · have : rest = [] := by
          cases rest with
          | nil => rfl
          | cons a b =>
            simp only [pickMin] at hb
            split at hb <;> simp at hb
        subst this; cases hyr
    | some best =>
      rw [hb] at h; simp only [Option.some.injEq] at h
      have hbest : ∀ z ∈ rest, best ≤ z := pickMin_le rest best hb
      subst h
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (hbest y hyr)

theorem pickMin_eq_some {xs : List Nat} {nm₀ : Nat}
    (hmem : nm₀ ∈ xs) (hle : ∀ nm ∈ xs, nm₀ ≤ nm) :
    pickMin xs = some nm₀ := by
  have hne : xs ≠ [] := by intro h; subst h; cases hmem
  have hex : ∃ m, pickMin xs = some m := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a rest =>
      simp only [pickMin]
      cases pickMin rest <;> simp
  obtain ⟨m, hm⟩ := hex
  have h1 : m ≤ nm₀ := pickMin_le xs m hm nm₀ hmem
  have h2 : nm₀ ≤ m := hle m (pickMin_mem xs m hm)
  rw [hm, Nat.le_antisymm h1 h2]

theorem recReads_congr_staleOffer {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)}
    {h₀ : Inc Message → Bool}
    (hagree : ∀ c ∈ cs, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true → s₁ c i = s₂ c i)
    (h : RecReads cfgOf secret tolPpm cfg tl cs s₁ h₀) :
    RecReads cfgOf secret tolPpm cfg tl cs s₂ h₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, oks⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
  obtain ⟨net, hnet, hev, htr⟩ := oks c hc
  exact ⟨net, hnet, hev, htr.congr_staleOffer (hagree c hc)⟩

theorem recReads_replace_handedOff {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)}
    {h₁ h₂ : Inc Message → Bool}
    (hagree : ∀ c ∈ cs, h₂ c = false → h₁ c = false)
    (h : RecReads cfgOf secret tolPpm cfg tl cs s h₁) :
    RecReads cfgOf secret tolPpm cfg tl cs s h₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, oks⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
  obtain ⟨net, hnet, hev, htr⟩ := oks c hc
  exact ⟨net, hnet, hev, htr.replace_isnClockDrivenOk (fun hf => htr.isnClockDrivenOk (hagree c hc hf))⟩

theorem recReads_iff_of_all_none {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (hnone : ∀ c ∈ cs, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true → ∀ o ∈ s c i, o = none) :
    RecReads cfgOf secret tolPpm cfg tl cs s h₀ ↔
      RecReads cfgOf secret tolPpm cfg tl cs (handedOff := h₀) := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, oks⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
    obtain ⟨net, hnet, hev, htr⟩ := oks c hc
    exact ⟨net, hnet, hev, (EndpointTraceUntimed.iff_of_all_none (hnone c hc)).mp htr⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, oks⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
    obtain ⟨net, hnet, hev, htr⟩ := oks c hc
    exact ⟨net, hnet, hev, (EndpointTraceUntimed.iff_of_all_none (hnone c hc)).mpr htr⟩

theorem incLive_congr_staleOffer {s₁ s₂ : Inc Message → Nat → List (Option Bool)}
    {h₀ : Inc Message → Bool}
    (cs : List (Inc Message))
    (hagree : ∀ c ∈ cs, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true → s₁ c i = s₂ c i) :
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s₁ c) (h₀ c)) cs →
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s₂ c) (h₀ c)) cs := by
  induction cs with
  | nil => intro h; exact h
  | cons c rest ih =>
    intro ⟨hc, hrest⟩
    refine ⟨fun hns => ?_, ih (fun d hd => hagree d (List.mem_cons_of_mem _ hd)) hrest⟩
    obtain ⟨net, hnet, hfin⟩ := hc hns
    refine ⟨net, hnet, ?_⟩
    have hut := (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
      c.agreed (entries c.log) c.start.isReopened (s₁ c) (h₀ c) (c.own.any Ev.isRebuilt)).mp hfin.1
    exact ⟨(endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
      c.agreed (entries c.log) c.start.isReopened (s₂ c) (h₀ c) (c.own.any Ev.isRebuilt)).mpr
      ⟨hut.1.congr_staleOffer (hagree c List.mem_cons_self), hut.2⟩, hfin.2⟩

theorem incLive_replace_handedOff {s : Inc Message → Nat → List (Option Bool)}
    {h₁ h₂ : Inc Message → Bool}
    (cs : List (Inc Message))
    (hagree : ∀ c ∈ cs, h₂ c = false → h₁ c = false) :
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s c) (h₁ c)) cs →
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s c) (h₂ c)) cs := by
  induction cs with
  | nil => intro h; exact h
  | cons c rest ih =>
    intro ⟨hc, hrest⟩
    refine ⟨fun hns => ?_, ih (fun d hd => hagree d (List.mem_cons_of_mem _ hd)) hrest⟩
    obtain ⟨net, hnet, hfin⟩ := hc hns
    refine ⟨net, hnet, ?_⟩
    have hut := (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
      c.agreed (entries c.log) c.start.isReopened (s c) (h₁ c) (c.own.any Ev.isRebuilt)).mp hfin.1
    exact ⟨(endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
      c.agreed (entries c.log) c.start.isReopened (s c) (h₂ c) (c.own.any Ev.isRebuilt)).mpr
      ⟨hut.1.replace_isnClockDrivenOk (fun hf => hut.1.isnClockDrivenOk (hagree c List.mem_cons_self hf)),
       hut.2⟩, hfin.2⟩

theorem incLive_iff_of_all_none {s : Inc Message → Nat → List (Option Bool)}
    {h₀ : Inc Message → Bool}
    (cs : List (Inc Message))
    (hnone : ∀ c ∈ cs, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true → ∀ o ∈ s c i, o = none) :
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s c) (h₀ c)) cs ↔
      IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (handedOff := h₀ c)) cs := by
  induction cs with
  | nil => exact Iff.rfl
  | cons c rest ih =>
    have hc : Inc.Finished cfgOf secret tolPpm cfg c (s c) (h₀ c) ↔
        Inc.Finished cfgOf secret tolPpm cfg c (handedOff := h₀ c) := by
      unfold Inc.Finished
      constructor
      · intro ⟨net, hnet, hfin⟩
        refine ⟨net, hnet, ?_⟩
        have hut := (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
          c.agreed (entries c.log) c.start.isReopened (s c) (h₀ c) (c.own.any Ev.isRebuilt)).mp hfin.1
        exact ⟨(endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
          c.agreed (entries c.log) c.start.isReopened (handedOff := h₀ c)
          (cookie := c.own.any Ev.isRebuilt)).mpr
          ⟨(EndpointTraceUntimed.iff_of_all_none (hnone c List.mem_cons_self)).mp hut.1,
           hut.2⟩, hfin.2⟩
      · intro ⟨net, hnet, hfin⟩
        refine ⟨net, hnet, ?_⟩
        have hut := (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
          c.agreed (entries c.log) c.start.isReopened (handedOff := h₀ c)
          (cookie := c.own.any Ev.isRebuilt)).mp hfin.1
        exact ⟨(endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
          c.agreed (entries c.log) c.start.isReopened (s c) (h₀ c) (c.own.any Ev.isRebuilt)).mpr
          ⟨(EndpointTraceUntimed.iff_of_all_none (hnone c List.mem_cons_self)).mpr hut.1,
           hut.2⟩, hfin.2⟩
    have ihr := ih (fun d hd => hnone d (List.mem_cons_of_mem _ hd))
    simp only [IncLive, hc, ihr]

private theorem receiveArrival_none_isSome_isSyn {a : Agreed} {p : List Event} {r : Rx}
    {st : ReceiveState} (h : receiveArrival a p none r = some st) :
    r.taken = true := by
  unfold receiveArrival at h
  cases ht : r.taken
  · simp [ht] at h
  · rfl

private theorem rxs_append' (p q : List Event) : rxs (p ++ q) = rxs p ++ rxs q := by
  simp [rxs, List.filterMap_append]

private theorem find?_append_isSome' {α : Type} (f : α → Bool) :
    ∀ (p q : List α), (p.find? f).isSome = true → ((p ++ q).find? f).isSome = true
  | [], _, h => by simp at h
  | x :: rest, q, h => by
    simp only [List.cons_append, List.find?] at h ⊢
    cases hx : f x
    · simp only [hx] at h ⊢
      exact find?_append_isSome' f rest q h
    · rfl

private theorem peerSyn_isSome_mono' (p q : List Event)
    (hp : (peerSyn p).isSome = true) : (peerSyn (p ++ q)).isSome = true := by
  unfold peerSyn at hp ⊢
  rw [rxs_append']
  exact find?_append_isSome' _ (rxs p) (rxs q) hp

private theorem withPrefixAux_append_snoc' (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x rest ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

private theorem withPrefix_snoc' (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  unfold withPrefix
  simpa using withPrefixAux_append_snoc' [] xs e

private theorem mem_withPrefix_of_getElem?' (xs : List Event) {k : Nat} {e : Event}
    (hk : xs[k]? = some e) : (xs.take k, e) ∈ withPrefix xs := by
  have hsplit : xs = xs.take (k + 1) ++ xs.drop (k + 1) :=
    (List.take_append_drop (k + 1) xs).symm
  have hwp : ∀ (acc a b : List Event), withPrefixAux acc (a ++ b) =
      withPrefixAux acc a ++ withPrefixAux (acc ++ a) b := by
    intro acc a b
    induction a generalizing acc with
    | nil => simp [withPrefixAux]
    | cons x r ih => simp [withPrefixAux, ih, List.append_assoc]
  unfold withPrefix
  have h1 : withPrefixAux [] xs = withPrefixAux [] (xs.take (k + 1) ++ xs.drop (k + 1)) := by
    rw [← hsplit]
  rw [h1, hwp [] (xs.take (k + 1)) (xs.drop (k + 1)),
    show xs.take (k + 1) = xs.take k ++ [e] by rw [List.take_add_one, hk, Option.toList_some],
    withPrefixAux_append_snoc']
  simp

private theorem syn_of_actionOk_process_start_or_synSent {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Rx} (hp : phase a p = .start ∨ phase a p = .synSent)
    (hok : ActionOk cfg a p x) (hproc : x.d.action = .process) : x.seg.isSyn = true := by
  unfold ActionOk at hok
  rcases hp with hph | hph <;> rw [hph] at hok <;> dsimp only at hok
  all_goals
    try simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
    split_ifs at hok <;> first
      | exact ‹x.seg.header.flags.syn = true›
      | rw [hok] at hproc; contradiction

private theorem find?_append_singleton_isSome' {α : Type} (f : α → Bool) (y : α)
    (hy : f y = true) : ∀ xs : List α, ((xs ++ [y]).find? f).isSome = true
  | [] => by simp [hy]
  | a :: rest => by
    simp only [List.cons_append, List.find?]
    cases f a
    · exact find?_append_singleton_isSome' f y hy rest
    · rfl

private theorem phase_ne_start_of_timeWait_valid {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event} {q : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (p ++ q))
    (htw : timeWait a p = true) : phase a p ≠ .start := by
  unfold timeWait at htw
  simp only [Bool.and_eq_true] at htw
  obtain ⟨⟨-, -⟩, hpf⟩ := htw
  unfold peerFinSeq at hpf
  have hrs : (receiveState a p).isSome = true := by
    cases hr : receiveState a p with
    | none => rw [hr] at hpf; cases hpf
    | some _ => rfl
  have hpeer : (peerSyn p).isSome = true := by
    suffices hstep : ∀ (n : Nat), n ≤ p.length →
        (receiveState a (p.take n)).isSome = true → (peerSyn (p.take n)).isSome = true by
      simpa using hstep p.length (Nat.le_refl _) (by simpa using hrs)
    intro n
    induction n with
    | zero =>
      intro _ hz; simp [receiveState, withPrefix, withPrefixAux] at hz
    | succ k ih =>
      intro hle hsk
      have hklt : k < p.length := Nat.lt_of_succ_le hle
      have htake : p.take (k + 1) = p.take k ++ [p[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt]; rfl
      rw [htake] at hsk ⊢
      by_cases hprev : (receiveState a (p.take k)).isSome = true
      · exact peerSyn_isSome_mono' (p.take k) [p[k]] (ih (Nat.le_of_lt hklt) hprev)
      · have hnone : receiveState a (p.take k) = none := by
          cases h0 : receiveState a (p.take k) with
          | none => rfl
          | some _ => simp [h0] at hprev
        have hfold : receiveState a (p.take k ++ [p[k]]) =
            receiveStep a (receiveState a (p.take k)) (p.take k, p[k]) := by
          unfold receiveState
          rw [withPrefix_snoc', List.foldl_append]
          rfl
        rw [hfold, hnone] at hsk
        cases hev : p[k] with
        | received r =>
          rw [hev] at hsk
          simp only [receiveStep, Option.isSome_map] at hsk
          cases ha : receiveArrival a (p.take k) none r with
          | none => rw [ha] at hsk; cases hsk
          | some _ =>
            have htaken := receiveArrival_none_isSome_isSyn ha
            have hproc : r.d.action = .process := by
              simp only [Rx.taken, Bool.and_eq_true, beq_iff_eq] at htaken
              exact htaken.2
            have hmem : (p.take k, Event.received r) ∈ withPrefix (p ++ q) := by
              have hget : (p ++ q)[k]? = some (.received r) := by
                rw [List.getElem?_append_left hklt, List.getElem?_eq_getElem hklt, hev]
              have := mem_withPrefix_of_getElem?' (p ++ q) hget
              rwa [List.take_append_of_le_length (Nat.le_of_lt hklt)] at this
            have hevOk := hv.event_ok hmem
            have hact := hevOk.received_action
            cases hd : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) with
            | true => simp only [hd, ↓reduceIte] at hact; rw [hact] at hproc; cases hproc
            | false =>
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hact
              by_cases hpk : (peerSyn (p.take k)).isSome = true
              · exact peerSyn_isSome_mono' (p.take k) [Event.received r] hpk
              · have hph_st : phase a (p.take k) = .start ∨ phase a (p.take k) = .synSent := by
                  have hpn : (peerSyn (p.take k)).isSome = false := Bool.eq_false_iff.mpr hpk
                  unfold phase; simp only [established, hpn, Bool.false_and,
                    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  split <;> simp
                have hsyn := syn_of_actionOk_process_start_or_synSent hph_st hact hproc
                unfold peerSyn
                rw [show rxs (p.take k ++ [Event.received r]) = rxs (p.take k) ++ [r] by
                  simp [rxs, List.filterMap_append, Event.rx?]]
                exact find?_append_singleton_isSome' _ r (by simp [hsyn, hproc]) (rxs (p.take k))
        | sent _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | cwndReduced _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | pathMtuReduced _ _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | pathMtuConfirmed _ _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | pathProbeRequested _ _ _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | closeRequested _ => rw [hev] at hsk; simp [receiveStep] at hsk
        | closed _ _ => rw [hev] at hsk; simp [receiveStep] at hsk
  unfold phase
  simp only [hpeer]
  split <;> exact Phase.noConfusion

private theorem evIdxOfEntry_spec : ∀ (evs : List (Ev Message)) (k n : Nat),
    evIdxOfEntry evs k = some n →
    n < evs.length ∧ entries (evs.take n) = (entries evs).take k
  | [], _, _, h => by simp [evIdxOfEntry] at h
  | .entry _ :: _, 0, n, h => by
    simp only [evIdxOfEntry, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_lt_succ _, rfl⟩
  | .entry e :: rest, k + 1, n, h => by
    simp only [evIdxOfEntry, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨hlt, htake⟩ := evIdxOfEntry_spec rest k m hm
    exact ⟨Nat.succ_lt_succ hlt, by simp [entries, htake]⟩
  | .rebuilt _ :: _, 0, n, h => by
    simp only [evIdxOfEntry, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_lt_succ _, rfl⟩
  | .rebuilt e :: rest, k + 1, n, h => by
    simp only [evIdxOfEntry, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨hlt, htake⟩ := evIdxOfEntry_spec rest k m hm
    exact ⟨Nat.succ_lt_succ hlt, by simp [entries, htake]⟩
  | .dropped _ _ _ :: rest, k, n, h => by
    simp only [evIdxOfEntry, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨hlt, htake⟩ := evIdxOfEntry_spec rest k m hm
    exact ⟨Nat.succ_lt_succ hlt, by simp [entries, htake]⟩
  | .reset _ _ _ :: _, 0, n, h => by simp [evIdxOfEntry] at h
  | .reset t s e :: rest, k + 1, n, h => by
    simp only [evIdxOfEntry, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨hlt, htake⟩ := evIdxOfEntry_spec rest k m hm
    exact ⟨Nat.succ_lt_succ hlt, by simp [entries, htake]⟩

private theorem hostIdxOfSub_conn (nm : Nat) :
    ∀ (tl : List (Tagged Message)) (k n : Nat),
      hostIdxOfSub nm (tl.map (HostEv.conn nm)) k = some n → n = k ∧ n < tl.length
  | [], _, _, h => by simp [hostIdxOfSub] at h
  | _ :: rest, 0, n, h => by
    simp only [List.map_cons, hostIdxOfSub, ↓reduceIte, Option.some.injEq] at h
    exact ⟨h.symm, by simp [← h]⟩
  | _ :: rest, k + 1, n, h => by
    simp only [List.map_cons, hostIdxOfSub, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    obtain ⟨rfl, hlt⟩ := hostIdxOfSub_conn nm rest k m hm
    exact ⟨rfl, Nat.succ_lt_succ hlt⟩

private theorem incPriorLens_go_split : ∀ (cs : List (Inc Message)) (acc : Nat)
    (c : Inc Message) (p : Nat),
    p ∈ incPriorLens.go c acc cs →
    ∃ before after, cs = before ++ c :: after ∧
      p = before.foldl (fun a d => a + d.own.length) acc
  | [], _, _, _, h => by simp [incPriorLens.go] at h
  | d :: rest, acc, c, p, h => by
    simp only [incPriorLens.go] at h
    split at h
    · rename_i heq
      rcases List.mem_cons.mp h with rfl | hr
      · cases heq; exact ⟨[], rest, rfl, rfl⟩
      · obtain ⟨b, a, hsp, hp_eq⟩ := incPriorLens_go_split rest (acc + d.own.length) c p hr
        exact ⟨d :: b, a, by rw [hsp]; rfl, by rw [List.foldl_cons]; exact hp_eq⟩
    · obtain ⟨b, a, hsp, hp_eq⟩ := incPriorLens_go_split rest (acc + d.own.length) c p h
      exact ⟨d :: b, a, by rw [hsp]; rfl, by rw [List.foldl_cons]; exact hp_eq⟩

private theorem current_append_add : ∀ (before after : List (Inc Message)) (c : Inc Message)
    (k : Nat), k < c.own.length →
    current (before ++ c :: after) (before.foldl (fun a d => a + d.own.length) 0 + k) =
      some (c, c.carried ++ c.own.take k)
  | [], [], c, k, _ => by simp [current]
  | [], d :: rest, c, k, hk => by simp [current, hk]
  | b :: before, after, c, k, hk => by
    have hfold : (b :: before).foldl (fun a d => a + d.own.length) 0 =
        b.own.length + before.foldl (fun a d => a + d.own.length) 0 := by
      rw [List.foldl_cons, Nat.zero_add, foldl_own_length_eq, foldl_own_length_eq, Nat.zero_add]
    have hrec : before ++ c :: after ≠ [] := by cases before <;> simp
    obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hrec
    rw [List.cons_append, hcons]
    simp only [current]
    have hge : ¬ (b.own.length + before.foldl (fun a d => a + d.own.length) 0 + k < b.own.length) := by omega
    simp only [hfold, hge, ↓reduceIte]
    rw [show b.own.length + before.foldl (fun a d => a + d.own.length) 0 + k - b.own.length =
      before.foldl (fun a d => a + d.own.length) 0 + k by omega]
    rw [← hcons]
    exact current_append_add before after c k hk

/-- A connection's recorded offset selects its carried history and the
prefix of its own events before that offset. -/
theorem current_incPriorLens {xs : List (Inc Message)} {c : Inc Message} {prior k : Nat}
    (atPrior : prior ∈ incPriorLens xs c) (within : k < c.own.length) :
    current xs (prior + k) = some (c, c.carried ++ c.own.take k) := by
  obtain ⟨before, after, split, offset⟩ := incPriorLens_go_split xs 0 c prior atPrior
  rw [split, offset]
  exact current_append_add before after c k within

private theorem hostStaleOffer_one_record_agree {nm : Nat} {tl : List (Tagged Message)}
    {cs : Nat → List (Inc Message)}
    (hvalid : ∀ c ∈ cs nm, ∃ net, ValidTraceUntimed cfgOf secret net tolPpm c.agreed c.proto) :
    ∀ c ∈ cs nm, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true →
      ∀ o ∈ hostStaleOffer (tl.map (HostEv.conn nm)) cs nm c i, o = none := by
  intro c hc i x m _ hdrop o ho
  unfold hostStaleOffer at ho
  obtain ⟨prior, hpr, hof⟩ := List.mem_map.mp ho
  subst hof
  unfold hostOfferAtOffset
  dsimp only
  split
  · rfl
  · rename_i hge
    cases hev : evIdxOfEntry c.own (i - (entries c.carried).length) with
    | none => simp
    | some ownEvIdx =>
      simp only
      cases hh : hostIdxOfSub nm (tl.map (HostEv.conn nm)) (prior + ownEvIdx) with
      | none => simp
      | some hIdx =>
        simp only [Option.map_eq_none_iff]
        cases hfl : firstMatchingListener cs ((tl.map (HostEv.conn nm)).take hIdx) c.pair with
        | none => rfl
        | some lrNm =>
          exfalso
          have hmem_ml : lrNm ∈ matchingListeners cs ((tl.map (HostEv.conn nm)).take hIdx) c.pair :=
            pickMin_mem _ lrNm hfl
          unfold matchingListeners at hmem_ml
          obtain ⟨hmem_names, hlist⟩ := List.mem_filter.mp hmem_ml
          have hmem_names' := List.mem_eraseDups.mp hmem_names
          have htake_eq : (tl.map (HostEv.conn nm)).take hIdx = (tl.take hIdx).map (HostEv.conn nm) := by
            rw [← List.map_take]
          rw [htake_eq, names_conn] at hmem_names'
          obtain ⟨_, -, hlr_eq⟩ := List.mem_map.mp hmem_names'
          obtain ⟨rfl, hlt_tl⟩ := hostIdxOfSub_conn nm tl (prior + ownEvIdx) hIdx hh
          have hsub_len : (subLog nm ((tl.map (HostEv.conn nm)).take (prior + ownEvIdx))).length =
              prior + ownEvIdx := by
            rw [htake_eq, subLog_conn, List.length_take]
            exact Nat.min_eq_left (Nat.le_of_lt hlt_tl)
          obtain ⟨hown_lt, hown_ent⟩ := evIdxOfEntry_spec c.own (i - (entries c.carried).length) ownEvIdx hev
          have hcur : current (cs nm) (subLog nm ((tl.map (HostEv.conn nm)).take (prior + ownEvIdx))).length =
              some (c, c.carried ++ c.own.take ownEvIdx) := by
            rw [hsub_len]
            exact current_incPriorLens hpr hown_lt
          unfold recordAt stateOf at hlist
          rw [← hlr_eq, hcur] at hlist
          have hent_eq : entries (c.carried ++ c.own.take ownEvIdx) = (entries c.log).take i := by
            unfold Conn.log
            rw [HostCalls.Uniq.entries_append, HostCalls.Uniq.entries_append, hown_ent,
              List.take_append, List.take_of_length_le (Nat.le_of_not_lt hge)]
          have hphase_eq : phase c.agreed (proj (entries (c.carried ++ c.own.take ownEvIdx))) =
              phase c.agreed (proj ((entries c.log).take i)) := by rw [hent_eq]
          obtain ⟨net, hvt⟩ := hvalid c hc
          have htw_i : timeWait c.agreed (proj ((entries c.log).take i)) = true := by
            unfold isTwSynDrop at hdrop
            simp only [Bool.and_eq_true] at hdrop
            exact hdrop.1.1.1
          have hsp_drop : (entries c.log).take i ++ (entries c.log).drop i = entries c.log :=
            List.take_append_drop i (entries c.log)
          have hvt' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed
              (proj ((entries c.log).take i) ++ proj ((entries c.log).drop i)) := by
            rw [← HostCalls.Uniq.proj_append, hsp_drop]; exact hvt
          have hne_start := phase_ne_start_of_timeWait_valid hvt' htw_i
          rw [← hphase_eq] at hne_start
          dsimp only at hlist
          split at hlist
          · simp at hlist
          · split at hlist
            · rename_i hst; exact hne_start (beq_iff_eq.mp hst)
            · simp at hlist

theorem hostIdxOfSub_append_left (nm : Nat) :
    ∀ (log suf : List (HostEv Message)) (k : Nat),
      k < (subLog nm log).length →
      hostIdxOfSub nm (log ++ suf) k = hostIdxOfSub nm log k
  | [], _, _, hk => by simp [subLog] at hk
  | .conn n x :: rest, suf, k, hk => by
    simp only [List.cons_append, subLog] at hk ⊢
    by_cases hn : n = nm
    · subst hn
      simp only [↓reduceIte] at hk
      cases k with
      | zero => simp [hostIdxOfSub]
      | succ k =>
        simp only [List.length_cons] at hk
        simp only [hostIdxOfSub, ↓reduceIte, hostIdxOfSub_append_left n rest suf k (by omega)]
    · simp only [hn, ↓reduceIte] at hk
      cases k <;> simp only [hostIdxOfSub, hn, ↓reduceIte] <;>
        rw [hostIdxOfSub_append_left nm rest suf _ hk]
  | .closed .. :: rest, suf, k, hk | .listen .. :: rest, suf, k, hk
  | .ignored .. :: rest, suf, k, hk | .discarded .. :: rest, suf, k, hk
  | .refused .. :: rest, suf, k, hk | .cookie .. :: rest, suf, k, hk
  | .cookieHeld .. :: rest, suf, k, hk => by
    simp only [List.cons_append, hostIdxOfSub, subLog] at hk ⊢
    rw [hostIdxOfSub_append_left nm rest suf k hk]

theorem hostIdxOfSub_lt (nm : Nat) :
    ∀ (log : List (HostEv Message)) (k n : Nat),
      hostIdxOfSub nm log k = some n → n < log.length
  | [], _, _, h => by cases h
  | .conn m x :: rest, k, n, h => by
    cases k with
    | zero =>
      simp only [hostIdxOfSub] at h
      split at h
      · cases h; exact Nat.zero_lt_succ _
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        exact Nat.succ_lt_succ (hostIdxOfSub_lt nm rest 0 r hr)
    | succ k =>
      simp only [hostIdxOfSub] at h
      split at h <;>
        (simp only [Option.map_eq_some_iff] at h
         obtain ⟨r, hr, rfl⟩ := h
         exact Nat.succ_lt_succ (hostIdxOfSub_lt nm rest _ r hr))
  | .closed .. :: rest, k, n, h | .listen .. :: rest, k, n, h
  | .ignored .. :: rest, k, n, h | .discarded .. :: rest, k, n, h
  | .refused .. :: rest, k, n, h | .cookie .. :: rest, k, n, h
  | .cookieHeld .. :: rest, k, n, h => by
    simp only [hostIdxOfSub, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact Nat.succ_lt_succ (hostIdxOfSub_lt nm rest k r hr)

theorem firstMatchingListener_congr_prefix {cs₁ cs₂ : Nat → List (Inc Message)}
    {before after : List (HostEv Message)} {pair : Pair Address}
    (sameNames : names before = names after)
    (listening : ∀ n ∈ names after, (recordAt cs₁ before n).listening = (recordAt cs₂ after n).listening) :
    firstMatchingListener cs₁ before pair = firstMatchingListener cs₂ after pair := by
  unfold firstMatchingListener matchingListeners
  rw [sameNames]
  congr 1
  apply List.filter_congr
  intro n named
  rw [listening n (List.mem_eraseDups.mp named)]

theorem firstMatchingListener_congr {cs₁ cs₂ : Nat → List (Inc Message)}
    {pre : List (HostEv Message)} {pair : Pair Address}
    (hrec : ∀ n ∈ names pre, (recordAt cs₁ pre n).listening = (recordAt cs₂ pre n).listening) :
    firstMatchingListener cs₁ pre pair = firstMatchingListener cs₂ pre pair :=
  firstMatchingListener_congr_prefix rfl hrec

theorem hostOfferAtOffset_congr {log : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm prior : Nat} {c : Inc Message} {entryIdx : Nat}
    (records : ∀ i, i < log.length → ∀ recordId ∈ names (log.take i),
      (recordAt cs₁ (log.take i) recordId).listening = (recordAt cs₂ (log.take i) recordId).listening ∧
      tsForNewAt cs₁ (log.take i) recordId = tsForNewAt cs₂ (log.take i) recordId) :
    hostOfferAtOffset log cs₁ nm prior c entryIdx = hostOfferAtOffset log cs₂ nm prior c entryIdx := by
  unfold hostOfferAtOffset
  dsimp only
  split
  · rfl
  · cases evIdxOfEntry c.own (entryIdx - (entries c.carried).length) with
    | none => rfl
    | some localIndex =>
      dsimp only
      cases atHost : hostIdxOfSub nm log (prior + localIndex) with
      | none => rfl
      | some i =>
        dsimp only
        have bound := hostIdxOfSub_lt nm log _ i atHost
        rw [firstMatchingListener_congr (fun recordId named => (records i bound recordId named).1)]
        cases selected : firstMatchingListener cs₂ (log.take i) c.pair with
        | none => rfl
        | some recordId =>
          have listed := pickMin_mem _ recordId selected
          unfold matchingListeners at listed
          have named := List.mem_eraseDups.mp (List.mem_filter.mp listed).1
          simp only [Option.map_some, (records i bound recordId named).2]

theorem hostStaleOffer_congr {log : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message} {entryIdx : Nat}
    (own : cs₁ nm = cs₂ nm)
    (records : ∀ i, i < log.length → ∀ recordId ∈ names (log.take i),
      (recordAt cs₁ (log.take i) recordId).listening = (recordAt cs₂ (log.take i) recordId).listening ∧
      tsForNewAt cs₁ (log.take i) recordId = tsForNewAt cs₂ (log.take i) recordId) :
    hostStaleOffer log cs₁ nm c entryIdx = hostStaleOffer log cs₂ nm c entryIdx := by
  unfold hostStaleOffer
  rw [own]
  apply List.map_congr_left
  intro _ _
  exact hostOfferAtOffset_congr records

theorem hostOfferAtOffset_append_congr {log suf : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm prior : Nat}
    {c : Inc Message} {entryIdx : Nat}
    (hlen : ∀ ownEvIdx, (entries c.carried).length ≤ entryIdx →
      evIdxOfEntry c.own (entryIdx - (entries c.carried).length) = some ownEvIdx →
      prior + ownEvIdx < (subLog nm log).length)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs₁ (log.take hIdx) m).listening = (recordAt cs₂ (log.take hIdx) m).listening ∧
      tsForNewAt cs₁ (log.take hIdx) m = tsForNewAt cs₂ (log.take hIdx) m) :
    hostOfferAtOffset (log ++ suf) cs₁ nm prior c entryIdx =
      hostOfferAtOffset log cs₂ nm prior c entryIdx := by
  calc
    hostOfferAtOffset (log ++ suf) cs₁ nm prior c entryIdx =
        hostOfferAtOffset log cs₁ nm prior c entryIdx := by
      unfold hostOfferAtOffset
      dsimp only
      split
      · rfl
      · rename_i pastCarried
        cases own : evIdxOfEntry c.own (entryIdx - (entries c.carried).length) with
        | none => rfl
        | some localIndex =>
          dsimp only
          rw [hostIdxOfSub_append_left nm log suf _ (hlen _ (Nat.le_of_not_lt pastCarried) own)]
          cases atHost : hostIdxOfSub nm log (prior + localIndex) with
          | none => rfl
          | some i =>
            dsimp only
            rw [List.take_append_of_le_length (Nat.le_of_lt (hostIdxOfSub_lt nm log _ i atHost))]
    _ = hostOfferAtOffset log cs₂ nm prior c entryIdx := hostOfferAtOffset_congr hrec

private theorem incPriorLens_go_append (c : Inc Message) (xs ys : List (Inc Message)) (acc : Nat) :
    incPriorLens.go c acc (xs ++ ys) =
      incPriorLens.go c acc xs ++
        incPriorLens.go c (xs.foldl (fun a d => a + d.own.length) acc) ys := by
  induction xs generalizing acc with
  | nil => simp [incPriorLens.go]
  | cons d rest ih =>
    simp only [List.cons_append, incPriorLens.go, List.foldl_cons]
    split <;> simp [ih]

private theorem incPriorLens_append_singleton (xs : List (Inc Message)) (inc c : Inc Message) :
    incPriorLens (xs ++ [inc]) c =
      incPriorLens xs c ++ (haveI := Classical.propDecidable; if c = inc then [xs.foldl (fun a d => a + d.own.length) 0] else []) := by
  unfold incPriorLens
  rw [incPriorLens_go_append]
  simp only [incPriorLens.go]

theorem incPriorLens_mem_lt_total {xs : List (Inc Message)} {c : Inc Message} {prior k : Nat}
    (hpr : prior ∈ incPriorLens xs c) (hk : k < c.own.length) :
    prior + k < xs.foldl (fun a d => a + d.own.length) 0 := by
  obtain ⟨before, after, hsp, rfl⟩ := incPriorLens_go_split xs 0 c prior hpr
  have hsum : xs.foldl (fun a d => a + d.own.length) 0 =
      before.foldl (fun a d => a + d.own.length) 0 + c.own.length +
        after.foldl (fun a d => a + d.own.length) 0 := by
    rw [hsp, foldl_own_length_eq, Nat.zero_add, foldl_own_length_eq, Nat.zero_add,
      foldl_own_length_eq, Nat.zero_add]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.length_append]
    omega
  rw [hsum]
  omega

theorem hostStaleOffer_append_same {log suf : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {n : Nat}
    (hcs : cs₁ n = cs₂ n)
    (hflat : (subLog n log).map Tagged.ev = ((cs₂ n).map fun c => c.own).flatten)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs₁ (log.take hIdx) m).listening = (recordAt cs₂ (log.take hIdx) m).listening ∧
      tsForNewAt cs₁ (log.take hIdx) m = tsForNewAt cs₂ (log.take hIdx) m) :
    ∀ c ∈ cs₁ n, ∀ entryIdx,
      hostStaleOffer (log ++ suf) cs₁ n c entryIdx = hostStaleOffer log cs₂ n c entryIdx := by
  intro c hc entryIdx
  unfold hostStaleOffer
  rw [hcs] at hc ⊢
  apply List.map_congr_left
  intro prior hpr
  refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
  have hown_lt := (evIdxOfEntry_spec c.own _ ownEvIdx hev).1
  have hlt := incPriorLens_mem_lt_total hpr hown_lt
  have hlen_sub : (subLog n log).length = ((cs₂ n).foldl (fun a d => a + d.own.length) 0) := by
    rw [foldl_own_length_eq, Nat.zero_add]
    simpa using congrArg List.length hflat
  omega

private theorem hostOfferAtOffset_extendLast_eq_old {log suf : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm prior entryIdx : Nat}
    {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcar : inc'.carried = inc.carried)
    (hpair : inc'.pair = inc.pair) (hown : inc'.own = inc.own ++ tail)
    (hi_lt : entryIdx < (entries inc.log).length)
    (hlen : ∀ ownEvIdx, (entries inc.carried).length ≤ entryIdx →
      evIdxOfEntry inc.own (entryIdx - (entries inc.carried).length) = some ownEvIdx →
      prior + ownEvIdx < (subLog nm log).length)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs₁ (log.take hIdx) m).listening = (recordAt cs₂ (log.take hIdx) m).listening ∧
      tsForNewAt cs₁ (log.take hIdx) m = tsForNewAt cs₂ (log.take hIdx) m) :
    hostOfferAtOffset (log ++ suf) cs₁ nm prior inc' entryIdx =
      hostOfferAtOffset log cs₂ nm prior inc entryIdx := by
  have hev_eq : ∀ k, k < (entries inc.own).length →
      evIdxOfEntry (inc.own ++ tail) k = evIdxOfEntry inc.own k := by
    intro k
    induction inc.own generalizing k with
    | nil => intro hk; simp [entries] at hk
    | cons e es ih =>
      intro hk
      cases e with
      | entry e0 =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.cons_append, evIdxOfEntry, entries, List.length_cons] at hk ⊢
          rw [ih k' (by omega)]
      | dropped _ _ _ =>
        simp only [List.cons_append, evIdxOfEntry, entries] at hk ⊢
        rw [ih k hk]
      | reset _ _ _ =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.cons_append, evIdxOfEntry, entries, List.length_cons] at hk ⊢
          rw [ih k' (by omega)]
      | rebuilt e0 =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.cons_append, evIdxOfEntry, entries, List.length_cons] at hk ⊢
          rw [ih k' (by omega)]
  unfold hostOfferAtOffset
  simp only [hcar, hpair]
  split
  · rfl
  · rename_i hge
    have hge' : (entries inc.carried).length ≤ entryIdx := Nat.le_of_not_lt hge
    have hlog_eq : entries inc.log = entries inc.carried ++ entries inc.own := by
      unfold Conn.log; rw [HostCalls.Uniq.entries_append]
    have hsub_lt : entryIdx - (entries inc.carried).length < (entries inc.own).length := by
      rw [hlog_eq, List.length_append] at hi_lt; omega
    rw [hown, hev_eq _ hsub_lt]
    cases hev : evIdxOfEntry inc.own (entryIdx - (entries inc.carried).length) with
    | none => rfl
    | some ownEvIdx =>
      dsimp only
      have hlt_sub := hlen ownEvIdx hge' hev
      rw [hostIdxOfSub_append_left nm log suf _ hlt_sub]
      cases hh : hostIdxOfSub nm log (prior + ownEvIdx) with
      | none => rfl
      | some hIdx =>
        dsimp only
        have hh_lt : hIdx < log.length := hostIdxOfSub_lt nm log _ hIdx hh
        have htake : (log ++ suf).take hIdx = log.take hIdx :=
          List.take_append_of_le_length (Nat.le_of_lt hh_lt)
        rw [htake, firstMatchingListener_congr (fun n hn => (hrec hIdx hh_lt n hn).1)]
        cases hfl : firstMatchingListener cs₂ (log.take hIdx) inc.pair with
        | none => rfl
        | some lrNm =>
          have hmem : lrNm ∈ names (log.take hIdx) := by
            have hm := pickMin_mem _ lrNm hfl
            unfold matchingListeners at hm
            exact List.mem_eraseDups.mp (List.mem_filter.mp hm).1
          simp only [Option.map_some, (hrec hIdx hh_lt lrNm hmem).2]

theorem hostStaleOffer_extendLast_old_agree {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hstart : inc'.start = inc.start)
    (hown : inc'.own = inc.own ++ tail)
    (hok_all : ∀ d ∈ cs nm, TimestampOfferOkWith (hostStaleOffer log cs nm d) d.agreed (entries d.log) d.start.isReopened)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m) :
    ∀ i x m, i < (entries inc.log).length → (entries inc'.log)[i]? = some (.received x m) →
      isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x = true →
      ∀ o ∈ hostStaleOffer (log ++ suf) cs' nm inc' i,
        x.d.timestampOffer = o.getD (tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened) := by
  intro i x m hi_lt hget hdrop o ho
  have hent_eq : entries inc'.log = entries inc.log ++ entries tail := by
    unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
  have htake_eq : (entries inc'.log).take i = (entries inc.log).take i := by
    rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
  have hget_old : (entries inc.log)[i]? = some (.received x m) := by
    rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
  have hdrop_old : isTwSynDrop inc.agreed (proj ((entries inc.log).take i)) x = true := by
    rwa [← hag, ← htake_eq]
  rw [hag, htake_eq, hstart]
  have hlen_sub : (subLog nm log).length = (init ++ [inc]).foldl (fun a d => a + d.own.length) 0 := by
    rw [foldl_own_length_eq, Nat.zero_add, ← hcs]
    simpa using congrArg List.length hflat
  have hsum : (init ++ [inc]).foldl (fun a d => a + d.own.length) 0 =
      init.foldl (fun a d => a + d.own.length) 0 + inc.own.length := by
    rw [List.foldl_append]; simp
  unfold hostStaleOffer at ho
  rw [hcs', incPriorLens_append_singleton] at ho
  simp only [↓reduceIte, List.mem_map] at ho
  obtain ⟨prior, hpr, rfl⟩ := ho
  rw [List.mem_append, List.mem_singleton] at hpr
  rcases hpr with hpr_init | rfl
  · have hmem_inc' : inc' ∈ init := by
      obtain ⟨b, a, hsp, -⟩ := incPriorLens_go_split init 0 inc' prior hpr_init
      rw [hsp]; simp
    have hmem_cs : inc' ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hmem_inc'
    have hts := (hok_all inc' hmem_cs).2 i x m hget (Or.inl (by
      unfold isTwSynDrop at hdrop; simp only [Bool.and_eq_true] at hdrop; exact hdrop.1.1.1))
    simp only [hdrop, ↓reduceIte] at hts
    have hpr_old : prior ∈ incPriorLens (cs nm) inc' := by
      rw [hcs, incPriorLens_append_singleton]
      exact List.mem_append_left _ hpr_init
    have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm prior inc' i =
        hostOfferAtOffset log cs nm prior inc' i := by
      refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
      have hown_lt := (evIdxOfEntry_spec inc'.own _ ownEvIdx hev).1
      have hlt_init := incPriorLens_mem_lt_total hpr_init hown_lt
      rw [hlen_sub, hsum]
      omega
    rw [ho_eq, ← hag, ← htake_eq, ← hstart]
    have hne_st : hostStaleOffer log cs nm inc' i ≠ [] := by
      unfold hostStaleOffer
      intro hemp
      exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p inc' i) hpr_old)
        (by rw [hemp]; simp)
    cases hst : hostStaleOffer log cs nm inc' i with
    | nil => exact absurd hst hne_st
    | cons _ _ =>
      rw [hst] at hts
      exact hts _ (hst ▸ List.mem_map_of_mem hpr_old)
  · have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm (init.foldl (fun a d => a + d.own.length) 0) inc' i =
        hostOfferAtOffset log cs nm (init.foldl (fun a d => a + d.own.length) 0) inc i := by
      refine hostOfferAtOffset_extendLast_eq_old hcar hpair hown hi_lt (fun ownEvIdx _ hev => ?_) hrec
      have hown_lt := (evIdxOfEntry_spec inc.own _ ownEvIdx hev).1
      rw [hlen_sub, hsum]
      omega
    rw [ho_eq]
    have hmem_cs : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (by simp)
    have hts := (hok_all inc hmem_cs).2 i x m hget_old (Or.inl (by
      unfold isTwSynDrop at hdrop_old; simp only [Bool.and_eq_true] at hdrop_old; exact hdrop_old.1.1.1))
    simp only [hdrop_old, ↓reduceIte] at hts
    have hpr_inc : init.foldl (fun a d => a + d.own.length) 0 ∈ incPriorLens (cs nm) inc := by
      rw [hcs, incPriorLens_append_singleton]
      simp only [↓reduceIte]
      exact List.mem_append_right _ (by simp)
    have hne_st : hostStaleOffer log cs nm inc i ≠ [] := by
      unfold hostStaleOffer
      intro hemp
      exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p inc i) hpr_inc)
        (by rw [hemp]; simp)
    cases hst : hostStaleOffer log cs nm inc i with
    | nil => exact absurd hst hne_st
    | cons _ _ =>
      rw [hst] at hts
      exact hts _ (hst ▸ List.mem_map_of_mem hpr_inc)

theorem timestampOfferOkWith_extendLast {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hstart : inc'.start = inc.start)
    (hown : inc'.own = inc.own ++ tail)
    (hok_all : ∀ d ∈ cs nm, TimestampOfferOkWith (hostStaleOffer log cs nm d) d.agreed (entries d.log) d.start.isReopened)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m)
    (htrace_old : TimestampOfferOkWith (hostStaleOffer log cs nm inc) inc'.agreed (entries inc'.log) inc'.start.isReopened)
    (hnew : ∀ i x m, (entries inc.log).length ≤ i → (entries inc'.log)[i]? = some (.received x m) →
      (timeWait inc'.agreed (proj ((entries inc'.log).take i)) = true ∨
        (phase inc'.agreed (proj ((entries inc'.log).take i)) = .start ∧ x.seg.isInitialSyn = true ∧
          x.d.action = .replyRst)) →
      if isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x then
        match hostStaleOffer (log ++ suf) cs' nm inc' i with
        | [] => x.d.timestampOffer = tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened
        | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened)
      else x.d.timestampOffer = tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened) :
    TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm inc') inc'.agreed (entries inc'.log) inc'.start.isReopened := by
  refine ⟨htrace_old.1, fun i x m hget hcond => ?_⟩
  by_cases hi_lt : i < (entries inc.log).length
  · by_cases hdrop : isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x = true
    · simp only [hdrop, ↓reduceIte]
      have hagree := hostStaleOffer_extendLast_old_agree (suf := suf) hcs hcs' hflat hcar hag hpair hstart hown
        hok_all hrec i x m hi_lt hget hdrop
      cases hst : hostStaleOffer (log ++ suf) cs' nm inc' i with
      | nil =>
        exfalso
        unfold hostStaleOffer at hst
        rw [hcs', incPriorLens_append_singleton] at hst
        simp at hst
      | cons _ _ =>
        intro o ho
        exact hagree o (by rw [hst]; exact ho)
    · have h := htrace_old.2 i x m hget hcond
      simpa [hdrop] using h
  · exact hnew i x m (Nat.le_of_not_lt hi_lt) hget hcond

private theorem evIdxOfEntry_append_entry (e : Entry Message) :
    ∀ (evs : List (Ev Message)),
      evIdxOfEntry (evs ++ [.entry e]) (entries evs).length = some evs.length
  | [] => rfl
  | .entry _ :: rest => by
    simp only [List.cons_append, entries, List.length_cons, evIdxOfEntry]
    rw [evIdxOfEntry_append_entry e rest]
    rfl
  | .dropped .. :: rest => by
    simp only [List.cons_append, entries, evIdxOfEntry]
    rw [evIdxOfEntry_append_entry e rest]
    rfl
  | .reset .. :: rest => by
    simp only [List.cons_append, entries, List.length_cons, evIdxOfEntry]
    rw [evIdxOfEntry_append_entry e rest]
    rfl
  | .rebuilt _ :: rest => by
    simp only [List.cons_append, entries, List.length_cons, evIdxOfEntry]
    rw [evIdxOfEntry_append_entry e rest]
    rfl

private theorem hostIdxOfSub_append_self (nm : Nat) (t : Tagged Message) :
    ∀ (log : List (HostEv Message)),
      hostIdxOfSub nm (log ++ [HostEv.conn nm t]) (subLog nm log).length = some log.length
  | [] => by simp [subLog, hostIdxOfSub]
  | a :: rest => by
    match a with
    | .conn m _ =>
      by_cases hmn : m = nm
      · subst hmn
        simp only [List.cons_append, subLog, ↓reduceIte, List.length_cons]
        rw [hostIdxOfSub]
        simp only [↓reduceIte, Option.map_eq_some_iff]
        exact ⟨rest.length, hostIdxOfSub_append_self m t rest, rfl⟩
      · simp only [List.cons_append, subLog, hmn, ↓reduceIte, List.length_cons]
        cases hlen : (subLog nm rest).length <;>
        · rw [hostIdxOfSub]
          simp only [hmn, ↓reduceIte, Option.map_eq_some_iff]
          exact ⟨rest.length, by simpa [hlen] using hostIdxOfSub_append_self nm t rest, rfl⟩
    | .closed .. | .listen .. | .ignored .. | .discarded .. | .refused .. | .cookie .. | .cookieHeld .. =>
      simp only [List.cons_append, subLog, List.length_cons]
      cases hlen : (subLog nm rest).length <;>
      · rw [hostIdxOfSub]
        simp only [Option.map_eq_some_iff]
        exact ⟨rest.length, by simpa [hlen] using hostIdxOfSub_append_self nm t rest, rfl⟩

private theorem incPriorLens_go_not_mem (c : Inc Message) :
    ∀ (xs : List (Inc Message)) (acc : Nat), c ∉ xs → incPriorLens.go c acc xs = []
  | [], _, _ => rfl
  | d :: rest, acc, hc => by
    have hne : c ≠ d := fun h => hc (h ▸ List.mem_cons_self)
    have hnr : c ∉ rest := fun h => hc (List.mem_cons_of_mem _ h)
    simp only [incPriorLens.go, hne, ↓reduceIte]
    exact incPriorLens_go_not_mem c rest _ hnr

theorem hostStaleOffer_snoc_new_entry {log : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc : Inc Message} {t : Tagged Message} {x : Rx} {m : RecvMore}
    (ht : t.ev = .entry (.received x m))
    (hcs : cs nm = init ++ [inc])
    (hcs' : cs' nm = init ++ [{ inc with own := inc.own ++ [t.ev] }])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hnot_in_init : { inc with own := inc.own ++ [t.ev] } ∉ init)
    (hrec : ∀ n ∈ names log, (recordAt cs' log n).listening = (recordAt cs log n).listening ∧
      tsForNewAt cs' log n = tsForNewAt cs log n) :
    hostStaleOffer (log ++ [HostEv.conn nm t]) cs' nm
        { inc with own := inc.own ++ [t.ev] } (entries inc.log).length =
      [(firstMatchingListener cs log inc.pair).map (tsForNewAt cs log)] := by
  let inc' : Inc Message := { inc with own := inc.own ++ [t.ev] }
  have hent_len : (entries inc.log).length = (entries inc.carried).length + (entries inc.own).length := by
    unfold Conn.log; rw [HostCalls.Uniq.entries_append, List.length_append]
  have hge : ¬ (entries inc.log).length < (entries inc'.carried).length := by
    change ¬ (entries inc.log).length < (entries inc.carried).length; omega
  have hsub_idx : (entries inc.log).length - (entries inc'.carried).length = (entries inc.own).length := by
    change (entries inc.log).length - (entries inc.carried).length = (entries inc.own).length; omega
  have hsub_len : (subLog nm log).length =
      init.foldl (fun a d => a + d.own.length) 0 + inc.own.length := by
    have hm := congrArg List.length hflat
    rw [List.length_map, hcs, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    rw [hm, foldl_own_length_eq, Nat.zero_add]
  have hpr : incPriorLens (cs' nm) inc' = [init.foldl (fun a d => a + d.own.length) 0] := by
    rw [hcs', incPriorLens_append_singleton]
    have hemp : incPriorLens init inc' = [] := incPriorLens_go_not_mem inc' init 0 hnot_in_init
    have h1 : { inc with own := inc.own ++ [t.ev] } = inc' := rfl
    rw [h1]
    simp only [hemp, List.nil_append, ↓reduceIte]
  unfold hostStaleOffer
  rw [hpr, List.map_singleton]
  congr 1
  unfold hostOfferAtOffset
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h => absurd h hge)]
  change (match evIdxOfEntry (inc.own ++ [t.ev]) ((entries inc.log).length - (entries inc'.carried).length) with
    | none => none
    | some ownEvIdx =>
      match hostIdxOfSub nm (log ++ [HostEv.conn nm t])
          (init.foldl (fun a d => a + d.own.length) 0 + ownEvIdx) with
      | none => none
      | some hIdx =>
        let pre := (log ++ [HostEv.conn nm t]).take hIdx
        (firstMatchingListener cs' pre inc.pair).map (tsForNewAt cs' pre)) =
    (firstMatchingListener cs log inc.pair).map (tsForNewAt cs log)
  rw [hsub_idx, ht, evIdxOfEntry_append_entry (.received x m) inc.own]
  dsimp only
  rw [← hsub_len, hostIdxOfSub_append_self nm t log]
  dsimp only
  rw [List.take_left, firstMatchingListener_congr (fun n hn => (hrec n hn).1)]
  cases hfl : firstMatchingListener cs log inc.pair with
  | none => rfl
  | some lrNm =>
    have hmem_ml := pickMin_mem _ lrNm hfl
    unfold matchingListeners at hmem_ml
    have hmem_names : lrNm ∈ names log := List.mem_eraseDups.mp (List.mem_filter.mp hmem_ml).1
    exact congrArg some ((hrec lrNm hmem_names).2)

theorem timestampOfferOkWith_extendLast_of_sent {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hstart : inc'.start = inc.start)
    (hown : inc'.own = inc.own ++ tail)
    (hok_all : ∀ d ∈ cs nm, TimestampOfferOkWith (hostStaleOffer log cs nm d) d.agreed (entries d.log) d.start.isReopened)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m)
    (hsent : ∀ j x m, (entries inc'.log)[j]? = some (.sent x m) → x.seg.isSynAck = true →
      !(ourSyns (proj ((entries inc'.log).take j))).any (·.isInitialSyn) = true →
      ∀ s, peerInitialSyn (proj ((entries inc'.log).take j)) = some s →
        (!x.seg.tsValues.isEmpty) =
          (match (txs (proj ((entries inc'.log).take j))).find? (fun tx => tx.seg.isSynAck) with
          | some first => !first.seg.tsValues.isEmpty
          | none => passiveSynOffer inc'.agreed ((entries inc'.log).take j) inc'.start.isReopened &&
              !s.tsValues.isEmpty))
    (hnew : ∀ i x m, (entries inc.log).length ≤ i → (entries inc'.log)[i]? = some (.received x m) →
      (timeWait inc'.agreed (proj ((entries inc'.log).take i)) = true ∨
        (phase inc'.agreed (proj ((entries inc'.log).take i)) = .start ∧ x.seg.isInitialSyn = true ∧
          x.d.action = .replyRst)) →
      if isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x then
        match hostStaleOffer (log ++ suf) cs' nm inc' i with
        | [] => x.d.timestampOffer = tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened
        | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened)
      else x.d.timestampOffer = tsOfferSetting inc'.agreed ((entries inc'.log).take i) inc'.start.isReopened) :
    TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm inc') inc'.agreed (entries inc'.log) inc'.start.isReopened := by
  refine ⟨hsent, fun i x m hget hcond => ?_⟩
  by_cases hi_lt : i < (entries inc.log).length
  · have hent_eq : entries inc'.log = entries inc.log ++ entries tail := by
      unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
    have htake_eq : (entries inc'.log).take i = (entries inc.log).take i := by
      rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
    have hget_old : (entries inc.log)[i]? = some (.received x m) := by
      rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
    by_cases hdrop : isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x = true
    · simp only [hdrop, ↓reduceIte]
      have hagree := hostStaleOffer_extendLast_old_agree (suf := suf) hcs hcs' hflat hcar hag hpair hstart hown
        hok_all hrec i x m hi_lt hget hdrop
      cases hst : hostStaleOffer (log ++ suf) cs' nm inc' i with
      | nil =>
        exfalso; unfold hostStaleOffer at hst; rw [hcs', incPriorLens_append_singleton] at hst; simp at hst
      | cons _ _ => intro o ho; exact hagree o (by rw [hst]; exact ho)
    · have hdrop_old : isTwSynDrop inc.agreed (proj ((entries inc.log).take i)) x = false := by
        simpa [hag, htake_eq] using hdrop
      have hndrop_new : isTwSynDrop inc'.agreed (proj ((entries inc'.log).take i)) x = false :=
        Bool.eq_false_iff.mpr hdrop
      have hinc_ts := (hok_all inc (by rw [hcs]; exact List.mem_append_right _ (by simp))).2
        i x m hget_old (by simpa [hag, htake_eq] using hcond)
      simp only [hdrop_old, Bool.false_eq_true, ↓reduceIte] at hinc_ts
      simp only [hndrop_new, Bool.false_eq_true, ↓reduceIte]
      simpa [hag, htake_eq, hstart] using hinc_ts
  · exact hnew i x m (Nat.le_of_not_lt hi_lt) hget hcond

theorem timestampOfferOkWith_extendLast_no_recv {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hstart : inc'.start = inc.start)
    (hown : inc'.own = inc.own ++ tail)
    (hno_recv : ∀ r m, Entry.received r m ∉ entries tail)
    (hok_all : ∀ d ∈ cs nm, TimestampOfferOkWith (hostStaleOffer log cs nm d) d.agreed (entries d.log) d.start.isReopened)
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m)
    (htrace_old : TimestampOfferOkWith (hostStaleOffer log cs nm inc) inc'.agreed (entries inc'.log) inc'.start.isReopened) :
    TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm inc') inc'.agreed (entries inc'.log) inc'.start.isReopened := by
  refine timestampOfferOkWith_extendLast hcs hcs' hflat hcar hag hpair hstart hown hok_all hrec htrace_old
    fun i x m hge hget _ => ?_
  have hent_eq : entries inc'.log = entries inc.log ++ entries tail := by
    unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
  rw [hent_eq, List.getElem?_append_right hge] at hget
  exact absurd (List.mem_of_getElem? hget) (hno_recv x m)

private theorem foldl_own_add (xs : List (Inc Message)) (acc : Nat) :
    xs.foldl (fun a d => a + d.own.length) acc = acc + xs.foldl (fun a d => a + d.own.length) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + x.own.length), ih x.own.length]
    omega

private theorem mem_incPriorLens_init_mem {xs : List (Inc Message)} {c : Inc Message} {prior : Nat}
    (hpr : prior ∈ incPriorLens xs c) : c ∈ xs := by
  obtain ⟨before, after, hsp, -⟩ := incPriorLens_go_split xs 0 c prior hpr
  rw [hsp]
  simp

theorem incPriorLens_last_of_not_mem {pre : List (Inc Message)} {c : Inc Message}
    (new : c ∉ pre) :
    incPriorLens (pre ++ [c]) c = [pre.foldl (fun n d => n + d.own.length) 0] := by
  have absent : incPriorLens pre c = [] := by
    cases offsets : incPriorLens pre c with
    | nil => rfl
    | cons n rest =>
      have member : n ∈ incPriorLens pre c := by rw [offsets]; exact List.mem_cons_self
      exact (new (mem_incPriorLens_init_mem member)).elim
  rw [incPriorLens_append_singleton, absent]
  simp

private theorem incPriorLens_ne_nil_of_mem {xs : List (Inc Message)} {c : Inc Message}
    (hmem : c ∈ xs) : incPriorLens xs c ≠ [] := by
  obtain ⟨before, after, hsp⟩ := List.mem_iff_append.mp hmem
  intro hemp
  have hp_in : before.foldl (fun acc x => acc + x.own.length) 0 ∈ incPriorLens xs c := by
    unfold incPriorLens
    rw [hsp, incPriorLens_go_append, incPriorLens.go]
    simp only [↓reduceIte]
    exact List.mem_append_right _ List.mem_cons_self
  rw [hemp] at hp_in
  cases hp_in

theorem hostHandedOff_eq_true_iff {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message} :
    hostHandedOff log cs nm c = true ↔
      incPriorLens (cs nm) c ≠ [] ∧
      ∀ prior ∈ incPriorLens (cs nm) c, hostHandedOffAtOffset log cs nm prior c = true := by
  unfold hostHandedOff
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]

theorem hostHandedOffAtOffset_of_own_nil {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm prior : Nat} {c : Inc Message}
    (hown : c.own = []) :
    hostHandedOffAtOffset log cs nm prior c = false := by
  cases h : hostHandedOffAtOffset log cs nm prior c
  · rfl
  · obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp h
    have bound := receipt.ownBound
    rw [hown] at bound
    cases bound

theorem hostHandedOff_of_own_nil {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message}
    (hown : c.own = []) :
    hostHandedOff log cs nm c = false := by
  unfold hostHandedOff
  cases hne : incPriorLens (cs nm) c with
  | nil => simp
  | cons prior _ =>
    simp [List.all_cons, hostHandedOffAtOffset_of_own_nil hown]

theorem hostHandedOff_one_record_false {nm : Nat} {tl : List (Tagged Message)}
    {cs : Nat → List (Inc Message)} (c : Inc Message) :
    hostHandedOff (tl.map (HostEv.conn nm)) cs nm c = false := by
  cases h : hostHandedOff (tl.map (HostEv.conn nm)) cs nm c
  · rfl
  · exfalso
    obtain ⟨hne, hall⟩ := hostHandedOff_eq_true_iff.mp h
    obtain ⟨prior, hpr⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp (hall prior hpr)
    have atClose := receipt.atClose
    rw [List.getElem?_map] at atClose
    cases read : tl[receipt.index]? with
    | none => rw [read] at atClose; simp at atClose
    | some y =>
      rw [read, Option.map_some, Option.some.injEq] at atClose
      exact receipt.different (HostEv.conn.inj atClose).1.symm

private theorem hostHandedOffAtOffset_congr_step {log₁ log₂ : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {nm prior : Nat} {c₁ c₂ : Inc Message}
    (hpair_c : c₁.pair = c₂.pair) (hag_c : c₁.agreed = c₂.agreed)
    (hown_take : ∀ k < c₁.own.length, c₁.own[k]? = c₂.own[k]?)
    (hlog : ∀ i, i + 1 < log₁.length → i + 1 < log₂.length →
      log₁[i]? = log₂[i]? ∧ log₁[i + 1]? = log₂[i + 1]? ∧
      log₁.take i = log₂.take i ∧ log₁.take (i + 1) = log₂.take (i + 1))
    (hno_extra : ∀ i twNm x t y k,
      twNm ≠ nm → i + 1 < log₁.length → log₁[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      log₁[i + 1]? = some (.conn nm y) →
      (subLog nm (log₁.take (i + 1))).length = prior + k →
      k < c₁.own.length →
      i + 1 < log₂.length ∧ k < c₂.own.length)
    (htw_cur : ∀ i twNm x t, i + 1 < log₁.length → i + 1 < log₂.length →
      log₁[i]? = some (.conn twNm x) → log₂[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs₁ twNm) (subLog twNm (log₂.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs₂ twNm) (subLog twNm (log₂.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ i twNm x t, i + 1 < log₁.length → i + 1 < log₂.length →
      log₁[i]? = some (.conn twNm x) → log₂[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      ∀ m ∈ names (log₂.take i),
        (recordAt cs₁ (log₂.take i) m).listening = (recordAt cs₂ (log₂.take i) m).listening)
    (hself_cur : ∀ k < c₁.own.length,
      (current (cs₁ nm) (prior + k)).map (fun p => (p.1 = c₁, entries p.2)) =
      (current (cs₂ nm) (prior + k)).map (fun p => (p.1 = c₂, entries p.2)))
    (h1 : hostHandedOffAtOffset log₁ cs₁ nm prior c₁ = true) :
    hostHandedOffAtOffset log₂ cs₂ nm prior c₂ = true := by
  obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp h1
  obtain ⟨newSuccessor, newOwnBound⟩ := hno_extra receipt.index receipt.previousName receipt.close
    receipt.time receipt.recipient receipt.ownIndex receipt.different receipt.hasRecipient
    receipt.atClose receipt.closes receipt.atRecipient receipt.offset receipt.ownBound
  obtain ⟨atCloseEq, atRecipientEq, closePrefixEq, recipientPrefixEq⟩ :=
    hlog receipt.index receipt.hasRecipient newSuccessor
  have atClose := atCloseEq.symm.trans receipt.atClose
  have atRecipient := atRecipientEq.symm.trans receipt.atRecipient
  have previousCurrent := receipt.previousCurrent
  have selects := receipt.selects
  have offset := receipt.offset
  rw [closePrefixEq] at previousCurrent selects
  rw [recipientPrefixEq] at offset
  have previousEq := htw_cur receipt.index receipt.previousName receipt.close receipt.time
    receipt.hasRecipient newSuccessor receipt.atClose atClose receipt.closes
  rw [previousCurrent] at previousEq
  cases currentPrevious : current (cs₂ receipt.previousName)
      (subLog receipt.previousName (log₂.take receipt.index)).length with
  | none => rw [currentPrevious] at previousEq; simp at previousEq
  | some previous =>
    obtain ⟨old, oldLog⟩ := previous
    rw [currentPrevious] at previousEq
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at previousEq
    obtain ⟨pairEq, agreedEq, logEq⟩ := previousEq
    rw [firstMatchingListener_congr (hrec receipt.index receipt.previousName receipt.close receipt.time
      receipt.hasRecipient newSuccessor receipt.atClose atClose receipt.closes)] at selects
    have listenerEq := hself_cur receipt.ownIndex receipt.ownBound
    rw [receipt.listenerCurrent] at listenerEq
    cases currentListener : current (cs₂ nm) (prior + receipt.ownIndex) with
    | none => rw [currentListener] at listenerEq; simp at listenerEq
    | some listener =>
      obtain ⟨inc, listenLog⟩ := listener
      rw [currentListener] at listenerEq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, eq_iff_iff, true_iff] at listenerEq
      obtain ⟨rfl, listenEq⟩ := listenerEq
      have protoEq : proj (entries listenLog) = proj (entries receipt.listenLog) := by rw [listenEq]
      refine hostHandedOffAtOffset_receipt.mpr ⟨{
        receipt with
        previous := old
        previousLog := oldLog
        hasRecipient := newSuccessor
        atClose := atClose
        previousCurrent := currentPrevious
        selects := by rwa [← pairEq]
        atRecipient := atRecipient
        recipientPair := by rw [← pairEq]; exact receipt.recipientPair
        connectionPair := by rw [← hpair_c, ← pairEq, receipt.connectionPair]
        eligible := by rw [← agreedEq, ← logEq]; exact receipt.eligible
        offset := offset
        ownBound := newOwnBound
        ownEvent := by rw [← hown_take receipt.ownIndex receipt.ownBound]; exact receipt.ownEvent
        listenLog := listenLog
        listenerCurrent := currentListener
        listenerLive := by rw [protoEq]; exact receipt.listenerLive
        listenerStart := by rw [← hag_c, protoEq]; exact receipt.listenerStart
        listenerPassivelyOpen := by unfold listens; rw [← listenEq]; exact receipt.listenerPassivelyOpen }⟩

theorem hostHandedOff_append_same {log suf : List (HostEv Message)}
    {cs₁ cs₂ : Nat → List (Inc Message)} {n : Nat}
    (hcs : cs₁ n = cs₂ n)
    (inPrefix : ∀ i donor close t recipient,
      (log ++ suf)[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[i + 1]? = some (.conn n recipient) → i + 1 < log.length)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs₁ twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs₂ twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs₁ (log.take hIdx) m).listening = (recordAt cs₂ (log.take hIdx) m).listening) :
    ∀ c ∈ cs₁ n, hostHandedOff (log ++ suf) cs₁ n c = hostHandedOff log cs₂ n c := by
  intro c _
  unfold hostHandedOff
  rw [hcs]
  cases incPriorLens (cs₂ n) c != []
  · simp
  · simp only [Bool.true_and]
    apply List.all_congr rfl
    intro prior
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h1
      refine hostHandedOffAtOffset_congr_step rfl rfl (fun _ _ => rfl)
        (fun i _ hi2 => by
          have hi0 : i < log.length := by omega
          exact ⟨List.getElem?_append_left hi0, List.getElem?_append_left hi2,
            List.take_append_of_le_length (Nat.le_of_lt hi0),
            List.take_append_of_le_length (Nat.le_of_lt hi2)⟩)
        (fun i donor close t recipient _ _ _ atClose closes atRecipient _ within =>
          ⟨inPrefix i donor close t recipient atClose closes atRecipient, within⟩)
        (fun i twNm x t _ hi2 _ hi hx => htw_cur i twNm x t hi2 hi hx)
        (fun i _ _ _ _ hi2 _ _ _ m hm => hrec i (by omega) m hm)
        (fun _ _ => by rw [hcs]) h1
    · intro h2
      refine hostHandedOffAtOffset_congr_step rfl rfl (fun _ _ => rfl)
        (fun i hi1 _ => by
          have hi0 : i < log.length := by omega
          exact ⟨(List.getElem?_append_left hi0).symm, (List.getElem?_append_left hi1).symm,
            (List.take_append_of_le_length (Nat.le_of_lt hi0)).symm,
            (List.take_append_of_le_length (Nat.le_of_lt hi1)).symm⟩)
        (fun i twNm x t _ _ _ hi1 _ _ _ _ hk =>
          ⟨by simp only [List.length_append]; omega, hk⟩)
        (fun i twNm x t hi1 _ hi _ hx => by
          rw [List.take_append_of_le_length (by omega)]
          exact (htw_cur i twNm x t hi1 hi hx).symm)
        (fun i _ _ _ hi1 _ _ _ _ m hm => by
          rw [List.take_append_of_le_length (by omega)] at hm ⊢
          exact (hrec i (by omega) m hm).symm)
        (fun _ _ => by rw [hcs]) h2

theorem twCur_map_extendLast {init : List (Inc Message)} {c c' : Inc Message}
    {tail : List (Ev Message)}
    (hcar : c'.carried = c.carried) (hag : c'.agreed = c.agreed) (hpair : c'.pair = c.pair)
    (hown : c'.own = c.own ++ tail) {k : Nat} (hk : k < init.foldl (fun a d => a + d.own.length) 0 + c.own.length) :
    (current (init ++ [c']) k).map (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
    (current (init ++ [c]) k).map (fun p => (p.1.pair, p.1.agreed, entries p.2)) := by
  induction init generalizing k with
  | nil =>
    have hk' : k < c.own.length := by simpa using hk
    simp only [List.nil_append, current, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨hpair, hag, ?_⟩
    rw [hcar, hown, List.take_append_of_le_length (Nat.le_of_lt hk')]
  | cons d rest ih =>
    simp only [List.foldl_cons, Nat.zero_add] at hk
    rw [foldl_own_add rest d.own.length] at hk
    have hemp1 : rest ++ [c'] ≠ [] := by simp
    have hemp2 : rest ++ [c] ≠ [] := by simp
    obtain ⟨h1, t1, ht1⟩ := List.exists_cons_of_ne_nil hemp1
    obtain ⟨h2, t2, ht2⟩ := List.exists_cons_of_ne_nil hemp2
    rw [List.cons_append, List.cons_append, ht1, ht2]
    simp only [current]
    by_cases hkd : k < d.own.length
    · simp [hkd]
    · simp only [hkd, ↓reduceIte]
      rw [← ht1, ← ht2]
      exact ih (by omega)

theorem twCur_map_reincarnate {init : List (Inc Message)} {c c' d : Inc Message}
    {tail : List (Ev Message)}
    (hcar : c'.carried = c.carried) (hag : c'.agreed = c.agreed) (hpair : c'.pair = c.pair)
    (hown : c'.own = c.own ++ tail) {k : Nat} (hk : k < init.foldl (fun a d => a + d.own.length) 0 + c.own.length) :
    (current (init ++ [c', d]) k).map (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
    (current (init ++ [c]) k).map (fun p => (p.1.pair, p.1.agreed, entries p.2)) := by
  induction init generalizing k with
  | nil =>
    have hk' : k < c.own.length := by simpa using hk
    have hk'' : k < c'.own.length := by rw [hown, List.length_append]; omega
    simp only [List.nil_append, current, hk'', ↓reduceIte,
      Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨hpair, hag, ?_⟩
    rw [hcar, hown, List.take_append_of_le_length (Nat.le_of_lt hk')]
  | cons e rest ih =>
    simp only [List.foldl_cons, Nat.zero_add] at hk
    rw [foldl_own_add rest e.own.length] at hk
    have hemp1 : rest ++ [c', d] ≠ [] := by simp
    have hemp2 : rest ++ [c] ≠ [] := by simp
    obtain ⟨h1, t1, ht1⟩ := List.exists_cons_of_ne_nil hemp1
    obtain ⟨h2, t2, ht2⟩ := List.exists_cons_of_ne_nil hemp2
    rw [List.cons_append, List.cons_append, ht1, ht2]
    simp only [current]
    by_cases hke : k < e.own.length
    · simp [hke]
    · simp only [hke, ↓reduceIte]
      rw [← ht1, ← ht2]
      exact ih (by omega)

/-- A completion outside the old host log cannot belong to an earlier incarnation. -/
theorem handoff_init_recipient_in_prefix {log suffix : List (HostEv Message)}
    {nm : Nat} {init : List (Inc Message)}
    (complete : ∀ i donor close t, log[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) → i + 1 < log.length)
    (newOffsets : ∀ i donor close t received, log.length ≤ i →
      (log ++ suffix)[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suffix)[i + 1]? = some (.conn nm received) →
      init.foldl (fun a c => a + c.own.length) 0 ≤ (subLog nm ((log ++ suffix).take (i + 1))).length)
    (i donor : Nat) (close : Tagged Message) (t : Nat) (received : Tagged Message)
    (got : (log ++ suffix)[i]? = some (.conn donor close))
    (closes : close.ev = .entry (.wire (.closed t .handOff)))
    (next : (log ++ suffix)[i + 1]? = some (.conn nm received))
    (earlier : (subLog nm ((log ++ suffix).take (i + 1))).length <
      init.foldl (fun a c => a + c.own.length) 0) : i + 1 < log.length := by
  have before : i < log.length := by
    by_contra outside
    exact (Nat.not_le_of_lt earlier) (newOffsets i donor close t received (Nat.le_of_not_lt outside)
      got closes next)
  rw [List.getElem?_append_left before] at got
  exact complete i donor close t got closes

theorem hostHandedOffAtOffset_init_congr {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm prior : Nat}
    {init tail₁ tail₂ : List (Inc Message)} {u : Inc Message}
    (hcs : cs nm = init ++ tail₁) (hcs' : cs' nm = init ++ tail₂)
    (hpr : prior ∈ incPriorLens init u)
    (previousRecipient : ∀ i donor close t received,
      (log ++ suf)[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[i + 1]? = some (.conn nm received) →
      (subLog nm ((log ++ suf).take (i + 1))).length <
        init.foldl (fun a c => a + c.own.length) 0 → i + 1 < log.length)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening) :
    hostHandedOffAtOffset (log ++ suf) cs' nm prior u =
      hostHandedOffAtOffset log cs nm prior u := by
  obtain ⟨before, after, hinit_eq, rfl⟩ := incPriorLens_go_split init 0 u prior hpr
  have hcur_init : ∀ k < u.own.length,
      (current (cs' nm) (before.foldl (fun a d => a + d.own.length) 0 + k)).map
        (fun p => (p.1 = u, entries p.2)) =
      (current (cs nm) (before.foldl (fun a d => a + d.own.length) 0 + k)).map
        (fun p => (p.1 = u, entries p.2)) := by
    intro k hk
    rw [hcs', hcs, hinit_eq, List.append_assoc, List.cons_append, List.append_assoc, List.cons_append]
    rw [current_append_add before (after ++ tail₂) u k hk,
      current_append_add before (after ++ tail₁) u k hk]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h1
    refine hostHandedOffAtOffset_congr_step rfl rfl (fun _ _ => rfl)
      (fun i _ hi2 => by
        have hi0 : i < log.length := by omega
        exact ⟨List.getElem?_append_left hi0, List.getElem?_append_left hi2,
          List.take_append_of_le_length (Nat.le_of_lt hi0),
          List.take_append_of_le_length (Nat.le_of_lt hi2)⟩)
      (fun i twNm x t y k _ _ hi hx hi1 hsub hk => by
        have hlt_init := incPriorLens_mem_lt_total hpr hk
        exact ⟨previousRecipient i twNm x t y hi hx hi1 (by rwa [hsub]), hk⟩)
      (fun i twNm x t _ hi2 _ hi hx => htw_cur i twNm x t hi2 hi hx)
      (fun i _ _ _ _ hi2 _ _ _ m hm => hrec i (by omega) m hm) hcur_init h1
  · intro h2
    refine hostHandedOffAtOffset_congr_step rfl rfl (fun _ _ => rfl)
      (fun i hi1 _ => by
        have hi0 : i < log.length := by omega
        exact ⟨(List.getElem?_append_left hi0).symm, (List.getElem?_append_left hi1).symm,
          (List.take_append_of_le_length (Nat.le_of_lt hi0)).symm,
          (List.take_append_of_le_length (Nat.le_of_lt hi1)).symm⟩)
      (fun i twNm x t _ _ _ hi1 _ _ _ _ hk =>
        ⟨by simp only [List.length_append]; omega, hk⟩)
      (fun i twNm x t hi1 _ hi _ hx => by
        rw [List.take_append_of_le_length (by omega)]
        exact (htw_cur i twNm x t hi1 hi hx).symm)
      (fun i _ _ _ hi1 _ _ _ _ m hm => by
        rw [List.take_append_of_le_length (by omega)] at hm ⊢
        exact (hrec i (by omega) m hm).symm)
      (fun k hk => (hcur_init k hk).symm) h2

theorem hostHandedOffAtOffset_last_extend_imp {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init tail' : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ inc' :: tail')
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hown : inc'.own = inc.own ++ tail)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening)
    (h_old : hostHandedOffAtOffset log cs nm (init.foldl (fun a d => a + d.own.length) 0) inc = true) :
    hostHandedOffAtOffset (log ++ suf) cs' nm (init.foldl (fun a d => a + d.own.length) 0) inc' = true := by
  refine hostHandedOffAtOffset_congr_step hpair.symm hag.symm
    (fun k hk => by rw [hown, List.getElem?_append_left hk])
    (fun i hi1 _ => by
      have hi0 : i < log.length := by omega
      exact ⟨(List.getElem?_append_left hi0).symm, (List.getElem?_append_left hi1).symm,
        (List.take_append_of_le_length (Nat.le_of_lt hi0)).symm,
        (List.take_append_of_le_length (Nat.le_of_lt hi1)).symm⟩)
    (fun i twNm x t _ _ _ hi1 _ _ _ _ hk =>
      ⟨by simp only [List.length_append]; omega, by rw [hown, List.length_append]; omega⟩)
    (fun i twNm x t hi1 _ hi _ hx => by
      rw [List.take_append_of_le_length (by omega)]
      exact (htw_cur i twNm x t hi1 hi hx).symm)
    (fun i _ _ _ hi1 _ _ _ _ m hm => by
      rw [List.take_append_of_le_length (by omega)] at hm ⊢
      exact (hrec i (by omega) m hm).symm)
    (fun k hk => by
      have hk' : k < inc'.own.length := by rw [hown, List.length_append]; omega
      rw [hcs, hcs', show init ++ [inc] = init ++ inc :: [] from rfl]
      rw [current_append_add init [] inc k hk, current_append_add init tail' inc' k hk']
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨by simp, ?_⟩
      rw [hcar, hown, List.take_append_of_le_length (Nat.le_of_lt hk)])
    h_old

theorem incOk_replace_handedOff_extendLast {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init tail' : List (Inc Message)} {inc inc' : Inc Message} {tail : List (Ev Message)}
    {s' : Nat → List (Option Bool)}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ inc' :: tail')
    (htail'_nil : ∀ u ∈ tail', u.own = [])
    (_hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hcar : inc'.carried = inc.carried) (hag : inc'.agreed = inc.agreed)
    (hpair : inc'.pair = inc.pair) (hown : inc'.own = inc.own ++ tail)
    (hok_old : ∀ d ∈ cs nm, d.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs nm d) (hostHandedOff log cs nm d))
    (hok_inc' : inc'.Ok cfgOf secret tolPpm cfg s' (hostHandedOff log cs nm inc))
    (hcomp : ∀ i twNm x t, log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) → i + 1 < log.length)
    (newOffsets : ∀ j twNm x t y, log.length ≤ j →
      (log ++ suf)[j]? = some (.conn twNm x) → x.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[j + 1]? = some (.conn nm y) →
      init.foldl (fun a d => a + d.own.length) 0 ≤ (subLog nm ((log ++ suf).take (j + 1))).length)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening) :
    inc'.Ok cfgOf secret tolPpm cfg s' (hostHandedOff (log ++ suf) cs' nm inc') := by
  obtain ⟨net, hnet, hev, htr⟩ := hok_inc'
  refine ⟨net, hnet, hev, htr.replace_isnClockDrivenOk fun hf => ?_⟩
  by_cases h_all : hostHandedOff (log ++ suf) cs' nm inc' = true
  · rw [h_all] at hf; cases hf
  · have hf' : ¬ (incPriorLens (cs' nm) inc' ≠ [] ∧
        ∀ prior ∈ incPriorLens (cs' nm) inc', hostHandedOffAtOffset (log ++ suf) cs' nm prior inc' = true) :=
      fun h => h_all (hostHandedOff_eq_true_iff.mpr h)
    have hne' : incPriorLens (cs' nm) inc' ≠ [] :=
      incPriorLens_ne_nil_of_mem (by rw [hcs']; exact List.mem_append_right _ List.mem_cons_self)
    have hex : ∃ prior ∈ incPriorLens (cs' nm) inc',
        hostHandedOffAtOffset (log ++ suf) cs' nm prior inc' = false := by
      by_contra hno
      push Not at hno
      exact hf' ⟨hne', fun p hp => Bool.eq_true_of_not_eq_false (hno p hp)⟩
    obtain ⟨prior, hpr, hp_false⟩ := hex
    rw [hcs', show init ++ inc' :: tail' = (init ++ [inc']) ++ tail' by simp] at hpr
    have hpr' : prior ∈ incPriorLens init inc' ∨ prior = init.foldl (fun a d => a + d.own.length) 0 ∨
        prior ∈ incPriorLens.go inc' ((init ++ [inc']).foldl (fun a d => a + d.own.length) 0) tail' := by
      unfold incPriorLens at hpr
      rw [incPriorLens_go_append, incPriorLens_go_append] at hpr
      simp only [incPriorLens.go, ↓reduceIte, List.mem_append, List.mem_singleton] at hpr
      rcases hpr with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hpr' with h_init | rfl | h_tail'
    · have hmem_init : inc' ∈ init := mem_incPriorLens_init_mem h_init
      have h_eq := hostHandedOffAtOffset_init_congr (tail₁ := [inc]) (tail₂ := inc' :: tail')
        hcs hcs' h_init (handoff_init_recipient_in_prefix hcomp newOffsets) htw_cur hrec
      rw [h_eq] at hp_false
      have hold_false : hostHandedOff log cs nm inc' = false := by
        cases hh : hostHandedOff log cs nm inc'
        · rfl
        · exfalso
          obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
          have hpr_old : prior ∈ incPriorLens (cs nm) inc' := by
            rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ h_init
          exact absurd (hall prior hpr_old) (by rw [hp_false]; simp)
      obtain ⟨net1, hnet1, -, htr1⟩ := hok_old inc' (by rw [hcs]; exact List.mem_append_left _ hmem_init)
      rw [hnet] at hnet1; obtain rfl := Option.some.inj hnet1
      exact htr1.isnClockDrivenOk hold_false
    · have h_old_last_false : hostHandedOffAtOffset log cs nm (init.foldl (fun a d => a + d.own.length) 0) inc = false := by
        cases h_old : hostHandedOffAtOffset log cs nm (init.foldl (fun a d => a + d.own.length) 0) inc
        · rfl
        · exfalso
          have h_new_true := hostHandedOffAtOffset_last_extend_imp (suf := suf) hcs hcs' hcar hag hpair hown
            htw_cur hrec h_old
          rw [hp_false] at h_new_true; cases h_new_true
      have h_old_false : hostHandedOff log cs nm inc = false := by
        cases hh : hostHandedOff log cs nm inc
        · rfl
        · exfalso
          obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
          have hpr_inc : init.foldl (fun a d => a + d.own.length) 0 ∈ incPriorLens (cs nm) inc := by
            rw [hcs, incPriorLens_append_singleton]; simp
          exact absurd (hall _ hpr_inc) (by rw [h_old_last_false]; simp)
      exact htr.isnClockDrivenOk h_old_false
    · obtain ⟨b, _, hsp, -⟩ := incPriorLens_go_split tail' _ inc' prior h_tail'
      have hinc'_nil : inc'.own = [] := htail'_nil inc' (by rw [hsp]; simp)
      have hinc_nil : inc.own = [] := by
        have := congrArg List.length hown
        rw [hinc'_nil] at this
        simp only [List.length_nil, List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      have h_old_false : hostHandedOff log cs nm inc = false := hostHandedOff_of_own_nil hinc_nil
      exact htr.isnClockDrivenOk h_old_false

theorem recReads_extendLast_preserve_init {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {inc inc' : Inc Message}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [inc'])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun c => c.own).flatten)
    (hok_old : ∀ d ∈ cs nm, d.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs nm d) (hostHandedOff log cs nm d))
    (hok_inc' : inc'.Ok cfgOf secret tolPpm cfg (hostStaleOffer (log ++ suf) cs' nm inc') (hostHandedOff (log ++ suf) cs' nm inc'))
    (previousRecipient : ∀ i donor close t received,
      (log ++ suf)[i]? = some (.conn donor close) →
      close.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[i + 1]? = some (.conn nm received) →
      (subLog nm ((log ++ suf).take (i + 1))).length <
        init.foldl (fun a c => a + c.own.length) 0 → i + 1 < log.length)
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m) :
    ∀ d ∈ cs' nm, d.Ok cfgOf secret tolPpm cfg (hostStaleOffer (log ++ suf) cs' nm d) (hostHandedOff (log ++ suf) cs' nm d) := by
  intro d hd
  rw [hcs', List.mem_append, List.mem_singleton] at hd
  rcases hd with hd_init | rfl
  · by_cases heq : d = inc'
    · subst heq; exact hok_inc'
    · have hd_cs : d ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hd_init
      obtain ⟨net, hnet, hev, htr⟩ := hok_old d hd_cs
      have hts_new : TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm d) d.agreed (entries d.log) d.start.isReopened := by
        have hts_old := htr.timestampOfferOk
        refine ⟨hts_old.1, fun i x m hget hcond => ?_⟩
        have h2 := hts_old.2 i x m hget hcond
        by_cases hdrop : isTwSynDrop d.agreed (proj ((entries d.log).take i)) x = true
        · simp only [hdrop, ↓reduceIte] at h2 ⊢
          have hpr_ne : incPriorLens init d ≠ [] := incPriorLens_ne_nil_of_mem hd_init
          have hst_new : hostStaleOffer (log ++ suf) cs' nm d i ≠ [] := by
            unfold hostStaleOffer
            rw [hcs', incPriorLens_append_singleton]
            simp only [heq, ↓reduceIte, List.append_nil]
            intro hemp
            obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hpr_ne
            exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset (log ++ suf) cs' nm p d i) hp0)
              (by rw [hemp]; simp)
          cases hst' : hostStaleOffer (log ++ suf) cs' nm d i with
          | nil => exact absurd hst' hst_new
          | cons o₀ os₀ =>
            intro o ho
            have ho' : o ∈ hostStaleOffer (log ++ suf) cs' nm d i := by rw [hst']; exact ho
            unfold hostStaleOffer at ho'
            rw [hcs', incPriorLens_append_singleton] at ho'
            simp only [heq, ↓reduceIte, List.append_nil, List.mem_map] at ho'
            obtain ⟨prior, hpr, rfl⟩ := ho'
            have hlen_sub : (subLog nm log).length = (init ++ [inc]).foldl (fun a c => a + c.own.length) 0 := by
              rw [foldl_own_length_eq, Nat.zero_add, ← hcs]
              simpa using congrArg List.length hflat
            have hsum : (init ++ [inc]).foldl (fun a c => a + c.own.length) 0 =
                init.foldl (fun a c => a + c.own.length) 0 + inc.own.length := by
              rw [List.foldl_append]; simp
            have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm prior d i =
                hostOfferAtOffset log cs nm prior d i := by
              refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
              have hown_lt := (evIdxOfEntry_spec d.own _ ownEvIdx hev).1
              have hlt_init := incPriorLens_mem_lt_total hpr hown_lt
              rw [hlen_sub, hsum]; omega
            rw [ho_eq]
            have hpr_old : prior ∈ incPriorLens (cs nm) d := by
              rw [hcs, incPriorLens_append_singleton]
              exact List.mem_append_left _ hpr
            have hst_old_ne : hostStaleOffer log cs nm d i ≠ [] := by
              unfold hostStaleOffer
              intro hemp
              exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p d i) hpr_old)
                (by rw [hemp]; simp)
            cases hst_old : hostStaleOffer log cs nm d i with
            | nil => exact absurd hst_old hst_old_ne
            | cons _ _ =>
              rw [hst_old] at h2
              exact h2 _ (hst_old ▸ List.mem_map_of_mem hpr_old)
        · simpa [hdrop] using h2
      have hisn_new : IsnClockDrivenOkWith (hostHandedOff (log ++ suf) cs' nm d) (d.own.any Ev.isRebuilt) net (cfgOf secret) d.agreed (entries d.log) d.start.isReopened := by
        intro hf
        have hold_false : hostHandedOff log cs nm d = false := by
          cases hh : hostHandedOff log cs nm d
          · rfl
          · exfalso
            obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
            have hpr_ne : incPriorLens (cs' nm) d ≠ [] := by
              rw [hcs', incPriorLens_append_singleton]; simp only [heq, ↓reduceIte, List.append_nil]
              exact incPriorLens_ne_nil_of_mem hd_init
            have hf' : ¬ (incPriorLens (cs' nm) d ≠ [] ∧
                ∀ prior ∈ incPriorLens (cs' nm) d, hostHandedOffAtOffset (log ++ suf) cs' nm prior d = true) :=
              fun h => by rw [hostHandedOff_eq_true_iff.mpr h] at hf; cases hf
            have hex : ∃ prior ∈ incPriorLens (cs' nm) d,
                hostHandedOffAtOffset (log ++ suf) cs' nm prior d = false := by
              by_contra hno; push Not at hno
              exact hf' ⟨hpr_ne, fun p hp => Bool.eq_true_of_not_eq_false (hno p hp)⟩
            obtain ⟨prior, hpr, hp_f⟩ := hex
            rw [hcs', incPriorLens_append_singleton] at hpr
            simp only [heq, ↓reduceIte, List.append_nil] at hpr
            have h_eq := hostHandedOffAtOffset_init_congr (tail₁ := [inc]) (tail₂ := [inc'])
              hcs hcs' hpr previousRecipient htw_cur (fun hIdx hlt m hm => (hrec hIdx hlt m hm).1)
            rw [h_eq] at hp_f
            have hpr_old : prior ∈ incPriorLens (cs nm) d := by
              rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ hpr
            exact absurd (hall prior hpr_old) (by rw [hp_f]; simp)
        exact htr.isnClockDrivenOk hold_false
      exact ⟨net, hnet, hev, (htr.replace_timestampOfferOk hts_new).replace_isnClockDrivenOk hisn_new⟩
  · exact hok_inc'

theorem hostOfferAtOffset_of_own_nil {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm prior entryIdx : Nat} {c : Inc Message} (hown : c.own = []) :
    hostOfferAtOffset log cs nm prior c entryIdx = none := by
  unfold hostOfferAtOffset
  dsimp only
  split
  · rfl
  · cases hev : evIdxOfEntry c.own (entryIdx - (entries c.carried).length) with
    | none => rfl
    | some idx =>
      have := (evIdxOfEntry_spec c.own _ idx hev).1
      rw [hown] at this
      cases this

/-- Upgrade `Inc.Ok` for all incarnations of record `nm` across a reincarnating
step `init ++ [c] ↦ init ++ [c', d]` where `d.own = []` and no new `.received`
event of `c'` is a silent TIME-WAIT `<SYN>` drop (`hnot_drop`). -/
theorem recReads_reincarnate_ok_sub {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {c c' d : Inc Message} {tail : List (Ev Message)}
    {s_old : Nat → List (Option Bool)}
    (hcs : cs nm = init ++ [c]) (hcs' : cs' nm = init ++ [c', d])
    (hd_own : d.own = [])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun u => u.own).flatten)
    (hcar : c'.carried = c.carried) (hag : c'.agreed = c.agreed)
    (hpair : c'.pair = c.pair) (hstart : c'.start = c.start)
    (hown : c'.own = c.own ++ tail)
    (hok_old : ∀ u ∈ cs nm, u.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs nm u) (hostHandedOff log cs nm u))
    (hok_c' : c'.Ok cfgOf secret tolPpm cfg s_old (hostHandedOff log cs nm c))
    (hok_d : d.Ok cfgOf secret tolPpm cfg)
    (hcomp : ∀ i twNm x t, log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) → i + 1 < log.length)
    (hno_ho : ∀ m x t, HostEv.conn m x ∈ suf → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m)
    (hnot_drop : ∀ i r m, (entries c.log).length ≤ i → (entries c'.log)[i]? = some (.received r m) →
      isTwSynDrop c'.agreed (proj ((entries c'.log).take i)) r = false) :
    ∀ u ∈ cs' nm, u.Ok cfgOf secret tolPpm cfg (hostStaleOffer (log ++ suf) cs' nm u) (hostHandedOff (log ++ suf) cs' nm u) := by
  have hno_init : ∀ j twNm x t y, log.length ≤ j →
      (log ++ suf)[j]? = some (.conn twNm x) → x.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[j + 1]? = some (.conn nm y) →
      init.foldl (fun a d => a + d.own.length) 0 ≤ (subLog nm ((log ++ suf).take (j + 1))).length := by
    intro j twNm x t _ hj hi hx _
    exfalso; rw [List.getElem?_append_right hj] at hi; exact hno_ho twNm x t (List.mem_of_getElem? hi) hx
  have hrec_l : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening :=
    fun hIdx hlt m hm => (hrec hIdx hlt m hm).1
  have hlen_sub : (subLog nm log).length = (init ++ [c]).foldl (fun a u => a + u.own.length) 0 := by
    rw [foldl_own_length_eq, Nat.zero_add, ← hcs]
    simpa using congrArg List.length hflat
  have hsum : (init ++ [c]).foldl (fun a u => a + u.own.length) 0 =
      init.foldl (fun a u => a + u.own.length) 0 + c.own.length := by
    rw [List.foldl_append]; simp
  intro u hu
  rw [hcs'] at hu
  have hu_mem := hu
  rcases List.mem_append.mp hu with hu_init | hu_tail
  · have hok_u := hok_old u (by rw [hcs]; exact List.mem_append_left _ hu_init)
    obtain ⟨net, hnet, hev, htr⟩ := hok_u
    have hts_u : TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm u) u.agreed (entries u.log) u.start.isReopened := by
      refine ⟨htr.timestampOfferOk.1, fun i x m hget hcond => ?_⟩
      have h2 := htr.timestampOfferOk.2 i x m hget hcond
      by_cases hdrop : isTwSynDrop u.agreed (proj ((entries u.log).take i)) x = true
      · simp only [hdrop, ↓reduceIte] at h2 ⊢
        have hst_ne : hostStaleOffer (log ++ suf) cs' nm u i ≠ [] := by
          unfold hostStaleOffer
          rw [hcs']
          intro hemp
          obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ (incPriorLens_ne_nil_of_mem hu_mem)
          exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset (log ++ suf) cs' nm p u i) hp0)
            (by rw [hemp]; simp)
        cases hst' : hostStaleOffer (log ++ suf) cs' nm u i with
        | nil => exact absurd hst' hst_ne
        | cons _ _ =>
          intro o ho
          have ho' : o ∈ hostStaleOffer (log ++ suf) cs' nm u i := by rw [hst']; exact ho
          unfold hostStaleOffer at ho'
          rw [hcs', show init ++ [c', d] = (init ++ [c']) ++ [d] by simp,
            incPriorLens_append_singleton, List.mem_map] at ho'
          obtain ⟨prior, hpr, rfl⟩ := ho'
          rcases List.mem_append.mp hpr with hpr_mid | hpr_d
          · rw [incPriorLens_append_singleton] at hpr_mid
            rcases List.mem_append.mp hpr_mid with hpr_init | hpr_c'
            · have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm prior u i =
                  hostOfferAtOffset log cs nm prior u i := by
                refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
                have hown_lt := (evIdxOfEntry_spec u.own _ ownEvIdx hev).1
                have hlt_init := incPriorLens_mem_lt_total hpr_init hown_lt
                rw [hlen_sub, hsum]; omega
              rw [ho_eq]
              have hpr_old : prior ∈ incPriorLens (cs nm) u := by
                rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ hpr_init
              have hst_old_ne : hostStaleOffer log cs nm u i ≠ [] := by
                unfold hostStaleOffer
                intro hemp
                exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p u i) hpr_old)
                  (by rw [hemp]; simp)
              cases hst_old : hostStaleOffer log cs nm u i with
              | nil => exact absurd hst_old hst_old_ne
              | cons _ _ =>
                rw [hst_old] at h2
                exact h2 _ (hst_old ▸ List.mem_map_of_mem hpr_old)
            · split at hpr_c'
              · rename_i heq_uc
                simp only [List.mem_singleton] at hpr_c'
                subst heq_uc; subst hpr_c'
                have hent_eq : entries u.log = entries c.log ++ entries tail := by
                  unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
                by_cases hi_lt : i < (entries c.log).length
                · have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm
                      (init.foldl (fun a x => a + x.own.length) 0) u i =
                      hostOfferAtOffset log cs nm (init.foldl (fun a x => a + x.own.length) 0) c i := by
                    refine hostOfferAtOffset_extendLast_eq_old hcar hpair hown hi_lt (fun ownEvIdx _ hev => ?_) hrec
                    have hown_lt := (evIdxOfEntry_spec c.own _ ownEvIdx hev).1
                    rw [hlen_sub, hsum]; omega
                  rw [ho_eq]
                  obtain ⟨_, _, _, htr_c⟩ := hok_old c (by rw [hcs]; exact List.mem_append_right _ (by simp))
                  have hget_c : (entries c.log)[i]? = some (.received x m) := by
                    rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
                  have htake_c : (entries u.log).take i = (entries c.log).take i := by
                    rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
                  have hdrop_c : isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true := by
                    rwa [← hag, ← htake_c]
                  have h2c := htr_c.timestampOfferOk.2 i x m hget_c (by
                    simpa [hag, htake_c, hstart] using hcond)
                  simp only [hdrop_c, ↓reduceIte] at h2c
                  have hpr_c : init.foldl (fun a x => a + x.own.length) 0 ∈ incPriorLens (cs nm) c := by
                    rw [hcs, incPriorLens_append_singleton]; simp
                  have hst_c_ne : hostStaleOffer log cs nm c i ≠ [] := by
                    unfold hostStaleOffer
                    intro hemp
                    exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p c i) hpr_c)
                      (by rw [hemp]; simp)
                  cases hst_c : hostStaleOffer log cs nm c i with
                  | nil => exact absurd hst_c hst_c_ne
                  | cons _ _ =>
                    rw [hst_c] at h2c
                    simpa [hag, htake_c, hstart] using h2c _ (hst_c ▸ List.mem_map_of_mem hpr_c)
                · exact absurd hdrop (by rw [hnot_drop i x m (Nat.le_of_not_lt hi_lt) hget]; decide)
              · cases hpr_c'
          · split at hpr_d
            · rename_i heq_ud
              simp only [List.mem_singleton] at hpr_d
              subst heq_ud; subst hpr_d
              rw [hostOfferAtOffset_of_own_nil hd_own]
              have hst_old_ne : hostStaleOffer log cs nm u i ≠ [] := by
                unfold hostStaleOffer
                rw [hcs]
                intro hemp
                obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _
                  (incPriorLens_ne_nil_of_mem (List.mem_append_left _ hu_init))
                exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p u i) hp0)
                  (by rw [hemp]; simp)
              cases hst_old : hostStaleOffer log cs nm u i with
              | nil => exact absurd hst_old hst_old_ne
              | cons o₀ _ =>
                have ho_old : o₀ ∈ hostStaleOffer log cs nm u i := by rw [hst_old]; exact List.mem_cons_self
                unfold hostStaleOffer at ho_old
                obtain ⟨p0, _, ho_eq⟩ := List.mem_map.mp ho_old
                rw [hostOfferAtOffset_of_own_nil hd_own] at ho_eq
                subst ho_eq
                rw [hst_old] at h2
                exact h2 none List.mem_cons_self
            · cases hpr_d
      · simpa [hdrop] using h2
    have hok_c'_full : c'.Ok cfgOf secret tolPpm cfg s_old (hostHandedOff (log ++ suf) cs' nm c') :=
      incOk_replace_handedOff_extendLast (tail' := [d]) hcs hcs'
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hd_own)
        hflat hcar hag hpair hown hok_old hok_c' hcomp hno_init htw_cur hrec_l
    have hisn_u : IsnClockDrivenOkWith (hostHandedOff (log ++ suf) cs' nm u) (u.own.any Ev.isRebuilt) net
        (cfgOf secret)
        u.agreed (entries u.log) u.start.isReopened := by
      intro hf
      by_cases heq_uc' : u = c'
      · subst heq_uc'
        obtain ⟨net', hnet', -, htr'⟩ := hok_c'_full
        rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'
        exact htr'.isnClockDrivenOk hf
      · by_cases heq_ud : u = d
        · subst heq_ud
          have h_old_nil : hostHandedOff log cs nm u = false := hostHandedOff_of_own_nil hd_own
          exact htr.isnClockDrivenOk h_old_nil
        · have hold_false : hostHandedOff log cs nm u = false := by
            cases hh : hostHandedOff log cs nm u
            · rfl
            · exfalso
              obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
              have hpr_ne : incPriorLens (cs' nm) u ≠ [] :=
                incPriorLens_ne_nil_of_mem (by rw [hcs']; exact hu_mem)
              have hf' : ¬ (incPriorLens (cs' nm) u ≠ [] ∧
                  ∀ prior ∈ incPriorLens (cs' nm) u, hostHandedOffAtOffset (log ++ suf) cs' nm prior u = true) :=
                fun h => by rw [hostHandedOff_eq_true_iff.mpr h] at hf; cases hf
              have hex : ∃ prior ∈ incPriorLens (cs' nm) u,
                  hostHandedOffAtOffset (log ++ suf) cs' nm prior u = false := by
                by_contra hno; push Not at hno
                exact hf' ⟨hpr_ne, fun p hp => Bool.eq_true_of_not_eq_false (hno p hp)⟩
              obtain ⟨prior, hpr, hp_f⟩ := hex
              rw [hcs', show init ++ [c', d] = (init ++ [c']) ++ [d] by simp,
                incPriorLens_append_singleton] at hpr
              simp only [heq_ud, ↓reduceIte, List.append_nil, incPriorLens_append_singleton,
                heq_uc'] at hpr
              have h_eq := hostHandedOffAtOffset_init_congr (tail₁ := [c]) (tail₂ := [c', d])
                hcs hcs' hpr (handoff_init_recipient_in_prefix hcomp hno_init) htw_cur hrec_l
              rw [h_eq] at hp_f
              have hpr_old : prior ∈ incPriorLens (cs nm) u := by
                rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ hpr
              exact absurd (hall prior hpr_old) (by rw [hp_f]; simp)
          exact htr.isnClockDrivenOk hold_false
    exact ⟨net, hnet, hev, (htr.replace_timestampOfferOk hts_u).replace_isnClockDrivenOk hisn_u⟩
  · rcases List.mem_cons.mp hu_tail with rfl | hu_tail'
    · have hok_c'_ho := incOk_replace_handedOff_extendLast (tail' := [d]) hcs hcs'
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hd_own)
        hflat hcar hag hpair hown hok_old hok_c' hcomp hno_init htw_cur hrec_l
      obtain ⟨net0, hnet0, hev0, htr0⟩ := hok_c'_ho
      refine ⟨net0, hnet0, hev0, htr0.replace_timestampOfferOk ?_⟩
      refine ⟨htr0.timestampOfferOk.1, fun i x m hget hcond => ?_⟩
      by_cases hdrop : isTwSynDrop u.agreed (proj ((entries u.log).take i)) x = true
      · simp only [hdrop, ↓reduceIte]
        have hent_eq : entries u.log = entries c.log ++ entries tail := by
          unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
        by_cases hi_lt : i < (entries c.log).length
        · have hst_ne : hostStaleOffer (log ++ suf) cs' nm u i ≠ [] := by
            unfold hostStaleOffer
            rw [hcs']
            intro hemp
            obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ (incPriorLens_ne_nil_of_mem hu_mem)
            exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset (log ++ suf) cs' nm p u i) hp0)
              (by rw [hemp]; simp)
          cases hst' : hostStaleOffer (log ++ suf) cs' nm u i with
          | nil => exact absurd hst' hst_ne
          | cons _ _ =>
            intro o ho
            have ho' : o ∈ hostStaleOffer (log ++ suf) cs' nm u i := by rw [hst']; exact ho
            unfold hostStaleOffer at ho'
            rw [hcs', show init ++ [u, d] = (init ++ [u]) ++ [d] by simp,
              incPriorLens_append_singleton, List.mem_map] at ho'
            obtain ⟨prior, hpr, rfl⟩ := ho'
            rcases List.mem_append.mp hpr with hpr_mid | hpr_d
            · rw [incPriorLens_append_singleton] at hpr_mid
              rcases List.mem_append.mp hpr_mid with hpr_init | hpr_c'
              · have hu_in : u ∈ init := mem_incPriorLens_init_mem hpr_init
                obtain ⟨_, _, _, htr_u⟩ := hok_old u (by rw [hcs]; exact List.mem_append_left _ hu_in)
                have h2u := htr_u.timestampOfferOk.2 i x m hget hcond
                simp only [hdrop, ↓reduceIte] at h2u
                have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm prior u i =
                    hostOfferAtOffset log cs nm prior u i := by
                  refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
                  have hown_lt := (evIdxOfEntry_spec u.own _ ownEvIdx hev).1
                  have hlt_init := incPriorLens_mem_lt_total hpr_init hown_lt
                  rw [hlen_sub, hsum]; omega
                rw [ho_eq]
                have hpr_old : prior ∈ incPriorLens (cs nm) u := by
                  rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ hpr_init
                have hst_old_ne : hostStaleOffer log cs nm u i ≠ [] := by
                  unfold hostStaleOffer
                  intro hemp
                  exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p u i) hpr_old)
                    (by rw [hemp]; simp)
                cases hst_old : hostStaleOffer log cs nm u i with
                | nil => exact absurd hst_old hst_old_ne
                | cons _ _ =>
                  rw [hst_old] at h2u
                  exact h2u _ (hst_old ▸ List.mem_map_of_mem hpr_old)
              · split at hpr_c'
                · simp only [List.mem_singleton] at hpr_c'
                  subst hpr_c'
                  have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm
                      (init.foldl (fun a x => a + x.own.length) 0) u i =
                      hostOfferAtOffset log cs nm (init.foldl (fun a x => a + x.own.length) 0) c i := by
                    refine hostOfferAtOffset_extendLast_eq_old hcar hpair hown hi_lt (fun ownEvIdx _ hev => ?_) hrec
                    have hown_lt := (evIdxOfEntry_spec c.own _ ownEvIdx hev).1
                    rw [hlen_sub, hsum]; omega
                  rw [ho_eq]
                  obtain ⟨_, _, _, htr_c⟩ := hok_old c (by rw [hcs]; exact List.mem_append_right _ (by simp))
                  have hget_c : (entries c.log)[i]? = some (.received x m) := by
                    rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
                  have htake_c : (entries u.log).take i = (entries c.log).take i := by
                    rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
                  have hdrop_c : isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true := by
                    rwa [← hag, ← htake_c]
                  have h2c := htr_c.timestampOfferOk.2 i x m hget_c (by
                    simpa [hag, htake_c, hstart] using hcond)
                  simp only [hdrop_c, ↓reduceIte] at h2c
                  have hpr_c : init.foldl (fun a x => a + x.own.length) 0 ∈ incPriorLens (cs nm) c := by
                    rw [hcs, incPriorLens_append_singleton]; simp
                  have hst_c_ne : hostStaleOffer log cs nm c i ≠ [] := by
                    unfold hostStaleOffer
                    intro hemp
                    exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p c i) hpr_c)
                      (by rw [hemp]; simp)
                  cases hst_c : hostStaleOffer log cs nm c i with
                  | nil => exact absurd hst_c hst_c_ne
                  | cons _ _ =>
                    rw [hst_c] at h2c
                    simpa [hag, htake_c, hstart] using h2c _ (hst_c ▸ List.mem_map_of_mem hpr_c)
                · cases hpr_c'
            · split at hpr_d
              · rename_i heq_ud
                simp only [List.mem_singleton] at hpr_d
                subst hpr_d
                have hu_nil : u.own = [] := by rw [heq_ud, hd_own]
                rw [hostOfferAtOffset_of_own_nil hu_nil]
                have hc_nil : c.own = [] := by
                  have := congrArg List.length hown
                  rw [hu_nil] at this
                  simp only [List.length_nil, List.length_append] at this
                  exact List.eq_nil_of_length_eq_zero (by omega)
                obtain ⟨_, _, _, htr_c⟩ := hok_old c (by rw [hcs]; exact List.mem_append_right _ (by simp))
                have hget_c : (entries c.log)[i]? = some (.received x m) := by
                  rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
                have htake_c : (entries u.log).take i = (entries c.log).take i := by
                  rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
                have hdrop_c : isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true := by
                  rwa [← hag, ← htake_c]
                have h2c := htr_c.timestampOfferOk.2 i x m hget_c (by
                  simpa [hag, htake_c, hstart] using hcond)
                simp only [hdrop_c, ↓reduceIte] at h2c
                have hpr_c : init.foldl (fun a x => a + x.own.length) 0 ∈ incPriorLens (cs nm) c := by
                  rw [hcs, incPriorLens_append_singleton]; simp
                have hst_c_ne : hostStaleOffer log cs nm c i ≠ [] := by
                  unfold hostStaleOffer
                  intro hemp
                  exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p c i) hpr_c)
                    (by rw [hemp]; simp)
                cases hst_c : hostStaleOffer log cs nm c i with
                | nil => exact absurd hst_c hst_c_ne
                | cons o₀ _ =>
                  have ho_old : o₀ ∈ hostStaleOffer log cs nm c i := by rw [hst_c]; exact List.mem_cons_self
                  unfold hostStaleOffer at ho_old
                  obtain ⟨p0, _, ho_eq⟩ := List.mem_map.mp ho_old
                  rw [hostOfferAtOffset_of_own_nil hc_nil] at ho_eq
                  subst ho_eq
                  rw [hst_c] at h2c
                  simpa [hag, htake_c, hstart] using h2c none List.mem_cons_self
              · cases hpr_d
        · exact absurd hdrop (by rw [hnot_drop i x m (Nat.le_of_not_lt hi_lt) hget]; decide)
      · have h0 := htr0.timestampOfferOk.2 i x m hget hcond
        simpa [hdrop] using h0
    · obtain rfl := List.mem_singleton.mp hu_tail'
      obtain ⟨net1, hnet1, hev1, htr1⟩ := hok_d
      refine ⟨net1, hnet1, hev1, ((EndpointTraceUntimed.iff_of_all_none (s := hostStaleOffer (log ++ suf) cs' nm u) ?_).mpr
        ((EndpointTraceUntimed.iff_of_all_none (s := fun _ => []) (fun _ _ _ _ _ _ h => by cases h)).mp htr1)).replace_isnClockDrivenOk
        (fun _ => htr1.isnClockDrivenOk rfl)⟩
      intro i x m hget _ o ho
      unfold hostStaleOffer at ho
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho
      exact hostOfferAtOffset_of_own_nil hd_own

/-- A host log of one record, with no CLOSED, LISTEN or refused events, all
its events naming one pair `p`, is allowed exactly when its events, read as
connection logs all for `p`, are read by the connection form over `p`'s IP
layer, its events fit `p`, and the host rules hold. -/
theorem allowed_one_record_iff {nm : Nat} {tl : List (Tagged Message)} {p : Pair Address}
    {net : Network} (hnet : network p = some net) (hne : tl ≠ [])
    (hp : ∀ x ∈ tl, x.pair = some p) :
    (form Message cfgOf secret tolPpm cfg).Allowed (tl.map (HostEv.conn nm)) ↔
      ∃ cs : Nat → List (Inc Message), (∀ c ∈ cs nm, c.pair = p) ∧
        Reads cfgOf secret net tolPpm cfg (tl.map Tagged.ev) ((cs nm).map Inc.toConn) ∧
        (∀ x ∈ tl, Fits p x) ∧ HostRules (tl.map (HostEv.conn nm)) cs (cfgOf secret).dropListenSynFin := by
  constructor
  · rintro ⟨cs, recs, rules⟩
    have h := recs nm ((mem_names_conn hne).mpr rfl)
    rw [subLog_conn] at h
    have hvalid : ∀ c ∈ cs nm, ∃ n, ValidTraceUntimed cfgOf secret n tolPpm c.agreed c.proto := by
      intro c hc
      obtain ⟨n, -, -, htr⟩ := h.2.2.2.2.2.2.2.2 c hc
      exact ⟨n, htr.valid_trace⟩
    have hrec_canon := recReads_replace_handedOff (h₂ := fun _ => false)
      (fun c _ _ => hostHandedOff_one_record_false c)
      ((recReads_iff_of_all_none (hostStaleOffer_one_record_agree (tl := tl) hvalid)).mp h)
    obtain ⟨hall, r, f⟩ := reads_of_recReads hnet hne hp hrec_canon
    exact ⟨cs, hall, r, f, rules⟩
  · rintro ⟨cs, hall, r, f, rules⟩
    refine ⟨cs, fun n hn => ?_, rules⟩
    rw [(mem_names_conn hne).mp hn, subLog_conn]
    have hcanon := recReads_of_reads hnet hp hall r f
    have hvalid : ∀ c ∈ cs nm, ∃ n, ValidTraceUntimed cfgOf secret n tolPpm c.agreed c.proto := by
      intro c hc
      obtain ⟨n, -, -, htr⟩ := hcanon.2.2.2.2.2.2.2.2 c hc
      exact ⟨n, htr.valid_trace⟩
    exact recReads_replace_handedOff (fun c _ hf => rfl)
      ((recReads_iff_of_all_none (hostStaleOffer_one_record_agree (tl := tl) hvalid)).mpr hcanon)

/-- The same for finished logs. -/
theorem finished_one_record_iff {nm : Nat} {tl : List (Tagged Message)} {p : Pair Address}
    {net : Network} (hnet : network p = some net) (hne : tl ≠ [])
    (hp : ∀ x ∈ tl, x.pair = some p) :
    (form Message cfgOf secret tolPpm cfg).Finished (tl.map (HostEv.conn nm)) ↔
      ∃ cs : Nat → List (Inc Message), (∀ c ∈ cs nm, c.pair = p) ∧
        Reads cfgOf secret net tolPpm cfg (tl.map Tagged.ev) ((cs nm).map Inc.toConn) ∧
        (∀ c ∈ cs nm, AckDeadlinesOk c.agreed c.proto) ∧
        AllLive (fun c => EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log)
          c.start.isReopened (cookie := c.own.any Ev.isRebuilt))
          ((cs nm).map Inc.toConn) ∧
        (∀ x ∈ tl, Fits p x) ∧ HostRules (tl.map (HostEv.conn nm)) cs (cfgOf secret).dropListenSynFin := by
  constructor
  · rintro ⟨cs, ⟨recs, rules⟩, hack, live⟩
    have h := recs nm ((mem_names_conn hne).mpr rfl)
    rw [subLog_conn] at h
    have hvalid : ∀ c ∈ cs nm, ∃ n, ValidTraceUntimed cfgOf secret n tolPpm c.agreed c.proto := by
      intro c hc
      obtain ⟨n, -, -, htr⟩ := h.2.2.2.2.2.2.2.2 c hc
      exact ⟨n, htr.valid_trace⟩
    have hnone := hostStaleOffer_one_record_agree (tl := tl) hvalid
    have hrec_canon := recReads_replace_handedOff (h₂ := fun _ => false)
      (fun c _ _ => hostHandedOff_one_record_false c)
      ((recReads_iff_of_all_none hnone).mp h)
    obtain ⟨hall, r, f⟩ := reads_of_recReads hnet hne hp hrec_canon
    have hlive_canon := incLive_replace_handedOff (h₂ := fun _ => false) (cs nm)
      (fun c _ _ => hostHandedOff_one_record_false c)
      ((incLive_iff_of_all_none (cs nm) hnone).mp (live nm ((mem_names_conn hne).mpr rfl)))
    exact ⟨cs, hall, r, hack nm ((mem_names_conn hne).mpr rfl),
      (incLive_iff hnet _ hall).mp hlive_canon, f, rules⟩
  · rintro ⟨cs, hall, r, hack, live, f, rules⟩
    have hcanon := recReads_of_reads hnet hp hall r f
    have hvalid : ∀ c ∈ cs nm, ∃ n, ValidTraceUntimed cfgOf secret n tolPpm c.agreed c.proto := by
      intro c hc
      obtain ⟨n, -, -, htr⟩ := hcanon.2.2.2.2.2.2.2.2 c hc
      exact ⟨n, htr.valid_trace⟩
    have hnone := hostStaleOffer_one_record_agree (tl := tl) hvalid
    refine ⟨cs, ⟨fun n hn => ?_, rules⟩, fun n hn => ?_, fun n hn => ?_⟩
    · rw [(mem_names_conn hne).mp hn, subLog_conn]
      exact recReads_replace_handedOff (fun c _ _ => rfl) ((recReads_iff_of_all_none hnone).mpr hcanon)
    · rw [(mem_names_conn hne).mp hn]
      exact hack
    · rw [(mem_names_conn hne).mp hn]
      exact incLive_replace_handedOff (cs nm) (fun c _ _ => rfl)
        ((incLive_iff_of_all_none (cs nm) hnone).mpr ((incLive_iff hnet _ hall).mpr live))

/-- In an allowed host log, a record all of whose events name one pair `p`,
whose silent stale-SYN drops in TIME-WAIT read only its own row's setting
(`o = none`), and whose incarnations received no host TIME-WAIT hand-off
exemption is allowed by the connection form over `p`'s IP layer. -/
theorem allowed_record {log : List (HostEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Allowed log) {nm : Nat} (hn : nm ∈ names log)
    {p : Pair Address} {net : Network} (hnet : network p = some net)
    (hp : ∀ x ∈ subLog nm log, x.pair = some p)
    (hnone : ∀ cs, HostReads cfgOf secret tolPpm cfg log cs →
      ∀ c ∈ cs nm, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
        isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true →
        ∀ o ∈ hostStaleOffer log cs nm c i, o = none)
    (hno_ho : ∀ cs, HostReads cfgOf secret tolPpm cfg log cs →
      ∀ c ∈ cs nm, hostHandedOff log cs nm c = false) :
    (TcpProtoSpec.form Message cfgOf secret net tolPpm cfg).Allowed
      ((subLog nm log).map Tagged.ev) := by
  obtain ⟨cs, hrs⟩ := h
  have hrec := recReads_replace_handedOff (h₂ := fun _ => false)
    (fun c hc _ => hno_ho cs hrs c hc)
    ((recReads_iff_of_all_none (hnone cs hrs)).mp (hrs.1 nm hn))
  exact ((record_iff_form hnet (subLog_ne_nil log hn) hp).mp ⟨cs nm, hrec⟩).1

end Facts

#print axioms form_allowed_nil
#print axioms form_finished_nil
#print axioms record_iff_form
#print axioms record_finished_iff
#print axioms allowed_one_record_iff
#print axioms finished_one_record_iff
#print axioms allowed_record

end HostForm

end TcpProtoSpec
