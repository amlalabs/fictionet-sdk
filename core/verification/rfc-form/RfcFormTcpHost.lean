import RfcFormTcp
import TcpProtoSpec.Lookup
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
meets `HostOpenOk`. `Finished`: every record's connection logs are finished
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
what goes below or down with the addresses of its pair. -/
def Ev.addressed : Ev Message → Bool
  | .entry (.sent ..) | .entry (.received ..) | .entry (.icmp ..) | .entry (.negativeAdvice _) => true
  | .dropped .. | .reset .. => true
  | _ => false

/-- The local port, remote port and local address of the segment the event
takes or gives: of a segment sent, of one received, and as the header reads
of octets dropped or reset. -/
def Ev.ends : Ev Message → Option (UInt16 × UInt16 × AddressesRoutes.Address)
  | .entry (.sent x m) => some (x.seg.header.srcPort, x.seg.header.dstPort, m.localAddress)
  | .entry (.received x m) => some (x.seg.header.dstPort, x.seg.header.srcPort, m.localAddress)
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
  | _ => []

def HostEv.time : HostEv Message → Option Nat
  | .conn _ x => x.ev.time
  | .closed t .. | .listen t .. | .ignored t _ | .discarded t .. | .refused t .. => some t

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
over the IP layer of its pair, with `reopened := c.start.isReopened`.
The 500 ms ACK deadline (`AckDeadlinesOk`, MUST-40) is enforced in
`Inc.Finished` / `form.Finished`. -/
def Inc.Ok {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (c : Inc Message) : Prop :=
  ∃ net, network c.pair = some net ∧ (∀ e ∈ c.own, e.Ok net) ∧
    EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log) c.start.isReopened

/-- A connection log is finished for its pair (`EndpointFinished`), with
`reopened := c.start.isReopened`. -/
def Inc.Finished {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (c : Inc Message) : Prop :=
  ∃ net, network c.pair = some net ∧
    EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log) c.start.isReopened

/-- A record's events `log` read as the connection logs `cs`, as `Reads`
reads a part's: the first starts fresh, each later one follows the one
before, the reopened ones meet `ReopenOk`, the record's events are the
logs' own events in order, each for the pair of its log, and every log is
correct for its pair. -/
def RecReads {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (log : List (Tagged Message)) (cs : List (Inc Message)) : Prop :=
  (∃ c rest, cs = c :: rest ∧ c.start = .fresh ∧ c.carried = []) ∧
  Linked none (cs.map Inc.toConn) ∧ PairsLinked cs ∧ IncReopens cfgOf secret tolPpm cs ∧
  (∀ c, cs.getLast? = some c → ended c.proto = true →
    nextStart c.toConn = .fresh ∨ nextStart c.toConn = .listen) ∧
  log.map Tagged.ev = (cs.map fun c => c.own).flatten ∧
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) (log.map Tagged.ev) ∧
  (∀ k x, log[k]? = some x → ∃ c, incAt cs k = some c ∧ TagOk c.pair x) ∧
  ∀ c ∈ cs, c.Ok cfgOf secret tolPpm cfg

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

/-- The records the host holds after the events `pre` (`Lookup.Records`). -/
def held (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) : Records Address :=
  ⟨(names pre).flatMap fun nm => (recordAt cs pre nm).tcbs,
    (names pre).flatMap fun nm => (recordAt cs pre nm).listening⟩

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
def ListenLogged (tsForNew : Bool) (x : Rx) : Prop :=
  x.d.action = .process ∧ ListenOk tsForNew x.arrival .opens

/-- The listener setting of the record `nm` after the events `pre`: whether
the <SYN,ACK> its connection log would send to a new <SYN> carrying the
Timestamps option carries it too, as read from the calls before that SYN. -/
def tsForNewAt (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) : Bool :=
  match current (cs nm) (subLog nm pre).length with
  | some (c, log) => timestampOfferNow c.agreed (entries log)
  | none => false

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
Fragmentation Needed is handled as path feedback. -/
def HardIcmpCloseOk (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (nm t : Nat) (passive : Bool) : Prop :=
  ∃ tag e c evs,
    (subLog nm pre).getLast? = some tag ∧ tag.ev = .entry (.icmp t e) ∧
    current (cs nm) (subLog nm pre).length = some (c, evs) ∧
    e.protocol = 6 ∧ icmpQuotedPair e = some c.pair ∧ e.hard = true ∧
    (e.ipv6 = true ∨ e.code ≠ 4) ∧ e.seqInFlight c.agreed (proj (entries evs)) = true ∧
    openedPassively (entries evs) = passive ∧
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
def EvOk (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) : HostEv Message → Prop
  | .conn nm x =>
    match x.ev, x.pair with
    | .entry (.received r _), some p =>
      ∃ w, Dispatch (held cs pre) (pairOf p r) r.arrival w ∧ Holds cs pre nm w ∧
        ∀ l, w = .listen l → ListenLogged (tsForNewAt cs pre nm) r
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
        ListenOk (tsForNewAt cs pre nm) a.arrival (outcome reply)
  | .ignored _ a =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧ Dispatch (held cs pre) a.pair a.arrival .ignored
  | .discarded _ src dst s e =>
    s.ip.localAddress = dst ∧
      ∃ net, network ⟨⟨dst, (parseHeader s.bytes).dstPort⟩, ⟨src, (parseHeader s.bytes).srcPort⟩⟩ =
        some net ∧ Received net s.bytes (.drop e)
  | .refused _ l la _ => la = l.address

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

/-- Whether two passive OPEN address/port bindings overlap (matching
`bounds_overlap` and `row_listen_conflicts`). -/
def awaitsOverlap (a b : Awaits Address) : Bool :=
  a.port == b.port &&
    match a.address, b.address with
    | none, _ | _, none => true
    | some x, some y => x == y

/-- Prefix of `log` strictly before the `k`-th event of record `nm` (1-indexed:
for `k = prevOwnLen + c.own.length`, gives the host prefix right before `c`'s
ending event, where every other record `nm' ≠ nm` has the exact same listening
state as immediately after `c`'s ending event). -/
def hostPrefixAt (nm : Nat) : List (HostEv Message) → Nat → List (HostEv Message)
  | [], _ => []
  | e :: rest, k =>
    match e with
    | .conn n _ =>
      if n = nm then
        if k ≤ 1 then [] else e :: hostPrefixAt nm rest (k - 1)
      else e :: hostPrefixAt nm rest k
    | _ => e :: hostPrefixAt nm rest k

/-- Whether another record already listens on an overlapping bound of `aw`
after the host events `pre`. -/
def otherListenerAt (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (nm : Nat) (aw : Awaits Address) : Prop :=
  ∃ nm' ∈ names pre, nm' ≠ nm ∧
    ∃ aw' ∈ (recordAt cs pre nm').listening, awaitsOverlap aw' aw = true

/-- Host-level deterministic `toListen` rule (v2.2 `unique_listen` Option (a)):
when a passive `SYN-RECEIVED` incarnation `c` ends with `toListen` or
`toListenTimeout` (`nextStart c.toConn = .listen`), it returns to `.listen` if
and only if no other record listens on an overlapping bound of its passive port
at that point; otherwise it closes (`.fresh`, no `.listen` incarnation). -/
def ToListenOk (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) : Prop :=
  ∀ nm ∈ names log, ∀ idx c,
    (cs nm)[idx]? = some c →
    ended c.proto = true →
    nextStart c.toConn = .listen →
    let k := ((cs nm).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0
    let pre := hostPrefixAt nm log k
    let blocked : Prop := ∃ aw, awaitsAt nm pre = some aw ∧ otherListenerAt cs pre nm aw
    match (cs nm)[idx + 1]? with
    | some d => (d.start = .fresh ↔ blocked) ∧ (d.start = .listen ↔ ¬ blocked)
    | none => blocked

/-- The host rules of the log: every event's after the events before it,
per-incarnation MUST-41/MUST-42 OPEN rules (`IncHostOpenOk`), 4-tuple
uniqueness across distinct live connection records (RFC 793 §2.7; RFC 9293
§3.3.1, §3.10.1), including active OPEN collision checks using either `x.pair`
or the record's incarnation pair so `x.pair = none` cannot skip the check,
listener uniqueness (at most one listening record per overlapping port/address),
deterministic `toListen` return-vs-close (`ToListenOk`), and host-wide
non-decreasing timestamps. -/
def HostRules (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) : Prop :=
  (∀ i e, log[i]? = some e → EvOk cs (log.take i) e) ∧
  IncHostOpenOk log cs ∧
  (∀ i nm₁ nm₂ p, nm₁ ≠ nm₂ →
    p ∈ (recordAt cs (log.take i) nm₁).tcbs →
    p ∉ (recordAt cs (log.take i) nm₂).tcbs) ∧
  (∀ i nm x t l b r p, log[i]? = some (.conn nm x) →
    x.ev = .entry (.user t (.openActive l b r)) →
    (x.pair = some p ∨
      ∃ c, incAt (cs nm) (subLog nm (log.take i)).length = some c ∧ c.pair = p) →
    ∀ nm', nm' ≠ nm → p ∉ (recordAt cs (log.take i) nm').tcbs) ∧
  (∀ i nm₁ nm₂ aw₁ aw₂, nm₁ ≠ nm₂ →
    aw₁ ∈ (recordAt cs (log.take i) nm₁).listening →
    aw₂ ∈ (recordAt cs (log.take i) nm₂).listening →
    awaitsOverlap aw₁ aw₂ = false) ∧
  ToListenOk log cs ∧
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) log

/-- The host's events `log` read with each record's events as the
connection logs `cs nm`. -/
def HostReads {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) : Prop :=
  (∀ nm ∈ names log, RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm)) ∧ HostRules log cs

/-- `rfc/tcp` as core reads an RFC spec, for a whole TCP host: the endpoint
rules of every record's connection logs, and the host rules between them. -/
def form {Secret : Type} (Message : Type) (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) : Rfc (HostEv Message) (Below Message) Up Above Down where
  Allowed log := ∃ cs, HostReads cfgOf secret tolPpm cfg log cs
  Finished log := ∃ cs, HostReads cfgOf secret tolPpm cfg log cs ∧
    (∀ nm ∈ names log, ∀ c ∈ cs nm, AckDeadlinesOk c.agreed c.proto) ∧
    ∀ nm ∈ names log, IncLive (Inc.Finished cfgOf secret tolPpm cfg) (cs nm)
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
  | .discarded _ _ _ s _ => some s.ip.ipOptions
  | .refused .. => none

/-- Replace the IP options on an incoming segment event of the host. -/
def HostEv.setIpOptions (opts : List (Nat × Bytes)) : HostEv Message → HostEv Message
  | .conn nm x => .conn nm { x with ev := x.ev.setIpOptions opts }
  | .closed t a r => .closed t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } r
  | .listen t nm a r => .listen t nm { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } r
  | .ignored t a => .ignored t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } }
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
theorem form_allowed_nil : (form Message cfgOf secret tolPpm cfg).Allowed [] :=
  ⟨fun _ => [], ⟨fun _ h => by simp [names] at h, ⟨fun _ _ h => by simp at h,
    ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩,
    fun _ _ _ _ _ h => by simp [recordAt, stateOf, current] at h,
    fun _ _ _ _ _ _ _ _ h => by simp at h,
    fun _ _ _ _ _ _ h => by simp [recordAt, stateOf, current] at h,
    fun _ h => by simp [names] at h,
    List.Pairwise.nil⟩⟩⟩

/-- The empty log is finished. -/
theorem form_finished_nil : (form Message cfgOf secret tolPpm cfg).Finished [] := by
  obtain ⟨cs, h⟩ := (form_allowed_nil : (form Message cfgOf secret tolPpm cfg).Allowed [])
  exact ⟨cs, h, fun _ hn => by simp [names] at hn, fun _ hn => by simp [names] at hn⟩

theorem hostPrefixAt_append_left (nm : Nat) (L₁ L₂ : List (HostEv Message)) (k : Nat)
    (hk : 1 ≤ k) (hle : k ≤ (subLog nm L₁).length) :
    hostPrefixAt nm (L₁ ++ L₂) k = hostPrefixAt nm L₁ k := by
  induction L₁ generalizing k with
  | nil => simp [subLog] at hle; omega
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [List.cons_append, hostPrefixAt]
      by_cases hn : n = nm
      · subst hn
        simp only [↓reduceIte]
        by_cases hk1 : k ≤ 1
        · simp [hk1]
        · simp only [hk1, ↓reduceIte]
          simp only [subLog, ↓reduceIte, List.length_cons] at hle
          rw [ih (k - 1) (by omega) (by omega)]
      · simp only [hn, ↓reduceIte]
        simp only [subLog, hn, ↓reduceIte] at hle
        rw [ih k hk hle]
    | _ =>
      simp only [List.cons_append, hostPrefixAt]
      simp only [subLog] at hle
      rw [ih k hk hle]

theorem hostPrefixAt_eq_take (nm : Nat) (L : List (HostEv Message)) (k : Nat) :
    ∃ m ≤ L.length, hostPrefixAt nm L k = L.take m := by
  induction L generalizing k with
  | nil => exact ⟨0, le_refl _, rfl⟩
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [hostPrefixAt]
      by_cases hn : n = nm
      · subst hn
        simp only [↓reduceIte]
        by_cases hk1 : k ≤ 1
        · exact ⟨0, Nat.zero_le _, by simp [hk1]⟩
        · simp only [hk1, ↓reduceIte]
          obtain ⟨m, hm, heq⟩ := ih (k - 1)
          exact ⟨m + 1, by simp; omega, by simp [heq]⟩
      · simp only [hn, ↓reduceIte]
        obtain ⟨m, hm, heq⟩ := ih k
        exact ⟨m + 1, by simp; omega, by simp [heq]⟩
    | _ =>
      simp only [hostPrefixAt]
      obtain ⟨m, hm, heq⟩ := ih k
      exact ⟨m + 1, by simp; omega, by simp [heq]⟩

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
          c.start.isReopened)
          (cs.map Inc.toConn))
  | [], _ => Iff.rfl
  | c :: rest, hp => by
    have hc : Inc.Finished cfgOf secret tolPpm cfg c ↔
        EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log)
          c.start.isReopened := by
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
        (∀ x ∈ tl, Fits p x) ∧ HostRules (tl.map (HostEv.conn nm)) cs := by
  constructor
  · rintro ⟨cs, recs, rules⟩
    have h := recs nm ((mem_names_conn hne).mpr rfl)
    rw [subLog_conn] at h
    obtain ⟨hall, r, f⟩ := reads_of_recReads hnet hne hp h
    exact ⟨cs, hall, r, f, rules⟩
  · rintro ⟨cs, hall, r, f, rules⟩
    refine ⟨cs, fun n hn => ?_, rules⟩
    rw [(mem_names_conn hne).mp hn, subLog_conn]
    exact recReads_of_reads hnet hp hall r f

/-- The same for finished logs. -/
theorem finished_one_record_iff {nm : Nat} {tl : List (Tagged Message)} {p : Pair Address}
    {net : Network} (hnet : network p = some net) (hne : tl ≠ [])
    (hp : ∀ x ∈ tl, x.pair = some p) :
    (form Message cfgOf secret tolPpm cfg).Finished (tl.map (HostEv.conn nm)) ↔
      ∃ cs : Nat → List (Inc Message), (∀ c ∈ cs nm, c.pair = p) ∧
        Reads cfgOf secret net tolPpm cfg (tl.map Tagged.ev) ((cs nm).map Inc.toConn) ∧
        (∀ c ∈ cs nm, AckDeadlinesOk c.agreed c.proto) ∧
        AllLive (fun c => EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log)
          c.start.isReopened)
          ((cs nm).map Inc.toConn) ∧
        (∀ x ∈ tl, Fits p x) ∧ HostRules (tl.map (HostEv.conn nm)) cs := by
  constructor
  · rintro ⟨cs, ⟨recs, rules⟩, hack, live⟩
    have h := recs nm ((mem_names_conn hne).mpr rfl)
    rw [subLog_conn] at h
    obtain ⟨hall, r, f⟩ := reads_of_recReads hnet hne hp h
    exact ⟨cs, hall, r, hack nm ((mem_names_conn hne).mpr rfl),
      (incLive_iff hnet _ hall).mp (live nm ((mem_names_conn hne).mpr rfl)),
      f, rules⟩
  · rintro ⟨cs, hall, r, hack, live, f, rules⟩
    refine ⟨cs, ⟨fun n hn => ?_, rules⟩, fun n hn => ?_, fun n hn => ?_⟩
    · rw [(mem_names_conn hne).mp hn, subLog_conn]
      exact recReads_of_reads hnet hp hall r f
    · rw [(mem_names_conn hne).mp hn]
      exact hack
    · rw [(mem_names_conn hne).mp hn]
      exact (incLive_iff hnet _ hall).mpr live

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
  | .discarded .. :: rest, h | .refused .. :: rest, h => by
    simp only [names] at h
    simp only [subLog]
    exact subLog_ne_nil rest h

/-- In an allowed host log, the events of a record all naming one pair
`p` are allowed by the connection form over `p`'s IP layer. -/
theorem allowed_record {log : List (HostEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Allowed log) {nm : Nat} (hn : nm ∈ names log)
    {p : Pair Address} {net : Network} (hnet : network p = some net)
    (hp : ∀ x ∈ subLog nm log, x.pair = some p) :
    (TcpProtoSpec.form Message cfgOf secret net tolPpm cfg).Allowed
      ((subLog nm log).map Tagged.ev) := by
  obtain ⟨cs, recs, -⟩ := h
  exact ((record_iff_form hnet (subLog_ne_nil log hn) hp).mp ⟨cs nm, recs nm hn⟩).1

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
