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

/-- The IP version of an address. -/
def addressVersion : Address → IpVersion
  | .v4 _ => .v4
  | .v6 _ => .v6

/-- The IP layer of a socket pair: its local address is the `Network`'s
source (`Network.localAddress`), its remote address the destination. None
when the two addresses are of different IP versions. -/
def network (p : Pair Address) : Option Network :=
  match p.localSocket.address, p.remoteSocket.address with
  | .v4 l, .v4 r => some (.ipv4 l r)
  | .v6 l, .v6 r => some (.ipv6 l r)
  | _, _ => none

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

/-- Whether an address is an IPv4-mapped IPv6 address (`::ffff:0:0/96`,
RFC 4291 section 2.5.5.2). -/
def mappedSource : AddressesRoutes.Address → Bool
  | .v4 _ => false
  | .v6 bits => decide (bits.toNat / 2 ^ 32 = 0xffff)

/-- Why a host silently drops a segment without opening or replying. -/
inductive DropCause where
  /-- A bare `<SYN>` from an IPv4-mapped IPv6 source (`::ffff:0:0/96`). -/
  | mappedSyn
  deriving DecidableEq, Repr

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
  in LISTEN: answered with a cookie <SYN,ACK> and no record (RFC 4987 §3.6).
  `diffserv` is the Diffserv field the answer has, that of the listener as it is
  now (`listenerDiffservAt`): while the answer waits, nothing the program does
  changes it. -/
  | cookie (t : Nat) (a : Arriving) (diffserv : Nat) (reply : Segment × Bytes)
  /-- An <ACK> that confirms a cookie while no record is in LISTEN: dropped
  with no reply. -/
  | cookieHeld (t : Nat) (a : Arriving)
  /-- A segment dropped without reply for a host-level rule (see `DropCause`). -/
  | dropped (t : Nat) (a : Arriving) (why : DropCause)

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
  source and destination addresses and its Diffserv field. No RFC names one for
  such a reset: it has that of the segment it answers, as in Linux
  (`tcp_v4_send_reset`, `tcp_v6_send_reset`). -/
  | reply (source destination : Address) (diffserv : Nat) (bytes : Bytes)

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
  | .cookie _ a _ _ | .cookieHeld _ a | .dropped _ a _ => [.segment a.source a.destination a.s]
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
    | some (_, bs) => [.reply a.destination a.source a.s.ip.diffserv bs]
    | none => []
  | .cookie _ a diffserv (_, bs) => [.reply a.destination a.source diffserv bs]
  | _ => []

def HostEv.time : HostEv Message → Option Nat
  | .conn _ x => x.ev.time
  | .closed t .. | .listen t .. | .ignored t _ | .discarded t .. | .refused t ..
  | .cookie t .. | .cookieHeld t _ | .dropped t .. => some t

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
def ListenLogged (x : Rx) (dropSynFin : Bool := false) : Prop :=
  x.d.action = .process ∧ ListenOpens x.arrival dropSynFin

/-- The listener setting of the record `nm` after the events `pre`: whether
the <SYN,ACK> its connection log would send to a new <SYN> carrying the
Timestamps option carries it too, as read from the calls before that SYN. -/
def tsForNewAt (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) : Bool :=
  match current (cs nm) (subLog nm pre).length with
  | some (c, log) => timestampOfferNow c.agreed (entries log)
  | none => false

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

/-- The matching listeners bound to the address the segment came for. -/
def boundListeners (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (pair : Pair Address) : List Nat :=
  (matchingListeners cs pre pair).filter fun nm =>
    (recordAt cs pre nm).listening.any fun l => l.takes pair ∧ l.address.isSome

/-- The matching live listener a segment goes to: one bound to the segment's
address before one bound to none, and of two alike the lowest `nm` (row order,
by the encoding of `tcpNameId`). RFC 9293 leaves both choices open.

* The bound one first: LINUX. `__inet_lookup_listener`
  (net/ipv4/inet_hashtables.c), and for IPv6 `inet6_lookup_listener`
  (net/ipv6/inet6_hashtables.c), look for a listener on the segment's address
  and only then for one on the unspecified address.
* Of two alike the lowest row: this TCP's own choice, not Linux, which refuses
  a second such listener or, with SO_REUSEPORT, picks by a hash. -/
def firstMatchingListener (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) (pair : Pair Address) : Option Nat :=
  (pickMin (boundListeners cs pre pair)).or (pickMin (matchingListeners cs pre pair))

/-- The records that keep the port of `pair` (`keptAt`). -/
def keepers (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (pair : Pair Address) :
    List Nat :=
  (names pre).eraseDups.filter fun nm => (keptAt cs pre nm).any (·.takes pair)

/-- The busy listener that a cookie answers for: of the records that keep the
port, one bound to the segment's address before one bound to none, and of two
alike the lowest `nm`, as for a listener that is free (`firstMatchingListener`). -/
def firstKeeper (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (pair : Pair Address) :
    Option Nat :=
  (pickMin ((keepers cs pre pair).filter fun nm => (keptAt cs pre nm).any (·.address.isSome))).or
    (pickMin (keepers cs pre pair))

/-- The Diffserv field of the listener whose connection the record `nm` has: the
last one the program set before that connection was synchronized, or `unset`
(RFC 9293 §3.9.1.9, MUST-48). What it sets later is for that connection alone, as
in Linux, where the listener is a socket of its own (`tcp_v4_send_synack`). -/
def listenerDiffservAt (unset : Nat) (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (nm : Nat) : Nat :=
  match current (cs nm) (subLog nm pre).length with
  | some (c, log) =>
    ((prefixes (entries log)).filterMap fun
      | (before, .user _ (.setDiffserv v)) =>
        if phase c.agreed (proj before) = .synchronized then none else some v
      | _ => none).getLast?.getD unset
  | none => unset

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
  | .cookie .. :: rest, k | .cookieHeld .. :: rest, k | .dropped .. :: rest, k =>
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
destination IP addresses of the quoted IP header (`e.quotedSource`,
`e.quotedDestination`, RFC 1122 §3.2.2), and source and destination TCP
ports from the quoted TCP header (`e.quoted`: bytes 0..3 per RFC 9293 §3.1).
Demultiplexing requires the ICMP type and code, the quoted TCP ports and
sequence number, a quoted IP family matching the error's, and for IPv4 a
quoted header length IHL x 4 for an IHL of 5 to 15 (RFC 791 §3.1); a quote
naming another length holds no header. -/
def icmpQuotedPair (e : IcmpError Message) : Option (Pair Address) :=
  if 2 ≤ e.messageLength ∧ 8 ≤ e.quoted.length ∧
      e.ipv6 = addressIpv6 e.quotedSource ∧ e.ipv6 = addressIpv6 e.quotedDestination ∧
      (e.ipv6 = true ∨ ipv4HeaderLengthOk e.quotedHeaderLength = true) then
    some ⟨⟨e.quotedSource, UInt16.ofNat (be16At e.quoted 0)⟩,
      ⟨e.quotedDestination, UInt16.ofNat (be16At e.quoted 2)⟩⟩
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
LISTEN what the record did meets `ListenOk` (`ListenLogged`), and it does not
come from an IPv4-mapped source (`DropCause.mappedSyn`); an ICMP error
delivered to a record quotes a TCP packet whose 4-tuple matches a live TCB
held by that record (RFC 9293 §3.9.2.2 MUST-54); octets a record dropped or
reset went to the TCB of their pair; a segment processed in CLOSED went there
by `Dispatch`, with the reply `ClosedOk` allows; a segment a record in LISTEN
ignored or answered went there by `Dispatch`, with an outcome `ListenOk`
allows; a segment discarded at ingress is one `Dispatch` lets the host
discard; octets dropped before any record have the error (`Received`); a
refused passive OPEN gives the local address it awaits. `mmsS` is MMS_S at
OPEN for each IP version, which a LISTEN reset reads (`noSendRoom`). -/
def EvOk (mmsS : IpVersion → Nat) (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (ev : HostEv Message) (dropSynFin : Bool := false)
    (cookies : Option Cookie.Keyed := none) : Prop :=
  match ev with
  | .conn nm x =>
    match x.ev, x.pair with
    | .entry (.received r _), some p =>
      ∃ w, Dispatch (held cs pre) (pairOf p r) r.arrival w ∧ Holds cs pre nm w ∧
        ∀ l, w = .listen l → ListenLogged r dropSynFin ∧ mappedSource p.remoteSocket.address = false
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
        ListenOk (mmsS (addressVersion a.destination)) (tsForNewAt cs pre nm) a.arrival (outcome reply)
          dropSynFin
  | .ignored _ a =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧ Dispatch (held cs pre) a.pair a.arrival .ignored
  | .discarded _ src dst s e =>
    s.ip.localAddress = dst ∧
      ∃ net, network ⟨⟨dst, (parseHeader s.bytes).dstPort⟩, ⟨src, (parseHeader s.bytes).srcPort⟩⟩ =
        some net ∧ Received net s.bytes (.drop e)
  | .refused _ l la _ => la = l.address
  | .cookie t a diffserv reply =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧ ReplyOk a (some reply) ∧
      discardsIngress a.arrival = false ∧ a.pair ∉ (held cs pre).tcbs ∧
      (∀ l ∈ (held cs pre).listening, ¬ l.takes a.pair) ∧
      (∃ k ∈ kept cs pre, k.takes a.pair) ∧
      ∃ k net, cookies = some k ∧ network a.pair = some net ∧
        Cookie.SynAckOk k.tag net k.mmsR t a.seg reply.1 ∧
        (firstKeeper cs pre a.pair).map (listenerDiffservAt k.diffserv cs pre) = some diffserv
  | .cookieHeld t a =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧
      discardsIngress a.arrival = false ∧ a.pair ∉ (held cs pre).tcbs ∧
      (∀ l ∈ (held cs pre).listening, ¬ l.takes a.pair) ∧
      (∃ k ∈ kept cs pre, k.takes a.pair) ∧
      ∃ k net, cookies = some k ∧ network a.pair = some net ∧
        (Cookie.confirms k.tag net t a.seg).isSome
  | .dropped _ a .mappedSyn =>
    a.s.ip.localAddress = a.destination ∧ a.Accepted ∧
      a.seg.header.flags.syn = true ∧ a.seg.header.flags.ack = false ∧
      a.seg.header.flags.rst = false ∧ a.seg.header.flags.fin = false ∧
      mappedSource a.source = true ∧
      ((∃ l, Dispatch (held cs pre) a.pair a.arrival (.listen l)) ∨
        (cookies.isSome = true ∧
          discardsIngress a.arrival = false ∧ a.pair ∉ (held cs pre).tcbs ∧
          (∀ l ∈ (held cs pre).listening, ¬ l.takes a.pair) ∧
          (∃ k ∈ kept cs pre, k.takes a.pair)))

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
return route) with the rebuilt segment, at the same local address. The remote
address is not an IPv4-mapped IPv6 address: a <SYN> from one opens nothing
(`DropCause.mappedSyn`). A rebuilt event occurs nowhere else. -/
def CookieOpensOk (cookies : Option Cookie.Tag) (log : List (HostEv Message))
    (cs : Nat → List (Inc Message)) : Prop :=
  (∀ i nm x r m, log[i]? = some (.conn nm x) → x.ev = .rebuilt (.received r m) →
    ∃ p tag net s sm y my peerMss irs localMss l,
      cookies = some tag ∧ network p = some net ∧ x.pair = some p ∧
      log[i + 1]? = some (.conn nm ⟨some p, none, .rebuilt (.sent s sm)⟩) ∧
      log[i + 2]? = some (.conn nm ⟨some p, none, .entry (.received y my)⟩) ∧
      r.t = y.t ∧ s.t = y.t ∧
      Cookie.confirms tag net y.t y.seg = some (peerMss, irs) ∧
      p ∉ (held cs (log.take i)).tcbs ∧
      Holds cs (log.take i) nm (.listen l) ∧ l.takes p ∧
      r.seg = Cookie.rebuiltSyn net y.seg irs peerMss ∧ r.d.action = .process ∧
      ListenOpens r.arrival ∧
      s.seg = Cookie.rebuiltSynAck net y.seg irs localMss ∧
      r.arrival = { y.arrival with segment := r.seg } ∧ m = my ∧
      mappedSource p.remoteSocket.address = false) ∧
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
def HostRules (mmsS : IpVersion → Nat) (log : List (HostEv Message)) (cs : Nat → List (Inc Message))
    (dropSynFin : Bool := false) (cookies : Option Cookie.Keyed := none) : Prop :=
  (∀ i e, log[i]? = some e → EvOk mmsS cs (log.take i) e dropSynFin cookies) ∧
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

/-- The receive buffer of one connection (RFC 9293 §3.8.6.2.2, RCV.BUFF): its octets, and the
window shift the host asks for with it (RFC 7323 §2.2). -/
structure ReceiveBuffer where
  octets : Nat
  shiftWanted : Nat

/-- What a host chooses: one value for all its connections in everything (`host`) but the receive
buffer, which each has of its own (`buffer`, by the connection's name). The receive buffer `host`
has is no connection's. -/
structure NamedConfig where
  host : LocalConfig
  buffer : Nat → ReceiveBuffer

/-- What the host chose for the connection `nm`. -/
def NamedConfig.of (config : NamedConfig) (nm : Nat) : LocalConfig :=
  { config.host with rcvBuff := (config.buffer nm).octets, rcvShiftWanted := (config.buffer nm).shiftWanted }

/-- A host whose connections all have the receive buffer that `config` says. -/
def NamedConfig.all (config : LocalConfig) : NamedConfig := ⟨config, fun _ => ⟨config.rcvBuff, config.rcvShiftWanted⟩⟩

@[simp] theorem NamedConfig.all_of (config : LocalConfig) (nm : Nat) : (NamedConfig.all config).of nm = config := rfl

/-- `cfgOf` as the connection `nm` reads it. -/
abbrev ownConfig {Secret : Type} (cfgOf : Secret → NamedConfig) (nm : Nat) : Secret → LocalConfig :=
  fun secret => (cfgOf secret).of nm

/-- The host's events `log` read with each record's events as the
connection logs `cs nm`, with host-supplied RFC 6191 Timestamps offer
observations (`hostStaleOffer`) tied to the exact first matching live listener
(`firstMatchingListener`, `tsForNewAt`) and host-supplied TIME-WAIT hand-off
observations (`hostHandedOff`) derived from completed `HandOffsOk` pairs. -/
def HostReads {Secret : Type} (cfgOf : Secret → NamedConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (log : List (HostEv Message)) (cs : Nat → List (Inc Message))
    (cookies : Option Cookie.Tag := none) : Prop :=
  (∀ nm ∈ names log, RecReads (ownConfig cfgOf nm) secret tolPpm cfg (subLog nm log) (cs nm)
    (hostStaleOffer log cs nm) (hostHandedOff log cs nm)) ∧
    HostRules (cfgOf secret).host.mmsSAtOpen log cs (cfgOf secret).host.dropListenSynFin
      (cookies.map fun tag => ⟨tag, (cfgOf secret).host.mmsR, cfg.diffserv⟩)

/-- `rfc/tcp` as core reads an RFC spec, for a whole TCP host: the endpoint
rules of every record's connection logs, and the host rules between them.
`cookies` is the keyed tag of a host that answers SYNs with SYN cookies
(RFC 4987 §3.6); with `none` no cookie event and no rebuilt entry is
allowed. -/
def form {Secret : Type} (Message : Type) (cfgOf : Secret → NamedConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (cookies : Option Cookie.Tag := none) :
    Rfc (HostEv Message) (Below Message) Up Above Down where
  Allowed log := ∃ cs, HostReads cfgOf secret tolPpm cfg log cs cookies
  Finished log := ∃ cs, HostReads cfgOf secret tolPpm cfg log cs cookies ∧
    (∀ nm ∈ names log, ∀ c ∈ cs nm, AckDeadlinesOk c.agreed c.proto) ∧
    ∀ nm ∈ names log, IncLive (fun c => Inc.Finished (ownConfig cfgOf nm) secret tolPpm cfg c
      (hostStaleOffer log cs nm c) (hostHandedOff log cs nm c)) (cs nm)
  below := HostEv.below
  above := HostEv.above
  up := HostEv.up
  down := HostEv.down
  time := HostEv.time

end HostForm

end TcpProtoSpec
