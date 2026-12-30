import RfcFormTcpHost
import RfcFormTcpCalls.Resolution
import TcpProtoSpec.WireRoundTrip

/-! # `rfc/tcp` read as core's `Rfc`, for a layer of calls

`RfcFormTcpHost.lean` reads `rfc/tcp` for a whole host (`HostForm.form`),
where an unmatched segment processed in CLOSED (`HostEv.closed`) or LISTEN
(`HostEv.listen`) carries its reset reply in the same event as the arriving
segment.

A layer of calls (`crates/base/core/src/layer.rs`, `LayerRfc.lean`) takes a datagram from
below in `arrive` (queueing any CLOSED/LISTEN or connection bad-ACK reset in
its owed-reset ring) and hands that reset down to IP in a later `prepare` +
`emit` (or drops it on IP's `SEND => result` refusal in `unsent`, RFC 1122
§3.4).

Just as `RfcFormLinkStation.lean` splits `rfc/link`'s ARP reception from its
queued reply without restating or weakening a single rule, `HostCalls.form`
reads `HostForm.form` for a layer of calls:

* `closedOwe` / `listenOwe`: take the arriving segment in CLOSED / LISTEN,
  validated by the exact `HostForm.form` rules (`Lookup.Dispatch`, `ClosedOk`,
  `ListenOk`, `ReplyOk`, `Received`, `Encodes`) via projection `toHostLog`,
  and push the owed reply onto `OwedState.replies` (matching `Tcp::owed`).
* `connRstOwe`: queue a connection-level `<RST>` (from an unacceptable ACK in
  `SYN-SENT` / `SYN-RECEIVED`) onto `OwedState.replies`.
* `abortOwe` + `flushAbort`: queue an `ABORT` `<RST>` in `OwedState.aborts`
  (matching per-row `Reset::Owed`), then move it onto `OwedState.replies` when
  `offer_reset` / `flush_row_reset` flushes the row.
* `sendReply` / `sendConnReply`: pop the oldest reset queued for its way
  from `OwedState.replies` (`takeOldestTo`) and hand it down to IP.
* `unsentReply` / `unsentConnReply`: IP answered such a reset's
  SEND with a refusal (`StackBoundary.SendRefusal`, RFC 1122 §3.4); pop it
  from `OwedState.replies`.
* `droppedReply`: the layer below answered `Sending::Later` for the oldest
  queued reset at the clock's ceiling (`2^64 - 2`), where no later time comes
  to send it; pop it from `OwedState.replies`. `owedStep` refuses it at any
  other time, so every `Allowed` log drops a reply only at the ceiling
  (`allowed_droppedReply_at_ceiling`).
* `unsentSeg`: IP answered a connection segment's SEND with a refusal
  (RFC 1122 §3.4); records the segment as `.sent` in `toHostLog` (lost on the
  way so RTO retransmits it) while emitting `down = [.conn ...]` and
  `below = [reason.below]`. Without `lost`, for want of a route or of the
  source address, it is not logged: it was not sent, SND.NXT stays (RFC 9293
  §3.8) and it is still to be sent when the host has a way for it again. A
  timer runs meanwhile (`TimerRunsWhileKept`), from a `.lowerDeferred`
  if from nothing else, so R2 ends a connection that never gets a way (RFC 9293
  §3.8.3 (c)).
* `pathLimited`: IP refused a connection segment's SEND as larger than it
  may send whole, naming the most transport octets it now takes: its MMS_S
  (RFC 9293 §3.7.1; RFC 1122 §3.3.3). When that limit lowers the
  connection's path limit, the connection tracks it (RFC 1191 §6.4, RFC 8201
  §5.4): recorded in `toHostLog` as IP's refusal (`.sizeRefusal`, an input)
  and then `.pathMtuReduced`, followed by the segment as `.sent` when it went
  as a lost segment (`lost`), and without it when the segment is chosen again
  at the new size, so SND.NXT stays (RFC 9293 §3.8). A size refusal whose
  limit lowers no path limit is a plain `unsentSeg` (`PathLimitOk`).
* `deferred`: the layer below answered `Sending::Later` for record `nm` at
  time `t` (`Layer::deferred`), or IP refused its segment for want of a route
  or of the source address (`unsentSeg` without `lost`); witnesses `AckDeferredBelow` without altering
  `Allowed` or permitting dropped ACKs.
* `queueReport` / `pullReport`: separate the moment a report is queued in
  `toHostLog` (preserving `rfc/tcp`'s `inResponse` verbatim) from the moment
  `Takes::pull` hands `.up (.user nm (.report r))` to the application;
  `Finished` requires `pendingReports log = some []`.
* `unmatchedIcmp`: an ICMP error from IP that matches no connection record
  (RFC 9293 §3.9.2.2: ignored when no TCB matches).
* `unmatchedPath`: a Path MTU / probe notice from IP that matches no
  connection record.
* `hostRefused`: a host-level user call refused before creating or touching a
  connection record (e.g. nonexistent/stale name or un-reusable slot).
* `localSetting`: an implementation-local per-connection tuning call
  (`R1Ms`, `Timestamps`, `Ecn`, `AckDelayMs`, `Cubic`,
  ignored hop limit `0`) with no `rfc/tcp` `UserCall` counterpart.
* `clockTick`: a pure `Own` host clock advance at time `t` with no wire, host,
  or user effect.
* `host`: any other `HostForm.HostEv` (all connection-record events,
  `discarded`, `ignored`, `refused`, and `closed`/`listen` with `reply = none`).

Every `Allowed` log of `HostCalls.form` projects directly to an `Allowed` log
of `HostForm.form` (`calls_allowed_projects_to_hostForm`), and every deferral-free
`Finished` log projects directly to a `Finished` log of `HostForm.form` with
every owed reply, abort reset, and pending report drained
(`calls_finished_no_defer_projects_to_hostForm`).
-/

open Machines

namespace TcpProtoSpec
namespace HostCalls

open HostForm

/-- What IP hands a TCP call layer: a segment or connection input of
`HostForm.Below`, an ICMP error (matched or unmatched), a Path MTU / probe
notice, or an IP `SEND => result` refusal (RFC 1122 §3.4). -/
inductive CallsBelow (Message : Type) where
  | host (b : HostForm.Below Message)
  | icmp (e : IcmpError Message)
  | pathNotice (source destination : Address) (tos mtu : Nat)
  | sendError (reason : StackBoundary.SendRefusal)
  | resolution (input : ResolutionInput)
  /-- IP refused a SEND larger than it may send whole, naming the most
  transport octets (TCP header and text) it takes for that unit: the path's
  MTU less the network header (RFC 1191 §6.4, RFC 8201 §5.4). -/
  | sizeRefusal (limit : Nat)

/-- IP's answer to a refused SEND (RFC 1122 §3.4): a refusal, or for a unit
too large to send whole the transport limit it names (RFC 1191 §6.4, RFC 8201
§5.4). -/
inductive IpRefusal where
  | refused (reason : StackBoundary.SendRefusal)
  | tooLarge (limit : Nat)
  /-- The local IPv6 address-resolution refusal that queues a soft error
  for a connection with reports enabled. It carries no received quote. -/
  | addressUnreachableReport
deriving DecidableEq

/-- The boundary item an `IpRefusal` crosses as. -/
def IpRefusal.below {Message : Type} : IpRefusal → CallsBelow Message
  | .refused reason => .sendError reason
  | .tooLarge limit => .sizeRefusal limit
  | .addressUnreachableReport => .sendError .addressUnreachable6

/-- Project a `HostForm.Below` item to `CallsBelow`, unifying matched and
unmatched ICMP errors under `CallsBelow.icmp` to match stateless `tcpReading`. -/
def hostBelowToCalls {Message : Type} : HostForm.Below Message → CallsBelow Message
  | .conn _ (.icmp e) => .icmp e
  | b => .host b

/-- An event of a TCP call layer. -/
inductive CallsEv (Message : Type) where
  /-- Any `HostForm.HostEv` that does not owe a deferred reset. -/
  | host (e : HostEv Message)
  /-- A segment processed in CLOSED whose `ClosedOk` reply is queued to send
  in a later `prepare`/`emit` call (RFC 9293 §3.10.7.1). -/
  | closedOwe (t : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
  /-- A segment processed in LISTEN whose `ListenOk` reset reply is queued to
  send in a later `prepare`/`emit` call (RFC 9293 §3.10.7.2). -/
  | listenOwe (t : Nat) (nm : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
  /-- A <SYN> for a port a live connection keeps, answered with a cookie
  <SYN,ACK> (`HostEv.cookie`, RFC 4987 §3.6) queued to send in a later
  `prepare`/`emit` call, as a CLOSED reset is. -/
  | cookieOwe (t : Nat) (a : Arriving) (diffserv : Nat) (reply : Segment) (bytes : Bytes)
  /-- A segment processed by a connection (`SYN-SENT` / `SYN-RECEIVED` bad ACK)
  whose `<RST>` reply is queued in `OwedState.replies` for a later `prepare`/`emit`
  (RFC 9293 §§3.10.7.3–3.10.7.4). -/
  | connRstOwe (t : Nat) (nm : Nat) (pair : Lookup.Pair Address) (x : Rx) (m : RecvMore)
      (tx : Tx) (more : SendMore)
  /-- An `ABORT` call on a connection whose `<RST>` is held on the row in
  `OwedState.aborts` until `flushAbort` moves it onto `OwedState.replies`
  (RFC 9293 §3.10.5). -/
  | abortOwe (t : Nat) (nm : Nat) (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)
  /-- A keep-alive timer expiry whose active `<RST>` is held on the row in
  `OwedState.aborts` until `flushAbort` moves it onto `OwedState.replies`,
  without an application `.abort` call. -/
  | keepAliveAbortOwe (t : Nat) (nm : Nat) (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)
  /-- Moving record `nm`'s per-row abort reset from `OwedState.aborts` onto the
  back of `OwedState.replies` (`offer_reset` / `flush_row_reset`). -/
  | flushAbort (t : Nat) (nm : Nat)
  /-- Emitting a queued CLOSED/LISTEN reset reply down to IP: the oldest reply
  on its way (`takeOldestTo`), as in the three events below. -/
  | sendReply (t : Nat) (a : Arriving) (diffserv : Nat) (reply : Segment) (bytes : Bytes)
  /-- Dropping a queued CLOSED/LISTEN reset reply after IP refused
  its SEND (RFC 1122 §3.4). -/
  | unsentReply (t : Nat) (a : Arriving) (diffserv : Nat) (reply : Segment) (bytes : Bytes)
      (reason : IpRefusal)
  /-- Emitting a queued connection `<RST>` down to IP. -/
  | sendConnReply (t : Nat) (source destination : Address) (tx : Tx) (more : SendMore)
  /-- Dropping a queued connection `<RST>` after IP refused its SEND
  (RFC 1122 §3.4). -/
  | unsentConnReply (t : Nat) (source destination : Address) (tx : Tx) (more : SendMore)
      (reason : IpRefusal)
  /-- The oldest queued reply (CLOSED/LISTEN or connection `<RST>`) dropped
  at the clock's ceiling after the layer below answered `Sending::Later` for
  it (`Tcp::deferred_chosen` at `now >= FAR - 1`): no later time comes to
  send it. `owedStep` takes it only at `t = 2^64 - 2`, the ceiling. -/
  | droppedReply (t : Nat)
  /-- A connection segment whose SEND IP refused (`Layer::unsent`, RFC 1122 §3.4):
  logged as `.sent` in `toHostLog` so RTO retransmits it. Without `lost` it is
  not logged, so it is still to be sent (`sizeRefusalOk` says when). -/
  | unsentSeg (nm : Nat) (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)
      (reason : IpRefusal) (lost : Bool)
  /-- A connection segment `tx`, the SEND IP refused as too large, naming the
  transport limit `limit` at time `t`: the largest transport-layer message
  IP now lets TCP send, its MMS_S (RFC 9293 §3.7.1: "Eff.snd.MSS =
  min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize"; RFC 1122 §3.3.3).
  When it lowers the connection's path limit (`PathLimitOk`) the connection
  tracks it (RFC 1191 §6.4: "The TCP layer must track the PMTU for the
  destination of a connection"; RFC 8201 §5.4), logged as
  IP's refusal `.sizeRefusal t limit`, the input it answers, then
  `.pathMtuReduced t limit`. With `lost` the segment is logged `.sent` after
  the reduction, lost on the way, as `unsentSeg` logs it; without it the segment is not
  sent: it is chosen again at the new size and SND.NXT stays (RFC 9293
  §3.8). -/
  | pathLimited (nm : Nat) (pair : Lookup.Pair Address) (t : Nat) (limit : Nat) (tx : Tx)
      (more : SendMore) (lost : Bool)
  /-- The lower layer answered `Sending::Later` for record `nm` at time `t`
  (`Layer::deferred`), or IP refused its segment and it was not lost (`unsentSeg`). -/
  | deferred (t : Nat) (nm : Nat)
  /-- Queueing an asynchronous upward report for record `nm` at its causing
  event (recorded in `toHostLog` immediately for `rfc/tcp`'s `inResponse`,
  and tracked in `pendingReports` until `pullReport` delivers it upward). -/
  | queueReport (nm : Nat) (t : Nat) (r : Report)
  /-- Passing negative advice to the IP layer when a segment reaches R1
  (RFC 9293 §3.8.3 (b), RFC 1122 §3.3.1.4; recorded in `toHostLog` without
  emitting a wire datagram). -/
  | negativeAdvice (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
  /-- Delivering a previously queued upward report for record `nm` to the
  application via `Takes::pull`. -/
  | pullReport (t : Nat) (nm : Nat) (r : Report)
  /-- An ICMP error from IP matching no connection record (RFC 9293 §3.9.2.2). -/
  | unmatchedIcmp (t : Nat) (e : IcmpError Message)
  /-- A Path MTU / probe notice from IP matching no connection record. -/
  | unmatchedPath (t : Nat) (source destination : Address) (tos mtu : Nat)
  /-- A host-level application call refused without creating or modifying a
  connection record (e.g. stale/nonexistent handle, out-of-range slot, or
  invalid remote address). -/
  | hostRefused (t : Nat) (ask : Above) (why : CallError)
  /-- The application relinquished this name. With `startsClose` the connection
  also receives the ordinary CLOSE (`ReleaseClosesOk`). -/
  | release (t : Nat) (nm : Nat) (startsClose : Bool)
  /-- An implementation-local per-connection tuning setting (`R1Ms`,
  `Timestamps`, `Ecn`, `AckDelayMs`, `Cubic`, or ignored
  hop limit `0`) accepted on record `nm`. -/
  | localSetting (t : Nat) (nm : Nat)
  /-- A pure `Own` host clock advance at time `t` (no wire, host, or user
  effect). -/
  | clockTick (t : Nat)
  /-- An upper-layer refusal of an asynchronous upcall (`Takes.refused`),
  taken without changing TCP's host state (matching `RfcFormUdp.Ev.upperRefusal`). -/
  | upperRefusal (t : Nat)
  /-- A local resolution callback and its report debts, kept outside the
  endpoint's received ICMP history. -/
  | resolution (event : ResolutionEvent)

variable {Message : Type}

/-- Project a call-layer event list directly into a `HostForm.HostEv` log. -/
def toHostLog : List (CallsEv Message) → List (HostEv Message)
  | [] => []
  | .host e :: rest => e :: toHostLog rest
  | .closedOwe t a r bs :: rest => .closed t a (some (r, bs)) :: toHostLog rest
  | .listenOwe t nm a r bs :: rest => .listen t nm a (some (r, bs)) :: toHostLog rest
  | .cookieOwe t a diffserv r bs :: rest => .cookie t a diffserv (r, bs) :: toHostLog rest
  | .connRstOwe _ nm pair x m tx more :: rest =>
      .conn nm ⟨some pair, none, .entry (.received x m)⟩ ::
      .conn nm ⟨some pair, none, .entry (.sent tx more)⟩ :: toHostLog rest
  | .abortOwe t nm pair tx more :: rest =>
      .conn nm ⟨some pair, none, .entry (.user t .abort)⟩ ::
      .conn nm ⟨some pair, none, .entry (.sent tx more)⟩ ::
      .conn nm ⟨some pair, none, .entry (.wire (.closed t .abort))⟩ :: toHostLog rest
  | .keepAliveAbortOwe t nm pair tx more :: rest =>
      .conn nm ⟨none, none, .entry (.keepAliveExpired t)⟩ ::
      .conn nm ⟨some pair, none, .entry (.sent { tx with t := t } more)⟩ ::
      .conn nm ⟨some pair, none, .entry (.wire (.closed t .abort))⟩ :: toHostLog rest
  | .flushAbort .. :: rest => toHostLog rest
  | .sendReply .. :: rest => toHostLog rest
  | .unsentReply .. :: rest => toHostLog rest
  | .sendConnReply .. :: rest => toHostLog rest
  | .unsentConnReply .. :: rest => toHostLog rest
  | .droppedReply _ :: rest => toHostLog rest
  | .unsentSeg nm pair tx more _ lost :: rest =>
      (if lost then [.conn nm ⟨some pair, none, .entry (.sent tx more)⟩] else []) ++ toHostLog rest
  | .pathLimited nm pair t limit tx more lost :: rest =>
      .conn nm ⟨some pair, none, .entry (.sizeRefusal t limit)⟩ ::
      .conn nm ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩ ::
      ((if lost then [.conn nm ⟨some pair, none, .entry (.sent tx more)⟩] else []) ++ toHostLog rest)
  | .deferred .. :: rest => toHostLog rest
  | .queueReport nm t r :: rest =>
      .conn nm ⟨none, none, .entry (.report t r)⟩ :: toHostLog rest
  | .negativeAdvice nm pair t :: rest =>
      .conn nm ⟨some pair, none, .entry (.negativeAdvice t)⟩ :: toHostLog rest
  | .pullReport .. :: rest => toHostLog rest
  | .unmatchedIcmp .. :: rest => toHostLog rest
  | .unmatchedPath .. :: rest => toHostLog rest
  | .hostRefused .. :: rest => toHostLog rest
  | .release t nm startsClose :: rest =>
      .conn nm ⟨none, none, .entry (.user t .release)⟩ ::
        ((if startsClose then [.conn nm ⟨none, none, .entry (.user t .close)⟩] else []) ++
          toHostLog rest)
  | .localSetting .. :: rest => toHostLog rest
  | .clockTick _ :: rest => toHostLog rest
  | .upperRefusal _ :: rest => toHostLog rest
  | .resolution _ :: rest => toHostLog rest

/-- A `HostEv` carries no bundled reply (deferred replies use `closedOwe` /
`listenOwe` + `sendReply` / `unsentReply`). -/
def noDeferredReply : HostEv Message → Bool
  | .closed _ _ (some _) => false
  | .listen _ _ _ (some _) => false
  | .cookie .. => false
  | _ => true

/-- A queued reset awaiting `prepare`/`emit` (or `unsent`): either a
CLOSED/LISTEN reply, with its Diffserv field, or a connection-level `<RST>`. -/
inductive QueuedReply where
  | reply (a : Arriving) (diffserv : Nat) (seg : Segment) (bytes : Bytes)
  | conn (source destination : Address) (tx : Tx) (more : SendMore)

/-- The way of a queued reply: this host's address, the address it goes to and its
Diffserv field. IP may have another next hop for each of the three: a route cache entry
has "(1) Local IP address (for a multihomed host) (2) Destination IP address (3)
Type(s)-of-Service" (RFC 1122 §3.3.1.3). It may also have to test one address of
this host again while another is in use (RFC 4862 §5.4). -/
def QueuedReply.way : QueuedReply → Address × Address × Nat
  | .reply a diffserv _ _ => (a.destination, a.source, diffserv)
  | .conn source destination _ more => (source, destination, more.diffserv)

/-- The oldest reply queued for `way`, of either kind, and the others in
their order. It may go before an older one on another way: RFC 4861
§7.2.2, "the sender MUST, for each neighbor, retain a small queue of packets
waiting for address resolution to complete"; for IPv4 RFC 1122 §2.3.2.2 (a
SHOULD, for "each set of packets destined to the same unresolved IP address")
and Linux (`__neigh_event_send`). Replies on one way keep their order; between
two ways, by one router or not, no order is promised. -/
def takeOldestTo (way : Address × Address × Nat) : List QueuedReply → Option (QueuedReply × List QueuedReply)
  | [] => none
  | reply :: rest =>
    if reply.way = way then some (reply, rest)
    else (takeOldestTo way rest).map fun (taken, left) => (taken, reply :: left)

/-- The pair a queued reply goes to, this host's socket first. -/
def QueuedReply.pair : QueuedReply → Lookup.Pair Address
  | .reply a _ _ _ => a.pair
  | .conn source destination tx _ =>
    ⟨⟨source, tx.seg.header.srcPort⟩, ⟨destination, tx.seg.header.dstPort⟩⟩

/-- A queued reply has the SYN flag. Of the replies TCP queues, only a SYN,ACK with a cookie (RFC 4987
section 3.6) has it. -/
def QueuedReply.syn : QueuedReply → Bool
  | .reply _ _ seg _ => seg.header.flags.syn
  | .conn _ _ tx _ => tx.seg.header.flags.syn

/-- Two-stage pending reset state matching `Tcp`:
* `replies`: the replies in the order they came to be owed, matching `Tcp::owed`
  (CLOSED/LISTEN replies, bad-ACK connection resets, and flushed abort resets).
* `aborts`: per-row abort resets held in `Conn::reset = Reset::Owed` until
  `flushAbort` moves them onto `replies`. -/
structure OwedState where
  replies : List QueuedReply
  aborts : List (Nat × QueuedReply)

def OwedState.empty : OwedState := ⟨[], []⟩

/-- Remove the first entry in `aborts` matching record `nm`. -/
def eraseFirstAbort (nm : Nat) : List (Nat × QueuedReply) → List (Nat × QueuedReply)
  | [] => []
  | p :: ps => if p.1 == nm then ps else p :: eraseFirstAbort nm ps

/-- Step the two-stage pending reset state across one call-layer event. Returns
`none` if a bundled reply appears inside `.host`, if `flushAbort` names no
pending abort reset, if `sendReply`/`unsentReply`/`sendConnReply`/`unsentConnReply`
does not match the oldest entry of `st.replies` on its way, or if
`droppedReply` finds no queued entry or comes at a time other than the clock's
ceiling `2^64 - 2`. -/
def owedStep (st : OwedState) : CallsEv Message → Option OwedState
  | .host e => if noDeferredReply e then some st else none
  | .closedOwe _ a r bs => some { st with replies := st.replies ++ [.reply a a.s.ip.diffserv r bs] }
  | .listenOwe _ _ a r bs => some { st with replies := st.replies ++ [.reply a a.s.ip.diffserv r bs] }
  | .cookieOwe _ a diffserv r bs => some { st with replies := st.replies ++ [.reply a diffserv r bs] }
  | .connRstOwe _ _ pair _ _ tx more =>
      some { st with replies := st.replies ++ [.conn pair.localSocket.address pair.remoteSocket.address tx more] }
  | .abortOwe _ nm pair tx more =>
      some { st with aborts := st.aborts ++ [(nm, .conn pair.localSocket.address pair.remoteSocket.address tx more)] }
  | .keepAliveAbortOwe t nm pair tx more =>
      some { st with aborts := st.aborts ++ [(nm, .conn pair.localSocket.address pair.remoteSocket.address { tx with t := t } more)] }
  | .flushAbort _ nm =>
    match st.aborts.find? (fun p => p.1 == nm) with
    | none => none
    | some (_, item) =>
      some { replies := st.replies ++ [item], aborts := eraseFirstAbort nm st.aborts }
  | .sendReply _ a diffserv r bs =>
    match takeOldestTo (a.destination, a.source, diffserv) st.replies with
    | some (.reply a' _ r' bs', rest) =>
      if a'.destination = a.destination ∧ a'.source = a.source ∧ r' = r ∧ bs' = bs then
        some { st with replies := rest }
      else none
    | _ => none
  | .unsentReply _ a diffserv r bs _ =>
    match takeOldestTo (a.destination, a.source, diffserv) st.replies with
    | some (.reply a' _ r' bs', rest) =>
      if a'.destination = a.destination ∧ a'.source = a.source ∧ r' = r ∧ bs' = bs then
        some { st with replies := rest }
      else none
    | _ => none
  | .sendConnReply _ src dst tx more =>
    match takeOldestTo (src, dst, more.diffserv) st.replies with
    | some (.conn src' dst' tx' more', rest) =>
      if src' = src ∧ dst' = dst ∧ tx'.seg = tx.seg ∧ tx'.bytes = tx.bytes ∧
         tx'.ect = tx.ect ∧ tx'.dontFragment = tx.dontFragment ∧
         more'.diffserv = more.diffserv ∧ more'.ttl = more.ttl then
        some { st with replies := rest }
      else none
    | _ => none
  | .unsentConnReply _ src dst tx more _ =>
    match takeOldestTo (src, dst, more.diffserv) st.replies with
    | some (.conn src' dst' tx' more', rest) =>
      if src' = src ∧ dst' = dst ∧ tx'.seg = tx.seg ∧ tx'.bytes = tx.bytes ∧
         tx'.ect = tx.ect ∧ tx'.dontFragment = tx.dontFragment ∧
         more'.diffserv = more.diffserv ∧ more'.ttl = more.ttl then
        some { st with replies := rest }
      else none
    | _ => none
  | .droppedReply t =>
    if t = 18446744073709551614 then
      match st.replies with
      | _ :: rest => some { st with replies := rest }
      | [] => none
    else none
  | .unsentSeg .. => some st
  | .pathLimited .. => some st
  | .deferred .. => some st
  | .queueReport .. => some st
  | .negativeAdvice .. => some st
  | .pullReport .. => some st
  | .unmatchedIcmp .. => some st
  | .unmatchedPath .. => some st
  | .hostRefused .. => some st
  | .release .. => some st
  | .localSetting .. => some st
  | .clockTick _ => some st
  | .upperRefusal _ => some st
  | .resolution _ => some st

/-- The pending reset state after `log`, starting from `st`. -/
def owedFrom (st : OwedState) : List (CallsEv Message) → Option OwedState
  | [] => some st
  | e :: rest =>
    match owedStep st e with
    | some st' => owedFrom st' rest
    | none => none

/-- The pending reset state after `log`, starting empty. -/
def owedState (log : List (CallsEv Message)) : Option OwedState :=
  owedFrom OwedState.empty log

/-! ## Pending asynchronous upward reports per record `nm` -/

/-- Whether two reports occupy the same coalescing per-row slot in `Conn::reports`
(`urgent`, `icmp`, `r1`, or `abandoned`, whose new total replaces the unpulled
one); close reports never coalesce. -/
def sameReportSlot : Report → Report → Bool
  | .urgent _, .urgent _ => true
  | .icmp _ _ _, .icmp _ _ _ => true
  | .excessiveRetransmission, .excessiveRetransmission => true
  | .abandoned _, .abandoned _ => true
  | _, _ => false

/-- Queue `(nm, r)` into `prs`, replacing any unpulled report in the same
per-row coalescing slot on `nm` (or appending if none). -/
def upsertReport (prs : List (Nat × Report)) (nm : Nat) (r : Report) : List (Nat × Report) :=
  let rec go : List (Nat × Report) → Bool × List (Nat × Report)
    | [] => (false, [])
    | (n, r') :: rest =>
      if n == nm && sameReportSlot r' r then
        (true, (nm, r) :: rest)
      else
        let (found, rest') := go rest
        (found, (n, r') :: rest')
  let (found, out) := go prs
  if found then out else out ++ [(nm, r)]

/-- Coalesce the local IPv6 soft error for each reported incarnation. -/
def recordResolutionReports (pending : List (Nat × Report)) (names : List Nat) :
    List (Nat × Report) :=
  names.foldl (fun reports nm => upsertReport reports nm (.icmp true 1 3)) pending

/-- Remove the first exact `(nm, r)` entry from `prs`, or `none` if absent. -/
def removeReport (nm : Nat) (r : Report) : List (Nat × Report) → Option (List (Nat × Report))
  | [] => none
  | (n, r') :: rest =>
    if n == nm && r' == r then some rest
    else (removeReport nm r rest).map ((n, r') :: ·)

/-- Step the pending-report multiset across one call-layer event. -/
def reportsStep (prs : List (Nat × Report)) : CallsEv Message → Option (List (Nat × Report))
  | .queueReport nm _ r => some (upsertReport prs nm r)
  | .unsentSeg nm _ _ _ .addressUnreachableReport true =>
    some (upsertReport prs nm (.icmp true 1 3))
  | .pullReport _ nm r => removeReport nm r prs
  | .resolution (.failed _ names) => some (recordResolutionReports prs names)
  | _ => some prs

/-- Pending upward reports after `log`, starting from `prs`. -/
def pendingReportsFrom (prs : List (Nat × Report)) :
    List (CallsEv Message) → Option (List (Nat × Report))
  | [] => some prs
  | e :: rest =>
    match reportsStep prs e with
    | some prs' => pendingReportsFrom prs' rest
    | none => none

/-- Pending upward reports after `log`, starting empty. -/
def pendingReports (log : List (CallsEv Message)) : Option (List (Nat × Report)) :=
  pendingReportsFrom [] log

/-! ## Lower-layer deferral vs 500 ms delayed-ACK deadline (`AckDeferredBelow`) -/

/- RFC 1122 section 2.3.2.2, verbatim:

            The link layer SHOULD save (rather than discard) at least
            one (the latest) packet of each set of packets destined to
            the same unresolved IP address, and transmit the saved
            packet when the address has been resolved.
-/

/- RFC 9293 §3.8.6.3, verbatim:

  A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
  should not be excessively delayed; in particular, the delay MUST be
  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
-/

/-- Environment fact: the layer below deferred transmission (`Sending::Later`,
logged as `CallsEv.deferred t_def nm`) for record `nm` inside the 500 ms
delayed-ACK window `[rx.t, rx.t + ackDelayMs)`. TCP attempted to emit the ACK
on time, and the lower layer (e.g. unresolved ARP/ND, RFC 1122 §2.3.2.2) held
transmission; the ACK remains owed and MUST still be sent in `Finished`
(`FinishedAckOkCalls`). -/
def AckDeferredBelow (log : List (CallsEv Message)) (nm : Nat) (rx : Rx) : Prop :=
  ∃ t_def, CallsEv.deferred t_def nm ∈ log ∧ rx.t ≤ t_def ∧ t_def < rx.t + ackDelayMs

/-- Call-layer `AckDeadlinesOk`: identical to `TcpProtoSpec.AckDeadlinesOk`
(RFC 9293 §3.8.6.3 MUST-40), except where `AckDeferredBelow` witnesses that the
lower layer deferred record `nm` inside `[rx.t, rx.t + ackDelayMs)`. -/
def AckDeadlinesOkCalls (log : List (CallsEv Message)) (nm : Nat) (a : Agreed)
    (tr : List Event) : Prop :=
  ∀ i j r, i < j → tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ e, tr[j]? = some e ∧ r.t + ackDelayMs ≤ e.time) →
    (∃ k t, i < k ∧ k < j ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
      acksRx a (tr.take i) r t = true) ∨
    AckDeferredBelow log nm r

/-- Call-layer finished ACK obligation: EVERY `needsAck` arrival MUST still be
acknowledged (or the connection ended) in `Finished` — `AckDeferredBelow` NEVER
permits dropping an ACK, only lifts the `< r.t + ackDelayMs` upper bound when
the lower layer deferred `nm` inside `[r.t, r.t + ackDelayMs)`. -/
def FinishedAckOkCalls (log : List (CallsEv Message)) (nm : Nat) (a : Agreed)
    (tr : List Event) : Prop :=
  ∀ i r, tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧
      (t.t < r.t + ackDelayMs ∨ AckDeferredBelow log nm r) ∧
      acksRx a (tr.take i) r t = true) ∨
    (∃ k e, i < k ∧ tr[k]? = some e ∧
      (e.time < r.t + ackDelayMs ∨ AckDeferredBelow log nm r) ∧
      ended (tr.take (k + 1)) = true)

/-- Call-layer finished condition for one incarnation `c` of record `nm`: exact
`EndpointFinished` with `AckDeadlinesOkCalls` / `FinishedAckOkCalls` in place
of raw `AckDeadlinesOk` / `< r.t + ackDelayMs`. Identical to `Inc.Finished`
whenever `log` contains no `CallsEv.deferred _ nm` event. -/
def IncFinishedCalls {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message)) (nm : Nat)
    (c : Inc Message) (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) : Prop :=
  ∃ net, network c.pair = some net ∧
    EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log) c.start.isReopened
      staleOffer handedOff (c.own.any Ev.isRebuilt) ∧
    AckDeadlinesOkCalls log nm c.agreed c.proto ∧
    owedReplies c.agreed c.proto = [] ∧
    pendingAbort c.agreed c.proto = false ∧
    FinishedAckOkCalls log nm c.agreed c.proto ∧
    (((lastAck c.agreed c.proto && ourFinAcked c.agreed c.proto) ||
      timeWait c.agreed c.proto) = true → ended c.proto = true) ∧
    NoPendingEndpointObligations cfg c.agreed (entries c.log) c.start.isReopened
      (c.own.any Ev.isRebuilt) ∧
    ((entries c.log).any Entry.closeCall = true →
      (ourFinSeq c.proto).isSome = true ∨ ended c.proto = true) ∧
    ((entries c.log).any Entry.abortCall = true → ended c.proto = true) ∧
    RetransmittedOnExpiry c.agreed (entries c.log) ∧
    ProbedOnExpiry c.agreed (entries c.log) ∧
    ActiveOpenSentOk net c.agreed (entries c.log)

/-! ## Boundary projections -/

def CallsEv.below : CallsEv Message → List (CallsBelow Message)
  | .host e => e.below.map hostBelowToCalls
  | .closedOwe _ a _ _ => [.host (.segment a.source a.destination a.s)]
  | .listenOwe _ _ a _ _ => [.host (.segment a.source a.destination a.s)]
  | .cookieOwe _ a _ _ _ => [.host (.segment a.source a.destination a.s)]
  | .connRstOwe _ _ pair x m _ _ =>
      [.host (.segment pair.remoteSocket.address pair.localSocket.address (x.input m))]
  | .abortOwe .. => []
  | .keepAliveAbortOwe .. => []
  | .flushAbort .. => []
  | .sendReply .. => []
  | .unsentReply _ _ _ _ _ reason => [reason.below]
  | .sendConnReply .. => []
  | .unsentConnReply _ _ _ _ _ reason => [reason.below]
  | .droppedReply _ => []
  | .unsentSeg _ _ _ _ reason _ => [reason.below]
  | .pathLimited _ _ _ limit _ _ _ => [.sizeRefusal limit]
  | .deferred .. => []
  | .queueReport .. => []
  | .negativeAdvice .. => []
  | .pullReport .. => []
  | .unmatchedIcmp _ e => [.icmp e]
  | .unmatchedPath _ src dst tos mtu => [.pathNotice src dst tos mtu]
  | .hostRefused .. => []
  | .release .. => []
  | .localSetting .. => []
  | .clockTick _ => []
  | .upperRefusal _ => []
  | .resolution event => [.resolution event.input]

def CallsEv.above : CallsEv Message → List Above
  | .host e => e.above
  | .abortOwe _ nm .. => [.call nm .abort]
  | .hostRefused _ ask _ => [ask]
  | .release _ nm _ => [.call nm .release]
  | .localSetting _ nm => [.call nm .setLocal]
  | .upperRefusal _ => [.call 0 .abort]
  | _ => []

def CallsEv.up : CallsEv Message → List Up
  | .host e => e.up
  | .abortOwe _ nm .. => [.user nm .taken]
  | .pullReport _ nm r => [.user nm (.report r)]
  | .hostRefused _ (.call nm _) why => [.user nm (.refused why)]
  | .hostRefused _ (.opens _ _) why => [.user 0 (.refused why)]
  | .release _ nm _ => [.user nm .taken]
  | .localSetting _ nm => [.user nm .taken]
  | _ => []

def CallsEv.down : CallsEv Message → List Down
  | .host e => e.down
  | .sendReply _ a diffserv _ bs => [.reply a.destination a.source diffserv bs]
  | .unsentReply _ a diffserv _ bs _ => [.reply a.destination a.source diffserv bs]
  | .sendConnReply _ src dst tx more =>
      [.conn src dst (.segment tx.bytes tx.ect tx.dontFragment more)]
  | .unsentConnReply _ src dst tx more _ =>
      [.conn src dst (.segment tx.bytes tx.ect tx.dontFragment more)]
  | .unsentSeg _ pair tx more _ _ =>
      [.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)]
  | .pathLimited _ pair _ _ tx more _ =>
      [.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)]
  | _ => []

def CallsEv.time : CallsEv Message → Option Nat
  | .host e => e.time
  | .unsentSeg _ _ tx _ _ _ => some tx.t
  | .pathLimited _ _ t _ _ _ _ => some t
  | .closedOwe t .. | .listenOwe t .. | .cookieOwe t .. | .connRstOwe t .. | .abortOwe t .. | .keepAliveAbortOwe t ..
  | .flushAbort t .. | .sendReply t .. | .unsentReply t ..
  | .sendConnReply t .. | .unsentConnReply t .. | .droppedReply t | .deferred t ..
  | .queueReport _ t _ | .negativeAdvice _ _ t | .pullReport t ..
  | .unmatchedIcmp t .. | .unmatchedPath t .. | .hostRefused t .. | .localSetting t ..
  | .release t ..
  | .clockTick t | .upperRefusal t => some t
  | .resolution _ => none

/-- Non-decreasing timestamps across the call-layer log. -/
def NonDecreasing (log : List (CallsEv Message)) : Prop :=
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) log

/-- A LISTEN SYN can require a reset when the connection it would set up has
no send room (`noSendRoom`, RFC 9293 §3.7.1: Eff.snd.MSS = min(SendMSS+20,
MMS_S) - TCPhdrsize - IPoptionsize), with MMS_S at OPEN for the arrival's IP
version (`mmsS`, as the LISTEN reply reads it in `HostForm.EvOk`) and
TCPhdrsize counting the Timestamps option when the listener that receives
the SYN offers it and the SYN carries it. -/
def listenSynNeedsReset (mmsS : IpVersion → Nat) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) (src dst : Address) (input : SegmentIn) : Prop :=
  ∃ s nm w,
    let a : Arriving := ⟨src, dst, input, s⟩
    input.ip.localAddress = dst ∧ a.Accepted ∧ s.isInitialSyn = true ∧
      s.header.flags.rst = false ∧ Lookup.Dispatch (held cs pre) a.pair a.arrival (.listen w) ∧
      Holds cs pre nm (.listen w) ∧
      noSendRoom (mmsS (addressVersion dst)) (tsUsedWith (tsForNewAt cs pre nm) s) s = true

/- RFC 9293 §3.10.7.3 (SYN-SENT STATE), verbatim:

      Fourth, check the SYN bit:

      -  This step should be reached only if the ACK is ok, or there is
         no ACK, and the segment did not contain a RST.

   RFC 9293 §3.7.1, verbatim:

   The maximum size of a segment that a TCP endpoint really sends, the
   "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
   (that reflects the available reassembly buffer size at the remote
   host, the EMTU_R [19]) and the largest transmission size permitted by
   the IP layer (EMTU_S [19]):

   Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize
-/

/-- An active-OPEN SYN-SENT connection that has not yet sent its initial `<SYN>`
(`Phase.start`, `activeOpen`) can require a reset on an incoming `<SYN>` when
the connection would have no send room (`noSendRoom`, RFC 9293 §3.10.7.3,
§3.7.1: Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize),
with MMS_S at OPEN for the connection's IP version (`mmsS`) and TCPhdrsize
counting the Timestamps option when the connection offers it and the `<SYN>`
carries it. -/
def synSentSynNeedsReset (mmsS : IpVersion → Nat) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) (src dst : Address) (input : SegmentIn) : Prop :=
  ∃ s nm c evs,
    let a : Arriving := ⟨src, dst, input, s⟩
    input.ip.localAddress = dst ∧ a.Accepted ∧ s.isInitialSyn = true ∧
      s.header.flags.rst = false ∧ nm ∈ names pre ∧
      current (cs nm) (subLog nm pre).length = some (c, evs) ∧
      ended (proj (entries evs)) = false ∧
      phase c.agreed (proj (entries evs)) = .start ∧ activeOpen evs = true ∧
      c.pair = a.pair ∧
      noSendRoom (mmsS (addressVersion dst)) (tsUsedWith (tsForNewAt cs pre nm) s) s = true

/- RFC 9293 §3.9.2.2, verbatim:

   TCP implementations MUST act on an ICMP error message passed up from
   the IP layer, directing it to the connection that created the error
   (MUST-54).  The necessary demultiplexing information can be found in
   the IP header contained within the ICMP message.
-/

/-- RFC 9293 §3.9.2.2 (MUST-54): an ICMP error passed up from IP that the
host sets aside as matching no connection record (`unmatchedIcmp`) quotes a
TCP packet whose 4-tuple (`icmpQuotedPair`) no TCB holds, under every reading
of the log before it. An error about a connection's own packet goes to that
connection (`HostForm.EvOk`), never aside. -/
def UnmatchedIcmpOk {Secret : Type} (cfgOf : Secret → NamedConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message))
    (cookies : Option Cookie.Tag) : Prop :=
  ∀ i t e, log[i]? = some (.unmatchedIcmp t e) → e.protocol = 6 →
    ∀ p, icmpQuotedPair e = some p →
      ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog (log.take i)) cs cookies →
        p ∉ (held cs (toHostLog (log.take i))).tcbs

/- RFC 5961 §7, verbatim:

  In order to alleviate multiple RSTs/SYNs from triggering multiple
  challenge ACKs, an ACK throttling mechanism is suggested as follows:

  1) The system administrator can configure the number of challenge
     ACKs that can be sent out in a given interval.  For example, in
     any 5 second window, no more than 10 challenge ACKs should be
     sent.

  2) The values for both the time and number of ACKs SHOULD be tunable
     by the system administrator to accommodate different perceived
     levels of threat and/or system resources.
-/

/-- The time of the arrival a host event logs, if a connection answered it
with a challenge ACK (`challengeAnswered`, read in the state of the
connection log the record was in when it arrived). -/
def hostChallengeAt (config : NamedConfig) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) : HostEv Message → Option Nat
  | .conn nm x =>
    match x.ev with
    | .entry (.received y _) =>
      match current (cs nm) (subLog nm pre).length with
      | some (c, evs) => if challengeAnswered (config.of nm) c.agreed (proj (entries evs)) y then some y.t else none
      | none => none
    | _ => none
  | _ => none

/-- RFC 5961 §7, the host-wide ACK throttle ("The system administrator can
configure the number of challenge ACKs that can be sent out in a given
interval"): a connection withholds a challenge ACK for the host's limit
(`RxDecision.hostThrottled`, which `ChallengeThrottleOk` lets stand in for
the connection's own count) only when the host has such a limit
(`LocalConfig.hostChallengeLimit = some (n, ms)`) and at least `n` arrivals,
on any of its connections, were answered with a challenge ACK less than
`ms` before it, under every reading of the log. Below that number the
challenge ACK of RFC 5961 §3.2 step 3 and §4.2 step 1 ("TCP MUST send an
acknowledgment") is sent, unless the connection's own limit applies. -/
def HostChallengeThrottleOk {Secret : Type} (cfgOf : Secret → NamedConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message))
    (cookies : Option Cookie.Tag) : Prop :=
  let hl := toHostLog log
  ∀ cs, HostReads cfgOf secret tolPpm cfg hl cs cookies →
    ∀ i nm x r m, hl[i]? = some (.conn nm x) → x.ev = .entry (.received r m) →
      r.d.hostThrottled = true →
      ∃ n ms, (cfgOf secret).host.hostChallengeLimit = some (n, ms) ∧
        n ≤ ((List.range i).filter fun j =>
          match hl[j]? with
          | some e =>
            match hostChallengeAt (cfgOf secret) cs (hl.take j) e with
            | some ty => decide (r.t < ty + ms)
            | none => false
          | none => false).length

/-- The IP version of a connection's pair. -/
def pairVersion (pair : Lookup.Pair Address) : IpVersion :=
  match pair.localSocket.address with
  | .v4 _ => .v4
  | .v6 _ => .v6

/-- What the smallest IPv4 device, 68 octets (RFC 791 3.2), leaves a segment
past the fixed IP and TCP headers. -/
def leastDeviceMss : Nat := 28

/-- Whether a transport limit `limit` IP names for record `nm` (pair `pair`)
lowers that connection's path limit after the host log `pre`, as `cs` reads
it: at least the fixed header and what the smallest device leaves
(`leastDeviceMss`) and below the connection's `pathLimit`. The floor of a
peer's MSS option (`minSendMss`) does not bound it: RFC 9293 3.7.1 (MUST-16)
takes "the largest transmission size permitted by the IP layer" as it is. -/
def lowersPath (config : NamedConfig) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) (nm : Nat) (pair : Lookup.Pair Address)
    (limit : Nat) : Bool :=
  match current (cs nm) (subLog nm pre).length with
  | some (_, evs) =>
    decide (fixedHeaderLen + leastDeviceMss ≤ limit ∧
      limit < pathLimit ((config.of nm).pathVersion (pairVersion pair)) (proj (entries evs)))
  | none => false

/-- A timer runs that R2 ends the connection by (RFC 9293 §3.8.3): the retransmission timer, for a segment that is
outstanding or was put off, or, while text or the FIN waits for the peer's closed window, the timer of the probes. That
one runs from the first probe on, also once the peer has answered it (§3.8.6.1). -/
def retryRuns (a : Agreed) (log : List (Entry Message)) : Bool :=
  (earliestRtoPosition a log).isSome || (windowWaits a log && (windowProbesAnswer a log).isSome)

/-- `retryRuns` for record `nm` after the host log `pre`, as `cs` reads it. -/
def timerRuns (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) : Bool :=
  (current (cs nm) (subLog nm pre).length).any fun (c, evs) => retryRuns c.agreed (entries evs)

/-- A size refusal `x` after the host log `pre`, as `cs` reads it, logged as
the path reduction exactly when its limit lowers the connection's path
limit. A segment IP refused is not lost only when the host had no route for it,
or refused its arguments, as it does while it does not send from the source
address: both can change at any time. -/
def sizeRefusalOk (config : NamedConfig) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) : CallsEv Message → Prop
  | .pathLimited nm pair _ limit _ _ _ => lowersPath config cs pre nm pair limit = true
  | .unsentSeg nm pair _ _ (.tooLarge limit) lost => lost = true ∧ lowersPath config cs pre nm pair limit = false
  | .unsentSeg _ _ _ _ reason false => reason = .refused .noRoute ∨ reason = .refused .arguments
  | _ => True

/-- A segment that IP refuses and the host keeps to be sent later is of a connection of the log, and that
connection's timer runs (`retryRuns`), so R2 ends a connection for which nothing changes (RFC 9293 §3.8.3). An ACK
alone needs no timer. -/
def TimerRunsWhileKept (cs : Nat → List (Inc Message)) (log : List (CallsEv Message)) : Prop :=
  ∀ (i nm : Nat) pair tx more reason, log[i]? = some (.unsentSeg nm pair tx more reason false) →
    nm ∈ names (toHostLog (log.take i)) ∧ (tx.seg.segLen = 0 ∨ timerRuns cs (toHostLog (log.take i)) nm = true)

/-- RFC 1191 §6.4 ("The TCP layer must track the PMTU for the destination
of a connection"), RFC 8201 §5.4, RFC 9293 §3.7.1 (MMS_S), RFC 1122 §3.3.3: a
size refusal whose limit lowers the connection's path limit is logged as a
path reduction (`pathLimited`), under every reading of the log before it; a
size refusal whose limit lowers none is a plain lost segment
(`unsentSeg … (.tooLarge limit) true`). -/
def PathLimitOk {Secret : Type} (cfgOf : Secret → NamedConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message))
    (cookies : Option Cookie.Tag) : Prop :=
  ∀ i x, log[i]? = some x →
    ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog (log.take i)) cs cookies →
      sizeRefusalOk (cfgOf secret) cs (toHostLog (log.take i)) x

/-- The host's row a local connection name is for: a name is a row and the
count of its OPENs (RFC 9293 §3.9.1.1, `tcpNameId`). -/
def nameRow (nm : Nat) : Nat := nm / 2 ^ 64

/-- RFC 2018 §5, RFC 6675 §4 (`SackedSkipOk`): no connection of the host sends again text its
peer has reported since the last retransmission timeout and the host holds, under every reading
of the log. `sackRuns nm` is the number of runs of reported text the connection `nm` has places for. -/
def HostSackedSkipOk {Secret : Type} (cfgOf : Secret → NamedConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (sackRuns : Nat → Nat) (log : List (CallsEv Message))
    (cookies : Option Cookie.Tag) : Prop :=
  ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies →
    ∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm, SackedSkipOk (sackRuns nm) c.agreed (entries c.log)

/-- The application gave the record of the events `log` up and did not open it
again: an event that gives it up (`Entry.discards`: its ABORT, its RELEASE, the
host's abort for resources), and no OPEN after it. -/
def RecordGivenUp (log : List (Tagged Message)) : Prop :=
  ∃ before x after, log = before ++ x :: after ∧
    (∃ e, x.ev = .entry e ∧ Entry.discards e = true) ∧ ∀ y ∈ after, y.ev.isOpen = false

/-- An OPEN in the log `pre` returned the name `nm` to the application. -/
def NameGiven (pre : List (CallsEv Message)) (nm : Nat) : Prop :=
  ∃ x ∈ subLog nm (toHostLog pre), x.ev.isOpen = true

/-- After the log `pre` the host may answer a RECEIVE on `nm` as a name it
does not hold: the name has no record, or its application gave the record up
(`RecordGivenUp`), or a later OPEN returned a name of the same row. -/
def NameGivenUp (pre : List (CallsEv Message)) (nm : Nat) : Prop :=
  nm ∈ names (toHostLog pre) →
    RecordGivenUp (subLog nm (toHostLog pre)) ∨
      ∃ nm', NameGiven pre nm' ∧ nameRow nm' = nameRow nm ∧ nm < nm'

/-- A RECEIVE the host refuses without asking a record (`hostRefused`) is on
a name given up, and is told that the connection does not exist. On every
other name the record answers, also once its connection ended (`RefusedOk`:
octets acknowledged are given first, then the end), so no octets are lost
behind a refusal of the host's. `settled i nm` says that `nm` was given up
before entry `i` by a call this log does not hold (a settled row). -/
def HostReceiveRefusedOk (log : List (CallsEv Message)) (settled : Nat → Nat → Prop) : Prop :=
  ∀ i t nm why, log[i]? = some (.hostRefused t (.call nm .receive) why) →
    why = .connectionDoesNotExist ∧
      (settled i nm ∨ NameGivenUp (log.take i) nm)

/-- A segment that could owe a stateless `<RST>` while the bounded owed-reset ring is full: unmatched CLOSED
ports, a LISTEN ACK or a LISTEN SYN with no send room, `SYN-SENT` / `SYN-RECEIVED` with ACK, or a TCB whose
close or timeout timer may close it on `tick`: the probes of a closed window that go unanswered end the
connection at R2 (RFC 9293 §3.8.3). -/
def MayOweReset {Secret Message : Type} (cfgOf : Secret → NamedConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (cookies : Option Cookie.Tag) (log : List (CallsEv Message)) (b : CallsBelow Message) : Prop :=
  match b with
  | .host (.segment src dst s) =>
      let hdr := parseHeader s.bytes
      ∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies ∧
        (((∀ p ∈ (held cs (toHostLog log)).tcbs,
            ¬ (p.localSocket.address = dst ∧ p.remoteSocket.address = src ∧
               p.localSocket.port = hdr.dstPort ∧ p.remoteSocket.port = hdr.srcPort)) ∧
          (∀ w ∈ (held cs (toHostLog log)).listening,
            ¬ (w.port = hdr.dstPort ∧ (w.address = none ∨ w.address = some dst)))) ∨
         ((hdr.flags.rst = false ∧ hdr.flags.ack = true ∧
           (∀ p ∈ (held cs (toHostLog log)).tcbs,
             ¬ (p.localSocket.address = dst ∧ p.remoteSocket.address = src ∧
                p.localSocket.port = hdr.dstPort ∧ p.remoteSocket.port = hdr.srcPort)) ∧
           ∃ w ∈ (held cs (toHostLog log)).listening,
             w.port = hdr.dstPort ∧ (w.address = none ∨ w.address = some dst)) ∨
          (listenSynNeedsReset (cfgOf secret).host.mmsSAtOpen cs (toHostLog log) src dst s ∨
           synSentSynNeedsReset (cfgOf secret).host.mmsSAtOpen cs (toHostLog log) src dst s)) ∨
         (hdr.flags.rst = false ∧
          ∃ nm ∈ names (toHostLog log), ∃ c evs,
            current (cs nm) (subLog nm (toHostLog log)).length = some (c, evs) ∧
            ended (proj (entries evs)) = false ∧
            c.pair.localSocket.address = dst ∧ c.pair.remoteSocket.address = src ∧
            c.pair.localSocket.port = hdr.dstPort ∧ c.pair.remoteSocket.port = hdr.srcPort ∧
            (((phase c.agreed (proj (entries evs)) = .synSent ∨
               phase c.agreed (proj (entries evs)) = .synReceived ∨
               (phase c.agreed (proj (entries evs)) = .start ∧ activeOpen evs = true)) ∧
              hdr.flags.ack = true) ∨
             timeWait c.agreed (proj (entries evs)) = true ∨
             (earliestRtoPosition c.agreed (entries evs)).isSome = true ∨
             (((userTimeoutNow (entries evs)).isSome = true ∨
                2 ≤ keepAlivesUnanswered c.agreed (entries evs)) ∧
              (keepAliveNow cfg (entries evs)).1 = true) ∨
             (finWait2 c.agreed (proj (entries evs)) = true ∧
              ∃ t, Entry.user t .release ∈ entries evs) ∨
             (windowWaits c.agreed (entries evs) = true ∧
              (windowProbes c.agreed (entries evs)).2.2.isSome = true))))
  | _ => False

/-- `b` is a SYN without ACK, one that asks to open, and `first` are resets owed for its pair that are not in the
queue of replies yet. They were due before it came: ABORT has the reset sent in the call (RFC 9293 3.10.5). An
answer that left before them would open a connection that the old reset may end. -/
def SynBehindResets {Message : Type} (log : List (CallsEv Message)) (b : CallsBelow Message) (st : OwedState)
    (first : List (Nat × QueuedReply)) : Prop :=
  owedState log = some st ∧ first ≠ [] ∧ first.Sublist st.aborts ∧ match b with
    | .host (.segment src dst s) =>
        let hdr := parseHeader s.bytes
        hdr.flags.syn = true ∧ hdr.flags.ack = false ∧ hdr.flags.rst = false ∧
          ∀ reset ∈ first, reset.2.pair = ⟨⟨dst, hdr.dstPort⟩, ⟨src, hdr.srcPort⟩⟩
    | _ => False

/-- RELEASE counts as CLOSE (RFC 9293 §3.10.4), as Linux's `close` of a socket.
An event that puts a RELEASE in the host log and no CLOSE with it, whatever its
constructor, is of a name with no live connection, or one on which the
application called CLOSE before, under every reading of the log before it.
ABORT ends the connection by itself (`AbortCallOk`). -/
def ReleaseClosesOk {Secret : Type} (cfgOf : Secret → NamedConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message))
    (cookies : Option Cookie.Tag) : Prop :=
  ∀ i e t nm x, log[i]? = some e → toHostLog [e] = [.conn nm x] → x.ev = .entry (.user t .release) →
    let before := toHostLog (log.take i)
    ∀ cs, HostReads cfgOf secret tolPpm cfg before cs cookies →
      ∀ c evs, current (cs nm) (subLog nm before).length = some (c, evs) →
        connectionLive c.agreed (entries evs) c.start.isReopened = true →
          (entries evs).any Entry.closeCall = true

/-- `rfc/tcp` read as core's `Rfc` for a whole TCP host in the call form:
* `Allowed` asks for one reading of the whole log that `HostForm.form` allows
  and in which the timer of each kept segment runs (`TimerRunsWhileKept`). A
  peer whose SYN names two Window Scales leaves open which one the host took,
  so not every reading need have the window that the host saw. `Allowed` keeps
  two-stage pending resets (`owedState`) and pending upward reports
  (`pendingReports`) exact, has non-decreasing times, loses no received
  octets behind a refusal (`HostReceiveRefusedOk`), and closes the connections
  its application releases (`ReleaseClosesOk`).
* `Finished` holds when in one such reading every live incarnation satisfies `IncFinishedCalls`
  (requiring every `needsAck` arrival acked within 500 ms unless witnessed by
  `AckDeferredBelow`), every owed reply and abort reset has been drained
  (`owedState log = some OwedState.empty`), and every queued upward report has
  been pulled (`pendingReports log = some []`).
* `controlOnly` covers the segments that TCP may leave when its queue of resets has no room: one that may
  owe a reset (`MayOweReset`), and a SYN behind resets of its pair that are not in the queue yet (`SynBehindResets`). -/
def form {Secret : Type} (Message : Type) (cfgOf : Secret → NamedConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (cookies : Option Cookie.Tag := none)
    (settled : Nat → Nat → Prop := fun _ _ => False) :
    Rfc (CallsEv Message) (CallsBelow Message) Up Above Down where
  Allowed log :=
    (∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies ∧ TimerRunsWhileKept cs log) ∧
    (∃ st, owedState log = some st) ∧
    (∃ prs, pendingReports log = some prs) ∧
    NonDecreasing log ∧
    UnmatchedIcmpOk cfgOf secret tolPpm cfg log cookies ∧
    HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies ∧
    PathLimitOk cfgOf secret tolPpm cfg log cookies ∧
    HostReceiveRefusedOk log settled ∧
    ReleaseClosesOk cfgOf secret tolPpm cfg log cookies
  Finished log :=
    (∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies ∧ TimerRunsWhileKept cs log ∧
      (∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm,
        AckDeadlinesOkCalls log nm c.agreed c.proto) ∧
      ∀ nm ∈ names (toHostLog log),
        IncLive (fun c => IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg log nm c
          (hostStaleOffer (toHostLog log) cs nm c) (hostHandedOff (toHostLog log) cs nm c)) (cs nm)) ∧
    owedState log = some OwedState.empty ∧
    pendingReports log = some [] ∧
    NonDecreasing log ∧
    UnmatchedIcmpOk cfgOf secret tolPpm cfg log cookies ∧
    HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies ∧
    PathLimitOk cfgOf secret tolPpm cfg log cookies ∧
    HostReceiveRefusedOk log settled ∧
    ReleaseClosesOk cfgOf secret tolPpm cfg log cookies
  below := CallsEv.below
  above := CallsEv.above
  up := CallsEv.up
  down := CallsEv.down
  time := CallsEv.time
  controlOnly log b := MayOweReset cfgOf secret tolPpm cfg cookies log b ∨ ∃ st first, SynBehindResets log b st first

/-- Collect the resolution operations without changing endpoint events. -/
def resolutions (log : List (CallsEv Message)) : List ResolutionEvent :=
  log.filterMap fun event => match event with
    | .resolution resolution => some resolution
    | _ => none

/-- TCP's call form when the lower layer delivers resolution callbacks.
The report queue can change only on a trace with the corresponding waits.
`sackRuns` is the number of places for runs of reported text that each connection
has (`HostSackedSkipOk`). -/
def formWithResolution {Secret : Type} (Message : Type) (cfgOf : Secret → NamedConfig)
    (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig) (sackRuns : Nat → Nat)
    (cookies : Option Cookie.Tag := none) (settled : Nat → Nat → Prop := fun _ _ => False) :
    Rfc (CallsEv Message) (CallsBelow Message) Up Above Down :=
  let base := form Message cfgOf secret tolPpm cfg cookies settled
  { base with
    Allowed := fun l => base.Allowed l ∧ (∃ waits, ResolutionTrace (resolutions l) waits) ∧
      HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns l cookies
    Finished := fun l => base.Finished l ∧ (∃ waits, ResolutionTrace (resolutions l) waits) ∧
      HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns l cookies }

end HostCalls
end TcpProtoSpec
