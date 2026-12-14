import RfcFormTcpHost
import TcpProtoSpec.WireRoundTrip

/-! # `rfc/tcp` read as core's `Rfc`, for a layer of calls

`RfcFormTcpHost.lean` reads `rfc/tcp` for a whole host (`HostForm.form`),
where an unmatched segment processed in CLOSED (`HostEv.closed`) or LISTEN
(`HostEv.listen`) carries its reset reply in the same event as the arriving
segment.

A layer of calls (`base/core/src/layer.rs`, `LayerRfc.lean`) takes a datagram from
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
* `sendReply` / `sendConnReply`: pop the oldest queued reset from
  `OwedState.replies` and hand it down to IP.
* `unsentReply` / `unsentConnReply`: IP answered the oldest queued reset's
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
  `below = [reason.below]`.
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
  time `t` (`Layer::deferred`); witnesses `AckDeferredBelow` without altering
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
deriving DecidableEq

/-- The boundary item an `IpRefusal` crosses as. -/
def IpRefusal.below {Message : Type} : IpRefusal → CallsBelow Message
  | .refused reason => .sendError reason
  | .tooLarge limit => .sizeRefusal limit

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
  | cookieOwe (t : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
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
  /-- Emitting the oldest queued CLOSED/LISTEN reset reply down to IP. -/
  | sendReply (t : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
  /-- Dropping the oldest queued CLOSED/LISTEN reset reply after IP refused
  its SEND (RFC 1122 §3.4). -/
  | unsentReply (t : Nat) (a : Arriving) (reply : Segment) (bytes : Bytes)
      (reason : IpRefusal)
  /-- Emitting the oldest queued connection `<RST>` down to IP. -/
  | sendConnReply (t : Nat) (source destination : Address) (tx : Tx) (more : SendMore)
  /-- Dropping the oldest queued connection `<RST>` after IP refused its SEND
  (RFC 1122 §3.4). -/
  | unsentConnReply (t : Nat) (source destination : Address) (tx : Tx) (more : SendMore)
      (reason : IpRefusal)
  /-- The oldest queued reply (CLOSED/LISTEN or connection `<RST>`) dropped
  at the clock's ceiling after the layer below answered `Sending::Later` for
  it (`Tcp::deferred_chosen` at `now >= FAR - 1`): no later time comes to
  send it. `owedStep` takes it only at `t = 2^64 - 2`, the ceiling. -/
  | droppedReply (t : Nat)
  /-- A connection segment whose SEND IP refused (`Layer::unsent`, RFC 1122 §3.4):
  logged as `.sent` in `toHostLog` so RTO retransmits it. -/
  | unsentSeg (nm : Nat) (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)
      (reason : IpRefusal)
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
  (`Layer::deferred`). -/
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
  /-- The application relinquished this name. An open send side also receives
  the ordinary CLOSE on this connection. -/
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

variable {Message : Type}

/-- Project a call-layer event list directly into a `HostForm.HostEv` log. -/
def toHostLog : List (CallsEv Message) → List (HostEv Message)
  | [] => []
  | .host e :: rest => e :: toHostLog rest
  | .closedOwe t a r bs :: rest => .closed t a (some (r, bs)) :: toHostLog rest
  | .listenOwe t nm a r bs :: rest => .listen t nm a (some (r, bs)) :: toHostLog rest
  | .cookieOwe t a r bs :: rest => .cookie t a (r, bs) :: toHostLog rest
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
  | .unsentSeg nm pair tx more _ :: rest =>
      .conn nm ⟨some pair, none, .entry (.sent tx more)⟩ :: toHostLog rest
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

theorem toHostLog_append (l₁ l₂ : List (CallsEv Message)) :
    toHostLog (l₁ ++ l₂) = toHostLog l₁ ++ toHostLog l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [toHostLog, ih, List.append_assoc]

/-- A `HostEv` carries no bundled reply (deferred replies use `closedOwe` /
`listenOwe` + `sendReply` / `unsentReply`). -/
def noDeferredReply : HostEv Message → Bool
  | .closed _ _ (some _) => false
  | .listen _ _ _ (some _) => false
  | .cookie .. => false
  | _ => true

/-- A queued reset awaiting `prepare`/`emit` (or `unsent`): either a
CLOSED/LISTEN reply or a connection-level `<RST>`. -/
inductive QueuedReply where
  | reply (a : Arriving) (seg : Segment) (bytes : Bytes)
  | conn (source destination : Address) (tx : Tx) (more : SendMore)

/-- Two-stage pending reset state matching `Tcp`:
* `replies`: FIFO ring matching `Tcp::owed` (CLOSED/LISTEN replies, bad-ACK
  connection resets, and flushed abort resets).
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
does not match the oldest queued entry of `st.replies`, or if `droppedReply`
finds no queued entry or comes at a time other than the clock's ceiling
`2^64 - 2`. -/
def owedStep (st : OwedState) : CallsEv Message → Option OwedState
  | .host e => if noDeferredReply e then some st else none
  | .closedOwe _ a r bs => some { st with replies := st.replies ++ [.reply a r bs] }
  | .listenOwe _ _ a r bs => some { st with replies := st.replies ++ [.reply a r bs] }
  | .cookieOwe _ a r bs => some { st with replies := st.replies ++ [.reply a r bs] }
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
  | .sendReply _ a r bs =>
    match st.replies with
    | .reply a' r' bs' :: rest =>
      if a'.destination = a.destination ∧ a'.source = a.source ∧ r' = r ∧ bs' = bs then
        some { st with replies := rest }
      else none
    | _ => none
  | .unsentReply _ a r bs _ =>
    match st.replies with
    | .reply a' r' bs' :: rest =>
      if a'.destination = a.destination ∧ a'.source = a.source ∧ r' = r ∧ bs' = bs then
        some { st with replies := rest }
      else none
    | _ => none
  | .sendConnReply _ src dst tx more =>
    match st.replies with
    | .conn src' dst' tx' more' :: rest =>
      if src' = src ∧ dst' = dst ∧ tx'.seg = tx.seg ∧ tx'.bytes = tx.bytes ∧
         tx'.ect = tx.ect ∧ tx'.dontFragment = tx.dontFragment ∧
         more'.diffserv = more.diffserv ∧ more'.ttl = more.ttl then
        some { st with replies := rest }
      else none
    | _ => none
  | .unsentConnReply _ src dst tx more _ =>
    match st.replies with
    | .conn src' dst' tx' more' :: rest =>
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

theorem owedFrom_append (st : OwedState) (l₁ l₂ : List (CallsEv Message)) :
    owedFrom st (l₁ ++ l₂) = (owedFrom st l₁).bind (fun st' => owedFrom st' l₂) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, owedFrom]
    cases hs : owedStep st e with
    | none => rfl
    | some st' => exact ih st'

theorem owedState_append (l suffix : List (CallsEv Message)) :
    owedState (l ++ suffix) = (owedState l).bind (fun st => owedFrom st suffix) :=
  owedFrom_append OwedState.empty l suffix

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

/-- Remove the first exact `(nm, r)` entry from `prs`, or `none` if absent. -/
def removeReport (nm : Nat) (r : Report) : List (Nat × Report) → Option (List (Nat × Report))
  | [] => none
  | (n, r') :: rest =>
    if n == nm && r' == r then some rest
    else (removeReport nm r rest).map ((n, r') :: ·)

/-- Step the pending-report multiset across one call-layer event. -/
def reportsStep (prs : List (Nat × Report)) : CallsEv Message → Option (List (Nat × Report))
  | .queueReport nm _ r => some (upsertReport prs nm r)
  | .pullReport _ nm r => removeReport nm r prs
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

theorem pendingReportsFrom_append (prs : List (Nat × Report)) (l₁ l₂ : List (CallsEv Message)) :
    pendingReportsFrom prs (l₁ ++ l₂) =
      (pendingReportsFrom prs l₁).bind (fun prs' => pendingReportsFrom prs' l₂) := by
  induction l₁ generalizing prs with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, pendingReportsFrom]
    cases hs : reportsStep prs e with
    | none => rfl
    | some prs' => exact ih prs'

theorem pendingReports_append (l suffix : List (CallsEv Message)) :
    pendingReports (l ++ suffix) =
      (pendingReports l).bind (fun prs => pendingReportsFrom prs suffix) :=
  pendingReportsFrom_append [] l suffix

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
    ActiveOpenSentOk net c.agreed (entries c.log)

/-! ## Boundary projections -/

def CallsEv.below : CallsEv Message → List (CallsBelow Message)
  | .host e => e.below.map hostBelowToCalls
  | .closedOwe _ a _ _ => [.host (.segment a.source a.destination a.s)]
  | .listenOwe _ _ a _ _ => [.host (.segment a.source a.destination a.s)]
  | .cookieOwe _ a _ _ => [.host (.segment a.source a.destination a.s)]
  | .connRstOwe _ _ pair x m _ _ =>
      [.host (.segment pair.remoteSocket.address pair.localSocket.address (x.input m))]
  | .abortOwe .. => []
  | .keepAliveAbortOwe .. => []
  | .flushAbort .. => []
  | .sendReply .. => []
  | .unsentReply _ _ _ _ reason => [reason.below]
  | .sendConnReply .. => []
  | .unsentConnReply _ _ _ _ _ reason => [reason.below]
  | .droppedReply _ => []
  | .unsentSeg _ _ _ _ reason => [reason.below]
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
  | .sendReply _ a _ bs => [.reply a.destination a.source bs]
  | .unsentReply _ a _ bs _ => [.reply a.destination a.source bs]
  | .sendConnReply _ src dst tx more =>
      [.conn src dst (.segment tx.bytes tx.ect tx.dontFragment more)]
  | .unsentConnReply _ src dst tx more _ =>
      [.conn src dst (.segment tx.bytes tx.ect tx.dontFragment more)]
  | .unsentSeg _ pair tx more _ =>
      [.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)]
  | .pathLimited _ pair _ _ tx more _ =>
      [.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)]
  | _ => []

def CallsEv.time : CallsEv Message → Option Nat
  | .host e => e.time
  | .unsentSeg _ _ tx _ _ => some tx.t
  | .pathLimited _ _ t _ _ _ _ => some t
  | .closedOwe t .. | .listenOwe t .. | .cookieOwe t .. | .connRstOwe t .. | .abortOwe t .. | .keepAliveAbortOwe t ..
  | .flushAbort t .. | .sendReply t .. | .unsentReply t ..
  | .sendConnReply t .. | .unsentConnReply t .. | .droppedReply t | .deferred t ..
  | .queueReport _ t _ | .negativeAdvice _ _ t | .pullReport t ..
  | .unmatchedIcmp t .. | .unmatchedPath t .. | .hostRefused t .. | .localSetting t ..
  | .release t ..
  | .clockTick t | .upperRefusal t => some t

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
def UnmatchedIcmpOk {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message))
    (cookies : Option Cookie.Tag) : Prop :=
  ∀ i t e, log[i]? = some (.unmatchedIcmp t e) → e.protocol = 6 →
    ∀ p, icmpQuotedPair e = some p →
      ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog (log.take i)) cs cookies →
        p ∉ (held cs (toHostLog (log.take i))).tcbs

theorem unmatchedIcmpOk_append {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (h : UnmatchedIcmpOk cfgOf secret tolPpm cfg l cookies)
    (hd : ∀ x ∈ d, ∀ t e, x ≠ .unmatchedIcmp t e) :
    UnmatchedIcmpOk cfgOf secret tolPpm cfg (l ++ d) cookies := by
  intro i t e hi hp p hq cs hr
  by_cases hlt : i < l.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact h i t e hi hp p hq cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    exact absurd rfl (hd _ (List.mem_of_getElem? hi) t e)

/-- A log with no `unmatchedIcmp` event meets `UnmatchedIcmpOk`. -/
theorem unmatchedIcmpOk_of_none {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (hd : ∀ x ∈ d, ∀ t e, x ≠ .unmatchedIcmp t e) :
    UnmatchedIcmpOk cfgOf secret tolPpm cfg d cookies := by
  have h := unmatchedIcmpOk_append (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
    (cfg := cfg) (l := []) (cookies := cookies) (fun i _ _ h => by simp at h) hd
  simpa using h

/-- RFC 9293 §3.9.2.2 (MUST-54), positive: before any connection record
exists no TCB holds any 4-tuple, so the host may set an ICMP error aside. -/
theorem rfc9293_3_9_2_2_unmatched_before_any_record {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag} (t : Nat) (e : IcmpError Message) :
    UnmatchedIcmpOk cfgOf secret tolPpm cfg [.unmatchedIcmp t e] cookies := by
  intro i t' e' hi _ p _ cs _
  match i with
  | 0 => simp [toHostLog, held, names]
  | i + 1 => simp at hi

/-- RFC 9293 §3.9.2.2 (MUST-54), negative: an ICMP error quoting a TCP
packet of a 4-tuple a TCB holds may not be set aside as unmatched; it must
go to that connection ("directing it to the connection that created the
error"). -/
theorem rfc9293_3_9_2_2_unmatched_with_tcb_rejected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    (pre : List (CallsEv Message)) (cs : Nat → List (Inc Message)) (t : Nat)
    (e : IcmpError Message) (p : Lookup.Pair Address)
    (hr : HostReads cfgOf secret tolPpm cfg (toHostLog pre) cs cookies)
    (hp : p ∈ (held cs (toHostLog pre)).tcbs) (h6 : e.protocol = 6)
    (hq : icmpQuotedPair e = some p) :
    ¬ UnmatchedIcmpOk cfgOf secret tolPpm cfg (pre ++ [.unmatchedIcmp t e]) cookies := by
  intro h
  have hi : (pre ++ [CallsEv.unmatchedIcmp t e])[pre.length]? = some (.unmatchedIcmp t e) := by
    simp
  have htake : (pre ++ [CallsEv.unmatchedIcmp t e]).take pre.length = pre := by simp
  have := h pre.length t e hi h6 p hq cs (by rw [htake]; exact hr)
  rw [htake] at this
  exact this hp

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
def hostChallengeAt (lcfg : LocalConfig) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) : HostEv Message → Option Nat
  | .conn nm x =>
    match x.ev with
    | .entry (.received y _) =>
      match current (cs nm) (subLog nm pre).length with
      | some (c, evs) => if challengeAnswered lcfg c.agreed (proj (entries evs)) y then some y.t else none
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
def HostChallengeThrottleOk {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message))
    (cookies : Option Cookie.Tag) : Prop :=
  let hl := toHostLog log
  ∀ cs, HostReads cfgOf secret tolPpm cfg hl cs cookies →
    ∀ i nm x r m, hl[i]? = some (.conn nm x) → x.ev = .entry (.received r m) →
      r.d.hostThrottled = true →
      ∃ n ms, (cfgOf secret).hostChallengeLimit = some (n, ms) ∧
        n ≤ ((List.range i).filter fun j =>
          match hl[j]? with
          | some e =>
            match hostChallengeAt (cfgOf secret) cs (hl.take j) e with
            | some ty => decide (r.t < ty + ms)
            | none => false
          | none => false).length

/-- A log whose host events withhold no challenge ACK for the host's limit
meets `HostChallengeThrottleOk`. -/
theorem hostChallengeThrottleOk_of_none {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (CallsEv Message)}
    (h : ∀ (i nm : Nat) (x : Tagged Message) (r : Rx) (m : RecvMore),
      (toHostLog log)[i]? = some (HostEv.conn nm x) → x.ev = Ev.entry (Entry.received r m) →
      r.d.hostThrottled = false) {cookies : Option Cookie.Tag} :
    HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies := by
  intro _ _ i nm x r m hi hx hth
  rw [h i nm x r m hi hx] at hth
  cases hth

/-- RFC 5961 §7, the weaker direction closed at the
host: when, under a reading of the log, fewer than the host's limit of
challenge ACKs went out on all its connections within the interval, an
arrival withheld for the host's limit is rejected ("TCP MUST send an
acknowledgment", RFC 5961 §3.2 step 3). -/
theorem coldaudit_row7_host_withheld_below_host_count_rejected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    (log : List (CallsEv Message)) (cs : Nat → List (Inc Message))
    (hr : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (i nm : Nat) (x : Tagged Message) (r : Rx) (m : RecvMore)
    (hi : (toHostLog log)[i]? = some (HostEv.conn nm x)) (hx : x.ev = Ev.entry (Entry.received r m))
    (hth : r.d.hostThrottled = true) (n ms : Nat)
    (hlim : (cfgOf secret).hostChallengeLimit = some (n, ms))
    (hfew : ((List.range i).filter fun j =>
        match (toHostLog log)[j]? with
        | some e =>
          match hostChallengeAt (cfgOf secret) cs ((toHostLog log).take j) e with
          | some ty => decide (r.t < ty + ms)
          | none => false
        | none => false).length < n) :
    ¬ HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies := by
  intro h
  obtain ⟨n', ms', hlim', hcount⟩ := h cs hr i nm x r m hi hx hth
  rw [hlim] at hlim'
  cases hlim'
  omega

/-- RFC 5961 §7: with no host-wide limit configured, no arrival may be
withheld for one, whatever the log. -/
theorem rfc5961_7_no_host_limit_no_host_withholding {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    (log : List (CallsEv Message)) (cs : Nat → List (Inc Message))
    (hr : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (i nm : Nat) (x : Tagged Message) (r : Rx) (m : RecvMore)
    (hi : (toHostLog log)[i]? = some (HostEv.conn nm x)) (hx : x.ev = Ev.entry (Entry.received r m))
    (hth : r.d.hostThrottled = true) (hnone : (cfgOf secret).hostChallengeLimit = none) :
    ¬ HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies := by
  intro h
  obtain ⟨n', ms', hlim', -⟩ := h cs hr i nm x r m hi hx hth
  rw [hnone] at hlim'
  cases hlim'

/-- The IP version of a connection's pair. -/
def pairVersion (pair : Lookup.Pair Address) : IpVersion :=
  match pair.localSocket.address with
  | .v4 _ => .v4
  | .v6 _ => .v6

/-- Whether a transport limit `limit` IP names for record `nm` (pair `pair`)
lowers that connection's path limit after the host log `pre`, as `cs` reads
it: at least the fixed header and the send MSS floor (`minSendMss`, see
`rfc/tcp/DEVIATIONS.md`) and below the connection's `pathLimit`. -/
def lowersPath (lcfg : LocalConfig) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) (nm : Nat) (pair : Lookup.Pair Address)
    (limit : Nat) : Bool :=
  match current (cs nm) (subLog nm pre).length with
  | some (_, evs) =>
    decide (fixedHeaderLen + minSendMss ≤ limit ∧
      limit < pathLimit (lcfg.pathVersion (pairVersion pair)) (proj (entries evs)))
  | none => false

/-- A size refusal `x` after the host log `pre`, as `cs` reads it, logged as
the path reduction exactly when its limit lowers the connection's path
limit. -/
def sizeRefusalOk (lcfg : LocalConfig) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) : CallsEv Message → Prop
  | .pathLimited nm pair _ limit _ _ _ => lowersPath lcfg cs pre nm pair limit = true
  | .unsentSeg nm pair _ _ (.tooLarge limit) => lowersPath lcfg cs pre nm pair limit = false
  | _ => True

/-- RFC 1191 §6.4 ("The TCP layer must track the PMTU for the destination
of a connection"), RFC 8201 §5.4, RFC 9293 §3.7.1 (MMS_S), RFC 1122 §3.3.3: a
size refusal whose limit lowers the connection's path limit is logged as a
path reduction (`pathLimited`), under every reading of the log before it; a
size refusal whose limit lowers none is a plain lost segment
(`unsentSeg … (.tooLarge limit)`). -/
def PathLimitOk {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message))
    (cookies : Option Cookie.Tag) : Prop :=
  ∀ i x, log[i]? = some x →
    ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog (log.take i)) cs cookies →
      sizeRefusalOk (cfgOf secret) cs (toHostLog (log.take i)) x

/-- An event that is no size refusal of a connection segment. -/
def CallsEv.sizeQuiet : CallsEv Message → Bool
  | .pathLimited .. => false
  | .unsentSeg _ _ _ _ (.tooLarge _) => false
  | _ => true

/-- An event that takes nothing from below is no size refusal. -/
theorem CallsEv.sizeQuiet_of_below_nil {e : CallsEv Message} (h : CallsEv.below e = []) :
    e.sizeQuiet = true := by
  cases e with
  | pathLimited => simp [CallsEv.below] at h
  | unsentSeg _ _ _ _ reason => cases reason <;> simp [CallsEv.below, IpRefusal.below] at h
  | _ => rfl

theorem sizeRefusalOk_of_quiet {lcfg : LocalConfig} {cs : Nat → List (Inc Message)}
    {pre : List (HostEv Message)} {x : CallsEv Message} (hx : x.sizeQuiet = true) :
    sizeRefusalOk lcfg cs pre x := by
  cases x with
  | pathLimited => simp [CallsEv.sizeQuiet] at hx
  | unsentSeg _ _ _ _ reason => cases reason <;> simp_all [CallsEv.sizeQuiet, sizeRefusalOk]
  | _ => trivial

/-- `PathLimitOk` extends by events each of which is a lawful size refusal
under every reading of every log before it. -/
theorem pathLimitOk_append_sized {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg l cookies)
    (hd : ∀ x ∈ d, ∀ (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)),
      sizeRefusalOk (cfgOf secret) cs pre x) :
    PathLimitOk cfgOf secret tolPpm cfg (l ++ d) cookies := by
  intro i x hi cs hr
  by_cases hlt : i < l.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact h i x hi cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    exact hd x (List.mem_of_getElem? hi) cs _

theorem pathLimitOk_append {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg l cookies)
    (hd : ∀ x ∈ d, x.sizeQuiet = true) :
    PathLimitOk cfgOf secret tolPpm cfg (l ++ d) cookies :=
  pathLimitOk_append_sized h fun x hx _ _ => sizeRefusalOk_of_quiet (hd x hx)

/-- `PathLimitOk` of a log holds of each prefix. -/
theorem pathLimitOk_prefix {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg (l ++ d) cookies) :
    PathLimitOk cfgOf secret tolPpm cfg l cookies := by
  intro i x hi cs hr
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  have hi' : (l ++ d)[i]? = some x := by rw [List.getElem?_append_left hlt]; exact hi
  have ht : (l ++ d).take i = l.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
  have := h i x hi' cs (by rwa [ht])
  rwa [ht] at this

/-- A size refusal's reading depends on the log before it only through
`lowersPath`. -/
theorem sizeRefusalOk_congr {lcfg : LocalConfig} {cs : Nat → List (Inc Message)}
    {p q : List (HostEv Message)} {x : CallsEv Message}
    (h : ∀ nm pair limit, lowersPath lcfg cs p nm pair limit = lowersPath lcfg cs q nm pair limit) :
    sizeRefusalOk lcfg cs p x ↔ sizeRefusalOk lcfg cs q x := by
  cases x with
  | pathLimited nm pair _ limit _ _ _ => simp only [sizeRefusalOk, h]
  | unsentSeg nm pair _ _ reason =>
    cases reason with
    | tooLarge limit => simp only [sizeRefusalOk, h]
    | refused _ => exact Iff.rfl
  | _ => exact Iff.rfl

/-- An event whose one host event is not a connection's is no size refusal. -/
theorem CallsEv.sizeQuiet_of_hostLog_nonConn {e : CallsEv Message} {he : HostEv Message}
    (h : toHostLog [e] = [he]) (hnc : ∀ nm x, he ≠ .conn nm x) : e.sizeQuiet = true := by
  cases e with
  | pathLimited _ _ _ _ _ _ lost =>
    exfalso
    cases lost <;> simp [toHostLog] at h
  | unsentSeg _ _ _ _ _ =>
    exfalso
    simp [toHostLog] at h
    exact hnc _ _ h.symm
  | _ => rfl

/-- An event with no host event is no size refusal. -/
theorem CallsEv.sizeQuiet_of_hostless {e : CallsEv Message} (h : toHostLog [e] = []) :
    e.sizeQuiet = true := by
  cases e with
  | pathLimited _ _ _ _ _ _ lost => cases lost <;> simp [toHostLog] at h
  | unsentSeg _ _ _ _ reason => simp [toHostLog] at h
  | _ => rfl

/-- `PathLimitOk` holds across an event with no host event. -/
theorem pathLimitOk_insert_hostless {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l m : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    {e : CallsEv Message} (hostless : toHostLog [e] = []) :
    PathLimitOk cfgOf secret tolPpm cfg (l ++ [e] ++ m) cookies ↔
      PathLimitOk cfgOf secret tolPpm cfg (l ++ m) cookies := by
  have quietE := CallsEv.sizeQuiet_of_hostless hostless
  have quietTrue : ∀ x : CallsEv Message, x.sizeQuiet = true →
      ∀ (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)),
      sizeRefusalOk (cfgOf secret) cs pre x := fun x hx cs pre => sizeRefusalOk_of_quiet hx
  have tk : ∀ (a r : List (CallsEv Message)) (j : Nat), (a ++ r).take (a.length + j) = a ++ r.take j := by
    intro a r j
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have hostAfter : ∀ k, toHostLog ((l ++ [e] ++ m).take (l.length + 1 + k)) =
      toHostLog ((l ++ m).take (l.length + k)) := by
    intro k
    have h1 : (l ++ [e] ++ m).take (l.length + 1 + k) = l ++ ([e] ++ m.take k) := by
      rw [List.append_assoc, Nat.add_assoc, tk]
      exact congrArg (l ++ ·) (tk [e] m k)
    rw [h1, tk, toHostLog_append, toHostLog_append, toHostLog_append, hostless, List.nil_append]
  constructor
  · intro h i x hi cs hr
    by_cases hlt : i < l.length
    · have hi' : (l ++ [e] ++ m)[i]? = some x := by
        rw [List.append_assoc, List.getElem?_append_left hlt]
        rwa [List.getElem?_append_left hlt] at hi
      have ht : (l ++ [e] ++ m).take i = (l ++ m).take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.le_of_lt hlt)]
      have := h i x hi' cs (by rwa [ht])
      rwa [ht] at this
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
      have hi' : (l ++ [e] ++ m)[l.length + 1 + k]? = some x := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by simp; omega)]
        rw [List.getElem?_append_right (by omega)] at hi
        simpa [show l.length + 1 + k - l.length - 1 = k by omega,
          show l.length + k - l.length = k by omega] using hi
      have := h (l.length + 1 + k) x hi' cs (by rwa [hostAfter])
      rwa [hostAfter] at this
  · intro h i x hi cs hr
    by_cases hlt : i < l.length
    · have hi' : (l ++ m)[i]? = some x := by
        rw [List.getElem?_append_left hlt]
        rwa [List.append_assoc, List.getElem?_append_left hlt] at hi
      have ht : (l ++ [e] ++ m).take i = (l ++ m).take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.le_of_lt hlt)]
      have := h i x hi' cs (by rwa [← ht])
      rwa [← ht] at this
    · by_cases heq : i = l.length
      · subst heq
        have : x = e := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hi
          simpa using hi.symm
        subst this
        exact quietTrue _ quietE _ _
      · obtain ⟨k, rfl⟩ : ∃ k, i = l.length + 1 + k := ⟨i - l.length - 1, by omega⟩
        have hi' : (l ++ m)[l.length + k]? = some x := by
          rw [List.getElem?_append_right (by omega)]
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_right (by simp; omega)] at hi
          simpa [show l.length + 1 + k - l.length - 1 = k by omega,
            show l.length + k - l.length = k by omega] using hi
        have := h (l.length + k) x hi' cs (by rwa [← hostAfter])
        rwa [← hostAfter] at this

/-- Each event of `d` is no size refusal, for a concrete `d`. -/
macro "size_quiet" : tactic =>
  `(tactic| first
    | (simp (config := { zetaDelta := true, decide := true })
        [CallsEv.sizeQuiet, apply_ite CallsEv.sizeQuiet]; done)
    | (intro x hx; cases x <;> first | rfl | (simp_all [CallsEv.sizeQuiet]; done) |
        (rename_i reason; cases reason <;> first | rfl | (simp_all [CallsEv.sizeQuiet]; done))))

/-- Events none of which is a size refusal are lawful under every reading. -/
theorem sized_of_quiet {lcfg : LocalConfig} {es : List (CallsEv Message)}
    (h : ∀ e ∈ es, e.sizeQuiet = true) :
    ∀ e ∈ es, ∀ (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)),
      sizeRefusalOk lcfg cs pre e :=
  fun e he _ _ => sizeRefusalOk_of_quiet (h e he)

macro "size_ok" : tactic => `(tactic| (apply sized_of_quiet; size_quiet))

/-- A log with no size refusal meets `PathLimitOk`. -/
theorem pathLimitOk_of_quiet {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (hd : ∀ x ∈ d, x.sizeQuiet = true) :
    PathLimitOk cfgOf secret tolPpm cfg d cookies := by
  have h := pathLimitOk_append (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
    (cfg := cfg) (l := []) (cookies := cookies) (fun i _ h => by simp at h) hd
  simpa using h

/-- `rfc/tcp` read as core's `Rfc` for a whole TCP host in the call form:
* `Allowed` projects directly to `HostForm.form.Allowed (toHostLog log)` (100%
  unchanged safety rules), keeps two-stage pending resets (`owedState`) and
  pending upward reports (`pendingReports`) exact, and has non-decreasing times.
* `Finished` holds when every live incarnation satisfies `IncFinishedCalls`
  (requiring every `needsAck` arrival acked within 500 ms unless witnessed by
  `AckDeferredBelow`), every owed reply and abort reset has been drained
  (`owedState log = some OwedState.empty`), and every queued upward report has
  been pulled (`pendingReports log = some []`).
* `controlOnly` covers segments that could owe a stateless `<RST>` while the
  bounded owed-reset ring is full: unmatched CLOSED ports, a LISTEN ACK or a
  LISTEN SYN with no send room, `SYN-SENT` / `SYN-RECEIVED` with ACK, or a TCB
  whose close or timeout timer may close it on `tick`. -/
def form {Secret : Type} (Message : Type) (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (cookies : Option Cookie.Tag := none) :
    Rfc (CallsEv Message) (CallsBelow Message) Up Above Down where
  Allowed log :=
    (HostForm.form Message cfgOf secret tolPpm cfg cookies).Allowed (toHostLog log) ∧
    (∃ st, owedState log = some st) ∧
    (∃ prs, pendingReports log = some prs) ∧
    NonDecreasing log ∧
    UnmatchedIcmpOk cfgOf secret tolPpm cfg log cookies ∧
    HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies ∧
    PathLimitOk cfgOf secret tolPpm cfg log cookies
  Finished log :=
    (∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies ∧
      (∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm,
        AckDeadlinesOkCalls log nm c.agreed c.proto) ∧
      ∀ nm ∈ names (toHostLog log),
        IncLive (fun c => IncFinishedCalls cfgOf secret tolPpm cfg log nm c
          (hostStaleOffer (toHostLog log) cs nm c) (hostHandedOff (toHostLog log) cs nm c)) (cs nm)) ∧
    owedState log = some OwedState.empty ∧
    pendingReports log = some [] ∧
    NonDecreasing log ∧
    UnmatchedIcmpOk cfgOf secret tolPpm cfg log cookies ∧
    HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies ∧
    PathLimitOk cfgOf secret tolPpm cfg log cookies
  below := CallsEv.below
  above := CallsEv.above
  up := CallsEv.up
  down := CallsEv.down
  time := CallsEv.time
  controlOnly log b := match b with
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
            (listenSynNeedsReset (cfgOf secret).mmsSAtOpen cs (toHostLog log) src dst s ∨
             synSentSynNeedsReset (cfgOf secret).mmsSAtOpen cs (toHostLog log) src dst s)) ∨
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
                  2 ≤ keepAlivesUnanswered c.agreed (proj (entries evs))) ∧
                (keepAliveNow cfg (entries evs)).1 = true) ∨
               (finWait2 c.agreed (proj (entries evs)) = true ∧
                ∃ t, Entry.user t .release ∈ entries evs))))
    | _ => False

/-! ## Bridge theorems back to `HostForm.form` -/

section Bridge

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

theorem controlOnly_of_listenSynNeedsReset {cookies : Option Cookie.Tag} {log : List (CallsEv Message)}
    {cs : Nat → List (Inc Message)} {src dst : Address} {input : SegmentIn}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (needsReset : listenSynNeedsReset (cfgOf secret).mmsSAtOpen cs (toHostLog log) src dst input) :
    (form Message cfgOf secret tolPpm cfg cookies).controlOnly log (.host (.segment src dst input)) :=
  ⟨cs, reads, Or.inr (Or.inl (Or.inr (Or.inl needsReset)))⟩

theorem controlOnly_of_synSentSynNeedsReset {cookies : Option Cookie.Tag} {log : List (CallsEv Message)}
    {cs : Nat → List (Inc Message)} {src dst : Address} {input : SegmentIn}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (needsReset : synSentSynNeedsReset (cfgOf secret).mmsSAtOpen cs (toHostLog log) src dst input) :
    (form Message cfgOf secret tolPpm cfg cookies).controlOnly log (.host (.segment src dst input)) :=
  ⟨cs, reads, Or.inr (Or.inl (Or.inr (Or.inr needsReset)))⟩

/-- Every `Allowed` log of `HostCalls.form` projects directly to an `Allowed`
log of `HostForm.form`. -/
theorem calls_allowed_projects_to_hostForm {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Allowed log) :
    (HostForm.form Message cfgOf secret tolPpm cfg).Allowed (toHostLog log) :=
  h.1

private theorem incFinishedCalls_to_hostForm {log : List (CallsEv Message)} {nm : Nat}
    {c : Inc Message} {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hnodef : ∀ t, CallsEv.deferred t nm ∉ log)
    (hfin : IncFinishedCalls cfgOf secret tolPpm cfg log nm c staleOffer handedOff) :
    Inc.Finished cfgOf secret tolPpm cfg c staleOffer handedOff := by
  obtain ⟨net, hnet, hunt, hack, howed, hpab, hfinAck, htw, hnop, hcl, hab, hret, hact⟩ := hfin
  have hack' : AckDeadlinesOk c.agreed c.proto := by
    intro i j r hij hri hneeds hge
    rcases hack i j r hij hri hneeds hge with h | ⟨t_def, hmem, -⟩
    · exact h
    · exact absurd hmem (hnodef t_def)
  have htrace : EndpointTrace cfgOf secret net tolPpm cfg c.agreed (entries c.log)
      c.start.isReopened staleOffer handedOff (c.own.any Ev.isRebuilt) :=
    (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg c.agreed
      (entries c.log) c.start.isReopened staleOffer handedOff (c.own.any Ev.isRebuilt)).mpr
      ⟨hunt, hack'⟩
  have hvalid : ValidTrace cfgOf secret net tolPpm c.agreed c.proto := htrace.2.2.2.2.1
  have hfinAck' : ∀ i r, c.proto[i]? = some (.received r) →
      needsAck c.agreed (c.proto.take i) r = true →
      (∃ k t, i < k ∧ c.proto[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
        acksRx c.agreed (c.proto.take i) r t = true) ∨
      (∃ k e, i < k ∧ c.proto[k]? = some e ∧ e.time < r.t + ackDelayMs ∧
        ended (c.proto.take (k + 1)) = true) := by
    intro i r hri hneeds
    rcases hfinAck i r hri hneeds with ⟨k, t, hik, htk, htime, hacks⟩ | ⟨k, e, hik, hek, htime, hend⟩
    · rcases htime with hlt | ⟨t_def, hmem, -⟩
      · exact Or.inl ⟨k, t, hik, htk, hlt, hacks⟩
      · exact absurd hmem (hnodef t_def)
    · rcases htime with hlt | ⟨t_def, hmem, -⟩
      · exact Or.inr ⟨k, e, hik, hek, hlt, hend⟩
      · exact absurd hmem (hnodef t_def)
  exact ⟨net, hnet, htrace, ⟨hvalid, howed, hpab, hfinAck', htw⟩, hnop, hcl, hab, hret, hact⟩

private theorem incFinished_to_calls {log : List (CallsEv Message)} {nm : Nat}
    {c : Inc Message} {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hfin : Inc.Finished cfgOf secret tolPpm cfg c staleOffer handedOff) :
    IncFinishedCalls cfgOf secret tolPpm cfg log nm c staleOffer handedOff := by
  obtain ⟨net, hnet, htrace, ⟨hvalid, howed, hpab, hfinAck, htw⟩, hnop, hcl, hab, hret, hact⟩ := hfin
  obtain ⟨hunt, hack⟩ :=
    (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg c.agreed
      (entries c.log) c.start.isReopened staleOffer handedOff (c.own.any Ev.isRebuilt)).mp htrace
  refine ⟨net, hnet, hunt, fun i j r hij hri hneeds hge => Or.inl (hack i j r hij hri hneeds hge),
    howed, hpab, ?_, htw, hnop, hcl, hab, hret, hact⟩
  intro i r hri hneeds
  rcases hfinAck i r hri hneeds with ⟨k, t, hik, htk, hlt, hacks⟩ | ⟨k, e, hik, hek, hlt, hend⟩
  · exact Or.inl ⟨k, t, hik, htk, Or.inl hlt, hacks⟩
  · exact Or.inr ⟨k, e, hik, hek, Or.inl hlt, hend⟩

/-- Every deferral-free `Finished` log of `HostCalls.form` projects directly to
a `Finished` log of `HostForm.form` with all owed resets and pending reports
drained. -/
theorem calls_finished_no_defer_projects_to_hostForm {log : List (CallsEv Message)}
    (hnodef : ∀ t nm, CallsEv.deferred t nm ∉ log)
    (h : (form Message cfgOf secret tolPpm cfg).Finished log) :
    (HostForm.form Message cfgOf secret tolPpm cfg).Finished (toHostLog log) ∧
      owedState log = some OwedState.empty ∧
      pendingReports log = some [] := by
  obtain ⟨⟨cs, hreads, hack, hlive⟩, howed, hprs, -, -, -⟩ := h
  refine ⟨⟨cs, hreads, ?_, ?_⟩, howed, hprs⟩
  · intro nm hnm c hc i j r hij hri hneeds hge
    rcases hack nm hnm c hc i j r hij hri hneeds hge with ok | ⟨t_def, hmem, -⟩
    · exact ok
    · exact absurd hmem (hnodef t_def nm)
  · intro nm hnm
    have hmap : ∀ l : List (Inc Message),
        IncLive (fun c => IncFinishedCalls cfgOf secret tolPpm cfg log nm c
          (hostStaleOffer (toHostLog log) cs nm c) (hostHandedOff (toHostLog log) cs nm c)) l →
        IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c
          (hostStaleOffer (toHostLog log) cs nm c) (hostHandedOff (toHostLog log) cs nm c)) l := by
      intro l
      induction l with
      | nil => intro _; trivial
      | cons c rest ih =>
        rintro ⟨hc, hrest⟩
        exact ⟨fun hns => incFinishedCalls_to_hostForm (fun t => hnodef t nm) (hc hns), ih hrest⟩
    exact hmap (cs nm) (hlive nm hnm)

/-- Every `Finished` log of `HostCalls.form` is `Allowed`. -/
theorem form_finished_allowed {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Finished log) :
    (form Message cfgOf secret tolPpm cfg).Allowed log := by
  obtain ⟨⟨cs, hreads, -, -⟩, howed, hprs, hnd, hicmp, hch⟩ := h
  exact ⟨⟨cs, hreads⟩, ⟨OwedState.empty, howed⟩, ⟨[], hprs⟩, hnd, hicmp, hch⟩

/-- A log whose pending reset state steps through has every `droppedReply` at
the clock's ceiling `2^64 - 2`. -/
theorem owedFrom_droppedReply_at_ceiling {st st' : OwedState} {log : List (CallsEv Message)}
    (h : owedFrom st log = some st') {t : Nat} (hm : CallsEv.droppedReply t ∈ log) :
    t = 18446744073709551614 := by
  induction log generalizing st with
  | nil => cases hm
  | cons e rest ih =>
    simp only [owedFrom] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · by_contra hne
      simp [owedStep, hne] at h
    · cases hs : owedStep st e with
      | none => simp [hs] at h
      | some st1 => rw [hs] at h; exact ih h hm'

/-- Every `Allowed` log drops a queued reply only at the clock's ceiling:
`∀ t, CallsEv.droppedReply t ∈ log → t = 2^64 - 2`. -/
theorem allowed_droppedReply_at_ceiling {cookies : Option Cookie.Tag} {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg cookies).Allowed log) :
    ∀ t, CallsEv.droppedReply t ∈ log → t = 18446744073709551614 := by
  obtain ⟨-, ⟨st, hst⟩, -⟩ := h
  intro t hm
  exact owedFrom_droppedReply_at_ceiling hst hm

/-- The empty log is `Allowed`. -/
theorem form_allowed_nil {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies).Allowed [] :=
  ⟨HostForm.form_allowed_nil, ⟨OwedState.empty, rfl⟩, ⟨[], rfl⟩, List.Pairwise.nil,
    fun i _ _ h => by simp at h, fun _ _ i _ _ _ _ h => by simp [toHostLog] at h,
    pathLimitOk_of_quiet (by simp)⟩

/-- The empty log is `Finished`. -/
theorem form_finished_nil {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies).Finished [] := by
  obtain ⟨cs, hreads, -, -⟩ := (HostForm.form_finished_nil :
    (HostForm.form Message cfgOf secret tolPpm cfg cookies).Finished [])
  exact ⟨⟨cs, hreads, fun _ hm => by simp [toHostLog, names] at hm,
    fun _ hm => by simp [toHostLog, names] at hm⟩, rfl, rfl, List.Pairwise.nil,
    fun i _ _ h => by simp at h, fun _ _ i _ _ _ _ h => by simp [toHostLog] at h,
    pathLimitOk_of_quiet (by simp)⟩

/-- The empty log is `Recoverable` from time 0, matching
`Machines.Calls.OnTimeAt.start`. -/
theorem tcp_recoverable_empty {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies).Recoverable [] 0 := by
  refine ⟨[], ?_, ?_, form_finished_nil⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Draining a list of queued resets in `OwedState.replies` via `Own` events. -/
def drainReplies (t : Nat) (q : List QueuedReply) : List (CallsEv Message) :=
  q.map fun
    | .reply a r bs => .sendReply t a r bs
    | .conn src dst tx more => .sendConnReply t src dst tx more

/-- Draining per-row abort resets in `OwedState.aborts` (each flushed then sent)
via `Own` events. -/
def drainAborts (t : Nat) : List (Nat × QueuedReply) → List (CallsEv Message)
  | [] => []
  | (nm, item) :: rest =>
    let sendEv := match item with
      | .reply a r bs => CallsEv.sendReply t a r bs
      | .conn src dst tx more => CallsEv.sendConnReply t src dst tx more
    .flushAbort t nm :: sendEv :: drainAborts t rest

/-- Draining pending upward reports via `pullReport` (`Own` events). -/
def drainReports (t : Nat) (prs : List (Nat × Report)) : List (CallsEv Message) :=
  prs.map fun (nm, r) => .pullReport t nm r

/-- Draining all owed resets (`replies` + `aborts`) and pending upward reports
at time `t`. -/
def drainAll (t : Nat) (st : OwedState) (prs : List (Nat × Report)) : List (CallsEv Message) :=
  drainReplies t st.replies ++ drainAborts t st.aborts ++ drainReports t prs

theorem drainReplies_toHostLog (t : Nat) (q : List QueuedReply) :
    toHostLog (drainReplies (Message := Message) t q) = [] := by
  induction q with
  | nil => rfl
  | cons x rest ih => cases x <;> exact ih

theorem drainAborts_toHostLog (t : Nat) (ab : List (Nat × QueuedReply)) :
    toHostLog (drainAborts (Message := Message) t ab) = [] := by
  induction ab with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    cases item <;> exact ih

theorem drainReports_toHostLog (t : Nat) (prs : List (Nat × Report)) :
    toHostLog (drainReports (Message := Message) t prs) = [] := by
  induction prs with
  | nil => rfl
  | cons p rest ih => exact ih

theorem drainAll_toHostLog (t : Nat) (st : OwedState) (prs : List (Nat × Report)) :
    toHostLog (drainAll (Message := Message) t st prs) = [] := by
  unfold drainAll
  rw [toHostLog_append, toHostLog_append, drainReplies_toHostLog,
    drainAborts_toHostLog, drainReports_toHostLog]
  rfl

private theorem drainAborts_own (t : Nat) (ab : List (Nat × QueuedReply)) :
    ∀ e ∈ drainAborts (Message := Message) t ab,
      (form Message cfgOf secret tolPpm cfg).Own e := by
  induction ab with
  | nil => intro _ he; cases he
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    intro e he
    simp only [drainAborts, List.mem_cons] at he
    rcases he with rfl | rfl | hr
    · exact ⟨rfl, rfl⟩
    · cases item <;> exact ⟨rfl, rfl⟩
    · exact ih e hr

theorem drainAll_own (t : Nat) (st : OwedState) (prs : List (Nat × Report)) :
    ∀ e ∈ drainAll (Message := Message) t st prs,
      (form Message cfgOf secret tolPpm cfg).Own e := by
  intro e he
  unfold drainAll at he
  rcases List.mem_append.mp he with h1 | h3
  · rcases List.mem_append.mp h1 with h1a | h1b
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1a
      cases x <;> exact ⟨rfl, rfl⟩
    · exact drainAborts_own t st.aborts e h1b
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h3
    exact ⟨rfl, rfl⟩

private theorem drainAborts_time (t : Nat) (ab : List (Nat × QueuedReply)) :
    ∀ e ∈ drainAborts (Message := Message) t ab, e.time = some t := by
  induction ab with
  | nil => intro _ he; cases he
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    intro e he
    simp only [drainAborts, List.mem_cons] at he
    rcases he with rfl | rfl | hr
    · rfl
    · cases item <;> rfl
    · exact ih e hr

theorem drainAll_time (t : Nat) (st : OwedState) (prs : List (Nat × Report)) :
    ∀ e ∈ drainAll (Message := Message) t st prs, e.time = some t := by
  intro e he
  unfold drainAll at he
  rcases List.mem_append.mp he with h1 | h3
  · rcases List.mem_append.mp h1 with h1a | h1b
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1a
      cases x <;> rfl
    · exact drainAborts_time t st.aborts e h1b
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h3
    rfl

theorem drainReplies_owedFrom (t : Nat) (q : List QueuedReply) (ab : List (Nat × QueuedReply)) :
    owedFrom ⟨q, ab⟩ (drainReplies (Message := Message) t q) = some ⟨[], ab⟩ := by
  induction q with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [drainReplies, List.map_cons, owedFrom, owedStep, and_self, ↓reduceIte] <;> exact ih

theorem drainAborts_owedFrom (t : Nat) (ab : List (Nat × QueuedReply)) :
    owedFrom ⟨[], ab⟩ (drainAborts (Message := Message) t ab) = some OwedState.empty := by
  induction ab with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    cases item <;>
      simp only [drainAborts, owedFrom, owedStep, List.find?, beq_self_eq_true, ↓reduceIte,
        eraseFirstAbort, List.nil_append, and_self] <;>
      exact ih

theorem drainReports_owedFrom (t : Nat) (st : OwedState) (prs : List (Nat × Report)) :
    owedFrom st (drainReports (Message := Message) t prs) = some st := by
  induction prs with
  | nil => rfl
  | cons p rest ih => exact ih

theorem drainReplies_pendingReports (t : Nat) (q : List QueuedReply) (prs : List (Nat × Report)) :
    pendingReportsFrom prs (drainReplies (Message := Message) t q) = some prs := by
  induction q with
  | nil => rfl
  | cons x rest ih => cases x <;> exact ih

theorem drainAborts_pendingReports (t : Nat) (ab : List (Nat × QueuedReply)) (prs : List (Nat × Report)) :
    pendingReportsFrom prs (drainAborts (Message := Message) t ab) = some prs := by
  induction ab with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    cases item <;> exact ih

theorem drainReports_pendingReports (t : Nat) (prs : List (Nat × Report)) :
    pendingReportsFrom prs (drainReports (Message := Message) t prs) = some [] := by
  induction prs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, r⟩
    simp only [drainReports, List.map_cons, pendingReportsFrom, reportsStep, removeReport,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact ih

theorem latest_ge_of_mem {l : List (CallsEv Message)} {e : CallsEv Message} {t : Nat}
    {cookies : Option Cookie.Tag} (he : e ∈ l) (ht : e.time = some t) :
    t ≤ (form Message cfgOf secret tolPpm cfg cookies).latest l := by
  induction l with
  | nil => cases he
  | cons x xs ih =>
    simp only [Rfc.latest, form]
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [ht]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- The latest time of a log does not depend on the cookie tag: the form
reads each event's own time. -/
theorem latest_any_tag {cookies : Option Cookie.Tag} (l : List (CallsEv Message)) :
    (form Message cfgOf secret tolPpm cfg cookies).latest l =
      (form Message cfgOf secret tolPpm cfg).latest l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [Rfc.latest] at ih ⊢
    rw [ih]
    rfl

theorem nonDecreasing_append_const {cookies : Option Cookie.Tag} {l extra : List (CallsEv Message)} {t : Nat}
    (hnd : NonDecreasing l)
    (ht : (form Message cfgOf secret tolPpm cfg cookies).latest l ≤ t)
    (hex : ∀ e ∈ extra, e.time = some t) :
    NonDecreasing (l ++ extra) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, ?_, ?_⟩
  · induction extra with
    | nil => exact List.Pairwise.nil
    | cons x rest ih =>
      refine List.Pairwise.cons ?_ (ih (fun e he => hex e (List.mem_cons_of_mem _ he)))
      intro b hb ta tb hta htb
      have h1 := hex x List.mem_cons_self
      have h2 := hex b (List.mem_cons_of_mem _ hb)
      rw [h1] at hta; rw [h2] at htb
      cases hta; cases htb; exact Nat.le_refl _
  · intro a ha b hb ta tb hta htb
    have h2 := hex b hb
    rw [h2] at htb; cases htb
    exact Nat.le_trans (latest_ge_of_mem (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
      (cfg := cfg) ha hta) ht

/-- Whenever `toHostLog l` is finished in `HostForm.form`, `owedState l = some st`,
`pendingReports l = some prs`, and `NonDecreasing l`, the call-layer log `l` is
`Recoverable` from ANY time `t`: draining `st` and `prs` at `max t (latest l)`
finishes the log via `Own` events. -/
theorem recoverable_of_hostFinished {cookies : Option Cookie.Tag} {l : List (CallsEv Message)} {st : OwedState}
    {prs : List (Nat × Report)}
    (hfin : (HostForm.form Message cfgOf secret tolPpm cfg cookies).Finished (toHostLog l))
    (hst : owedState l = some st) (hprs : pendingReports l = some prs)
    (hnd : NonDecreasing l) (hicmp : UnmatchedIcmpOk cfgOf secret tolPpm cfg l cookies)
    (hch : HostChallengeThrottleOk cfgOf secret tolPpm cfg l cookies)
    (hpath : PathLimitOk cfgOf secret tolPpm cfg l cookies) (t : Nat) :
    (form Message cfgOf secret tolPpm cfg cookies).Recoverable l t := by
  let t' := max t ((form Message cfgOf secret tolPpm cfg cookies).latest l)
  let dr := drainAll (Message := Message) t' st prs
  refine ⟨dr, drainAll_own (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
    t' st prs, ?_, ?_⟩
  · intro e he ta hta
    change e.time = some ta at hta
    have hte : e.time = some t' := drainAll_time t' st prs e he
    rw [hte] at hta
    cases hta; exact Nat.le_max_left _ _
  have hlog_eq : toHostLog (l ++ dr) = toHostLog l := by
    rw [toHostLog_append, drainAll_toHostLog, List.append_nil]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨cs, hreads, hack, hlive⟩ := hfin
      rw [hlog_eq]
      refine ⟨cs, hreads, ?_, ?_⟩
      · intro nm hnm c hc i j r hij hri hneeds hge
        exact Or.inl (hack nm hnm c hc i j r hij hri hneeds hge)
      · intro nm hnm
        have hmap : ∀ xs : List (Inc Message),
            IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c
              (hostStaleOffer (toHostLog l) cs nm c) (hostHandedOff (toHostLog l) cs nm c)) xs →
            IncLive (fun c => IncFinishedCalls cfgOf secret tolPpm cfg (l ++ dr) nm c
              (hostStaleOffer (toHostLog l) cs nm c) (hostHandedOff (toHostLog l) cs nm c)) xs := by
          intro xs
          induction xs with
          | nil => intro _; trivial
          | cons c rest ih =>
            rintro ⟨hc, hrest⟩
            exact ⟨fun hns => incFinished_to_calls (hc hns), ih hrest⟩
        exact hmap (cs nm) (hlive nm hnm)
    · unfold owedState at hst ⊢
      rw [owedFrom_append, hst, Option.bind_some]
      unfold dr drainAll
      rw [owedFrom_append, owedFrom_append,
        drainReplies_owedFrom, Option.bind_some,
        drainAborts_owedFrom, Option.bind_some,
        drainReports_owedFrom]
    · unfold pendingReports at hprs ⊢
      rw [pendingReportsFrom_append, hprs, Option.bind_some]
      unfold dr drainAll
      rw [pendingReportsFrom_append, pendingReportsFrom_append,
        drainReplies_pendingReports, Option.bind_some,
        drainAborts_pendingReports, Option.bind_some,
        drainReports_pendingReports]
    · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
        (cfg := cfg) (t := t') hnd
        (show _ ≤ max t _ by rw [latest_any_tag (cookies := cookies)]; exact Nat.le_max_right _ _)
        (drainAll_time t' st prs)
    · refine unmatchedIcmpOk_append hicmp fun x hx t e hxe => ?_
      have hown := drainAll_own (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
        (cfg := cfg) t' st prs x hx
      subst hxe
      have hb := hown.1
      simp [form, CallsEv.below] at hb
    · unfold HostChallengeThrottleOk at hch ⊢
      rw [hlog_eq]
      exact hch
    · exact pathLimitOk_append hpath fun x hx => CallsEv.sizeQuiet_of_below_nil
        (drainAll_own (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg) t' st prs x hx).1

end Bridge

/-! ## Positive and negative witnesses: non-vacuity of `HostCalls.form` -/

namespace Witnesses

private def testCfgOf : Unit → LocalConfig := fun _ =>
  { mmsR := 1460, rcvBuff := 65535, rcvShiftWanted := 0, clock := { ticks := id, offset := 0 },
    isnClock := fun t => 250 * t, isnOffset := fun _ _ _ => 0,
    rfc5961Rst := false, rfc5961Syn := false, rfc5961Ack := false, maxSndWndCap := none }

private def ackArr : Arriving where
  source := .v4 0
  destination := .v4 0
  s := ⟨[], { segment := () }, ⟨.v4 0, []⟩⟩
  seg :=
    { header :=
        { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
          flags := Flags.ofNat 16, window := 0, checksum := 0, urgent := 0 },
      options := [], data := [] }

private def rstReply : Segment where
  header :=
    { srcPort := 2, dstPort := 1, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 4, window := 0, checksum := 0, urgent := 0 }
  options := []
  data := []

private def testPair : Lookup.Pair Address :=
  ⟨⟨.v4 0, 2⟩, ⟨.v4 0, 1⟩⟩

private def testTx : Tx :=
  { t := 5, seg := rstReply, bytes := [], ect := false, dontFragment := true,
    loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

private def testMore : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none,
    localAddress := .v4 0 }

private def testAgreed : Agreed where
  sendMss := 536
  rcvShift := 0
  sndShift := 0
  tsOk := false

private def testDataSeg : Segment where
  header :=
    { srcPort := 1, dstPort := 2, seq := 100, ack := 200, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 16, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := [42]

private def testAckSeg : Segment where
  header :=
    { srcPort := 2, dstPort := 1, seq := 200, ack := 101, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 16, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := []

private def testRx (t : Nat) : Rx where
  t := t
  bytes := []
  arrival := { segment := testDataSeg }
  d := { rcvNxt := 100, rcvWnd := 1024, inWindow := true, tsVal := none,
         invalidate := false, verdict := .accept, action := .process,
         ceHonored := false, queued := [], rttSampleTicks := none }

private def testAckTx (t : Nat) : Tx where
  t := t
  seg := testAckSeg
  bytes := []
  ect := false
  dontFragment := true
  loc := { rcvWnd := 1024, ipOptionSize := 0, sndUp := none, held := fun _ => false }

private def synSeg : Segment where
  header :=
    { srcPort := 1, dstPort := 2, seq := 99, ack := 0, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 2, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := []

private def synRx : Rx where
  t := 0
  bytes := []
  arrival := { segment := synSeg }
  d := { rcvNxt := 0, rcvWnd := 0, inWindow := true, tsVal := none,
         invalidate := false, verdict := .accept, action := .process,
         ceHonored := false, queued := [], rttSampleTicks := none }

private def synAckTx : Tx where
  t := 0
  seg :=
    { header :=
        { srcPort := 2, dstPort := 1, seq := 199, ack := 100, dataOffset := 5, reserved := 0,
          flags := Flags.ofNat 18, window := 1024, checksum := 0, urgent := 0 },
      options := [], data := [] }
  bytes := []
  ect := false
  dontFragment := true
  loc := { rcvWnd := 1024, ipOptionSize := 0, sndUp := none, held := fun _ => false }

private def estAckSeg : Segment where
  header :=
    { srcPort := 1, dstPort := 2, seq := 100, ack := 200, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 16, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := []

private def estAckRx : Rx where
  t := 0
  bytes := []
  arrival := { segment := estAckSeg }
  d := { rcvNxt := 100, rcvWnd := 1024, inWindow := true, tsVal := none,
         invalidate := false, verdict := .accept, action := .process,
         ceHonored := false, queued := [], rttSampleTicks := none }

/-- Negative witness: queueing a CLOSED reset without emitting it leaves
`owedState` non-empty, so the log is NOT `Finished` in `HostCalls.form`. -/
theorem witness_owed_not_finished (cfg : EndpointConfig) (bs : Bytes) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.closedOwe 0 ackArr rstReply bs] := by
  rintro ⟨-, hq, -⟩
  simp [owedState, owedFrom, owedStep, OwedState.empty] at hq

/-- Positive witness: draining the owed reply via `sendReply` empties
`owedState` and satisfies `owedState = some OwedState.empty`. -/
theorem witness_owed_then_sent_queue (bs : Bytes) :
    owedState ([.closedOwe 0 ackArr rstReply bs, .sendReply 0 ackArr rstReply bs] :
      List (CallsEv Unit)) = some OwedState.empty := by
  simp [owedState, owedFrom, owedStep, OwedState.empty]

/-- Negative witness: emitting a reply when none was owed fails `owedState`
and is rejected by `HostCalls.form.Allowed`. -/
theorem witness_unsolicited_reply_rejected (cfg : EndpointConfig) (bs : Bytes) :
    ¬ (form Unit testCfgOf () 0 cfg).Allowed
        [.sendReply 0 ackArr rstReply bs] := by
  rintro ⟨-, ⟨q, hq⟩, -⟩
  simp [owedState, owedFrom, owedStep, OwedState.empty] at hq

/-- Positive witness: `abortOwe` holds the abort `<RST>` in `aborts`,
`flushAbort` moves it onto `replies`, and `sendConnReply` drains it cleanly
(even interleaved with an independent CLOSED-port reply!). -/
theorem witness_abort_flush_interleaved_pos (bs : Bytes) :
    owedState ([.abortOwe 5 1 testPair testTx testMore,
                .closedOwe 6 ackArr rstReply bs,
                .sendReply 7 ackArr rstReply bs,
                .flushAbort 8 1,
                .sendConnReply 8 (.v4 0) (.v4 0) testTx testMore] :
      List (CallsEv Unit)) = some OwedState.empty ∧
    CallsEv.above (Message := Unit) (.abortOwe 5 1 testPair testTx testMore) = [.call 1 .abort] ∧
    CallsEv.up (Message := Unit) (.abortOwe 5 1 testPair testTx testMore) = [.user 1 .taken] ∧
    CallsEv.down (Message := Unit) (.abortOwe 5 1 testPair testTx testMore) = [] := by
  simp [owedState, owedFrom, owedStep, OwedState.empty, eraseFirstAbort,
    testPair, CallsEv.above, CallsEv.up, CallsEv.down]

/-- Negative witness: an `abortOwe` whose `<RST>` has not been flushed and sent
is NOT `Finished` in `HostCalls.form`. -/
theorem witness_abort_owe_not_finished (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.abortOwe 5 1 testPair testTx testMore] := by
  rintro ⟨-, hq, -⟩
  simp [owedState, owedFrom, owedStep, OwedState.empty] at hq

/-- Positive witness: `keepAliveAbortOwe` records the sent/closed pair in
`toHostLog`, holds the `<RST>` in `OwedState.aborts` until `flushAbort` +
`sendConnReply`, and emits empty `above`, `up`, `below`, and `down` lists. -/
theorem witness_keep_alive_abort_owe_pos :
    owedState ([.keepAliveAbortOwe 5 1 testPair testTx testMore,
                .flushAbort 8 1,
                .sendConnReply 8 (.v4 0) (.v4 0) testTx testMore] :
      List (CallsEv Unit)) = some OwedState.empty ∧
    toHostLog ([.keepAliveAbortOwe 5 1 testPair testTx testMore] : List (CallsEv Unit)) =
      [.conn 1 ⟨none, none, .entry (.keepAliveExpired 5)⟩,
       .conn 1 ⟨some testPair, none, .entry (.sent testTx testMore)⟩,
       .conn 1 ⟨some testPair, none, .entry (.wire (.closed 5 .abort))⟩] ∧
    CallsEv.above (Message := Unit) (.keepAliveAbortOwe 5 1 testPair testTx testMore) = [] ∧
    CallsEv.up (Message := Unit) (.keepAliveAbortOwe 5 1 testPair testTx testMore) = [] ∧
    CallsEv.below (Message := Unit) (.keepAliveAbortOwe 5 1 testPair testTx testMore) = [] ∧
    CallsEv.down (Message := Unit) (.keepAliveAbortOwe 5 1 testPair testTx testMore) = [] := by
  simp [owedState, owedFrom, owedStep, OwedState.empty, eraseFirstAbort, toHostLog,
    testPair, testTx, CallsEv.above, CallsEv.up, CallsEv.below, CallsEv.down]

/-- Negative witness: a `keepAliveAbortOwe` whose `<RST>` has not been flushed and
sent is NOT `Finished` in `HostCalls.form`. -/
theorem witness_keep_alive_abort_owe_not_finished (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.keepAliveAbortOwe 5 1 testPair testTx testMore] := by
  rintro ⟨-, hq, -⟩
  simp [owedState, owedFrom, owedStep, OwedState.empty] at hq

/-- Positive witness: `queueReport` followed by `pullReport` drains
`pendingReports` to `[]` and emits `.user nm (.report r)` on `up`. -/
theorem witness_queue_then_pull_report_pos :
    pendingReports ([.queueReport 7 10 .closedNormally,
                     .pullReport 12 7 .closedNormally] : List (CallsEv Unit)) = some [] ∧
    CallsEv.up (Message := Unit) (.queueReport 7 10 .closedNormally) = [] ∧
    CallsEv.up (Message := Unit) (.pullReport 12 7 .closedNormally) =
      [.user 7 (.report .closedNormally)] := by
  simp [pendingReports, pendingReportsFrom, reportsStep, upsertReport, upsertReport.go,
    removeReport, CallsEv.up]

/-- Negative witness: an unpulled queued report is NOT `Finished`. -/
theorem witness_pending_report_not_finished (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.queueReport 7 10 .closedNormally] := by
  rintro ⟨-, -, hprs, -⟩
  simp [pendingReports, pendingReportsFrom, reportsStep, upsertReport, upsertReport.go] at hprs

/-- Negative witness: pulling an unqueued report is REFUSED by `Allowed`. -/
theorem witness_unsolicited_pull_report_rejected (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Allowed
        [.pullReport 12 7 .closedNormally] := by
  rintro ⟨-, -, ⟨prs, hprs⟩, -⟩
  simp [pendingReports, pendingReportsFrom, reportsStep, removeReport] at hprs

/-- Negative witness: a log where a `needsAck` segment
arrives at `t = 0` and TCP waits past `t = 500` (`t = 600`) with NO `deferred`
event is STILL REFUSED by `AckDeadlinesOkCalls` (and therefore `Finished`). -/
theorem witness_late_ack_no_deferred_refused :
    let tr : List Event :=
      [.received synRx, .sent synAckTx, .received estAckRx,
       .received (testRx 0), .sent (testAckTx 600)]
    ¬ AckDeadlinesOkCalls (Message := Unit) [] 7 testAgreed tr := by
  intro tr hack
  have hneeds : needsAck testAgreed (tr.take 3) (testRx 0) = true := by decide
  have hge : ∃ e, tr[4]? = some e ∧ (testRx 0).t + ackDelayMs ≤ e.time :=
    ⟨.sent (testAckTx 600), rfl, by decide⟩
  rcases hack 3 4 (testRx 0) (by decide) rfl hneeds hge with
    ⟨k, t, h3k, hk4, -⟩ | ⟨_, hmem, -⟩
  · omega
  · cases hmem

/-- Negative witness: even WITH `CallsEv.deferred 499 7`
inside `[0, 500)`, a log that never sends the ACK (and does not end) is STILL
REFUSED by `FinishedAckOkCalls`. -/
theorem witness_deferred_below_still_needs_ack_neg :
    let tr : List Event :=
      [.received synRx, .sent synAckTx, .received estAckRx, .received (testRx 0)]
    ¬ FinishedAckOkCalls (Message := Unit) [.deferred 499 7] 7 testAgreed tr := by
  intro tr hfin
  have hneeds : needsAck testAgreed (tr.take 3) (testRx 0) = true := by decide
  rcases hfin 3 (testRx 0) rfl hneeds with ⟨k, t, h3k, htk, -⟩ | ⟨k, e, h3k, hek, -⟩
  · have hlen : k < tr.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htk
      cases htk
    simp [tr] at hlen; omega
  · have hlen : k < tr.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hek
      cases hek
    simp [tr] at hlen; omega

/-- Positive witness: WITH `CallsEv.deferred 499 7`
inside `[0, 500)` AND the ACK sent at `t = 600`, `AckDeferredBelow`,
`AckDeadlinesOkCalls`, and `FinishedAckOkCalls` ALL hold. -/
theorem witness_deferred_below_ack_pos :
    let tr : List Event :=
      [.received synRx, .sent synAckTx, .received estAckRx,
       .received (testRx 0), .sent (testAckTx 600)]
    AckDeferredBelow (Message := Unit) [.deferred 499 7] 7 (testRx 0) ∧
    FinishedAckOkCalls (Message := Unit) [.deferred 499 7] 7 testAgreed tr := by
  refine ⟨⟨499, List.mem_cons_self, by decide, by decide⟩, ?_⟩
  intro i r hri hneeds
  match i with
  | 0 =>
    simp at hri; subst hri
    exact Or.inl ⟨1, synAckTx, by decide, rfl, Or.inl (by decide), by decide⟩
  | 1 => simp at hri
  | 2 =>
    simp at hri; subst hri
    change needsAck testAgreed ([.received synRx, .sent synAckTx]) estAckRx = true at hneeds
    have hfalse : needsAck testAgreed ([.received synRx, .sent synAckTx]) estAckRx = false := by decide
    rw [hfalse] at hneeds; cases hneeds
  | 3 =>
    simp at hri; subst hri
    exact Or.inl ⟨4, testAckTx 600, by decide, rfl,
      Or.inr ⟨499, List.mem_cons_self, by decide, by decide⟩, by decide⟩
  | 4 => simp at hri
  | n + 5 => simp at hri

/-- Positive witness: `unsentSeg` projects to `.sent` in `toHostLog`, emits
`[.sendError reason]` on `below`, and emits `[.conn ...]` on `down`. -/
theorem witness_unsent_seg_pos :
    CallsEv.below (Message := Unit) (.unsentSeg 1 testPair testTx testMore (.refused .noRoute)) =
      [.sendError .noRoute] ∧
    CallsEv.down (Message := Unit) (.unsentSeg 1 testPair testTx testMore (.refused .noRoute)) =
      [.conn (.v4 0) (.v4 0) (.segment testTx.bytes testTx.ect testTx.dontFragment testMore)] :=
  ⟨rfl, rfl⟩

/-- Positive witness: matched `.host (.conn nm (.entry (.icmp t e)))` and
`.unmatchedIcmp t e` both project to `CallsBelow.icmp e`. -/
theorem witness_icmp_below_unified_pos (e : IcmpError Unit) :
    CallsEv.below (.host (.conn 3 ⟨some testPair, none, .entry (.icmp 10 e)⟩)) = [.icmp e] ∧
    CallsEv.below (.unmatchedIcmp 10 e) = [.icmp e] :=
  ⟨rfl, rfl⟩

/-- Positive witness: an accepted `RECEIVE` in `HostCalls` emits one `Above.call`
request (`UserAsk.receive`) and delivers its octets on `up`. -/
theorem witness_calls_receive_above_pos :
    CallsEv.above (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) =
      [.call 0 .receive] ∧
    CallsEv.up (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) =
      [.user 0 (.data [1, 2])] :=
  ⟨rfl, rfl⟩

/-- Negative witness: an accepted `RECEIVE` in `HostCalls` never has empty
`CallsEv.above`. -/
theorem witness_calls_receive_above_neg :
    CallsEv.above (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) ≠ [] := by
  intro h; cases h

/-- Positive witness: `localSetting` and `hostRefused` each emit length-1
`above` and `up` items and leave `toHostLog` unchanged. -/
theorem witness_local_setting_and_host_refused_pos :
    CallsEv.above (Message := Unit) (.localSetting 3 7) = [.call 7 .setLocal] ∧
    CallsEv.up (Message := Unit) (.localSetting 3 7) = [.user 7 .taken] ∧
    CallsEv.above (Message := Unit) (.hostRefused 3 (.call 7 .status) .connectionDoesNotExist) =
      [.call 7 .status] ∧
    CallsEv.up (Message := Unit) (.hostRefused 3 (.call 7 .status) .connectionDoesNotExist) =
      [.user 7 (.refused .connectionDoesNotExist)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative witness: `localSetting` never emits an empty `up` list. -/
theorem witness_local_setting_up_neg :
    CallsEv.up (Message := Unit) (.localSetting 3 7) ≠ [] := by
  intro h; cases h

/-- Positive witness: `clockTick` is a pure `Own` event with `toHostLog = []`,
`owedStep = some st`, `reportsStep = some prs`, `time = some t`, and a
non-decreasing `[.clockTick 5, .clockTick 10]` log is `Allowed`. -/
theorem witness_clock_tick_pos (cfg : EndpointConfig) :
    (form Unit testCfgOf () 0 cfg).Own (.clockTick 5) ∧
    CallsEv.up (Message := Unit) (.clockTick 5) = [] ∧
    CallsEv.down (Message := Unit) (.clockTick 5) = [] ∧
    CallsEv.time (Message := Unit) (.clockTick 5) = some 5 ∧
    (form Unit testCfgOf () 0 cfg).Allowed [.clockTick 5, .clockTick 10] := by
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, HostForm.form_allowed_nil, ⟨OwedState.empty, rfl⟩,
    ⟨[], rfl⟩, ?_, unmatchedIcmpOk_of_none (by simp),
    hostChallengeThrottleOk_of_none (by simp [toHostLog]),
    pathLimitOk_of_quiet (by simp [CallsEv.sizeQuiet])⟩
  refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) .nil)
  intro b hb ta tb hta htb
  simp only [List.mem_singleton] at hb
  subst hb
  simp [CallsEv.time] at hta htb
  omega

/-- Negative witness: a log whose `clockTick` / clock goes backwards is STILL
refused (`NonDecreasing` rejects `[.clockTick 10, .clockTick 5]`). -/
theorem witness_clock_tick_backwards_rejected (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Allowed [.clockTick 10, .clockTick 5] := by
  rintro ⟨-, -, -, hnd, -⟩
  rw [NonDecreasing, List.pairwise_cons] at hnd
  have hle := hnd.1 (.clockTick 5) List.mem_cons_self 10 5 rfl rfl
  omega

/-- Positive witness: `upperRefusal` carries `above = [.call 0 .abort]`, `up = []`,
`below = []`, `down = []`, `time = some t`, and is `Allowed`. -/
theorem witness_upper_refusal_pos (cfg : EndpointConfig) :
    CallsEv.above (Message := Unit) (.upperRefusal 5) = [.call 0 .abort] ∧
    CallsEv.up (Message := Unit) (.upperRefusal 5) = [] ∧
    CallsEv.below (Message := Unit) (.upperRefusal 5) = [] ∧
    CallsEv.down (Message := Unit) (.upperRefusal 5) = [] ∧
    CallsEv.time (Message := Unit) (.upperRefusal 5) = some 5 ∧
    (form Unit testCfgOf () 0 cfg).Allowed [.upperRefusal 5] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, HostForm.form_allowed_nil, ⟨OwedState.empty, rfl⟩, ⟨[], rfl⟩,
    List.Pairwise.cons (fun _ h => nomatch h) .nil, unmatchedIcmpOk_of_none (by simp),
    hostChallengeThrottleOk_of_none (by simp [toHostLog]),
    pathLimitOk_of_quiet (by simp [CallsEv.sizeQuiet])⟩

/-- Negative witness: `upperRefusal` is NOT an `Own` event (it carries an
`above` refusal), and a backwards-clock `[.upperRefusal 10, .upperRefusal 5]`
log is refused by `NonDecreasing`. -/
theorem witness_upper_refusal_neg (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Own (.upperRefusal 5) ∧
    ¬ (form Unit testCfgOf () 0 cfg).Allowed [.upperRefusal 10, .upperRefusal 5] := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, hab⟩
    exact List.cons_ne_nil _ _ hab
  · rintro ⟨-, -, -, hnd, -⟩
    rw [NonDecreasing, List.pairwise_cons] at hnd
    have hle := hnd.1 (.upperRefusal 5) List.mem_cons_self 10 5 rfl rfl
    omega

/-- **Positive & Negative (`controlOnly` active `.start` ACK):**
For an active-OPEN record whose initial SYN is not yet sent (`phase = .start`,
`activeOpen = true`), the `.start ∧ activeOpen` clause holds for an incoming
ACK, whereas for a passive LISTEN record (`phase = .start`, `activeOpen = false`)
it is false. -/
theorem witness_controlOnly_active_start_ack_pos_neg :
    let evAct : List (Ev Unit) := [.entry (.user 1 (.openActive none false none))]
    let evPas : List (Ev Unit) := [.entry (.user 1 (.openPassive none))]
    (phase exWireAgreed (proj (entries evAct)) = .start ∧ activeOpen evAct = true) ∧
    (phase exWireAgreed (proj (entries evPas)) = .start ∧ activeOpen evPas = false) := by
  decide +kernel

private def listenResetSrc : Address := .v4 0x0a000001#32
private def listenResetDst : Address := .v4 0x0a000002#32
private def listenResetNet : Network := .ipv4 0x0a000002#32 0x0a000001#32

private def listenResetSyn : Segment :=
  { synSeg with options := [.mss 12, .timestamps 1 0] }

private def listenResetInput : SegmentIn :=
  { bytes := WireRoundTrip.encode listenResetNet listenResetSyn
    ip := ⟨listenResetDst, []⟩
    facts := { segment := () } }

private def listenResetDecoded : Segment := WireRoundTrip.sent listenResetNet listenResetSyn

private def listenResetAwaits : Lookup.Awaits Address := ⟨some listenResetDst, 2, none⟩

private def listenResetOpen : Tagged Unit :=
  ⟨none, some (.passive listenResetAwaits), .entry (.user 1 (.openPassive (some listenResetDst)))⟩

private def listenResetSetting (offered : Bool) : Tagged Unit :=
  ⟨none, none, .entry (.user 2 (.setTimestampOffer offered))⟩

private def listenResetLog (offered : Bool) : List (HostEv Unit) :=
  [.conn 1 listenResetOpen, .conn 1 (listenResetSetting offered)]

private def listenResetRecords (offered : Bool) (nm : Nat) : List (Inc Unit) :=
  if nm = 1 then
    [{ start := .fresh, agreed := testAgreed, carried := [],
       own := [listenResetOpen.ev, (listenResetSetting offered).ev], pair := testPair }]
  else []

private theorem listenResetDecode :
    decode listenResetNet listenResetInput.bytes = .ok listenResetDecoded := by
  decide +kernel

/-- MMS_S at OPEN of 32 octets (a device whose IP MTU leaves the TCP header
and twelve octets) on every IP version. -/
private def listenResetMmsS : IpVersion → Nat := fun _ => 32

/-- With MMS_S 32, this initial SYN carrying Timestamps leaves no send room
when Timestamps are used: the listener that offers them can defer it for its
reset. -/
theorem listener_offer_allows_deferring_syn_without_send_room :
    listenSynNeedsReset listenResetMmsS (listenResetRecords true) (listenResetLog true)
      listenResetSrc listenResetDst listenResetInput := by
  refine ⟨listenResetDecoded, 1, listenResetAwaits, rfl, ⟨listenResetNet, rfl, ?_⟩,
    rfl, rfl, ?_, rfl, by decide +kernel⟩
  · exact (Wire.received_accept_iff_decode _ _ _ _ listenResetDecode).2 rfl
  · refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, ?_, ?_⟩
    · intro address same
      exact (Option.some.inj same).symm
    · intro _ remote
      cases remote

/-- The same decoded SYN at the same MMS_S still has send room when the
listener has disabled its Timestamps offer, so it cannot be deferred for a
reset. -/
theorem listener_without_offer_keeps_syn_with_send_room :
    ¬ listenSynNeedsReset listenResetMmsS (listenResetRecords false) (listenResetLog false)
      listenResetSrc listenResetDst listenResetInput := by
  rintro ⟨s, nm, w, _, ⟨net, hn, hr⟩, _, _, _, hholds, hlimit⟩
  have hnet : net = listenResetNet := by exact (Option.some.inj hn).symm
  subst net
  have hs := (Wire.received_accept_iff_decode _ _ _ _ listenResetDecode).mp hr
  change s = listenResetDecoded at hs
  subst s
  have named : nm = 1 := by
    by_contra hne
    simp [Holds, recordAt, listenResetRecords, hne, stateOf, current] at hholds
  subst nm
  exact absurd hlimit (by decide +kernel)

private def activeResetPair : Lookup.Pair Address :=
  ⟨⟨listenResetDst, listenResetDecoded.header.dstPort⟩,
   ⟨listenResetSrc, listenResetDecoded.header.srcPort⟩⟩

private def activeResetOpen : Tagged Unit :=
  ⟨some activeResetPair, some (.active activeResetPair.localSocket.port activeResetPair.remoteSocket),
   .entry (.user 1 (.openActive (some listenResetDst) false none))⟩

private def activeResetLog (offered : Bool) : List (HostEv Unit) :=
  [.conn 1 activeResetOpen, .conn 1 (listenResetSetting offered)]

private def activeResetRecords (offered : Bool) (nm : Nat) : List (Inc Unit) :=
  if nm = 1 then
    [{ start := .fresh, agreed := testAgreed, carried := [],
       own := [activeResetOpen.ev, (listenResetSetting offered).ev], pair := activeResetPair }]
  else []

/-- At MMS_S 32, an unsent active-OPEN SYN-SENT TCB whose Timestamps offer is
enabled can defer a peer `<SYN>` carrying Timestamps, which leaves no send
room once they are counted (`synSentSynNeedsReset`). -/
theorem active_start_offer_allows_deferring_syn_without_send_room :
    synSentSynNeedsReset listenResetMmsS (activeResetRecords true) (activeResetLog true)
      listenResetSrc listenResetDst listenResetInput := by
  refine ⟨listenResetDecoded, 1,
    { start := .fresh, agreed := testAgreed, carried := [],
      own := [activeResetOpen.ev, (listenResetSetting true).ev], pair := activeResetPair },
    [activeResetOpen.ev, (listenResetSetting true).ev],
    rfl, ⟨listenResetNet, rfl, (Wire.received_accept_iff_decode _ _ _ _ listenResetDecode).2 rfl⟩,
    rfl, rfl, by decide +kernel, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩

/-- When the unsent active-OPEN SYN-SENT TCB has disabled its Timestamps offer,
the same `<SYN>` at the same MMS_S still has send room and is rejected by
`synSentSynNeedsReset`. -/
theorem active_start_without_offer_keeps_syn_with_send_room :
    ¬ synSentSynNeedsReset listenResetMmsS (activeResetRecords false) (activeResetLog false)
      listenResetSrc listenResetDst listenResetInput := by
  rintro ⟨s, nm, c, evs, _, ⟨net, hn, hr⟩, _, _, hnm, _, _, _, _, _, hlimit⟩
  have hnet : net = listenResetNet := (Option.some.inj hn).symm
  subst net
  have hs := (Wire.received_accept_iff_decode _ _ _ _ listenResetDecode).mp hr
  change s = listenResetDecoded at hs
  subst s
  have named : nm = 1 := by
    simp [activeResetLog, names] at hnm
    exact hnm
  subst nm
  exact absurd hlimit (by decide +kernel)

/-- Positive & negative witness (`controlOnly` deferred RTO origin in `CLOSING`):
For a `CLOSING` connection whose queued FIN was deferred by the lower layer
(`.lowerDeferred`) so `earliestOutstanding = none`, `earliestRtoPosition`
witnesses the deferred RTO origin (`isSome = true`), whereas without
`.lowerDeferred` (and without outstanding wire octets or UT+KA) it remains
`isSome = false`. -/
private def peerFinSeg : Segment where
  header :=
    { srcPort := 1, dstPort := 2, seq := 100, ack := 200, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 17, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := []

private def peerFinRx : Rx where
  t := 1
  bytes := []
  arrival := { segment := peerFinSeg }
  d := { rcvNxt := 100, rcvWnd := 1024, inWindow := true, tsVal := none,
         invalidate := false, verdict := .accept, action := .process,
         ceHonored := false, queued := [], rttSampleTicks := none }

theorem witness_controlOnly_deferred_rto_pos_neg :
    let evPlain : List (Ev Unit) :=
      [.entry (.wire (.received synRx)), .entry (.wire (.sent synAckTx)),
       .entry (.wire (.received estAckRx)), .entry (.user 1 .close),
       .entry (.wire (.received peerFinRx))]
    let evDef : List (Ev Unit) := evPlain ++ [.entry (.lowerDeferred 2 200 false)]
    closing testAgreed (proj (entries evDef)) = true ∧
    phase testAgreed (proj (entries evDef)) = .synchronized ∧
    timeWait testAgreed (proj (entries evDef)) = false ∧
    (earliestOutstanding testAgreed (proj (entries evDef))).isSome = false ∧
    (userTimeoutNow (entries evDef)).isSome = false ∧
    (earliestRtoPosition testAgreed (entries evDef)).isSome = true ∧
    closing testAgreed (proj (entries evPlain)) = true ∧
    (earliestRtoPosition testAgreed (entries evPlain)).isSome = false := by
  decide +kernel

end Witnesses

#print axioms Witnesses.witness_controlOnly_active_start_ack_pos_neg
#print axioms Witnesses.witness_controlOnly_deferred_rto_pos_neg
#print axioms Witnesses.listener_offer_allows_deferring_syn_without_send_room
#print axioms Witnesses.listener_without_offer_keeps_syn_with_send_room
#print axioms Witnesses.active_start_offer_allows_deferring_syn_without_send_room
#print axioms Witnesses.active_start_without_offer_keeps_syn_with_send_room

#print axioms calls_allowed_projects_to_hostForm
#print axioms calls_finished_no_defer_projects_to_hostForm
#print axioms tcp_recoverable_empty
#print axioms recoverable_of_hostFinished
#print axioms Witnesses.witness_owed_not_finished
#print axioms Witnesses.witness_owed_then_sent_queue
#print axioms Witnesses.witness_unsolicited_reply_rejected
#print axioms Witnesses.witness_abort_flush_interleaved_pos
#print axioms Witnesses.witness_abort_owe_not_finished
#print axioms Witnesses.witness_keep_alive_abort_owe_pos
#print axioms Witnesses.witness_keep_alive_abort_owe_not_finished
#print axioms Witnesses.witness_queue_then_pull_report_pos
#print axioms Witnesses.witness_pending_report_not_finished
#print axioms Witnesses.witness_unsolicited_pull_report_rejected
#print axioms Witnesses.witness_late_ack_no_deferred_refused
#print axioms Witnesses.witness_deferred_below_still_needs_ack_neg
#print axioms Witnesses.witness_deferred_below_ack_pos
#print axioms Witnesses.witness_unsent_seg_pos
#print axioms Witnesses.witness_icmp_below_unified_pos
#print axioms Witnesses.witness_calls_receive_above_pos
#print axioms Witnesses.witness_calls_receive_above_neg
#print axioms Witnesses.witness_local_setting_and_host_refused_pos
#print axioms Witnesses.witness_local_setting_up_neg
#print axioms Witnesses.witness_clock_tick_pos
#print axioms Witnesses.witness_clock_tick_backwards_rejected
#print axioms Witnesses.witness_upper_refusal_pos
#print axioms Witnesses.witness_upper_refusal_neg

end HostCalls
end TcpProtoSpec
