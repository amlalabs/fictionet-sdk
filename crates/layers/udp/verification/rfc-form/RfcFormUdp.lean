import RfcRefines
import RfcFormUdp.Sockets
import Udp.Facts.HostSpec

/-! # `rfc/udp` read as core's `Rfc`

`Udp.Host.form` reads the host rules of `rfc/udp` as they are: the relation
per event `Udp.Host.Step` over the host's state (`Rfc.ofSteps`), from a host
with no receive port and nothing held, under a coherent configuration
(`Facts.Coherent`). Each event comes with facts from IP and the application
(`ReceiveSettings`, the host's addresses, `TunnelPorts`, `SendFacts`,
`HostView`, the host's facts for selecting ephemeral ports); here they are
the configuration's (`Facts`), so the engine does not choose them per event. The
sizes of the sockets' queues are part of the state (`Run.sockets`): a BIND's
answer names the socket it took, and that socket's size counts for its port.

* Below: what IP hands up: an arrival, an ICMP error (a Packet Too Big or
  Fragmentation Needed among them), a probe notice, or an error result for a SEND IP could not carry out (RFC 1122 3.4
  RECV, RECV_ICMP, SEND => result; RFC 1191 6.2; RFC 8201 5.2).
* Above: the application's calls: send, the IP/transport queries, creating
  and closing a receive port, and a receive operation (RFC 768 User
  Interface; RFC 1122 4.1.4).
* Up: UDP's result to the application for each call (including send refusals),
  an ICMP error passed up, a probe notice passed up, an IP SEND error
  indication passed up, and the acknowledgement (with reported source) that a
  send was taken.
* Down: what UDP gives IP: a datagram to send, the request for Port
  Unreachable about an arrival, and the application's advice.

**Queued sends and pulled SEND errors.**
* Refused sends are answered synchronously (`step (.send f req) (.send (.refused r))`),
  exposing the refusal on `Ev.up`.
* Accepted sends in a queued layer split in two events: `take` takes the
  application's send and answers with `reportedSource`, holding `(req,
  reportedSource)` in `Run.sending` with the socket it waits in; `send` applies `rfc/udp`'s `Step` on
  `.send` with `SendOutcome.sent o reportedSource` when UDP hands `o` to IP
  (checking both `SendAllowed` and that any reported source equals `o`'s
  source). The RFCs fix no order among datagrams (RFC 8085 5), so `send` may
  take any held send.
* A held send made from 0.0.0.0 under a bootstrap permission belongs to that
  permission (RFC 1122 3.2.1.3 (a)). A permission given anew to a receive
  port that held none (it ended, or the port was closed and bound again)
  ends the sends still held from 0.0.0.0 on its port (`Taken.ended`): they
  never go to IP, and `failEnded` refuses each to the application as a send
  without the permission.
* IP's `SEND => result` refusal indications (RFC 1122 3.4, 4.1.4) similarly
  split for a call layer whose `unsent` receives the error from below and
  whose `pull` hands it up: `takeError` takes `.sendError reason` from below
  (only when an unmatched send went to IP, `q.errors.length < q.host.sent`)
  and queues it in `Run.errors`; `deliverError` runs `UdpHostSpec.Step` on
  `.sendError reason` and emits `.result (.sendError (.passedUp reason))` on
  `Ev.up`.
* A log is finished when nothing is queued (`q.sending = [] ∧ q.errors = []`).

UDP times nothing: a datagram held for a receive port waits for the
application's receive operation, which RFC 768 leaves to the application. -/

open Machines

namespace Udp.Host

/-- The facts the events come with, fixed for a run.
* `sendFacts` depends on the currently bound receive ports (`List ReceivePort`)
  so `ownsSourcePort` reflects ports bound during the run without contradicting
  a static configuration (RFC 768 Fields & User Interface), and on the receive
  ports that hold the bootstrap permission (`State.bootstrap`, which only the
  application's calls change), which its `bootstrap` reads (`Facts.Coherent`).
* `localFragmentation` is a host-level capability flag (RFC 1122 3.3.3), not a
  per-request toggle.
* `ephemeralDraw` supplies the environment draw for ephemeral port selection
  (RFC 6056 3.3.1, 3.3.3).
* `sockets` are the sockets a run begins with, none of them bound. -/
structure Facts where
  sockets : Sockets
  settings : ReceiveSettings
  hostAddresses : List Address
  sendTunnelPorts : TunnelPorts := noTunnelPorts
  localFragmentation : Bool := false
  /-- By the IP version of the destination, `true` for IPv4. -/
  maxSendOptions : Bool → Option Nat := fun _ => none
  sendFacts : List ReceivePort → List ReceivePort → SendRequest → SendFacts
  host : HostView
  ephemeral : Ephemeral.Facts
  ephemeralDraw : Nat → List ReceivePort → BindRequest → Ephemeral.Draw

/-- The configuration facts are coherent across IP queries, host addresses,
sending, ICMPv6 tunnel validation, and ephemeral port selection:
* `host.addresses = hostAddresses` (one set of host addresses across ICMP,
  bind, send, and IP queries; RFC 1122 4.1.3.6, 4.1.4);
* every address in `hostAddresses` is a valid unicast, nonzero host address
  ("When a host sends any datagram, the IP source address MUST be one of its own
  IP addresses (but not a broadcast or multicast address).", RFC 1122 3.2.1.3;
  "The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It must never
  be assigned to any node.", RFC 4291 2.5.2);
* `host.SourceSound` (`GET_SRCADDR` returns one of the host's unicast nonzero
  addresses of the remote's family, so it always satisfies `SourceOk`;
  RFC 1122 3.3.4.3, 4.1.3.6);
* `ephemeral.Permitted` (RFC 6056 5) and every environment draw is valid for
  `ephemeral` (`(ephemeralDraw ports req).Valid ephemeral`; "random() is a
  function that returns a 32-bit pseudo-random unsigned integer number.  Note
  that the output needs to be unpredictable, and typical implementations of
  POSIX random() function do not necessarily meet this requirement.", RFC 6056
  3.3.1; "The remote IP address is the primary separator and must be included
  in the offset calculation.", RFC 6056 3.3.3);
* for every bound port list `ports`, list `boots` of the ports holding the
  bootstrap permission, and send request `req`, `sendFacts ports boots req`:
  - uses `hostAddresses`, `sendTunnelPorts`, the host-level `localFragmentation`
    (RFC 1122 3.3.3: "A host that does not implement local fragmentation MUST
    ensure that the transport layer (for TCP) or the application layer (for UDP)
    obtains MMS_S from the IP layer and does not send a datagram exceeding MMS_S
    in size.");
  - sets `ownsSourcePort = true` whenever `req.srcPort = 0` or a bound receive
    port in `ports` owns `req.srcPort` (RFC 768 Fields: "Source Port is an
    optional field, when meaningful, it indicates the port of the sending
    process, and may be assumed to be the port to which a reply should be
    addressed in the absence of any other information.  If not used, a value of
    zero is inserted.");
  - sets `bootstrap` exactly when a port of `boots` is the send's source port:
    the sending binding holds the permission to send from the unspecified
    address while the host acquires its address, given and taken back by the
    application's calls (`Event.permitBootstrap`, `Event.endBootstrap`) and
    read from the host's state at each send; a held send whose permission
    ended (`Taken.ended`) is refused with `bootstrap` off ("This host on this network.  MUST
    NOT be sent, except as a source address as part of an initialization
    procedure by which the host learns its own IP address.", RFC 1122 3.2.1.3
    (a));
  - when `req.options = []` (no IPv6 extension headers / Routing header on the
    send), has no active Routing header in the checksum pseudo-header
    (`f.route = [] ∨ f.routeSegmentsLeft = 0`; RFC 8200 8.1: "If the IPv6 packet
    contains a Routing header, the Destination Address used in the pseudo-header
    is that of the final destination.  At the originating node, that address
    will be in the last element of the Routing header; at the recipient(s), that
    address will be in the Destination Address field of the IPv6 header.");
  - uses IP's `GET_SRCADDR` as `chosenSource` (RFC 1122 3.4, 4.1.4);
  - has as `mmsS` the most that the Length field can say, and not IP's
    MMS_S. This UDP does not ask for the size of a path, so its rules do not
    say that a datagram is no longer than MMS_S (RFC 1122 3.3.3), nor than
    the PMTU estimate when it may not be fragmented (RFC 1191 6.2). IP
    judges that when UDP hands it the datagram, and refuses one that is too
    long. Of the whole host the stack's statement says it (`InOnePiece`). -/
def Facts.Coherent (facts : Facts) : Prop :=
  facts.host.addresses = facts.hostAddresses ∧
  (∀ s ∈ facts.sockets, HoldsLeast s.toQueueSize ∧ s.port = none) ∧
  (∀ a ∈ facts.hostAddresses, a.groupAddress = false ∧ a.zero = false) ∧
  facts.host.SourceSound ∧
  facts.ephemeral.Permitted ∧
  (∀ k ports req, (facts.ephemeralDraw k ports req).Valid facts.ephemeral) ∧
  ∀ ports boots : List ReceivePort, ∀ req : SendRequest,
    let f := facts.sendFacts ports boots req
    f.hostAddresses = facts.hostAddresses ∧
    f.tunnelPorts = facts.sendTunnelPorts ∧
    f.localFragmentation = facts.localFragmentation ∧
    f.sendQueues = none ∧
    f.maxOptions = facts.maxSendOptions req.destination.isV4 ∧
    ((req.srcPort = 0 ∨ ∃ p ∈ ports, p.port = req.srcPort) → f.ownsSourcePort = true) ∧
    f.bootstrap = boots.any (fun p => p.port == req.srcPort) ∧
    (req.options = [] → f.route = [] ∨ f.routeSegmentsLeft = 0) ∧
    f.chosenSource = facts.host.services.getSrcAddr req.destination (req.tos.getD 0) ∧
    f.mmsS = lengthLimit req.destination.isV4 0

/-- An event at UDP's sides:
* `step`: an event of `rfc/udp` carried out in one step (arrivals, ICMP
  errors, probe notices, queries, binds, closes, receives, synchronous
  send refusals or sends, synchronous send-error pass-ups);
* `bound`: a BIND that creates the receive port `p` at the socket `slot`;
* `take`: an application's send validated against `SendAllowed` and queued at
  the socket `slot`, whose queue is long enough for its options and data, reporting `reportedSource`;
* `send`: a queued send handed to IP under `rfc/udp`'s send rule;
* `failSend`: a queued send that can no longer be sent (its source is no
  longer the host's, RFC 1122 4.1.3.6), popped and refused up to the
  application under `rfc/udp`'s send rule;
* `failEnded`: a queued send whose bootstrap permission ended
  (`Taken.ended`), popped and refused up to the application under
  `rfc/udp`'s send rule with that permission off;
* `takeError`: an IP `SEND => result` refusal received from below and queued
  for `pull`;
* `deliverError`: a queued IP `SEND => result` refusal handed up to the
  application under `rfc/udp`'s `sendError` rule;
* `upperRefusal`: an upper-layer refusal of an asynchronous upcall, taken
  without changing UDP's host state. -/
inductive Ev (Message : Type) where
  | step (event : Event Message) (result : Result Message)
  | bound (h : List Address) (f : Ephemeral.Facts) (d : Ephemeral.Draw) (req : BindRequest) (places : Option Nat)
      (p : ReceivePort) (slot : Nat)
  | take (f : SendFacts) (req : SendRequest) (reportedSource : Option Address) (slot : Nat)
  | send (f : SendFacts) (req : SendRequest) (reportedSource : Option Address) (o : IpSend)
  | failSend (f : SendFacts) (req : SendRequest) (reportedSource : Option Address) (r : SendRefusal)
  | failEnded (f : SendFacts) (req : SendRequest) (reportedSource : Option Address) (r : SendRefusal)
  | takeError (reason : StackBoundary.SendRefusal)
  | deliverError (reason : StackBoundary.SendRefusal)
  | upperRefusal

/-- A send taken and not yet given to IP: the application's request, the
source reported for it, the socket whose queue it waits in, and whether the bootstrap permission it was made
under has ended (`ended`). RFC 1122 3.2.1.3 (a): 0.0.0.0 "MUST NOT be sent,
except as a source address as part of an initialization procedure by which
the host learns its own IP address". A send made from 0.0.0.0 is part of the
procedure of the permission it was made under; once that permission has
ended, a later one on the same port does not make it part of another, and it
never goes from 0.0.0.0. -/
structure Taken where
  req : SendRequest
  source : Option Address
  slot : Nat
  ended : Bool := false

/-- The send `req` names the unspecified IPv4 address from port `port`: what
only a binding of that port holding the bootstrap permission may send. -/
def FromZero (port : Nat) (req : SendRequest) : Bool :=
  req.srcPort == port && req.source.any (fun a => a.isV4 && a.zero)

/-- The event `e` with result `r`, on the host `st`, ends the send `req`: it
gives the bootstrap permission to a receive port `p` that did not hold it,
and `req` was sent from 0.0.0.0 on `p`'s port, so under a permission that
has ended (the port's own, ended by `endBootstrap`, or a receive port's of
that port that was closed). -/
def EndsSend {Message : Type} (st : State) : Event Message → Result Message → SendRequest → Bool
  | .permitBootstrap p, .bootstrap .permitted, req => !(st.bootstrap.contains p) && FromZero p.port req
  | _, _, _ => false

/-- A held send after the event `e` with result `r` on the host `st`: ended
when it was, or when `e` ends it (`EndsSend`). -/
def Taken.after {Message : Type} (st : State) (e : Event Message) (r : Result Message)
    (t : Taken) : Taken :=
  { t with ended := t.ended || EndsSend st e r t.req }

/-- An event that gives no receive port the bootstrap permission ends no send. -/
theorem Taken.after_eq_self {Message : Type} {st : State} {e : Event Message} {r : Result Message}
    (h : ∀ p, e = .permitBootstrap p → r = .bootstrap .permitted → False) (t : Taken) :
    t.after st e r = t := by
  cases e with
  | permitBootstrap p =>
    cases r with
    | bootstrap b =>
      cases b with
      | permitted => exact (h p rfl rfl).elim
      | _ => simp [Taken.after, EndsSend]
    | _ => simp [Taken.after, EndsSend]
  | _ => simp [Taken.after, EndsSend]

/-- An event that gives no receive port the bootstrap permission keeps the
sends taken as they are. -/
theorem sending_after_eq_self {Message : Type} {st : State} {e : Event Message}
    {r : Result Message} (h : ∀ p, e = .permitBootstrap p → r = .bootstrap .permitted → False)
    (ts : List Taken) : ts.map (Taken.after st e r) = ts := by
  conv => rhs; rw [← List.map_id ts]
  exact List.map_congr_left (fun t _ => Taken.after_eq_self h t)

/-- The reading's state: the host's state, the sends taken and not yet given
to IP, IP's SEND error indications taken from below and not yet handed up
to the application, the count of RFC 6056 ephemeral port selections run, and
the sockets with their memory. -/
structure Run where
  host : State
  sending : List Taken := []
  errors : List StackBoundary.SendRefusal := []
  ephemeralBinds : Nat := 0
  sockets : Sockets := []

/-- The send `req` is from 0.0.0.0 to 255.255.255.255, and the socket `s` has the bootstrap permission for it. -/
def Run.permits (q : Run) (req : SendRequest) (s : SocketMemory) : Bool :=
  req.source.any (fun a => a.isV4 && a.zero) && req.destination.octets == [255, 255, 255, 255] &&
    s.port.any fun p => q.host.bootstrap.contains p && p.port == req.srcPort

/-- The queues that the send `req` may wait in, each with what waits in it: that of the socket that permits `req`, or when
none does those of all sockets. -/
def Run.sendQueues (q : Run) (req : SendRequest) : List SendQueue :=
  (q.sockets.zipIdx.filter fun (s, _) => q.permits req s || !q.sockets.any (q.permits req)).map fun (s, slot) =>
    { toQueueSize := s.toQueueSize, waiting := (q.sending.filter (·.slot == slot)).map (queuedLen ·.req) }

/-- The event comes with the configuration's facts (including the bound-port
dependent `sendFacts` and environment-supplied ephemeral draw for `.bind`), and
with the sizes of the sockets and the sends that wait as they are (`Run.sockets`, `Run.sendQueues`). -/
def Ev.Factual {Message : Type} (facts : Facts) (q : Run) : Ev Message → Prop
  | .step (.arrival s _) _ | .step (.acquiredArrival s _) _ =>
      s = { facts.settings with receiveBuffer := q.sockets.receiveBuffer }
  | .step (.icmp h tp _) _ => h = facts.hostAddresses ∧ tp = facts.sendTunnelPorts
  | .step (.send f req) _ =>
      f = { facts.sendFacts q.host.ports q.host.bootstrap req with
            sendQueues := some (q.sendQueues req) }
  | .step (.query host _) _ => host = facts.host
  | .step (.bind h f d req mp) _ | .bound h f d req mp _ _ =>
      h = facts.hostAddresses ∧ f = facts.ephemeral ∧
      d = facts.ephemeralDraw q.ephemeralBinds q.host.ports req ∧
      mp = some q.sockets.places
  | .take f req _ _ => f = facts.sendFacts q.host.ports q.host.bootstrap req
  | .send f req _ _ => f = facts.sendFacts q.host.ports q.host.bootstrap req
  | .failSend f req _ _ => f = facts.sendFacts q.host.ports q.host.bootstrap req
  | .failEnded f req _ _ => f = facts.sendFacts q.host.ports q.host.bootstrap req
  | _ => True

/-- The updated ephemeral bind counter after a single `Event` / `Result` step:
incremented whenever an ephemeral port selection (`req.port = 0`) ran to a
selected port or `noEphemeralPort`. -/
def nextEphemeralBinds {Message : Type} (n : Nat) : Event Message → Result Message → Nat
  | .bind _ _ _ req _, .bind (.bound _) => if req.port = 0 then n + 1 else n
  | .bind _ _ _ req _, .bind (.refused .noEphemeralPort) => if req.port = 0 then n + 1 else n
  | _, _ => n

/-- The sockets after an event in one step: a closed receive port leaves its socket free. -/
def nextSockets {Message : Type} (sockets : Sockets) : Event Message → Sockets
  | .close p => sockets.close p
  | _ => sockets

/-- One event, over the reading's state, by the rules of `rfc/udp`.
* A BIND that succeeds is no `step`: it is `bound`, which names a socket that
  has memory and was free.
* Synchronous `.step (.sendError _)` requires `q.errors.length < q.host.sent`,
  preserving `q.errors.length ≤ q.host.sent` so synchronous and queued SEND
  error paths can never double-consume `q.host.sent` (RFC 1122 3.4; RFC 791 3.3).
* Unclaimed arrivals lift RFC 1122 4.1.3.1's Port Unreachable `SHOULD` to
  required in the claim form whenever `¬ IcmpErrorForbidden a ctx.addrs`
  (while `rfc/udp` itself keeps RFC 1122 4.1.3.1 as `SHOULD` verbatim), so
  closed-port ICMP Port Unreachable (consequence D8) follows from `Udp.Host.form`.
* Queued `.take` validates that the send and `rep` are currently allowed by
  `SendAllowed`; if a queued send may no longer go, `.failSend` pops and refuses
  it rather than deadlocking `q.sending`. -/
def RunStep {Message : Type} (q : Run) : Ev Message → Run → Prop
  | .step e r, q' =>
      (∀ reason, e = .sendError reason → q.errors.length < q.host.sent) ∧
      (∀ s a pu, e = .arrival s a → r = .arrival (.unclaimed pu) →
        ∀ ctx, a.ctx s = some ctx → ¬ IcmpErrorForbidden a ctx.addrs → pu = true) ∧
      (∀ p, r ≠ .bind (.bound p)) ∧
      Step q.host e r q'.host ∧ q'.sending = q.sending.map (Taken.after q.host e r) ∧
      q'.errors = q.errors ∧ q'.ephemeralBinds = nextEphemeralBinds q.ephemeralBinds e r ∧
      q'.sockets = nextSockets q.sockets e
  | .bound h f d req mp p slot, q' =>
      q.sockets.Free slot ∧
      Step q.host (Event.bind (Message := Message) h f d req mp) (.bind (.bound p)) q'.host ∧
      q'.sending = q.sending ∧ q'.errors = q.errors ∧
      q'.ephemeralBinds =
        nextEphemeralBinds (Message := Message) q.ephemeralBinds (.bind h f d req mp) (.bind (.bound p)) ∧
      q'.sockets = q.sockets.bind slot p
  | .take f req rep slot, q' =>
      (∃ o, SendAllowed f req (.sent o rep)) ∧
      q.sockets.Holds slot (queuedLen req) ∧
      q'.host = q.host ∧ q'.sending = q.sending ++ [⟨req, rep, slot, false⟩] ∧ q'.errors = q.errors ∧
      q'.ephemeralBinds = q.ephemeralBinds ∧ q'.sockets = q.sockets
  | .send f req rep o, q' =>
      (∃ pre slot post, q.sending = pre ++ ⟨req, rep, slot, false⟩ :: post ∧ q'.sending = pre ++ post) ∧
      Step q.host (Event.send (Message := Message) f req) (.send (.sent o rep)) q'.host ∧
      q'.errors = q.errors ∧ q'.ephemeralBinds = q.ephemeralBinds ∧ q'.sockets = q.sockets
  | .failSend f req rep r, q' =>
      (∃ pre slot post, q.sending = pre ++ ⟨req, rep, slot, false⟩ :: post ∧ q'.sending = pre ++ post) ∧
      Step q.host (Event.send (Message := Message) f req) (.send (.refused r)) q'.host ∧
      q'.errors = q.errors ∧ q'.ephemeralBinds = q.ephemeralBinds ∧ q'.sockets = q.sockets
  | .failEnded f req rep r, q' =>
      (∃ pre slot post, q.sending = pre ++ ⟨req, rep, slot, true⟩ :: post ∧ q'.sending = pre ++ post) ∧
      Step q.host (Event.send (Message := Message) { f with bootstrap := false } req)
        (.send (.refused r)) q'.host ∧
      q'.errors = q.errors ∧ q'.ephemeralBinds = q.ephemeralBinds ∧ q'.sockets = q.sockets
  | .takeError reason, q' =>
      q.errors.length < q.host.sent ∧ q'.host = q.host ∧ q'.sending = q.sending ∧
        q'.errors = q.errors ++ [reason] ∧ q'.ephemeralBinds = q.ephemeralBinds ∧ q'.sockets = q.sockets
  | .deliverError reason, q' =>
      (∃ pre post, q.errors = pre ++ reason :: post ∧ q'.errors = pre ++ post) ∧
        Step q.host (Event.sendError (Message := Message) reason)
          (.sendError (.passedUp reason)) q'.host ∧
        q'.sending = q.sending ∧ q'.ephemeralBinds = q.ephemeralBinds ∧ q'.sockets = q.sockets
  | .upperRefusal, q' => q' = q

/-! ### The arms of `RunStep`, by name

Each arm of `RunStep` is one chain. Each is also a structure, one named field
per fact in the arm's order, with `runStep_<arm>_iff` between the arm and the
structure, proved from the chain of fields `mk_iff` states for it
(`<structure>_fields`); `RunStep` itself is unchanged. -/

section RunStepArms

variable {Message : Type}

/-- `RunStep` at `.step e r`, by name. -/
@[mk_iff runAtStep_fields]
structure RunAtStep (q : Run) (e : Event Message) (r : Result Message) (q' : Run) : Prop where
  /-- A synchronous SEND error has a send to answer. -/
  send_error_room : ∀ reason, e = .sendError reason → q.errors.length < q.host.sent
  /-- An unclaimed arrival not forbidden an ICMP error asks for Port Unreachable. -/
  unreachable : ∀ s a pu, e = .arrival s a → r = .arrival (.unclaimed pu) →
    ∀ ctx, a.ctx s = some ctx → ¬ IcmpErrorForbidden a ctx.addrs → pu = true
  /-- A BIND that succeeds is `bound`. -/
  not_bound : ∀ p, r ≠ .bind (.bound p)
  /-- The host steps by `rfc/udp`. -/
  step : Step q.host e r q'.host
  /-- The sends taken stay, those the event ends ended. -/
  sending : q'.sending = q.sending.map (Taken.after q.host e r)
  /-- The SEND errors taken stay. -/
  errors : q'.errors = q.errors
  /-- The ephemeral selections are counted. -/
  ephemeral_binds : q'.ephemeralBinds = nextEphemeralBinds q.ephemeralBinds e r
  /-- A closed port leaves its socket free. -/
  sockets : q'.sockets = nextSockets q.sockets e

theorem runStep_step_iff {q q' : Run} {e : Event Message} {r : Result Message} :
    RunStep q (.step e r) q' ↔ RunAtStep q e r q' := by
  simp only [runAtStep_fields]
  exact Iff.rfl

/-- `RunStep` at `.bound h f d req places p slot`, by name. -/
@[mk_iff runAtBound_fields]
structure RunAtBound (q : Run) (h : List Address) (f : Ephemeral.Facts) (d : Ephemeral.Draw) (req : BindRequest)
    (places : Option Nat) (p : ReceivePort) (slot : Nat) (q' : Run) : Prop where
  /-- The socket has memory and was free. -/
  free : q.sockets.Free slot
  /-- The host creates the receive port by `rfc/udp`. -/
  step : Step q.host (Event.bind (Message := Message) h f d req places) (.bind (.bound p)) q'.host
  /-- The sends taken stay. -/
  sending : q'.sending = q.sending
  /-- The SEND errors taken stay. -/
  errors : q'.errors = q.errors
  /-- The ephemeral selections are counted. -/
  ephemeral_binds : q'.ephemeralBinds =
    nextEphemeralBinds (Message := Message) q.ephemeralBinds (.bind h f d req places) (.bind (.bound p))
  /-- The socket is bound to it. -/
  sockets : q'.sockets = q.sockets.bind slot p

theorem runStep_bound_iff {q q' : Run} {h : List Address} {f : Ephemeral.Facts} {d : Ephemeral.Draw} {req : BindRequest}
    {places : Option Nat} {p : ReceivePort} {slot : Nat} :
    RunStep (Message := Message) q (.bound h f d req places p slot) q' ↔
      RunAtBound (Message := Message) q h f d req places p slot q' := by
  simp only [runAtBound_fields]
  exact Iff.rfl

/-- `RunStep` at `.take f req rep slot`, by name. -/
@[mk_iff runAtTake_fields]
structure RunAtTake (q : Run) (f : SendFacts) (req : SendRequest) (rep : Option Address) (slot : Nat) (q' : Run) :
    Prop where
  /-- The send is allowed now. -/
  allowed : ∃ o, SendAllowed f req (.sent o rep)
  /-- The queue of the socket is long enough. -/
  holds : q.sockets.Holds slot (queuedLen req)
  /-- The host's state stays. -/
  host : q'.host = q.host
  /-- The send is taken, after the others. -/
  sending : q'.sending = q.sending ++ [⟨req, rep, slot, false⟩]
  /-- The SEND errors taken stay. -/
  errors : q'.errors = q.errors
  /-- The ephemeral count stays. -/
  ephemeral_binds : q'.ephemeralBinds = q.ephemeralBinds
  /-- The sockets stay. -/
  sockets : q'.sockets = q.sockets

theorem runStep_take_iff {q q' : Run} {f : SendFacts} {req : SendRequest} {rep : Option Address}
    {slot : Nat} : RunStep (Message := Message) q (.take f req rep slot) q' ↔ RunAtTake q f req rep slot q' := by
  simp only [runAtTake_fields]
  exact Iff.rfl

/-- `RunStep` at `.send f req rep o`, by name. -/
@[mk_iff runAtSend_fields]
structure RunAtSend (q : Run) (f : SendFacts) (req : SendRequest) (rep : Option Address) (o : IpSend)
    (q' : Run) : Prop where
  /-- The send was taken, its permission not ended, and leaves the sends taken. -/
  held : ∃ pre slot post, q.sending = pre ++ ⟨req, rep, slot, false⟩ :: post ∧ q'.sending = pre ++ post
  /-- The host sends it by `rfc/udp`. -/
  step : Step q.host (Event.send (Message := Message) f req) (.send (.sent o rep)) q'.host
  /-- The SEND errors taken stay. -/
  errors : q'.errors = q.errors
  /-- The ephemeral count stays. -/
  ephemeral_binds : q'.ephemeralBinds = q.ephemeralBinds
  /-- The sockets stay. -/
  sockets : q'.sockets = q.sockets

theorem runStep_send_iff {q q' : Run} {f : SendFacts} {req : SendRequest} {rep : Option Address}
    {o : IpSend} :
    RunStep (Message := Message) q (.send f req rep o) q' ↔ RunAtSend (Message := Message) q f req rep o q' := by
  simp only [runAtSend_fields]
  exact Iff.rfl

/-- `RunStep` at `.failSend f req rep r`, by name. -/
@[mk_iff runAtFailSend_fields]
structure RunAtFailSend (q : Run) (f : SendFacts) (req : SendRequest) (rep : Option Address)
    (r : SendRefusal) (q' : Run) : Prop where
  /-- The send was taken, its permission not ended, and leaves the sends taken. -/
  held : ∃ pre slot post, q.sending = pre ++ ⟨req, rep, slot, false⟩ :: post ∧ q'.sending = pre ++ post
  /-- The host refuses it by `rfc/udp`. -/
  step : Step q.host (Event.send (Message := Message) f req) (.send (.refused r)) q'.host
  /-- The SEND errors taken stay. -/
  errors : q'.errors = q.errors
  /-- The ephemeral count stays. -/
  ephemeral_binds : q'.ephemeralBinds = q.ephemeralBinds
  /-- The sockets stay. -/
  sockets : q'.sockets = q.sockets

theorem runStep_failSend_iff {q q' : Run} {f : SendFacts} {req : SendRequest}
    {rep : Option Address} {r : SendRefusal} :
    RunStep (Message := Message) q (.failSend f req rep r) q' ↔
      RunAtFailSend (Message := Message) q f req rep r q' := by
  simp only [runAtFailSend_fields]
  exact Iff.rfl

/-- `RunStep` at `.failEnded f req rep r`, by name. -/
@[mk_iff runAtFailEnded_fields]
structure RunAtFailEnded (q : Run) (f : SendFacts) (req : SendRequest) (rep : Option Address)
    (r : SendRefusal) (q' : Run) : Prop where
  /-- The send was taken, its permission ended, and leaves the sends taken. -/
  held : ∃ pre slot post, q.sending = pre ++ ⟨req, rep, slot, true⟩ :: post ∧ q'.sending = pre ++ post
  /-- The host refuses it by `rfc/udp`, the permission off. -/
  step : Step q.host (Event.send (Message := Message) { f with bootstrap := false } req)
    (.send (.refused r)) q'.host
  /-- The SEND errors taken stay. -/
  errors : q'.errors = q.errors
  /-- The ephemeral count stays. -/
  ephemeral_binds : q'.ephemeralBinds = q.ephemeralBinds
  /-- The sockets stay. -/
  sockets : q'.sockets = q.sockets

theorem runStep_failEnded_iff {q q' : Run} {f : SendFacts} {req : SendRequest}
    {rep : Option Address} {r : SendRefusal} :
    RunStep (Message := Message) q (.failEnded f req rep r) q' ↔
      RunAtFailEnded (Message := Message) q f req rep r q' := by
  simp only [runAtFailEnded_fields]
  exact Iff.rfl

/-- `RunStep` at `.takeError reason`, by name. -/
@[mk_iff runAtTakeError_fields]
structure RunAtTakeError (q : Run) (reason : StackBoundary.SendRefusal) (q' : Run) : Prop where
  /-- A send went to IP that no error answered yet. -/
  room : q.errors.length < q.host.sent
  /-- The host's state stays. -/
  host : q'.host = q.host
  /-- The sends taken stay. -/
  sending : q'.sending = q.sending
  /-- The error is taken, after the others. -/
  errors : q'.errors = q.errors ++ [reason]
  /-- The ephemeral count stays. -/
  ephemeral_binds : q'.ephemeralBinds = q.ephemeralBinds
  /-- The sockets stay. -/
  sockets : q'.sockets = q.sockets

theorem runStep_takeError_iff {q q' : Run} {reason : StackBoundary.SendRefusal} :
    RunStep (Message := Message) q (.takeError reason) q' ↔ RunAtTakeError q reason q' := by
  simp only [runAtTakeError_fields]
  exact Iff.rfl

/-- `RunStep` at `.deliverError reason`, by name. -/
@[mk_iff runAtDeliverError_fields]
structure RunAtDeliverError (q : Run) (reason : StackBoundary.SendRefusal) (q' : Run) : Prop where
  /-- The error was taken, and leaves the errors taken. -/
  held : ∃ pre post, q.errors = pre ++ reason :: post ∧ q'.errors = pre ++ post
  /-- The host passes it up by `rfc/udp`. -/
  step : Step q.host (Event.sendError (Message := Message) reason)
    (.sendError (.passedUp reason)) q'.host
  /-- The sends taken stay. -/
  sending : q'.sending = q.sending
  /-- The ephemeral count stays. -/
  ephemeral_binds : q'.ephemeralBinds = q.ephemeralBinds
  /-- The sockets stay. -/
  sockets : q'.sockets = q.sockets

theorem runStep_deliverError_iff {q q' : Run} {reason : StackBoundary.SendRefusal} :
    RunStep (Message := Message) q (.deliverError reason) q' ↔
      RunAtDeliverError (Message := Message) q reason q' := by
  simp only [runAtDeliverError_fields]
  exact Iff.rfl

end RunStepArms

/-- What IP hands UDP: an arrival, an ICMP error (among them a Packet Too Big
or Fragmentation Needed, RFC 1191 6.2; RFC 8201 5.2), a notice that a path's
PMTU may be probed (RFC 1191 3; RFC 8201 4), or an error result for a SEND IP
could not carry out (RFC 1122 3.4). -/
inductive FromIp (Message : Type) where
  | arrival (a : Arrival)
  | acquired (a : Arrival)
  | icmp (e : IcmpError Message)
  | probeDue (n : PathNotice)
  | sendError (reason : StackBoundary.SendRefusal)

/-- What the application asks of UDP: the requests of the shared `ToUdp`
(`crates/interfaces/datagrams-with-ports`), each receive port named by its record.
`receive` is the receive operation (RFC 768 User Interface; RFC 1122 4.1.4
and 3.4 RECV), `ToUdp::Receive`: a datagram goes up only as its result. -/
inductive Call where
  | send (req : SendRequest)
  | query (q : Query)
  | bind (req : BindRequest)
  | close (p : ReceivePort)
  | receive (p : ReceivePort) (bufCap : Option Nat := none)
  | permitBootstrap (p : ReceivePort)
  | endBootstrap (p : ReceivePort)
  | upperRefusal

/-- What UDP gives the application: an event's result, a receive port created
at the socket `slot`, or that a send was taken (with its reported source) and
waits in the queue of the socket `slot`. -/
inductive Up (Message : Type) where
  | result (r : Result Message)
  | bound (p : ReceivePort) (slot : Nat)
  | taken (req : SendRequest) (reportedSource : Option Address) (slot : Nat)

/-- What UDP gives IP. -/
inductive ToIp where
  | send (o : IpSend)
  | portUnreachable (a : Arrival)
  | advise (positive : Bool) (localAddress remote : Address) (tos : UInt8)

/-- What an event takes from IP. -/
def Ev.below {Message : Type} : Ev Message → List (FromIp Message)
  | .step (.arrival _ a) _ => [.arrival a]
  | .step (.acquiredArrival _ a) _ => [.acquired a]
  | .step (.icmp _ _ err) _ => [.icmp err]
  | .step (.probeDue n) _ => [.probeDue n]
  | .step (.sendError reason) _ => [.sendError reason]
  | .takeError reason => [.sendError reason]
  | _ => []

/-- What an event takes from the application. -/
def Ev.above {Message : Type} : Ev Message → List Call
  | .step (.send _ req) _ => [.send req]
  | .step (.query _ q) _ => [.query q]
  | .step (.bind _ _ _ req _) _ | .bound _ _ _ req _ _ _ => [.bind req]
  | .step (.close p) _ => [.close p]
  | .step (.receive p cap) _ => [.receive p cap]
  | .step (.permitBootstrap p) _ => [.permitBootstrap p]
  | .step (.endBootstrap p) _ => [.endBootstrap p]
  | .take _ req _ _ => [.send req]
  | .upperRefusal => [.upperRefusal]
  | _ => []

/-- What an event gives the application: the result of its call (including
synchronous send refusals), an ICMP error passed up, a probe notice passed
up, a queued send refused when it no longer fits, an IP SEND error
passed up, or that a send was taken with its reported source. -/
def Ev.up {Message : Type} : Ev Message → List (Up Message)
  | .step (.arrival ..) _ => []
  | .step (.acquiredArrival ..) _ => []
  | .step (.icmp ..) (.icmp (.passedUp p err)) => [.result (.icmp (.passedUp p err))]
  | .step (.icmp ..) _ => []
  | .step (.probeDue _) (.probe (.notified n)) => [.result (.probe (.notified n))]
  | .step (.probeDue _) _ => []
  | .step _ r => [.result r]
  | .bound _ _ _ _ _ p slot => [.bound p slot]
  | .take _ req rep slot => [.taken req rep slot]
  | .send .. => []
  | .failSend _ _ _ r => [.result (.send (.refused r))]
  | .failEnded _ _ _ r => [.result (.send (.refused r))]
  | .takeError _ => []
  | .deliverError reason => [.result (.sendError (.passedUp reason))]
  | .upperRefusal => []

/-- What an event gives IP. -/
def Ev.down {Message : Type} : Ev Message → List ToIp
  | .step (.arrival _ a) (.arrival (.unclaimed true)) => [.portUnreachable a]
  | .step (.send ..) (.send (.sent o _)) => [.send o]
  | .send _ _ _ o => [.send o]
  | _ => []

/-- The host rules of `rfc/udp` as core reads an RFC spec, under a coherent
configuration (`Facts.Coherent`). -/
def form (Message : Type) (facts : Facts) :
    Rfc (Ev Message) (FromIp Message) (Up Message) Call ToIp :=
  Rfc.ofSteps (fun q : Run => facts.Coherent ∧ q = { host := { ports := [] }, sockets := facts.sockets })
    (fun q e q' => e.Factual facts q ∧ RunStep q e q')
    (fun q => q.sending = [] ∧ q.errors = [])
    Ev.below Ev.above Ev.up Ev.down (fun _ => none)

/-- `RunStep` preserves `q.errors.length ≤ q.host.sent`: synchronous and queued
SEND error events can never double-consume `q.host.sent` (RFC 1122 3.4;
RFC 791 3.3). -/
theorem runStep_errors_le_sent {Message : Type} {q q' : Run} {e : Ev Message}
    (hle : q.errors.length ≤ q.host.sent) (h : RunStep q e q') :
    q'.errors.length ≤ q'.host.sent := by
  cases e with
  | step ev r =>
    have h := runStep_step_iff.1 h
    have hse := h.send_error_room
    have hstep := h.step
    rw [h.errors]
    cases ev with
    | arrival _ _ =>
      cases r with
      | arrival ar => obtain ⟨-, hh⟩ := hstep; rw [hh]; cases ar <;> exact hle
      | _ => cases hstep
    | acquiredArrival _ _ =>
      cases r with
      | arrival ar => obtain ⟨-, hh⟩ := hstep; rw [hh]; cases ar <;> exact hle
      | _ => cases hstep
    | permitBootstrap _ =>
      cases r with
      | bootstrap b =>
        cases b with
        | permitted => obtain ⟨-, -, hh⟩ := hstep; rw [hh]; exact hle
        | refused => rw [hstep]; exact hle
        | ended => cases hstep
      | _ => cases hstep
    | endBootstrap _ =>
      cases r with
      | bootstrap b =>
        cases b with
        | ended => rw [hstep]; exact hle
        | _ => cases hstep
      | _ => cases hstep
    | icmp _ _ _ =>
      cases r with
      | icmp _ => obtain ⟨-, hh⟩ := hstep; rw [hh]; exact hle
      | _ => cases hstep
    | send _ _ =>
      cases r with
      | send so =>
        obtain ⟨-, hh⟩ := hstep
        rw [hh]
        cases so <;> dsimp only <;> omega
      | _ => cases hstep
    | bind _ _ _ _ _ =>
      cases r with
      | bind _ => obtain ⟨-, hh⟩ := hstep; rw [hh]; exact hle
      | _ => cases hstep
    | query _ _ =>
      cases r with
      | reply _ => obtain ⟨-, hh⟩ := hstep; rw [hh]; exact hle
      | _ => cases hstep
    | close _ =>
      cases r with
      | closed => rw [hstep]; exact hle
      | _ => cases hstep
    | receive _ cap =>
      cases r with
      | received _ => obtain ⟨_, -, hh⟩ := hstep; rw [hh]; exact hle
      | receiveTooSmall _ =>
        cases cap with
        | none => cases hstep
        | some _ => obtain ⟨-, hh⟩ := hstep; rw [hh]; exact hle
      | _ => cases hstep
    | probeDue _ =>
      cases r with
      | probe pr =>
        cases pr with
        | notified _ => obtain ⟨-, hh⟩ := hstep; rw [hh]; exact hle
        | declined => rw [hstep]; exact hle
      | _ => cases hstep
    | sendError _ =>
      cases r with
      | sendError sr =>
        cases sr with
        | passedUp _ =>
          have hlt := hse _ rfl
          obtain ⟨-, -, hh⟩ := hstep
          rw [hh]
          dsimp only
          omega
      | _ => cases hstep
  | bound _ _ _ _ _ _ _ =>
    have h := runStep_bound_iff.1 h
    rw [h.step.2, h.errors]; exact hle
  | take _ _ _ _ =>
    have h := runStep_take_iff.1 h
    rw [h.host, h.errors]; exact hle
  | send _ _ _ _ =>
    have h := runStep_send_iff.1 h
    obtain ⟨-, hh⟩ := h.step
    rw [hh, h.errors]; dsimp only; omega
  | failSend _ _ _ _ =>
    have h := runStep_failSend_iff.1 h
    obtain ⟨-, hh⟩ := h.step
    rw [hh, h.errors]; exact hle
  | failEnded _ _ _ _ =>
    have h := runStep_failEnded_iff.1 h
    obtain ⟨-, hh⟩ := h.step
    rw [hh, h.errors]; exact hle
  | takeError _ =>
    have h := runStep_takeError_iff.1 h
    have hlt := h.room
    rw [h.host, h.errors, List.length_append, List.length_singleton]; omega
  | deliverError _ =>
    have h := runStep_deliverError_iff.1 h
    obtain ⟨pre, post, hq, hq'⟩ := h.held
    obtain ⟨_, -, hh⟩ := h.step
    rw [hq', hh]
    rw [hq] at hle
    simp only [List.length_append, List.length_cons] at hle ⊢
    omega
  | upperRefusal =>
    subst h; exact hle

/-- In this reading, one RFC step on an arrival uses the configuration's
settings, with the receive buffers the sockets have, and gives the arrival a
result `ArrivalAllowed` allows: the outcome is `UdpHostSpec`'s own relation, so what it requires (a delivery, when a
receive port with nothing held takes an acceptable datagram,
`arrival_delivers`) is required here. -/
theorem form_step_arrival {Message : Type} {facts : Facts} {q q' : Run}
    {s : ReceiveSettings} {a : Arrival} {r : Result Message}
    (h : (Ev.Factual facts q (.step (.arrival s a) r)) ∧ RunStep q (.step (.arrival s a) r) q') :
    s = { facts.settings with receiveBuffer := q.sockets.receiveBuffer } ∧
      ∃ ar, r = .arrival ar ∧ ArrivalAllowed q.host s a ar := by
  obtain ⟨fact, hr⟩ := h
  have step := (runStep_step_iff.1 hr).step
  refine ⟨fact, ?_⟩
  cases r with
  | arrival ar => exact ⟨ar, rfl, step.1⟩
  | _ => cases step

/-- A held send goes to IP only under `rfc/udp`'s send rule with the
configuration's facts: `SendAllowed`, as one event of `Step` has it. -/
theorem form_step_send {Message : Type} {facts : Facts} {q q' : Run} {f : SendFacts}
    {req : SendRequest} {rep : Option Address} {o : IpSend}
    (h : Ev.Factual (Message := Message) facts q (.send f req rep o) ∧
      RunStep (Message := Message) q (.send f req rep o) q') :
    f = facts.sendFacts q.host.ports q.host.bootstrap req ∧ (∃ slot, ⟨req, rep, slot, false⟩ ∈ q.sending) ∧
      SendAllowed f req (.sent o rep) := by
  obtain ⟨fact, hr⟩ := h
  have hr := runStep_send_iff.1 hr
  obtain ⟨pre, slot, post, held, -⟩ := hr.held
  exact ⟨fact, ⟨slot, by rw [held]; simp⟩, hr.step.1⟩

/-- The empty log is recoverable from time 0 under any coherent configuration:
UDP starts with nothing queued (`sending = []`, `errors = []`) and sets no
initial deadlines (`LayerOnTime.OnTimeAt.start`). -/
theorem form_recoverable_empty {Message : Type} {facts : Facts} (hc : facts.Coherent) :
    (form Message facts).Recoverable [] 0 :=
  Rfc.Recoverable.of_finished (r := form Message facts)
    ⟨{ host := { ports := [] }, sockets := facts.sockets }, Rfc.Runs.nil ⟨hc, rfl⟩, rfl, rfl⟩ 0

end Udp.Host
