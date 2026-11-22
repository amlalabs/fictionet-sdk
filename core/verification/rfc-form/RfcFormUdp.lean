import RfcRefines
import UdpHostSpec

/-! # `rfc/udp` read as core's `Rfc`

`Udp.Host.form` reads the host rules of `rfc/udp` as they are: the relation
per event `Udp.Host.Step` over the host's state (`Rfc.ofSteps`), from a host
with no receive port and nothing held, under a coherent configuration
(`Facts.Coherent`). Each event comes with facts from IP and the application
(`ReceiveSettings`, the host's addresses, `TunnelPorts`, `SendFacts`,
`HostView`, the host's facts for selecting ephemeral ports); here they are
the configuration's (`Facts`), so the engine does not choose them per event.

* Below: what IP hands up: an arrival, an ICMP error, a PMTU notice, a probe
  notice, or an error result for a SEND IP could not carry out (RFC 1122 3.4
  RECV, RECV_ICMP, SEND => result; RFC 1191 6.2; RFC 8201 5.2).
* Above: the application's calls: send, the IP/transport queries, creating
  and closing a receive port, and a receive operation (RFC 768 User
  Interface; RFC 1122 4.1.4).
* Up: UDP's result to the application for each call (including send refusals),
  an ICMP error passed up, a PMTU or probe notice passed up, an IP SEND error
  indication passed up, and the acknowledgement (with reported source) that a
  send was taken.
* Down: what UDP gives IP: a datagram to send, the request for Port
  Unreachable about an arrival, and the application's advice.

**Queued sends and pulled SEND errors.**
* Refused sends are answered synchronously (`step (.send f req) (.send (.refused r))`),
  exposing the refusal on `Ev.up`.
* Accepted sends in a queued layer split in two events: `take` takes the
  application's send and answers with `reportedSource`, holding `(req,
  reportedSource)` in `Run.sending`; `send` applies `rfc/udp`'s `Step` on
  `.send` with `SendOutcome.sent o reportedSource` when UDP hands `o` to IP
  (checking both `SendAllowed` and that any reported source equals `o`'s
  source). The RFCs fix no order among datagrams (RFC 8085 5), so `send` may
  take any held send.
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

/-- The facts the events come with, fixed for a run. -/
structure Facts where
  settings : ReceiveSettings
  hostAddresses : List Address
  sendTunnelPorts : TunnelPorts := noTunnelPorts
  sendFacts : SendRequest → SendFacts
  host : HostView
  ephemeral : Ephemeral.Facts

/-- The configuration facts are coherent across IP queries, host addresses,
sending, ICMPv6 tunnel validation, and ephemeral port selection:
* `host.addresses = hostAddresses` (one set of host addresses across ICMP,
  bind, send, and IP queries; RFC 1122 4.1.3.6, 4.1.4);
* `host.SourceSound` (`GET_SRCADDR` returns one of the host's addresses of
  the remote's family; RFC 1122 3.3.4.3, 4.1.3.6);
* `ephemeral.Permitted` (RFC 6056 5);
* each `sendFacts req` uses `hostAddresses`, `sendTunnelPorts`, IP's
  `GET_SRCADDR` as `chosenSource`, and `GET_MAXSIZES`'s `MMS_S` as `mmsS`
  for the resolved source (RFC 1122 3.3.3, 3.4, 4.1.4). -/
def Facts.Coherent (facts : Facts) : Prop :=
  facts.host.addresses = facts.hostAddresses ∧
  facts.host.SourceSound ∧
  facts.ephemeral.Permitted ∧
  ∀ req : SendRequest,
    let f := facts.sendFacts req
    f.hostAddresses = facts.hostAddresses ∧
    f.tunnelPorts = facts.sendTunnelPorts ∧
    f.chosenSource = facts.host.services.getSrcAddr req.destination (req.tos.getD 0) ∧
    ∀ src, sendSource f req = some src →
      f.mmsS = (facts.host.services.getMaxSizes src req.destination (req.tos.getD 0)).2

/-- An event at UDP's sides:
* `step`: an event of `rfc/udp` carried out in one step (arrivals, ICMP
  errors, PMTU/probe notices, queries, binds, closes, receives, synchronous
  send refusals or sends, synchronous send-error pass-ups);
* `take`: an application's send accepted and queued, reporting
  `reportedSource`;
* `send`: a queued send handed to IP under `rfc/udp`'s send rule;
* `takeError`: an IP `SEND => result` refusal received from below and queued
  for `pull`;
* `deliverError`: a queued IP `SEND => result` refusal handed up to the
  application under `rfc/udp`'s `sendError` rule. -/
inductive Ev (Message : Type) where
  | step (event : Event Message) (result : Result Message)
  | take (req : SendRequest) (reportedSource : Option Address)
  | send (f : SendFacts) (req : SendRequest) (reportedSource : Option Address) (o : IpSend)
  | takeError (reason : StackBoundary.SendRefusal)
  | deliverError (reason : StackBoundary.SendRefusal)

/-- The event comes with the configuration's facts. -/
def Ev.Factual {Message : Type} (facts : Facts) : Ev Message → Prop
  | .step (.arrival s _) _ => s = facts.settings
  | .step (.icmp h tp _) _ => h = facts.hostAddresses ∧ tp = facts.sendTunnelPorts
  | .step (.send f req) _ => f = facts.sendFacts req
  | .step (.query host _) _ => host = facts.host
  | .step (.bind h f _) _ => h = facts.hostAddresses ∧ f = facts.ephemeral
  | .send f req _ _ => f = facts.sendFacts req
  | _ => True

/-- The reading's state: the host's state, the sends taken and not yet given
to IP, and IP's SEND error indications taken from below and not yet handed up
to the application. -/
structure Run where
  host : State
  sending : List (SendRequest × Option Address) := []
  errors : List StackBoundary.SendRefusal := []

/-- One event, over the reading's state, by the rules of `rfc/udp`. -/
def RunStep {Message : Type} (q : Run) : Ev Message → Run → Prop
  | .step e r, q' =>
      Step q.host e r q'.host ∧ q'.sending = q.sending ∧ q'.errors = q.errors
  | .take req rep, q' =>
      q'.host = q.host ∧ q'.sending = q.sending ++ [(req, rep)] ∧ q'.errors = q.errors
  | .send f req rep o, q' =>
      (∃ pre post, q.sending = pre ++ (req, rep) :: post ∧ q'.sending = pre ++ post) ∧
        Step q.host (Event.send (Message := Message) f req) (.send (.sent o rep)) q'.host ∧
        q'.errors = q.errors
  | .takeError reason, q' =>
      q.errors.length < q.host.sent ∧ q'.host = q.host ∧ q'.sending = q.sending ∧
        q'.errors = q.errors ++ [reason]
  | .deliverError reason, q' =>
      (∃ pre post, q.errors = pre ++ reason :: post ∧ q'.errors = pre ++ post) ∧
        Step q.host (Event.sendError (Message := Message) reason)
          (.sendError (.passedUp reason)) q'.host ∧
        q'.sending = q.sending

/-- What IP hands UDP: an arrival, an ICMP error, a notice about a path's
PMTU estimate (RFC 1191 3, 6.2; RFC 8201 4, 5.2), or an error result for a
SEND IP could not carry out (RFC 1122 3.4). -/
inductive FromIp (Message : Type) where
  | arrival (a : Arrival)
  | icmp (e : IcmpError Message)
  | pathMtu (n : PathNotice)
  | probeDue (n : PathNotice)
  | sendError (reason : StackBoundary.SendRefusal)

/-- What the application asks of UDP: the requests of the shared `ToUdp`
(`interfaces/datagrams-with-ports`), each receive port named by its record.
`receive` is the receive operation (RFC 768 User Interface; RFC 1122 4.1.4
and 3.4 RECV), `ToUdp::Receive`: a datagram goes up only as its result. -/
inductive Call where
  | send (req : SendRequest)
  | query (q : Query)
  | bind (req : BindRequest)
  | close (p : ReceivePort)
  | receive (p : ReceivePort)

/-- What UDP gives the application: an event's result, or that a send was
taken (with its reported source). -/
inductive Up (Message : Type) where
  | result (r : Result Message)
  | taken (req : SendRequest) (reportedSource : Option Address)

/-- What UDP gives IP. -/
inductive ToIp where
  | send (o : IpSend)
  | portUnreachable (a : Arrival)
  | advise (positive : Bool) (localAddress remote : Address) (tos : UInt8)

/-- What an event takes from IP. -/
def Ev.below {Message : Type} : Ev Message → List (FromIp Message)
  | .step (.arrival _ a) _ => [.arrival a]
  | .step (.icmp _ _ err) _ => [.icmp err]
  | .step (.pathMtu n) _ => [.pathMtu n]
  | .step (.probeDue n) _ => [.probeDue n]
  | .step (.sendError reason) _ => [.sendError reason]
  | .takeError reason => [.sendError reason]
  | _ => []

/-- What an event takes from the application. -/
def Ev.above {Message : Type} : Ev Message → List Call
  | .step (.send _ req) _ => [.send req]
  | .step (.query _ q) _ => [.query q]
  | .step (.bind _ _ req) _ => [.bind req]
  | .step (.close p) _ => [.close p]
  | .step (.receive p) _ => [.receive p]
  | .take req _ => [.send req]
  | _ => []

/-- What an event gives the application: the result of its call (including
synchronous send refusals), an ICMP error passed up, a PMTU or probe notice
passed up, an IP SEND error passed up, or that a send was taken with its
reported source. -/
def Ev.up {Message : Type} : Ev Message → List (Up Message)
  | .step (.arrival ..) _ => []
  | .step (.icmp ..) (.icmp (.passedUp p err)) => [.result (.icmp (.passedUp p err))]
  | .step (.icmp ..) _ => []
  | .step (.pathMtu _) (.path (.notified n)) => [.result (.path (.notified n))]
  | .step (.pathMtu _) _ => []
  | .step (.probeDue _) (.probe (.notified n)) => [.result (.probe (.notified n))]
  | .step (.probeDue _) _ => []
  | .step _ r => [.result r]
  | .take req rep => [.taken req rep]
  | .send .. => []
  | .takeError _ => []
  | .deliverError reason => [.result (.sendError (.passedUp reason))]

/-- What an event gives IP. -/
def Ev.down {Message : Type} : Ev Message → List ToIp
  | .step (.arrival _ a) (.arrival (.unclaimed true)) => [.portUnreachable a]
  | .step (.query ..) (.reply (.advise p l r t)) => [.advise p l r t]
  | .step (.send ..) (.send (.sent o _)) => [.send o]
  | .send _ _ _ o => [.send o]
  | _ => []

/-- The host rules of `rfc/udp` as core reads an RFC spec, under a coherent
configuration (`Facts.Coherent`). -/
def form (Message : Type) (facts : Facts) :
    Rfc (Ev Message) (FromIp Message) (Up Message) Call ToIp :=
  Rfc.ofSteps (fun q : Run => facts.Coherent ∧ q = { host := { ports := [] } })
    (fun q e q' => e.Factual facts ∧ RunStep q e q')
    (fun q => q.sending = [] ∧ q.errors = [])
    Ev.below Ev.above Ev.up Ev.down (fun _ => none)

/-- In this reading, one RFC step on an arrival uses the configuration's
settings and gives the arrival a result `ArrivalAllowed` allows: the outcome
is `UdpHostSpec`'s own relation, so what it requires (a delivery, when a
receive port with nothing held takes an acceptable datagram,
`arrival_delivers`) is required here. -/
theorem form_step_arrival {Message : Type} {facts : Facts} {q q' : Run}
    {s : ReceiveSettings} {a : Arrival} {r : Result Message}
    (h : (Ev.Factual facts (.step (.arrival s a) r)) ∧ RunStep q (.step (.arrival s a) r) q') :
    s = facts.settings ∧ ∃ ar, r = .arrival ar ∧ ArrivalAllowed q.host s a ar := by
  obtain ⟨fact, step, -, -⟩ := h
  refine ⟨fact, ?_⟩
  cases r with
  | arrival ar => exact ⟨ar, rfl, step.1⟩
  | _ => cases step

/-- A held send goes to IP only under `rfc/udp`'s send rule with the
configuration's facts: `SendAllowed`, as one event of `Step` has it. -/
theorem form_step_send {Message : Type} {facts : Facts} {q q' : Run} {f : SendFacts}
    {req : SendRequest} {rep : Option Address} {o : IpSend}
    (h : Ev.Factual (Message := Message) facts (.send f req rep o) ∧
      RunStep (Message := Message) q (.send f req rep o) q') :
    f = facts.sendFacts req ∧ (req, rep) ∈ q.sending ∧
      SendAllowed (q.host.effectiveSendFacts f req) req (.sent o rep) := by
  obtain ⟨fact, ⟨pre, post, held, -⟩, step, -⟩ := h
  exact ⟨fact, by rw [held]; simp, step.1⟩

end Udp.Host
