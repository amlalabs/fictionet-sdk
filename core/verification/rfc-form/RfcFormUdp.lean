import RfcRefines
import UdpHostSpec

/-! # `rfc/udp` read as core's `Rfc`

`Udp.Host.form` reads the host rules of `rfc/udp` as they are: the relation
per event `Udp.Host.Step` over the host's state (`Rfc.ofSteps`), from a host
with no receive port and nothing held. Each event comes with facts from IP
and the application (`ReceiveSettings`, the host's addresses, `SendFacts`,
`HostView`, the host's facts for selecting ephemeral ports); here they are the configuration's (`Facts`), so the engine
does not choose them per event.

* Below: what IP hands up, an arrival or an ICMP error (RFC 1122 3.4 RECV,
  RECV_ICMP).
* Above: the application's calls: send, the IP/transport queries, creating
  and closing a receive port, and a receive operation (RFC 768 User
  Interface; RFC 1122 4.1.4).
* Up: UDP's result to the application for each call, an ICMP error passed
  up, and the acknowledgement that a send was taken.
* Down: what UDP gives IP: a datagram to send, the request for Port
  Unreachable about an arrival, and the application's advice.

**A send in two events.** `rfc/udp` reads an application's send as one
event (`Step`'s `.send`): it takes the send, gives its result and gives IP
the datagram, together. A layer of calls takes the application's call at
the call and hands IP a datagram only when the layer below asks for one
(`prepare`, `emit`), so the reading takes a send in two events, as a host
that queues sends does: `take` takes the application's send and holds it,
answering that it was taken; `send` is `rfc/udp`'s own send rule, unchanged
(`Step` on `.send` with the configuration's `SendFacts`), applied to a held
send when UDP gives it to IP, and gives IP the datagram when the rule sends
it. The RFCs fix no order among datagrams (RFC 8085 5: "UDP-based
applications need to be robust to reordering and delay"), so `send` may take
any held send. A log is finished when nothing is held: every send taken was
given to IP or refused by `rfc/udp`'s rule. Every other event is
`rfc/udp`'s, with its result, unchanged (`step`).

UDP times nothing: a datagram held for a receive port waits for the
application's receive operation, which RFC 768 leaves to the application. -/

open Machines

namespace Udp.Host

/-- The facts the events come with, fixed for a run. -/
structure Facts where
  settings : ReceiveSettings
  hostAddresses : List Address
  sendFacts : SendRequest → SendFacts
  host : HostView
  ephemeral : Ephemeral.Facts

/-- An event at UDP's sides: an event of `rfc/udp` that is not a send, with
the result the host gave it (`step`); the application's send taken and held
(`take`); a held send under `rfc/udp`'s send rule, with its result, as UDP
gives it to IP (`send`). -/
inductive Ev (Message : Type) where
  | step (event : Event Message) (result : Result Message)
  | take (req : SendRequest)
  | send (f : SendFacts) (req : SendRequest) (r : SendOutcome)

/-- An event of `rfc/udp` that is not a send. -/
def Event.notSend {Message : Type} : Event Message → Prop
  | .send .. => False
  | _ => True

/-- The event comes with the configuration's facts. -/
def Ev.Factual {Message : Type} (facts : Facts) : Ev Message → Prop
  | .step (.arrival s _) _ => s = facts.settings
  | .step (.icmp h _) _ => h = facts.hostAddresses
  | .step (.query host _) _ => host = facts.host
  | .step (.bind h f _) _ => h = facts.hostAddresses ∧ f = facts.ephemeral
  | .send f req _ => f = facts.sendFacts req
  | _ => True

/-- The reading's state: the host's state, and the sends taken and not yet
given to IP, oldest first. -/
structure Run where
  host : State
  sending : List SendRequest := []

/-- One event, over the reading's state, by the rules of `rfc/udp`. -/
def RunStep {Message : Type} (q : Run) : Ev Message → Run → Prop
  | .step e r, q' => e.notSend ∧ Step q.host e r q'.host ∧ q'.sending = q.sending
  | .take req, q' => q'.host = q.host ∧ q'.sending = q.sending ++ [req]
  | .send f req r, q' =>
      (∃ pre post, q.sending = pre ++ req :: post ∧ q'.sending = pre ++ post) ∧
        Step q.host (Event.send (Message := Message) f req) (.send r) q'.host

/-- What IP hands UDP: an arrival, an ICMP error, a notice about a path's
PMTU estimate (RFC 1191 3, 6.2; RFC 8201 4, 5.2), or an error result for a
SEND IP could not carry out (RFC 1122 3.4). -/
inductive FromIp (Message : Type) where
  | arrival (a : Arrival)
  | icmp (e : IcmpError Message)
  | pathMtu (n : PathNotice)
  | probeDue (n : PathNotice)
  | sendError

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
taken. -/
inductive Up (Message : Type) where
  | result (r : Result Message)
  | taken (req : SendRequest)

/-- What UDP gives IP. -/
inductive ToIp where
  | send (o : IpSend)
  | portUnreachable (a : Arrival)
  | advise (positive : Bool) (localAddress remote : Address) (tos : UInt8)

/-- What an event takes from IP. -/
def Ev.below {Message : Type} : Ev Message → List (FromIp Message)
  | .step (.arrival _ a) _ => [.arrival a]
  | .step (.icmp _ err) _ => [.icmp err]
  | .step (.pathMtu n) _ => [.pathMtu n]
  | .step (.probeDue n) _ => [.probeDue n]
  | .step .sendError _ => [.sendError]
  | _ => []

/-- What an event takes from the application. -/
def Ev.above {Message : Type} : Ev Message → List Call
  | .step (.query _ q) _ => [.query q]
  | .step (.bind _ _ req) _ => [.bind req]
  | .step (.close p) _ => [.close p]
  | .step (.receive p) _ => [.receive p]
  | .take req => [.send req]
  | _ => []

/-- What an event gives the application: the result of its call, an ICMP
error passed up, and that a send was taken. A send's own result goes to
nobody: the application's call was answered when the send was taken. -/
def Ev.up {Message : Type} : Ev Message → List (Up Message)
  | .step (.arrival ..) _ => []
  | .step (.icmp ..) (.icmp (.passedUp p err)) => [.result (.icmp (.passedUp p err))]
  | .step (.icmp ..) _ => []
  | .step (.pathMtu _) _ => []
  | .step (.probeDue _) _ => []
  | .step .sendError _ => []
  | .step _ r => [.result r]
  | .take req => [.taken req]
  | .send .. => []

/-- What an event gives IP. -/
def Ev.down {Message : Type} : Ev Message → List ToIp
  | .step (.arrival _ a) (.arrival (.unclaimed true)) => [.portUnreachable a]
  | .step (.query ..) (.reply (.advise p l r t)) => [.advise p l r t]
  | .send _ _ (.sent o _) => [.send o]
  | _ => []

/-- The host rules of `rfc/udp` as core reads an RFC spec. -/
def form (Message : Type) (facts : Facts) :
    Rfc (Ev Message) (FromIp Message) (Up Message) Call ToIp :=
  Rfc.ofSteps (fun q : Run => q = { host := { ports := [] } })
    (fun q e q' => e.Factual facts ∧ RunStep q e q') (fun q => q.sending = [])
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
  obtain ⟨fact, -, step, -⟩ := h
  refine ⟨fact, ?_⟩
  cases r with
  | arrival ar => exact ⟨ar, rfl, step.1⟩
  | _ => cases step

/-- A held send goes to IP only under `rfc/udp`'s send rule with the
configuration's facts: `SendAllowed`, as one event of `Step` has it. -/
theorem form_step_send {Message : Type} {facts : Facts} {q q' : Run} {f : SendFacts}
    {req : SendRequest} {r : SendOutcome}
    (h : Ev.Factual (Message := Message) facts (.send f req r) ∧
      RunStep (Message := Message) q (.send f req r) q') :
    f = facts.sendFacts req ∧ req ∈ q.sending ∧ SendAllowed f req r := by
  obtain ⟨fact, ⟨pre, post, held, -⟩, step⟩ := h
  exact ⟨fact, by rw [held]; simp, step.1⟩

end Udp.Host
