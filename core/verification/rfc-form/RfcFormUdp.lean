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
* Up: UDP's result to the application for each call, and an ICMP error
  passed up.
* Down: what UDP gives IP: a datagram to send, the request for Port
  Unreachable about an arrival, and the application's advice.

UDP times nothing and owes nothing beyond each event's own result: a
datagram held for a receive port waits for the application's receive
operation, which RFC 768 leaves to the application. -/

open Machines

namespace Udp.Host

/-- The facts the events come with, fixed for a run. -/
structure Facts where
  settings : ReceiveSettings
  hostAddresses : List Address
  sendFacts : SendRequest → SendFacts
  host : HostView
  ephemeral : Ephemeral.Facts

/-- An event and the result the host gave it. -/
structure Ev (Message : Type) where
  event : Event Message
  result : Result Message

/-- The event comes with the configuration's facts. -/
def Ev.Factual {Message : Type} (facts : Facts) (e : Ev Message) : Prop :=
  match e.event with
  | .arrival s _ => s = facts.settings
  | .icmp h _ => h = facts.hostAddresses
  | .send f req => f = facts.sendFacts req
  | .query host _ => host = facts.host
  | .bind h f _ => h = facts.hostAddresses ∧ f = facts.ephemeral
  | _ => True

/-- What IP hands UDP. -/
inductive FromIp (Message : Type) where
  | arrival (a : Arrival)
  | icmp (e : IcmpError Message)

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

/-- What UDP gives IP. -/
inductive ToIp where
  | send (o : IpSend)
  | portUnreachable (a : Arrival)
  | advise (positive : Bool) (localAddress remote : Address) (tos : UInt8)

/-- What an event takes from IP. -/
def Ev.below {Message : Type} (e : Ev Message) : List (FromIp Message) :=
  match e.event with
  | .arrival _ a => [.arrival a]
  | .icmp _ err => [.icmp err]
  | _ => []

/-- What an event takes from the application. -/
def Ev.above {Message : Type} (e : Ev Message) : List Call :=
  match e.event with
  | .send _ req => [.send req]
  | .query _ q => [.query q]
  | .bind _ _ req => [.bind req]
  | .close p => [.close p]
  | .receive p => [.receive p]
  | _ => []

/-- What an event gives the application: the result of its call, and an
ICMP error passed up. -/
def Ev.up {Message : Type} (e : Ev Message) : List (Result Message) :=
  match e.event, e.result with
  | .arrival .., _ => []
  | .icmp .., .icmp (.passedUp p err) => [.icmp (.passedUp p err)]
  | .icmp .., _ => []
  | _, r => [r]

/-- What an event gives IP. -/
def Ev.down {Message : Type} (e : Ev Message) : List ToIp :=
  match e.event, e.result with
  | .arrival _ a, .arrival (.unclaimed true) => [.portUnreachable a]
  | .send .., .send (.sent o _) => [.send o]
  | .query .., .reply (.advise p l r t) => [.advise p l r t]
  | _, _ => []

/-- The host rules of `rfc/udp` as core reads an RFC spec. -/
def form (Message : Type) (facts : Facts) :
    Rfc (Ev Message) (FromIp Message) (Result Message) Call ToIp :=
  Rfc.ofSteps (fun st : State => st = { ports := [] })
    (fun st e st' => e.Factual facts ∧ Step st e.event e.result st') (fun _ => True)
    Ev.below Ev.above Ev.up Ev.down (fun _ => none)

/-- In this reading, one RFC step on an arrival uses the configuration's
settings and gives the arrival a result `ArrivalAllowed` allows: the outcome
is `UdpHostSpec`'s own relation, so what it requires (a delivery, when a
receive port with nothing held takes an acceptable datagram,
`arrival_delivers`) is required here. -/
theorem form_step_arrival {Message : Type} {facts : Facts} {st st' : State}
    {s : ReceiveSettings} {a : Arrival} {r : Result Message}
    (h : (Ev.Factual facts ⟨.arrival s a, r⟩) ∧ Step st (.arrival s a) r st') :
    s = facts.settings ∧ ∃ ar, r = .arrival ar ∧ ArrivalAllowed st s a ar := by
  obtain ⟨fact, step⟩ := h
  refine ⟨fact, ?_⟩
  cases r with
  | arrival ar => exact ⟨ar, rfl, step.1⟩
  | _ => cases step

end Udp.Host
