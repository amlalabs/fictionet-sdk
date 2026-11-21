import RfcRefines
import TcpProtoSpec.Endpoint

/-! # `rfc/tcp` read as core's `Rfc`, for one connection

`TcpProtoSpec.form` reads the endpoint rules of `rfc/tcp` as they are: a
predicate on one connection's log. The RFC allows a log that is a correct
endpoint log (`EndpointTrace`), and a log is finished when it is a complete
one (`EndpointFinished`), for one value of what the handshake agreed
(`Agreed`) and the configuration's other parameters.

The endpoint log keeps no entry for octets the receiver drops ("dropped or
reset octets leave no entry", `Rx`), and its reset entry keeps the octets
without IP's facts. So this reading adds two events beside the log's
entries: a segment dropped for an error it has (`Received net bytes (.drop
e)`), and a segment reset for an illegal option length, which is the log's
`optionReset` entry with the facts kept. A log entry `optionReset` on its
own is not allowed here, so every reset comes with the segment it was for.

* Below: what IP hands this connection: a segment with IP's facts, an ICMP
  error, and the path and source facts the log records as inputs.
* Above: the application's calls (`UserCall`), except RECEIVE, whose
  octets go up.
* Up: what TCP tells the application (`Report`), the data a RECEIVE
  returns, and the error a refused call is answered with.
* Down: a segment to IP, with its IP fields, and negative advice.
* Every entry is timed: the log's own times.

The rest of the log (timers, RTT samples, congestion state, loss, deletion)
is this side's own and crosses no side. -/

open Machines

namespace TcpProtoSpec

/-- A segment IP handed this connection: its octets, IP's facts about it
(the shared `StackBoundary.Arrival` record, without the decoded segment,
which is TCP's reading), and the local address and IP options (`RecvMore`). -/
structure SegmentIn where
  bytes : Bytes
  facts : StackBoundary.Arrival Unit
  ip : RecvMore

/-- The segment a received entry was. -/
def Rx.input (x : Rx) (m : RecvMore) : SegmentIn :=
  ⟨x.bytes, ⟨(), x.arrival.broadcastDestination, x.arrival.sourceValid, x.arrival.more,
    x.arrival.ce, x.arrival.returnRoute⟩, m⟩

/-- An event of one connection: an entry of the endpoint log, a segment
dropped, or a segment reset. -/
inductive Ev (Message : Type) where
  | entry (e : Entry Message)
  | dropped (t : Nat) (s : SegmentIn) (e : DecodeError)
  | reset (t : Nat) (s : SegmentIn) (e : DecodeError)

variable {Message : Type}

/-- The endpoint log entries of the events. -/
def entries : List (Ev Message) → List (Entry Message)
  | [] => []
  | .entry e :: es => e :: entries es
  | .dropped .. :: es => entries es
  | .reset t s e :: es => .optionReset t s.bytes e :: entries es

/-- The events this reading adds are what `rfc/tcp` says of them: a dropped
segment has the error, and every reset comes with its segment. -/
def Ev.Ok (net : Network) : Ev Message → Prop
  | .entry (.optionReset ..) => False
  | .entry _ => True
  | .dropped _ s e => Received net s.bytes (.drop e)
  | .reset _ s e => Received net s.bytes (.reset e)

/-- What IP hands one connection. -/
inductive FromIp (Message : Type) where
  | segment (s : SegmentIn)
  | icmp (e : IcmpError Message)
  | pathMtuReduced (transportLimit : Nat)
  | pathMtuConfirmed (transportLimit : Nat)
  | pathProbeRequested (seq : UInt32) (transportLimit : Nat)
  | interfaceMtus (mtus : List Nat)
  | sourceSelected (address : Nat)
  | memoryLost

/-- What TCP tells the application. -/
inductive ToUser where
  | report (r : Report)
  | data (d : Bytes)
  /-- A call answered with an error and not serviced (RFC 9293 §3.10). -/
  | refused (e : CallError)

/-- What TCP gives IP. -/
inductive ToIp where
  | segment (bytes : Bytes) (ect dontFragment : Bool) (more : SendMore)
  | negativeAdvice

def Ev.below : Ev Message → List (FromIp Message)
  | .entry (.received x m) => [.segment (x.input m)]
  | .entry (.icmp _ e) => [.icmp e]
  | .entry (.wire (.pathMtuReduced _ l)) => [.pathMtuReduced l]
  | .entry (.wire (.pathMtuConfirmed _ l)) => [.pathMtuConfirmed l]
  | .entry (.wire (.pathProbeRequested _ seq l)) => [.pathProbeRequested seq l]
  | .entry (.interfaceMtus _ mtus) => [.interfaceMtus mtus]
  | .entry (.sourceSelected _ a) => [.sourceSelected a]
  | .entry (.memoryLost _) => [.memoryLost]
  | .dropped _ s _ | .reset _ s _ => [.segment s]
  | _ => []

/-- A RECEIVE is the data going up: the application gives no octets, so the
call takes nothing from above. -/
def Ev.above : Ev Message → List UserCall
  | .entry (.user _ (.receive _)) => []
  | .entry (.user _ c) => [c]
  | .entry (.refused _ c _) => [c]
  | _ => []

def Ev.up : Ev Message → List ToUser
  | .entry (.report _ r) => [.report r]
  | .entry (.user _ (.receive d)) => [.data d]
  | .entry (.refused _ _ e) => [.refused e]
  | _ => []

def Ev.down : Ev Message → List ToIp
  | .entry (.sent x m) => [.segment x.bytes x.ect x.dontFragment m]
  | .entry (.negativeAdvice _) => [.negativeAdvice]
  | _ => []

def Ev.time : Ev Message → Option Nat
  | .entry e => some e.time
  | .dropped t .. | .reset t .. => some t

/-- The endpoint rules of `rfc/tcp` for one connection, as core reads an
RFC spec. -/
def form {Secret : Type} (Message : Type) (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) :
    Rfc (Ev Message) (FromIp Message) ToUser UserCall ToIp where
  Allowed log := (∀ e ∈ log, e.Ok net) ∧
    ∃ a, EndpointTrace cfgOf secret net tolPpm cfg a (entries log)
  Finished log := (∀ e ∈ log, e.Ok net) ∧
    ∃ a, EndpointFinished cfgOf secret net tolPpm cfg a (entries log)
  below := Ev.below
  above := Ev.above
  up := Ev.up
  down := Ev.down
  time := Ev.time

/-- A finished log is an allowed one. -/
theorem form_finished_allowed {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Ev Message)}
    (h : (form Message cfgOf secret net tolPpm cfg).Finished log) :
    (form Message cfgOf secret net tolPpm cfg).Allowed log := by
  obtain ⟨ok, a, fin⟩ := h
  exact ⟨ok, a, fin.1⟩

end TcpProtoSpec
