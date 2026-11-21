import ByteStream.Many

/-!
# The socket layer, written from the RFC text

No RFC specifies a socket layer. What the RFCs specify is the interface a
host's TCP and UDP give applications: RFC 9293 3.9.1 (OPEN, SEND, RECEIVE,
CLOSE, ABORT, STATUS and the replies to them), RFC 9293 3.10 (how each call
is answered in each state), RFC 1122 4.2.4 (asynchronous reports, multiple
passive OPENs) and 4.1.4 (the UDP application interface), and RFC 768's
User Interface. The socket layer is the machine that gives applications that
interface over one TCP (`ByteStream.Many`, TCP's connection slots) and one
UDP. This file states what it may do, as a relation per event over its own
state (`Step`), from a start with nothing bound (`State.init`), and what it
owes (`State.Done`).

The machine (the owner's shape):
* It is a state machine and nothing else. It does nothing until stepped.
* One socket layer over TCP and UDP.
* A binding is a passive OPEN with a backlog: it keeps up to `backlog`
  connection records, each listening or opened and not yet accepted. Each
  record has its two buffers, given with `bind` (the first) or `listen`
  (each further one), as smoltcp's `Socket::new(rx, tx)` takes them.
* It completes connections itself: a listening record that TCP opens is
  reported up as `newConnection`, and `accept` gives the user a connection
  name, which carries a generation in the Rust (`interfaces/sockets`).
* TCP names its connection records (RFC 9293 3.9.1.1, "OPEN (...) -> local
  connection name"): the socket layer gives TCP an OPEN with no slot, and
  learns the slot from TCP's answer (`named`), the opens and listens
  answered in order; it keeps the map from its own records to TCP's slots
  (`records`, keyed by TCP's slot). An active `open` gives the user the
  connection's name once TCP has named its slot.
* Data comes up when the machine is stepped (`Ev.deliver`): there is no
  separate read request.
* Buffers come back when the connection or record closes (`closed`,
  `released`), or with the call that is refused (`refused` carries the
  call).

Each call is answered at once (RFC 9293 3.10: "user commands receive an
immediate return and possibly a delayed response via an event or
pseudo-interrupt"): a call that names something new is answered with its
name; a call that is refused is answered with the RFC's error and the call
itself, so its buffers come back; a call that is carried out and names
nothing new is answered by what follows from it.

## Index

| RFC text | Rule | Definition |
| --- | --- | --- |
| 9293 3.9.1.1 "A local connection name will be returned to the user" | `bind`, `open` (once TCP named its slot), `accept`, `udpBind` give a name never given before | `Step.bindOk`, `Step.namedOpen`, `Step.acceptNow`, `Step.openedAccepted`, `Step.udpBindOk` |
| 9293 3.9.1.1 "OPEN (...) -> local connection name" | TCP names the slot of each OPEN; the layer learns it from TCP's answer, in order, or gets the buffers back | `Step.namedListen`, `Step.namedReleasing`, `Step.namedOpen`, `Step.refusedListen`, `Step.refusedReleasing`, `Step.refusedOpen` |
| 9293 3.9.1.1 "Every passive OPEN call either creates a new connection record in LISTEN state, or it returns an error; it MUST NOT affect any previously created connection record (MUST-41)" | `bind` and `listen` make one new LISTEN record and change no other | `Step.bindOk`, `Step.listenOk`, `Step.namedListen` |
| 1122 4.2.2.18 "Acceptable implementations of concurrent opens may permit multiple passive OPEN calls, or they may allow "cloning" of LISTEN-state connections from a single passive OPEN call." | a binding holds up to `backlog` records | `Step.listenOk`, `Step.listenFull` |
| 9293 3.9.1.1 (MUST-42) LISTEN while a block with the same local port is in SYN-SENT or SYN-RECEIVED | no rule refuses a `bind` or `listen` for another record on its port | `Step.bindOk`, `Step.listenOk` |
| 9293 3.10.1 "If there is no room to create a new connection, return "error: insufficient resources"" | refused when the layer has no room for one more record, when the binding holds `backlog` records, or when TCP has no room (its `refused` answer) | `Step.bindFull`, `Step.listenFull`, `Step.openFull`, `Step.refusedOpen`, `Step.udpBindFull` |
| 9293 3.10.1 "If active and the remote socket is unspecified, return "error: remote socket unspecified"" | an active `open` without a remote socket is refused | `Step.openUnspecified` |
| 9293 3.10.1 "if active and the remote socket is specified, issue a SYN segment" | an active `open` goes down to TCP | `Step.openOk` |
| 9293 3.10.2-3.10.6 CLOSED STATE "return "error: connection does not exist"" | a call on a name with no connection, binding or port, or after ABORT, is refused | `Step.*Gone` |
| 9293 3.10.2 "Return "error: connection closing" and do not service request"; 3.10.4 "should receive an "error: connection closing" response" | SEND after CLOSE, and a second CLOSE, are refused | `Step.streamClosing`, `afterCommand` |
| 9293 3.9.1.2, 3.9.1.3, 3.9.1.4, 3.9.1.6 | SEND, RECEIVE, CLOSE and ABORT go to the connection's own slot, unchanged | `Step.streamOk` |
| 9293 3.10.4 LISTEN STATE "Any outstanding RECEIVEs are returned with "error: closing" responses. Delete TCB" | `unbind` closes its LISTEN records and returns waiting `accept`s with "error: closing" | `Step.unbindOk` |
| 9293 3.9.1 "(a) general information about a connection (e.g., interrupts, remote close, binding of unspecified remote socket)"; 3.9.1.8 (MUST-47) | everything TCP tells about a connection reaches the user of that connection, whole and in order, and nothing else does | `Step.tcpEvent`, `Step.deliver*`, `State.Done` |
| 9293 3.9.1.3 RECEIVE "the return code is accompanied by both a buffer pointer and a byte count" | received octets come up as they were received, in order, when the machine is stepped | `Step.tcpEvent`, `Step.deliverEvent`, `State.Done` |
| 9293 3.9.1.5 STATUS "returns a data block"; 3.10.6 | STATUS asks the connection's own slot; TCP's answer goes to the connection's name | `Step.statusOk`, `Step.statusGone`, `Step.statusAnswer` |
| 9293 3.9.1.2 "a SEND later elicits some kind of SIGNAL or pseudo-interrupt from the serving TCP endpoint" | TCP's report that a connection has room to write again reaches its user, in order with the rest | `Step.tcpWritable`, `Step.deliverWritable` |
| 768 User Interface "the creation of new receive ports" | `udpBind` names a new port and goes down to UDP | `Step.udpBindOk`, `Step.udpBound` |
| 768 User Interface, receive and send; 1122 4.1.4 "MUST provide the full services of the IP/transport interface" | every UDP call on a port goes down unchanged; UDP's answer to it, and everything UDP gives the port's receive port, go up to that port unchanged | `Step.udpOk`, `Step.udpAnswer`, `Step.udpForPort` |

## What is left to TCP and UDP

The rules of a connection (sequence numbers, the RST of an ABORT, what
"connection reset" is, MUST-46 on an invalid remote address, buffering of a
SEND) are `rfc/tcp`'s; the rules of a receive port are `rfc/udp`'s. The
socket layer passes calls and reports between the user and them, and this
spec says it passes them unchanged, to the right connection or port, in
order. A call TCP refuses comes up as TCP reports it.
-/

namespace Sockets

open ByteStream

/-- The types the socket layer works over. `Name` is the name it gives the
user (a binding, a connection or a UDP port). `Endpoint` is what an OPEN
names (RFC 9293 3.9.1.1: local port, remote socket, local IP address),
`Peer` what an opened connection is (its socket pair), `Buffer` a buffer,
`Slot` a TCP connection slot, `Info` TCP's answer to STATUS (RFC 9293
3.9.1.5's data block), `Params` SEND's parameters (URGENT, PUSH, timeout),
`Report` TCP's signals to the user and `Error` the errors it answers a
call with (`rfc/tcp`'s `Report` and `CallError`). `UdpBind`, `UdpCall`, `UdpResult` and `UdpPort` are
UDP's (`rfc/udp`, the crate `fictionet-interface-datagrams-with-ports`): the
request that creates a receive port, a call on one (a send, a query), what
UDP gives back (`Udp.Result`), and a receive port (`Udp.ReceivePort`). -/
structure Types where
  Name : Type
  Endpoint : Type
  Peer : Type
  Buffer : Type
  Slot : Type
  Info : Type
  Params : Type
  Report : Type
  Error : Type
  UdpBind : Type
  UdpCall : Type
  UdpResult : Type
  UdpPort : Type
  [decName : DecidableEq Name]
  [decSlot : DecidableEq Slot]
  [decUdpPort : DecidableEq UdpPort]

attribute [instance] Types.decName Types.decSlot Types.decUdpPort

/-- A function changed at one point. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/- RFC 9293 §3.10, verbatim:

   Error responses in this document are identified by character strings.
   For example, user commands referencing connections that do not exist
   receive "error: connection not open".
-/

/-- The errors the socket layer answers a call with, each the RFC's own
words (RFC 9293 3.10). -/
inductive CallError where
  /-- "error: connection does not exist" (3.10.2 to 3.10.6, CLOSED STATE). -/
  | connectionDoesNotExist
  /-- "error: connection closing" (3.10.2, 3.10.4). -/
  | connectionClosing
  /-- "error: insufficient resources" (3.10.1). -/
  | insufficientResources
  /-- "error: remote socket unspecified" (3.10.1). -/
  | remoteSocketUnspecified
  /-- "error: closing" (3.10.4, LISTEN STATE: "Any outstanding RECEIVEs are
  returned with "error: closing" responses"). -/
  | closing
deriving DecidableEq, Repr

variable (T : Types)

/- RFC 9293 §3.9.1, verbatim:

   In providing interprocess communication facilities, the TCP
   implementation must not only accept commands, but must also return
   information to the processes it serves.  The latter consists of:

   (a)  general information about a connection (e.g., interrupts, remote
        close, binding of unspecified remote socket).

   (b)  replies to specific user commands indicating success or various
        types of failure.
-/

/-- A call of the user.
* `bind endpoint backlog receive send`: a passive OPEN (RFC 9293 3.9.1.1)
  that may hold up to `backlog` connection records (RFC 1122 4.2.2.18,
  "cloning" of LISTEN-state connections), and its first record's buffers.
* `listen binding receive send`: one more LISTEN record for the binding,
  with its buffers (RFC 1122 4.2.2.18, "multiple passive OPEN calls").
* `accept binding`: take the binding's oldest opened connection, now or
  when one opens.
* `unbind binding`: CLOSE of the passive OPEN (RFC 9293 3.10.4, LISTEN
  STATE).
* `open endpoint receive send`: an active OPEN, with its buffers.
* `stream connection call`: SEND (`send`), RECEIVE (`receive`, of octets
  read in place), CLOSE (`close`) and ABORT (`abort`) (RFC 9293 3.9.1.2,
  3.9.1.3, 3.9.1.4, 3.9.1.6) on a connection (`ByteStream.Many.Call`).
* `status connection`: STATUS (RFC 9293 3.9.1.5).
* `udpBind request`: create a receive port (RFC 768 User Interface).
* `udp port call`: a UDP call on a port: send, the IP/transport calls (RFC
  768 User Interface; RFC 1122 4.1.4).
* `udpClose port`: close a receive port. -/
inductive Command where
  | bind (endpoint : T.Endpoint) (backlog : Nat) (receive send : T.Buffer)
  | listen (binding : T.Name) (receive send : T.Buffer)
  | accept (binding : T.Name)
  | unbind (binding : T.Name)
  | «open» (endpoint : T.Endpoint) (receive send : T.Buffer)
  | stream (connection : T.Name) (call : Many.Call T.Params)
  | status (connection : T.Name)
  | udpBind (request : T.UdpBind)
  | udp (port : T.Name) (call : T.UdpCall)
  | udpClose (port : T.Name)

/-- What the socket layer gives the user.
* `bound binding`: the name of a binding (the reply to `bind`).
* `refused command error`: the call, not serviced, and why. Its buffers come
  back in it.
* `newConnection binding peer`: a LISTEN record of the binding is now a
  connection (RFC 9293 3.9.1 (a), "binding of unspecified remote socket").
* `accepted binding connection peer`: the reply to `accept`: the
  connection's name.
* `opening connection`: the reply to an active `open`: the connection's name
  (RFC 9293 3.9.1.1, "-> local connection name").
* `opened connection peer`: the active open finished.
* `stream connection event`: what TCP told of the connection: data, the end
  of the received data, a failure, the end of writing (RFC 9293 3.9.1).
* `closed connection receive send`: the connection is gone and its buffers
  come back.
* `released binding receive send`: a record of a binding that was unbound is
  gone and its buffers come back.
* `status connection info`: TCP's answer to STATUS.
* `writable connection room`: the connection has room to write again,
  `room` octets of it.
* `udpBound port`: the name of a receive port (the reply to `udpBind`).
* `udp port result`: what UDP gave the port: the answer to its call, or what
  UDP gave its receive port.
* `udpClosed port`: the port is gone. -/
inductive Event where
  | bound (binding : T.Name)
  | refused (command : Command T) (error : CallError)
  | newConnection (binding : T.Name) (peer : T.Peer)
  | accepted (binding connection : T.Name) (peer : T.Peer)
  | opening (connection : T.Name)
  | opened (connection : T.Name) (peer : T.Peer)
  | stream (connection : T.Name) (notice : Many.Notice T.Report T.Error)
  | closed (connection : T.Name) (receive send : T.Buffer)
  | released (binding : T.Name) (receive send : T.Buffer)
  | status (connection : T.Name) (info : T.Info)
  | writable (connection : T.Name) (room : Nat)
  | udpBound (port : T.Name)
  | udp (port : T.Name) (result : T.UdpResult)
  | udpClosed (port : T.Name)

/-- What the socket layer gives TCP and UDP: TCP's many-streams commands
(`ByteStream.Many.Command`, STATUS on a slot among them), and the
application calls of `rfc/udp` (bind, a send or query, close), which UDP
answers in order. -/
inductive Down where
  | tcp (command : Many.Command T.Slot T.Endpoint T.Buffer T.Params)
  | udpBind (request : T.UdpBind)
  | udpCall (call : T.UdpCall)
  | udpClose (port : T.UdpPort)

/-- What TCP and UDP give the socket layer: TCP's many-streams events
(`ByteStream.Many.Event`, among them its answer to STATUS and its report
that a slot has room to write again), and what UDP gives back
(`Udp.Result`). -/
inductive Below where
  | tcp (event : Many.Event T.Slot T.Peer T.Buffer T.Info T.Report T.Error)
  | udp (result : T.UdpResult)

/-- How far the user has closed its side of a connection.
* `open`: SEND is allowed.
* `finished`: CLOSE was called ("I have no more to send", RFC 9293 3.9.1.4).
* `aborted`: ABORT was called: "the TCB to be removed" (3.9.1.6). -/
inductive Writing where
  | «open»
  | finished
  | aborted
deriving DecidableEq, Repr

/-- What a TCP slot in use is.
* `listening binding`: a LISTEN record of the binding.
* `waiting binding peer`: a record of the binding that TCP opened, not yet
  accepted.
* `connection name writing`: a connection the user holds under `name`.
* `releasing binding`: a record of a binding that was unbound, being closed
  or aborted. -/
inductive Use where
  | listening (binding : T.Name)
  | waiting (binding : T.Name) (peer : T.Peer)
  | connection (name : T.Name) (writing : Writing)
  | releasing (binding : T.Name)

/-- What TCP told of a connection that has not yet gone up. -/
inductive Pending where
  | opened (peer : T.Peer)
  | event (notice : Many.Notice T.Report T.Error)
  | writable (room : Nat)
  | closed (receive send : T.Buffer)

/-- A TCP slot in use: what it is, and what TCP told of it that has not gone
up, oldest first. -/
structure Record where
  use : Use T
  held : List (Pending T)

/-- A binding: its passive OPEN's endpoint, its backlog, the `accept` calls
waiting for a connection, its LISTEN records, its records TCP opened that
are not yet accepted, oldest first, and its LISTEN records TCP has not yet
named. -/
structure Binding where
  endpoint : T.Endpoint
  backlog : Nat
  accepts : Nat
  listening : List T.Slot
  waiting : List T.Slot
  unnamed : Nat

/-- The records a binding holds. -/
def Binding.records {T : Types} (b : Binding T) : Nat :=
  b.listening.length + b.waiting.length + b.unnamed

/-- An OPEN given to TCP that TCP has not yet answered (`named` or
`refused`).
* `listen binding`: a passive OPEN for a LISTEN record of the binding.
* `open endpoint`: an active OPEN to the endpoint. -/
inductive Awaiting where
  | listen (binding : T.Name)
  | «open» (endpoint : T.Endpoint)

/-- Where a port's receive port stands with UDP: its bind not yet answered,
bound to this receive port, or refused. -/
inductive PortBind where
  | pending
  | bound (port : T.UdpPort)
  | refused

/-- A UDP port: where its bind stands, and whether the user closed it. -/
structure Port where
  bind : PortBind T
  closing : Bool

/-- What a result of UDP's is to the socket layer (`Udp.Result`, read by the
configuration's `udpKind`).
* `forPort port`: given to a receive port: a datagram delivered or lost, an
  ICMP error passed up (RFC 768 User Interface; RFC 1122 4.1.3.3).
* `bound port`: the answer to a bind: the receive port made.
* `bindRefused`: the answer to a bind: refused.
* `closed`: the answer to a close.
* `answer`: the answer to a send or a query.
* `other`: for no application: a datagram rejected or claimed by no port, an
  ICMP error discarded. -/
inductive UdpKind where
  | forPort (port : T.UdpPort)
  | bound (port : T.UdpPort)
  | bindRefused
  | closed
  | answer
  | other

/-- The socket layer's state.
* `given`: every name given, so none is given twice.
* `bindings`: the live bindings.
* `records`, `inUse`: the TCP slots in use, and what each is: the map from
  the layer's records to the slots TCP named.
* `awaiting`: the OPENs given to TCP and not yet answered, oldest first.
* `connections`: the slot of each connection the user holds.
* `ports`, `portList`: the UDP ports, and their names.
* `pending`: the ports whose calls UDP has yet to answer, one entry per call,
  oldest first. -/
structure State where
  given : List T.Name
  bindings : T.Name → Option (Binding T)
  records : T.Slot → Option (Record T)
  inUse : List T.Slot
  awaiting : List (Awaiting T)
  connections : T.Name → Option T.Slot
  ports : T.Name → Option (Port T)
  portList : List T.Name
  pending : List T.Name

/-- The start: nothing bound, open or given. -/
def State.init : State T where
  given := []
  bindings := fun _ => none
  records := fun _ => none
  inUse := []
  awaiting := []
  connections := fun _ => none
  ports := fun _ => none
  portList := []
  pending := []

/-- The socket layer's configuration: the most TCP records and UDP ports it
holds (the memory it was given), which endpoints name a remote socket, and
what each result of UDP's is. -/
structure Config where
  records : Nat
  udpPorts : Nat
  remoteSpecified : T.Endpoint → Bool
  udpKind : T.UdpResult → UdpKind T

/-- An event of the socket layer.
* `call command up down`: the user's call, what it gives the user, and what
  it gives TCP and UDP.
* `below item up down`: what TCP or UDP gave, and what follows.
* `deliver slot up`: the oldest thing TCP told of a connection goes up. -/
inductive Ev where
  | call (command : Command T) (up : List (Event T)) (down : List (Down T))
  | below (item : Below T) (up : List (Event T)) (down : List (Down T))
  | deliver (slot : T.Slot) (up : Event T)

variable {T}

/-- The layer has room for one more TCP record: those TCP named and those
it has yet to answer are fewer than its memory holds. -/
def State.Room (cfg : Config T) (st : State T) : Prop :=
  st.inUse.length + st.awaiting.length < cfg.records

/-- The layer has no room for another TCP record: there is no room to
create a new connection. -/
def State.NoRoom (cfg : Config T) (st : State T) : Prop := ¬ st.Room cfg

/-- The user holds the port `p` and has not closed it. -/
def State.PortOpen (st : State T) (p : T.Name) : Prop :=
  ∃ b, st.ports p = some ⟨b, false⟩

/-- The state without the port `p`. -/
def State.dropPort (st : State T) (p : T.Name) : State T :=
  { st with ports := upd st.ports p none, portList := st.portList.erase p }

/-- The connection named `c` is on slot `s`, with this record. -/
def State.Conn (st : State T) (c : T.Name) (s : T.Slot) (w : Writing) (held : List (Pending T)) :
    Prop :=
  st.connections c = some s ∧ st.records s = some ⟨.connection c w, held⟩

/-- The user holds a connection named `c` that it has not aborted. -/
def State.Live (st : State T) (c : T.Name) : Prop :=
  ∃ s w held, st.Conn c s w held ∧ w ≠ .aborted

/- RFC 9293 §3.10.2, SEND Call, verbatim:

   FIN-WAIT-1 STATE
   FIN-WAIT-2 STATE
   CLOSING STATE
   LAST-ACK STATE
   TIME-WAIT STATE

   *  Return "error: connection closing" and do not service request.

   RFC 9293 §3.10.4, CLOSE Call, verbatim:

   FIN-WAIT-1 STATE
   FIN-WAIT-2 STATE

   *  Strictly speaking, this is an error and should receive an "error:
      connection closing" response.  An "ok" response would be
      acceptable, too, as long as a second FIN is not emitted (the first
      FIN may be retransmitted, though).

   RFC 9293 §3.9.1.4, verbatim:

   Thus,
   CLOSE means "I have no more to send" but does not mean "I will not
   receive any more."
-/

/-- What a call on a connection leaves of the user's side, or `none` when
it is answered "error: connection closing": SEND after CLOSE, and CLOSE
after CLOSE. RECEIVE is allowed after CLOSE ("CLOSE means "I have no more
to send" but does not mean "I will not receive any more""). ABORT is
allowed in every state (RFC 9293 3.10.5: in CLOSING, LAST-ACK and TIME-WAIT
"Respond with "ok" and delete the TCB"). -/
def afterCommand {P : Type} : Writing → Many.Call P → Option Writing
  | .open, .send _ _ => some .open
  | .open, .receive _ => some .open
  | .finished, .receive _ => some .finished
  | .open, .close => some .finished
  | .aborted, _ => none
  | _, .abort => some .aborted
  | _, _ => none

/-- The state with slot `s` free again. -/
def State.freeSlot (st : State T) (s : T.Slot) : State T :=
  { st with records := upd st.records s none, inUse := st.inUse.erase s }

/-- Every name given out is new. -/
def State.give (st : State T) (n : T.Name) : State T := { st with given := n :: st.given }

/-- The step relation: each constructor is one rule, with its RFC text. -/
inductive Step (cfg : Config T) : State T → Ev T → State T → Prop
  /- RFC 9293 §3.9.1.1, verbatim:

     If the active/passive flag is set to passive, then this is a call to
     LISTEN for an incoming connection.

     Every passive OPEN call either creates a new connection record in
     LISTEN state, or it returns an error; it MUST NOT affect any
     previously created connection record (MUST-41).

     A local connection name will be returned to the user by the TCP
     implementation.

     RFC 1122 §4.2.2.18, verbatim:

            IMPLEMENTATION:
                 Acceptable implementations of concurrent opens may
                 permit multiple passive OPEN calls, or they may allow
                 "cloning" of LISTEN-state connections from a single
                 passive OPEN call.
  -/
  /-- `bind`: a new binding, named with a name never given, with one LISTEN
  record, given to TCP as a passive OPEN with the user's buffers; the
  record has its slot when TCP names it (`namedListen`). No other record
  changes. -/
  | bindOk {st : State T} {ep : T.Endpoint} {k : Nat} {rx tx : T.Buffer} {b : T.Name} :
      0 < k → b ∉ st.given → st.Room cfg →
      Step cfg st (.call (.bind ep k rx tx) [.bound b] [.tcp (.listen ep rx tx)])
        { (st.give b) with
          bindings := upd st.bindings b (some ⟨ep, k, 0, [], [], 1⟩)
          awaiting := st.awaiting ++ [.listen b] }
  /- RFC 9293 §3.10.1, OPEN Call, CLOSED STATE, verbatim:

     *  If the caller does not have access to the local socket specified,
        return "error: connection illegal for this process".  If there is
        no room to create a new connection, return "error: insufficient
        resources".
  -/
  /-- `bind` refused for no room: the layer has no room for a record, or the
  backlog is zero, so it can hold no record. -/
  | bindFull {st : State T} {ep : T.Endpoint} {k : Nat} {rx tx : T.Buffer} :
      (k = 0 ∨ st.NoRoom cfg) →
      Step cfg st (.call (.bind ep k rx tx) [.refused (.bind ep k rx tx) .insufficientResources] [])
        st
  /-- `listen`: one more LISTEN record of a live binding holding fewer than
  its backlog, at the binding's endpoint, with the user's buffers (RFC 1122
  4.2.2.18, "multiple passive OPEN calls"; MUST-41); it has its slot when
  TCP names it (`namedListen`). -/
  | listenOk {st : State T} {b : T.Name} {B : Binding T} {rx tx : T.Buffer} :
      st.bindings b = some B → B.records < B.backlog → st.Room cfg →
      Step cfg st (.call (.listen b rx tx) [] [.tcp (.listen B.endpoint rx tx)])
        { st with
          bindings := upd st.bindings b (some { B with unnamed := B.unnamed + 1 })
          awaiting := st.awaiting ++ [.listen b] }
  /-- `listen` refused for no room: the binding holds its backlog, or the
  layer has no room for a record (RFC 9293 3.10.1, "If there is no room to
  create a new connection, return "error: insufficient resources""). -/
  | listenFull {st : State T} {b : T.Name} {B : Binding T} {rx tx : T.Buffer} :
      st.bindings b = some B → (B.backlog ≤ B.records ∨ st.NoRoom cfg) →
      Step cfg st (.call (.listen b rx tx) [.refused (.listen b rx tx) .insufficientResources] [])
        st
  /- RFC 9293 §3.10.4, CLOSE Call, CLOSED STATE, verbatim:

     *  Otherwise, return "error: connection does not exist".
  -/
  /-- `listen` on a name that is no binding. -/
  | listenGone {st : State T} {b : T.Name} {rx tx : T.Buffer} :
      st.bindings b = none →
      Step cfg st
        (.call (.listen b rx tx) [.refused (.listen b rx tx) .connectionDoesNotExist] []) st
  /- RFC 9293 §3.9.1.1, verbatim:

     A local connection name will be returned to the user by the TCP
     implementation.  The local connection name can then be used as a
     shorthand term for the connection defined by the <local socket,
     remote socket> pair.

     RFC 9293 §3.10.3, RECEIVE Call, LISTEN STATE, verbatim:

     *  Queue for processing after entering ESTABLISHED state.
  -/
  /-- `accept` with a connection waiting: the oldest one is the user's, under
  a name never given; what TCP told of it so far stays held for it. -/
  | acceptNow {st : State T} {b c : T.Name} {B : Binding T} {s : T.Slot} {rest : List T.Slot}
      {peer : T.Peer} {held : List (Pending T)} :
      st.bindings b = some B → B.waiting = s :: rest →
      st.records s = some ⟨.waiting b peer, held⟩ → c ∉ st.given →
      Step cfg st (.call (.accept b) [.accepted b c peer] [])
        { (st.give c) with
          bindings := upd st.bindings b (some { B with waiting := rest })
          records := upd st.records s (some ⟨.connection c .open, held⟩)
          connections := upd st.connections c (some s) }
  /-- `accept` with no connection waiting: it is queued, as a RECEIVE in
  LISTEN is, until one opens (`openedAccepted`). -/
  | acceptLater {st : State T} {b : T.Name} {B : Binding T} :
      st.bindings b = some B → B.waiting = [] →
      Step cfg st (.call (.accept b) [] [])
        { st with bindings := upd st.bindings b (some { B with accepts := B.accepts + 1 }) }
  /-- `accept` on a name that is no binding. -/
  | acceptGone {st : State T} {b : T.Name} :
      st.bindings b = none →
      Step cfg st (.call (.accept b) [.refused (.accept b) .connectionDoesNotExist] []) st
  /- RFC 9293 §3.10.4, CLOSE Call, verbatim:

     LISTEN STATE

     *  Any outstanding RECEIVEs are returned with "error: closing"
        responses.  Delete TCB, enter CLOSED state, and return.
  -/
  /-- `unbind`: the binding is gone; each queued `accept` is returned with
  "error: closing"; each LISTEN record is closed and each record TCP opened
  and the user never accepted is aborted, and their buffers come back as
  TCP closes them (`releasedRecord`). -/
  | unbindOk {st : State T} {b : T.Name} {B : Binding T} :
      st.bindings b = some B →
      Step cfg st
        (.call (.unbind b) (List.replicate B.accepts (.refused (.accept b) .closing))
          (B.listening.map (fun s => .tcp (.stream s .close)) ++
            B.waiting.map (fun s => .tcp (.stream s .abort))))
        { st with
          bindings := upd st.bindings b none
          records := fun s =>
            if s ∈ B.listening ∨ s ∈ B.waiting then some ⟨.releasing b, []⟩ else st.records s }
  /-- `unbind` on a name that is no binding. -/
  | unbindGone {st : State T} {b : T.Name} :
      st.bindings b = none →
      Step cfg st (.call (.unbind b) [.refused (.unbind b) .connectionDoesNotExist] []) st
  /- RFC 9293 §3.10.1, OPEN Call, CLOSED STATE, verbatim:

     If passive, enter the LISTEN state and
        return.  If active and the remote socket is unspecified, return
        "error: remote socket unspecified"; if active and the remote
        socket is specified, issue a SYN segment.

     RFC 9293 §3.9.1.1, verbatim:

     On an active OPEN command, the TCP endpoint will begin the procedure
     to synchronize (i.e., establish) the connection at once.
  -/
  /-- An active `open` with a remote socket, with room for a record: TCP is
  given the OPEN with the user's buffers at once; the user has the
  connection's name when TCP names its slot (`namedOpen`). -/
  | openOk {st : State T} {ep : T.Endpoint} {rx tx : T.Buffer} :
      cfg.remoteSpecified ep = true → st.Room cfg →
      Step cfg st (.call (.open ep rx tx) [] [.tcp (.open ep rx tx)])
        { st with awaiting := st.awaiting ++ [.open ep] }
  /-- An active `open` with no remote socket. -/
  | openUnspecified {st : State T} {ep : T.Endpoint} {rx tx : T.Buffer} :
      cfg.remoteSpecified ep = false →
      Step cfg st
        (.call (.open ep rx tx) [.refused (.open ep rx tx) .remoteSocketUnspecified] []) st
  /-- An active `open` with no room for a record. -/
  | openFull {st : State T} {ep : T.Endpoint} {rx tx : T.Buffer} :
      cfg.remoteSpecified ep = true → st.NoRoom cfg →
      Step cfg st (.call (.open ep rx tx) [.refused (.open ep rx tx) .insufficientResources] [])
        st
  /- RFC 9293 §3.9.1.2, verbatim:

     This call causes the data contained in the indicated user buffer to
     be sent on the indicated connection.

     RFC 9293 §3.9.1.4, verbatim:

     This command causes the connection specified to be closed.

     RFC 9293 §3.9.1.6, verbatim:

     This command causes all pending SENDs and RECEIVES to be aborted, the
     TCB to be removed, and a special RST message to be sent to the remote
     TCP peer of the connection.
  -/
  /-- SEND, RECEIVE, CLOSE or ABORT on a connection the user holds and has not
  aborted, and allowed in how far it has closed its side: given to the
  connection's own slot, unchanged. -/
  | streamOk {st : State T} {c : T.Name} {s : T.Slot} {w w' : Writing}
      {held : List (Pending T)} {cmd : Many.Call T.Params} :
      st.Conn c s w held → afterCommand w cmd = some w' →
      Step cfg st (.call (.stream c cmd) [] [.tcp (.stream s cmd)])
        { st with records := upd st.records s (some ⟨.connection c w', held⟩) }
  /-- SEND after CLOSE, or CLOSE after CLOSE: "error: connection closing",
  not serviced. -/
  | streamClosing {st : State T} {c : T.Name} {s : T.Slot} {w : Writing}
      {held : List (Pending T)} {cmd : Many.Call T.Params} :
      st.Conn c s w held → w ≠ .aborted → afterCommand w cmd = none →
      Step cfg st (.call (.stream c cmd) [.refused (.stream c cmd) .connectionClosing] []) st
  /- RFC 9293 §3.10.2, SEND Call, CLOSED STATE (i.e., TCB does not exist),
     verbatim:

     *  Otherwise, return "error: connection does not exist".
  -/
  /-- A call on a connection the user does not hold, or has aborted (the TCB
  is removed, RFC 9293 3.9.1.6). -/
  | streamGone {st : State T} {c : T.Name} {cmd : Many.Call T.Params} :
      ¬ st.Live c →
      Step cfg st (.call (.stream c cmd) [.refused (.stream c cmd) .connectionDoesNotExist] [])
        st
  /- RFC 768, User Interface, verbatim:

     A user interface should allow

       the creation of new receive ports,
  -/
  /-- `udpBind`: a new port, named with a name never given, while the layer
  holds fewer ports than it may; the user's request goes to UDP unchanged,
  and UDP's answer to it goes to the port (`udpBound`). -/
  | udpBindOk {st : State T} {req : T.UdpBind} {p : T.Name} :
      p ∉ st.given → st.portList.length < cfg.udpPorts →
      Step cfg st (.call (.udpBind req) [.udpBound p] [.udpBind req])
        { (st.give p) with
          ports := upd st.ports p (some ⟨.pending, false⟩)
          portList := p :: st.portList
          pending := st.pending ++ [p] }
  /-- `udpBind` with no room for another port (RFC 9293 3.10.1's "error:
  insufficient resources", the same answer for the same want of room). -/
  | udpBindFull {st : State T} {req : T.UdpBind} :
      cfg.udpPorts ≤ st.portList.length →
      Step cfg st (.call (.udpBind req) [.refused (.udpBind req) .insufficientResources] []) st
  /- RFC 768, User Interface, verbatim:

       receive  operations  on the receive  ports that return the data octets
       and an indication of source port and source address,

       and an operation  that allows  a datagram  to be sent,  specifying the
       data, source and destination ports and addresses to be sent.

     RFC 1122 §4.1.4, verbatim:

         The application interface to UDP MUST provide the full services
         of the IP/transport interface described in Section 3.4 of this
         document.  Thus, an application using UDP needs the functions
         of the GET_SRCADDR(), GET_MAXSIZES(), ADVISE_DELIVPROB(), and
         RECV_ICMP() calls described in Section 3.4.

         An application-layer program MUST be able to set the TTL and
         TOS values as well as IP options for sending a UDP datagram,
         and these values must be passed transparently to the IP layer.
  -/
  /-- A UDP call on a port the user holds: given to UDP unchanged, and UDP's
  answer to it goes to the port (`udpAnswer`). -/
  | udpOk {st : State T} {p : T.Name} {call : T.UdpCall} :
      st.PortOpen p →
      Step cfg st (.call (.udp p call) [] [.udpCall call]) { st with pending := st.pending ++ [p] }
  /-- A UDP call on a name that is no port the user holds. -/
  | udpGone {st : State T} {p : T.Name} {call : T.UdpCall} :
      ¬ st.PortOpen p →
      Step cfg st (.call (.udp p call) [.refused (.udp p call) .connectionDoesNotExist] []) st
  /-- `udpClose` on a bound port: UDP is asked to close its receive port. -/
  | udpCloseBound {st : State T} {p : T.Name} {rp : T.UdpPort} :
      st.ports p = some ⟨.bound rp, false⟩ →
      Step cfg st (.call (.udpClose p) [] [.udpClose rp])
        { st with
          ports := upd st.ports p (some ⟨.bound rp, true⟩)
          pending := st.pending ++ [p] }
  /-- `udpClose` on a port whose bind UDP has not answered: the close goes
  to UDP when the bind is answered (`udpBoundClosing`). -/
  | udpClosePending {st : State T} {p : T.Name} :
      st.ports p = some ⟨.pending, false⟩ →
      Step cfg st (.call (.udpClose p) [] [])
        { st with ports := upd st.ports p (some ⟨.pending, true⟩) }
  /-- `udpClose` on a port UDP refused to bind: UDP holds nothing for it, so
  it is gone at once. -/
  | udpCloseRefused {st : State T} {p : T.Name} :
      st.ports p = some ⟨.refused, false⟩ →
      Step cfg st (.call (.udpClose p) [.udpClosed p] []) (st.dropPort p)
  /-- `udpClose` on a name that is no port the user holds. -/
  | udpCloseGone {st : State T} {p : T.Name} :
      ¬ st.PortOpen p →
      Step cfg st (.call (.udpClose p) [.refused (.udpClose p) .connectionDoesNotExist] []) st
  /- RFC 9293 §3.9.1.5, verbatim:

     Format: STATUS (local connection name) -> status data

     This command returns a data block containing the following
     information:

     Depending on the state of the connection, or on the implementation
     itself, some of this information may not be available or meaningful.
  -/
  /-- STATUS on a connection the user holds: asked of its own slot. -/
  | statusOk {st : State T} {c : T.Name} {s : T.Slot} {w : Writing} {held : List (Pending T)} :
      st.Conn c s w held → w ≠ .aborted →
      Step cfg st (.call (.status c) [] [.tcp (.status s)]) st
  /- RFC 9293 §3.10.6, STATUS Call, CLOSED STATE, verbatim:

     *  Otherwise, return "error: connection does not exist".
  -/
  /-- STATUS on a connection the user does not hold, or has aborted. -/
  | statusGone {st : State T} {c : T.Name} :
      ¬ st.Live c →
      Step cfg st (.call (.status c) [.refused (.status c) .connectionDoesNotExist] []) st
  /- RFC 9293 §3.9.1, verbatim:

   (a)  general information about a connection (e.g., interrupts, remote
        close, binding of unspecified remote socket).

     RFC 9293 §3.9.1.2, verbatim:

     Some TCP implementations
     may notify the user when an unspecified socket is bound.
  -/
  /- RFC 9293 §3.9.1.1, verbatim:

     Format: OPEN (local port, remote socket, active/passive [, timeout]
     [, Diffserv field] [, security/compartment] [, local IP address] [,
     options]) -> local connection name

     RFC 9293 §3.10.1, OPEN Call, CLOSED STATE, verbatim:

     If there is no room to create a new connection, return "error:
     insufficient resources".
  -/
  /-- TCP named the slot of the oldest OPEN it had not answered, a LISTEN
  record of a live binding: the record is on that slot, last of the
  binding's LISTEN records. -/
  | namedListen {st : State T} {s : T.Slot} {b : T.Name} {B : Binding T}
      {rest : List (Awaiting T)} :
      st.awaiting = .listen b :: rest → st.bindings b = some B → s ∉ st.inUse →
      Step cfg st (.below (.tcp (.named s)) [] [])
        { st with
          bindings := upd st.bindings b
            (some { B with listening := B.listening ++ [s], unnamed := B.unnamed - 1 })
          records := upd st.records s (some ⟨.listening b, []⟩)
          inUse := s :: st.inUse
          awaiting := rest }
  /-- TCP named the slot of a LISTEN record whose binding was unbound since:
  the record is closed, as `unbindOk` closes the binding's other LISTEN
  records, and its buffers come back as TCP closes it (`releasedRecord`). -/
  | namedReleasing {st : State T} {s : T.Slot} {b : T.Name} {rest : List (Awaiting T)} :
      st.awaiting = .listen b :: rest → st.bindings b = none → s ∉ st.inUse →
      Step cfg st (.below (.tcp (.named s)) [] [.tcp (.stream s .close)])
        { st with
          records := upd st.records s (some ⟨.releasing b, []⟩)
          inUse := s :: st.inUse
          awaiting := rest }
  /-- TCP named the slot of the oldest OPEN it had not answered, an active
  one: the user has the connection under a name never given ("-> local
  connection name"). -/
  | namedOpen {st : State T} {s : T.Slot} {ep : T.Endpoint} {c : T.Name}
      {rest : List (Awaiting T)} :
      st.awaiting = .open ep :: rest → c ∉ st.given → s ∉ st.inUse →
      Step cfg st (.below (.tcp (.named s)) [.opening c] [])
        { (st.give c) with
          records := upd st.records s (some ⟨.connection c .open, []⟩)
          inUse := s :: st.inUse
          connections := upd st.connections c (some s)
          awaiting := rest }
  /-- TCP had no room for the LISTEN record of a live binding: it holds one
  record fewer, and its buffers come back. -/
  | refusedListen {st : State T} {rx tx : T.Buffer} {b : T.Name} {B : Binding T}
      {rest : List (Awaiting T)} :
      st.awaiting = .listen b :: rest → st.bindings b = some B →
      Step cfg st (.below (.tcp (.refused rx tx)) [.released b rx tx] [])
        { st with
          bindings := upd st.bindings b (some { B with unnamed := B.unnamed - 1 })
          awaiting := rest }
  /-- TCP had no room for the LISTEN record of a binding that was unbound:
  its buffers come back. -/
  | refusedReleasing {st : State T} {rx tx : T.Buffer} {b : T.Name}
      {rest : List (Awaiting T)} :
      st.awaiting = .listen b :: rest → st.bindings b = none →
      Step cfg st (.below (.tcp (.refused rx tx)) [.released b rx tx] [])
        { st with awaiting := rest }
  /-- TCP had no room for the active OPEN: it is refused with "error:
  insufficient resources", and its buffers come back in it. -/
  | refusedOpen {st : State T} {rx tx : T.Buffer} {ep : T.Endpoint} {rest : List (Awaiting T)} :
      st.awaiting = .open ep :: rest →
      Step cfg st
        (.below (.tcp (.refused rx tx)) [.refused (.open ep rx tx) .insufficientResources] [])
        { st with awaiting := rest }
  /-- TCP opened a LISTEN record of a live binding, and no `accept` waits:
  the user is told of a new connection, which waits for `accept`. -/
  | openedWaiting {st : State T} {s : T.Slot} {peer : T.Peer} {b : T.Name} {B : Binding T}
      {held : List (Pending T)} :
      st.records s = some ⟨.listening b, held⟩ → st.bindings b = some B → B.accepts = 0 →
      Step cfg st (.below (.tcp (.opened s peer)) [.newConnection b peer] [])
        { st with
          bindings := upd st.bindings b
            (some { B with listening := B.listening.erase s, waiting := B.waiting ++ [s] })
          records := upd st.records s (some ⟨.waiting b peer, held⟩) }
  /-- TCP opened a LISTEN record of a live binding and an `accept` waits:
  the user is told of the new connection and the `accept` is answered with
  its name, never given before. -/
  | openedAccepted {st : State T} {s : T.Slot} {peer : T.Peer} {b c : T.Name} {B : Binding T}
      {held : List (Pending T)} :
      st.records s = some ⟨.listening b, held⟩ → st.bindings b = some B → 0 < B.accepts →
      c ∉ st.given →
      Step cfg st (.below (.tcp (.opened s peer)) [.newConnection b peer, .accepted b c peer] [])
        { (st.give c) with
          bindings := upd st.bindings b
            (some { B with listening := B.listening.erase s, accepts := B.accepts - 1 })
          records := upd st.records s (some ⟨.connection c .open, held⟩)
          connections := upd st.connections c (some s) }
  /-- TCP opened a record of a binding that was unbound: it is aborted. -/
  | openedReleasing {st : State T} {s : T.Slot} {peer : T.Peer} {b : T.Name} :
      st.records s = some ⟨.releasing b, []⟩ →
      Step cfg st (.below (.tcp (.opened s peer)) [] [.tcp (.stream s .abort)]) st
  /- RFC 9293 §3.9.1.2, verbatim:

     We have implicitly assumed an asynchronous user interface in which a
     SEND later elicits some kind of SIGNAL or pseudo-interrupt from the
     serving TCP endpoint.
  -/
  /-- TCP finished the active open of a connection the user holds: held for
  the user, after what was held before. -/
  | tcpOpened {st : State T} {s : T.Slot} {peer : T.Peer} {c : T.Name} {w : Writing}
      {held : List (Pending T)} :
      st.records s = some ⟨.connection c w, held⟩ →
      Step cfg st (.below (.tcp (.opened s peer)) [] [])
        { st with records := upd st.records s (some ⟨.connection c w, held ++ [.opened peer]⟩) }
  /- RFC 9293 §3.9.1.3, verbatim:

     To distinguish among several outstanding RECEIVEs and to take care of
     the case that a buffer is not completely filled, the return code is
     accompanied by both a buffer pointer and a byte count indicating the
     actual length of the data received.

     RFC 9293 §3.9.1.8, verbatim:

     There MUST be a mechanism for reporting soft TCP error conditions to
     the application (MUST-47).
  -/
  /-- What TCP tells of a connection the user holds is held for it, after
  what was held before. -/
  | tcpEvent {st : State T} {s : T.Slot} {e : Many.Notice T.Report T.Error} {c : T.Name} {w : Writing}
      {held : List (Pending T)} :
      st.records s = some ⟨.connection c w, held⟩ →
      Step cfg st (.below (.tcp (.stream s e)) [] [])
        { st with records := upd st.records s (some ⟨.connection c w, held ++ [.event e]⟩) }
  /-- What TCP tells of a record it opened and the user has not accepted is
  held for it until `accept`. -/
  | tcpEventWaiting {st : State T} {s : T.Slot} {e : Many.Notice T.Report T.Error} {b : T.Name} {peer : T.Peer}
      {held : List (Pending T)} :
      st.records s = some ⟨.waiting b peer, held⟩ →
      Step cfg st (.below (.tcp (.stream s e)) [] [])
        { st with records := upd st.records s (some ⟨.waiting b peer, held ++ [.event e]⟩) }
  /-- What TCP tells of a record of a binding that was unbound goes to no
  one: the user never held it. -/
  | tcpEventReleasing {st : State T} {s : T.Slot} {e : Many.Notice T.Report T.Error} {b : T.Name} :
      st.records s = some ⟨.releasing b, []⟩ →
      Step cfg st (.below (.tcp (.stream s e)) [] []) st
  /-- TCP closed a connection the user holds and handed back its buffers:
  held for the user, after what was held before. -/
  | tcpClosed {st : State T} {s : T.Slot} {rx tx : T.Buffer} {c : T.Name} {w : Writing}
      {held : List (Pending T)} :
      st.records s = some ⟨.connection c w, held⟩ →
      Step cfg st (.below (.tcp (.closed s rx tx)) [] [])
        { st with
          records := upd st.records s (some ⟨.connection c w, held ++ [.closed rx tx]⟩) }
  /-- TCP closed a record of a binding that was unbound: its buffers go back
  to the user, and the slot is free. -/
  | releasedRecord {st : State T} {s : T.Slot} {rx tx : T.Buffer} {b : T.Name} :
      st.records s = some ⟨.releasing b, []⟩ →
      Step cfg st (.below (.tcp (.closed s rx tx)) [.released b rx tx] []) (st.freeSlot s)
  /- RFC 9293 §3.10.6, STATUS Call, verbatim:

     ESTABLISHED STATE

     *  Return "state = ESTABLISHED" and the TCB pointer.
  -/
  /-- TCP's answer to STATUS goes to the connection's name. -/
  | statusAnswer {st : State T} {s : T.Slot} {i : T.Info} {c : T.Name} {w : Writing}
      {held : List (Pending T)} :
      st.records s = some ⟨.connection c w, held⟩ →
      Step cfg st (.below (.tcp (.status s i)) [.status c i] []) st
  /-- TCP's answer to STATUS for a slot the user no longer holds goes to no
  one. -/
  | statusNone {st : State T} {s : T.Slot} {i : T.Info} :
      (∀ c w held, st.records s ≠ some ⟨.connection c w, held⟩) →
      Step cfg st (.below (.tcp (.status s i)) [] []) st
  /- RFC 9293 §3.9.1.2, verbatim:

     We have implicitly assumed an asynchronous user interface in which a
     SEND later elicits some kind of SIGNAL or pseudo-interrupt from the
     serving TCP endpoint.
  -/
  /-- TCP's report that a connection the user holds has room to write again
  is held for it, after what was held before. -/
  | tcpWritable {st : State T} {s : T.Slot} {n : Nat} {c : T.Name} {w : Writing}
      {held : List (Pending T)} :
      st.records s = some ⟨.connection c w, held⟩ →
      Step cfg st (.below (.tcp (.writable s n)) [] [])
        { st with records := upd st.records s (some ⟨.connection c w, held ++ [.writable n]⟩) }
  /-- The same for a record TCP opened that the user has not accepted, until
  `accept`. -/
  | tcpWritableWaiting {st : State T} {s : T.Slot} {n : Nat} {b : T.Name} {peer : T.Peer}
      {held : List (Pending T)} :
      st.records s = some ⟨.waiting b peer, held⟩ →
      Step cfg st (.below (.tcp (.writable s n)) [] [])
        { st with records := upd st.records s (some ⟨.waiting b peer, held ++ [.writable n]⟩) }
  /-- The same for a record of a binding that was unbound goes to no one. -/
  | tcpWritableReleasing {st : State T} {s : T.Slot} {n : Nat} {b : T.Name} :
      st.records s = some ⟨.releasing b, []⟩ →
      Step cfg st (.below (.tcp (.writable s n)) [] []) st
  /- RFC 768, User Interface, verbatim:

       receive  operations  on the receive  ports that return the data octets
       and an indication of source port and source address,

     RFC 1122 §4.1.3.3, verbatim:

            UDP MUST pass to the application layer all ICMP error
            messages that it receives from the IP layer.
  -/
  /-- What UDP gives a receive port goes to the port bound to it,
  unchanged. -/
  | udpForPort {st : State T} {r : T.UdpResult} {rp : T.UdpPort} {p : T.Name} {closing : Bool} :
      cfg.udpKind r = .forPort rp → st.ports p = some ⟨.bound rp, closing⟩ →
      Step cfg st (.below (.udp r) [.udp p r] []) st
  /-- What UDP gives a receive port no port is bound to goes to no one. -/
  | udpForNone {st : State T} {r : T.UdpResult} {rp : T.UdpPort} :
      cfg.udpKind r = .forPort rp → (∀ p P, st.ports p = some P → P.bind ≠ .bound rp) →
      Step cfg st (.below (.udp r) [] []) st
  /-- What UDP gives no application goes to no one. -/
  | udpOther {st : State T} {r : T.UdpResult} :
      cfg.udpKind r = .other → Step cfg st (.below (.udp r) [] []) st
  /-- UDP's answer to a send or a query goes to the port that made the
  oldest call UDP has not answered. -/
  | udpAnswer {st : State T} {r : T.UdpResult} {p : T.Name} {rest : List T.Name} :
      cfg.udpKind r = .answer → st.pending = p :: rest →
      Step cfg st (.below (.udp r) [.udp p r] []) { st with pending := rest }
  /-- UDP bound the port's receive port. -/
  | udpBound {st : State T} {r : T.UdpResult} {rp : T.UdpPort} {p : T.Name} {rest : List T.Name} :
      cfg.udpKind r = .bound rp → st.pending = p :: rest → st.ports p = some ⟨.pending, false⟩ →
      Step cfg st (.below (.udp r) [.udp p r] [])
        { st with ports := upd st.ports p (some ⟨.bound rp, false⟩), pending := rest }
  /-- UDP bound the receive port of a port the user has closed: it is closed
  in turn. -/
  | udpBoundClosing {st : State T} {r : T.UdpResult} {rp : T.UdpPort} {p : T.Name}
      {rest : List T.Name} :
      cfg.udpKind r = .bound rp → st.pending = p :: rest → st.ports p = some ⟨.pending, true⟩ →
      Step cfg st (.below (.udp r) [.udp p r] [.udpClose rp])
        { st with ports := upd st.ports p (some ⟨.bound rp, true⟩), pending := rest ++ [p] }
  /-- UDP refused the port's bind. -/
  | udpBindRefused {st : State T} {r : T.UdpResult} {p : T.Name} {rest : List T.Name} :
      cfg.udpKind r = .bindRefused → st.pending = p :: rest → st.ports p = some ⟨.pending, false⟩ →
      Step cfg st (.below (.udp r) [.udp p r] [])
        { st with ports := upd st.ports p (some ⟨.refused, false⟩), pending := rest }
  /-- UDP refused the bind of a port the user has closed: it is gone. -/
  | udpBindRefusedClosing {st : State T} {r : T.UdpResult} {p : T.Name} {rest : List T.Name} :
      cfg.udpKind r = .bindRefused → st.pending = p :: rest → st.ports p = some ⟨.pending, true⟩ →
      Step cfg st (.below (.udp r) [.udp p r, .udpClosed p] [])
        { st.dropPort p with pending := rest }
  /-- UDP closed the port's receive port: the port is gone. -/
  | udpClosedAnswer {st : State T} {r : T.UdpResult} {p : T.Name} {rest : List T.Name}
      {b : PortBind T} :
      cfg.udpKind r = .closed → st.pending = p :: rest → st.ports p = some ⟨b, true⟩ →
      Step cfg st (.below (.udp r) [.udpClosed p] []) { st.dropPort p with pending := rest }
  /-- Stepped, the socket layer gives the user the oldest thing held for a
  connection it holds: its open. -/
  | deliverOpened {st : State T} {s : T.Slot} {c : T.Name} {w : Writing} {peer : T.Peer}
      {rest : List (Pending T)} :
      st.records s = some ⟨.connection c w, .opened peer :: rest⟩ →
      Step cfg st (.deliver s (.opened c peer))
        { st with records := upd st.records s (some ⟨.connection c w, rest⟩) }
  /-- Stepped, the socket layer gives the user the oldest thing held for a
  connection it holds: data, an end, a failure, the end of writing. -/
  | deliverEvent {st : State T} {s : T.Slot} {c : T.Name} {w : Writing} {e : Many.Notice T.Report T.Error}
      {rest : List (Pending T)} :
      st.records s = some ⟨.connection c w, .event e :: rest⟩ →
      Step cfg st (.deliver s (.stream c e))
        { st with records := upd st.records s (some ⟨.connection c w, rest⟩) }
  /-- Stepped, the socket layer gives the user the oldest thing held for a
  connection it holds: room to write again. -/
  | deliverWritable {st : State T} {s : T.Slot} {c : T.Name} {w : Writing} {n : Nat}
      {rest : List (Pending T)} :
      st.records s = some ⟨.connection c w, .writable n :: rest⟩ →
      Step cfg st (.deliver s (.writable c n))
        { st with records := upd st.records s (some ⟨.connection c w, rest⟩) }
  /-- Stepped, the socket layer gives the user the oldest thing held for a
  connection it holds: its close, with its buffers. The name is gone and the
  slot is free. -/
  | deliverClosed {st : State T} {s : T.Slot} {c : T.Name} {w : Writing} {rx tx : T.Buffer}
      {rest : List (Pending T)} :
      st.records s = some ⟨.connection c w, .closed rx tx :: rest⟩ →
      Step cfg st (.deliver s (.closed c rx tx))
        { (st.freeSlot s) with connections := upd st.connections c none }

/-- Nothing is owed: nothing TCP told of a connection the user holds waits to
go up. (A record TCP opened that the user has not accepted keeps what TCP
told of it until `accept`: the user has not asked for it.) -/
def State.Done (st : State T) : Prop :=
  ∀ s c w held, st.records s = some ⟨.connection c w, held⟩ → held = []

/-- The states a log of events takes the start to. -/
inductive Runs (cfg : Config T) : List (Ev T) → State T → Prop
  | nil : Runs cfg [] (State.init T)
  | snoc {log : List (Ev T)} {q q' : State T} {e : Ev T} :
      Runs cfg log q → Step cfg q e q' → Runs cfg (log ++ [e]) q'

/-- The socket layer allows a log it can run from the start. -/
def Allowed (cfg : Config T) (log : List (Ev T)) : Prop := ∃ q, Runs cfg log q

/-- A log is finished when it can end in a state with nothing owed. -/
def Finished (cfg : Config T) (log : List (Ev T)) : Prop := ∃ q, Runs cfg log q ∧ q.Done

/-- What an event takes from below. -/
def Ev.fromBelow : Ev T → List (Below T)
  | .below item _ _ => [item]
  | _ => []

/-- What an event takes from the user. -/
def Ev.fromAbove : Ev T → List (Command T)
  | .call command _ _ => [command]
  | _ => []

/-- What an event gives the user. -/
def Ev.toUp : Ev T → List (Event T)
  | .call _ up _ | .below _ up _ => up
  | .deliver _ up => [up]

/-- What an event gives TCP and UDP. -/
def Ev.toDown : Ev T → List (Down T)
  | .call _ _ down | .below _ _ down => down
  | .deliver .. => []

end Sockets
