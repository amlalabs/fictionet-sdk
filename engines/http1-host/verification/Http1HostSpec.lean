import Machine
import TcpEngineSpec.Shell
import ByteStream.Service
import Http1Refines
import Http1HostSpec.Slots

/-! # The HTTP/1.1 host as a two-way machine

HTTP/1.1 above one TCP host (`engines/http1-host/src/lib.rs`), as core's
two-way machine (`Machines.Spec`), over spec-level items. The host holds
one HTTP/1 connection for each TCP connection that carries HTTP, in a
table of slots, as the Rust holds an `Http1` in each row of core's `Table`.

Each row holds one HTTP/1.1 connection as P0's machine has it
(`Http1Machine.Conn`), and moves only as that machine's spec
(`Http1Machine.spec`, set up for the row's role) lets it. This file says what
the host does around its rows: it routes, converts and schedules.

Below, the host takes what the TCP host gives up (`HostUp`: an answer to a
command, or a notice of one connection) and gives the TCP host its
commands (`TcpCommand`). A notice is its row's byte-stream event
(`eventOf`), and a row's byte-stream command is a call on its pair
(`callOf`, RFC 9293 section 3.9.1). Above, it takes commands with the
connection they are for and gives events with theirs.

The order of a step is the Rust's (`SM::step`): bring the host to the
step's time (`Advance`: rows whose wake has come, then what waits below,
then the held command), then take inputs while there is room, moving on
what waits below after each one taken from below.

The assumptions are per connection. A pair names one connection at a time
but may name another later, so the notices of a pair are split at each
establishment, and the HTTP commands for a pair are runs of the
connections it named, one after another. The guarantees: every HTTP event
is one the HTTP/1.1 machine promises, and the calls on each pair are
byte-stream commands through `callOf`, one run after another. A row's own
calls are its machine's promised commands; the host's abort of a
connection it has no row for, and the stream commands of a handed-over
connection, are calls too, so the per-pair guarantee is `callOf`'s image
and not the machine's promise. -/

namespace Http1HostSpec

open Machines Aeneas.Std Classical

abbrev SocketPair := TcpSpec.SocketPair
abbrev Socket := TcpSpec.Socket
abbrev Address := TcpSpec.Address
abbrev StreamEvent := ByteStream.Service.Event
abbrev StreamCommand := ByteStream.Service.Command

/-! ## Items -/

/-- The shared endpoint layer's refusals (`endpoints::BindError`). -/
inductive BindError
  | addressNotLocal | inUse | noEphemeral | noRoom
  deriving DecidableEq

/-- Why an active OPEN failed (`host::ConnectError`). -/
inductive ConnectError
  | bind (e : BindError) | badRemote | noSource | refused | resources
  deriving DecidableEq

/-- A listening endpoint (`endpoints::Binding`). -/
structure Binding where
  address : Option Address
  port : UInt16
  deriving DecidableEq

/-- Whether the TCP host took a call (`host::Answer::Called`): taken, or
refused as `host::CallError` says. -/
inductive Called
  | taken | nonexistent | notACall | busy
  deriving DecidableEq

/-- The TCP host's answer to a command (`host::Answer`). The last three
answer commands this host never gives. -/
inductive Answer
  | bound (address : Option Address) (port : UInt16) (result : Except BindError Binding)
  | connected (result : Except ConnectError SocketPair)
  | called (pair : SocketPair) (result : Called)
  | source
  | maxSizes
  | advised

/-- What the TCP host gives up (`HostUp`). -/
inductive HostUp
  | answer (a : Answer)
  | notice (pair : SocketPair) (e : TcpSpec.Effect)

/-- What this host asks of the TCP host (`host::Command`, the three this
host gives). -/
inductive TcpCommand
  | bind (address : Option Address) (port : UInt16) (backlog : UInt16)
  | connect (remote : Socket)
  | call (pair : SocketPair) (c : TcpSpec.Command)

/-- What the application asks (`Command`). -/
inductive Command
  | connect (remote : Socket)
  | http (pair : SocketPair) (c : Http1Machine.Cmd)
  | stream (pair : SocketPair) (c : StreamCommand)

/-- What the application is told (`Event`). -/
inductive Event
  | listening (result : Except BindError Binding)
  | connected (remote : Socket) (result : Except ConnectError SocketPair)
  | accepted (pair : SocketPair)
  | http (pair : SocketPair) (e : Http1Machine.Up)
  | stream (pair : SocketPair) (e : StreamEvent)
  | unknown (pair : SocketPair)
  | notHandedOver (pair : SocketPair)

/-! ## The conversion between TCP and the byte stream -/

/-- A TCP error's failure code: its place in `TcpSpec.Error`, from one
(`failure_code`). -/
def failureCode : TcpSpec.Error → UInt64
  | .nonexistent => 1
  | .exists => 2
  | .closing => 3
  | .resources => 4
  | .refused => 5
  | .reset => 6
  | .timeout => 7
  | .invalid => 8
  | .unspecified => 9
  | .badRemote => 10

/-- A connection's notice as the byte-stream event it is (`event_of`),
given the code of its last error notice. TCP follows every error that
ends a connection with a reset; an error notice alone refuses one call. -/
def eventOf (e : TcpSpec.Effect) (cause : UInt64) : Option StreamEvent :=
  match e with
  | .data span => some (.data span)
  | .endOfStream => some (.ended .normal)
  | .reset => some (.failed ⟨cause⟩)
  | .closed => some .closed
  | _ => none

/-- A byte-stream command as the TCP call it is (`call_of`): a write is
SEND without urgent data; finishing the write and closing are CLOSE, which
ends only the sending direction; an abort is ABORT. -/
def callOf : StreamCommand → TcpSpec.Command
  | .write span => .write span false
  | .finishWrite => .close
  | .close => .close
  | .abort => .abort

/-- Received octets as at most `segment` of them and the rest, sharing the
backing buffer (`split`). -/
def split (segment : Nat) : StreamEvent → StreamEvent × Option StreamEvent
  | .data span =>
    if segment < span.bytes.length then
      (.data ⟨span.bytes.take segment, span.backing⟩,
        some (.data ⟨span.bytes.drop segment, span.backing⟩))
    else (.data span, none)
  | e => (e, none)

/-! ## The connection and the host's state -/

/-- Server or client. -/
inductive Role
  | server | client
  deriving DecidableEq

/-- A configured listener (`Listen`). -/
structure Listen where
  address : Option Address
  port : UInt16
  backlog : UInt16

/-- The host's settings: `rows` slots (`ROWS`), the most octets a row
takes at a time (`stream_segment`), the listener, and what a row of each
role is set up with (`connection` and the `server` flag `Http1::new` takes). -/
structure Config (ε : Type) where
  rows : Nat
  segment : Nat
  listen : Option Listen
  setup : Role → Http1Machine.Setup ε

/-- The HTTP/1.1 machine a row of `role` is. -/
noncomputable abbrev connSpec {ε : Type} (cfg : Config ε) (role : Role) :
    Spec (Http1Machine.Conn ε) StreamEvent Http1Machine.Up Http1Machine.Cmd StreamCommand :=
  Http1Machine.spec (cfg.setup role)

/-- Whether a connection still speaks HTTP (`Http1::live`): neither closed
nor handed over. -/
def Live {ε : Type} (c : Http1Machine.Conn ε) : Prop := c.core.live = true

/-- Whether an event hands the connection over (`Event::HandedOff`). -/
def handedOff : Http1Machine.Up → Bool
  | .handedOff _ _ => true
  | _ => false

/-- What a row speaks. -/
inductive Phase
  | handed | http
  deriving DecidableEq

/-- Whether TCP still has a row's connection. -/
inductive Link
  | alive | gone
  deriving DecidableEq

/-- One connection. -/
structure Row (ε : Type) where
  pair : SocketPair
  role : Role
  conn : Http1Machine.Conn ε
  phase : Phase
  link : Link
  /-- The code of the last error notice. -/
  cause : UInt64

/-- What waits below: a stream event for a slot, or an event for the
application. -/
inductive Parked
  | row (slot : Nat) (e : StreamEvent)
  | up (e : Event)

/-- The listener's progress. -/
inductive Listening
  | none | asked | bound (b : Binding)

/-- The host. -/
structure State (ε : Type) where
  rows : List (Option (Row ε))
  listening : Listening
  opening : Option Socket
  order : Option TcpCommand
  abort : Option SocketPair
  parked : Option Parked
  held : Option Command
  told : Option Event
  upTurn : Nat
  downTurn : Nat
  now : U64
  trace : Trace HostUp Event Command TcpCommand

variable {ε : Type}

namespace State

variable (a : State ε)

/-- The row in slot `i`. -/
def row (i : Nat) : Option (Row ε) := (a.rows[i]?).join

/-- The slot of the row on `pair` (`rows.find`). -/
def find (pair : SocketPair) : Option Nat :=
  a.rows.findIdx? (fun s => match s with
    | some r => decide (r.pair = pair)
    | none => false)

/-- The first empty slot (`Table::insert`). -/
def vacant : Option Nat := a.rows.findIdx? Option.isNone

/-- Slots free for a new connection, less the one an active OPEN in
progress keeps (`free`). -/
def free : Nat :=
  a.rows.countP Option.isNone - (match a.opening with | some _ => 1 | none => 0)

/-- Slot `i` set to `s`. -/
def setRow (i : Nat) (s : Option (Row ε)) : State ε := { a with rows := a.rows.set i s }

/-- Whether what waits below is for slot `i`. -/
def parkedFor (i : Nat) : Prop := ∃ e, a.parked = some (.row i e)

/-- Whether the listener's endpoint is the local socket of `pair`. -/
def onListener (pair : SocketPair) : Prop :=
  ∃ b, a.listening = .bound b ∧ b.port = pair.localSocket.port ∧
    (b.address = none ∨ b.address = some pair.localSocket.address)

/-- Whether `pair` is the active OPEN in progress. -/
def opens (pair : SocketPair) : Prop := a.opening = some pair.remoteSocket

/-- The clock brought to `now`, never back. -/
def bump (now : U64) : State ε :=
  { a with now := if a.now ≤ now then now else a.now }

end State

/-! ## Moves -/

section Moves

variable (cfg : Config ε)

/-- A row with nothing left for either side, done: its HTTP closed, or,
handed over, its TCP connection gone (`finished`). -/
def Finished (cfg : Config ε) (r : Row ε) : Prop :=
  (match r.phase with
    | .http => ¬ Live r.conn
    | .handed => r.link = .gone) ∧
  ¬ (connSpec cfg r.role).up.holds r.conn ∧ ¬ (connSpec cfg r.role).down.holds r.conn

/-- After slot `i` moved: its row goes once it is finished and nothing
waits for it (`after`). -/
inductive After : State ε → Nat → State ε → Prop
  | keep {a i} (h : ¬ ((∃ r, a.row i = some r ∧ Finished cfg r) ∧ ¬ a.parkedFor i)) :
      After a i a
  | remove {a i r} (h : a.row i = some r) (f : Finished cfg r) (p : ¬ a.parkedFor i) :
      After a i (a.setRow i none)

/-- Slot `i` steps from below on `xs` (`below`). -/
inductive RowBelow : State ε → Nat → U64 → List StreamEvent → State ε → Prop
  | missing {a i now xs} (h : a.row i = none) : RowBelow a i now xs a
  | step {a i now xs r did c' a'} (h : a.row i = some r)
      (t : (connSpec cfg r.role).takeBelow r.conn now xs did c')
      (af : After cfg (a.setRow i (some { r with conn := c' })) i a') : RowBelow a i now xs a'

/-- The wake of slot `i`. -/
noncomputable def rowWake (cfg : Config ε) (a : State ε) (i : Nat) : Option U64 :=
  match a.row i with
  | some r => (connSpec cfg r.role).wake r.conn
  | none => none

/-- The earliest wake of any row (`rows_wake`). -/
noncomputable def rowsWake (cfg : Config ε) (a : State ε) : Option U64 :=
  (List.range a.rows.length).foldl (fun w i => earliest w (rowWake cfg a i)) none

/-- RFC 9112 9.5, RFC 9110 10.1.1: from slot `i` on, every row whose wake
has come does its own work (`service`). -/
inductive Service (now : U64) : Nat → State ε → Bool → State ε → Prop
  | done {i a} (h : a.rows.length ≤ i) : Service now i a false a
  | skip {i a did a'} (h : i < a.rows.length) (nd : ¬ Due (rowWake cfg a i) now)
      (more : Service now (i + 1) a did a') : Service now i a did a'
  | wake {i a a₁ did a'} (h : i < a.rows.length) (d : Due (rowWake cfg a i) now)
      (s : RowBelow cfg a i now [] a₁) (more : Service now (i + 1) a₁ did a') :
      Service now i a true a'

/-- Whether what waits below can move on (`movable`). -/
def Movable (cfg : Config ε) (a : State ε) : Prop :=
  match a.parked with
  | some (.row i _) =>
    match a.row i with
    | some r =>
      match r.phase with
      | .http => (connSpec cfg r.role).roomBelow r.conn
      | .handed => True
    | none => True
  | _ => False

/-- One move of what waits below (`deliver`): into its row, in parts, or
up for a handed-over row. -/
inductive Deliver : State ε → U64 → Bool → State ε → Prop
  | stay {a now} (h : ¬ Movable cfg a) : Deliver a now false a
  | gone {a now i e} (p : a.parked = some (.row i e)) (h : a.row i = none) :
      Deliver a now true { a with parked := none }
  | handed {a now i e r a'} (p : a.parked = some (.row i e)) (h : a.row i = some r)
      (ph : r.phase = .handed)
      (af : After cfg { a with parked := some (.up (.stream r.pair e)) } i a') :
      Deliver a now true a'
  | http {a now i e r a₁} (p : a.parked = some (.row i e)) (h : a.row i = some r)
      (ph : r.phase = .http) (room : (connSpec cfg r.role).roomBelow r.conn)
      (b : RowBelow cfg { a with parked := none } i now [(split cfg.segment e).1] a₁) :
      Deliver a now true { a₁ with parked := (split cfg.segment e).2.map (.row i) }

/-- What waits below, moved on while it can (`drain`). -/
inductive Drain : State ε → U64 → Bool → State ε → Prop
  | stop {a now} (d : Deliver cfg a now false a) : Drain a now false a
  | more {a a₁ now did a'} (d : Deliver cfg a now true a₁) (m : Drain a₁ now did a') :
      Drain a now true a'

/-- A new row for `pair` in the first empty slot (`make`). -/
inductive Make : State ε → SocketPair → Role → Option Nat → State ε → Prop
  | made {a pair role i a'} (v : a.vacant = some i)
      (af : After cfg (a.setRow i (some ⟨pair, role, Http1Machine.start (cfg.setup role),
        .http, .alive, 0⟩)) i a') :
      Make a pair role (some i) a'
  | full {a pair role} (v : a.vacant = none) : Make a pair role none a

/-- The answer to the active OPEN (`connected`). -/
inductive Connected : State ε → Except ConnectError SocketPair → State ε → Prop
  | unasked {a res} (h : a.opening = none) : Connected a res a
  | refused {a remote e} (h : a.opening = some remote) :
      Connected a (.error e)
        { a with opening := none, parked := some (.up (.connected remote (.error e))) }
  | known {a remote pair i} (h : a.opening = some remote) (f : a.find pair = some i) :
      Connected a (.ok pair)
        { a with opening := none, parked := some (.up (.connected remote (.ok pair))) }
  | made {a remote pair j a'} (h : a.opening = some remote) (f : a.find pair = none)
      (m : Make cfg { a with opening := none } pair .client (some j) a') :
      Connected a (.ok pair) { a' with parked := some (.up (.connected remote (.ok pair))) }
  | full {a remote pair} (h : a.opening = some remote) (f : a.find pair = none)
      (v : ({ a with opening := none } : State ε).vacant = none) :
      Connected a (.ok pair)
        { a with opening := none, abort := some pair,
                 parked := some (.up (.connected remote (.error (.bind .noRoom)))) }

/-- The answer to a command this host gave (`answer`). -/
inductive TakeAnswer : State ε → Answer → State ε → Prop
  | bound {a address port b} :
      TakeAnswer a (.bound address port (.ok b))
        { a with listening := .bound b, parked := some (.up (.listening (.ok b))) }
  | unbound {a address port e} :
      TakeAnswer a (.bound address port (.error e))
        { a with listening := .none, parked := some (.up (.listening (.error e))) }
  | connected {a res a'} (c : Connected cfg a res a') : TakeAnswer a (.connected res) a'
  | taken {a pair} : TakeAnswer a (.called pair .taken) a
  | goneRow {a pair i r} (f : a.find pair = some i) (h : a.row i = some r) :
      TakeAnswer a (.called pair .nonexistent)
        { a.setRow i (some { r with link := .gone }) with
          parked := some (.row i (.failed ⟨failureCode .nonexistent⟩)) }
  | goneNone {a pair} (f : a.find pair = none) : TakeAnswer a (.called pair .nonexistent) a
  | notACall {a pair} : TakeAnswer a (.called pair .notACall) a
  | busyRow {a pair i} (f : a.find pair = some i) :
      TakeAnswer a (.called pair .busy)
        { a with parked := some (.row i (.failed ⟨failureCode .resources⟩)) }
  | busyNone {a pair} (f : a.find pair = none) : TakeAnswer a (.called pair .busy) a
  | source {a} : TakeAnswer a .source a
  | maxSizes {a} : TakeAnswer a .maxSizes a
  | advised {a} : TakeAnswer a .advised a

/-- A notice for a pair with no row (`unknown`): an establishment makes the
client's row of the active OPEN, else a server's on the listener, aborted
when no row is free; anything else is dropped. -/
inductive Unknown : State ε → SocketPair → TcpSpec.Effect → State ε → Prop
  | ignored {a pair e} (h : e ≠ .established) : Unknown a pair e a
  | client {a pair j a'} (o : a.opens pair) (m : Make cfg a pair .client (some j) a') :
      Unknown a pair .established a'
  | clientFull {a pair} (o : a.opens pair) (v : a.vacant = none) :
      Unknown a pair .established { a with abort := some pair }
  | stranger {a pair} (nc : ¬ a.opens pair) (nl : ¬ a.onListener pair) :
      Unknown a pair .established a
  | noRoom {a pair} (nc : ¬ a.opens pair) (l : a.onListener pair) (z : a.free = 0) :
      Unknown a pair .established { a with abort := some pair }
  | accepted {a pair j a'} (nc : ¬ a.opens pair) (l : a.onListener pair) (z : a.free ≠ 0)
      (m : Make cfg a pair .server (some j) a') :
      Unknown a pair .established { a' with parked := some (.up (.accepted pair)) }
  | acceptFull {a pair} (nc : ¬ a.opens pair) (l : a.onListener pair) (z : a.free ≠ 0)
      (v : a.vacant = none) :
      Unknown a pair .established { a with abort := some pair }

/-- What a notice changes in its row: an error is the cause a later reset
carries; a reset or the close means TCP has the connection no more. -/
def noted (r : Row ε) : TcpSpec.Effect → Row ε
  | .error err => { r with cause := failureCode err }
  | .reset => { r with link := .gone }
  | .closed => { r with link := .gone }
  | _ => r

/-- The stream event a noted notice parks for slot `i`. -/
def parkFor (a : State ε) (i : Nat) (r : Row ε) (e : TcpSpec.Effect) : State ε :=
  let a₁ := a.setRow i (some (noted r e))
  match eventOf e (noted r e).cause with
  | some ev => { a₁ with parked := some (.row i ev) }
  | none => a₁

/-- A notice of the connection on `pair` (`notice`). -/
inductive Notice : State ε → SocketPair → TcpSpec.Effect → State ε → Prop
  | unknown {a pair e a'} (f : a.find pair = none) (u : Unknown cfg a pair e a') :
      Notice a pair e a'
  | row {a pair e i r} (f : a.find pair = some i) (h : a.row i = some r) :
      Notice a pair e (parkFor a i r e)

/-- One item from below (`take`). -/
inductive Take : State ε → HostUp → State ε → Prop
  | answer {a x a'} (t : TakeAnswer cfg a x a') : Take a (.answer x) a'
  | notice {a pair e a'} (n : Notice cfg a pair e a') : Take a (.notice pair e) a'

/-- An active OPEN (`connect`). -/
inductive Connect : State ε → Socket → State ε → Prop
  | held {a remote} (h : a.opening ≠ none ∨ a.order ≠ none) :
      Connect a remote { a with held := some (.connect remote) }
  | full {a remote} (o : a.opening = none) (r : a.order = none) (z : a.free = 0) :
      Connect a remote
        { a with told := some (.connected remote (.error (.bind .noRoom))) }
  | asked {a remote} (o : a.opening = none) (r : a.order = none) (z : a.free ≠ 0) :
      Connect a remote { a with opening := some remote, order := some (.connect remote) }

/-- One command from the application (`command`). -/
inductive Exec : State ε → U64 → Command → State ε → Prop
  | connect {a now remote a'} (c : Connect a remote a') : Exec a now (.connect remote) a'
  | httpUnknown {a now pair c} (f : a.find pair = none) :
      Exec a now (.http pair c) { a with told := some (.unknown pair) }
  | httpHeld {a now pair c i r} (f : a.find pair = some i) (h : a.row i = some r)
      (full : ¬ (connSpec cfg r.role).roomAbove r.conn) :
      Exec a now (.http pair c) { a with held := some (.http pair c) }
  | http {a now pair c i r did c' a'} (f : a.find pair = some i) (h : a.row i = some r)
      (room : (connSpec cfg r.role).roomAbove r.conn)
      (t : (connSpec cfg r.role).takeAbove r.conn now [c] did c')
      (af : After cfg (a.setRow i (some { r with conn := c' })) i a') :
      Exec a now (.http pair c) a'
  | streamUnknown {a now pair c} (f : a.find pair = none) :
      Exec a now (.stream pair c) { a with told := some (.unknown pair) }
  | streamHttp {a now pair c i r} (f : a.find pair = some i) (h : a.row i = some r)
      (ph : r.phase = .http) :
      Exec a now (.stream pair c) { a with told := some (.notHandedOver pair) }
  | streamHeld {a now pair c i r} (f : a.find pair = some i) (h : a.row i = some r)
      (ph : r.phase = .handed) (o : a.order ≠ none) :
      Exec a now (.stream pair c) { a with held := some (.stream pair c) }
  | stream {a now pair c i r} (f : a.find pair = some i) (h : a.row i = some r)
      (ph : r.phase = .handed) (o : a.order = none) :
      Exec a now (.stream pair c) { a with order := some (.call pair (callOf c)) }

/-- The held command offered again (`retry`); whether it was carried out. -/
inductive Retry : State ε → U64 → Bool → State ε → Prop
  | none {a now} (h : a.held = none) : Retry a now false a
  | some {a now c a'} (h : a.held = some c) (e : Exec cfg { a with held := none } now c a') :
      Retry a now a'.held.isNone a'

/-- The host brought to `now` (`advance`): rows whose wake has come, then
what waits below, then the held command. -/
inductive Advance : State ε → U64 → Bool → State ε → Prop
  | mk {a now d₁ d₂ d₃ a₁ a₂ a'}
      (s : Service cfg (a.bump now).now 0 (a.bump now) d₁ a₁)
      (d : Drain cfg a₁ (a.bump now).now d₂ a₂)
      (r : Retry cfg a₂ (a.bump now).now d₃ a') :
      Advance a now (d₁ || d₂ || d₃) a'

/-- Room below: nothing waits below (`Room<Up<HostUp>>`). -/
def RoomBelow (a : State ε) : Prop := a.parked = none ∧ a.abort = none

/-- Room above: no command is held and no answer waits (`room_above`). -/
def RoomAbove (a : State ε) : Prop := a.held = none ∧ a.told = none

/-- Items from below after the advance: each taken with room, recorded,
and what it parked moved on. -/
inductive TakesBelow (now : U64) : State ε → List HostUp → State ε → Prop
  | nil {a} : TakesBelow now a [] a
  | cons {a a₁ a₂ a' x xs d} (room : RoomBelow a)
      (t : Take cfg { a with trace := { a.trace with below := a.trace.below ++ [x] } } x a₁)
      (dr : Drain cfg a₁ now d a₂) (more : TakesBelow now a₂ xs a') :
      TakesBelow now a (x :: xs) a'

/-- Commands from above after the advance, each taken with room. -/
inductive TakesAbove (now : U64) : State ε → List Command → State ε → Prop
  | nil {a} : TakesAbove now a [] a
  | cons {a a₁ a' w ws} (room : RoomAbove a)
      (e : Exec cfg { a with trace := { a.trace with above := a.trace.above ++ [w] } } now w a₁)
      (more : TakesAbove now a₁ ws a') :
      TakesAbove now a (w :: ws) a'

/-- Whether the held command would be carried out now (`held_movable`). -/
def HeldMovable (cfg : Config ε) (a : State ε) : Prop :=
  match a.held with
  | some (.connect _) => a.opening = none ∧ a.order = none
  | some (.http pair _) =>
    match a.find pair with
    | some i => ∃ r, a.row i = some r ∧ (connSpec cfg r.role).roomAbove r.conn
    | none => True
  | some (.stream pair _) =>
    match a.find pair with
    | some i => (∃ r, a.row i = some r ∧ r.phase = .http) ∨ a.order = none
    | none => True
  | none => False

/-- The host's wake: at once when what waits can move on, else the earliest
row's. -/
noncomputable def wake (cfg : Config ε) (a : State ε) : Option U64 :=
  if Movable cfg a ∨ HeldMovable cfg a then some a.now else rowsWake cfg a

/-! ## Outlets -/

/-- The slots' measure: each row's connection under `m`. -/
def slotMeasure {K : Type} (m : Http1Machine.Conn ε → K) (a : State ε) : List (Option K) :=
  a.rows.map (fun s => s.map (fun r => m r.conn))

/-- `j` is the first slot, in turn from `turn` over `n` slots, where `p`
holds (the Rust's round robin). -/
def FirstFrom (n turn : Nat) (p : Nat → Prop) (j : Nat) : Prop :=
  let start := if turn < n then turn else 0
  ∃ m, m < n ∧ j = (start + m) % n ∧ p j ∧ ∀ m' < m, ¬ p ((start + m') % n)

/-- A pull upward (`Source<Up<Event>>::next`): what waits below for the
application, then an answer, then the rows' events in turn. A pulled
hand-over makes its row carry the stream's own events from then on. -/
inductive GiveUp : State ε → Option Event → State ε → Prop
  | parked {a e} (h : a.parked = some (.up e)) :
      GiveUp a (some e) { a with parked := none,
                                 trace := { a.trace with up := a.trace.up ++ [e] } }
  | told {a e} (np : ∀ e', a.parked ≠ some (.up e')) (h : a.told = some e) :
      GiveUp a (some e) { a with told := none,
                                 trace := { a.trace with up := a.trace.up ++ [e] } }
  | row {a j r e c' a'} (np : ∀ e', a.parked ≠ some (.up e')) (nt : a.told = none)
      (first : FirstFrom a.rows.length a.upTurn
        (fun i => ∃ r, a.row i = some r ∧ (connSpec cfg r.role).up.holds r.conn) j)
      (h : a.row j = some r) (g : (connSpec cfg r.role).up.give r.conn (some e) c')
      (af : After cfg (a.setRow j (some { r with
          conn := c',
          phase := if handedOff e then .handed else r.phase })) j a') :
      GiveUp a (some (.http r.pair e))
        { a' with upTurn := j + 1,
                  trace := { a.trace with up := a.trace.up ++ [.http r.pair e] } }
  | none {a} (np : ∀ e', a.parked ≠ some (.up e')) (nt : a.told = none)
      (nr : ∀ i r, a.row i = some r → ¬ (connSpec cfg r.role).up.holds r.conn) : GiveUp a none a

/-- A pull downward (`Source<Down<TcpCommand>>::next`): the abort, then the
host's own command, then the rows' stream commands as calls, in turn. -/
inductive GiveDown : State ε → Option TcpCommand → State ε → Prop
  | abort {a pair} (h : a.abort = some pair) :
      GiveDown a (some (.call pair .abort))
        { a with abort := none,
                 trace := { a.trace with down := a.trace.down ++ [.call pair .abort] } }
  | order {a x} (na : a.abort = none) (h : a.order = some x) :
      GiveDown a (some x) { a with order := none,
                                   trace := { a.trace with down := a.trace.down ++ [x] } }
  | row {a j r c c' a'} (na : a.abort = none) (no : a.order = none)
      (first : FirstFrom a.rows.length a.downTurn
        (fun i => ∃ r, a.row i = some r ∧ (connSpec cfg r.role).down.holds r.conn) j)
      (h : a.row j = some r) (g : (connSpec cfg r.role).down.give r.conn (some c) c')
      (af : After cfg (a.setRow j (some { r with conn := c' })) j a') :
      GiveDown a (some (.call r.pair (callOf c)))
        { a' with downTurn := j + 1,
                  trace := { a.trace with down := a.trace.down ++ [.call r.pair (callOf c)] } }
  | none {a} (na : a.abort = none) (no : a.order = none)
      (nr : ∀ i r, a.row i = some r → ¬ (connSpec cfg r.role).down.holds r.conn) : GiveDown a none a

end Moves

/-! ## The trace conditions, per connection -/

/-- `xs` cut before each item where `start` holds: the runs of one
connection after another. -/
def runs {α : Type} (start : α → Bool) : List α → List (List α)
  | [] => []
  | x :: xs =>
    match runs start xs with
    | [] => [[x]]
    | r :: rs => if start x then [x] :: r :: rs else (x :: r) :: rs

/-- The byte stream a pair's notices make, from cause zero, error codes
carried to the next reset. -/
def streamOf (pair : SocketPair) : UInt64 → List HostUp → List StreamEvent
  | _, [] => []
  | cause, .notice p e :: xs =>
    if p = pair then
      match e with
      | .error err => streamOf pair (failureCode err) xs
      | _ => (eventOf e cause).toList ++ streamOf pair cause xs
    else streamOf pair cause xs
  | cause, .answer _ :: xs => streamOf pair cause xs

/-- A pair's notices, cut at each establishment. -/
def connectionsBelow (pair : SocketPair) (xs : List HostUp) : List (List HostUp) :=
  runs (fun x => match x with | .notice _ .established => true | _ => false)
    (xs.filter (fun x => match x with | .notice p _ => decide (p = pair) | .answer _ => false))

/-- The HTTP commands taken for `pair`. -/
def commandsFor (pair : SocketPair) (ws : List Command) : List Http1Machine.Cmd :=
  ws.filterMap (fun w => match w with
    | .http p c => if p = pair then some c else none
    | _ => none)

/-- The calls given down on `pair`. -/
def callsFor (pair : SocketPair) (ds : List TcpCommand) : List TcpSpec.Command :=
  ds.filterMap (fun d => match d with
    | .call p c => if p = pair then some c else none
    | _ => none)

/-! ## What a pull lowers

A pull gives one of the host's own items (lowering their count) or one
item of one row (lowering that row's measure, or emptying its slot when
the row is finished), so the pair of the two lowers lexicographically. -/

/-- The host's own items waiting to go up. -/
def hostUp (a : State ε) : Nat :=
  (match a.parked with | some (.up _) => 1 | _ => 0) +
    (match a.told with | some _ => 1 | none => 0)

/-- The host's own items waiting to go down. -/
def hostDown (a : State ε) : Nat :=
  (match a.abort with | some _ => 1 | none => 0) +
    (match a.order with | some _ => 1 | none => 0)

section Lower

/-- What a row's upward outlet lowers: its queued events
(`Http1Machine.upOut`, the same for both roles). -/
def upMeasure (c : Http1Machine.Conn ε) : Nat := c.ups.length

/-- What a row's downward outlet lowers: its queued writes
(`Http1Machine.downOut`). -/
def downMeasure (c : Http1Machine.Conn ε) : Nat := Http1Machine.downSize c.downs

variable (cfg : Config ε)

theorem after_cases {b a' : State ε} {j : Nat} (h : After cfg b j a') :
    a' = b ∨ a' = b.setRow j none := by
  cases h with
  | keep => exact Or.inl rfl
  | remove => exact Or.inr rfl

theorem row_get {a : State ε} {j : Nat} {r : Row ε} (h : a.row j = some r) :
    ∃ hj : j < a.rows.length, a.rows[j] = some r := by
  unfold State.row at h
  cases e : a.rows[j]? with
  | none => simp [e] at h
  | some s =>
    simp only [e, Option.join_some] at h
    subst h
    exact List.getElem?_eq_some_iff.mp e

/-- Setting the slot of row `r` to `v`, below it under `m`, lowers
the slots' measure. -/
theorem slots_lower {K : Type} (rk : Rank K) (m : Http1Machine.Conn ε → K) {a : State ε}
    {j : Nat} {r : Row ε}
    (h : a.row j = some r) (v : Option (Row ε))
    (lt : optLt rk (v.map (fun r => m r.conn)) (some (m r.conn))) :
    slotsLt rk (slotMeasure m (a.setRow j v)) (slotMeasure m a) := by
  obtain ⟨hj, hr⟩ := row_get h
  unfold slotMeasure State.setRow
  rw [List.map_set]
  exact slotsLt_set _ j _ (by simpa using hj) (by simpa [hr] using lt)


theorem up_lower {a a' : State ε} {x : Event} (g : GiveUp cfg a (some x) a') :
    (Rank.lex natRank (slotsRank natRank)).lt
      (hostUp a', slotMeasure upMeasure a') (hostUp a, slotMeasure upMeasure a) := by
  cases g with
  | parked h =>
    apply Prod.Lex.left
    simp [hostUp, h, natRank]
  | told np h =>
    apply Prod.Lex.left
    simp [hostUp, h, natRank]
  | row np nt first h g af =>
    rcases after_cases cfg af with e | e <;> subst e
    · apply Prod.Lex.right
      exact slots_lower natRank upMeasure h _ ((connSpec cfg _).up.some_lt g)
    · apply Prod.Lex.right
      have lower := slots_lower natRank upMeasure h none trivial
      simpa [slotMeasure, State.setRow, List.set_set, slotsRank] using lower

theorem down_lower {a a' : State ε} {x : TcpCommand} (g : GiveDown cfg a (some x) a') :
    (Rank.lex natRank (slotsRank natRank)).lt
      (hostDown a', slotMeasure downMeasure a') (hostDown a, slotMeasure downMeasure a) := by
  cases g with
  | abort h =>
    apply Prod.Lex.left
    simp [hostDown, h, natRank]
  | order na h =>
    apply Prod.Lex.left
    simp [hostDown, h, na, natRank]
  | row na no first h g af =>
    rcases after_cases cfg af with e | e <;> subst e
    · apply Prod.Lex.right
      exact slots_lower natRank downMeasure h _ ((connSpec cfg _).down.some_lt g)
    · apply Prod.Lex.right
      have lower := slots_lower natRank downMeasure h none trivial
      simpa [slotMeasure, State.setRow, List.set_set, slotsRank] using lower

end Lower

/-! ## The spec -/

/-- The host's initial state: empty slots, the listener asked for. -/
def initial (cfg : Config ε) : State ε where
  rows := List.replicate cfg.rows none
  listening := match cfg.listen with | some _ => .asked | none => .none
  opening := none
  order := match cfg.listen with
    | some l => some (.bind l.address l.port l.backlog)
    | none => none
  abort := none
  parked := none
  held := none
  told := none
  upTurn := 0
  downTurn := 0
  now := 0#u64
  trace := ⟨[], [], [], []⟩

/-- What the host promises of an event it gives the application: an HTTP
event is one the HTTP/1.1 machine promises (`Http1Machine.Up.Promised`) for
a row of some role. The host's own events promise nothing more. -/
def Promised (cfg : Config ε) : Event → Prop
  | .http _ e => ∃ role, Http1Machine.Up.Promised (cfg.setup role) e
  | _ => True

/-- A call the host gives the TCP host is one a byte-stream command stands
for (`callOf`), as RFC 9293 section 3.9.1 names them: SEND, CLOSE or ABORT.
Binding and the active OPEN are the host's own. -/
def FromStream : TcpCommand → Prop
  | .call _ c => ∃ s, c = callOf s
  | _ => True

/-- What every reachable state keeps: its slots, each row a reachable state
of its role's HTTP/1.1 machine, and what waits to go up or down is what the
host may give. -/
structure Kept (cfg : Config ε) (a : State ε) : Prop where
  rows : a.rows.length = cfg.rows
  conns : ∀ r, some r ∈ a.rows → (connSpec cfg r.role).Inv r.conn
  parked : ∀ e, a.parked = some (.up e) → Promised cfg e
  told : ∀ e, a.told = some e → Promised cfg e
  order : ∀ x, a.order = some x → FromStream x

/-- The host's invariant: `Kept`, and what it gave is what it may give. -/
abbrev HostInv (cfg : Config ε) (a : State ε) : Prop :=
  Kept cfg a ∧ (∀ u ∈ a.trace.up, Promised cfg u) ∧ ∀ d ∈ a.trace.down, FromStream d

/-- The HTTP/1.1 host with settings `cfg`. -/
noncomputable def spec (cfg : Config ε) :
    Spec (State ε) HostUp Event Command TcpCommand where
  init a := a = initial cfg
  Inv := HostInv cfg
  takeBelow a now xs did a' := ∃ d a₁, Advance cfg a now d a₁ ∧
    TakesBelow cfg (a.bump now).now a₁ xs a' ∧ did = (d || !xs.isEmpty)
  takeAbove a now ws did a' := ∃ d a₁, Advance cfg a now d a₁ ∧
    TakesAbove cfg (a.bump now).now a₁ ws a' ∧ did = (d || !ws.isEmpty)
  roomBelow := RoomBelow
  roomAbove := RoomAbove
  wake := wake cfg
  spent _ := False
  up :=
    { K := Nat × List (Option Nat)
      rank := Rank.lex natRank (slotsRank natRank)
      measure a := (hostUp a, slotMeasure upMeasure a)
      give := GiveUp cfg
      holds a := (∃ e, a.parked = some (.up e)) ∨ a.told ≠ none ∨
        ∃ i r, a.row i = some r ∧ (connSpec cfg r.role).up.holds r.conn
      some_lt := fun g => up_lower cfg g
      some_holds := by
        intro a a' x h
        cases h with
        | parked h => exact Or.inl ⟨_, h⟩
        | told _ h => exact Or.inr (Or.inl (by simp [h]))
        | row _ _ first =>
          obtain ⟨_, _, _, ⟨r, hr, holds⟩, _⟩ := first
          exact Or.inr (Or.inr ⟨_, r, hr, holds⟩)
      none_same := by
        intro a a' h
        cases h with
        | none np nt nr =>
          refine ⟨?_, rfl⟩
          rintro (⟨e, he⟩ | ht | ⟨i, r, hr, holds⟩)
          · exact np e he
          · exact ht nt
          · exact nr i r hr holds }
  down :=
    { K := Nat × List (Option Nat)
      rank := Rank.lex natRank (slotsRank natRank)
      measure a := (hostDown a, slotMeasure downMeasure a)
      give := GiveDown cfg
      holds a := a.abort ≠ none ∨ a.order ≠ none ∨
        ∃ i r, a.row i = some r ∧ (connSpec cfg r.role).down.holds r.conn
      some_lt := fun g => down_lower cfg g
      some_holds := by
        intro a a' x h
        cases h with
        | abort h => exact Or.inl (by simp [h])
        | order _ h => exact Or.inr (Or.inl (by simp [h]))
        | row _ _ first =>
          obtain ⟨_, _, _, ⟨r, hr, holds⟩, _⟩ := first
          exact Or.inr (Or.inr ⟨_, r, hr, holds⟩)
      none_same := by
        intro a a' h
        cases h with
        | none na no nr =>
          refine ⟨?_, rfl⟩
          rintro (ha | ho | ⟨i, r, hr, holds⟩)
          · exact ha na
          · exact ho no
          · exact nr i r hr holds }
  trace a := a.trace
  AssumesBelow xs := ∀ pair, ∀ run ∈ connectionsBelow pair xs,
    ∀ role, (connSpec cfg role).AssumesBelow (streamOf pair 0 run)
  AssumesAbove ws := ∀ pair, ∃ runs : List (List Http1Machine.Cmd),
    commandsFor pair ws = runs.flatten ∧ ∀ run ∈ runs, ∀ role, (connSpec cfg role).AssumesAbove run
  GuaranteesUp us := ∀ u ∈ us, Promised cfg u
  GuaranteesDown ds := ∀ pair, ∃ runs : List (List StreamCommand),
    callsFor pair ds = (runs.map (fun run => run.map callOf)).flatten

end Http1HostSpec
