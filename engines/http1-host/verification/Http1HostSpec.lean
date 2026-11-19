import Machine
import TcpEngineSpec.Shell
import ByteStream.Service
import Http1HostSpec.Slots

/-! # The HTTP/1.1 host as a two-way machine

HTTP/1.1 above one TCP host (`engines/http1-host/src/lib.rs`), as core's
two-way machine (`Machines.Spec`), over spec-level items. The host holds
one HTTP/1 connection for each TCP connection that carries HTTP, in a
table of slots, as the Rust holds an `Http1` in each row of core's `Table`.

The connection is given by its own machine spec (`Conn`): this file says
only what the host does around it. Each connection's moves are its spec's
moves; the host routes, converts and schedules.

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

The four trace conditions are per connection. A pair names one connection
at a time but may name another later, so the history of a pair is split
into the connections it named: below at each establishment, up at each
`accepted` or `connected`; above and down, the guarantees say the pair's
history is a run of the connection's, one after another. -/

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

/-- Whether the TCP host took a call (`host::Answer::Called`). -/
inductive Called
  | taken | nonexistent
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

/-- What the application asks (`Command`). `HC` is the connection's
command. -/
inductive Command (HC : Type)
  | connect (remote : Socket)
  | http (pair : SocketPair) (c : HC)
  | stream (pair : SocketPair) (c : StreamCommand)

/-- What the application is told (`Event`). `HE` is the connection's
event. -/
inductive Event (HE : Type)
  | listening (result : Except BindError Binding)
  | connected (remote : Socket) (result : Except ConnectError SocketPair)
  | accepted (pair : SocketPair)
  | http (pair : SocketPair) (e : HE)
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

/-- An HTTP/1 connection as the host uses it: its machine spec for each
role (the HTTP/1 machine's setup names the role), the states it starts in,
whether it still speaks HTTP (`Http1::live`), and which of its events hands
it over (`Event::HandedOff`). A row's outlets are ranked alike for both
roles, so the host's outlets can rank a table of rows of either role. -/
structure Conn (C HE HC : Type) where
  spec : Role → Spec C StreamEvent HE HC StreamCommand
  start : Role → C → Prop
  start_init : ∀ {role c}, start role c → (spec role).init c
  live : C → Prop
  handedOff : HE → Bool
  upK : Type
  upRank : Rank upK
  upMeasure : C → upK
  up_lt : ∀ {role c c' x}, (spec role).up.give c (some x) c' →
    upRank.lt (upMeasure c') (upMeasure c)
  downK : Type
  downRank : Rank downK
  downMeasure : C → downK
  down_lt : ∀ {role c c' x}, (spec role).down.give c (some x) c' →
    downRank.lt (downMeasure c') (downMeasure c)

/-- A configured listener (`Listen`). -/
structure Listen where
  address : Option Address
  port : UInt16
  backlog : UInt16

/-- The host's settings: `rows` slots (`ROWS`), the most octets a row
takes at a time (`stream_segment`) and the listener. -/
structure Config where
  rows : Nat
  segment : Nat
  listen : Option Listen

/-- What a row speaks. -/
inductive Phase
  | handed | http
  deriving DecidableEq

/-- Whether TCP still has a row's connection. -/
inductive Link
  | alive | gone
  deriving DecidableEq

/-- One connection. -/
structure Row (C : Type) where
  pair : SocketPair
  role : Role
  conn : C
  phase : Phase
  link : Link
  /-- The code of the last error notice. -/
  cause : UInt64

/-- What waits below: a stream event for a slot, or an event for the
application. -/
inductive Parked (HE : Type)
  | row (slot : Nat) (e : StreamEvent)
  | up (e : Event HE)

/-- The listener's progress. -/
inductive Listening
  | none | asked | bound (b : Binding)

/-- The host. -/
structure State (C HE HC : Type) where
  rows : List (Option (Row C))
  listening : Listening
  opening : Option Socket
  order : Option TcpCommand
  abort : Option SocketPair
  parked : Option (Parked HE)
  held : Option (Command HC)
  told : Option (Event HE)
  upTurn : Nat
  downTurn : Nat
  now : U64
  trace : Trace HostUp (Event HE) (Command HC) TcpCommand

variable {C HE HC : Type}

namespace State

variable (a : State C HE HC)

/-- The row in slot `i`. -/
def row (i : Nat) : Option (Row C) := (a.rows[i]?).join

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
def setRow (i : Nat) (s : Option (Row C)) : State C HE HC := { a with rows := a.rows.set i s }

/-- Whether what waits below is for slot `i`. -/
def parkedFor (i : Nat) : Prop := ∃ e, a.parked = some (.row i e)

/-- Whether the listener's endpoint is the local socket of `pair`. -/
def onListener (pair : SocketPair) : Prop :=
  ∃ b, a.listening = .bound b ∧ b.port = pair.localSocket.port ∧
    (b.address = none ∨ b.address = some pair.localSocket.address)

/-- Whether `pair` is the active OPEN in progress. -/
def opens (pair : SocketPair) : Prop := a.opening = some pair.remoteSocket

/-- The clock brought to `now`, never back. -/
def bump (now : U64) : State C HE HC :=
  { a with now := if a.now ≤ now then now else a.now }

end State

/-! ## Moves -/

section Moves

variable (k : Conn C HE HC) (cfg : Config)

/-- A row with nothing left for either side, done: its HTTP closed, or,
handed over, its TCP connection gone (`finished`). -/
def Finished (k : Conn C HE HC) (r : Row C) : Prop :=
  (match r.phase with
    | .http => ¬ k.live r.conn
    | .handed => r.link = .gone) ∧
  ¬ (k.spec r.role).up.holds r.conn ∧ ¬ (k.spec r.role).down.holds r.conn

/-- After slot `i` moved: its row goes once it is finished and nothing
waits for it (`after`). -/
inductive After : State C HE HC → Nat → State C HE HC → Prop
  | keep {a i} (h : ¬ ((∃ r, a.row i = some r ∧ Finished k r) ∧ ¬ a.parkedFor i)) :
      After a i a
  | remove {a i r} (h : a.row i = some r) (f : Finished k r) (p : ¬ a.parkedFor i) :
      After a i (a.setRow i none)

/-- Slot `i` steps from below on `xs` (`below`). -/
inductive RowBelow : State C HE HC → Nat → U64 → List StreamEvent → State C HE HC → Prop
  | missing {a i now xs} (h : a.row i = none) : RowBelow a i now xs a
  | step {a i now xs r did c' a'} (h : a.row i = some r)
      (t : (k.spec r.role).takeBelow r.conn now xs did c')
      (af : After k (a.setRow i (some { r with conn := c' })) i a') : RowBelow a i now xs a'

/-- The wake of slot `i`. -/
def rowWake (k : Conn C HE HC) (a : State C HE HC) (i : Nat) : Option U64 :=
  match a.row i with
  | some r => (k.spec r.role).wake r.conn
  | none => none

/-- The earliest wake of any row (`rows_wake`). -/
def rowsWake (k : Conn C HE HC) (a : State C HE HC) : Option U64 :=
  (List.range a.rows.length).foldl (fun w i => earliest w (rowWake k a i)) none

/-- RFC 9112 9.5, RFC 9110 10.1.1: from slot `i` on, every row whose wake
has come does its own work (`service`). -/
inductive Service (now : U64) : Nat → State C HE HC → Bool → State C HE HC → Prop
  | done {i a} (h : a.rows.length ≤ i) : Service now i a false a
  | skip {i a did a'} (h : i < a.rows.length) (nd : ¬ Due (rowWake k a i) now)
      (more : Service now (i + 1) a did a') : Service now i a did a'
  | wake {i a a₁ did a'} (h : i < a.rows.length) (d : Due (rowWake k a i) now)
      (s : RowBelow k a i now [] a₁) (more : Service now (i + 1) a₁ did a') :
      Service now i a true a'

/-- Whether what waits below can move on (`movable`). -/
def Movable (k : Conn C HE HC) (a : State C HE HC) : Prop :=
  match a.parked with
  | some (.row i _) =>
    match a.row i with
    | some r =>
      match r.phase with
      | .http => (k.spec r.role).roomBelow r.conn
      | .handed => True
    | none => True
  | _ => False

/-- One move of what waits below (`deliver`): into its row, in parts, or
up for a handed-over row. -/
inductive Deliver : State C HE HC → U64 → Bool → State C HE HC → Prop
  | stay {a now} (h : ¬ Movable k a) : Deliver a now false a
  | gone {a now i e} (p : a.parked = some (.row i e)) (h : a.row i = none) :
      Deliver a now true { a with parked := none }
  | handed {a now i e r a'} (p : a.parked = some (.row i e)) (h : a.row i = some r)
      (ph : r.phase = .handed)
      (af : After k { a with parked := some (.up (.stream r.pair e)) } i a') :
      Deliver a now true a'
  | http {a now i e r a₁} (p : a.parked = some (.row i e)) (h : a.row i = some r)
      (ph : r.phase = .http) (room : (k.spec r.role).roomBelow r.conn)
      (b : RowBelow k { a with parked := none } i now [(split cfg.segment e).1] a₁) :
      Deliver a now true { a₁ with parked := (split cfg.segment e).2.map (.row i) }

/-- What waits below, moved on while it can (`drain`). -/
inductive Drain : State C HE HC → U64 → Bool → State C HE HC → Prop
  | stop {a now} (d : Deliver k cfg a now false a) : Drain a now false a
  | more {a a₁ now did a'} (d : Deliver k cfg a now true a₁) (m : Drain a₁ now did a') :
      Drain a now true a'

/-- A new row for `pair` in the first empty slot (`make`). -/
inductive Make : State C HE HC → SocketPair → Role → Option Nat → State C HE HC → Prop
  | made {a pair role i c a'} (v : a.vacant = some i) (s : k.start role c)
      (af : After k (a.setRow i (some ⟨pair, role, c, .http, .alive, 0⟩)) i a') :
      Make a pair role (some i) a'
  | full {a pair role} (v : a.vacant = none) : Make a pair role none a

/-- The answer to the active OPEN (`connected`). -/
inductive Connected : State C HE HC → Except ConnectError SocketPair → State C HE HC → Prop
  | unasked {a res} (h : a.opening = none) : Connected a res a
  | refused {a remote e} (h : a.opening = some remote) :
      Connected a (.error e)
        { a with opening := none, parked := some (.up (.connected remote (.error e))) }
  | known {a remote pair i} (h : a.opening = some remote) (f : a.find pair = some i) :
      Connected a (.ok pair)
        { a with opening := none, parked := some (.up (.connected remote (.ok pair))) }
  | made {a remote pair j a'} (h : a.opening = some remote) (f : a.find pair = none)
      (m : Make k { a with opening := none } pair .client (some j) a') :
      Connected a (.ok pair) { a' with parked := some (.up (.connected remote (.ok pair))) }
  | full {a remote pair} (h : a.opening = some remote) (f : a.find pair = none)
      (v : ({ a with opening := none } : State C HE HC).vacant = none) :
      Connected a (.ok pair)
        { a with opening := none, abort := some pair,
                 parked := some (.up (.connected remote (.error (.bind .noRoom)))) }

/-- The answer to a command this host gave (`answer`). -/
inductive TakeAnswer : State C HE HC → Answer → State C HE HC → Prop
  | bound {a address port b} :
      TakeAnswer a (.bound address port (.ok b))
        { a with listening := .bound b, parked := some (.up (.listening (.ok b))) }
  | unbound {a address port e} :
      TakeAnswer a (.bound address port (.error e))
        { a with listening := .none, parked := some (.up (.listening (.error e))) }
  | connected {a res a'} (c : Connected k a res a') : TakeAnswer a (.connected res) a'
  | taken {a pair} : TakeAnswer a (.called pair .taken) a
  | goneRow {a pair i r} (f : a.find pair = some i) (h : a.row i = some r) :
      TakeAnswer a (.called pair .nonexistent)
        { a.setRow i (some { r with link := .gone }) with
          parked := some (.row i (.failed ⟨failureCode .nonexistent⟩)) }
  | goneNone {a pair} (f : a.find pair = none) : TakeAnswer a (.called pair .nonexistent) a
  | source {a} : TakeAnswer a .source a
  | maxSizes {a} : TakeAnswer a .maxSizes a
  | advised {a} : TakeAnswer a .advised a

/-- A notice for a pair with no row (`unknown`): an establishment makes the
client's row of the active OPEN, else a server's on the listener, aborted
when no row is free; anything else is dropped. -/
inductive Unknown : State C HE HC → SocketPair → TcpSpec.Effect → State C HE HC → Prop
  | ignored {a pair e} (h : e ≠ .established) : Unknown a pair e a
  | client {a pair j a'} (o : a.opens pair) (m : Make k a pair .client (some j) a') :
      Unknown a pair .established a'
  | clientFull {a pair} (o : a.opens pair) (v : a.vacant = none) :
      Unknown a pair .established { a with abort := some pair }
  | stranger {a pair} (nc : ¬ a.opens pair) (nl : ¬ a.onListener pair) :
      Unknown a pair .established a
  | noRoom {a pair} (nc : ¬ a.opens pair) (l : a.onListener pair) (z : a.free = 0) :
      Unknown a pair .established { a with abort := some pair }
  | accepted {a pair j a'} (nc : ¬ a.opens pair) (l : a.onListener pair) (z : a.free ≠ 0)
      (m : Make k a pair .server (some j) a') :
      Unknown a pair .established { a' with parked := some (.up (.accepted pair)) }
  | acceptFull {a pair} (nc : ¬ a.opens pair) (l : a.onListener pair) (z : a.free ≠ 0)
      (v : a.vacant = none) :
      Unknown a pair .established { a with abort := some pair }

/-- What a notice changes in its row: an error is the cause a later reset
carries; a reset or the close means TCP has the connection no more. -/
def noted (r : Row C) : TcpSpec.Effect → Row C
  | .error err => { r with cause := failureCode err }
  | .reset => { r with link := .gone }
  | .closed => { r with link := .gone }
  | _ => r

/-- The stream event a noted notice parks for slot `i`. -/
def parkFor (a : State C HE HC) (i : Nat) (r : Row C) (e : TcpSpec.Effect) : State C HE HC :=
  let a₁ := a.setRow i (some (noted r e))
  match eventOf e (noted r e).cause with
  | some ev => { a₁ with parked := some (.row i ev) }
  | none => a₁

/-- A notice of the connection on `pair` (`notice`). -/
inductive Notice : State C HE HC → SocketPair → TcpSpec.Effect → State C HE HC → Prop
  | unknown {a pair e a'} (f : a.find pair = none) (u : Unknown k a pair e a') :
      Notice a pair e a'
  | row {a pair e i r} (f : a.find pair = some i) (h : a.row i = some r) :
      Notice a pair e (parkFor a i r e)

/-- One item from below (`take`). -/
inductive Take : State C HE HC → HostUp → State C HE HC → Prop
  | answer {a x a'} (t : TakeAnswer k a x a') : Take a (.answer x) a'
  | notice {a pair e a'} (n : Notice k a pair e a') : Take a (.notice pair e) a'

/-- An active OPEN (`connect`). -/
inductive Connect : State C HE HC → Socket → State C HE HC → Prop
  | held {a remote} (h : a.opening ≠ none ∨ a.order ≠ none) :
      Connect a remote { a with held := some (.connect remote) }
  | full {a remote} (o : a.opening = none) (r : a.order = none) (z : a.free = 0) :
      Connect a remote
        { a with told := some (.connected remote (.error (.bind .noRoom))) }
  | asked {a remote} (o : a.opening = none) (r : a.order = none) (z : a.free ≠ 0) :
      Connect a remote { a with opening := some remote, order := some (.connect remote) }

/-- One command from the application (`command`). -/
inductive Exec : State C HE HC → U64 → Command HC → State C HE HC → Prop
  | connect {a now remote a'} (c : Connect a remote a') : Exec a now (.connect remote) a'
  | httpUnknown {a now pair c} (f : a.find pair = none) :
      Exec a now (.http pair c) { a with told := some (.unknown pair) }
  | httpHeld {a now pair c i r} (f : a.find pair = some i) (h : a.row i = some r)
      (full : ¬ (k.spec r.role).roomAbove r.conn) :
      Exec a now (.http pair c) { a with held := some (.http pair c) }
  | http {a now pair c i r did c' a'} (f : a.find pair = some i) (h : a.row i = some r)
      (room : (k.spec r.role).roomAbove r.conn) (t : (k.spec r.role).takeAbove r.conn now [c] did c')
      (af : After k (a.setRow i (some { r with conn := c' })) i a') :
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
inductive Retry : State C HE HC → U64 → Bool → State C HE HC → Prop
  | none {a now} (h : a.held = none) : Retry a now false a
  | some {a now c a'} (h : a.held = some c) (e : Exec k { a with held := none } now c a') :
      Retry a now a'.held.isNone a'

/-- The host brought to `now` (`advance`): rows whose wake has come, then
what waits below, then the held command. -/
inductive Advance : State C HE HC → U64 → Bool → State C HE HC → Prop
  | mk {a now d₁ d₂ d₃ a₁ a₂ a'}
      (s : Service k (a.bump now).now 0 (a.bump now) d₁ a₁)
      (d : Drain k cfg a₁ (a.bump now).now d₂ a₂)
      (r : Retry k a₂ (a.bump now).now d₃ a') :
      Advance a now (d₁ || d₂ || d₃) a'

/-- Room below: nothing waits below (`Room<Up<HostUp>>`). -/
def RoomBelow (a : State C HE HC) : Prop := a.parked = none ∧ a.abort = none

/-- Room above: no command is held and no answer waits (`room_above`). -/
def RoomAbove (a : State C HE HC) : Prop := a.held = none ∧ a.told = none

/-- Items from below after the advance: each taken with room, recorded,
and what it parked moved on. -/
inductive TakesBelow (now : U64) : State C HE HC → List HostUp → State C HE HC → Prop
  | nil {a} : TakesBelow now a [] a
  | cons {a a₁ a₂ a' x xs d} (room : RoomBelow a)
      (t : Take k { a with trace := { a.trace with below := a.trace.below ++ [x] } } x a₁)
      (dr : Drain k cfg a₁ now d a₂) (more : TakesBelow now a₂ xs a') :
      TakesBelow now a (x :: xs) a'

/-- Commands from above after the advance, each taken with room. -/
inductive TakesAbove (now : U64) : State C HE HC → List (Command HC) → State C HE HC → Prop
  | nil {a} : TakesAbove now a [] a
  | cons {a a₁ a' w ws} (room : RoomAbove a)
      (e : Exec k { a with trace := { a.trace with above := a.trace.above ++ [w] } } now w a₁)
      (more : TakesAbove now a₁ ws a') :
      TakesAbove now a (w :: ws) a'

/-- Whether the held command would be carried out now (`held_movable`). -/
def HeldMovable (k : Conn C HE HC) (a : State C HE HC) : Prop :=
  match a.held with
  | some (.connect _) => a.opening = none ∧ a.order = none
  | some (.http pair _) =>
    match a.find pair with
    | some i => ∃ r, a.row i = some r ∧ (k.spec r.role).roomAbove r.conn
    | none => True
  | some (.stream pair _) =>
    match a.find pair with
    | some i => (∃ r, a.row i = some r ∧ r.phase = .http) ∨ a.order = none
    | none => True
  | none => False

/-- The host's wake: at once when what waits can move on, else the earliest
row's. -/
noncomputable def wake (k : Conn C HE HC) (a : State C HE HC) : Option U64 :=
  if Movable k a ∨ HeldMovable k a then some a.now else rowsWake k a

/-! ## Outlets -/

/-- The slots' measure: each row's connection under `m`. -/
def slotMeasure {K : Type} (m : C → K) (a : State C HE HC) : List (Option K) :=
  a.rows.map (fun s => s.map (fun r => m r.conn))

/-- `j` is the first slot, in turn from `turn` over `n` slots, where `p`
holds (the Rust's round robin). -/
def FirstFrom (n turn : Nat) (p : Nat → Prop) (j : Nat) : Prop :=
  let start := if turn < n then turn else 0
  ∃ m, m < n ∧ j = (start + m) % n ∧ p j ∧ ∀ m' < m, ¬ p ((start + m') % n)

/-- A pull upward (`Source<Up<Event>>::next`): what waits below for the
application, then an answer, then the rows' events in turn. A pulled
hand-over makes its row carry the stream's own events from then on. -/
inductive GiveUp : State C HE HC → Option (Event HE) → State C HE HC → Prop
  | parked {a e} (h : a.parked = some (.up e)) :
      GiveUp a (some e) { a with parked := none,
                                 trace := { a.trace with up := a.trace.up ++ [e] } }
  | told {a e} (np : ∀ e', a.parked ≠ some (.up e')) (h : a.told = some e) :
      GiveUp a (some e) { a with told := none,
                                 trace := { a.trace with up := a.trace.up ++ [e] } }
  | row {a j r e c' a'} (np : ∀ e', a.parked ≠ some (.up e')) (nt : a.told = none)
      (first : FirstFrom a.rows.length a.upTurn
        (fun i => ∃ r, a.row i = some r ∧ (k.spec r.role).up.holds r.conn) j)
      (h : a.row j = some r) (g : (k.spec r.role).up.give r.conn (some e) c')
      (af : After k (a.setRow j (some { r with
          conn := c',
          phase := if k.handedOff e then .handed else r.phase })) j a') :
      GiveUp a (some (.http r.pair e))
        { a' with upTurn := j + 1,
                  trace := { a.trace with up := a.trace.up ++ [.http r.pair e] } }
  | none {a} (np : ∀ e', a.parked ≠ some (.up e')) (nt : a.told = none)
      (nr : ∀ i r, a.row i = some r → ¬ (k.spec r.role).up.holds r.conn) : GiveUp a none a

/-- A pull downward (`Source<Down<TcpCommand>>::next`): the abort, then the
host's own command, then the rows' stream commands as calls, in turn. -/
inductive GiveDown : State C HE HC → Option TcpCommand → State C HE HC → Prop
  | abort {a pair} (h : a.abort = some pair) :
      GiveDown a (some (.call pair .abort))
        { a with abort := none,
                 trace := { a.trace with down := a.trace.down ++ [.call pair .abort] } }
  | order {a x} (na : a.abort = none) (h : a.order = some x) :
      GiveDown a (some x) { a with order := none,
                                   trace := { a.trace with down := a.trace.down ++ [x] } }
  | row {a j r c c' a'} (na : a.abort = none) (no : a.order = none)
      (first : FirstFrom a.rows.length a.downTurn
        (fun i => ∃ r, a.row i = some r ∧ (k.spec r.role).down.holds r.conn) j)
      (h : a.row j = some r) (g : (k.spec r.role).down.give r.conn (some c) c')
      (af : After k (a.setRow j (some { r with conn := c' })) j a') :
      GiveDown a (some (.call r.pair (callOf c)))
        { a' with downTurn := j + 1,
                  trace := { a.trace with down := a.trace.down ++ [.call r.pair (callOf c)] } }
  | none {a} (na : a.abort = none) (no : a.order = none)
      (nr : ∀ i r, a.row i = some r → ¬ (k.spec r.role).down.holds r.conn) : GiveDown a none a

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

/-- The events given up on `pair`, cut where a connection on it begins. -/
def connectionsUp (pair : SocketPair) (us : List (Event HE)) : List (List HE) :=
  (runs (fun u => match u with
      | .accepted _ => true
      | .connected _ _ => true
      | _ => false)
    (us.filter (fun u => match u with
      | .accepted p => decide (p = pair)
      | .connected _ (.ok p) => decide (p = pair)
      | .http p _ => decide (p = pair)
      | _ => false))).map
    (fun run => run.filterMap (fun u => match u with | .http _ e => some e | _ => none))

/-- The HTTP commands taken for `pair`. -/
def commandsFor (pair : SocketPair) (ws : List (Command HC)) : List HC :=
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
def hostUp (a : State C HE HC) : Nat :=
  (match a.parked with | some (.up _) => 1 | _ => 0) +
    (match a.told with | some _ => 1 | none => 0)

/-- The host's own items waiting to go down. -/
def hostDown (a : State C HE HC) : Nat :=
  (match a.abort with | some _ => 1 | none => 0) +
    (match a.order with | some _ => 1 | none => 0)

section Lower

variable (k : Conn C HE HC)

theorem after_cases {b a' : State C HE HC} {j : Nat} (h : After k b j a') :
    a' = b ∨ a' = b.setRow j none := by
  cases h with
  | keep => exact Or.inl rfl
  | remove => exact Or.inr rfl

theorem row_get {a : State C HE HC} {j : Nat} {r : Row C} (h : a.row j = some r) :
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
theorem slots_lower {K : Type} (rk : Rank K) (m : C → K) {a : State C HE HC} {j : Nat} {r : Row C}
    (h : a.row j = some r) (v : Option (Row C))
    (lt : optLt rk (v.map (fun r => m r.conn)) (some (m r.conn))) :
    slotsLt rk (slotMeasure m (a.setRow j v)) (slotMeasure m a) := by
  obtain ⟨hj, hr⟩ := row_get h
  unfold slotMeasure State.setRow
  rw [List.map_set]
  exact slotsLt_set _ j _ (by simpa using hj) (by simpa [hr] using lt)


theorem up_lower {a a' : State C HE HC} {x : Event HE} (g : GiveUp k a (some x) a') :
    (Rank.lex natRank (slotsRank k.upRank)).lt
      (hostUp a', slotMeasure k.upMeasure a') (hostUp a, slotMeasure k.upMeasure a) := by
  cases g with
  | parked h =>
    apply Prod.Lex.left
    simp [hostUp, h, natRank]
  | told np h =>
    apply Prod.Lex.left
    simp [hostUp, h, natRank]
  | row np nt first h g af =>
    rcases after_cases k af with e | e <;> subst e
    · apply Prod.Lex.right
      exact slots_lower k.upRank k.upMeasure h _ (k.up_lt g)
    · apply Prod.Lex.right
      have lower := slots_lower k.upRank k.upMeasure h none trivial
      simpa [slotMeasure, State.setRow, List.set_set, slotsRank] using lower

theorem down_lower {a a' : State C HE HC} {x : TcpCommand} (g : GiveDown k a (some x) a') :
    (Rank.lex natRank (slotsRank k.downRank)).lt
      (hostDown a', slotMeasure k.downMeasure a') (hostDown a, slotMeasure k.downMeasure a) := by
  cases g with
  | abort h =>
    apply Prod.Lex.left
    simp [hostDown, h, natRank]
  | order na h =>
    apply Prod.Lex.left
    simp [hostDown, h, na, natRank]
  | row na no first h g af =>
    rcases after_cases k af with e | e <;> subst e
    · apply Prod.Lex.right
      exact slots_lower k.downRank k.downMeasure h _ (k.down_lt g)
    · apply Prod.Lex.right
      have lower := slots_lower k.downRank k.downMeasure h none trivial
      simpa [slotMeasure, State.setRow, List.set_set, slotsRank] using lower

end Lower

/-! ## The spec -/

/-- The host's initial state: empty slots, the listener asked for. -/
def initial (cfg : Config) : State C HE HC where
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

/-- The HTTP/1.1 host on connection `k` with settings `cfg`. -/
noncomputable def spec (k : Conn C HE HC) (cfg : Config) :
    Spec (State C HE HC) HostUp (Event HE) (Command HC) TcpCommand where
  init a := a = initial cfg
  Inv a := a.rows.length = cfg.rows ∧ ∀ i r, a.row i = some r → (k.spec r.role).Inv r.conn
  takeBelow a now xs did a' := ∃ d a₁, Advance k cfg a now d a₁ ∧
    TakesBelow k cfg (a.bump now).now a₁ xs a' ∧ did = (d || !xs.isEmpty)
  takeAbove a now ws did a' := ∃ d a₁, Advance k cfg a now d a₁ ∧
    TakesAbove k (a.bump now).now a₁ ws a' ∧ did = (d || !ws.isEmpty)
  roomBelow := RoomBelow
  roomAbove := RoomAbove
  wake := wake k
  spent _ := False
  up :=
    { K := Nat × List (Option k.upK)
      rank := Rank.lex natRank (slotsRank k.upRank)
      measure a := (hostUp a, slotMeasure k.upMeasure a)
      give := GiveUp k
      holds a := (∃ e, a.parked = some (.up e)) ∨ a.told ≠ none ∨
        ∃ i r, a.row i = some r ∧ (k.spec r.role).up.holds r.conn
      some_lt := fun g => up_lower k g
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
    { K := Nat × List (Option k.downK)
      rank := Rank.lex natRank (slotsRank k.downRank)
      measure a := (hostDown a, slotMeasure k.downMeasure a)
      give := GiveDown k
      holds a := a.abort ≠ none ∨ a.order ≠ none ∨
        ∃ i r, a.row i = some r ∧ (k.spec r.role).down.holds r.conn
      some_lt := fun g => down_lower k g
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
    ∀ role, (k.spec role).AssumesBelow (streamOf pair 0 run)
  AssumesAbove ws := ∀ pair, ∃ runs : List (List HC),
    commandsFor pair ws = runs.flatten ∧ ∀ run ∈ runs, ∀ role, (k.spec role).AssumesAbove run
  GuaranteesUp us := ∀ pair, ∀ run ∈ connectionsUp pair us, ∃ role, (k.spec role).GuaranteesUp run
  GuaranteesDown ds := ∀ pair, ∃ runs : List (List StreamCommand),
    callsFor pair ds = (runs.map (fun run => run.map callOf)).flatten ∧
      ∀ run ∈ runs, ∃ role, (k.spec role).GuaranteesDown run

end Http1HostSpec
