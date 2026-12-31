import StackProofs.Acceptance.SocketState
import StackProofs.Acceptance.TellsCall

/-! # The calls on a listener

A listener is a list of sockets that listen on one end, as many as its backlog. A call on it does to them what a program could do
with a call for each, so its text is made of the texts of those calls (`TellsTcp`): which ones, on which sockets, in which order,
and when they stop.

* To open one adds, sets and listens once for each socket of the backlog. When one can't be had, all are given up again.
* `accept` hands over the first socket whose handshake is done, and takes fresh ones for those that are missing.
* To close one gives up each of its sockets, and to set its options sets those of each. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

noncomputable section

variable (o : Offsets) (s : Settings) (r : Records) (step : Step)

/-- The listener after the socket `h` joined it, at the end. -/
def joinedBy (listener : sockets.listener.Listening) (h : sockets.TcpHandle) (held : Usize) : sockets.listener.Listening :=
  { listener with first := listener.last.elim (some h) fun _ => listener.first, last := some h, held }

/-- The program after the socket `h` joined the listener. -/
def Program.joined (g : Program) (listener : sockets.listener.Listening) (h : sockets.TcpHandle) : Program :=
  { g with follows := listener.last.elim g.follows fun last => put g.follows last (some h) }

/-- The listener takes fresh sockets until it holds its backlog: each is added, gets the listener's options and listens where the
listener does. It stops when it can't have one more. -/
inductive Fills : List UserCall → Program → sockets.listener.Listening → Program → sockets.listener.Listening → Prop where
  | whole {g : Program} {listener : sockets.listener.Listening} (enough : listener.backlog ≤ listener.held) :
      Fills [] g listener g listener
  | place {g : Program} {listener : sockets.listener.Listening} (short : listener.held < listener.backlog)
      (none_ : NoTcpPlace s r g step.denied listener.buffers) : Fills [] g listener g listener
  | names {g : Program} {listener : sockets.listener.Listening} (short : listener.held < listener.backlog)
      (used : NamesUsed r) : Fills [] g listener g listener
  | socket {g added set listens left : Program} {listener kept : sockets.listener.Listening} {h : sockets.TcpHandle}
      {held : Usize} {setting opening rest : List UserCall}
      (short : listener.held < listener.backlog) (one : held.val = listener.held.val + 1)
      (add : TellsTcp o s r step [] g added (.tcpAdd listener.buffers (.Ok h)))
      (options : TellsTcp o s r step setting added set (.tcpOptions h listener.options (.Ok ())))
      (listen : TellsTcp o s r step opening set listens (.tcpListen h listener.«local» (.Ok ())))
      (more : Fills rest (listens.joined listener h) (joinedBy listener h held) left kept) :
      Fills (setting ++ opening ++ rest) g listener left kept

/-- Every socket of the list is given up, in order. `gently`, one that is taking a client, in SYN-RECEIVED, is released, and its
connection closes as a stream does; `now` are the records before the call. The first one that the program does not have ends it. -/
inductive GivesUp (gently : Bool) (now : Records) :
    List UserCall → Program → List sockets.TcpHandle → Program → core.result.Result Unit sockets.InvalidHandle → Prop where
  | all {g : Program} : GivesUp gently now [] g [] g (.Ok ())
  | unknown {g : Program} {h : sockets.TcpHandle} {rest : List sockets.TcpHandle} (no : h ∉ g.tcps) :
      GivesUp gently now [] g (h :: rest) g (.Err ())
  | release {g without left : Program} {h : sockets.TcpHandle} {rest : List sockets.TcpHandle} {ending calls : List UserCall}
      {answer : core.result.Result Unit sockets.InvalidHandle}
      (taking : gently = true ∧ TcpStateNow o s now g h .SynReceived)
      (gives : TellsTcp o s r step ending g without (.tcpRelease h (.Ok ())))
      (more : GivesUp gently now calls without rest left answer) : GivesUp gently now (ending ++ calls) g (h :: rest) left answer
  | remove {g without left : Program} {h : sockets.TcpHandle} {rest : List sockets.TcpHandle} {ending calls : List UserCall}
      {answer : core.result.Result Unit sockets.InvalidHandle}
      (other : gently = false ∨ ∃ state, TcpStateNow o s now g h state ∧ state ≠ .SynReceived)
      (gives : TellsTcp o s r step ending g without (.tcpRemove h (.Ok ())))
      (more : GivesUp gently now calls without rest left answer) : GivesUp gently now (ending ++ calls) g (h :: rest) left answer

/-- The connection `nm` was opened since `now`: its name is on TCP's record in `r`, and was not in `now`. -/
def OpenedSince (now : Records) (nm : fictionet_interface_streams.tcp.TcpName) : Prop :=
  let named (r : Records) := HostCalls.tcpNameId nm ∈ names (HostCalls.toHostLog (TcpLayerTopJoin.project r.tcpLog))
  ¬ named now ∧ named r

open Classical in
/-- `accept` passes over the sockets of the list, which have no connection to hand over: one listens or has a connection that is
not over and whose handshake is not done, or it is closed with nothing to read, and listens again on `at_`. `now` are the
records before the call. With two socket sets of one `id`, which the docs of `SocketSet::new` advise against, a list can come back
to a socket that listened again earlier in the same walk: its connection was opened since `now`. `ready` is whether each can
take a client after it. -/
inductive PassesOver (now : Records) (at_ : sockets.ListenEndpoint) : List UserCall → Program → List sockets.TcpHandle → Program → Bool → Prop where
  | none {g : Program} : PassesOver now at_ [] g [] g true
  | waits {g left : Program} {h : sockets.TcpHandle} {rest : List sockets.TcpHandle} {calls : List UserCall} {ready : Bool}
      (has : h ∈ g.tcps)
      (young : ∃ nm, g.nm h = some nm ∧ (OpenedSince r now nm ∨ ConnectionNow o s now nm fun c log =>
        handshakeDone c.agreed log = false ∧ ended (proj (entries log)) = false))
      (more : PassesOver now at_ calls g rest left ready) : PassesOver now at_ calls g (h :: rest) left ready
  | again {g listens left : Program} {h : sockets.TcpHandle} {rest : List sockets.TcpHandle} {opening calls : List UserCall}
      {ready : Bool} {answer : core.result.Result Unit sockets.tcp.ListenError}
      (closed : TcpStateNow o s now g h .Closed)
      (nothing : ∃ e, (e = .InvalidState ∨ e = .Refused ∨ e = .TimedOut) ∧ ReceiveRefused o s now g h none e)
      (listen : TellsTcp o s r step opening g listens (.tcpListen h at_ answer))
      (more : PassesOver now at_ calls listens rest left ready) :
      PassesOver now at_ (opening ++ calls) g (h :: rest) left (decide (answer = .Ok ()) && ready)

/-- The listener and the program after the socket `h`, which came after `before`, left the list. -/
def leftBy (g : Program) (listener : sockets.listener.Listening) (before : Option sockets.TcpHandle) (h : sockets.TcpHandle)
    (held : Usize) : sockets.listener.Listening :=
  { listener with
    first := if before = none then g.follows h else listener.first
    last := if g.follows h = none then before else listener.last
    held }

def Program.parted (g : Program) (before : Option sockets.TcpHandle) (h : sockets.TcpHandle) : Program :=
  { g with follows := before.elim (put g.follows h none) fun b => put (put g.follows h none) b (g.follows h) }

/-- What `accept` told: the first socket with a connection to hand over, after `passed`. `now` are the records before it. The
handshake of that connection is done. -/
def Accepts (now : Records) (calls : List UserCall) (g g' : Program) (listener kept : sockets.listener.Listening)
    (answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError) : Prop :=
  ∃ passed rest first last middle ready, g.socketsOf listener = passed ++ rest ∧ calls = first ++ last ∧
    PassesOver o s r step now listener.«local» first g passed middle ready ∧
    match answer with
    | .Ok (some h) => rest.head? = some h ∧ h ∈ g.tcps ∧
        (∃ nm, g.nm h = some nm ∧
          ConnectionNow o s now nm fun c log => handshakeDone c.agreed log = true) ∧
        ∃ held : Usize, listener.held.val = held.val + 1 ∧
          Fills o s r step last (middle.parted passed.getLast? h) (leftBy middle listener passed.getLast? h held) g' kept
    | .Ok none => rest = [] ∧ ready = true ∧ Fills o s r step last middle listener g' kept
    -- Of a listener that was closed.
    | .Err .InvalidHandle => (∃ h, rest.head? = some h ∧ h ∉ g.tcps) ∧ last = [] ∧ g' = middle ∧ kept = listener
    -- A closed socket of it can't listen again, for a reason of `ListenRefused`.
    | .Err .InvalidState => rest = [] ∧ ready = false ∧ last = [] ∧ g' = middle ∧ kept = listener

/-- What the opening of a listener told. -/
def OpensListener (calls : List UserCall) (g g' : Program) (at_ : sockets.ListenEndpoint) (backlog : Usize)
    (buffers : sockets.layout.TcpBuffers) (options : sockets.tcp.TcpOptions)
    (answer : core.result.Result sockets.listener.Listening sockets.listener.OpenError) : Prop :=
  let asked : sockets.listener.Listening := ⟨none, none, 0#usize, backlog, at_, buffers, options⟩
  let wrong := backlog = 0#usize ∨ TcpMisfit buffers ∨ options.hop_limit = some 0#u8
  match answer with
  | .Ok listener => ¬ wrong ∧ at_.port ≠ 0#u16 ∧ listener.held = backlog ∧ Fills o s r step calls g asked g' listener
  | .Err .InvalidOption => wrong ∧ calls = [] ∧ g' = g
  | .Err .Unaddressable => at_.port = 0#u16 ∧ calls = [] ∧ g' = g
  -- The sockets it had by then are given up, so the program has those it had.
  | .Err .Full => ¬ wrong ∧ at_.port ≠ 0#u16 ∧ ∃ opening ending middle part, calls = opening ++ ending ∧
      Fills o s r step opening g asked middle part ∧ part.held < backlog ∧ g'.tcps = g.tcps ∧
      GivesUp o s r step false r ending middle (middle.socketsOf part) g' (.Ok ())

/-- The options of every socket of the list are set. The first refusal ends it. -/
inductive SetsAll (asked : sockets.tcp.TcpOptions) :
    List UserCall → Program → List sockets.TcpHandle → Program → core.result.Result Unit sockets.tcp.OptionsError → Prop where
  | all {g : Program} : SetsAll asked [] g [] g (if asked.hop_limit = some 0#u8 then .Err .InvalidOption else .Ok ())
  | refused {g : Program} {h : sockets.TcpHandle} {rest : List sockets.TcpHandle} {e : sockets.tcp.OptionsError}
      (no : TellsTcp o s r step [] g g (.tcpOptions h asked (.Err e))) : SetsAll asked [] g (h :: rest) g (.Err e)
  | one {g set left : Program} {h : sockets.TcpHandle} {rest : List sockets.TcpHandle} {setting calls : List UserCall}
      {answer : core.result.Result Unit sockets.tcp.OptionsError}
      (sets : TellsTcp o s r step setting g set (.tcpOptions h asked (.Ok ())))
      (more : SetsAll asked calls set rest left answer) : SetsAll asked (setting ++ calls) g (h :: rest) left answer

open Classical in
/-- What a call of TCP's user told: one on a listener, or one on a socket. `now` are the records before it. -/
def TellsUser (now : Records) (calls : List UserCall) (g g' : Program) : ProgramCall → Prop
  | .listenerOpen at_ backlog buffers options answer => OpensListener o s r step calls g g' at_ backlog buffers options answer
  | .tcpAccept listener answer kept => Accepts o s r step now calls g g' listener kept answer
  | .listenerClose gently listener answer => GivesUp o s r step gently now calls g (g.socketsOf listener) g' answer
  | .listenerOptions listener options answer kept => SetsAll o s r step options calls g (g.socketsOf listener) g' answer ∧
      kept = (if answer = .Ok () then { listener with options } else listener)
  | call => TellsTcp o s r step calls g g' call

end

end StackAccept
