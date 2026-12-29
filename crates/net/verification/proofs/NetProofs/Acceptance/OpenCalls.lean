import NetProofs.Acceptance.Options
import NetProofs.Acceptance.RefusedConnect
import NetProofs.Acceptance.SocketCalls
import StackProofs.Top.Glue.PollNetTracePortDraws
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollReturnsSyncSockets

/-! # The calls that open a socket, take a connection and close

`OpenCallsMeet` says three things.

* `RunsMeet`: each call is the calls of the stack its documentation names, in that order, on
  this network and with the program's endpoints; the program gets the stack's answer, an error under
  net's name for it and, from `close`, with the socket; nothing else of the network changes. Each
  clause is an equation, so the call also returns whenever the stack's calls and the program's
  conversions do.
  `listen`, `connect` and `bind_udp` are `listen_with`, `connect_with` and `bind_udp_with` with the settings a new
  socket has (`newTcpOptions`, `newUdpOptions`), so what is said of the three `_with` calls is said of them too.
* `OpensMeet`: on a network the program reached, what an answer means. A listener is in LISTEN on the
  endpoint named, a stream in SYN-SENT to the remote named (RFC 9293 3.10.1), a UDP socket bound to
  the endpoint named; its handle named no socket before. A program that leaves the port to the network says so with
  `LocalPort::Any`, and a port given as 0 is refused by all three calls. `listen_with` is refused only for port 0, a
  hop limit of 0, want of a row or want of a name for the connection, and `connect` never answers Ok for a remote no
  connection can have or an IPv4 one the network has no way to. A refused `connect` leaves all sockets, all that waits to
  be sent and the clock as they were (`RefusedConnect.lean`).
* `RefusalsMeet`: after a refusal other than `Full` one row was used and is free again, every
  other row has the state, tag and generation it had, and no call answers `Full` while a row is free. The TCP layer's row under the
  free one is CLOSED and unnamed and holds no reset and no report, and no reset waits in the layer that did
  not wait before the call. A `connect` first puts the routes set since the last poll in force; for it, "before the call"
  is after that.

A free row has a generation, counted up at each use. At 4,294,967,295 the row is used no more, so the last
rule is for a row below that; the documentation of the calls does not name this limit.

"Reached" is a network of `PublicNetStart` after any calls of `PublicTrace`. That `Builder::build` makes
such a start is not said here.

Named from the proofs beside the calls: `PublicProfile`, `PublicNetStart`, `PublicTrace`, `NetOf` and `stateOf`.
Not public are the entries of a table with their `state`, `tag` and `generation`, and, for a refused open of TCP, the
rows and the count of resets of the TCP layer. "The row is free again" is about them, and no call shows them.

Not said here:
* what the stack's own `listen`, `connect`, `bind`, `accept` and removals put on the wire and give the
  program: `ProgramMeetsRfc`;
* when `bind_udp` answers `InUse`, `NotLocal` or `Unaddressable`, and when `connect` answers `InvalidState`: only that it
  is the stack's answer;
* that `connect` still returns when the stack must choose the port and 2^68 connects went before: the port
  source has 2^70 octets, a choice takes four, and past its end the call panics;
* that a connect to an IPv6 remote without a way to it is refused: routers and prefixes a router told of are not
  among what a program reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls
open StackAccept (newTcpOptions newUdpOptions)

set_option autoImplicit false

namespace NetAccept

abbrev ListenEnd := sockets.ListenEndpoint
/-- The local end of `connect` and `bind_udp`: an address or none, and a port or `Any`. -/
abbrev LocalEnd := fictionet_net.socket.LocalEndpoint
abbrev ListenError := fictionet_net.error.ListenError
abbrev ConnectError := fictionet_net.error.ConnectError
abbrev BindError := fictionet_net.error.BindError
abbrev RemoteEnd := addresses.Endpoint
abbrev BoundSocket := fictionet_net.net.handles.UdpSocket
abbrev BroadcastSocket := fictionet_net.net.handles.BootstrapSocket

/-- The calls. -/
structure OpenCalls where
  listen : ∀ (p : PublicProfile) {T : Type}, core.convert.Into T ListenEnd → NetOf p → T →
    Result (SocketAnswer TcpListener ListenError × NetOf p)
  listenWith : ∀ (p : PublicProfile) {T : Type}, core.convert.Into T ListenEnd → NetOf p → T → TcpOptions →
    Result (SocketAnswer TcpListener ListenError × NetOf p)
  connect : ∀ (p : PublicProfile) {T S : Type}, core.convert.Into T RemoteEnd → core.convert.Into S LocalEnd →
    NetOf p → T → S → Result (SocketAnswer TcpStream ConnectError × NetOf p)
  connectWith : ∀ (p : PublicProfile) {T S : Type}, core.convert.Into T RemoteEnd → core.convert.Into S LocalEnd →
    NetOf p → T → S → TcpOptions → Result (SocketAnswer TcpStream ConnectError × NetOf p)
  bindUdp : ∀ (p : PublicProfile) {T : Type}, core.convert.Into T LocalEnd → NetOf p → T →
    Result (SocketAnswer BoundSocket BindError × NetOf p)
  bindUdpWith : ∀ (p : PublicProfile) {T : Type}, core.convert.Into T LocalEnd → NetOf p → T → UdpOptions →
    Result (SocketAnswer BoundSocket BindError × NetOf p)
  accept : ∀ p : PublicProfile, NetOf p → TcpListener →
    Result (SocketAnswer (Option TcpStream) sockets.listener.AcceptError × NetOf p × TcpListener)
  closeStream : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketGives Unit TcpStream Dead × NetOf p)
  closeListener : ∀ p : PublicProfile, NetOf p → TcpListener → Result (SocketGives Unit TcpListener Dead × NetOf p)
  closeUdp : ∀ p : PublicProfile, NetOf p → BoundSocket → Result (SocketGives Unit BoundSocket Dead × NetOf p)
  closeBroadcast : ∀ p : PublicProfile, NetOf p → BroadcastSocket → Result (SocketGives Unit BroadcastSocket Dead × NetOf p)

/-- The ones that run. -/
def nativeOpens : OpenCalls where
  listen p := fictionet_net.net.Net.listen p.tcp p.udp p.link.mem
  listenWith p := fictionet_net.net.Net.listen_with p.tcp p.udp p.link.mem
  connect p := fictionet_net.net.Net.connect p.tcp p.udp p.link.mem
  connectWith p := fictionet_net.net.Net.connect_with p.tcp p.udp p.link.mem
  bindUdp p := fictionet_net.net.Net.bind_udp p.tcp p.udp p.link.mem
  bindUdpWith p := fictionet_net.net.Net.bind_udp_with p.tcp p.udp p.link.mem
  accept p := fictionet_net.net.Net.accept p.tcp p.udp p.link.mem
  closeStream p := fictionet_net.net.Net.close p.tcp p.udp p.link.mem
    fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesSocket
  closeListener p := fictionet_net.net.Net.close p.tcp p.udp p.link.mem
    fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesSocket
  closeUdp p := fictionet_net.net.Net.close p.tcp p.udp p.link.mem
    fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesSocket
  closeBroadcast p := fictionet_net.net.Net.close p.tcp p.udp p.link.mem
    fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesSocket

/-! ## The stack's calls -/

/-- The end as the stack's calls take it, where port 0 asks for a free one. A program asks for that with `Any`; the 0
it gives as a number is no port. -/
def forStack (named : LocalEnd) : Option ListenEnd :=
  match named.port with
  | .Any => some { address := named.address, port := 0#u16 }
  | .Number port => if port = 0#u16 then none else some { address := named.address, port }

/-! Net's name for each refusal of the stack. The row is the call's own, just added and CLOSED, so the stack has no
cause to say `InvalidHandle`, nor `listen` and `bind_udp` to say `InvalidState`. Net has no case for these and would
give them as `Unaddressable`. -/

def listenRefused (_ : sockets.tcp.ListenError) : ListenError := .Unaddressable

def connectRefused : sockets.tcp.ConnectError → ConnectError
  | .InvalidState => .InvalidState
  | .InvalidHandle | .Unaddressable => .Unaddressable

def bindRefused : sockets.udp.BindError → BindError
  | .InUse => .InUse
  | .NotLocal => .NotLocal
  | .InvalidHandle | .InvalidState | .Unaddressable => .Unaddressable

/-- The stack's answer to an open as the program gets it: `socket`, or a refusal under the name `refused` gives it. -/
def opened {S E F : Type} (refused : E → F) (socket : S) : core.result.Result Unit E → SocketAnswer S F
  | .Ok _ => .Ok socket
  | .Err e => .Err (refused e)

section

variable {p : PublicProfile}

def withSockets (n : NetOf p) (sockets : p.Sockets) : NetOf p := { n with sockets }

/-- A TCP socket is a row the stack adds and gives `options`. `opening` is the call that opens it. With no row the
answer is `full`, and options the stack refuses are `noOption`. When it or `opening` refuses, the row is given up
again; what that answers the program is not told. -/
def onNewTcp {S E : Type} (full noOption : E) (n : NetOf p) (options : TcpOptions)
    (opening : NetOf p → sockets.TcpHandle → Result (SocketAnswer S E × NetOf p)) : Result (SocketAnswer S E × NetOf p) := do
  let (added, ss) ← sockets.SocketSet.add_tcp p.tcp p.udp n.sockets
  match added with
  | .Err _ => ok (.Err full, withSockets n ss)
  | .Ok h => do
    let (set, tcp) ← sockets.tcp.TcpSockets.set_options p.tcp ss.tcp h options
    let (answer, left) ← (match set with
      | .Err _ => ok (.Err noOption, withTcp (withSockets n ss) tcp)
      | .Ok _ => opening (withTcp (withSockets n ss) tcp) h : Result (SocketAnswer S E × NetOf p))
    match answer with
    | .Ok socket => ok (.Ok socket, left)
    | .Err e => do
      let (_, ss) ← sockets.SocketSet.remove_tcp p.tcp p.udp left.sockets h
      ok (.Err e, withSockets left ss)

/-- The same for a UDP socket. -/
def onNewUdp {S E : Type} (full noOption : E) (n : NetOf p) (options : UdpOptions)
    (opening : NetOf p → sockets.UdpHandle → Result (SocketAnswer S E × NetOf p)) : Result (SocketAnswer S E × NetOf p) := do
  let (added, ss) ← sockets.SocketSet.add_udp p.tcp p.udp n.sockets
  match added with
  | .Err _ => ok (.Err full, withSockets n ss)
  | .Ok h => do
    let (set, udp) ← sockets.udp_calls.UdpSockets.set_options p.udp ss.udp h options
    let (answer, left) ← (match set with
      | .Err _ => ok (.Err noOption, withUdp (withSockets n ss) udp)
      | .Ok _ => opening (withUdp (withSockets n ss) udp) h : Result (SocketAnswer S E × NetOf p))
    match answer with
    | .Ok socket => ok (.Ok socket, left)
    | .Err e => do
      let (_, ss) ← sockets.SocketSet.remove_udp p.tcp p.udp left.sockets h
      ok (.Err e, withSockets left ss)

/-- A call that takes a socket's row away, as the program gets it. -/
def ends {S : Type} (n : NetOf p) (socket : S)
    (run : Result (core.result.Result Unit sockets.InvalidHandle × p.Sockets)) :
    Result (SocketGives Unit S Dead × NetOf p) := do
  let (answer, ss) ← run
  ok (gives socket () answer, withSockets n ss)

/-- The network with the routes set since the last poll in force. -/
def routed (n : NetOf p) : Result (NetOf p) := do
  let (core, ss) ← iface.InterfaceOf.apply_routes p.link.mem p.tcp p.udp n.iface.core n.sockets
  ok { n with iface := { core }, sockets := ss }

/-- Whether a connection is on its way to a listener: then `close` still finishes it as a stream's. -/
def onItsWay : sockets.tcp.State → Bool
  | .SynReceived => true
  | _ => false

end

/-- Each call is the stack's. -/
structure RunsMeet (calls : OpenCalls) : Prop where
  listen : ∀ (p : PublicProfile) {T : Type} (into : core.convert.Into T ListenEnd) (n : NetOf p) (at_ : T),
    calls.listen p into n at_ = calls.listenWith p into n at_ newTcpOptions
  connect : ∀ (p : PublicProfile) {T S : Type} (toRemote : core.convert.Into T RemoteEnd)
    (toLocal : core.convert.Into S LocalEnd) (n : NetOf p) (remote : T) (from_ : S),
    calls.connect p toRemote toLocal n remote from_ = calls.connectWith p toRemote toLocal n remote from_ newTcpOptions
  bindUdp : ∀ (p : PublicProfile) {T : Type} (into : core.convert.Into T LocalEnd) (n : NetOf p) (at_ : T),
    calls.bindUdp p into n at_ = calls.bindUdpWith p into n at_ newUdpOptions
  /-- The listener keeps the options, for each connection it takes. -/
  listenWith : ∀ (p : PublicProfile) {T : Type} (into : core.convert.Into T ListenEnd) (n : NetOf p) (at_ : T)
    (options : TcpOptions), calls.listenWith p into n at_ options = do
      let named ← into.into at_
      onNewTcp .Full .InvalidOption n options fun n h => do
        let (answer, tcp) ← sockets.tcp_calls.TcpSockets.listen p.tcp n.sockets.tcp h named
        ok (opened listenRefused { listening := { row := some h, «local» := named, options } } answer, withTcp n tcp)
  /-- "The change takes effect at the next poll or `connect`": the routes come first. What `connect_with` draws, a port,
  is drawn from the interface's source. A port given as 0 does not get to the stack. -/
  connectWith : ∀ (p : PublicProfile) {T S : Type} (toRemote : core.convert.Into T RemoteEnd)
    (toLocal : core.convert.Into S LocalEnd) (n : NetOf p) (remote : T) (from_ : S) (options : TcpOptions),
    calls.connectWith p toRemote toLocal n remote from_ options = do
      let remote ← toRemote.into remote
      let named ← toLocal.into from_
      let n ← routed n
      onNewTcp .Full .InvalidOption n options fun n h => match forStack named with
        | none => ok (.Err .Unaddressable, n)
        | some named => do
          let (answer, tcp, core) ← sockets.tcp_calls.TcpSockets.connect p.tcp p.link.mem n.sockets.tcp h n.iface.core remote named
          ok (opened connectRefused { h } answer, { withTcp n tcp with iface := { core } })
  bindUdpWith : ∀ (p : PublicProfile) {T : Type} (into : core.convert.Into T LocalEnd) (n : NetOf p) (at_ : T)
    (options : UdpOptions), calls.bindUdpWith p into n at_ options = do
      let named ← into.into at_
      onNewUdp .Full .InvalidOption n options fun n h => match forStack named with
        | none => ok (.Err .Unaddressable, n)
        | some named => do
          let (answer, ss) ← iface.InterfaceOf.bind_udp p.link.mem p.tcp p.udp n.iface.core n.sockets h named
          ok (opened bindRefused { h } answer, withSockets n ss)
  /-- A stream is given only when the stack gives its row; the listener is the one the stack left. -/
  accept : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener), calls.accept p n listener = do
    let (answer, ss, listening) ← sockets.listener.SocketSet.accept p.tcp p.udp n.sockets listener.listening
    ok (told (Option.map fun h => { h }) answer, withSockets n ss, { listening })
  /-- "The FIN goes after the queued data at a later poll": the stack's release, not its removal. -/
  closeStream : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream), calls.closeStream p n stream =
    ends n stream (sockets.SocketSet.release_tcp p.tcp p.udp n.sockets stream.h)
  /-- A listener that waits for a row holds none, and there is nothing to end. -/
  closeWaiting : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener), listener.listening.row = none →
    calls.closeListener p n listener = ok (.Ok (), n)
  closeListener : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle),
    listener.listening.row = some h → calls.closeListener p n listener = do
      let status ← sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h
      match status with
      | .Err e => ok (.Err { socket := listener, error := e }, n)
      | .Ok status => ends n listener (if onItsWay status.state then sockets.SocketSet.release_tcp p.tcp p.udp n.sockets h
          else sockets.SocketSet.remove_tcp p.tcp p.udp n.sockets h)
  closeUdp : ∀ (p : PublicProfile) (n : NetOf p) (socket : BoundSocket), calls.closeUdp p n socket =
    ends n socket (sockets.SocketSet.remove_udp p.tcp p.udp n.sockets socket.h)
  closeBroadcast : ∀ (p : PublicProfile) (n : NetOf p) (socket : BroadcastSocket), calls.closeBroadcast p n socket =
    ends n socket (sockets.SocketSet.remove_udp p.tcp p.udp n.sockets socket.h)

/-! ## What the answers mean -/

section

variable {p : PublicProfile}

/-- A program has this network: the constructors made one, and public calls led here. -/
def Reached (n : NetOf p) : Prop :=
  ∃ (dev : p.D) (initial : p.State), Nonempty (PublicNetStart p initial) ∧
    Nonempty (PublicTrace p initial (stateOf n dev))

/-- The program has it after fewer than `limit` calls that connect. `portDraws` counts them. -/
def ReachedInConnects (n : NetOf p) (limit : Nat) : Prop :=
  ∃ (dev : p.D) (initial : p.State), Nonempty (PublicNetStart p initial) ∧
    ∃ calls : PublicTrace p initial (stateOf n dev), calls.portDraws < limit

/-- `h` names no TCP socket of the network, and it names one that is as `is` says. -/
def NoTcp (n : NetOf p) (h : sockets.TcpHandle) : Prop :=
  sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h = ok (.Err ())
def TcpIs (n : NetOf p) (h : sockets.TcpHandle) (is : sockets.tcp.TcpStatus → Prop) : Prop :=
  ∃ status, sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h = ok (.Ok status) ∧ is status

def NoUdp (n : NetOf p) (h : sockets.UdpHandle) : Prop :=
  sockets.udp_calls.UdpSockets.status p.udp n.sockets.udp h = ok (.Err ())
def UdpIs (n : NetOf p) (h : sockets.UdpHandle) (is : sockets.udp.UdpStatus → Prop) : Prop :=
  ∃ status, sockets.udp_calls.UdpSockets.status p.udp n.sockets.udp h = ok (.Ok status) ∧ is status

end

/-- An address no connection can go to. IPv4: "this host", 0.0.0.0, the limited broadcast, and the
multicast groups 224.0.0.0/4 (RFC 1122 3.2.1.3 and 4.2.3.10; RFC 1112 4). IPv6: the unspecified address
and the groups ff00::/8 (RFC 4291 2.5.2 and 2.7). The directed broadcast of a link depends on the
addresses held and is not here. -/
def NoPeer : addresses.Address → Prop
  | .V4 a => (∀ o ∈ a.val, o = 0#u8) ∨ (∀ o ∈ a.val, o = 255#u8) ∨ ∃ o, a.val[0]? = some o ∧ 224 ≤ o.val ∧ o.val < 240
  | .V6 a => (∀ o ∈ a.val, o = 0#u8) ∨ a.val[0]? = some 255#u8

/-- Whether an IPv4 address is in a network. -/
def Covers (cidr : fictionet_core.addresses.Cidr) (a : Std.Array U8 4#usize) : Prop :=
  ∃ net, cidr.address = .V4 net ∧ (core.num.U32.from_be_bytes net).val / 2 ^ (32 - cidr.length.val) =
    (core.num.U32.from_be_bytes a).val / 2 ^ (32 - cidr.length.val)

/-- 169.254.0.0/16, which every link has (RFC 3927 2.1). -/
def LinkLocal (a : Std.Array U8 4#usize) : Prop := (core.num.U32.from_be_bytes a).val / 2 ^ 16 = 169 * 256 + 254

/-- An IPv4 remote the network has no way to from `source`: it is in the network of no address held and of no route set,
and neither end is link-local. A packet with a link-local end goes "directly to its destination on the same physical
link" (RFC 3927 2.6.2). -/
def NoWay {p : PublicProfile} (n : NetOf p) : addresses.Address → addresses.Address → Prop
  | .V4 source, .V4 a => ∃ held routes, iface.InterfaceOf.ip_addrs p.link.mem n.iface.core = ok held ∧
      iface.InterfaceOf.routes p.link.mem n.iface.core = ok routes ∧ (∀ c ∈ held.val, ¬ Covers c a) ∧
      (∀ route ∈ routes.val, ¬ Covers route.cidr a) ∧ ¬ LinkLocal source ∧ ¬ LinkLocal a
  | _, _ => False

/-- The host has no name left for a connection: it gave 2^64 - 1. -/
def NoNames {p : PublicProfile} (n : NetOf p) : Prop :=
  fictionet_layer_tcp.stream.Tcp.names_left p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host = ok false

/-- The address no host has: 0.0.0.0 or `::`. -/
def Unspecified : addresses.Address → Prop
  | .V4 a => ∀ o ∈ a.val, o = 0#u8
  | .V6 a => ∀ o ∈ a.val, o = 0#u8

/-- What an answer of a call that opens a socket means, on a network the program reached, whatever its options. -/
structure OpensMeet (calls : OpenCalls) : Prop where
  /-- "Passive open": the connection is in LISTEN when the call answers. -/
  listens : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {options : TcpOptions} {named : ListenEnd} {listener : TcpListener}, Reached n → into.into at_ = ok named →
    calls.listenWith p into n at_ options = ok (.Ok listener, left) →
      named.port ≠ 0#u16 ∧ ¬ NoHops options ∧ listener.listening.local = named ∧
      listener.listening.options = options ∧
      ∃ h, listener.listening.row = some h ∧ NoTcp n h ∧
        TcpIs left h fun s => s.state = .Listen ∧ s.listen = named
  listenRefuses : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {options : TcpOptions} {named : ListenEnd} {e : ListenError}, Reached n → into.into at_ = ok named →
    calls.listenWith p into n at_ options = ok (.Err e, left) →
      e = .Full ∨ (e = .InvalidOption ∧ NoHops options) ∨ (e = .Unaddressable ∧ (named.port = 0#u16 ∨ NoNames n))
  /-- "Active open": the connection is in SYN-SENT when the call answers, between the ends the program
  named. The network picks what it left open, and never port 0. -/
  connects : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n left : NetOf p} {to_ : T} {from_ : S} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd} {stream : TcpStream}, Reached n → toRemote.into to_ = ok remote →
    toLocal.into from_ = ok named →
    calls.connectWith p toRemote toLocal n to_ from_ options = ok (.Ok stream, left) →
      remote.port ≠ 0#u16 ∧ ¬ NoHops options ∧ ¬ NoPeer remote.address ∧ NoTcp n stream.h ∧
      TcpIs left stream.h fun s => s.state = .SynSent ∧ s.remote = some remote ∧
        ∃ here, s.local = some here ∧ ¬ NoWay n here.address remote.address ∧ here.port ≠ 0#u16 ∧
          (∀ port, named.port = .Number port → here.port = port) ∧
          ∀ a, named.address = some a → here.address = a
  /-- `InvalidOption` is for a hop limit of 0, and such a limit gets no other refusal but `Full`. -/
  connectRefuses : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n left : NetOf p} {to_ : T} {from_ : S} {options : TcpOptions}
    {e : ConnectError}, Reached n → calls.connectWith p toRemote toLocal n to_ from_ options = ok (.Err e, left) →
      (e = .InvalidOption → NoHops options) ∧ (NoHops options → e = .Full ∨ e = .InvalidOption)
  /-- A refused `connect` leaves the network with what was set since the last poll in force, and nothing else: no socket is
  ended, no datagram dropped, and no frame or time taken. -/
  connectLeaves : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n left : NetOf p} {to_ : T} {from_ : S} {options : TcpOptions}
    {e : ConnectError}, Reached n → calls.connectWith p toRemote toLocal n to_ from_ options = ok (.Err e, left) →
      ∃ asked, routed n = ok asked ∧ RoutesPut n asked ∧ RowTried asked left
  /-- A bind to 0.0.0.0 or `::`, if it is taken, may be shown as one to every address: whether it must be
  taken is open. -/
  binds : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n left : NetOf p} {at_ : T}
    {options : UdpOptions} {named : LocalEnd} {socket : BoundSocket}, Reached n → into.into at_ = ok named →
    calls.bindUdpWith p into n at_ options = ok (.Ok socket, left) →
      options.hop_limit ≠ some 0#u8 ∧ NoUdp n socket.h ∧
      UdpIs left socket.h fun s => s.is_open = true ∧ s.endpoint.port ≠ 0#u16 ∧
        (∀ port, named.port = .Number port → s.endpoint.port = port) ∧
        (s.endpoint.address = named.address ∨
          s.endpoint.address = none ∧ ∃ a, named.address = some a ∧ Unspecified a)
  /-- The same of `bind_udp`. -/
  bindRefuses : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n left : NetOf p} {at_ : T}
    {options : UdpOptions} {e : BindError}, Reached n → calls.bindUdpWith p into n at_ options = ok (.Err e, left) →
      (e = .InvalidOption → options.hop_limit = some 0#u8) ∧
        (options.hop_limit = some 0#u8 → e = .Full ∨ e = .InvalidOption)
  /-- A port given as 0 is refused, as `listenRefuses` says of a listener. `connectRefuses` and `bindRefuses` say when it
  is `InvalidOption`, and `RefusalsMeet` when `Full`. -/
  connectNoPort : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd}, AddressesSet p → Reached n → toRemote.into to_ = ok remote →
    toLocal.into from_ = ok named → named.port = .Number 0#u16 →
    ∃ e left, calls.connectWith p toRemote toLocal n to_ from_ options = ok (.Err e, left) ∧
      (e = .Full ∨ e = .InvalidOption ∨ e = .Unaddressable)
  bindNoPort : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n : NetOf p} {at_ : T}
    {options : UdpOptions} {named : LocalEnd}, Reached n → into.into at_ = ok named → named.port = .Number 0#u16 →
    ∃ e left, calls.bindUdpWith p into n at_ options = ok (.Err e, left) ∧
      (e = .Full ∨ e = .InvalidOption ∨ e = .Unaddressable)
  /-- The calls return. `AddressesSet` is of memory that a program gives the sockets itself: its own
  `UdpMemory::set_addresses` returns, for `connect` and `bind_udp` write the interface's addresses there. The memories of
  this crate, on the heap and borrowed, meet it: `addressesSet_owned` and `addressesSet_borrowed`. -/
  listenReturns : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n : NetOf p} {at_ : T}
    {options : TcpOptions} {named : ListenEnd}, Reached n → into.into at_ = ok named →
    ∃ answer, calls.listenWith p into n at_ options = ok answer
  connectReturns : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd},
    AddressesSet p → Reached n → toRemote.into to_ = ok remote → toLocal.into from_ = ok named → named.port ≠ .Any →
    ∃ answer, calls.connectWith p toRemote toLocal n to_ from_ options = ok answer
  /-- With `Any` too, when the stack chooses the port. -/
  connectDrawsReturns : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd},
    AddressesSet p → ReachedInConnects n (2 ^ 68) → toRemote.into to_ = ok remote → toLocal.into from_ = ok named →
    ∃ answer, calls.connectWith p toRemote toLocal n to_ from_ options = ok answer
  bindReturns : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n : NetOf p} {at_ : T}
    {options : UdpOptions} {named : LocalEnd}, AddressesSet p → Reached n → into.into at_ = ok named →
    ∃ answer, calls.bindUdpWith p into n at_ options = ok answer

/-! ## What a refusal leaves -/

section

variable {p : PublicProfile}

/-- The entries of the two tables. -/
def TcpEntries (n : NetOf p) (entries : Slice sockets.TcpEntry) : Prop :=
  p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref n.sockets.tcp.entries = ok entries
def UdpEntries (n : NetOf p) (entries : Slice sockets.UdpEntry) : Prop :=
  p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref n.sockets.udp.entries = ok entries

/-- A row is free, and can be used once more. -/
def TcpRoom (n : NetOf p) : Prop := ∃ entries e, TcpEntries n entries ∧ e ∈ entries.val ∧ e.state = .Free ∧
  e.generation < core.num.U32.MAX
def UdpRoom (n : NetOf p) : Prop := ∃ entries e, UdpEntries n entries ∧ e ∈ entries.val ∧ e.state = .Free ∧
  e.generation < core.num.U32.MAX

/-- Row `r` of the TCP layer has no connection and owes none anything: it is CLOSED, no OPEN names it, it holds
no reset to send and no report to give. -/
def Unopened (n : NetOf p) (r : Nat) : Prop :=
  ∃ (i : Usize) (row : fictionet_layer_tcp.conn.Conn _ _), i.val = r ∧
    p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      n.sockets.tcp.host.rows i = ok (some row) ∧
    row.generation = 0#u64 ∧ row.incarnation.state = .Closed ∧ row.reset = .None ∧ row.reports.pending = false

/-- One row was used and is free again, a generation on, with nothing owed behind it; every other row has
the state, tag and generation it had. Of UDP only the first and the rows that sockets have are said. A UDP row whose closed socket had datagrams left may have been the one, since they may have gone. -/
structure TcpFreed (n left : NetOf p) : Prop where
  row : ∃ (before after : Slice sockets.TcpEntry) (r : Nat) (old new : sockets.TcpEntry),
    TcpEntries n before ∧ TcpEntries left after ∧ before.val[r]? = some old ∧ after.val[r]? = some new ∧ old.state = .Free ∧ new.state = .Free ∧ new.generation.val = old.generation.val + 1 ∧
    Unopened left r ∧ ∀ (i : Nat) e, i ≠ r → before.val[i]? = some e →
      ∃ e', after.val[i]? = some e' ∧ e'.state = e.state ∧ e'.tag = e.tag ∧ e'.generation = e.generation
  noReset : left.sockets.tcp.host.owed_len = n.sockets.tcp.host.owed_len
structure UdpFreed (n left : NetOf p) : Prop where
  row : ∃ (before after : Slice sockets.UdpEntry) (r : Nat) (old new : sockets.UdpEntry),
    UdpEntries n before ∧ UdpEntries left after ∧ before.val[r]? = some old ∧ after.val[r]? = some new ∧ old.state ≠ .Named ∧ new.state = .Free ∧ new.generation.val = old.generation.val + 1 ∧
    ∀ (i : Nat) e, before.val[i]? = some e → e.state = .Named →
      ∃ e', after.val[i]? = some e' ∧ e'.state = .Named ∧ e'.tag = e.tag

end

/-- "The row is free again then", and "`Full` when no row is free". -/
structure RefusalsMeet (calls : OpenCalls) : Prop where
  listen : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {options : TcpOptions} {e : ListenError},
    Reached n → calls.listenWith p into n at_ options = ok (.Err e, left) →
      (e ≠ .Full → TcpFreed n left) ∧ (e = .Full → ¬ TcpRoom n)
  connect : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n left : NetOf p} {to_ : T} {from_ : S} {options : TcpOptions}
    {e : ConnectError} {asked : NetOf p}, Reached n → routed n = ok asked →
    calls.connectWith p toRemote toLocal n to_ from_ options = ok (.Err e, left) →
      (e ≠ .Full → TcpFreed asked left) ∧ (e = .Full → ¬ TcpRoom asked)
  bindUdp : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n left : NetOf p} {at_ : T}
    {options : UdpOptions} {e : BindError},
    Reached n → calls.bindUdpWith p into n at_ options = ok (.Err e, left) →
      (e ≠ .Full → UdpFreed n left) ∧ (e = .Full → ¬ UdpRoom n)

/-- The statement, for the calls `calls`. -/
def OpenCallsMeet (calls : OpenCalls) : Prop := RunsMeet calls ∧ OpensMeet calls ∧ RefusalsMeet calls

/-- The calls that run. -/
def OpenCallsAreTheStacks : Prop := OpenCallsMeet nativeOpens

end NetAccept
