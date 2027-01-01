import NetProofs.Acceptance.Options
import NetProofs.Acceptance.RefusedConnect
import NetProofs.Acceptance.RoutesPut
import NetProofs.Acceptance.SocketCalls
import NetProofs.Acceptance.SocketMemory
import StackProofs.Acceptance.Reads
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
* `OpensMeet`: on a network the program reached, what an answer means. A listener has as many sockets as its backlog, each in
  LISTEN on the endpoint named; a stream is in SYN-SENT to the remote named (RFC 9293 3.10.1), a UDP socket bound to
  the endpoint named. Its handle named no socket before. Each socket has buffers of the sizes asked for (`SocketMemory.lean`)
  and reads back the options it was opened with. A program that leaves the port to the network says so with
  `LocalPort::Any`, and a port given as 0 is refused by all three calls. `connect` never answers Ok for a remote no
  connection can have or an IPv4 one the network has no way to. A refused call leaves all sockets, all that waits to
  be sent and the clock as they were (`RefusedConnect.lean`).
* `RefusalsMeet`: each row that a refused call used is free again, and every other row has the state, tag and generation it
  had. No call answers `Full` while as many rows as it needs are free and have memory enough, but for `listen` when TCP has
  no name left for a connection. The TCP layer's row under a free one is CLOSED and unnamed and holds no reset and no
  report, and no reset waits in the layer that did not wait before the call.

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
open StackAccept (SameOptions TcpMisfit UdpBuffersFit)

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
  /-- With how many clients can wait. -/
  listen : ∀ (p : PublicProfile) {T : Type}, core.convert.Into T ListenEnd → NetOf p → T → Usize → TcpBuffers →
    TcpOptions → Result (SocketAnswer TcpListener ListenError × NetOf p)
  connect : ∀ (p : PublicProfile) {T S : Type}, core.convert.Into T RemoteEnd → core.convert.Into S LocalEnd →
    NetOf p → T → S → TcpBuffers → TcpOptions → Result (SocketAnswer TcpStream ConnectError × NetOf p)
  bindUdp : ∀ (p : PublicProfile) {T : Type}, core.convert.Into T LocalEnd → NetOf p → T → UdpBuffers → UdpOptions →
    Result (SocketAnswer BoundSocket BindError × NetOf p)
  accept : ∀ p : PublicProfile, NetOf p → TcpListener →
    Result (SocketAnswer (Option TcpStream) sockets.listener.AcceptError × NetOf p × TcpListener)
  closeStream : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketGives Unit TcpStream Dead × NetOf p)
  closeListener : ∀ p : PublicProfile, NetOf p → TcpListener → Result (SocketGives Unit TcpListener Dead × NetOf p)
  closeUdp : ∀ p : PublicProfile, NetOf p → BoundSocket → Result (SocketGives Unit BoundSocket Dead × NetOf p)
  closeBroadcast : ∀ p : PublicProfile, NetOf p → BroadcastSocket → Result (SocketGives Unit BroadcastSocket Dead × NetOf p)

/-- The ones that run. -/
def nativeOpens : OpenCalls where
  listen p := fictionet_net.net.Net.listen p.tcp p.udp p.link.mem p.ip.mem
  connect p := fictionet_net.net.Net.connect p.tcp p.udp p.link.mem p.ip.mem
  bindUdp p := fictionet_net.net.Net.bind_udp p.tcp p.udp p.link.mem p.ip.mem
  accept p := fictionet_net.net.Net.accept p.tcp p.udp p.link.mem p.ip.mem
  closeStream p := fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
    fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesSocket
  closeListener p := fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
    fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesSocket
  closeUdp p := fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
    fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesSocket
  closeBroadcast p := fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
    fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesSocket

/-! ## The stack's calls -/

/-- The end as the stack's calls take it, where port 0 asks for a free one. A program asks for that with `Any`; the 0
it gives as a number is no port. -/
def forStack (named : LocalEnd) : Option ListenEnd :=
  match named.port with
  | .Any => some { address := named.address, port := 0#u16 }
  | .Number port => if port = 0#u16 then none else some { address := named.address, port }

/-! Net's name for each refusal of the stack. The row of `connect` and of `bind_udp` is the call's own, just added and
CLOSED, so the stack has no cause to say `InvalidHandle`, nor `bind_udp` to say `InvalidState`. Net has no case for these
and would give them as `Unaddressable`. -/

def listenRefused : sockets.listener.OpenError → ListenError
  | .Full => .Full
  | .Unaddressable => .Unaddressable
  | .InvalidOption => .InvalidOption

def connectRefused : sockets.tcp.ConnectError → ConnectError
  | .InvalidState => .InvalidState
  | .InvalidHandle | .Unaddressable => .Unaddressable

def bindRefused : sockets.udp.BindError → BindError
  | .InUse => .InUse
  | .NotLocal => .NotLocal
  | .InvalidHandle | .InvalidState | .Unaddressable => .Unaddressable

/-- The stack's answer to an open of `socket` as the program gets it, a refusal under the name `refused` gives it. -/
def opened {S E F : Type} (refused : E → F) (socket : S) : core.result.Result Unit E → SocketAnswer S F
  | .Ok _ => .Ok socket
  | .Err e => .Err (refused e)

section

variable {p : PublicProfile}

def withSockets (n : NetOf p) (sockets : p.Sockets) : NetOf p := { n with sockets }

open Classical in
/-- A TCP socket is a row the stack adds with `buffers` and gives `options`. `opening` is the call that opens it. With no
row the answer is `full`; buffers that no socket can have, for which no row is asked, and options the stack refuses are
`noOption`. When it or `opening` refuses, the row is given up again; what that answers the program is not told. -/
noncomputable def onNewTcp {S E : Type} (full noOption : E) (n : NetOf p) (buffers : TcpBuffers) (options : TcpOptions)
    (opening : NetOf p → sockets.TcpHandle → Result (SocketAnswer S E × NetOf p)) : Result (SocketAnswer S E × NetOf p) :=
  if TcpMisfit buffers then ok (.Err noOption, n) else do
  let (added, ss) ← sockets.SocketSet.add_tcp p.tcp p.udp n.sockets buffers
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

open Classical in
/-- The same for a UDP socket. -/
noncomputable def onNewUdp {S E : Type} (full noOption : E) (n : NetOf p) (buffers : UdpBuffers) (options : UdpOptions)
    (opening : NetOf p → sockets.UdpHandle → Result (SocketAnswer S E × NetOf p)) : Result (SocketAnswer S E × NetOf p) :=
  if ¬ UdpBuffersFit buffers then ok (.Err noOption, n) else do
  let (added, ss) ← sockets.SocketSet.add_udp p.tcp p.udp n.sockets buffers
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

end

/-- Each call is the stack's. -/
structure RunsMeet (calls : OpenCalls) : Prop where
  /-- The stack opens a listener with one call. -/
  listen : ∀ (p : PublicProfile) {T : Type} (into : core.convert.Into T ListenEnd) (n : NetOf p) (at_ : T)
    (backlog : Usize) (buffers : TcpBuffers) (options : TcpOptions), calls.listen p into n at_ backlog buffers options = do
      let named ← into.into at_
      let (answer, ss) ← sockets.listener.SocketSet.listen p.tcp p.udp n.sockets named backlog buffers options
      ok (match answer with
        | .Ok listening => .Ok { listening }
        | .Err e => .Err (listenRefused e), withSockets n ss)
  /-- What `connect` draws, a port, is drawn from the interface's source. A port given as 0 does not get to the stack. -/
  connect : ∀ (p : PublicProfile) {T S : Type} (toRemote : core.convert.Into T RemoteEnd)
    (toLocal : core.convert.Into S LocalEnd) (n : NetOf p) (remote : T) (from_ : S)
    (buffers : TcpBuffers) (options : TcpOptions), calls.connect p toRemote toLocal n remote from_ buffers options = do
      let remote ← toRemote.into remote
      let named ← toLocal.into from_
      onNewTcp .Full .InvalidOption n buffers options fun n h => match forStack named with
        | none => ok (.Err .Unaddressable, n)
        | some named => do
          let (answer, tcp, core) ← sockets.tcp_calls.TcpSockets.connect p.tcp p.link.mem p.ip.mem n.sockets.tcp h n.iface.core remote named
          ok (opened connectRefused { h } answer, { withTcp n tcp with iface := { core } })
  bindUdp : ∀ (p : PublicProfile) {T : Type} (into : core.convert.Into T LocalEnd) (n : NetOf p) (at_ : T)
    (buffers : UdpBuffers) (options : UdpOptions), calls.bindUdp p into n at_ buffers options = do
      let named ← into.into at_
      onNewUdp .Full .InvalidOption n buffers options fun n h => match forStack named with
        | none => ok (.Err .Unaddressable, n)
        | some named => do
          let (answer, ss) ← iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp n.iface.core n.sockets h named
          ok (opened bindRefused { h } answer, withSockets n ss)
  /-- A stream is given only when the stack gives its row; the listener is the one the stack left. -/
  accept : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener), calls.accept p n listener = do
    let (answer, ss, listening) ← sockets.listener.SocketSet.accept p.tcp p.udp n.sockets listener.listening
    ok (told (Option.map fun h => { h }) answer, withSockets n ss, { listening })
  /-- "The FIN goes after the queued data at a later poll": the stack's release, not its removal. -/
  closeStream : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream), calls.closeStream p n stream =
    ends n stream (sockets.SocketSet.release_tcp p.tcp p.udp n.sockets stream.h)
  /-- Each socket of the listener is given up. -/
  closeListener : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener), calls.closeListener p n listener =
    ends n listener (sockets.listener.SocketSet.close_listener p.tcp p.udp n.sockets listener.listening)
  /-- A listener that has no socket has nothing to end. -/
  closeWaiting : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener), listener.listening.first = none →
    calls.closeListener p n listener = ok (.Ok (), n)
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

/-- The socket reads back the options it was opened with. -/
def TcpReads (n : NetOf p) (h : sockets.TcpHandle) (options : TcpOptions) : Prop :=
  ∃ read, sockets.tcp.TcpSockets.options p.tcp n.sockets.tcp h = ok (.Ok read) ∧ SameOptions options read
def UdpReads (n : NetOf p) (h : sockets.UdpHandle) (options : UdpOptions) : Prop :=
  sockets.udp_calls.UdpSockets.options p.udp n.sockets.udp h = ok (.Ok options)

/-- `hs` are all sockets of the listener, in the order in which clients that wait are given out: each names the next. -/
def SocketsOf (n : NetOf p) (listener : TcpListener) (hs : List sockets.TcpHandle) : Prop :=
  hs.Nodup ∧ listener.listening.held.val = hs.length ∧ listener.listening.first = hs.head? ∧
    listener.listening.last = hs.getLast? ∧
    ∀ i h, hs[i]? = some h → sockets.tcp_calls.TcpSockets.next_of p.tcp n.sockets.tcp h = ok hs[i + 1]?

end

/-- An address no connection can go to. IPv4: "this host", 0.0.0.0, the limited broadcast, the broadcast address
of the Link-Local prefix, 169.254.255.255 (RFC 3927 2.6.2), and the multicast groups 224.0.0.0/4 (RFC 1122 3.2.1.3 and
4.2.3.10; RFC 1112 4). IPv6: the unspecified address
and the groups ff00::/8 (RFC 4291 2.5.2 and 2.7). The directed broadcast of a link depends on the
addresses held and is not here. -/
def NoPeer : addresses.Address → Prop
  | .V4 a => (∀ o ∈ a.val, o = 0#u8) ∨ (∀ o ∈ a.val, o = 255#u8) ∨
      FictionetSpec.Ip.Host.linkLocalBroadcast4 (RfcFormIpReading.ipWire a.val) = true ∨ ∃ o, a.val[0]? = some o ∧ 224 ≤ o.val ∧ o.val < 240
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
  | .V4 source, .V4 a => ∃ held routes, iface.InterfaceOf.ip_addrs p.link.mem p.ip.mem n.iface.core = ok held ∧
      iface.InterfaceOf.routes p.link.mem p.ip.mem n.iface.core = ok routes ∧ (∀ c ∈ held.val, ¬ Covers c a) ∧
      (∀ route ∈ routes.val, ¬ Covers route.cidr a) ∧ ¬ LinkLocal source ∧ ¬ LinkLocal a
  | _, _ => False

/-- The host has no name left for a connection: it gave 2^64 - 1. -/
def NoNames {p : PublicProfile} (n : NetOf p) : Prop :=
  fictionet_layer_tcp.stream.Tcp.names_left p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host = ok false

/-- The address no host has: 0.0.0.0 or `::`. -/
def Unspecified : addresses.Address → Prop
  | .V4 a => ∀ o ∈ a.val, o = 0#u8
  | .V6 a => ∀ o ∈ a.val, o = 0#u8

/-- No listener can be so: no client could wait, a socket can't have the buffers, or the hop limit is 0. -/
def NoListener (backlog : Usize) (buffers : TcpBuffers) (options : TcpOptions) : Prop :=
  backlog = 0#usize ∨ TcpMisfit buffers ∨ NoHops options

/-- What an answer of a call that opens a socket means, on a network the program reached, whatever its options. -/
structure OpensMeet (calls : OpenCalls) : Prop where
  /-- "Passive open": each connection that can come is in LISTEN when the call answers. -/
  listens : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {backlog : Usize} {buffers : TcpBuffers} {options : TcpOptions} {named : ListenEnd} {listener : TcpListener},
    Reached n → into.into at_ = ok named → calls.listen p into n at_ backlog buffers options = ok (.Ok listener, left) →
      named.port ≠ 0#u16 ∧ ¬ NoListener backlog buffers options ∧ listener.listening.backlog = backlog ∧
      listener.listening.local = named ∧ listener.listening.buffers = buffers ∧ listener.listening.options = options ∧
      ∃ hs, SocketsOf left listener hs ∧ hs.length = backlog.val ∧ TcpPicked n buffers (hs.map (·.row.val)) ∧
        ∀ h ∈ hs, NoTcp n h ∧ TcpIs left h (fun s => s.state = .Listen ∧ s.listen = named) ∧
          TcpHas left h.row.val buffers ∧ TcpReads left h options
  /-- When it is `Full`, `RefusalsMeet` says. -/
  listenRefuses : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {backlog : Usize} {buffers : TcpBuffers} {options : TcpOptions} {named : ListenEnd} {e : ListenError},
    Reached n → into.into at_ = ok named → calls.listen p into n at_ backlog buffers options = ok (.Err e, left) →
      match e with
      | .InvalidOption => NoListener backlog buffers options
      | .Unaddressable => ¬ NoListener backlog buffers options ∧ named.port = 0#u16
      | .Full => ¬ NoListener backlog buffers options ∧ named.port ≠ 0#u16
  /-- A refused `listen` leaves the network as it was but for the rows it tried. -/
  listenLeaves : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {backlog : Usize} {buffers : TcpBuffers} {options : TcpOptions} {e : ListenError},
    Reached n → calls.listen p into n at_ backlog buffers options = ok (.Err e, left) → RowsTried n left
  /-- "Active open": the connection is in SYN-SENT when the call answers, between the ends the program
  named. The network picks what it left open, and never port 0. The way is by the routes in force, which `NoWay` reads
  when none wait (`routed n = ok n`): on a network that the calls of `Net` made none ever do (`ListsMeet.noneWait`). -/
  connects : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n left : NetOf p} {to_ : T} {from_ : S} {buffers : TcpBuffers} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd} {stream : TcpStream}, Reached n → toRemote.into to_ = ok remote →
    toLocal.into from_ = ok named →
    calls.connect p toRemote toLocal n to_ from_ buffers options = ok (.Ok stream, left) →
      remote.port ≠ 0#u16 ∧ ¬ NoHops options ∧ ¬ TcpMisfit buffers ∧ ¬ NoPeer remote.address ∧ NoTcp n stream.h ∧
      TcpPicked n buffers [stream.h.row.val] ∧ TcpHas left stream.h.row.val buffers ∧ TcpReads left stream.h options ∧
      TcpIs left stream.h fun s => s.state = .SynSent ∧ s.remote = some remote ∧
        ∃ here, s.local = some here ∧ (routed n = ok n → ¬ NoWay n here.address remote.address) ∧ here.port ≠ 0#u16 ∧
          (∀ port, named.port = .Number port → here.port = port) ∧
          ∀ a, named.address = some a → here.address = a
  /-- `InvalidOption` is for a hop limit of 0, which gets no other refusal but `Full`, and for buffers that no socket can
  have, which get no other. -/
  connectRefuses : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n left : NetOf p} {to_ : T} {from_ : S} {buffers : TcpBuffers}
    {options : TcpOptions} {e : ConnectError}, Reached n → calls.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left) →
      (e = .InvalidOption → NoHops options ∨ TcpMisfit buffers) ∧ (NoHops options → e = .Full ∨ e = .InvalidOption) ∧
        (TcpMisfit buffers → e = .InvalidOption)
  /-- A refused `connect` leaves the network as it was but for the row it tried: no socket is ended, no datagram dropped, and
  no frame or time taken. -/
  connectLeaves : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n left : NetOf p} {to_ : T} {from_ : S} {buffers : TcpBuffers}
    {options : TcpOptions} {e : ConnectError}, Reached n → calls.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left) →
      RowsTried n left
  /-- A bind to 0.0.0.0 or `::`, if it is taken, may be shown as one to every address: whether it must be
  taken is open. -/
  binds : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n left : NetOf p} {at_ : T}
    {buffers : UdpBuffers} {options : UdpOptions} {named : LocalEnd} {socket : BoundSocket}, Reached n →
    MadeByNew options.ip_options → into.into at_ = ok named →
    calls.bindUdp p into n at_ buffers options = ok (.Ok socket, left) →
      options.hop_limit ≠ some 0#u8 ∧ UdpBuffersFit buffers ∧ NoUdp n socket.h ∧
      UdpPicked n buffers socket.h.row.val ∧ UdpHas left socket.h.row.val buffers ∧ UdpReads left socket.h options ∧
      UdpIs left socket.h fun s => s.is_open = true ∧ s.endpoint.port ≠ 0#u16 ∧
        (∀ port, named.port = .Number port → s.endpoint.port = port) ∧
        (s.endpoint.address = named.address ∨
          s.endpoint.address = none ∧ ∃ a, named.address = some a ∧ Unspecified a)
  /-- The same of `bind_udp`. -/
  bindRefuses : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n left : NetOf p} {at_ : T}
    {buffers : UdpBuffers} {options : UdpOptions} {e : BindError}, Reached n → MadeByNew options.ip_options →
    calls.bindUdp p into n at_ buffers options = ok (.Err e, left) →
      (e = .InvalidOption → options.hop_limit = some 0#u8 ∨ ¬ UdpBuffersFit buffers) ∧
        (options.hop_limit = some 0#u8 → e = .Full ∨ e = .InvalidOption) ∧ (¬ UdpBuffersFit buffers → e = .InvalidOption)
  /-- A refused `bind_udp` leaves the network as it was but for the row it tried. -/
  bindLeaves : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n left : NetOf p} {at_ : T}
    {buffers : UdpBuffers} {options : UdpOptions} {e : BindError},
    Reached n → MadeByNew options.ip_options → calls.bindUdp p into n at_ buffers options = ok (.Err e, left) →
      UdpRowTried n left
  /-- A port given as 0 is refused, as `listenRefuses` says of a listener. `connectRefuses` and `bindRefuses` say when it
  is `InvalidOption`, and `RefusalsMeet` when `Full`. -/
  connectNoPort : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {buffers : TcpBuffers} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd}, Reached n → toRemote.into to_ = ok remote →
    toLocal.into from_ = ok named → named.port = .Number 0#u16 →
    ∃ e left, calls.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left) ∧
      (e = .Full ∨ e = .InvalidOption ∨ e = .Unaddressable)
  bindNoPort : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n : NetOf p} {at_ : T}
    {buffers : UdpBuffers} {options : UdpOptions} {named : LocalEnd}, Reached n →
    MadeByNew options.ip_options → into.into at_ = ok named → named.port = .Number 0#u16 →
    ∃ e left, calls.bindUdp p into n at_ buffers options = ok (.Err e, left) ∧
      (e = .Full ∨ e = .InvalidOption ∨ e = .Unaddressable)
  /-- The calls return. `AddressesSet` is of memory that a program gives the sockets itself: its own
  `UdpMemory::set_addresses` returns, for `bind_udp` writes the interface's addresses there. The memories of
  this crate, on the heap and borrowed, meet it: `addressesSet_owned` and `addressesSet_borrowed`. -/
  listenReturns : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n : NetOf p} {at_ : T}
    {backlog : Usize} {buffers : TcpBuffers} {options : TcpOptions} {named : ListenEnd}, Reached n → into.into at_ = ok named →
    ∃ answer, calls.listen p into n at_ backlog buffers options = ok answer
  connectReturns : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {buffers : TcpBuffers} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd},
    Reached n → toRemote.into to_ = ok remote → toLocal.into from_ = ok named → named.port ≠ .Any →
    ∃ answer, calls.connect p toRemote toLocal n to_ from_ buffers options = ok answer
  /-- With `Any` too, when the stack chooses the port. -/
  connectDrawsReturns : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {buffers : TcpBuffers} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd},
    ReachedInConnects n (2 ^ 68) → toRemote.into to_ = ok remote → toLocal.into from_ = ok named →
    ∃ answer, calls.connect p toRemote toLocal n to_ from_ buffers options = ok answer
  bindReturns : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n : NetOf p} {at_ : T}
    {buffers : UdpBuffers} {options : UdpOptions} {named : LocalEnd}, AddressesSet p → Reached n →
    MadeByNew options.ip_options → into.into at_ = ok named →
    ∃ answer, calls.bindUdp p into n at_ buffers options = ok answer

/-! ## What a refusal leaves -/

section

variable {p : PublicProfile}

/-- Row `r` of the TCP layer has no connection and owes none anything: it is CLOSED, no OPEN names it, it holds
no reset to send and no report to give. -/
def Unopened (n : NetOf p) (r : Nat) : Prop :=
  ∃ (i : Usize) (row : fictionet_layer_tcp.conn.Conn _ _), i.val = r ∧
    p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      n.sockets.tcp.host.rows i = ok (some row) ∧
    row.generation = 0#u64 ∧ row.incarnation.state = .Closed ∧ row.reset = .None ∧ row.reports.pending = false

/-- One row was used and is free again, a generation on, with nothing owed behind it; every other row has
the state, tag and generation it had. Where the table of the sockets grew for the call, the row is the new one, at its
end, and it was an empty one. -/
structure TcpFreed (n left : NetOf p) : Prop where
  row : ∃ (before after : Slice sockets.TcpEntry) (r : Nat) (old new : sockets.TcpEntry),
    TcpEntries n before ∧ TcpEntries left after ∧ r ≤ before.val.length ∧ before.val[r]?.getD .EMPTY = old ∧
    after.val[r]? = some new ∧ old.state = .Free ∧ new.state = .Free ∧ new.generation.val = old.generation.val + 1 ∧
    Unopened left r ∧ ∀ (i : Nat) e, i ≠ r → before.val[i]? = some e →
      ∃ e', after.val[i]? = some e' ∧ e'.state = e.state ∧ e'.tag = e.tag ∧ e'.generation = e.generation
  noReset : left.sockets.tcp.host.owed_len = n.sockets.tcp.host.owed_len
/-- Rows were used and are free again, a generation on, with nothing owed behind them; every other row has the state, tag
and generation it had. Where the table of the sockets grew for the call, the new rows are at its end. -/
structure TcpGivenBack (n left : NetOf p) : Prop where
  rows : ∃ before after : Slice sockets.TcpEntry, TcpEntries n before ∧ TcpEntries left after ∧
    before.val.length ≤ after.val.length ∧ ∀ (r : Nat) (new : sockets.TcpEntry), after.val[r]? = some new →
      let old := before.val[r]?.getD .EMPTY
      new.state = old.state ∧ new.tag = old.tag ∧ new.generation = old.generation ∨
        old.state = .Free ∧ new.state = .Free ∧ new.generation.val = old.generation.val + 1 ∧ Unopened left r
  noReset : left.sockets.tcp.host.owed_len = n.sockets.tcp.host.owed_len
/-- What `TcpFreed` says of TCP, of UDP. Only the first and the rows that sockets have are said: a UDP row whose closed socket had datagrams
left may have been the one, since they may have gone. -/
structure UdpFreed (n left : NetOf p) : Prop where
  row : ∃ (before after : Slice sockets.UdpEntry) (r : Nat) (old new : sockets.UdpEntry),
    UdpEntries n before ∧ UdpEntries left after ∧ r ≤ before.val.length ∧ before.val[r]?.getD .EMPTY = old ∧
    after.val[r]? = some new ∧ old.state ≠ .Named ∧ new.state = .Free ∧
    new.generation.val = old.generation.val + 1 ∧
    ∀ (i : Nat) e, before.val[i]? = some e → e.state = .Named →
      ∃ e', after.val[i]? = some e' ∧ e'.state = .Named ∧ e'.tag = e.tag

end

/-- "The row is free again then", and "`Full` when no row is free" that has memory enough. On a heap a free row has no
memory (`MemoryGoesBack`, `QueuesGoBack`), so this asks nothing of a `Full` there: `ConnectionsGrow` and `BindGrows` say
when it may come. -/
structure RefusalsMeet (calls : OpenCalls) : Prop where
  /-- A name that TCP gave a connection does not come back, so the names that lack are those that lack after the call. -/
  listen : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T}
    {backlog : Usize} {buffers : TcpBuffers} {options : TcpOptions} {e : ListenError},
    Reached n → calls.listen p into n at_ backlog buffers options = ok (.Err e, left) →
      (e ≠ .Full → left = n) ∧
      (e = .Full → TcpGivenBack n left ∧ (¬ TcpRoom n buffers backlog.val ∨ NoNames left))
  /-- For buffers that no socket can have it asks for no row. -/
  connect : ∀ {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n left : NetOf p} {to_ : T} {from_ : S} {buffers : TcpBuffers}
    {options : TcpOptions} {e : ConnectError}, Reached n →
    calls.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left) →
      (TcpMisfit buffers → left = n) ∧ (¬ TcpMisfit buffers → e ≠ .Full → TcpFreed n left) ∧
        (e = .Full → ¬ TcpRoom n buffers 1)
  bindUdp : ∀ {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n left : NetOf p} {at_ : T}
    {buffers : UdpBuffers} {options : UdpOptions} {e : BindError},
    Reached n → MadeByNew options.ip_options → calls.bindUdp p into n at_ buffers options = ok (.Err e, left) →
      (¬ UdpBuffersFit buffers → left = n) ∧ (UdpBuffersFit buffers → e ≠ .Full → UdpFreed n left) ∧
        (e = .Full → ¬ UdpRoom n buffers)

/-- The statement, for the calls `calls`. -/
def OpenCallsMeet (calls : OpenCalls) : Prop := RunsMeet calls ∧ OpensMeet calls ∧ RefusalsMeet calls

/-- The calls that run. -/
def OpenCallsAreTheStacks : Prop := OpenCallsMeet nativeOpens

end NetAccept
