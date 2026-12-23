import NetProofs.Lemmas.Calls.Base
import NetProofs.Lemmas.Calls.Endpoints
import NetProofs.Lemmas.Calls.References
import NetProofs.Lemmas.Calls.ShownList

/-! # What a program reads and sets of a socket

`SocketCallsMeet` says of each call that reads a socket, sets its options, ends it or starts and ends
its search for an address: it is the call of the stack its documentation names, on this socket, with
the program's arguments; the program gets the stack's answer, an error under net's name for it; and
nothing else of the network changes. Each clause is an equation, so the call also returns whenever the
stack's does; a premise only says which handle the socket has, and each socket has one.

The calls that move octets are in `DataCalls.lean`; the ones that open a socket, `close` and `accept` in `OpenCalls.lean`.

A line like `net.tcp(stream).status()` is two calls of the crate, joined here as Rust joins them. The
table is reached through a reference; `sharedRef` and `mutRef` stand for core's `Deref` of one. They
are written by hand and assumed to be what Rust does (`Lemmas/Calls/References.lean`).

Named from the proofs beside the calls: `PublicProfile` and `NetOf` (a network on any memory and device),
and `stackEndpoint`, `givenAddress`, `shownAddress` (the same address in the types of `net` and the stack).

`poll_maintenance` is here too, since no other text has it. Not here: the calls that take a
function (`bind_udp_with` and its kind), which are not translated. After a reset or a timeout that
threw queued octets away `take_abandoned` does not count them: a fault of the stack's call, which this text does
not say. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

abbrev Error := fictionet_net.net.error.Error
abbrev TcpStream := fictionet_net.net.handles.TcpStream
abbrev TcpListener := fictionet_net.net.handles.TcpListener
abbrev BoundUdp := fictionet_net.net.handles.BoundUdp
/-- What a call answers the program. -/
abbrev SocketAnswer (α : Type) := core.result.Result α Error
/-- What a call that takes the socket away answers: the socket comes back with the error. -/
abbrev SocketGives (α S : Type) := core.result.Result α (fictionet_net.net.error.SocketError S)

/-- The calls. The first group reads, the second writes and leaves the network after it. -/
structure SocketCalls where
  tcpStatus : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketAnswer sockets.tcp.TcpStatus)
  tcpOptions : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketAnswer sockets.tcp.TcpOptions)
  udpStatus : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S → Result (SocketAnswer sockets.udp.UdpStatus)
  udpOptions : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S → Result (SocketAnswer sockets.udp.UdpOptions)
  listenerStatus : ∀ p : PublicProfile, NetOf p → TcpListener → Result (SocketAnswer (Option sockets.tcp.TcpStatus))
  isListening : ∀ p : PublicProfile, NetOf p → TcpListener → Result (SocketAnswer Bool)
  listenerOptions : ∀ p : PublicProfile, NetOf p → TcpListener → Result (SocketAnswer sockets.tcp.TcpOptions)
  setTcpOptions : ∀ p : PublicProfile, NetOf p → TcpStream → sockets.tcp.TcpOptions → Result (SocketAnswer Unit × NetOf p)
  shutdown : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketAnswer Unit × NetOf p)
  takeTcpError : ∀ p : PublicProfile, NetOf p → TcpStream →
    Result (SocketAnswer (Option fictionet_interface_datagrams.IcmpMessage) × NetOf p)
  takeAbandoned : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketAnswer U64 × NetOf p)
  setUdpOptions : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S → sockets.udp.UdpOptions →
    Result (SocketAnswer Unit × NetOf p)
  takeUdpError : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S →
    Result (SocketAnswer (Option sockets.udp.UdpError) × NetOf p)
  setListenerOptions : ∀ p : PublicProfile, NetOf p → TcpListener → sockets.tcp.TcpOptions →
    Result (SocketAnswer Unit × NetOf p × TcpListener)
  abortStream : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketGives Unit TcpStream × NetOf p)
  abortListener : ∀ p : PublicProfile, NetOf p → TcpListener → Result (SocketGives Unit TcpListener × NetOf p)
  startBootstrap : ∀ p : PublicProfile, NetOf p → fictionet_net.net.handles.UdpSocket →
    Result (SocketGives fictionet_net.net.handles.BootstrapSocket fictionet_net.net.handles.UdpSocket × NetOf p)
  endBootstrap : ∀ p : PublicProfile, NetOf p → fictionet_net.net.handles.BootstrapSocket →
    Result (SocketGives fictionet_net.net.handles.UdpSocket fictionet_net.net.handles.BootstrapSocket × NetOf p)
  pollMaintenance : ∀ p : PublicProfile, NetOf p → time.Instant → Result (NetOf p)
  metadata : fictionet_net.wire.IpEndpoint → Option fictionet_net.wire.IpAddress →
    Result fictionet_net.net.view.UdpMetadata
  endpoint : fictionet_net.net.view.UdpMetadata → Result fictionet_net.wire.IpEndpoint
  localAddress : fictionet_net.net.view.UdpMetadata → Result (Option fictionet_net.wire.IpAddress)

/-- The ones that run. -/
def nativeSockets : SocketCalls where
  tcpStatus p n stream := do
    let view ← fictionet_net.net.Net.tcp p.tcp p.udp n stream
    fictionet_net.net.view.Tcp.status p.tcp (sharedRef _) view
  tcpOptions p n stream := do
    let view ← fictionet_net.net.Net.tcp p.tcp p.udp n stream
    fictionet_net.net.view.Tcp.options p.tcp (sharedRef _) view
  udpStatus p _ bound n socket := do
    let view ← fictionet_net.net.Net.udp p.tcp p.udp bound n socket
    fictionet_net.net.view.Udp.status p.udp (sharedRef _) view
  udpOptions p _ bound n socket := do
    let view ← fictionet_net.net.Net.udp p.tcp p.udp bound n socket
    fictionet_net.net.view.Udp.options p.udp (sharedRef _) view
  listenerStatus p n listener := do
    let view ← fictionet_net.net.Net.listener p.tcp p.udp n listener
    fictionet_net.net.view.Listener.status p.tcp (sharedRef _) (sharedRef _) view
  isListening p n listener := do
    let view ← fictionet_net.net.Net.listener p.tcp p.udp n listener
    fictionet_net.net.view.Listener.is_listening p.tcp (sharedRef _) (sharedRef _) view
  listenerOptions p n listener := do
    let view ← fictionet_net.net.Net.listener p.tcp p.udp n listener
    fictionet_net.net.view.Listener.options p.tcp (sharedRef _) (sharedRef _) view
  setTcpOptions p n stream options := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view) ← fictionet_net.net.view.Tcp.set_options p.tcp (mutRef _) view options
    ok (answer, back view)
  shutdown p n stream := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view) ← fictionet_net.net.view.Tcp.shutdown p.tcp (mutRef _) view
    ok (answer, back view)
  takeTcpError p n stream := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view) ← fictionet_net.net.view.Tcp.take_error p.tcp (mutRef _) view
    ok (answer, back view)
  takeAbandoned p n stream := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view) ← fictionet_net.net.view.Tcp.take_abandoned p.tcp (mutRef _) view
    ok (answer, back view)
  setUdpOptions p _ bound n socket options := do
    let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
    let (answer, view) ← fictionet_net.net.view.Udp.set_options p.udp
      (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDerefMut _ (mutRef _)) view options
    ok (answer, back view)
  takeUdpError p _ bound n socket := do
    let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
    let (answer, view) ← fictionet_net.net.view.Udp.take_error p.udp
      (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDerefMut _ (mutRef _)) view
    ok (answer, back view)
  setListenerOptions p n listener options := do
    let (view, back) ← fictionet_net.net.Net.listener_mut p.tcp p.udp n listener
    let (answer, view) ← fictionet_net.net.view.Listener.set_options p.tcp (mutRef _) (mutRef _) view options
    ok (answer, back view)
  abortStream p := fictionet_net.net.Net.abort p.tcp p.udp
    fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesTcpSocket
  abortListener p := fictionet_net.net.Net.abort p.tcp p.udp
    fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesTcpSocket
  startBootstrap p := fictionet_net.net.Net.start_bootstrap p.tcp p.udp
  endBootstrap p := fictionet_net.net.Net.end_bootstrap p.tcp p.udp
  pollMaintenance p := fictionet_net.net.Net.poll_maintenance p.tcp p.udp
  metadata := fictionet_net.net.view.UdpMetadata.new
  endpoint := fictionet_net.net.view.UdpMetadata.endpoint
  localAddress := fictionet_net.net.view.UdpMetadata.local_address

/-! ## What they must do -/

/-- What the program gets of a run of the stack. -/
def showing {α β : Type} (run : Result α) (shown : α → β) : Result β := do
  let answer ← run
  ok (shown answer)

/-- The stack's answer as the program gets it: what it gave as `shown` turns it, an error under the
name `called` gives it. -/
def told {α β E : Type} (called : E → Error) (shown : α → β) : core.result.Result α E → SocketAnswer β
  | .Ok given => .Ok (shown given)
  | .Err e => .Err (called e)

/-- The same for a call that takes the socket: an error gives `socket` back. -/
def gives {β E S : Type} (socket : S) (called : E → Error) (made : β) : core.result.Result Unit E → SocketGives β S
  | .Ok _ => .Ok made
  | .Err e => .Err { socket, error := called e }

def dead (_ : sockets.InvalidHandle) : Error := .InvalidHandle

/-- With no connection left it is "error: connection does not exist" (RFC 9293 3.10.4, CLOSED). -/
def closeRefused : sockets.tcp.CloseError → Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState

def tcpOptionRefused : sockets.tcp.OptionsError → Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidOption => .InvalidOption

def udpOptionRefused : sockets.udp.UdpOptionsError → Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidOption => .InvalidOption

def bootstrapRefused : sockets.udp.BootstrapError → Error
  | .InvalidHandle => .InvalidHandle
  | .Refused .NotBound => .NotBound
  | .Refused .NotAnyIpv4 => .NotAnyIpv4
  | .Refused .PortShared => .PortShared
  | .Refused .NotHere => .NotAcquiring

section

variable {p : PublicProfile}

/-- `n` with another TCP table, and with another UDP table. -/
def withTcp (n : NetOf p) (tcp : p.TcpTable) : NetOf p := { n with sockets := { n.sockets with tcp } }
def withUdp (n : NetOf p) (udp : p.UdpTable) : NetOf p := { n with sockets := { n.sockets with udp } }

end

/-- A hop limit of zero is no option: "A host MUST NOT send a datagram with a Time-to-Live (TTL)
value of zero" (RFC 1122 3.2.1.7). -/
def NoHops (options : sockets.tcp.TcpOptions) : Prop := options.hop_limit = some 0#u8

instance (options : sockets.tcp.TcpOptions) : Decidable (NoHops options) := by unfold NoHops; infer_instance

/-- Whether a socket takes connections: in LISTEN, or in SYN-RECEIVED, where one is on its way. -/
def takes : sockets.tcp.State → Bool
  | .Listen | .SynReceived => true
  | _ => false

/-- What the reads answer. -/
structure ReadsMeet (calls : SocketCalls) : Prop where
  tcpStatus : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream),
    calls.tcpStatus p n stream = showing (sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp stream.h) (told dead id)
  tcpOptions : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream),
    calls.tcpOptions p n stream = showing (sockets.tcp.TcpSockets.options p.tcp n.sockets.tcp stream.h) (told dead id)
  udpStatus : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle),
    bound.privateUdpInst.handle socket () = ok h →
      calls.udpStatus p bound n socket = showing (sockets.udp_calls.UdpSockets.status p.udp n.sockets.udp h) (told dead id)
  udpOptions : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle),
    bound.privateUdpInst.handle socket () = ok h →
      calls.udpOptions p bound n socket = showing (sockets.udp_calls.UdpSockets.options p.udp n.sockets.udp h) (told dead id)
  /-- A listener that waits for a free row has no status, and takes nothing. -/
  waiting : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener), listener.listening.row = none →
    calls.listenerStatus p n listener = ok (.Ok none) ∧ calls.isListening p n listener = ok (.Ok false) ∧
      calls.listenerOptions p n listener = ok (.Ok listener.listening.options)
  listenerStatus : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle),
    listener.listening.row = some h → calls.listenerStatus p n listener =
      showing (sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h) (told dead some)
  isListening : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle),
    listener.listening.row = some h → calls.isListening p n listener =
      showing (sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h) (told dead (takes ·.state))
  /-- The options every connection starts with, which the listener keeps. -/
  listenerOptions : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle),
    listener.listening.row = some h → calls.listenerOptions p n listener =
      showing (sockets.tcp.TcpSockets.options p.tcp n.sockets.tcp h) (told dead fun _ => listener.listening.options)

/-- What the other calls answer and leave. -/
structure ChangesMeet (calls : SocketCalls) : Prop where
  setTcpOptions : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream) (options : sockets.tcp.TcpOptions),
    calls.setTcpOptions p n stream options = do
      let (answer, tcp) ← sockets.tcp.TcpSockets.set_options p.tcp n.sockets.tcp stream.h options
      ok (told tcpOptionRefused id answer, withTcp n tcp)
  /-- "shutdown" is the CLOSE of RFC 9293 3.10.4: no more is sent, and what comes is still read. -/
  shutdown : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream), calls.shutdown p n stream = do
    let (answer, tcp) ← sockets.tcp_calls.TcpSockets.close p.tcp n.sockets.tcp stream.h
    ok (told closeRefused id answer, withTcp n tcp)
  takeTcpError : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream), calls.takeTcpError p n stream = do
    let (answer, tcp) ← sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp n.sockets.tcp stream.h
    ok (told dead id answer, withTcp n tcp)
  takeAbandoned : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream), calls.takeAbandoned p n stream = do
    let (answer, tcp) ← sockets.tcp_calls.TcpSockets.take_abandoned p.tcp n.sockets.tcp stream.h
    ok (told dead id answer, withTcp n tcp)
  setUdpOptions : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S)
    (h : sockets.UdpHandle) (options : sockets.udp.UdpOptions), bound.privateUdpInst.handle socket () = ok h →
      calls.setUdpOptions p bound n socket options = do
        let (answer, udp) ← sockets.udp_calls.UdpSockets.set_options p.udp n.sockets.udp h options
        ok (told udpOptionRefused id answer, withUdp n udp)
  takeUdpError : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S)
    (h : sockets.UdpHandle), bound.privateUdpInst.handle socket () = ok h → calls.takeUdpError p bound n socket = do
      let (answer, udp) ← sockets.udp_calls.UdpSockets.take_error p.udp n.sockets.udp h
      ok (told dead id answer, withUdp n udp)
  /-- A listener with no row has only its own options to change. -/
  setWaitingOptions : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (options : sockets.tcp.TcpOptions),
    listener.listening.row = none → calls.setListenerOptions p n listener options =
      if NoHops options then ok (.Err .InvalidOption, n, listener)
      else ok (.Ok (), n, { listening := { listener.listening with options } })
  /-- One with a row changes both, or on a refusal neither. -/
  setListenerOptions : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle)
    (options : sockets.tcp.TcpOptions), listener.listening.row = some h →
      calls.setListenerOptions p n listener options = do
        let (answer, tcp) ← sockets.tcp.TcpSockets.set_options p.tcp n.sockets.tcp h options
        ok (told tcpOptionRefused id answer, withTcp n tcp, match answer with
          | .Ok _ => { listening := { listener.listening with options } }
          | .Err _ => listener)
  /-- `abort` resets the connection and frees its row. -/
  abortStream : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream), calls.abortStream p n stream = do
    let (answer, next) ← sockets.SocketSet.remove_tcp p.tcp p.udp n.sockets stream.h
    ok (gives stream dead () answer, { n with sockets := next })
  abortWaiting : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener), listener.listening.row = none →
    calls.abortListener p n listener = ok (.Ok (), n)
  abortListener : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle),
    listener.listening.row = some h → calls.abortListener p n listener = do
      let (answer, next) ← sockets.SocketSet.remove_tcp p.tcp p.udp n.sockets h
      ok (gives listener dead () answer, { n with sockets := next })
  startBootstrap : ∀ (p : PublicProfile) (n : NetOf p) (socket : fictionet_net.net.handles.UdpSocket),
    calls.startBootstrap p n socket = do
      let (answer, next) ← sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp n.sockets socket.h
      ok (gives socket bootstrapRefused { h := socket.h } answer, { n with sockets := next })
  endBootstrap : ∀ (p : PublicProfile) (n : NetOf p) (socket : fictionet_net.net.handles.BootstrapSocket),
    calls.endBootstrap p n socket = do
      let (answer, next) ← sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp n.sockets socket.h
      ok (gives socket dead { h := socket.h } answer, { n with sockets := next })
  pollMaintenance : ∀ (p : PublicProfile) (n : NetOf p) (now : time.Instant), calls.pollMaintenance p n now = do
    let (next, sockets) ← iface.InterfaceOf.poll_maintenance p.tcp p.udp n.iface.core now n.sockets
    ok { iface := { core := next }, sockets }

/-- The addresses of a datagram: the stack gets the ones the program names, the same family and octets,
and the program reads the ones the stack tells. -/
structure AddressesMeet (calls : SocketCalls) : Prop where
  metadata : ∀ (endpoint : fictionet_net.wire.IpEndpoint) («local» : Option fictionet_net.wire.IpAddress),
    calls.metadata endpoint «local» = ok { remote := stackEndpoint endpoint, «local» := «local».map givenAddress }
  endpoint : ∀ metadata : fictionet_net.net.view.UdpMetadata,
    calls.endpoint metadata = ok { addr := shownAddress metadata.remote.address, port := metadata.remote.port }
  localAddress : ∀ metadata : fictionet_net.net.view.UdpMetadata,
    calls.localAddress metadata = ok (metadata.local.map shownAddress)

/-- The statement, for the calls `calls`. -/
def SocketCallsMeet (calls : SocketCalls) : Prop := ReadsMeet calls ∧ ChangesMeet calls ∧ AddressesMeet calls

/-- The calls that run. -/
def SocketCallsAreTheStacks : Prop := SocketCallsMeet nativeSockets

end NetAccept
