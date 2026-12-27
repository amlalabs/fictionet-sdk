import NetProofs.Acceptance.SocketCalls

/-! # The calls that move octets

`DataCallsMeet` says of each call that reads, takes or sends octets or a datagram: it is the call of
the stack its documentation names, on this socket, with the program's octets, count, buffer and
addresses; the program gets the stack's answer and octets, an error under net's name for it; and
nothing else of the network changes. Each clause is an equation, so the call also returns whenever
the stack's does and the program's own closure and conversion do. The one premise says which handle a
UDP socket has, and each has one.

What the stack's calls do with the octets is not said here: `ProgramMeetsRfc` says it.

`reserve` lends room and gets back what the program leaves in it: its clause says the network for
every way to leave it. `recv_with` and `recv_from_with` run the program's closure on the octets, once,
and only when there are some.

`nativeData` joins two calls of the crate as Rust joins them, over `sharedRef` and `mutRef`, which are
written by hand and assumed (see `SocketCalls.lean`). `sendBroadcast` and the conversions are one
translated function each.

`ReadsThroughMeet` is about a program that reads through `tcp_mut`, `udp_mut` or `listener_mut`: it
gets the same, and the network stays as it was. It has the reads of `SocketCalls.lean` too.

Not here, because they are not translated: `Tcp::send_with`, `Udp::send_to_with`,
`Net::send_broadcast_with`. Nor what a closure writes through what it captured: the translation gives
its result alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

abbrev UdpMetadata := fictionet_net.net.view.UdpMetadata
abbrev BootstrapSocket := fictionet_net.net.handles.BootstrapSocket
/-- What makes the addresses of a datagram out of what the program names. -/
abbrev Names (T : Type) := core.convert.Into T UdpMetadata

/-- The calls. The network is the one after the call; of `tcpReserve` and `udpReserve`, the one after
the program left octets in the room. -/
structure DataCalls where
  fillBuf : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketAnswer (Slice U8))
  tcpPeek : ∀ p : PublicProfile, NetOf p → TcpStream → Usize → Result (SocketAnswer (Slice U8))
  tcpPeekSlice : ∀ p : PublicProfile, NetOf p → TcpStream → Slice U8 → Result (SocketAnswer Usize × NetOf p × Slice U8)
  consume : ∀ p : PublicProfile, NetOf p → TcpStream → Usize → Result (SocketAnswer Unit × NetOf p)
  recv : ∀ p : PublicProfile, NetOf p → TcpStream → Slice U8 → Result (SocketAnswer Usize × NetOf p × Slice U8)
  recvWith : ∀ (p : PublicProfile) {F R : Type}, core.ops.function.FnOnce F (Slice U8) (Usize × R) → NetOf p →
    TcpStream → F → Result (SocketAnswer R × NetOf p)
  send : ∀ p : PublicProfile, NetOf p → TcpStream → Slice U8 → Result (SocketAnswer Usize × NetOf p)
  tcpReserve : ∀ p : PublicProfile, NetOf p → TcpStream → Result (SocketAnswer (Slice U8) × (Slice U8 → NetOf p))
  tcpCommit : ∀ p : PublicProfile, NetOf p → TcpStream → Usize → Result (SocketAnswer Unit × NetOf p)
  udpPeek : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S → Result (SocketAnswer (Slice U8 × UdpMetadata))
  udpPeekOptions : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S → Result (SocketAnswer (Slice U8))
  udpPeekSlice : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S → Slice U8 →
    Result (SocketAnswer (Usize × UdpMetadata) × Slice U8)
  recvFrom : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S → Slice U8 →
    Result (SocketAnswer (Usize × UdpMetadata) × NetOf p × Slice U8)
  recvFromWith : ∀ (p : PublicProfile) {S F R : Type}, BoundUdp S →
    core.ops.function.FnOnce F (Slice U8 × UdpMetadata) R → NetOf p → S → F → Result (SocketAnswer R × NetOf p)
  sendTo : ∀ (p : PublicProfile) {S T : Type}, BoundUdp S → Names T → NetOf p → S → Slice U8 → T →
    Result (SocketAnswer Unit × NetOf p)
  udpReserve : ∀ (p : PublicProfile) {S T : Type}, BoundUdp S → Names T → NetOf p → S → Usize → T →
    Result (SocketAnswer (Slice U8) × (Slice U8 → NetOf p))
  udpCommit : ∀ (p : PublicProfile) {S : Type}, BoundUdp S → NetOf p → S → Result (SocketAnswer Unit × NetOf p)
  sendBroadcast : ∀ p : PublicProfile, NetOf p → BootstrapSocket → U16 → Slice U8 → Result (SocketAnswer Unit × NetOf p)
  /-- The three things a datagram's addresses are made of. -/
  ofEndpoint : fictionet_net.wire.IpEndpoint → Result UdpMetadata
  ofPair : ∀ {T : Type}, core.convert.Into T fictionet_net.wire.IpAddress → T × U16 → Result UdpMetadata
  ofUdpTo : sockets.udp.UdpTo → Result UdpMetadata

/-- What goes back into the room: what the program left there, if there was one. -/
def leftIn {E : Type} : core.result.Result (Slice U8) E → Slice U8 → core.result.Result (Slice U8) E
  | .Ok _, written => .Ok written
  | .Err e, _ => .Err e

/-- The ones that run. -/
def nativeData : DataCalls where
  fillBuf p n stream := do
    let view ← fictionet_net.net.Net.tcp p.tcp p.udp n stream
    fictionet_net.net.view.Tcp.fill_buf p.tcp (sharedRef _) view
  tcpPeek p n stream max := do
    let view ← fictionet_net.net.Net.tcp p.tcp p.udp n stream
    fictionet_net.net.view.Tcp.peek p.tcp (sharedRef _) view max
  tcpPeekSlice p n stream out := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view, filled) ← fictionet_net.net.view.Tcp.peek_slice p.tcp (mutRef _) view out
    ok (answer, back view, filled)
  consume p n stream count := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view) ← fictionet_net.net.view.Tcp.consume p.tcp (mutRef _) view count
    ok (answer, back view)
  recv p n stream out := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view, filled) ← fictionet_net.net.view.Tcp.recv p.tcp (mutRef _) view out
    ok (answer, back view, filled)
  recvWith p _ _ call n stream read := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view) ← fictionet_net.net.view.Tcp.recv_with p.tcp (mutRef _) call view read
    ok (answer, back view)
  send p n stream data := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view) ← fictionet_net.net.view.Tcp.send p.tcp (mutRef _) view data
    ok (answer, back view)
  tcpReserve p n stream := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, roomBack) ← fictionet_net.net.view.Tcp.reserve p.tcp (mutRef _) view
    ok (answer, fun written => back (roomBack (leftIn answer written)))
  tcpCommit p n stream count := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let (answer, view) ← fictionet_net.net.view.Tcp.commit p.tcp (mutRef _) view count
    ok (answer, back view)
  udpPeek p _ bound n socket := do
    let view ← fictionet_net.net.Net.udp p.tcp p.udp bound n socket
    fictionet_net.net.view.Udp.peek p.udp (sharedRef _) view
  udpPeekOptions p _ bound n socket := do
    let view ← fictionet_net.net.Net.udp p.tcp p.udp bound n socket
    fictionet_net.net.view.Udp.peek_options p.udp (sharedRef _) view
  udpPeekSlice p _ bound n socket out := do
    let view ← fictionet_net.net.Net.udp p.tcp p.udp bound n socket
    fictionet_net.net.view.Udp.peek_slice p.udp (sharedRef _) view out
  recvFrom p _ bound n socket out := do
    let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
    let (answer, view, filled) ← fictionet_net.net.view.Udp.recv_from p.udp
      (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDerefMut _ (mutRef _)) view out
    ok (answer, back view, filled)
  recvFromWith p _ _ _ bound call n socket read := do
    let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
    let (answer, view) ← fictionet_net.net.view.Udp.recv_from_with p.udp
      (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDerefMut _ (mutRef _)) call view read
    ok (answer, back view)
  sendTo p _ _ bound into n socket data to_ := do
    let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
    let (answer, view) ← fictionet_net.net.view.UdpSocketsOnSShared0Stack.send_to p.udp (mutRef _) into view data to_
    ok (answer, back view)
  udpReserve p _ _ bound into n socket len to_ := do
    let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
    let (answer, roomBack) ← fictionet_net.net.view.UdpSocketsOnSShared0Stack.reserve p.udp (mutRef _) into view len to_
    ok (answer, fun written => back (roomBack (leftIn answer written)))
  udpCommit p _ bound n socket := do
    let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
    let (answer, view) ← fictionet_net.net.view.UdpSocketsOnSShared0Stack.commit p.udp (mutRef _) view
    ok (answer, back view)
  sendBroadcast p := fictionet_net.net.Net.send_broadcast p.tcp p.udp
  ofEndpoint := fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromIpEndpoint.from
  ofPair into := fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromPairTU16.from into
  ofUdpTo := fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromUdpTo.from

/-! ## What they must do -/

def recvRefused : sockets.tcp.RecvError → Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState
  | .WouldBlock => .WouldBlock
  | .Finished => .Finished
  | .Reset => .Reset
  | .Refused => .Refused
  | .TimedOut => .TimedOut
  | .InvalidCount => .InvalidCount

def sendRefused : sockets.tcp.SendError → Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState
  | .WouldBlock => .WouldBlock
  | .InvalidCount => .InvalidCount

def udpRecvRefused : sockets.udp.UdpRecvError → Error
  | .InvalidHandle => .InvalidHandle
  | .WouldBlock => .WouldBlock
  | .Truncated => .Truncated

def udpSendRefused : sockets.udp.UdpSendError → Error
  | .InvalidHandle => .InvalidHandle
  | .Unaddressable => .Unaddressable
  | .WouldBlock => .WouldBlock
  | .TooLarge => .TooLarge
  | .InvalidCount => .InvalidCount

/-- From "this host on this network", which a host may send only while it learns its address, to every
host on the link: { 0, 0 } and { -1, -1 } of RFC 1122 3.2.1.3 (a) and (c). -/
def everyHost (port : U16) : sockets.udp.UdpTo where
  remote := { address := .V4 (Array.repeat 4#usize 255#u8), port }
  «local» := some (.V4 (Array.repeat 4#usize 0#u8))

/-- The TCP calls. -/
structure StreamMeets (calls : DataCalls) : Prop where
  fillBuf : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream), calls.fillBuf p n stream =
    showing (sockets.tcp_data.TcpSockets.readable p.tcp n.sockets.tcp stream.h) (told recvRefused id)
  peek : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream) (max : Usize), calls.tcpPeek p n stream max =
    showing (sockets.tcp_data.TcpSockets.peek p.tcp n.sockets.tcp stream.h max) (told recvRefused id)
  peekSlice : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream) (out : Slice U8),
    calls.tcpPeekSlice p n stream out = do
      let (answer, tcp, filled) ← sockets.tcp_data.TcpSockets.peek_slice p.tcp n.sockets.tcp stream.h out
      ok (told recvRefused id answer, withTcp n tcp, filled)
  consume : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream) (count : Usize),
    calls.consume p n stream count = do
      let (answer, tcp) ← sockets.tcp_data.TcpSockets.consume p.tcp n.sockets.tcp stream.h count
      ok (told recvRefused id answer, withTcp n tcp)
  recv : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream) (out : Slice U8), calls.recv p n stream out = do
    let (answer, tcp, filled) ← sockets.tcp_data.TcpSockets.recv_slice p.tcp n.sockets.tcp stream.h out
    ok (told recvRefused id answer, withTcp n tcp, filled)
  /-- The closure says how many it took. When that is more than it was lent, nothing is taken. -/
  recvWith : ∀ (p : PublicProfile) {F R : Type} (call : core.ops.function.FnOnce F (Slice U8) (Usize × R)) (n : NetOf p)
    (stream : TcpStream) (read : F), calls.recvWith p call n stream read = do
      let ready ← sockets.tcp_data.TcpSockets.readable p.tcp n.sockets.tcp stream.h
      match ready with
      | .Err e => ok (.Err (recvRefused e), n)
      | .Ok octets => do
        let (count, result) ← call.call_once read octets
        if count.val > octets.length then
          ok (.Err .InvalidCount, n)
        else do
          let (answer, tcp) ← sockets.tcp_data.TcpSockets.consume p.tcp n.sockets.tcp stream.h count
          ok (told recvRefused (fun _ => result) answer, withTcp n tcp)
  send : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream) (data : Slice U8), calls.send p n stream data = do
    let (answer, tcp) ← sockets.tcp_data.TcpSockets.send_slice p.tcp n.sockets.tcp stream.h data
    ok (told sendRefused id answer, withTcp n tcp)
  reserve : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream), calls.tcpReserve p n stream = do
    let (answer, back) ← sockets.tcp_data.TcpSockets.send_room p.tcp n.sockets.tcp stream.h
    ok (told sendRefused id answer, fun written => withTcp n (back (leftIn answer written)))
  commit : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream) (count : Usize),
    calls.tcpCommit p n stream count = do
      let (answer, tcp) ← sockets.tcp_data.TcpSockets.send_written p.tcp n.sockets.tcp stream.h count
      ok (told sendRefused id answer, withTcp n tcp)

/-- The UDP calls, on a socket of either kind. -/
structure DatagramsMeet (calls : DataCalls) : Prop where
  peek : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle),
    bound.privateUdpInst.handle socket () = ok h → calls.udpPeek p bound n socket =
      showing (sockets.udp_calls.UdpSockets.peek p.udp n.sockets.udp h) (told udpRecvRefused id)
  /-- The IP options of the datagram that `peek` gives. -/
  peekOptions : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle),
    bound.privateUdpInst.handle socket () = ok h → calls.udpPeekOptions p bound n socket =
      showing (sockets.udp_calls.UdpSockets.peek_options p.udp n.sockets.udp h) (told udpRecvRefused id)
  peekSlice : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle)
    (out : Slice U8), bound.privateUdpInst.handle socket () = ok h → calls.udpPeekSlice p bound n socket out = do
      let (answer, filled) ← sockets.udp_calls.UdpSockets.peek_slice p.udp n.sockets.udp h out
      ok (told udpRecvRefused id answer, filled)
  recvFrom : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle)
    (out : Slice U8), bound.privateUdpInst.handle socket () = ok h → calls.recvFrom p bound n socket out = do
      let (answer, udp, filled) ← sockets.udp_calls.UdpSockets.recv_slice p.udp n.sockets.udp h out
      ok (told udpRecvRefused id answer, withUdp n udp, filled)
  recvFromWith : ∀ (p : PublicProfile) {S F R : Type} (bound : BoundUdp S)
    (call : core.ops.function.FnOnce F (Slice U8 × UdpMetadata) R) (n : NetOf p) (socket : S) (h : sockets.UdpHandle)
    (read : F), bound.privateUdpInst.handle socket () = ok h → calls.recvFromWith p bound call n socket read = do
      let (answer, udp) ← sockets.udp_calls.UdpSockets.recv p.udp n.sockets.udp h
      match answer with
      | .Err e => ok (.Err (udpRecvRefused e), withUdp n udp)
      | .Ok datagram => do
        let result ← call.call_once read datagram
        ok (.Ok result, withUdp n udp)
  sendTo : ∀ (p : PublicProfile) {S T : Type} (bound : BoundUdp S) (into : Names T) (n : NetOf p) (socket : S)
    (h : sockets.UdpHandle) (data : Slice U8) (to_ : T), bound.privateUdpInst.handle socket () = ok h →
      calls.sendTo p bound into n socket data to_ = do
        let addresses ← into.into to_
        let (answer, udp) ← sockets.udp_calls.UdpSockets.send_slice p.udp n.sockets.udp n.iface.core.stack h data addresses
        ok (told udpSendRefused id answer, withUdp n udp)
  reserve : ∀ (p : PublicProfile) {S T : Type} (bound : BoundUdp S) (into : Names T) (n : NetOf p) (socket : S)
    (h : sockets.UdpHandle) (len : Usize) (to_ : T), bound.privateUdpInst.handle socket () = ok h →
      calls.udpReserve p bound into n socket len to_ = do
        let addresses ← into.into to_
        let (answer, back) ← sockets.udp_calls.UdpSockets.send_room p.udp n.sockets.udp n.iface.core.stack h len addresses
        ok (told udpSendRefused id answer, fun written => withUdp n (back (leftIn answer written)))
  commit : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle),
    bound.privateUdpInst.handle socket () = ok h → calls.udpCommit p bound n socket = do
      let (answer, udp) ← sockets.udp_calls.UdpSockets.send_written p.udp n.sockets.udp n.iface.core.stack h
      ok (told udpSendRefused id answer, withUdp n udp)
  /-- "Queues `data` from 0.0.0.0 to 255.255.255.255, port `port`." -/
  sendBroadcast : ∀ (p : PublicProfile) (n : NetOf p) (socket : BootstrapSocket) (port : U16) (data : Slice U8),
    calls.sendBroadcast p n socket port data = do
      let (answer, udp) ← sockets.udp_calls.UdpSockets.send_slice p.udp n.sockets.udp n.iface.core.stack socket.h data
        (everyHost port)
      ok (told udpSendRefused id answer, withUdp n udp)
  /-- A datagram goes to the address and port the program names, and the source is left to the network. -/
  ofEndpoint : ∀ endpoint : fictionet_net.wire.IpEndpoint,
    calls.ofEndpoint endpoint = ok { remote := stackEndpoint endpoint, «local» := none }
  ofPair : ∀ {T : Type} (into : core.convert.Into T fictionet_net.wire.IpAddress) (address : T) (port : U16),
    calls.ofPair into (address, port) =
      showing (into.into address) fun addr => { remote := stackEndpoint { addr, port }, «local» := none }
  ofUdpTo : ∀ to_ : sockets.udp.UdpTo, calls.ofUdpTo to_ = ok to_

/-- The statement, for the calls `calls`. -/
def DataCallsMeet (calls : DataCalls) : Prop := StreamMeets calls ∧ DatagramsMeet calls

/-- The calls that run. -/
def DataCallsAreTheStacks : Prop := DataCallsMeet nativeData

end NetAccept
