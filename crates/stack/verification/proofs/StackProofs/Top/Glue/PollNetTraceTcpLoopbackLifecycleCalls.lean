import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Top.Glue.PollBareIpLoopbackAddress
import StackProofs.Top.Glue.PollBareIpLoopbackDevice
import StackProofs.Lemmas.StandardMessages

/-! # One TCP connection over owned storage, call by call

The public calls of a connection between two sockets of one network on the bare-IP loopback, each
with its native run and its answer. `Opening` runs from the constructors to the accepted
connection, `Rearm` is the listener's next row (none is free, or a fresh one listens), and `Echo`
is data both ways. Then there are two ends. In `ReleasedEnd` the accepted socket is released before
its connection has closed, so a later poll sweeps its row. In `UnreadEnd` it keeps its handle and
leaves octets unread until its row is CLOSED. `Reuse` follows both: the same row again under a new
handle, and the old handle refused by every call.

Every part ends at the state the next one starts from, so its calls are one `PublicTrace`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- Owned storage over the bare-IP loopback. -/
abbrev Net : PublicProfile := .owned 7172#usize standardMessages bareIpLoopbackDevice .Off

/-- The octets of the loopback interface's address. -/
abbrev home : Std.Array U8 4#usize := core.num.U32.to_be_bytes bareIpLoopbackCidr.address

/-- One trace after the other. -/
def join {p : PublicProfile} {a b c : p.State} : PublicTrace p a b → PublicTrace p b c → PublicTrace p a c
  | .nil _, next => next
  | .cons call rest, next => .cons call (join rest next)

/-- A state between two parts: no frame is on the loopback. -/
abbrev rest (i : Net.Iface) (ss : Net.Sockets) : Net.State := ⟨i, ⟨[], none⟩, ss⟩

/-- One public poll at the time zero: the frames on the loopback before it and after it. -/
abbrev Polled (i : Net.Iface) (before : List (Slice U8)) (ss : Net.Sockets)
    (i' : Net.Iface) (after : List (Slice U8)) (ss' : Net.Sockets) : Prop :=
  iface.InterfaceOf.poll Net.driver Net.tcp Net.udp i ⟨0#i64⟩ ⟨before, none⟩ ss =
    ok (.SocketStateChanged, i', ⟨after, none⟩, ss')

/-- The loopback address with a port. -/
abbrev ended (port : U16) : sockets.Endpoint := ⟨.V4 home, port⟩

/-- From the constructors to the accepted connection: the two sockets, the listen and the connect,
the SYN, its answer and the ACK, and the status the listener's `accept` reads. -/
structure Opening (serverPort clientPort : U16) (iface0 : Net.Iface) (ss : Net.Sockets) where
  (iface1 iface2 iface3 iface4 iface5 : Net.Iface)
  (told added₁ added₂ s₁ s₂ s₃ s₄ : Net.Sockets)
  (listening connecting : Net.TcpTable)
  (server client : sockets.TcpHandle)
  mintedServer : server.tag ≠ 0#u64
  mintedClient : client.tag ≠ 0#u64
  (syn synAck ack : Slice U8)
  accepted : sockets.tcp.TcpStatus
  setIpAddrs : iface.InterfaceOf.set_ip_addrs Net.tcp Net.udp iface0 bareIpLoopbackCidrs ss = ok (true, iface1, told)
  /-- A socket may as well be added before the address is given. -/
  adds : ∃ next, sockets.SocketSet.add_tcp Net.tcp Net.udp ss = ok (.Ok server, next)
  addServer : sockets.SocketSet.add_tcp Net.tcp Net.udp told = ok (.Ok server, added₁)
  addClient : sockets.SocketSet.add_tcp Net.tcp Net.udp added₁ = ok (.Ok client, added₂)
  listen : sockets.tcp_calls.TcpSockets.listen Net.tcp added₂.tcp server ⟨none, serverPort⟩ =
    ok (.Ok (), listening)
  connect : sockets.tcp_calls.TcpSockets.connect Net.tcp listening client iface1 (ended serverPort)
    ⟨some (.V4 home), clientPort⟩ = ok (.Ok (), connecting, iface1)
  poll₁ : Polled iface1 [] { added₂ with tcp := connecting } iface2 [syn] s₁
  poll₂ : Polled iface2 [syn] s₁ iface3 [synAck] s₂
  poll₃ : Polled iface3 [synAck] s₂ iface4 [ack] s₃
  poll₄ : Polled iface4 [ack] s₃ iface5 [] s₄
  status : sockets.tcp.TcpSockets.status Net.tcp s₄.tcp server = ok (.Ok accepted)

namespace Opening

variable {serverPort clientPort : U16} {iface0 : Net.Iface} {ss : Net.Sockets}
  (o : Opening serverPort clientPort iface0 ss)

def calls : PublicTrace Net (rest iface0 ss) (rest o.iface5 o.s₄) :=
  .cons (.setIpAddrs bareIpLoopbackCidrs true o.iface1 o.told o.setIpAddrs) <|
  .cons (.addTcp (.Ok o.server) o.added₁ o.addServer) <|
  .cons (.addTcp (.Ok o.client) o.added₂ o.addClient) <|
  .cons (.listen o.server o.mintedServer ⟨none, serverPort⟩ (.Ok ()) o.listening o.listen) <|
  .cons (.connect o.client o.mintedClient (ended serverPort) ⟨some (.V4 home), clientPort⟩ (.Ok ())
    o.connecting o.iface1 o.connect) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨o.iface2, ⟨[o.syn], none⟩, o.s₁⟩ o.poll₁) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨o.iface3, ⟨[o.synAck], none⟩, o.s₂⟩ o.poll₂) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨o.iface4, ⟨[o.ack], none⟩, o.s₃⟩ o.poll₃) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨o.iface5, ⟨[], none⟩, o.s₄⟩ o.poll₄) <|
  .cons (.tcpStatus o.server o.mintedServer (.Ok o.accepted) o.status) <| .nil _

def frames : List (Slice U8) := [o.syn, o.synAck, o.ack]

end Opening

/-- What `accept` does next for its listener. With every row in use the add is refused and changes
nothing. Otherwise a fresh row gets the listener's settings and listens on the same port. -/
inductive Rearm (port : U16) (options : sockets.tcp.TcpOptions) (before : Net.Sockets) :
    Option sockets.TcpHandle → Net.Sockets → Type where
  | full (add : sockets.SocketSet.add_tcp Net.tcp Net.udp before = ok (.Err (), before)) :
      Rearm port options before none before
  | fresh {handle : sockets.TcpHandle} {added : Net.Sockets} {set_ listening : Net.TcpTable}
      (minted : handle.tag ≠ 0#u64)
      (add : sockets.SocketSet.add_tcp Net.tcp Net.udp before = ok (.Ok handle, added))
      (setOptions : sockets.tcp.TcpSockets.set_options Net.tcp added.tcp handle options = ok (.Ok (), set_))
      (listen : sockets.tcp_calls.TcpSockets.listen Net.tcp set_ handle ⟨none, port⟩ = ok (.Ok (), listening)) :
      Rearm port options before (some handle) { added with tcp := listening }

def Rearm.calls {port : U16} {options : sockets.tcp.TcpOptions} {before after : Net.Sockets}
    {listener : Option sockets.TcpHandle} (i : Net.Iface) :
    Rearm port options before listener after → PublicTrace Net (rest i before) (rest i after)
  | .full add => .cons (.addTcp (.Err ()) before add) <| .nil _
  | .fresh (handle := handle) (added := added) (set_ := set_) (listening := listening) minted add setOptions listen =>
      .cons (.addTcp (.Ok handle) added add) <|
      .cons (.setTcpOptions handle minted options (.Ok ()) set_ setOptions) <|
      .cons (.listen handle minted ⟨none, port⟩ (.Ok ()) listening listen) <| .nil _

/-- The client sends `data`, the server reads it where it lies, sends it back and then takes it, and
the client reads it. A count past what lies there takes nothing. -/
structure Echo (server client : sockets.TcpHandle) (options : sockets.tcp.TcpOptions) (data scratch out : Slice U8)
    (iface0 : Net.Iface) (ss : Net.Sockets) where
  mintedServer : server.tag ≠ 0#u64
  mintedClient : client.tag ≠ 0#u64
  (iface1 iface2 iface3 iface4 iface5 : Net.Iface)
  (s₁ s₂ s₃ s₄ s₅ : Net.Sockets)
  (setServer setClient queued shown replied consumed taken : Net.TcpTable)
  (sent seen back got : Slice U8)
  (peeked filled : Slice U8)
  (count past : Usize)
  serverOptions : sockets.tcp.TcpSockets.set_options Net.tcp ss.tcp server options = ok (.Ok (), setServer)
  clientOptions : sockets.tcp.TcpSockets.set_options Net.tcp setServer client options = ok (.Ok (), setClient)
  send : sockets.tcp_data.TcpSockets.send_slice Net.tcp setClient client data = ok (.Ok count, queued)
  poll₁ : Polled iface0 [] { ss with tcp := queued } iface1 [sent] s₁
  poll₂ : Polled iface1 [sent] s₁ iface2 [seen] s₂
  peek : sockets.tcp_data.TcpSockets.peek_slice Net.tcp s₂.tcp server scratch = ok (.Ok count, shown, peeked)
  pastEnd : sockets.tcp_data.TcpSockets.consume Net.tcp shown server past = ok (.Err .InvalidCount, shown)
  reply : sockets.tcp_data.TcpSockets.send_slice Net.tcp shown server data = ok (.Ok count, replied)
  consume : sockets.tcp_data.TcpSockets.consume Net.tcp replied server count = ok (.Ok (), consumed)
  poll₃ : Polled iface2 [seen] { s₂ with tcp := consumed } iface3 [back] s₃
  poll₄ : Polled iface3 [back] s₃ iface4 [got] s₄
  read : sockets.tcp_data.TcpSockets.recv_slice Net.tcp s₄.tcp client out = ok (.Ok count, taken, filled)
  poll₅ : Polled iface4 [got] { s₄ with tcp := taken } iface5 [] s₅

namespace Echo

variable {server client : sockets.TcpHandle} {options : sockets.tcp.TcpOptions} {data scratch out : Slice U8}
  {iface0 : Net.Iface} {ss : Net.Sockets} (e : Echo server client options data scratch out iface0 ss)

def calls : PublicTrace Net (rest iface0 ss) (rest e.iface5 e.s₅) :=
  .cons (.setTcpOptions server e.mintedServer options (.Ok ()) e.setServer e.serverOptions) <|
  .cons (.setTcpOptions client e.mintedClient options (.Ok ()) e.setClient e.clientOptions) <|
  .cons (.tcpSendSlice client e.mintedClient data (.Ok e.count) e.queued e.send) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface1, ⟨[e.sent], none⟩, e.s₁⟩ e.poll₁) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface2, ⟨[e.seen], none⟩, e.s₂⟩ e.poll₂) <|
  .cons (.tcpPeekSlice server e.mintedServer scratch (.Ok e.count) e.shown e.peeked e.peek) <|
  .cons (.tcpConsume server e.mintedServer e.past (.Err .InvalidCount) e.shown e.pastEnd) <|
  .cons (.tcpSendSlice server e.mintedServer data (.Ok e.count) e.replied e.reply) <|
  .cons (.tcpConsume server e.mintedServer e.count (.Ok ()) e.consumed e.consume) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface3, ⟨[e.back], none⟩, e.s₃⟩ e.poll₃) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface4, ⟨[e.got], none⟩, e.s₄⟩ e.poll₄) <|
  .cons (.tcpRecvSlice client e.mintedClient out (.Ok e.count) e.taken e.filled e.read) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface5, ⟨[], none⟩, e.s₅⟩ e.poll₅) <| .nil _

def frames : List (Slice U8) := [e.sent, e.seen, e.back, e.got]

end Echo

/-- Every TCP call of a socket refuses `handle` as one that names nothing, and changes nothing: not
the sockets, and not the octets of `out`. -/
structure Refused (handle : sockets.TcpHandle) (data out : Slice U8) (ss : Net.Sockets) : Prop where
  minted : handle.tag ≠ 0#u64
  /-- The native lookup each call makes first: no row. It is no public call. -/
  names : sockets.tcp.TcpSockets.row_of Net.tcp ss.tcp handle = ok (.Err ())
  status : sockets.tcp.TcpSockets.status Net.tcp ss.tcp handle = ok (.Err ())
  read : sockets.tcp_data.TcpSockets.recv_slice Net.tcp ss.tcp handle out = ok (.Err .InvalidHandle, ss.tcp, out)
  peek : sockets.tcp_data.TcpSockets.peek_slice Net.tcp ss.tcp handle out = ok (.Err .InvalidHandle, ss.tcp, out)
  consume : sockets.tcp_data.TcpSockets.consume Net.tcp ss.tcp handle 1#usize = ok (.Err .InvalidHandle, ss.tcp)
  send : sockets.tcp_data.TcpSockets.send_slice Net.tcp ss.tcp handle data = ok (.Err .InvalidHandle, ss.tcp)
  close : sockets.tcp_calls.TcpSockets.close Net.tcp ss.tcp handle = ok (.Err .InvalidHandle, ss.tcp)
  release : sockets.SocketSet.release_tcp Net.tcp Net.udp ss handle = ok (.Err (), ss)

def Refused.calls {handle : sockets.TcpHandle} {data out : Slice U8} {ss : Net.Sockets}
    (r : Refused handle data out ss) (i : Net.Iface) (frames : List (Slice U8)) :
    PublicTrace Net ⟨i, ⟨frames, none⟩, ss⟩ ⟨i, ⟨frames, none⟩, ss⟩ :=
  .cons (.tcpStatus handle r.minted (.Err ()) r.status) <|
  .cons (.tcpRecvSlice handle r.minted out (.Err .InvalidHandle) ss.tcp out r.read) <|
  .cons (.tcpPeekSlice handle r.minted out (.Err .InvalidHandle) ss.tcp out r.peek) <|
  .cons (.tcpConsume handle r.minted 1#usize (.Err .InvalidHandle) ss.tcp r.consume) <|
  .cons (.tcpSendSlice handle r.minted data (.Err .InvalidHandle) ss.tcp r.send) <|
  .cons (.closeTcp handle r.minted (.Err .InvalidHandle) ss.tcp r.close) <|
  .cons (.releaseTcp handle r.minted (.Err ()) ss r.release) <| .nil _

/-- The row of `old` is given out again. The new handle names a live, closed socket, and the client's
socket is as it was. -/
structure Reuse (old client : sockets.TcpHandle) (data out : Slice U8) (ss : Net.Sockets) where
  mintedClient : client.tag ≠ 0#u64
  handle : sockets.TcpHandle
  minted : handle.tag ≠ 0#u64
  reused : Net.Sockets
  (empty peer : sockets.tcp.TcpStatus)
  add : sockets.SocketSet.add_tcp Net.tcp Net.udp ss = ok (.Ok handle, reused)
  status : sockets.tcp.TcpSockets.status Net.tcp reused.tcp handle = ok (.Ok empty)
  stale : Refused old data out reused
  clientStatus : sockets.tcp.TcpSockets.status Net.tcp reused.tcp client = ok (.Ok peer)

def Reuse.calls {old client : sockets.TcpHandle} {data out : Slice U8} {ss : Net.Sockets}
    (r : Reuse old client data out ss) (i : Net.Iface) :
    PublicTrace Net (rest i ss) (rest i r.reused) :=
  .cons (.addTcp (.Ok r.handle) r.reused r.add) <|
  .cons (.tcpStatus r.handle r.minted (.Ok r.empty) r.status) <|
  join (r.stale.calls i []) <|
  .cons (.tcpStatus client r.mintedClient (.Ok r.peer) r.clientStatus) <| .nil _

/-- The client closes. The server has the FIN, closes and gives its handle up at once. Its row stays
in use until the connection has closed: no row is free, and the old handle names nothing. The last
poll takes the ACK of the server's FIN, hands over the report and sweeps the row. -/
structure ReleasedEnd (server client : sockets.TcpHandle) (data out : Slice U8) (iface0 : Net.Iface)
    (ss : Net.Sockets) where
  mintedServer : server.tag ≠ 0#u64
  mintedClient : client.tag ≠ 0#u64
  (iface1 iface2 iface3 iface4 iface5 : Net.Iface)
  (s₁ s₂ s₃ s₄ s₅ released : Net.Sockets)
  (clientClosed serverClosed : Net.TcpTable)
  (fin finAck lastFin lastAck : Slice U8)
  waiting : sockets.tcp.TcpStatus
  closeClient : sockets.tcp_calls.TcpSockets.close Net.tcp ss.tcp client = ok (.Ok (), clientClosed)
  poll₁ : Polled iface0 [] { ss with tcp := clientClosed } iface1 [fin] s₁
  poll₂ : Polled iface1 [fin] s₁ iface2 [finAck] s₂
  status : sockets.tcp.TcpSockets.status Net.tcp s₂.tcp server = ok (.Ok waiting)
  closeServer : sockets.tcp_calls.TcpSockets.close Net.tcp s₂.tcp server = ok (.Ok (), serverClosed)
  release : sockets.SocketSet.release_tcp Net.tcp Net.udp { s₂ with tcp := serverClosed } server =
    ok (.Ok (), released)
  early : Refused server data out released
  full : sockets.SocketSet.add_tcp Net.tcp Net.udp released = ok (.Err (), released)
  poll₃ : Polled iface2 [finAck] released iface3 [lastFin] s₃
  poll₄ : Polled iface3 [lastFin] s₃ iface4 [lastAck] s₄
  poll₅ : Polled iface4 [lastAck] s₄ iface5 [] s₅
  reuse : Reuse server client data out s₅

namespace ReleasedEnd

variable {server client : sockets.TcpHandle} {data out : Slice U8} {iface0 : Net.Iface}
  {ss : Net.Sockets} (e : ReleasedEnd server client data out iface0 ss)

def calls : PublicTrace Net (rest iface0 ss) (rest e.iface5 e.reuse.reused) :=
  .cons (.closeTcp client e.mintedClient (.Ok ()) e.clientClosed e.closeClient) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface1, ⟨[e.fin], none⟩, e.s₁⟩ e.poll₁) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface2, ⟨[e.finAck], none⟩, e.s₂⟩ e.poll₂) <|
  .cons (.tcpStatus server e.mintedServer (.Ok e.waiting) e.status) <|
  .cons (.closeTcp server e.mintedServer (.Ok ()) e.serverClosed e.closeServer) <|
  .cons (.releaseTcp server e.mintedServer (.Ok ()) e.released e.release) <|
  join (e.early.calls e.iface2 [e.finAck]) <|
  .cons (.addTcp (.Err ()) e.released e.full) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface3, ⟨[e.lastFin], none⟩, e.s₃⟩ e.poll₃) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface4, ⟨[e.lastAck], none⟩, e.s₄⟩ e.poll₄) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface5, ⟨[], none⟩, e.s₅⟩ e.poll₅) <|
  e.reuse.calls e.iface5

def frames : List (Slice U8) := [e.fin, e.finAck, e.lastFin, e.lastAck]

end ReleasedEnd

/-- The client sends `data` once more and closes. The server reads nothing, closes, and keeps its
handle. Once its row is CLOSED it reads the octets, once, and then hears at each read that the peer
finished. Then it releases the socket, whose row is free at once. -/
structure UnreadEnd (server client : sockets.TcpHandle) (data out : Slice U8) (iface0 : Net.Iface)
    (ss : Net.Sockets) where
  mintedServer : server.tag ≠ 0#u64
  mintedClient : client.tag ≠ 0#u64
  (iface1 iface2 iface3 iface4 iface5 iface6 iface7 iface8 iface9 : Net.Iface)
  (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ released : Net.Sockets)
  (queued clientClosed serverClosed drained : Net.TcpTable)
  (sent seen fin finAck lastFin lastAck filled : Slice U8)
  count : Usize
  (closed empty : sockets.tcp.TcpStatus)
  send : sockets.tcp_data.TcpSockets.send_slice Net.tcp ss.tcp client data = ok (.Ok count, queued)
  poll₁ : Polled iface0 [] { ss with tcp := queued } iface1 [sent] s₁
  poll₂ : Polled iface1 [sent] s₁ iface2 [seen] s₂
  poll₃ : Polled iface2 [seen] s₂ iface3 [] s₃
  closeClient : sockets.tcp_calls.TcpSockets.close Net.tcp s₃.tcp client = ok (.Ok (), clientClosed)
  poll₄ : Polled iface3 [] { s₃ with tcp := clientClosed } iface4 [fin] s₄
  poll₅ : Polled iface4 [fin] s₄ iface5 [finAck] s₅
  poll₆ : Polled iface5 [finAck] s₅ iface6 [] s₆
  closeServer : sockets.tcp_calls.TcpSockets.close Net.tcp s₆.tcp server = ok (.Ok (), serverClosed)
  poll₇ : Polled iface6 [] { s₆ with tcp := serverClosed } iface7 [lastFin] s₇
  poll₈ : Polled iface7 [lastFin] s₇ iface8 [lastAck] s₈
  poll₉ : Polled iface8 [lastAck] s₈ iface9 [] s₉
  statusClosed : sockets.tcp.TcpSockets.status Net.tcp s₉.tcp server = ok (.Ok closed)
  read : sockets.tcp_data.TcpSockets.recv_slice Net.tcp s₉.tcp server out = ok (.Ok count, drained, filled)
  again : sockets.tcp_data.TcpSockets.recv_slice Net.tcp drained server out = ok (.Err .Finished, drained, out)
  statusEmpty : sockets.tcp.TcpSockets.status Net.tcp drained server = ok (.Ok empty)
  release : sockets.SocketSet.release_tcp Net.tcp Net.udp { s₉ with tcp := drained } server =
    ok (.Ok (), released)
  reuse : Reuse server client data out released

namespace UnreadEnd

variable {server client : sockets.TcpHandle} {data out : Slice U8} {iface0 : Net.Iface}
  {ss : Net.Sockets} (e : UnreadEnd server client data out iface0 ss)

def calls : PublicTrace Net (rest iface0 ss) (rest e.iface9 e.reuse.reused) :=
  .cons (.tcpSendSlice client e.mintedClient data (.Ok e.count) e.queued e.send) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface1, ⟨[e.sent], none⟩, e.s₁⟩ e.poll₁) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface2, ⟨[e.seen], none⟩, e.s₂⟩ e.poll₂) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface3, ⟨[], none⟩, e.s₃⟩ e.poll₃) <|
  .cons (.closeTcp client e.mintedClient (.Ok ()) e.clientClosed e.closeClient) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface4, ⟨[e.fin], none⟩, e.s₄⟩ e.poll₄) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface5, ⟨[e.finAck], none⟩, e.s₅⟩ e.poll₅) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface6, ⟨[], none⟩, e.s₆⟩ e.poll₆) <|
  .cons (.closeTcp server e.mintedServer (.Ok ()) e.serverClosed e.closeServer) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface7, ⟨[e.lastFin], none⟩, e.s₇⟩ e.poll₇) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface8, ⟨[e.lastAck], none⟩, e.s₈⟩ e.poll₈) <|
  .cons (.poll ⟨0#i64⟩ .SocketStateChanged ⟨e.iface9, ⟨[], none⟩, e.s₉⟩ e.poll₉) <|
  .cons (.tcpStatus server e.mintedServer (.Ok e.closed) e.statusClosed) <|
  .cons (.tcpRecvSlice server e.mintedServer out (.Ok e.count) e.drained e.filled e.read) <|
  .cons (.tcpRecvSlice server e.mintedServer out (.Err .Finished) e.drained out e.again) <|
  .cons (.tcpRecvSlice server e.mintedServer out (.Err .Finished) e.drained out e.again) <|
  .cons (.tcpStatus server e.mintedServer (.Ok e.empty) e.statusEmpty) <|
  .cons (.releaseTcp server e.mintedServer (.Ok ()) e.released e.release) <|
  e.reuse.calls e.iface9

def frames : List (Slice U8) := [e.sent, e.seen, e.fin, e.finAck, e.lastFin, e.lastAck]

end UnreadEnd

/-- The released connection as one trace, from the constructors to the row's next socket. -/
def releasedCalls {serverPort clientPort : U16} {listenerOptions options : sockets.tcp.TcpOptions}
    {data scratch out : Slice U8} {iface0 : Net.Iface} {ss open_ : Net.Sockets} {listener : Option sockets.TcpHandle}
    (o : Opening serverPort clientPort iface0 ss) (r : Rearm serverPort listenerOptions o.s₄ listener open_)
    (e : Echo o.server o.client options data scratch out o.iface5 open_)
    (last : ReleasedEnd o.server o.client data out e.iface5 e.s₅) :
    PublicTrace Net (rest iface0 ss) (rest last.iface5 last.reuse.reused) :=
  join o.calls <| join (r.calls o.iface5) <| join e.calls last.calls

/-- The same for the connection that is read after its end. -/
def unreadCalls {serverPort clientPort : U16} {listenerOptions options : sockets.tcp.TcpOptions}
    {data scratch out : Slice U8} {iface0 : Net.Iface} {ss open_ : Net.Sockets} {listener : Option sockets.TcpHandle}
    (o : Opening serverPort clientPort iface0 ss) (r : Rearm serverPort listenerOptions o.s₄ listener open_)
    (e : Echo o.server o.client options data scratch out o.iface5 open_)
    (last : UnreadEnd o.server o.client data out e.iface5 e.s₅) :
    PublicTrace Net (rest iface0 ss) (rest last.iface9 last.reuse.reused) :=
  join o.calls <| join (r.calls o.iface5) <| join e.calls last.calls

end StackGlue.Poll.TcpLoopback
