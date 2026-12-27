import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycle

/-! # The four parts of the end with octets unread

`UnreadEnd` cut where no frame is on the loopback: the client's second send, its FIN, the close of
the server's row, and what the server still does with that row. `unreadOf` puts them together. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- The client sends `hello` again. The server acknowledges it and reads nothing. -/
structure SecondSend (client : sockets.TcpHandle) (iface0 : Net.Iface) (ss : Net.Sockets) (iface3 : Net.Iface)
    (s₃ : Net.Sockets) where
  (iface1 iface2 : Net.Iface)
  (s₁ s₂ : Net.Sockets)
  queued : Net.TcpTable
  (sent seen : Slice U8)
  count : Usize
  send : sockets.tcp_data.TcpSockets.send_slice Net.tcp ss.tcp client hello = ok (.Ok count, queued)
  poll₁ : Polled iface0 [] { ss with tcp := queued } iface1 [sent] s₁
  poll₂ : Polled iface1 [sent] s₁ iface2 [seen] s₂
  poll₃ : Polled iface2 [seen] s₂ iface3 [] s₃
  all : count.val = hello.length
  carries : Carries sent hello

/-- The client closes. Its FIN reaches the server behind the unread octets and is acknowledged. -/
structure PeerFin (client : sockets.TcpHandle) (iface3 : Net.Iface) (s₃ : Net.Sockets) (iface6 : Net.Iface)
    (s₆ : Net.Sockets) where
  (iface4 iface5 : Net.Iface)
  (s₄ s₅ : Net.Sockets)
  clientClosed : Net.TcpTable
  (fin finAck : Slice U8)
  closeClient : sockets.tcp_calls.TcpSockets.close Net.tcp s₃.tcp client = ok (.Ok (), clientClosed)
  poll₄ : Polled iface3 [] { s₃ with tcp := clientClosed } iface4 [fin] s₄
  poll₅ : Polled iface4 [fin] s₄ iface5 [finAck] s₅
  poll₆ : Polled iface5 [finAck] s₅ iface6 [] s₆

/-- The server closes and keeps its handle. The last ACK leaves its row CLOSED. -/
structure RowCloses (server : sockets.TcpHandle) (iface6 : Net.Iface) (s₆ : Net.Sockets) (iface9 : Net.Iface)
    (s₉ : Net.Sockets) where
  (iface7 iface8 : Net.Iface)
  (s₇ s₈ : Net.Sockets)
  serverClosed : Net.TcpTable
  (lastFin lastAck : Slice U8)
  closeServer : sockets.tcp_calls.TcpSockets.close Net.tcp s₆.tcp server = ok (.Ok (), serverClosed)
  poll₇ : Polled iface6 [] { s₆ with tcp := serverClosed } iface7 [lastFin] s₇
  poll₈ : Polled iface7 [lastFin] s₇ iface8 [lastAck] s₈
  poll₉ : Polled iface8 [lastAck] s₈ iface9 [] s₉

/-- The server reads the octets of its CLOSED row, hears the end, gives its handle up, and the row
goes to the next socket. -/
structure ClosedRead (server client : sockets.TcpHandle) (out : Slice U8) (s₉ : Net.Sockets) where
  released : Net.Sockets
  drained : Net.TcpTable
  filled : Slice U8
  count : Usize
  (closed empty : sockets.tcp.TcpStatus)
  statusClosed : sockets.tcp.TcpSockets.status Net.tcp s₉.tcp server = ok (.Ok closed)
  read : sockets.tcp_data.TcpSockets.recv_slice Net.tcp s₉.tcp server out = ok (.Ok count, drained, filled)
  again : sockets.tcp_data.TcpSockets.recv_slice Net.tcp drained server out = ok (.Err .Finished, drained, out)
  statusEmpty : sockets.tcp.TcpSockets.status Net.tcp drained server = ok (.Ok empty)
  release : sockets.SocketSet.release_tcp Net.tcp Net.udp { s₉ with tcp := drained } server =
    ok (.Ok (), released)
  reuse : Reuse server client hello out released

structure ClosedRead.Facts {server client : sockets.TcpHandle} {out : Slice U8} {s₉ : Net.Sockets}
    (r : ClosedRead server client out s₉) : Prop where
  count : r.count.val = hello.length
  closed : r.closed.state = .Closed ∧ r.closed.can_recv = true ∧ r.closed.recv_queue.val = hello.length
  filled : Reads r.filled hello out
  empty : r.empty.state = .Closed ∧ r.empty.can_recv = false ∧ r.empty.recv_queue = 0#usize
  reuse : r.reuse.Facts

section

variable {server client : sockets.TcpHandle} {out : Slice U8} {iface0 iface3 iface6 iface9 : Net.Iface}
  {ss s₃ s₆ s₉ : Net.Sockets}

def unreadOf (mintedServer : server.tag ≠ 0#u64) (mintedClient : client.tag ≠ 0#u64)
    (send : SecondSend client iface0 ss iface3 s₃) (fin : PeerFin client iface3 s₃ iface6 s₆)
    (closes : RowCloses server iface6 s₆ iface9 s₉) (read : ClosedRead server client out s₉)
    (same_ : read.count = send.count) : UnreadEnd server client hello out iface0 ss where
  mintedServer := mintedServer
  mintedClient := mintedClient
  iface1 := send.iface1
  iface2 := send.iface2
  iface3 := iface3
  iface4 := fin.iface4
  iface5 := fin.iface5
  iface6 := iface6
  iface7 := closes.iface7
  iface8 := closes.iface8
  iface9 := iface9
  s₁ := send.s₁
  s₂ := send.s₂
  s₃ := s₃
  s₄ := fin.s₄
  s₅ := fin.s₅
  s₆ := s₆
  s₇ := closes.s₇
  s₈ := closes.s₈
  s₉ := s₉
  released := read.released
  queued := send.queued
  clientClosed := fin.clientClosed
  serverClosed := closes.serverClosed
  drained := read.drained
  sent := send.sent
  seen := send.seen
  fin := fin.fin
  finAck := fin.finAck
  lastFin := closes.lastFin
  lastAck := closes.lastAck
  filled := read.filled
  count := send.count
  closed := read.closed
  empty := read.empty
  send := send.send
  poll₁ := send.poll₁
  poll₂ := send.poll₂
  poll₃ := send.poll₃
  closeClient := fin.closeClient
  poll₄ := fin.poll₄
  poll₅ := fin.poll₅
  poll₆ := fin.poll₆
  closeServer := closes.closeServer
  poll₇ := closes.poll₇
  poll₈ := closes.poll₈
  poll₉ := closes.poll₉
  statusClosed := read.statusClosed
  read := same_ ▸ read.read
  again := read.again
  statusEmpty := read.statusEmpty
  release := read.release
  reuse := read.reuse

theorem unreadOf_facts (mintedServer : server.tag ≠ 0#u64) (mintedClient : client.tag ≠ 0#u64)
    (send : SecondSend client iface0 ss iface3 s₃) (fin : PeerFin client iface3 s₃ iface6 s₆)
    (closes : RowCloses server iface6 s₆ iface9 s₉) (read : ClosedRead server client out s₉) (facts : read.Facts)
    (same_ : read.count = send.count) :
    (unreadOf mintedServer mintedClient send fin closes read same_).Facts where
  count := send.all
  sent := send.carries
  closed := facts.closed
  filled := facts.filled
  empty := facts.empty
  reuse := facts.reuse

end

#print axioms unreadOf
#print axioms unreadOf_facts

end StackGlue.Poll.TcpLoopback
