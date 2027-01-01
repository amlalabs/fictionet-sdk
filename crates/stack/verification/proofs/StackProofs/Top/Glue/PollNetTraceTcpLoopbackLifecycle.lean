import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleCalls
import StackProofs.Top.Glue.PollPublicTcpLoopbackAdd

/-! # A TCP connection from its handshake to the next socket on its row

A network is constructed with two or three TCP rows over owned storage, and one connection runs
between two of its sockets: the handshake, six octets there and back, and a close from both sides.
With two rows the listener finds no free row after the accept; with three it listens again on a
fresh one, until the end. Each of the two ends gives the accepted socket's row out again, one
generation on, and every call refuses the old handle and changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- The six octets `hello` and a line end. -/
def hello : Slice U8 := Slice.from [104#u8, 101#u8, 108#u8, 108#u8, 111#u8, 10#u8] (by scalar_tac)

/-- The settings a socket is made with, which the listener keeps: an ACK waits 10 ms at most. -/
def listenerOptions : sockets.tcp.TcpOptions where
  timeout := none
  keep_alive := none
  ack_delay := some ⟨0#u64, 10000000#u32, by decide⟩
  nagle_enabled := true
  hop_limit := none
  tos := 0#u8
  congestion_control := .Reno
  timestamps := false

/-- The same with an ACK at once. -/
def ackAtOnce : sockets.tcp.TcpOptions := { listenerOptions with ack_delay := none }

/-- A frame with `data` behind 20 octets of IPv4 and 20 of TCP. -/
def Carries (frame data : Slice U8) : Prop := frame.length = 40 + data.length ∧ frame.val.drop 40 = data.val

/-- A read of `data` into `out`: its octets first, and the rest of `out` as it was. -/
def Reads (filled data out : Slice U8) : Prop := filled.val = data.val ++ out.val.drop data.length

/-- What every constructed start has: the caller's choices, 8192 octets of buffer each way for each
of `rows` connections, and no cookie key. -/
structure Started (rows : Usize) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) {iface0 : Net.Iface} {ss : Net.Sockets}
    (start : PublicNetStart Net (rest iface0 ss)) : Prop where
  now : start.now = ⟨0#u64⟩
  linkSources : start.linkSources = sources
  ports : start.ports = ports
  id : start.id = id
  tcpKey : start.tcpKey = tcpKey
  cookieKey : start.cookieKey = none
  rows : start.tcpCfg.connections = rows
  room : ∀ i row, Net.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
    start.tcpHost.rows i = ok (some row) → LoopbackRoom row

structure Opening.Facts {serverPort clientPort : U16} {iface0 : Net.Iface} {ss : Net.Sockets}
    (o : Opening serverPort clientPort iface0 ss) : Prop where
  serverRow : o.server.row = 0#u32
  clientRow : o.client.row = 1#u32
  accepted : o.accepted.state = .Established

structure Echo.Facts {server client : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {data scratch out : Slice U8} {iface0 : Net.Iface} {ss : Net.Sockets}
    (e : Echo server client options data scratch out iface0 ss) : Prop where
  count : e.count.val = data.length
  past : e.past.val = data.length + 1
  sent : Carries e.sent data
  back : Carries e.back data
  peeked : Reads e.peeked data scratch
  filled : Reads e.filled data out

/-- The row of `old` again, one generation on, with nothing of the connection before it. The client
waits out old segments on its own row. -/
structure Reuse.Facts {old client : sockets.TcpHandle} {data out : Slice U8} {ss : Net.Sockets}
    (r : Reuse old client data out ss) : Prop where
  row : r.handle.row = old.row
  tag : r.handle.tag ≠ old.tag
  generation : ∃ before after, ss.tcp.entries.val[old.row.val]? = some before ∧
    r.reused.tcp.entries.val[old.row.val]? = some after ∧ after.generation.val = before.generation.val + 1 ∧
    after.tag = r.handle.tag
  empty : r.empty.state = .Closed ∧ r.empty.recv_queue = 0#usize ∧ r.empty.send_queue = 0#usize
  peer : r.peer.state = .TimeWait

/-- What TCP hands over next, if anything: the native pull a poll makes. -/
abbrev handsOver (host : fictionet_layer_tcp.Tcp Net.TM Net.B Net.G Net.C Net.O) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
    Net.tcp.fictionet_layer_tcpmemoryMemoryInst host 0#u64

/-- What the last poll does with the released row. `received` is what its native receive leaves, from
the state the poll starts at: the ACK of the FIN has closed the row, and TCP has one report, that
this connection closed normally. The entry of the row was leaving before the poll and is free after
it, at the same generation. -/
structure ReleasedEnd.Swept {server client : sockets.TcpHandle} {data out : Slice U8} {iface0 : Net.Iface}
    {ss : Net.Sockets} (e : ReleasedEnd server client data out iface0 ss) : Prop where
  report : ∃ iface' received closed named host host',
    iface.ingress.InterfaceOf.receive_frames true false Net.link.mem Net.ip.mem Net.driver Net.tcp Net.udp e.iface4 ⟨0#u64⟩ ⟨[e.lastAck], none⟩
      e.s₄ = ok (true, iface', ⟨[], none⟩, received) ∧
    received.tcp.host.rows.val[server.row.val]? = some closed ∧ closed.incarnation.state = .Closed ∧
    handsOver received.tcp.host = ok (.Up (.Report ⟨named, .ClosedNormally⟩), host) ∧
    named.row.val = server.row.val ∧ named.generation = closed.generation ∧ handsOver host = ok (.Nothing, host')
  entry : ∃ leaving free, e.s₄.tcp.entries.val[server.row.val]? = some leaving ∧ leaving.state = .Leaving ∧
    e.s₅.tcp.entries.val[server.row.val]? = some free ∧ free.state = .Free ∧ free.generation = leaving.generation

structure ReleasedEnd.Facts {server client : sockets.TcpHandle} {data out : Slice U8} {iface0 : Net.Iface}
    {ss : Net.Sockets} (e : ReleasedEnd server client data out iface0 ss) : Prop where
  waiting : e.waiting.state = .CloseWait ∧ e.waiting.may_recv = false ∧ e.waiting.recv_queue = 0#usize ∧
    e.waiting.send_queue = 0#usize
  swept : e.Swept
  reuse : e.reuse.Facts

structure UnreadEnd.Facts {server client : sockets.TcpHandle} {data out : Slice U8} {iface0 : Net.Iface}
    {ss : Net.Sockets} (e : UnreadEnd server client data out iface0 ss) : Prop where
  count : e.count.val = data.length
  sent : Carries e.sent data
  closed : e.closed.state = .Closed ∧ e.closed.can_recv = true ∧ e.closed.recv_queue.val = data.length
  filled : Reads e.filled data out
  empty : e.empty.state = .Closed ∧ e.empty.can_recv = false ∧ e.empty.recv_queue = 0#usize
  reuse : e.reuse.Facts

/-- The listener on its fresh row still listens. -/
def StillListens (listener : Option sockets.TcpHandle) (ss : Net.Sockets) : Prop :=
  ∀ handle, listener = some handle → handle.row = 2#u32 ∧
    ∃ status, sockets.tcp.TcpSockets.status Net.tcp ss.tcp handle = ok (.Ok status) ∧ status.state = .Listen

/-- The whole run on a network of `rows` TCP rows, to either end. `listener` is the listener's fresh
row, if it found one. -/
def Runs (rows : Usize) (listens : Bool) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16)
    (scratch out : Slice U8) : Prop :=
  ∃ (iface0 : Net.Iface) (ss : Net.Sockets)
    (start : PublicNetStart Net (rest iface0 ss)) (o : Opening serverPort clientPort iface0 ss)
    (listener : Option sockets.TcpHandle) (open_ : Net.Sockets)
    (_rearm : Rearm serverPort listenerOptions o.s₄ listener open_)
    (e : Echo o.server o.client ackAtOnce hello scratch out o.iface5 open_),
    Started rows sources ports ipv4Ids id tcpKey start ∧ o.Facts ∧ listener.isSome = listens ∧ e.Facts ∧
    (∃ last : ReleasedEnd o.server o.client hello out e.iface5 e.s₅,
      last.Facts ∧ StillListens listener last.reuse.reused) ∧
    (∃ last : UnreadEnd o.server o.client hello out e.iface5 e.s₅,
      last.Facts ∧ StillListens listener last.reuse.reused)

end StackGlue.Poll.TcpLoopback
