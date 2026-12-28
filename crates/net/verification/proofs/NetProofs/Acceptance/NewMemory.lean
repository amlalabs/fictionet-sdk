import NetProofs.Acceptance.Builder

/-! # The memory a network is made on

What `crates/net/src/iface/owned.rs` asks of the allocator for a socket set (`Room`), and what it writes
in what it is given (`NewMemory`).

**The allocator's answer is a model written by hand**, `alloc.vec.Vec.refused` in
`crates/net/verification/proofs/NetModels/TryReserveExact.lean`: Aeneas has none of `Vec::try_reserve_exact`. It
has no value a proof can see, and it depends only on the type of the values, the length of the
vector and the count asked for. So two equal requests are both granted or both refused, and **a run
where the allocator grants the first of two equal requests and refuses the second is covered by no
theorem**. Such requests are made: every TCP row after the first asks what the first did, and so
do the two queues of a UDP socket, and a second network of the same limits. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-! ## What the allocator is asked -/

/-- The allocator gives a new, empty vector room for `n` values of `T`: `room` of `owned.rs`. -/
def Gives (T : Type) (n : Usize) : Prop := alloc.vec.Vec.refused T 0#usize n = none

/-- A TCP row and a UDP row on the heap. -/
abbrev HeapTcpRow := fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
abbrev HeapUdpRow := fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)

/-- The allocator gives all that `set_memory` asks for `cfg`: each table, and what one row has, which
is asked only when there is a row. A connection has its two buffers, the table of its early text, its
scoreboard, and the boundaries of its sent packets, two for each 17 octets of the send buffer and
four more. A UDP socket has two queues, each of entries and of octets. -/
structure Room (cfg : sockets.layout.SocketConfig) : Prop where
  tcpTable : Gives HeapTcpRow cfg.tcp.connections
  tcpRow : cfg.tcp.connections.val ≠ 0 →
    Gives U8 cfg.tcp.receive_bytes ∧ Gives U8 cfg.tcp.send_bytes ∧
    Gives fictionet_layer_tcp.assemble.Run cfg.tcp.early_runs ∧ Gives fictionet_layer_tcp.assemble.Run cfg.tcp.runs ∧
    ∀ flights : Usize, flights.val = 2 * (cfg.tcp.send_bytes.val / 17 + 2) → Gives fictionet_layer_tcp.assemble.Run flights
  tcpOwed : Gives fictionet_layer_tcp.Owed cfg.tcp.resets
  tcpEntries : Gives sockets.TcpEntry cfg.tcp.connections
  udpTable : Gives HeapUdpRow cfg.udp.sockets
  udpRow : cfg.udp.sockets.val ≠ 0 →
    Gives fictionet_layer_udp.Meta cfg.udp.entries ∧ Gives U8 cfg.udp.payload_bytes
  udpEntries : Gives sockets.UdpEntry cfg.udp.sockets

/-! ## What is written in it -/

/-- `v` is `n` times `x`. -/
def Times {α : Type} (n : Usize) (x : α) (v : alloc.vec.Vec α) : Prop := v.slice.val = List.replicate n.val x

/-- An empty queue on heap memory. -/
def newQueue := fictionet_layer_udp.Queue.new
  (alloc.vec.Vec.Insts.CoreConvertAsRefSlice fictionet_layer_udp.Meta)
  (alloc.vec.Vec.Insts.CoreConvertAsMutSlice fictionet_layer_udp.Meta)
  (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)

/-- New heap memory for `cfg`: a CLOSED connection and an unbound UDP socket in each row, on
zeroed buffers of the sizes asked for, and as many rows as asked for. The table of a connection's
sent packets' boundaries has two empty places for each 17 octets of the send buffer and four more. -/
structure NewMemory {D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D}
    (cfg : sockets.layout.SocketConfig) (memory : MemoryOf (heapOf acquire R MB driver)) : Prop where
  tcpRows : ∃ rx tx early sacked flights row, Times cfg.tcp.receive_bytes 0#u8 rx ∧ Times cfg.tcp.send_bytes 0#u8 tx ∧
    Times cfg.tcp.early_runs fictionet_layer_tcp.assemble.Run.EMPTY early ∧
    Times cfg.tcp.runs fictionet_layer_tcp.assemble.Run.EMPTY sacked ∧
    flights.slice.val = List.replicate (2 * (cfg.tcp.send_bytes.val / 17 + 2)) fictionet_layer_tcp.assemble.Run.EMPTY ∧
    fictionet_layer_tcp.conn.Conn.closed_with_flight
      (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)
      (alloc.vec.Vec.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run) rx tx early sacked flights = ok row ∧
    Times cfg.tcp.connections row memory.tcp_rows
  tcpOwed : Times cfg.tcp.resets fictionet_layer_tcp.NO_RESET memory.tcp_owed
  tcpEntries : Times cfg.tcp.connections sockets.TcpEntry.EMPTY memory.tcp_entries
  udpRows : ∃ rxMeta txMeta rx tx rxQueue txQueue row,
    Times cfg.udp.entries fictionet_layer_udp.Meta.EMPTY rxMeta ∧ Times cfg.udp.entries fictionet_layer_udp.Meta.EMPTY txMeta ∧
    Times cfg.udp.payload_bytes 0#u8 rx ∧ Times cfg.udp.payload_bytes 0#u8 tx ∧
    newQueue rxMeta rx = ok rxQueue ∧ newQueue txMeta tx = ok txQueue ∧
    fictionet_net.iface.build.unbound rxQueue txQueue = ok row ∧ Times cfg.udp.sockets row memory.udp_rows
  udpAddresses : memory.udp_addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  udpEntries : Times cfg.udp.sockets sockets.UdpEntry.EMPTY memory.udp_entries

/-! ## The limits -/

/-- The limits are ones a network can have: room for a reset; buffers the 16-bit window and its
scale can name (RFC 7323 2.3 has the window stay under 2^30; the code takes half of what a `usize`
counts); queues with an entry, and with room for the longest datagram that comes whole in an
Ethernet frame of 1500 octets, 1452 octets of data over IPv6. -/
def Taken (cfg : sockets.layout.SocketConfig) : Prop :=
  cfg.tcp.resets.val ≠ 0 ∧ cfg.tcp.receive_bytes.val ≤ Usize.max / 2 ∧ cfg.tcp.send_bytes.val ≤ Usize.max / 2 ∧
    cfg.udp.entries.val ≠ 0 ∧ 1452 ≤ cfg.udp.payload_bytes.val

/-- The sums and products of `Limits::layout`: what all the rows have of octets and of runs, and what
one row has; the queues of all the UDP sockets, their entries and their octets. -/
def Fits (cfg : sockets.layout.SocketConfig) : Prop :=
  cfg.tcp.connections.val * (cfg.tcp.receive_bytes.val + cfg.tcp.send_bytes.val) ≤ Usize.max ∧
    cfg.tcp.connections.val * (cfg.tcp.early_runs.val + cfg.tcp.runs.val + 2 * (cfg.tcp.send_bytes.val / 17 + 2)) ≤ Usize.max ∧
    cfg.tcp.receive_bytes.val + cfg.tcp.send_bytes.val ≤ Usize.max ∧
    cfg.tcp.early_runs.val + cfg.tcp.runs.val + 2 * (cfg.tcp.send_bytes.val / 17 + 2) ≤ Usize.max ∧
    2 * cfg.udp.sockets.val ≤ Usize.max ∧ 2 * cfg.udp.sockets.val * cfg.udp.entries.val ≤ Usize.max ∧
    2 * cfg.udp.sockets.val * cfg.udp.payload_bytes.val ≤ Usize.max

/-- The rows can be numbered: a handle names its row with a `u32`; and the ring of owed
resets is at most half of what a `usize` counts. -/
def RowsNumbered (cfg : sockets.layout.SocketConfig) : Prop :=
  cfg.tcp.connections.val ≤ U32.max ∧ cfg.udp.sockets.val ≤ U32.max ∧ cfg.tcp.resets.val ≤ Usize.max / 2

end NetAccept
