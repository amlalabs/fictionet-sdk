import NetProofs.Acceptance.Builder

/-! # The memory a network is made on

What `crates/net/src/iface/owned.rs` writes in the blocks a heap gives it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open _root_.Link.Calls (LinkMemory)
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace NetAccept

/-! ## What is written in it -/

/-- `v` is `n` times `x`. -/
def Times {α : Type} (n : Usize) (x : α) (v : alloc.vec.Vec α) : Prop := v.slice.val = List.replicate n.val x

/-- `table` is full with `n` times `x`. -/
def TimesFull {A α : Type} (n : Usize) (x : α) (table : fictionet_block.table.Table α A) : Prop :=
  Times n x table.written ∧ table.size = n

/-- New heap memory for `cfg`: a CLOSED connection and an unbound UDP socket in each row, on
zeroed buffers of the sizes asked for, and as many rows as asked for. The table of a connection's
sent packets' boundaries has two empty places for each 17 octets of the send buffer and four more. The tables of the
UDP sockets have no place to spare, and grow from `later`. -/
structure NewMemory {A G : Type} (cfg : sockets.layout.SocketConfig) (later : G) (memory : HeapMemory A G) : Prop where
  tcpRows : ∃ rx tx early sacked flights row, Times cfg.tcp.receive_bytes 0#u8 rx ∧ Times cfg.tcp.send_bytes 0#u8 tx ∧
    Times cfg.tcp.early_runs fictionet_layer_tcp.assemble.Run.EMPTY early ∧
    Times cfg.tcp.runs fictionet_layer_tcp.assemble.Run.EMPTY sacked ∧
    flights.slice.val = List.replicate (2 * (cfg.tcp.send_bytes.val / 17 + 2)) fictionet_layer_tcp.assemble.Run.EMPTY ∧
    closedRow rx tx early sacked flights = ok row ∧
    Times cfg.tcp.connections row memory.tcp_rows
  tcpOwed : Times cfg.tcp.resets fictionet_layer_tcp.NO_RESET memory.tcp_owed
  tcpEntries : Times cfg.tcp.connections sockets.TcpEntry.EMPTY memory.tcp_entries
  udpRows : ∃ rxMeta txMeta rx tx rxQueue txQueue,
    Times cfg.udp.entries fictionet_layer_udp.Meta.EMPTY rxMeta ∧ Times cfg.udp.entries fictionet_layer_udp.Meta.EMPTY txMeta ∧
    Times cfg.udp.payload_bytes 0#u8 rx ∧ Times cfg.udp.payload_bytes 0#u8 tx ∧
    newQueue rxMeta rx = ok rxQueue ∧ newQueue txMeta tx = ok txQueue ∧
    TimesFull cfg.udp.sockets (unboundRow rxQueue txQueue) memory.udp_rows.table
  later : memory.udp_rows.heap = later
  udpAddresses : memory.udp_addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  udpEntries : TimesFull cfg.udp.sockets sockets.UdpEntry.EMPTY memory.udp_entries

/-! ## The places for neighbours -/

/-- The places for neighbours of each family: as many as `Limits::neighbors` set; and when it set none, one for each
socket or for each datagram in one socket's queue, whichever is more, and 64 at least. -/
def neighboursFor (limits : NetLimits) : Nat :=
  match limits.neighbors with
  | .Set count => count.val
  | .ForSockets => max 64 (max (limits.tcp.connections.val + limits.udp.sockets.val) limits.udp.entries.val)

/-- The places for what the link has to tell IP: one for each neighbour that does not answer, and 16 more. -/
def noticesFor (limits : NetLimits) : Nat := 16 + 2 * neighboursFor limits

/-- New arenas of a link: every place is empty, there are as many as `limits` asks for, and the tables it does not size
are those `Arenas::on` gives. -/
structure NewLinkMemory (limits : NetLimits) (arenas : HeapLink) : Prop where
  neighbours : arenas.neighbours.slice.val = List.replicate (neighboursFor limits) fictionet_layer_link.NO_NEIGHBOUR
  neighbours6 : arenas.neighbours6.slice.val = List.replicate (neighboursFor limits) fictionet_layer_link.nd.NO_NEIGHBOUR6
  notices : arenas.owed_up.slice.val = List.replicate (noticesFor limits) fictionet_layer_link.NOTHING_UP
  rest : fictionet_layer_link.memory.ArenasMArrayU324Clause0_NeighboursArrayOwn4Clause0_Neighbours6ArrayRouter62ArrayDest68ArrayOwed8Clause0_OwedUp.on
    LinkMemory.owned.mem arenas.neighbours arenas.neighbours6 arenas.owed_up = ok arenas

/-! ## The memory for IP packets -/

/-- The data octets of the longest datagram IP puts back together, in blocks of eight octets (RFC 791 section 3.2): what
a packet of `Limits::packet_bytes` has after the shortest header, and one of 576 octets at least (RFC 1122 section
3.3.2); and where such a packet can go over IPv6, what an IPv6 packet of 1500 octets has after its header (RFC 8200
section 5). -/
def dataFor (limits : NetLimits) : Nat :=
  (max (max limits.packet_bytes.val 576 - 20) (if 1280 ≤ limits.packet_bytes.val then 1500 - 40 else 0) + 7) / 8 * 8

/-- The octets for four datagrams that are put together at once (`reasm.SLOTS`), and as many again as one of them has for a
packet that the host sends to an address of its own: it does not go to the device, so the host writes it here and takes it in
from here, while the four may be in use. Each has a head of 128 octets, its data, and a bit for each eight octets of data. -/
def reassemblyFor (limits : NetLimits) : Nat := 5 * (128 + dataFor limits + dataFor limits / 8)

/-- The octets of the ICMP messages: each of them can be the Echo Reply to the longest datagram, with the IPv6 header. -/
def messageBytesFor (limits : NetLimits) : Nat := limits.icmp_messages.val * (dataFor limits + 40)

/-- New arenas of IP: there are as many places for ICMP messages as `limits` asks for, none is taken, and the tables it
does not size are those `Arenas::on` gives. -/
structure NewIpMemory (limits : NetLimits) (arenas : HeapIp) : Prop where
  reassembly : arenas.reassembly.slice.val = List.replicate (reassemblyFor limits) 0#u8
  /-- They hold datagrams that long, or of 65,536 octets of data, more than any datagram has. -/
  holds : ∃ data, fictionet_layer_ip.memory.data_in arenas.reassembly.len fictionet_layer_ip.reasm.SLOTS = ok data ∧
    data.val = min (dataFor limits) 65536
  messages : arenas.messages.slice.val = List.replicate limits.icmp_messages.val fictionet_layer_ip.icmp.NO_MESSAGE
  messageBytes : arenas.message_bytes.slice.val = List.replicate (messageBytesFor limits) 0#u8
  rest : fictionet_layer_ip.memory.ArenasOwnedIpArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4BlockU8ABlockMessageABlockU8AArrayPathMtu461ArrayPmtu661.on
    (A := Unit) arenas.reassembly arenas.messages arenas.message_bytes = ok arenas

/-! ## The limits -/

/-- The limits are ones a network can have: room for a reset; buffers the 16-bit window and its
scale can name (RFC 7323 2.3 has the window stay under 2^30; the code takes half of what a `usize`
counts); queues with an entry, and with room for the longest datagram that comes whole in an
Ethernet frame of 1500 octets, 1452 octets of data over IPv6; more places for neighbours than
for default routers; packets that every link carries (RFC 791 section 3.2, 68 octets); and a place for an ICMP message
for each of the four datagrams that can be in reassembly. -/
def Taken (limits : NetLimits) : Prop :=
  limits.tcp.resets.val ≠ 0 ∧ limits.tcp.receive_bytes.val ≤ Usize.max / 2 ∧ limits.tcp.send_bytes.val ≤ Usize.max / 2 ∧
    limits.udp.entries.val ≠ 0 ∧ 1452 ≤ limits.udp.payload_bytes.val ∧
    fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits ∧
    68 ≤ limits.packet_bytes.val ∧ 4 ≤ limits.icmp_messages.val

/-- The sums and products of `Limits::layout`: what all the rows have of octets and of runs, and what
one row has; the queues of all the UDP sockets, their entries and their octets; the places for
what the link has to tell IP, which are more than its places for neighbours; and the octets for IP packets. -/
def Fits (limits : NetLimits) : Prop :=
  limits.tcp.connections.val * (limits.tcp.receive_bytes.val + limits.tcp.send_bytes.val) ≤ Usize.max ∧
    limits.tcp.connections.val * (limits.tcp.early_runs.val + limits.tcp.runs.val + 2 * (limits.tcp.send_bytes.val / 17 + 2)) ≤ Usize.max ∧
    limits.tcp.receive_bytes.val + limits.tcp.send_bytes.val ≤ Usize.max ∧
    limits.tcp.early_runs.val + limits.tcp.runs.val + 2 * (limits.tcp.send_bytes.val / 17 + 2) ≤ Usize.max ∧
    2 * limits.udp.sockets.val ≤ Usize.max ∧ 2 * limits.udp.sockets.val * limits.udp.entries.val ≤ Usize.max ∧
    2 * limits.udp.sockets.val * limits.udp.payload_bytes.val ≤ Usize.max ∧
    noticesFor limits ≤ Usize.max ∧ reassemblyFor limits ≤ Usize.max ∧ messageBytesFor limits ≤ Usize.max

/-- The rows can be numbered: a handle names its row with a `u32`; and the ring of owed
resets is at most half of what a `usize` counts. -/
def RowsNumbered (cfg : sockets.layout.SocketConfig) : Prop :=
  cfg.tcp.connections.val ≤ U32.max ∧ cfg.udp.sockets.val ≤ U32.max ∧ cfg.tcp.resets.val ≤ Usize.max / 2

end NetAccept
