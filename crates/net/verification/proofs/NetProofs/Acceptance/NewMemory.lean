import NetProofs.Acceptance.Builder
import StackProofs.Acceptance.Refused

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

/-- `places` is the memory of a TCP socket that asks for `asked`. It holds 256 runs of early data if the program named no
number. The scoreboard has a run for each two segments of 536 octets (RFC 9293 3.7.1) that fit the send buffer, and one more.
The table of a connection's sent packets' boundaries has two places for each 17 octets of the send buffer and four more. -/
structure PlacesFor (asked : sockets.layout.TcpBuffers) (places : sockets.layout.TcpPlaces) : Prop where
  receive : places.receive = asked.receive_bytes
  send : places.send = asked.send_bytes
  early : places.early = asked.early_runs.getD 256#usize
  scoreboard : places.scoreboard.val = asked.send_bytes.val / 1072 + 1
  flights : places.flights.val = 2 * (asked.send_bytes.val / 17 + 2)

/-- A socket's memory is of one size. -/
theorem PlacesFor.one {asked : sockets.layout.TcpBuffers} {places places' : sockets.layout.TcpPlaces}
    (first : PlacesFor asked places) (second : PlacesFor asked places') : places = places' := by
  cases places; cases places'
  obtain ⟨rfl, rfl, rfl, runs, flights⟩ := first
  obtain ⟨rfl, rfl, rfl, runs', flights'⟩ := second
  cases UScalar.eq_of_val_eq (runs.trans runs'.symm)
  cases UScalar.eq_of_val_eq (flights.trans flights'.symm)
  rfl

/-- Each socket of the groups, the first group's first, with its sizes. -/
def eachOf {B : Type} (groups : Slice (Usize × B)) : List B :=
  groups.val.flatMap fun group => List.replicate group.1.val group.2

/-- The memory that a new network gives a TCP socket: what it asks for, or, when the heap has memory to give later, none.
A socket then takes its own when it opens. -/
def StartPlaces {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) (asked : sockets.layout.TcpBuffers)
    (places : sockets.layout.TcpPlaces) : Prop :=
  heap.LATER = ok true ∧ places = ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩ ∨
    heap.LATER = ok false ∧ PlacesFor asked places

/-- The same for a UDP socket: the size of each of its two queues. -/
def StartQueues {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) (asked : sockets.layout.UdpBuffers)
    (sizes : fictionet_layer_udp.memory.QueueSizes) : Prop :=
  heap.LATER = ok true ∧ sizes = ⟨0#usize, 0#usize⟩ ∨ heap.LATER = ok false ∧ sizes = ⟨asked.datagrams, asked.bytes⟩

/-- `row` is a CLOSED connection on new memory for a socket that asks for `asked`. -/
def NewTcpRow {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) (asked : sockets.layout.TcpBuffers)
    (row : HeapTcpRow) : Prop :=
  ∃ places rx tx early sacked flights, StartPlaces heap asked places ∧
    Times places.receive 0#u8 rx ∧ Times places.send 0#u8 tx ∧
    Times places.early fictionet_layer_tcp.assemble.Run.EMPTY early ∧
    Times places.scoreboard fictionet_layer_tcp.assemble.Run.EMPTY sacked ∧
    Times places.flights fictionet_layer_tcp.assemble.Run.EMPTY flights ∧
    closedRow rx tx early sacked flights = ok row

/-- `row` is an unbound UDP socket on two new queues, for a socket that asks for `asked`. -/
def NewUdpRow {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) (asked : sockets.layout.UdpBuffers)
    (row : HeapUdpRow) : Prop :=
  ∃ sizes rxMeta txMeta rx tx rxQueue txQueue, StartQueues heap asked sizes ∧
    Times sizes.entries fictionet_layer_udp.Meta.EMPTY rxMeta ∧ Times sizes.entries fictionet_layer_udp.Meta.EMPTY txMeta ∧
    Times sizes.payload_bytes 0#u8 rx ∧ Times sizes.payload_bytes 0#u8 tx ∧
    newQueue rxMeta rx = ok rxQueue ∧ newQueue txMeta tx = ok txQueue ∧ row = unboundRow rxQueue txQueue

/-- New heap memory for `limits`: a CLOSED connection and an unbound UDP socket for each that is asked for, in the order
of the groups. The tables of the sockets have no place to spare, and grow from `later`, that of TCP from the first and that
of UDP from the second. -/
structure NewMemory {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) (limits : NetLimits)
    (later : G × G) (memory : HeapMemory A G) : Prop where
  tcpRows : List.Forall₂ (NewTcpRow heap) (eachOf limits.tcp) memory.tcp_rows.table.written.slice.val ∧
    IsFull memory.tcp_rows.table
  tcpOwed : Times limits.resets fictionet_layer_tcp.NO_RESET memory.tcp_owed
  tcpEntries : ∃ count : Usize, count.val = (eachOf limits.tcp).length ∧
    TimesFull count sockets.TcpEntry.EMPTY memory.tcp_entries
  udpRows : List.Forall₂ (NewUdpRow heap) (eachOf limits.udp) memory.udp_rows.table.written.slice.val ∧
    IsFull memory.udp_rows.table
  later : (memory.tcp_rows.heap, memory.udp_rows.heap) = later
  udpAddresses : memory.udp_addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  udpEntries : ∃ count : Usize, count.val = (eachOf limits.udp).length ∧
    TimesFull count sockets.UdpEntry.EMPTY memory.udp_entries

/-! ## The places for neighbours -/

/-- The most datagrams that one socket's queue has places for. A group of no sockets has no queue. -/
def mostDatagrams (groups : Slice (Usize × UdpSizes)) : Nat :=
  (eachOf groups).foldr (fun sizes most => max sizes.datagrams.val most) 0

/-- The places for neighbours of each family: as many as were asked for; and when none were, one for each
socket or for each datagram in one socket's queue, whichever is more, and 64 at least. -/
def neighboursFor (limits : NetLimits) : Nat :=
  match limits.neighbors with
  | .Set count => count.val
  | .ForSockets => max 64 (max ((eachOf limits.tcp).length + (eachOf limits.udp).length) (mostDatagrams limits.udp))

/-- The places for what the link has to tell IP: one for each neighbour that does not answer, and 16 more. -/
def noticesFor (limits : NetLimits) : Nat := 16 + 2 * neighboursFor limits

/-- New arenas of a link: every place is empty, there are as many as `limits` asks for, and what has no block is as
`Arenas::on` gives it. -/
structure NewLinkMemory (limits : NetLimits) (arenas : HeapLink) : Prop where
  neighbours : arenas.neighbours.slice.val = List.replicate (neighboursFor limits) fictionet_layer_link.NO_NEIGHBOUR
  neighbours6 : arenas.neighbours6.slice.val = List.replicate (neighboursFor limits) fictionet_layer_link.nd.NO_NEIGHBOUR6
  notices : arenas.owed_up.slice.val = List.replicate (noticesFor limits) fictionet_layer_link.NOTHING_UP
  own : arenas.own = Std.Array.repeat 4#usize fictionet_layer_link.nd.NO_OWN
  destinations6 : arenas.destinations6 = Std.Array.repeat 8#usize fictionet_layer_link.nd.NO_DEST6
  owed : arenas.owed = Std.Array.repeat 8#usize fictionet_layer_link.NOTHING_OWED
  rest : fictionet_layer_link.memory.ArenasMArrayU324Clause0_NeighboursClause0_OwnClause0_Neighbours6ArrayRouter62Clause0_Destinations6Clause0_OwedClause0_OwedUp.on
    LinkMemory.owned.mem arenas.neighbours arenas.neighbours6 arenas.owed_up arenas.own arenas.destinations6 arenas.owed = ok arenas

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

/-- The places for ICMP messages: those `limits` asks for, and one for the Time Exceeded of each of the four datagrams that can be
in reassembly. -/
def messagesFor (limits : NetLimits) : Nat := limits.icmp_messages.val + 4

/-- The octets of the four Time Exceeded, the longest there can be: the Echo Reply to the longest datagram, with the IPv6
header, or the 1280 octets that no ICMPv6 error exceeds (RFC 4443 section 2.4 (c)). -/
def endBytesFor (limits : NetLimits) : Nat := 4 * min (dataFor limits + 40) 1280

/-- The octets of the ICMP messages: those of the four Time Exceeded, and each other one can be such a reply. -/
def messageBytesFor (limits : NetLimits) : Nat := limits.icmp_messages.val * (dataFor limits + 40) + endBytesFor limits

/-- The octets that a new network has for them: all, or, when the heap has memory to give later, those of the four Time Exceeded
and of four IPv4 errors of 576 octets (RFC 1812 section 4.3.2.3). -/
def startBytesFor {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) (limits : NetLimits) (octets : Nat) : Prop :=
  heap.LATER = ok true ∧ octets = endBytesFor limits + 4 * 576 ∨ heap.LATER = ok false ∧ octets = messageBytesFor limits

/-- New arenas of IP: there are the places for ICMP messages (`messagesFor`), none is taken, their octets grow from `later`, no table has
an entry, and what has no block is as `Arenas::on` gives it. -/
structure NewIpMemory {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) (limits : NetLimits) (later : G)
    (arenas : HeapIp A G) : Prop where
  reassembly : arenas.reassembly.slice.val = List.replicate (reassemblyFor limits) 0#u8
  /-- They hold datagrams that long, or of 65,536 octets of data, more than any datagram has. -/
  holds : ∃ data, fictionet_layer_ip.memory.data_in arenas.reassembly.len fictionet_layer_ip.reasm.SLOTS = ok data ∧
    data.val = min (dataFor limits) 65536
  messages : arenas.messages.slice.val = List.replicate (messagesFor limits) fictionet_layer_ip.icmp.NO_MESSAGE
  messageBytes : ∃ octets : Usize, startBytesFor heap limits octets.val ∧ TimesFull octets 0#u8 arenas.message_bytes.table
  later : arenas.message_bytes.heap = later
  slots : arenas.slots = Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
  routes4 : arenas.routes4 = Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE4
  routes6 : arenas.routes6 = Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE6
  pathMtu4 : arenas.path_mtu4 = Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU4
  pathMtu6 : arenas.path_mtu6 = Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU6
  rest : fictionet_layer_ip.memory.ArenasOwnedIpArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABBoxedArrayPathMtu461ABoxedArrayPmtu661A.on
    (A := Unit) (fictionet_net.iface.heap.OnHeapU8AH.Insts.Fictionet_layer_ipMemoryMessageOctets heap) arenas.reassembly
    arenas.messages arenas.message_bytes arenas.slots arenas.routes4 arenas.routes6 arenas.path_mtu4 arenas.path_mtu6 = ok arenas

/-! ## The limits -/

/-- The limits are ones a network can have: room for a reset; buffers the 16-bit window and its
scale can name (RFC 7323 2.3 has the window stay under 2^30; the code takes half of what a `usize`
counts); queues with an entry, and with room for the longest datagram that comes whole in an
Ethernet frame of 1500 octets, 1452 octets of data over IPv6; more places for neighbours than
for default routers; packets that every link carries (RFC 791 section 3.2, 68 octets); and a place for an ICMP message
for each of the four datagrams that can be in reassembly. -/
def Taken (limits : NetLimits) : Prop :=
  limits.resets.val ≠ 0 ∧
    (∀ group ∈ limits.tcp.val, group.2.receive_bytes.val ≤ Usize.max / 2 ∧ group.2.send_bytes.val ≤ Usize.max / 2) ∧
    (∀ group ∈ limits.udp.val, StackAccept.UdpBuffersFit group.2) ∧
    fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits ∧
    68 ≤ limits.packet_bytes.val ∧ 4 ≤ limits.icmp_messages.val

/-- The sums and products of `Limits::layout`: how many sockets there are of each kind; the places for
what the link has to tell IP, which are more than its places for neighbours; and the octets for IP packets. -/
def Fits (limits : NetLimits) : Prop :=
  (eachOf limits.tcp).length ≤ Usize.max ∧ (eachOf limits.udp).length ≤ Usize.max ∧
    noticesFor limits ≤ Usize.max ∧ reassemblyFor limits ≤ Usize.max ∧ messageBytesFor limits ≤ Usize.max

/-- The rows can be numbered: a handle names its row with a `u32`; and the ring of owed
resets is at most half of what a `usize` counts. -/
def RowsNumbered (limits : NetLimits) : Prop :=
  (eachOf limits.tcp).length ≤ U32.max ∧ (eachOf limits.udp).length ≤ U32.max ∧ limits.resets.val ≤ Usize.max / 2

end NetAccept
