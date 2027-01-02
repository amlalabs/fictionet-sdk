//! A network on memory it owns: one block for each row's buffer, table and
//! queue and for each of the link's tables, made at construction.

use core::alloc::Allocator;
use core::marker::PhantomData;

use fictionet_block::{Block, Filling, Table};
use fictionet_layer_ip::{
    Arenas as IpArenas, FREE, NO_MESSAGE, NO_PMTU4, NO_PMTU6, NO_ROUTE4, NO_ROUTE6, PMTU4_SLOTS,
    PMTU6_SLOTS, ROUTES, SLOTS,
};
use fictionet_layer_link::nd::{ADDRESSES6, DESTS6, NO_DEST6, NO_NEIGHBOUR6, NO_OWN};
use fictionet_layer_link::{Arenas as LinkArenas, NO_NEIGHBOUR, NOTHING_OWED, NOTHING_UP, OWED};
use fictionet_layer_tcp::{Conn, NO_RESET, Owed, RowMemory, Run};
use fictionet_layer_udp::{
    Addresses as UdpAddresses, Bootstrap, Meta, Queue, QueueSizes, RowMemory as UdpRowMemory,
};
use fictionet_stack::sockets::{
    SocketConfig, SocketLayout, TcpBuffers, TcpEntry, TcpMemory, TcpPlaces, UdpBuffers, UdpEntry,
    UdpMemory, queue_sizes,
};

use super::build::{SetMemory, unbound};
use super::heap::{Heap, HeapOf, OnHeap, boxed, more, with};
use crate::memory::{DefaultAllocator, OwnedIp, OwnedLink};
use crate::net::Layout;

/// A TCP row on owned buffers and tables.
pub type OwnedTcpRow<A> = Conn<Block<u8, A>, Block<Run, A>>;
/// A UDP row on owned queues.
pub type OwnedUdpRow<A> = fictionet_layer_udp::Socket<Block<Meta, A>, Block<u8, A>>;

/// TCP memory the set owns, from the allocator `A`. The rows keep the heap `G`,
/// from which more of them come.
pub struct OwnedTcp<A = DefaultAllocator, G = HeapOf<A>>(PhantomData<(A, G)>);

impl<A: Allocator, G: Heap<A>> fictionet_layer_tcp::Memory for OwnedTcp<A, G> {
    type Buffer = Block<u8, A>;
    type Runs = Block<Run, A>;
    type Rows = OnHeap<OwnedTcpRow<A>, A, G>;
    type Owed = Block<Owed, A>;

    fn more_sent(rows: &mut Self::Rows, runs: usize) -> Option<Self::Runs> {
        rows.heap.places(runs, Run::EMPTY)
    }
}

impl<A: Allocator, G: Heap<A>> TcpMemory for OwnedTcp<A, G> {
    type Entries = Table<TcpEntry, A>;

    const AT_OPEN: bool = G::LATER;

    fn row_memory(
        rows: &mut Self::Rows,
        places: &TcpPlaces,
    ) -> Option<RowMemory<Self::Buffer, Self::Runs>> {
        tcp_memory(&mut rows.heap, places)
    }

    fn grow(rows: &mut Self::Rows, entries: &mut Self::Entries) -> bool {
        grow_tcp(rows, entries)
    }
}

/// UDP memory the set owns, from the allocator `A`. The rows keep the heap `G`,
/// from which more of them come.
pub struct OwnedUdp<const ACQUIRE: bool, A = DefaultAllocator, G = HeapOf<A>>(PhantomData<(A, G)>);

impl<const ACQUIRE: bool, A: Allocator, G> fictionet_layer_udp::Memory for OwnedUdp<ACQUIRE, A, G> {
    type Meta = Block<Meta, A>;
    type Payload = Block<u8, A>;
    type Rows = OnHeap<OwnedUdpRow<A>, A, G>;
    type Addresses = UdpAddresses;
    const BOOTSTRAP: Bootstrap = if ACQUIRE {
        Bootstrap::Acquiring
    } else {
        Bootstrap::Off
    };
}

impl<const ACQUIRE: bool, A: Allocator, G: Heap<A>> UdpMemory for OwnedUdp<ACQUIRE, A, G> {
    type Entries = Table<UdpEntry, A>;

    const AT_OPEN: bool = G::LATER;

    fn row_memory(
        rows: &mut Self::Rows,
        sizes: &QueueSizes,
    ) -> Option<UdpRowMemory<Self::Meta, Self::Payload>> {
        udp_memory(&mut rows.heap, sizes)
    }

    fn grow(rows: &mut Self::Rows, entries: &mut Self::Entries) -> bool {
        grow_udp(rows, entries)
    }

    fn set_addresses(held: &mut UdpAddresses, addresses: UdpAddresses) {
        *held = addresses;
    }
}

/// The memory of a network that owns it: the link's and the sockets'.
type OwnedMemory<const ACQUIRE: bool, A, G> = (
    (LinkArenas<OwnedLink<A>>, IpArenas<OwnedIp<A, G>>),
    SetMemory<OwnedTcp<A, G>, OwnedUdp<ACQUIRE, A, G>>,
);

/// The buffers and run tables of one row, or `None` when one is refused.
fn tcp_memory<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    places: &TcpPlaces,
) -> Option<RowMemory<Block<u8, A>, Block<Run, A>>> {
    let Some(receive) = heap.places(places.receive, 0) else {
        return None;
    };
    let send = heap.places(places.send, 0);
    let Some(row) = with(heap, receive, send) else {
        return None;
    };
    let early = heap.places(places.early, Run::EMPTY);
    let Some(row) = with(heap, row, early) else {
        return None;
    };
    let scoreboard = heap.places(places.scoreboard, Run::EMPTY);
    let Some(row) = with(heap, row, scoreboard) else {
        return None;
    };
    let flights = heap.places(places.flights, Run::EMPTY);
    let Some(((((receive, send), early), scoreboard), flights)) = with(heap, row, flights) else {
        return None;
    };
    Some(RowMemory {
        receive,
        send,
        early,
        scoreboard,
        flights,
    })
}

/// A closed row on its own buffers and run tables, or `None` when one is
/// refused.
fn tcp_row<A: Allocator, H: Heap<A>>(heap: &mut H, places: &TcpPlaces) -> Option<OwnedTcpRow<A>> {
    let Some(memory) = tcp_memory(heap, places) else {
        return None;
    };
    Some(Conn::closed_with_flight(
        memory.receive,
        memory.send,
        memory.early,
        memory.scoreboard,
        memory.flights,
    ))
}

/// `count` closed rows, those of each of `groups` in turn: with its buffers, or
/// `bare`, with no memory. `None` when memory for them is refused.
fn tcp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    count: usize,
    groups: &[(usize, TcpBuffers)],
    bare: bool,
) -> Option<Block<OwnedTcpRow<A>, A>> {
    let rows = heap.room(count);
    fill_tcp_rows(heap, rows, groups, bare)
}

/// `tcp_rows`, once there is room for them.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "`at` is below the length of the groups"
)]
fn fill_tcp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    rows: Option<Filling<OwnedTcpRow<A>, A>>,
    groups: &[(usize, TcpBuffers)],
    bare: bool,
) -> Option<Block<OwnedTcpRow<A>, A>> {
    let Some(mut rows) = rows else {
        return None;
    };
    let mut at = 0;
    while at < groups.len() {
        let (count, buffers) = groups[at];
        let places = if bare {
            TcpPlaces::NONE
        } else {
            TcpPlaces::of(&buffers)
        };
        if !push_tcp_rows(heap, &mut rows, count, &places) {
            break;
        }
        at += 1;
    }
    all(heap, rows)
}

/// `count` more closed rows in `rows`, with the places `places` each; `false`
/// when memory for one is refused.
#[expect(clippy::arithmetic_side_effects, reason = "`left` is above zero")]
fn push_tcp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    rows: &mut Filling<OwnedTcpRow<A>, A>,
    count: usize,
    places: &TcpPlaces,
) -> bool {
    let mut left = count;
    while left > 0 {
        let Some(row) = tcp_row(heap, places) else {
            return false;
        };
        _ = rows.push(row);
        left -= 1;
    }
    true
}

/// The block of `rows` when it is full, or else `None`, and `rows` goes back.
fn all<T, A: Allocator, H: Heap<A>>(heap: &mut H, rows: Filling<T, A>) -> Option<Block<T, A>> {
    match rows.full() {
        Ok(rows) => Some(rows),
        Err(rows) => {
            heap.give_back(rows);
            None
        }
    }
}

/// One more row, with no memory, after `rows` and its entry after `entries`;
/// `false`, and neither has one more, when room for it is refused.
fn grow_tcp<A: Allocator, G: Heap<A>>(
    rows: &mut OnHeap<OwnedTcpRow<A>, A, G>,
    entries: &mut Table<TcpEntry, A>,
) -> bool {
    let OnHeap { table, heap } = rows;
    if !more(heap, table) || !more(heap, entries) {
        return false;
    }
    let Some(row) = tcp_row(heap, &TcpPlaces::NONE) else {
        return false;
    };
    // Both have room, so neither gives its value back.
    table.push(row).is_ok() && entries.push(TcpEntry::EMPTY).is_ok()
}

/// An empty queue on its own entries and octets, or `None` when one is
/// refused.
fn queue<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    sizes: &QueueSizes,
) -> Option<Queue<Block<Meta, A>, Block<u8, A>>> {
    let Some(entries) = heap.places(sizes.entries, Meta::EMPTY) else {
        return None;
    };
    let payload = heap.places(sizes.payload_bytes, 0);
    let Some((entries, payload)) = with(heap, entries, payload) else {
        return None;
    };
    Some(Queue::new(entries, payload))
}

/// The two queues of one row, or `None` when one is refused.
fn udp_memory<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    sizes: &QueueSizes,
) -> Option<UdpRowMemory<Block<Meta, A>, Block<u8, A>>> {
    let Some(rx) = queue(heap, sizes) else {
        return None;
    };
    let tx = queue(heap, sizes);
    let Some((rx, tx)) = with(heap, rx, tx) else {
        return None;
    };
    Some(UdpRowMemory { rx, tx })
}

/// An unbound row on its own two queues, or `None` when one is refused.
fn udp_row<A: Allocator, H: Heap<A>>(heap: &mut H, sizes: &QueueSizes) -> Option<OwnedUdpRow<A>> {
    let Some(memory) = udp_memory(heap, sizes) else {
        return None;
    };
    Some(unbound(memory.rx, memory.tx))
}

/// `count` unbound rows, those of each of `groups` in turn: with its queues, or
/// `bare`, with no memory. `None` when memory for them is refused.
fn udp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    count: usize,
    groups: &[(usize, UdpBuffers)],
    bare: bool,
) -> Option<Block<OwnedUdpRow<A>, A>> {
    let rows = heap.room(count);
    fill_udp_rows(heap, rows, groups, bare)
}

/// `udp_rows`, once there is room for them.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "`at` is below the length of the groups"
)]
fn fill_udp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    rows: Option<Filling<OwnedUdpRow<A>, A>>,
    groups: &[(usize, UdpBuffers)],
    bare: bool,
) -> Option<Block<OwnedUdpRow<A>, A>> {
    let Some(mut rows) = rows else {
        return None;
    };
    let mut at = 0;
    while at < groups.len() {
        let (count, buffers) = groups[at];
        let sizes = if bare {
            QueueSizes::NONE
        } else {
            queue_sizes(&buffers)
        };
        if !push_udp_rows(heap, &mut rows, count, &sizes) {
            break;
        }
        at += 1;
    }
    all(heap, rows)
}

/// `count` more unbound rows in `rows`, with queues of the size `sizes` each;
/// `false` when memory for one is refused.
#[expect(clippy::arithmetic_side_effects, reason = "`left` is above zero")]
fn push_udp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    rows: &mut Filling<OwnedUdpRow<A>, A>,
    count: usize,
    sizes: &QueueSizes,
) -> bool {
    let mut left = count;
    while left > 0 {
        let Some(row) = udp_row(heap, sizes) else {
            return false;
        };
        _ = rows.push(row);
        left -= 1;
    }
    true
}

/// One more row, with no memory, after `rows` and its entry after `entries`;
/// `false`, and neither has one more, when room for it is refused.
fn grow_udp<A: Allocator, G: Heap<A>>(
    rows: &mut OnHeap<OwnedUdpRow<A>, A, G>,
    entries: &mut Table<UdpEntry, A>,
) -> bool {
    let OnHeap { table, heap } = rows;
    if !more(heap, table) || !more(heap, entries) {
        return false;
    }
    let Some(row) = udp_row(heap, &QueueSizes::NONE) else {
        return false;
    };
    // Both have room, so neither gives its value back.
    table.push(row).is_ok() && entries.push(UdpEntry::EMPTY).is_ok()
}

/// Everything a socket set for `cfg` holds, `need` its layout, or `None` when
/// memory for it is refused. The rows of TCP and of UDP each keep one of `later`,
/// to grow from. When it has memory to give, no row has any yet.
fn set_memory<const ACQUIRE: bool, A: Allocator, H: Heap<A>, G: Heap<A>>(
    heap: &mut H,
    later: (G, G),
    cfg: &SocketConfig<'_>,
    need: &SocketLayout,
) -> Option<SetMemory<OwnedTcp<A, G>, OwnedUdp<ACQUIRE, A, G>>> {
    let Some(tcp_rows) = tcp_rows(heap, need.tcp, cfg.tcp, G::LATER) else {
        return None;
    };
    let tcp_owed = heap.places(cfg.resets, NO_RESET);
    let Some(tcp) = with(heap, tcp_rows, tcp_owed) else {
        return None;
    };
    let tcp_entries = heap.places(need.tcp, TcpEntry::EMPTY);
    let Some(tcp) = with(heap, tcp, tcp_entries) else {
        return None;
    };
    let udp_rows = udp_rows(heap, need.udp, cfg.udp, G::LATER);
    let Some(both) = with(heap, tcp, udp_rows) else {
        return None;
    };
    let udp_entries = heap.places(need.udp, UdpEntry::EMPTY);
    let Some(((((tcp_rows, tcp_owed), tcp_entries), udp_rows), udp_entries)) =
        with(heap, both, udp_entries)
    else {
        return None;
    };
    Some(SetMemory {
        tcp_rows: OnHeap {
            table: Table::from(tcp_rows),
            heap: later.0,
        },
        tcp_owed,
        tcp_entries: Table::from(tcp_entries),
        udp_rows: OnHeap {
            table: Table::from(udp_rows),
            heap: later.1,
        },
        udp_addresses: UdpAddresses::NONE,
        udp_entries: Table::from(udp_entries),
    })
}

/// The link's memory for `need`, or `None` when it is refused.
fn link_memory<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    need: &Layout,
) -> Option<LinkArenas<OwnedLink<A>>> {
    let Some(neighbors) = heap.places(need.neighbors, NO_NEIGHBOUR) else {
        return None;
    };
    let neighbors6 = heap.places(need.neighbors, NO_NEIGHBOUR6);
    let Some(link) = with(heap, neighbors, neighbors6) else {
        return None;
    };
    let notices = heap.places(need.link_notices, NOTHING_UP);
    let Some(link) = with(heap, link, notices) else {
        return None;
    };
    let own = boxed(heap, [NO_OWN; ADDRESSES6]);
    let Some(link) = with(heap, link, own) else {
        return None;
    };
    let destinations = boxed(heap, [NO_DEST6; DESTS6]);
    let Some(link) = with(heap, link, destinations) else {
        return None;
    };
    let owed = boxed(heap, [NOTHING_OWED; OWED]);
    let Some((((((neighbors, neighbors6), notices), own), destinations), owed)) =
        with(heap, link, owed)
    else {
        return None;
    };
    Some(LinkArenas::on(
        neighbors,
        neighbors6,
        notices,
        own,
        destinations,
        owed,
    ))
}

/// IP's memory for `need`, or `None` when it is refused. The octets of the ICMP
/// messages owed grow from `later`; when they cannot, all are there at once.
fn ip_memory<A: Allocator, H: Heap<A>, G: Heap<A>>(
    heap: &mut H,
    later: G,
    need: &Layout,
) -> Option<IpArenas<OwnedIp<A, G>>> {
    let Some(reassembly) = heap.places(need.reassembly, 0) else {
        return None;
    };
    let messages = heap.places(need.messages, NO_MESSAGE);
    let Some(ip) = with(heap, reassembly, messages) else {
        return None;
    };
    let octets = if G::LATER {
        need.first_message_bytes
    } else {
        need.message_bytes
    };
    let message_bytes = heap.places(octets, 0);
    let Some(ip) = with(heap, ip, message_bytes) else {
        return None;
    };
    let slots = boxed(heap, [FREE; SLOTS]);
    let Some(ip) = with(heap, ip, slots) else {
        return None;
    };
    let routes4 = boxed(heap, [NO_ROUTE4; ROUTES]);
    let Some(ip) = with(heap, ip, routes4) else {
        return None;
    };
    let routes6 = boxed(heap, [NO_ROUTE6; ROUTES]);
    let Some(ip) = with(heap, ip, routes6) else {
        return None;
    };
    let path_mtu4 = boxed(heap, [NO_PMTU4; PMTU4_SLOTS]);
    let Some(ip) = with(heap, ip, path_mtu4) else {
        return None;
    };
    let path_mtu6 = boxed(heap, [NO_PMTU6; PMTU6_SLOTS]);
    let Some((((((packets, slots), routes4), routes6), path_mtu4), path_mtu6)) =
        with(heap, ip, path_mtu6)
    else {
        return None;
    };
    let ((reassembly, messages), message_bytes) = packets;
    let message_bytes = OnHeap {
        table: Table::from(message_bytes),
        heap: later,
    };
    Some(IpArenas::on(
        reassembly,
        messages,
        message_bytes,
        slots,
        routes4,
        routes6,
        path_mtu4,
        path_mtu6,
    ))
}

/// The link's, IP's and the sockets' memory for `cfg` from `heap`, `need` its
/// layout, or `None` when it is refused. The rows of TCP and of UDP each keep one
/// of `later`, to grow from; the UDP sockets may acquire the interface's IPv4 address
/// when `ACQUIRE`.
pub fn owned_on<const ACQUIRE: bool, A: Allocator, H: Heap<A>, G: Heap<A>>(
    heap: &mut H,
    (later_ip, later): (G, (G, G)),
    cfg: &SocketConfig<'_>,
    need: &Layout,
) -> Option<OwnedMemory<ACQUIRE, A, G>> {
    let Some(link) = link_memory(heap, need) else {
        return None;
    };
    let ip = ip_memory(heap, later_ip, need);
    let Some(below) = with(heap, link, ip) else {
        return None;
    };
    let sockets = set_memory(heap, later, cfg, &need.sockets);
    with(heap, below, sockets)
}

#[cfg(all(test, feature = "std"))]
mod tests;
