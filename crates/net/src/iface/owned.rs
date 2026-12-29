//! A network on memory it owns: one block for each row's buffer, table and
//! queue and for each of the link's tables, made at construction.

use core::alloc::Allocator;
use core::marker::PhantomData;

use fictionet_block::{Block, Filling, Table};
use fictionet_layer_ip::{Arenas as IpArenas, NO_MESSAGE};
use fictionet_layer_link::nd::NO_NEIGHBOUR6;
use fictionet_layer_link::{Arenas as LinkArenas, NO_NEIGHBOUR, NOTHING_UP};
use fictionet_layer_tcp::{Conn, NO_RESET, Owed, Run, flight_runs_for};
use fictionet_layer_udp::{Addresses as UdpAddresses, Bootstrap, Meta, Queue};
use fictionet_stack::sockets::{
    SocketConfig, SocketLayout, TcpEntry, TcpMemory, UdpEntry, UdpMemory,
};

use super::build::{SetMemory, unbound};
use super::heap::{Heap, HeapOf, OnHeap, more, with};
use crate::memory::{DefaultAllocator, OwnedIp, OwnedLink};
use crate::net::Layout;

/// A TCP row on owned buffers and tables.
pub type OwnedTcpRow<A> = Conn<Block<u8, A>, Block<Run, A>>;
/// A UDP row on owned queues.
pub type OwnedUdpRow<A> = fictionet_layer_udp::Socket<Block<Meta, A>, Block<u8, A>>;

/// TCP memory the set owns, from the allocator `A`.
pub struct OwnedTcp<A = DefaultAllocator>(PhantomData<A>);

impl<A: Allocator> fictionet_layer_tcp::Memory for OwnedTcp<A> {
    type Buffer = Block<u8, A>;
    type Runs = Block<Run, A>;
    type Rows = Block<OwnedTcpRow<A>, A>;
    type Owed = Block<Owed, A>;
}

impl<A: Allocator> TcpMemory for OwnedTcp<A> {
    type Entries = Block<TcpEntry, A>;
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

    fn grow(
        rows: &mut Self::Rows,
        entries: &mut Self::Entries,
        config: &fictionet_layer_udp::Config,
    ) -> bool {
        grow_udp(rows, entries, config)
    }

    fn set_addresses(held: &mut UdpAddresses, addresses: UdpAddresses) {
        *held = addresses;
    }
}

/// The memory of a network that owns it: the link's and the sockets'.
type OwnedMemory<const ACQUIRE: bool, A, G> = (
    (LinkArenas<OwnedLink<A>>, IpArenas<OwnedIp<A>>),
    SetMemory<OwnedTcp<A>, OwnedUdp<ACQUIRE, A, G>>,
);

/// A closed row on its own buffers and run tables, or `None` when one is
/// refused.
fn tcp_row<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    cfg: &fictionet_layer_tcp::Config,
) -> Option<OwnedTcpRow<A>> {
    let Some(rx) = heap.places(cfg.receive_bytes, 0) else {
        return None;
    };
    let tx = heap.places(cfg.send_bytes, 0);
    let Some(row) = with(heap, rx, tx) else {
        return None;
    };
    let early = heap.places(cfg.early_runs, Run::EMPTY);
    let Some(row) = with(heap, row, early) else {
        return None;
    };
    let sacked = heap.places(cfg.runs, Run::EMPTY);
    let Some(row) = with(heap, row, sacked) else {
        return None;
    };
    let flights = heap.places(flight_runs_for(cfg.send_bytes), Run::EMPTY);
    let Some(((((rx, tx), early), sacked), flights)) = with(heap, row, flights) else {
        return None;
    };
    Some(Conn::closed_with_flight(rx, tx, early, sacked, flights))
}

/// `cfg.connections` closed rows, or `None` when memory for them is refused.
fn tcp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    cfg: &fictionet_layer_tcp::Config,
) -> Option<Block<OwnedTcpRow<A>, A>> {
    let rows = heap.room(cfg.connections);
    fill_tcp_rows(heap, rows, cfg)
}

/// `rows` filled with closed rows, or `None` when it or memory for a row was
/// refused.
fn fill_tcp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    rows: Option<Filling<OwnedTcpRow<A>, A>>,
    cfg: &fictionet_layer_tcp::Config,
) -> Option<Block<OwnedTcpRow<A>, A>> {
    let Some(mut rows) = rows else { return None };
    while rows.len() < cfg.connections {
        let Some(row) = tcp_row(heap, cfg) else { break };
        _ = rows.push(row);
    }
    match rows.full() {
        Ok(rows) => Some(rows),
        Err(rows) => {
            heap.give_back(rows);
            None
        }
    }
}

/// An empty queue on its own entries and octets, or `None` when one is
/// refused.
fn queue<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    cfg: &fictionet_layer_udp::Config,
) -> Option<Queue<Block<Meta, A>, Block<u8, A>>> {
    let Some(entries) = heap.places(cfg.entries, Meta::EMPTY) else {
        return None;
    };
    let payload = heap.places(cfg.payload_bytes, 0);
    let Some((entries, payload)) = with(heap, entries, payload) else {
        return None;
    };
    Some(Queue::new(entries, payload))
}

/// An unbound row on its own two queues, or `None` when memory for them is
/// refused.
fn udp_row<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    cfg: &fictionet_layer_udp::Config,
) -> Option<OwnedUdpRow<A>> {
    let Some(rx) = queue(heap, cfg) else {
        return None;
    };
    let tx = queue(heap, cfg);
    let Some((rx, tx)) = with(heap, rx, tx) else {
        return None;
    };
    Some(unbound(rx, tx))
}

/// `cfg.sockets` unbound rows, or `None` when memory for them is refused.
fn udp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    cfg: &fictionet_layer_udp::Config,
) -> Option<Block<OwnedUdpRow<A>, A>> {
    let rows = heap.room(cfg.sockets);
    fill_udp_rows(heap, rows, cfg)
}

/// `rows` filled with unbound rows, or `None` when it or memory for a row was
/// refused.
fn fill_udp_rows<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    rows: Option<Filling<OwnedUdpRow<A>, A>>,
    cfg: &fictionet_layer_udp::Config,
) -> Option<Block<OwnedUdpRow<A>, A>> {
    let Some(mut rows) = rows else { return None };
    while rows.len() < cfg.sockets {
        let Some(row) = udp_row(heap, cfg) else { break };
        _ = rows.push(row);
    }
    match rows.full() {
        Ok(rows) => Some(rows),
        Err(rows) => {
            heap.give_back(rows);
            None
        }
    }
}

/// One more unbound row after `rows` and its entry after `entries`; `false`,
/// and neither has one more, when memory for it is refused.
fn grow_udp<A: Allocator, G: Heap<A>>(
    rows: &mut OnHeap<OwnedUdpRow<A>, A, G>,
    entries: &mut Table<UdpEntry, A>,
    cfg: &fictionet_layer_udp::Config,
) -> bool {
    let OnHeap { table, heap } = rows;
    if !more(heap, table) || !more(heap, entries) {
        return false;
    }
    let Some(row) = udp_row(heap, cfg) else {
        return false;
    };
    // Both have room, so neither gives its value back.
    table.push(row).is_ok() && entries.push(UdpEntry::EMPTY).is_ok()
}

/// Everything a socket set for `cfg` holds, `need` its layout, or `None` when
/// memory for it is refused. The rows keep `later`, to grow from.
fn set_memory<const ACQUIRE: bool, A: Allocator, H: Heap<A>, G: Heap<A>>(
    heap: &mut H,
    later: G,
    cfg: &SocketConfig,
    need: &SocketLayout,
) -> Option<SetMemory<OwnedTcp<A>, OwnedUdp<ACQUIRE, A, G>>> {
    let Some(tcp_rows) = tcp_rows(heap, &cfg.tcp) else {
        return None;
    };
    let tcp_owed = heap.places(cfg.tcp.resets, NO_RESET);
    let Some(tcp) = with(heap, tcp_rows, tcp_owed) else {
        return None;
    };
    let tcp_entries = heap.places(need.tcp_entries, TcpEntry::EMPTY);
    let Some(tcp) = with(heap, tcp, tcp_entries) else {
        return None;
    };
    let udp_rows = udp_rows(heap, &cfg.udp);
    let Some(both) = with(heap, tcp, udp_rows) else {
        return None;
    };
    let udp_entries = heap.places(need.udp_entries, UdpEntry::EMPTY);
    let Some(((((tcp_rows, tcp_owed), tcp_entries), udp_rows), udp_entries)) =
        with(heap, both, udp_entries)
    else {
        return None;
    };
    Some(SetMemory {
        tcp_rows,
        tcp_owed,
        tcp_entries,
        udp_rows: OnHeap {
            table: Table::from(udp_rows),
            heap: later,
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
    let Some(both) = with(heap, neighbors, neighbors6) else {
        return None;
    };
    let notices = heap.places(need.link_notices, NOTHING_UP);
    let Some(((neighbors, neighbors6), notices)) = with(heap, both, notices) else {
        return None;
    };
    Some(LinkArenas::on(neighbors, neighbors6, notices))
}

/// IP's memory for `need`, or `None` when it is refused.
fn ip_memory<A: Allocator, H: Heap<A>>(
    heap: &mut H,
    need: &Layout,
) -> Option<IpArenas<OwnedIp<A>>> {
    let Some(reassembly) = heap.places(need.reassembly, 0) else {
        return None;
    };
    let messages = heap.places(need.messages, NO_MESSAGE);
    let Some(both) = with(heap, reassembly, messages) else {
        return None;
    };
    let message_bytes = heap.places(need.message_bytes, 0);
    let Some(((reassembly, messages), message_bytes)) = with(heap, both, message_bytes) else {
        return None;
    };
    Some(IpArenas::on(reassembly, messages, message_bytes))
}

/// The link's, IP's and the sockets' memory for `cfg` from `heap`, `need` its
/// layout, or `None` when it is refused. The rows of UDP keep `later`, to grow
/// from; their sockets may acquire the interface's IPv4 address when `ACQUIRE`.
pub fn owned_on<const ACQUIRE: bool, A: Allocator, H: Heap<A>, G: Heap<A>>(
    heap: &mut H,
    later: G,
    cfg: &SocketConfig,
    need: &Layout,
) -> Option<OwnedMemory<ACQUIRE, A, G>> {
    let Some(link) = link_memory(heap, need) else {
        return None;
    };
    let ip = ip_memory(heap, need);
    let Some(below) = with(heap, link, ip) else {
        return None;
    };
    let sockets = set_memory(heap, later, cfg, &need.sockets);
    with(heap, below, sockets)
}

#[cfg(all(test, feature = "std"))]
mod tests;
