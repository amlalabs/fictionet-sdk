//! The socket set on memory it owns: one vector per row's buffer, table
//! and queue, made at construction, for programs with an allocator.

use alloc::vec::Vec;

use fictionet_layer_tcp::{Conn, NO_RESET, Owed, Run, flight_runs_for};
use fictionet_layer_udp::{Addresses as UdpAddresses, Bootstrap, Meta, Queue};
use fictionet_stack::sockets::{
    SocketConfig, SocketLayout, SocketSet, TcpEntry, TcpMemory, UdpEntry, UdpMemory, socket_layout,
};

use super::arenas::InitError;
use super::build::{SetKeys, SetMemory, set_of, unbound};

/// A TCP row on owned buffers and tables.
pub type OwnedTcpRow = Conn<Vec<u8>, Vec<Run>>;
/// A UDP row on owned queues.
pub type OwnedUdpRow = fictionet_layer_udp::Socket<Vec<Meta>, Vec<u8>>;

/// TCP memory the set owns.
pub struct OwnedTcp;

impl fictionet_layer_tcp::Memory for OwnedTcp {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<OwnedTcpRow>;
    type Owed = Vec<Owed>;
}

impl TcpMemory for OwnedTcp {
    type Entries = Vec<TcpEntry>;
}

/// UDP memory the set owns.
pub struct OwnedUdp<const ACQUIRE: bool>;

impl<const ACQUIRE: bool> fictionet_layer_udp::Memory for OwnedUdp<ACQUIRE> {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<OwnedUdpRow>;
    type Addresses = UdpAddresses;
    const BOOTSTRAP: Bootstrap = if ACQUIRE {
        Bootstrap::Acquiring
    } else {
        Bootstrap::Off
    };
}

impl<const ACQUIRE: bool> UdpMemory for OwnedUdp<ACQUIRE> {
    type Entries = Vec<UdpEntry>;

    fn set_addresses(held: &mut UdpAddresses, addresses: UdpAddresses) {
        *held = addresses;
    }
}

/// An empty vector with room for `n` values, or `None` when the allocator
/// gives none.
fn room<T>(n: usize) -> Option<Vec<T>> {
    let mut v = Vec::new();
    match v.try_reserve_exact(n) {
        Ok(()) => Some(v),
        Err(_) => None,
    }
}

/// `n` places of `value`, or `None` when the allocator gives no room for
/// them.
fn places<T: Clone>(n: usize, value: T) -> Option<Vec<T>> {
    let Some(mut v) = room(n) else { return None };
    v.resize(n, value);
    Some(v)
}

/// A closed row on its own buffers and run tables, or `None` when the
/// allocator gives no room for them.
fn tcp_row(cfg: &fictionet_layer_tcp::Config) -> Option<OwnedTcpRow> {
    let Some(rx) = places(cfg.receive_bytes, 0) else {
        return None;
    };
    let Some(tx) = places(cfg.send_bytes, 0) else {
        return None;
    };
    let Some(early) = places(cfg.early_runs, Run::EMPTY) else {
        return None;
    };
    let Some(sacked) = places(cfg.runs, Run::EMPTY) else {
        return None;
    };
    let Some(flights) = places(flight_runs_for(cfg.send_bytes), Run::EMPTY) else {
        return None;
    };
    Some(Conn::closed_with_flight(rx, tx, early, sacked, flights))
}

/// `cfg.connections` closed rows, or `None` when the allocator gives no room
/// for them.
fn tcp_rows(cfg: &fictionet_layer_tcp::Config) -> Option<Vec<OwnedTcpRow>> {
    let Some(mut rows) = room(cfg.connections) else {
        return None;
    };
    while rows.len() < cfg.connections {
        let Some(row) = tcp_row(cfg) else { break };
        rows.push(row);
    }
    if rows.len() == cfg.connections {
        Some(rows)
    } else {
        None
    }
}

/// An empty queue on its own entries and octets, or `None` when the
/// allocator gives no room for them.
fn queue(cfg: &fictionet_layer_udp::Config) -> Option<Queue<Vec<Meta>, Vec<u8>>> {
    let Some(entries) = places(cfg.entries, Meta::EMPTY) else {
        return None;
    };
    let Some(payload) = places(cfg.payload_bytes, 0) else {
        return None;
    };
    Some(Queue::new(entries, payload))
}

/// An unbound row on its own two queues, or `None` when the allocator gives
/// no room for them.
fn udp_row(cfg: &fictionet_layer_udp::Config) -> Option<OwnedUdpRow> {
    let Some(rx) = queue(cfg) else { return None };
    let Some(tx) = queue(cfg) else { return None };
    Some(unbound(rx, tx))
}

/// `cfg.sockets` unbound rows, or `None` when the allocator gives no room for
/// them.
fn udp_rows(cfg: &fictionet_layer_udp::Config) -> Option<Vec<OwnedUdpRow>> {
    let Some(mut rows) = room(cfg.sockets) else {
        return None;
    };
    while rows.len() < cfg.sockets {
        let Some(row) = udp_row(cfg) else { break };
        rows.push(row);
    }
    if rows.len() == cfg.sockets {
        Some(rows)
    } else {
        None
    }
}

/// Everything a socket set for `cfg` holds, `need` its layout, or `None` when
/// the allocator gives no room for it.
fn set_memory<const ACQUIRE: bool>(
    cfg: &SocketConfig,
    need: &SocketLayout,
) -> Option<SetMemory<OwnedTcp, OwnedUdp<ACQUIRE>>> {
    let Some(tcp_rows) = tcp_rows(&cfg.tcp) else {
        return None;
    };
    let Some(tcp_owed) = places(cfg.tcp.resets, NO_RESET) else {
        return None;
    };
    let Some(tcp_entries) = places(need.tcp_entries, TcpEntry::EMPTY) else {
        return None;
    };
    let Some(udp_rows) = udp_rows(&cfg.udp) else {
        return None;
    };
    let Some(udp_entries) = places(need.udp_entries, UdpEntry::EMPTY) else {
        return None;
    };
    Some(SetMemory {
        tcp_rows,
        tcp_owed,
        tcp_entries,
        udp_rows,
        udp_addresses: UdpAddresses::NONE,
        udp_entries,
    })
}

/// A socket set for `cfg` on memory it owns; its UDP sockets may acquire the
/// interface's IPv4 address when `ACQUIRE`.
///
/// # Errors
///
/// `Layout` for a configuration with none, `Refused` when the allocator
/// gives no room for the arenas or a layer refuses them.
pub fn owned_on<const ACQUIRE: bool>(
    cfg: &SocketConfig,
    keys: SetKeys,
) -> Result<SocketSet<OwnedTcp, OwnedUdp<ACQUIRE>>, InitError> {
    let need = match socket_layout(cfg) {
        Ok(need) => need,
        Err(e) => return Err(InitError::Layout(e)),
    };
    match set_memory(cfg, &need) {
        Some(memory) => match set_of(cfg, memory, keys) {
            Some(set) => Ok(set),
            None => Err(InitError::Refused),
        },
        None => Err(InitError::Refused),
    }
}
