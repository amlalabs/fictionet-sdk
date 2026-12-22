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

/// `n` places of `value`, or `None` when the allocator gives no room for
/// them.
fn places<T: Clone>(n: usize, value: T) -> Option<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(n).ok()?;
    v.resize(n, value);
    Some(v)
}

/// `cfg.connections` closed rows, each on its own buffers and run tables, or
/// `None` when the allocator gives no room for them.
#[allow(clippy::arithmetic_side_effects, reason = "`at` is below the count")]
fn tcp_rows(cfg: &fictionet_layer_tcp::Config) -> Option<Vec<OwnedTcpRow>> {
    let flights = flight_runs_for(cfg.send_bytes);
    let mut rows = Vec::new();
    rows.try_reserve_exact(cfg.connections).ok()?;
    let mut at = 0;
    while at < cfg.connections {
        rows.push(Conn::closed_with_flight(
            places(cfg.receive_bytes, 0)?,
            places(cfg.send_bytes, 0)?,
            places(cfg.early_runs, Run::EMPTY)?,
            places(cfg.runs, Run::EMPTY)?,
            places(flights, Run::EMPTY)?,
        ));
        at += 1;
    }
    Some(rows)
}

/// An empty queue on its own entries and octets, or `None` when the
/// allocator gives no room for them.
fn queue(cfg: &fictionet_layer_udp::Config) -> Option<Queue<Vec<Meta>, Vec<u8>>> {
    Some(Queue::new(
        places(cfg.entries, Meta::EMPTY)?,
        places(cfg.payload_bytes, 0)?,
    ))
}

/// `cfg.sockets` unbound rows, each on its own two queues, or `None` when the
/// allocator gives no room for them.
#[allow(clippy::arithmetic_side_effects, reason = "`at` is below the count")]
fn udp_rows(cfg: &fictionet_layer_udp::Config) -> Option<Vec<OwnedUdpRow>> {
    let mut rows = Vec::new();
    rows.try_reserve_exact(cfg.sockets).ok()?;
    let mut at = 0;
    while at < cfg.sockets {
        rows.push(unbound(queue(cfg)?, queue(cfg)?));
        at += 1;
    }
    Some(rows)
}

/// Everything a socket set for `cfg` holds, `need` its layout, or `None` when
/// the allocator gives no room for it.
fn set_memory<const ACQUIRE: bool>(
    cfg: &SocketConfig,
    need: &SocketLayout,
) -> Option<SetMemory<OwnedTcp, OwnedUdp<ACQUIRE>>> {
    Some(SetMemory {
        tcp_rows: tcp_rows(&cfg.tcp)?,
        tcp_owed: places(cfg.tcp.resets, NO_RESET)?,
        tcp_entries: places(need.tcp_entries, TcpEntry::EMPTY)?,
        udp_rows: udp_rows(&cfg.udp)?,
        udp_addresses: UdpAddresses::NONE,
        udp_entries: places(need.udp_entries, UdpEntry::EMPTY)?,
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
