//! The socket set on memory it owns: one vector per row's buffer, table
//! and queue, made at construction, for programs with an allocator.

use alloc::vec;
use alloc::vec::Vec;

use fictionet_layer_tcp::{Conn, NO_RESET, Owed, Run, flight_runs_for};
use fictionet_layer_udp::{Addresses as UdpAddresses, Bootstrap, Meta, Queue};
use fictionet_stack::sockets::{
    SocketConfig, SocketSet, TcpEntry, TcpMemory, UdpEntry, UdpMemory, socket_layout,
};

use super::arenas::InitError;
use super::build::{SetKeys, SetMemory, set_of, unbound};

/// A TCP row on owned buffers and tables.
pub type OwnedTcpRow = Conn<Vec<u8>, Vec<Run>>;
/// A UDP row on owned queues.
pub type OwnedUdpRow = fictionet_layer_udp::Socket<Vec<Meta>, Vec<u8>>;

/// TCP memory the set owns.
#[derive(Clone)]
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
#[derive(Clone)]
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

/// `cfg.connections` closed rows, each on its own buffers and run tables.
#[allow(clippy::arithmetic_side_effects, reason = "`at` is below the count")]
fn tcp_rows(cfg: &fictionet_layer_tcp::Config) -> Vec<OwnedTcpRow> {
    let flights = flight_runs_for(cfg.send_bytes);
    let mut rows = Vec::with_capacity(cfg.connections);
    let mut at = 0;
    while at < cfg.connections {
        rows.push(Conn::closed_with_flight(
            vec![0; cfg.receive_bytes],
            vec![0; cfg.send_bytes],
            vec![Run::EMPTY; cfg.early_runs],
            vec![Run::EMPTY; cfg.runs],
            vec![Run::EMPTY; flights],
        ));
        at += 1;
    }
    rows
}

/// An empty queue on its own entries and octets.
fn queue(cfg: &fictionet_layer_udp::Config) -> Queue<Vec<Meta>, Vec<u8>> {
    Queue::new(vec![Meta::EMPTY; cfg.entries], vec![0; cfg.payload_bytes])
}

/// `cfg.sockets` unbound rows, each on its own two queues.
#[allow(clippy::arithmetic_side_effects, reason = "`at` is below the count")]
fn udp_rows(cfg: &fictionet_layer_udp::Config) -> Vec<OwnedUdpRow> {
    let mut rows = Vec::with_capacity(cfg.sockets);
    let mut at = 0;
    while at < cfg.sockets {
        rows.push(unbound(queue(cfg), queue(cfg)));
        at += 1;
    }
    rows
}

/// A socket set for `cfg` on memory it owns; its UDP sockets may acquire the
/// interface's IPv4 address when `ACQUIRE`.
///
/// # Errors
///
/// `Layout` for a configuration with none.
pub fn owned_on<const ACQUIRE: bool>(
    cfg: &SocketConfig,
    keys: SetKeys,
) -> Result<SocketSet<OwnedTcp, OwnedUdp<ACQUIRE>>, InitError> {
    let need = match socket_layout(cfg) {
        Ok(need) => need,
        Err(e) => return Err(InitError::Layout(e)),
    };
    let memory = SetMemory {
        tcp_rows: tcp_rows(&cfg.tcp),
        tcp_owed: vec![NO_RESET; cfg.tcp.resets],
        tcp_entries: vec![TcpEntry::EMPTY; need.tcp_entries],
        udp_rows: udp_rows(&cfg.udp),
        udp_addresses: UdpAddresses::NONE,
        udp_entries: vec![UdpEntry::EMPTY; need.udp_entries],
    };
    match set_of(cfg, memory, keys) {
        Some(set) => Ok(set),
        None => Err(InitError::Refused),
    }
}
