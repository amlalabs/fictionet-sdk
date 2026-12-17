//! The socket set on memory it owns: one vector per row's buffer, table
//! and queue, made at construction, for programs with an allocator.

use alloc::vec;
use alloc::vec::Vec;

use fictionet_core::CookieKey;
use fictionet_layer_tcp::{Conn, NO_RESET, Owed, Run, Tcp, flight_runs_for};
use fictionet_layer_udp::{Addresses as UdpAddresses, Bootstrap, HostConfig, Meta, Queue, Udp};
use fictionet_stack::sockets::{
    Capacities, SocketConfig, TcpEntry, TcpMemory, UdpEntry, UdpMemory, socket_layout,
};

use super::InterfaceOf;
use super::arenas::{InitError, unbound};
use crate::iface::UdpPortSource;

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

/// A socket set on memory it owns, whose UDP sockets may acquire the
/// interface's IPv4 address when `ACQUIRE`.
pub type OwnedSetOn<const ACQUIRE: bool> =
    fictionet_stack::sockets::SocketSet<OwnedTcp, OwnedUdp<ACQUIRE>>;

/// A socket set on memory it owns. No UDP socket acquires an IPv4 address:
/// for a program with no DHCP client.
pub type OwnedSocketSet = OwnedSetOn<false>;

/// A socket set on memory it owns whose UDP sockets may acquire the
/// interface's IPv4 address: for a program that runs a DHCP client.
pub type AcquiringOwnedSocketSet = OwnedSetOn<true>;

/// `n` places of `value`.
fn places<T: Clone>(n: usize, value: T) -> Vec<T> {
    vec![value; n]
}

/// The TCP layer for `cfg` on memory it owns.
fn tcp_layer(
    cfg: &fictionet_layer_tcp::Config,
    keys: ([u8; 32], Option<[u8; 32]>),
) -> Option<Tcp<OwnedTcp>> {
    let rows: Vec<OwnedTcpRow> = (0..cfg.connections)
        .map(|_| {
            Conn::closed_with_flight(
                places(cfg.receive_bytes, 0),
                places(cfg.send_bytes, 0),
                places(cfg.early_runs, Run::EMPTY),
                places(cfg.runs, Run::EMPTY),
                places(flight_runs_for(cfg.send_bytes), Run::EMPTY),
            )
        })
        .collect();
    let arenas = fictionet_layer_tcp::Arenas {
        rows,
        owed: places(cfg.resets, NO_RESET),
    };
    let mut tcp = Tcp::new(cfg, arenas, keys.0)?;
    if let Some(k) = keys.1 {
        tcp.set_cookie_key(CookieKey::new(k));
    }
    Some(tcp)
}

/// The UDP layer for `cfg` on memory it owns.
fn udp_layer<const ACQUIRE: bool>(
    cfg: &fictionet_layer_udp::Config,
    ports: UdpPortSource,
) -> Option<Udp<OwnedUdp<ACQUIRE>>> {
    let queue = || {
        Queue::new(
            places(cfg.entries, Meta::EMPTY),
            places(cfg.payload_bytes, 0),
        )
    };
    let rows: Vec<OwnedUdpRow> = (0..cfg.sockets)
        .map(|_| unbound(queue(), queue()))
        .collect();
    let host = HostConfig {
        ephemeral_key: ports.into_key(),
        ..HostConfig::ZERO
    };
    let arenas = fictionet_layer_udp::Arenas {
        rows,
        addresses: UdpAddresses::NONE,
    };
    Udp::new(cfg, &host, arenas)
}

/// A socket set for `cfg` on memory it allocates now, for sockets on
/// `iface`, its UDP ephemeral ports from `ports`.
///
/// # Errors
///
/// `Layout` for a configuration with none.
pub fn owned_socket_set<const R: usize, const MB: usize>(
    cfg: &SocketConfig,
    iface: &InterfaceOf<R, MB>,
    ports: UdpPortSource,
) -> Result<OwnedSocketSet, InitError> {
    owned_on(cfg, iface, ports)
}

/// The same as [`owned_socket_set`], for a set whose UDP sockets may
/// acquire the interface's IPv4 address.
///
/// # Errors
///
/// As [`owned_socket_set`].
pub fn acquiring_owned_socket_set<const R: usize, const MB: usize>(
    cfg: &SocketConfig,
    iface: &InterfaceOf<R, MB>,
    ports: UdpPortSource,
) -> Result<AcquiringOwnedSocketSet, InitError> {
    owned_on(cfg, iface, ports)
}

/// The owned set of either kind.
pub fn owned_on<const R: usize, const MB: usize, const ACQUIRE: bool>(
    cfg: &SocketConfig,
    iface: &InterfaceOf<R, MB>,
    ports: UdpPortSource,
) -> Result<OwnedSetOn<ACQUIRE>, InitError> {
    let need = match socket_layout(cfg) {
        Ok(need) => need,
        Err(e) => return Err(InitError::Layout(e)),
    };
    let Some(tcp) = tcp_layer(&cfg.tcp, (iface.tcp_key, iface.cookie_key)) else {
        return Err(InitError::Refused);
    };
    let Some(udp) = udp_layer(&cfg.udp, ports) else {
        return Err(InitError::Refused);
    };
    let capacities = Capacities {
        tcp_receive: cfg.tcp.receive_bytes,
        tcp_send: cfg.tcp.send_bytes,
        udp_entries: cfg.udp.entries,
        udp_payload: cfg.udp.payload_bytes,
    };
    match OwnedSetOn::<ACQUIRE>::new(
        cfg.id,
        (tcp, places(need.tcp_entries, TcpEntry::EMPTY)),
        (udp, places(need.udp_entries, UdpEntry::EMPTY)),
        capacities,
    ) {
        Ok(set) => Ok(set),
        Err(_) => Err(InitError::Refused),
    }
}
