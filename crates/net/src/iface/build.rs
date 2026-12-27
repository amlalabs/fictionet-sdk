//! The socket set from its memory: the TCP and UDP layers and the set over
//! them, made the same way whether the memory is owned or lent.

use fictionet_layer_tcp::Tcp;
use fictionet_layer_udp::{
    Bootstrap, HostConfig, Queue, Socket as UdpSocketRow, SourceCheck, Udp, WaitV6,
};
use fictionet_stack::sockets::{Capacities, SocketConfig, SocketSet, TcpMemory, UdpMemory};

use fictionet_core::{CookieKey, IsnKey, UdpPortSource};

/// What a socket set stands on, each arena of the length
/// [`socket_layout`](fictionet_stack::sockets::socket_layout) gives.
pub struct SetMemory<TM: TcpMemory, UM: UdpMemory> {
    /// TCP rows, each on its buffers and run tables.
    pub tcp_rows: TM::Rows,
    /// Places for the resets TCP owes.
    pub tcp_owed: TM::Owed,
    /// TCP entries.
    pub tcp_entries: TM::Entries,
    /// UDP rows, each on its queues.
    pub udp_rows: UM::Rows,
    /// No address yet.
    pub udp_addresses: UM::Addresses,
    /// UDP entries.
    pub udp_entries: UM::Entries,
}

/// The secrets of a socket set, one for each use.
pub struct SetKeys {
    /// Of the initial sequence numbers (RFC 6528).
    pub isn: IsnKey,
    /// Of the SYN cookies (RFC 4987 section 3.6), `None` for none sent.
    pub cookie: Option<CookieKey>,
    /// Of the UDP ephemeral ports.
    pub udp_ports: UdpPortSource,
}

/// The socket set for `cfg` on `memory`, `None` when a layer or the set
/// refuses its memory.
pub fn set_of<TM: TcpMemory, UM: UdpMemory>(
    cfg: &SocketConfig,
    memory: SetMemory<TM, UM>,
    keys: SetKeys,
) -> Option<SocketSet<TM, UM>> {
    let arenas = fictionet_layer_tcp::Arenas {
        rows: memory.tcp_rows,
        owed: memory.tcp_owed,
    };
    let Some(mut tcp) = Tcp::new(&cfg.tcp, arenas, keys.isn.into_key()) else {
        return None;
    };
    if let Some(k) = keys.cookie {
        tcp.set_cookie_key(k);
    }
    let host = HostConfig {
        ephemeral_key: keys.udp_ports.into_key(),
        ..HostConfig::ZERO
    };
    let arenas = fictionet_layer_udp::Arenas {
        rows: memory.udp_rows,
        addresses: memory.udp_addresses,
    };
    let Some(udp) = Udp::new(&cfg.udp, &host, arenas) else {
        return None;
    };
    let capacities = Capacities {
        tcp_receive: cfg.tcp.receive_bytes,
        tcp_send: cfg.tcp.send_bytes,
        udp_entries: cfg.udp.entries,
        udp_payload: cfg.udp.payload_bytes,
    };
    let (tcp, udp) = ((tcp, memory.tcp_entries), (udp, memory.udp_entries));
    match SocketSet::new(cfg.id, tcp, udp, capacities) {
        Ok(set) => Some(set),
        Err(_) => None,
    }
}

/// An unbound UDP row on the queues `rx` and `tx`.
pub const fn unbound<M, P>(rx: Queue<M, P>, tx: Queue<M, P>) -> UdpSocketRow<M, P> {
    UdpSocketRow {
        port: 0,
        deferred: false,
        wait_v6: WaitV6::None,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx,
        tx,
    }
}
