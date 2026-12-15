//! Interface settings the benches build on both stacks: fixed entropy
//! sources, so a run repeats. And Fictionet's socket sets: their limits,
//! the set on memory it owns, and a socket's settings changed in place,
//! for the `Net` the benches use and for the set's own calls (`raw`).

use fictionet_net::iface::{
    Interface, OwnedSocketSet, OwnedTcp, SocketConfig, TcpHandle, UdpPortSource, owned_socket_set,
};
use fictionet_net::socket::tcp::{TcpOptions, TcpSockets};
use fictionet_net::{Limits, NetConfig};

/// Settings on a hardware address `H`, with fixed entropy.
pub trait Fixed<H> {
    /// The settings on `hardware`.
    fn fixed(hardware: H) -> Self;
}

/// smoltcp with its default seed.
impl Fixed<smoltcp::wire::HardwareAddress> for smoltcp::iface::Config {
    fn fixed(hardware: smoltcp::wire::HardwareAddress) -> Self {
        Self::new(hardware)
    }
}

/// Fictionet with each source its own fixed 32 octets.
impl Fixed<fictionet_net::wire::HardwareAddress> for fictionet_net::iface::Config {
    fn fixed(hardware: fictionet_net::wire::HardwareAddress) -> Self {
        use fictionet_net::iface::{
            DadSource, DhcpSource, DnsSource, IsnKey, LinkSources, NdSource, PortSource,
        };
        Self::new(
            hardware,
            IsnKey::new([1; 32]),
            PortSource::new([2; 32]),
            LinkSources {
                nd: NdSource::new([3; 32]),
                dad: DadSource::new([6; 32]),
            },
            DhcpSource::new([4; 32]),
            DnsSource::new([5; 32]),
        )
    }
}

/// The limits of set `id`: `connections` TCP connections of `tcp_bytes`
/// octets each way, and `udp_sockets` UDP sockets whose queues each hold
/// `entries` datagrams in `udp_bytes` octets. The rest are what a socket
/// made alone had: a scoreboard for its send buffer, the default early
/// runs, and the default ring of resets.
pub const fn limits(
    id: u32,
    connections: usize,
    tcp_bytes: usize,
    udp_sockets: usize,
    entries: usize,
    udp_bytes: usize,
) -> SocketConfig {
    SocketConfig {
        id,
        tcp: fictionet_layer_tcp::Config {
            connections,
            receive_bytes: tcp_bytes,
            send_bytes: tcp_bytes,
            runs: fictionet_layer_tcp::runs_for(tcp_bytes),
            early_runs: fictionet_layer_tcp::EARLY_RUNS,
            resets: fictionet_layer_tcp::RESETS,
        },
        udp: fictionet_layer_udp::Config {
            sockets: udp_sockets,
            entries,
            payload_bytes: udp_bytes,
        },
    }
}

/// A set for `cfg` on memory it allocates now, for sockets on `iface`.
pub fn sockets(cfg: &SocketConfig, iface: &Interface) -> OwnedSocketSet {
    owned_socket_set(cfg, iface, UdpPortSource::new([7; 32])).expect("the limits are valid")
}

/// Changes the settings of the TCP socket `h` with `change`.
pub fn tune(tcp: &mut TcpSockets<OwnedTcp>, h: TcpHandle, change: impl FnOnce(&mut TcpOptions)) {
    let mut options = tcp.options(h).expect("a live socket");
    change(&mut options);
    tcp.set_options(h, &options).expect("valid settings");
}

/// The settings of net `id` on `hardware`: the entropy of `Config::fixed`,
/// and the UDP port source of [`sockets`].
pub const fn net_config(hardware: fictionet_net::wire::HardwareAddress, id: u32) -> NetConfig {
    use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource};
    NetConfig::new(
        hardware,
        IsnKey::new([1; 32]),
        PortSource::new([2; 32]),
        LinkSources {
            nd: NdSource::new([3; 32]),
            dad: DadSource::new([6; 32]),
        },
    )
    .udp_ports(UdpPortSource::new([7; 32]))
    .id(id)
}

/// The limits of [`limits`], as a net takes them.
pub const fn net_limits(
    connections: usize,
    tcp_bytes: usize,
    udp_sockets: usize,
    entries: usize,
    udp_bytes: usize,
) -> Limits {
    Limits::new()
        .tcp(connections, tcp_bytes, tcp_bytes)
        .udp(udp_sockets, entries, udp_bytes)
}
