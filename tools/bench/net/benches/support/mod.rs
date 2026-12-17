//! Settings the benches build on both stacks: fixed entropy sources, so a
//! run repeats, and the limits of a Fictionet `Net`.

use fictionet_net::iface::UdpPortSource;
use fictionet_net::{Config, Limits};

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

/// The settings of net `id` on `hardware`, with each source its own fixed
/// 32 octets.
pub const fn net_config(hardware: fictionet_net::wire::HardwareAddress, id: u32) -> Config {
    use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource};
    Config::new(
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

/// The limits of a net: `connections` TCP connections of `tcp_bytes`
/// octets each way, and `udp_sockets` UDP sockets whose queues each hold
/// `entries` datagrams in `udp_bytes` octets.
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
