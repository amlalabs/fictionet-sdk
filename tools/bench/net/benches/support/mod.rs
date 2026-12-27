//! Settings the benches build on both stacks: fixed entropy sources, so a
//! run repeats, and the limits of a Fictionet `Net`.

use fictionet_net::{Limits, Secrets};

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

/// A net's secrets, each its own fixed 32 octets.
pub const SECRETS: Secrets = Secrets {
    tcp_sequence_numbers: [1; 32],
    tcp_ports: [2; 32],
    udp_ports: [7; 32],
    ipv4_identifications: [6; 32],
    neighbor_times: [3; 32],
    duplicate_address_nonces: [6; 32],
};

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
        .tcp_sockets(connections)
        .tcp_receive_bytes(tcp_bytes)
        .tcp_send_bytes(tcp_bytes)
        .udp_sockets(udp_sockets)
        .udp_datagrams(entries)
        .udp_queue_bytes(udp_bytes)
}
