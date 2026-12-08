mod any_ip;
mod arp_wait_deferred;
#[cfg(feature = "socket-dhcpv4")]
mod dhcp_client_frames;
#[cfg(feature = "socket-dhcpv4")]
mod dhcp_server;
#[cfg(feature = "socket-dhcpv4")]
mod dhcpv4;
#[cfg(all(feature = "socket-dhcpv4", feature = "socket-dns"))]
mod dhcpv4_dns;
#[cfg(feature = "socket-dns")]
mod dns;
#[cfg(feature = "socket-dns")]
mod dns_server;
#[cfg(feature = "socket-dns")]
mod dns_server_transport;
#[cfg(feature = "socket-dns")]
mod dns_tcp_link;
#[cfg(feature = "socket-dhcpv4")]
mod entropy;
mod ethernet_jumbo;
mod host_calls;
#[cfg(feature = "socket-tcp-cubic")]
mod http1_byte_stream;
mod link_mss;
mod malformed_packets;
// The opt-in `trace` feature records TCP clause-checker traces on the heap.
#[cfg(not(feature = "trace"))]
mod no_poll_alloc;
mod open_stack_init;
mod pair;
mod polling_and_wakers;
mod smoltcp_api;
mod stack_stress;
mod support;
mod tcp_close;
mod tcp_endpoint_boundaries;
mod udp_path_mtu;
mod udp_smoltcp;
mod v6;

/// Interface settings with `hardware` and every entropy source seeded from
/// the test number `seed` and its place, so a run repeats.
pub fn config_of(
    hardware: fictionet_net::wire::HardwareAddress,
    seed: u64,
) -> fictionet_net::iface::Config {
    use fictionet_core::{DadSource, DhcpSource, DnsSource, IsnKey, NdSource, PortSource};
    use fictionet_net::iface::LinkSources;
    let of = |place: u8| {
        let mut bytes = [place; 32];
        bytes[..8].copy_from_slice(&seed.to_le_bytes());
        bytes
    };
    fictionet_net::iface::Config::new(
        hardware,
        IsnKey::new(of(1)),
        PortSource::new(of(2)),
        LinkSources {
            nd: NdSource::new(of(3)),
            dad: DadSource::new(of(6)),
        },
        DhcpSource::new(of(4)),
        DnsSource::new(of(5)),
    )
}
