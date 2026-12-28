mod accept_control;
mod accept_control_owed;
mod accept_data_calls;
mod accept_echo;
mod accept_messages;
mod accept_network_calls;
mod accept_new_network;
mod accept_new_network_lent;
mod accept_next_hop;
mod accept_poll_end;
mod accept_reads;
mod accept_settings;
mod accept_socket_calls;
mod accept_wake_late;
mod accept_wake_time;
mod accept_whole_stack;
mod accept_wire;
mod ack_due_and_poll_at;
mod advertised_first;
mod any_ip;
mod arp_wait_deferred;
mod built_sockets;
mod clone;
mod configure;
mod entropy;
mod ethernet_jumbo;
mod facade;
mod failed_router_place;
mod full_table;
mod half_open_device_full;
mod host_calls;
#[cfg(feature = "socket-tcp-cubic")]
mod http1_byte_stream;
mod interface_input;
mod ipv6_neighbour_places;
mod late_first_solicitation;
mod learn_without_a_free_place;
mod limit_ends_after_all_of_it;
mod link_local_broadcast_gateway;
mod link_mss;
mod maintenance_tells_sockets;
mod malformed_packets;
mod memory;
mod neighbour_given_up;
mod ninth_lookup;
mod no_neighbour_place_free;
mod no_poll_alloc;
mod odd_packets;
mod one_refused_one_sent;
mod owed_messages_after_poll;
mod owned_build_past_memory;
mod pair;
mod place_free_without_a_send;
mod poll_answer;
mod poll_tells_a_timer_end;
mod polling_and_wakers;
mod put_off_segments;
mod reassembly_deadline_device_full;
mod reassembly_poll_at;
mod route_ends_while_a_lookup_runs;
mod route_ends_while_a_packet_waits;
mod sack_recovery;
mod send_before_open;
mod silent_neighbour;
mod smoltcp_api;
mod stack_stress;
mod support;
mod syn_put_off;
mod tcp_close;
mod tcp_endpoint_boundaries;
mod tcp_ends_device_full;
mod tcp_read_after_end;
mod two_answers_in_one_millisecond;
mod typed_set;
mod udp_any_ip_source_duplicate;
mod udp_any_ip_source_not_held;
mod udp_link_local_broadcast;
mod udp_no_source_address;
mod udp_path_mtu;
mod udp_permission_broadcast;
mod udp_reassembly_room;
mod udp_received_options;
mod udp_reserve_change;
mod udp_send_declined;
mod udp_send_length;
mod udp_send_room;
mod udp_services;
mod udp_silent_drops;
mod udp_smoltcp;
mod udp_source_given_back;
mod udp_v6_small_link;
mod udp_wildcard_source;
mod v6;
mod v6_small_link;

/// The key of IPv4's Identifications in every test network.
pub const IPV4_ID_KEY: [u8; 32] = [6; 32];

/// Network settings with `hardware` and every entropy source seeded from
/// the test number `seed` and its place, and UDP ports
/// drawn from `[udp; 32]`, so a run repeats.
pub fn net_config_of(
    hardware: fictionet_net::wire::HardwareAddress,
    seed: u64,
    udp: u8,
) -> fictionet_net::Config {
    use fictionet_core::{DadSource, IsnKey, NdSource, PortSource, UdpPortSource};
    use fictionet_net::iface::{Ipv4IdKey, LinkSources};
    let of = |place: u8| {
        let mut bytes = [place; 32];
        bytes[..8].copy_from_slice(&seed.to_le_bytes());
        bytes
    };
    fictionet_net::Config::new(
        hardware,
        IsnKey::new(of(1)),
        PortSource::new(of(2)),
        LinkSources {
            nd: NdSource::new(of(3)),
            dad: DadSource::new(of(6)),
        },
        Ipv4IdKey::new(IPV4_ID_KEY),
    )
    .udp_ports(UdpPortSource::new([udp; 32]))
}

/// A device that has no frame and takes none. A poll of one frame on it
/// moves the clock, applies the routes set and tells the sockets what the
/// layers below owe them, and neither receives nor sends.
pub struct NoFrames;

impl fictionet_net::phy::Device for NoFrames {
    fn capabilities(&self) -> fictionet_net::phy::DeviceCapabilities {
        fictionet_net::phy::DeviceCapabilities::default()
    }

    fn receive(&mut self, _: fictionet_net::time::Instant) -> Option<&[u8]> {
        None
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: fictionet_net::time::Instant, _: usize) -> Option<&mut [u8]> {
        None
    }

    fn send(&mut self) {}
}
