mod accept_control;
mod accept_control_owed;
mod accept_data_calls;
mod accept_echo;
mod accept_messages;
mod accept_network_calls;
mod accept_new_network;
mod accept_new_network_lent;
mod accept_next_hop;
mod accept_next_hop6;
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
mod allocator;
mod answer_read_late;
mod answers_in_turn;
mod any_ip;
mod arp_wait_deferred;
mod begun_datagram;
mod broadcast_after_bootstrap;
mod build_stack;
mod built_sockets;
mod clone;
mod closed_window_kept;
mod configure;
mod cookie_type_of_service;
mod default_gateways;
mod dhcp_server_allocator;
mod dns_over_tcp;
mod dns_server_allocator;
mod entropy;
mod ethernet_jumbo;
mod facade;
mod failed_router_place;
mod full_reset_queue;
mod full_table;
mod half_open_device_full;
mod held_back;
mod host_calls;
#[cfg(feature = "socket-tcp-cubic")]
mod http1_byte_stream;
mod interface_input;
mod ipv6_neighbour_places;
mod late_first_solicitation;
mod learn_without_a_free_place;
mod limit_ends_after_all_of_it;
mod link_local_broadcast_gateway;
mod link_local_broadcast_source;
mod link_mss;
mod listen_backlog;
mod long_echo_reply;
mod lookup_among_known;
mod maintenance_tells_sockets;
mod malformed_packets;
mod many_live_hosts;
mod memory;
mod neighbor_frames;
mod neighbors_served;
mod neighbors_share_places;
mod neighbour_given_up;
mod ninth_lookup;
mod no_neighbour_place_free;
mod no_poll_alloc;
mod number_of_a_dial;
mod odd_packets;
mod one_refused_one_sent;
mod owed_error_own_address;
mod owed_messages_after_poll;
mod own_address;
mod own_address_burst;
mod own_address_sizes;
mod owned_build_past_memory;
mod pair;
mod place_free_without_a_send;
mod poll_answer;
mod poll_at_is_work;
mod poll_tells_a_timer_end;
mod polling_and_wakers;
mod put_off;
mod put_off_segments;
mod reassembly_deadline_device_full;
mod reassembly_poll_at;
mod refused_before_memory;
mod reset_after_cookie;
mod reset_after_opening;
mod reset_before_syn;
mod reset_type_of_service;
mod resets_in_turn;
mod route_ends_while_a_lookup_runs;
mod route_ends_while_a_packet_waits;
mod runs_at_open;
mod sack_recovery;
mod send_before_open;
mod sent_table_grows;
mod silent_neighbour;
mod sizes_at_open;
mod smoltcp_api;
mod stack_stress;
mod support;
mod syn_answered_inside;
mod syn_put_off;
mod tcp_close;
mod tcp_endpoint_boundaries;
mod tcp_ends_device_full;
mod tcp_full_polls;
mod tcp_memory_at_open;
mod tcp_read_after_end;
mod tcp_table_grows;
mod time_wait_memory;
mod two_answers_in_one_millisecond;
mod typed_set;
mod udp_any_ip_source_duplicate;
mod udp_any_ip_source_not_held;
mod udp_link_local_broadcast;
mod udp_longest_in_fragments;
mod udp_no_route;
mod udp_no_source_address;
mod udp_options_to_itself;
mod udp_path_mtu;
mod udp_permission_broadcast;
mod udp_reassembly_room;
mod udp_received_options;
mod udp_reserve_change;
mod udp_send_declined;
mod udp_send_length;
mod udp_send_room;
mod udp_sent_options;
mod udp_services;
mod udp_silent_drops;
mod udp_smoltcp;
mod udp_source_given_back;
mod udp_table_grows;
mod udp_v6_small_link;
mod udp_wildcard_source;
mod v6;
mod v6_small_link;

/// The key of IPv4's Identifications in every test network.
pub const IPV4_ID_KEY: [u8; 32] = [6; 32];

/// The secrets of a test network: each from the test number `seed` and its
/// place, and the UDP ports' `[udp; 32]`, so a run repeats.
pub fn secrets_of(seed: u64, udp: u8) -> fictionet_net::Secrets {
    let of = |place: u8| {
        let mut bytes = [place; 32];
        bytes[..8].copy_from_slice(&seed.to_le_bytes());
        bytes
    };
    fictionet_net::Secrets {
        tcp_sequence_numbers: of(1),
        tcp_ports: of(2),
        udp_ports: [udp; 32],
        ipv4_identifications: IPV4_ID_KEY,
        neighbor_times: of(3),
        duplicate_address_nonces: of(6),
    }
}

/// A device that has no frame and takes none. A poll of one frame on it
/// moves the clock, applies the routes set and tells the sockets what the
/// layers below owe them, and neither receives nor sends.
pub struct NoFrames;

impl fictionet_net::phy::Device for NoFrames {
    fn capabilities(&self) -> fictionet_net::phy::DeviceCapabilities {
        fictionet_net::phy::DeviceCapabilities::default()
    }

    fn receive(&mut self, _: fictionet_core::Time) -> Option<&[u8]> {
        None
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: fictionet_core::Time, _: usize) -> Option<&mut [u8]> {
        None
    }

    fn send(&mut self) {}
}
