//! A net's settings in every bench: fixed entropy sources, so a run repeats.

use fictionet_net::Secrets;

/// A net's secrets, each its own fixed 32 octets.
pub const SECRETS: Secrets = Secrets {
    tcp_sequence_numbers: [1; 32],
    tcp_ports: [2; 32],
    udp_ports: [7; 32],
    ipv4_identifications: [6; 32],
    neighbor_times: [3; 32],
    duplicate_address_nonces: [6; 32],
};
