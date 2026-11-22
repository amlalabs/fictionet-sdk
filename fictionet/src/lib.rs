//! Fictionet behind one name. Clients and demos depend on this crate only.
//!
//! Core's names are at the top level (`fictionet::Address`).
//! Parsers and encoders for each protocol are under [`proto`], the codec
//! building blocks and the byte machines (`codec::SM`) under [`codec`], the protocol engines under [`engines`],
//! SIMD byte lanes under [`simd`], the network's packet pool under
//! [`packets`], and the stack behind smoltcp's interface under [`net`].
#![no_std]

pub use fictionet_codec as codec;
pub use fictionet_core::*;
pub use fictionet_crypto as crypto;
pub use fictionet_engines as engines;
pub use fictionet_net as net;
pub use fictionet_packets as packets;
pub use fictionet_simd as simd;

/// Parsers and encoders, one module per protocol message family.
pub mod proto {
    pub use fictionet_proto_asn1::asn1;
    pub use fictionet_proto_dhcp::dhcp;
    pub use fictionet_proto_dns::{dns_framing, dns_message, dns_options};
    pub use fictionet_proto_hpack::hpack;
    pub use fictionet_proto_http1::http1;
    pub use fictionet_proto_http2::http2;
    pub use fictionet_proto_http3::http3;
    pub use fictionet_proto_huffman::huffman;
    pub use fictionet_proto_ip::{icmp, ip};
    pub use fictionet_proto_keys::keys;
    pub use fictionet_proto_link::{arp, ethernet, ndp};
    pub use fictionet_proto_modbus::modbus;
    pub use fictionet_proto_mptcp::mptcp;
    pub use fictionet_proto_prefix_int::prefix_int;
    pub use fictionet_proto_qpack::qpack;
    pub use fictionet_proto_quic::quic;
    pub use fictionet_proto_ssh::{ssh, ssh_connection, ssh_host, ssh_transport};
    pub use fictionet_proto_tcp::tcp;
    pub use fictionet_proto_tls::tls;
    pub use fictionet_proto_udp::udp;
    pub use fictionet_proto_x509::x509;
}
