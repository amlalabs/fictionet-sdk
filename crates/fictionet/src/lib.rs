//! Fictionet's crates behind one name.
//!
//! Core's names are at the top level (`fictionet::Address`). The rest
//! follows the repository's layout:
//!
//! - [`protocols`]: parsers and encoders, one module per protocol message family.
//! - [`interfaces`]: the records two neighboring layers or engines exchange.
//! - [`engines`]: the protocol engines that run over the sockets.
//! - [`net`]: a host of link, IP, UDP and TCP and its sockets, as one
//!   network.
//! - [`router`]: a router between ports, with rules a program writes.
//! - [`wire`]: the wire between hosts.
//! - [`codec`] (the codec building blocks and the byte parsers,
//!   `codec::Parse`), [`crypto`], [`kdf`], [`pz`] and
//!   [`simd`]: the parts the crates above are made of.
//!
//! ```
//! use fictionet::engines::{dhcp, dns, http1, http2, http3, modbus, mptcp, ssh};
//! use fictionet::interfaces::{
//!     byte_stream, datagrams, datagrams_with_ports, frames, packets, sockets, streams,
//! };
//! use fictionet::protocols::{charsets, domain_names, httpsig, jose, json};
//! use fictionet::{net, router, wire};
//! ```
//!
//! The stack and its layers are under [`net`], and not re-exported:
//!
//! ```compile_fail,E0432
//! use fictionet::stack;
//! ```
//!
//! ```compile_fail,E0432
//! use fictionet::layers;
//! ```
#![no_std]

pub use fictionet_codec as codec;
pub use fictionet_core::*;
pub use fictionet_crypto as crypto;
pub use fictionet_kdf as kdf;
pub use fictionet_net as net;
pub use fictionet_pz as pz;
pub use fictionet_router as router;
pub use fictionet_simd as simd;
#[cfg(feature = "rustls")]
pub use fictionet_tls_rustls as tls_rustls;
pub use fictionet_wire as wire;

/// Parsers and encoders, one module per protocol message family.
pub mod protocols {
    pub use fictionet_proto_asn1::asn1;
    pub use fictionet_proto_charsets as charsets;
    pub use fictionet_proto_dhcp::dhcp;
    pub use fictionet_proto_dns::{dns_framing, dns_message, dns_options};
    pub use fictionet_proto_domain_names as domain_names;
    pub use fictionet_proto_hpack::hpack;
    pub use fictionet_proto_http1::http1;
    pub use fictionet_proto_http2::http2;
    pub use fictionet_proto_http3::http3;
    pub use fictionet_proto_httpsig as httpsig;
    pub use fictionet_proto_huffman::huffman;
    pub use fictionet_proto_ip::{icmp, ip};
    pub use fictionet_proto_jose as jose;
    pub use fictionet_proto_json as json;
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

/// The records two neighbors exchange, one module per interface.
pub mod interfaces {
    pub use fictionet_interface_byte_stream as byte_stream;
    pub use fictionet_interface_datagrams as datagrams;
    pub use fictionet_interface_datagrams_with_ports as datagrams_with_ports;
    pub use fictionet_interface_frames as frames;
    pub use fictionet_interface_packets as packets;
    pub use fictionet_interface_sockets as sockets;
    pub use fictionet_interface_streams as streams;
}

/// The protocol engines, one module per engine.
pub mod engines {
    pub use fictionet_engine_dhcp as dhcp;
    pub use fictionet_engine_dns as dns;
    pub use fictionet_engine_http1 as http1;
    pub use fictionet_engine_http2 as http2;
    pub use fictionet_engine_http3 as http3;
    pub use fictionet_engine_modbus as modbus;
    pub use fictionet_engine_mptcp as mptcp;
    pub use fictionet_engine_ssh as ssh;
}
