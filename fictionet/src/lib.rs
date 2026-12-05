//! Fictionet behind one name. Clients and demos depend on this crate only.
//!
//! Core's names are at the top level (`fictionet::Address`). The rest
//! follows the repository's layout:
//!
//! - [`proto`]: parsers and encoders, one module per protocol message family.
//! - [`interfaces`]: the records two neighboring layers or engines exchange.
//! - [`layers`]: link, IP, UDP and TCP.
//! - [`engines`]: the protocol engines that run over the layers.
//! - [`stack`]: the four layers joined into one host.
//! - [`net`]: that host behind smoltcp's interface.
//! - [`wire`]: the wire between hosts.
//! - [`codec`] (the codec building blocks and the byte machines,
//!   `codec::SM`), [`crypto`], [`kdf`], [`packet_pool`], [`pz`] and
//!   [`simd`]: the parts the crates above are made of.
//!
//! ```
//! use fictionet::engines::{dhcp, dns, http1, http2, http3, modbus, mptcp, ssh};
//! use fictionet::interfaces::{
//!     byte_stream, datagrams, datagrams_with_ports, frames, packets, sockets, streams,
//! };
//! use fictionet::layers::{ip, link, tcp, udp};
//! use fictionet::proto::{charsets, domain_names, httpsig, jose, json};
//! use fictionet::{net, stack, wire};
//! ```
#![no_std]

pub use fictionet_codec as codec;
pub use fictionet_core::*;
pub use fictionet_crypto as crypto;
pub use fictionet_kdf as kdf;
pub use fictionet_net as net;
pub use fictionet_network as wire;
pub use fictionet_packet_pool as packet_pool;
pub use fictionet_pz as pz;
pub use fictionet_simd as simd;
pub use fictionet_stack as stack;

/// Parsers and encoders, one module per protocol message family.
pub mod proto {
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

/// The network layers, one module per layer.
pub mod layers {
    pub use fictionet_layer_ip as ip;
    pub use fictionet_layer_link as link;
    pub use fictionet_layer_tcp as tcp;
    pub use fictionet_layer_udp as udp;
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
    #[cfg(feature = "rustls")]
    pub use fictionet_tls_rustls as tls_rustls;
}
