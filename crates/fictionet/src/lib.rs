//! Fictionet's crates behind one name.
//!
//! Core's names are at the top level (`fictionet::Address`). The rest
//! follows the repository's layout:
//!
//! - [`protocols`]: reading and writing packets, one module per protocol.
//! - [`interfaces`]: the records two neighboring layers or engines exchange.
//! - [`engines`]: the protocol engines that run over the sockets.
//! - [`net`]: a host of link, IP, UDP and TCP and its sockets, as one
//!   network.
//! - [`router`]: a router between ports, with rules a program writes.
//! - [`wire`]: the wire between hosts.
//! - [`codec`] (the codec building blocks and the byte parsers),
//!   `crypto`, [`kdf`], [`pz`] and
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
//! # Features
//!
//! | Feature | Default | What it does |
//! |---|---|---|
//! | `std` | yes | Uses the standard library. Turns on `alloc`. |
//! | `alloc` | yes | Adds what needs a heap: [`net::Builder::build`], [`router::OwnedRouter`], `crypto`, the HTTP and SSH engines, and the modules for HTTP/1, HPACK, QPACK and JOSE messages. |
//! | `socket-tcp-cubic` | yes | Adds CUBIC beside Reno. |
//! | `rustls` | no | Adds `tls_rustls`. |
//!
//! With `default-features = false` the crate needs no standard library and no
//! heap.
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
#[cfg(feature = "alloc")]
pub use fictionet_crypto as crypto;
pub use fictionet_kdf as kdf;
pub use fictionet_net as net;
pub use fictionet_pz as pz;
pub use fictionet_router as router;
pub use fictionet_simd as simd;
#[cfg(feature = "rustls")]
pub use fictionet_tls_rustls as tls_rustls;
pub use fictionet_wire as wire;

/// Reading and writing the packets of each protocol, one module per protocol.
pub mod protocols {
    pub use fictionet_proto_asn1::asn1;
    pub use fictionet_proto_charsets as charsets;
    pub use fictionet_proto_dhcp::dhcp;
    pub use fictionet_proto_domain_names as domain_names;
    #[cfg(feature = "alloc")]
    pub use fictionet_proto_http1::http1;
    pub use fictionet_proto_http2::http2;
    pub use fictionet_proto_http3::http3;
    pub use fictionet_proto_httpsig as httpsig;
    pub use fictionet_proto_huffman::huffman;
    #[cfg(feature = "alloc")]
    pub use fictionet_proto_jose as jose;
    pub use fictionet_proto_json as json;
    pub use fictionet_proto_keys::keys;
    pub use fictionet_proto_link as link;
    pub use fictionet_proto_modbus::modbus;
    pub use fictionet_proto_mptcp::mptcp;
    pub use fictionet_proto_prefix_int::prefix_int;
    pub use fictionet_proto_x509::x509;

    /// DNS messages, their framing on a stream, and EDNS options.
    pub mod dns {
        pub use fictionet_proto_dns::{
            dns_framing as framing, dns_message as message, dns_options as options,
        };
    }

    /// HPACK: its representations, and whole field blocks read and written.
    #[cfg(feature = "alloc")]
    pub mod hpack {
        pub use fictionet_proto_hpack::hpack::*;
        pub use fictionet_proto_hpack::{decoder, encoder, table};
    }

    /// IPv4, IPv6 and ICMP.
    pub mod ip {
        pub use fictionet_proto_ip::ip::*;
        pub use fictionet_proto_ip::{address, icmp, ipv4, ipv6};
    }

    /// QPACK: its instructions and field lines, and the decoder's side.
    #[cfg(feature = "alloc")]
    pub mod qpack {
        pub use fictionet_proto_qpack::decoder;
        pub use fictionet_proto_qpack::qpack::*;
    }

    /// QUIC's messages, and its round-trip estimate and probe timer.
    pub mod quic {
        pub use fictionet_proto_quic::quic::*;
        pub use fictionet_proto_quic::rtt;
    }

    /// SSH: identification, binary packets, and the messages of each part.
    pub mod ssh {
        pub use fictionet_proto_ssh::ssh::*;
        pub use fictionet_proto_ssh::{
            ident, packet, ssh_connection as connection, ssh_host as host,
            ssh_transport as transport,
        };
    }

    /// TCP: whole segments, their options and control bits.
    pub mod tcp {
        pub use fictionet_proto_tcp::segment;
        pub use fictionet_proto_tcp::tcp::*;
    }

    /// TLS records, handshake messages and extensions.
    pub mod tls {
        pub use fictionet_proto_tls::body;
        pub use fictionet_proto_tls::tls::*;
    }

    /// UDP: whole datagrams, and the header.
    pub mod udp {
        pub use fictionet_proto_udp::datagram;
        pub use fictionet_proto_udp::udp::*;
    }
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
    #[cfg(feature = "alloc")]
    pub use fictionet_engine_http1 as http1;
    #[cfg(feature = "alloc")]
    pub use fictionet_engine_http2 as http2;
    #[cfg(feature = "alloc")]
    pub use fictionet_engine_http3 as http3;
    pub use fictionet_engine_modbus as modbus;
    pub use fictionet_engine_mptcp as mptcp;
    #[cfg(feature = "alloc")]
    pub use fictionet_engine_ssh as ssh;
}
