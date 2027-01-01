#![doc = include_str!("../README.md")]
//!
//! # Where to find what
//!
//! | To | see |
//! |---|---|
//! | open TCP and UDP sockets | [`net`], which starts with a first program and has guides |
//! | join networks and decide what passes between them | [`router`] |
//! | simulate delays and full cables between hosts, packet by packet | [`wire`] |
//! | speak DHCP, DNS, HTTP, SSH and others | [`engines`] |
//! | serve sites or send HTTP requests on TCP | `web` |
//! | run a simulated website | `web_apps` |
//! | read or write single packets | [`protocols`] |
//! | write an IP address or a network | [`Address`], [`Cidr`] |
//!
//! [`base`], [`codec`], `crypto`, [`kdf`], [`pz`], [`simd`] and [`interfaces`]
//! are the parts that these are made of. Most programs don't need them.
#![no_std]

#[cfg(doctest)]
mod refused;

pub use fictionet_codec as codec;
pub use fictionet_core::{Address, Cidr, Endpoint, PrefixTooLong, Time};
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

/// What layers and engines are made of: how layers join, tables and queues on
/// your memory, timers, and streams of random numbers.
pub mod base {
    pub use fictionet_core::{
        ChaCha20, CookieKey, DadSource, Deque, DhcpSource, DnsSource, Fold, Generator, Ipv4IdKey,
        IsnKey, Matches, NdSource, Piece, PortSource, Queue, Ring, Stream, Table, TimerArmError,
        TimerTable, UdpPortSource, byte_stream, clone_option, endpoints, layer, micros_to_ms, rtt,
        sat_mul_usize, serial, siphash,
    };
}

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

/// Drive a web client or serve a site over TCP.
#[cfg(feature = "alloc")]
pub use fictionet_web as web;

/// The records two neighbors exchange, one module per interface.
pub mod interfaces {
    pub use fictionet_interface_byte_stream as byte_stream;
    pub use fictionet_interface_datagrams_with_ports as datagrams_with_ports;
    pub use fictionet_interface_frames as frames;
    pub use fictionet_interface_packets as packets;
    pub use fictionet_interface_sockets as sockets;
    pub use fictionet_interface_streams as streams;

    /// What IP and the layers above it exchange. `DfMode`, `IcmpMessage` and
    /// `SendRefusal` are in [`net::socket`](crate::net::socket).
    pub mod datagrams {
        pub use fictionet_interface_datagrams::{
            Control, Datagram, DatagramDelivery, DatagramEndpoints, DatagramSource, Errored,
            HostView, IcmpAsk, IcmpHeard, IpDelivery, IpSend, Leading, Options4, PathNotice,
            PortUnreachable, Query, Reply, Request, SendResult, Specific, TooBig, TransportError,
            Up, Upward, length, too_big_of,
        };
    }
}

/// Simulated websites, one module per site. Each is a value that takes a request
/// and gives the reply. None of them is proved.
#[cfg(feature = "alloc")]
pub mod web_apps {
    pub use fictionet_web_app_reddit as reddit;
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
