//! Wire formats: message types, parsers, encoders and framers, with no
//! I/O.
//!
//! [`codec`] holds the pieces every module is built from: a `Wire` value
//! reads one message from a slice and writes it back, a `Decode` is a
//! framer, and a `Stream` drives one over unread input. Each protocol is a
//! module at the crate root. [`pcap`] writes captures. [`test_support`] is
//! what the tests of a codec are written with.
//!
//! Nothing here names a network, a service or the web: the crate depends
//! on the world core and the layer framework alone.

/// The allocator the tests measure with, and the cost harness over it.
#[cfg(test)]
#[allow(unsafe_code)]
#[path = "../../verification/resources/alloc.rs"]
mod alloc;
#[cfg(test)]
#[path = "../../verification/resources/cost.rs"]
mod cost;

pub mod codec;
/// Pcapng output for packets supplied by the caller.
pub mod pcap;
pub mod test_support;

pub mod amqp;
pub mod arp;
pub mod asn1;
pub mod bacnet;
pub mod bgp;
pub mod book_levels;
pub mod cboe_boe;
pub mod cboe_pitch;
#[doc = include_str!("cme_mdp3/docs.md")]
pub mod cme_mdp3;
pub mod coap;
pub mod cotp;
pub mod dcerpc;
pub mod dhcp;
pub mod dhcpv6;
pub mod diameter;
pub mod dnp3;
pub mod dns;
pub mod dtls;
pub mod enip;
pub mod ethernet;
pub mod fast;
pub mod fastcgi;
pub mod fields;
pub mod fins;
pub mod fix;
pub mod ftp;
pub mod geneve;
pub mod git_protocol;
pub mod gre;
pub mod grpc;
pub mod hpack;
pub mod http1;
pub mod http2;
pub mod http3;
pub mod huffman;
pub mod iec104;
pub mod igmp;
pub mod ike;
pub mod imap;
pub mod imf;
pub mod ip;
pub mod ipp;
pub mod ipsec;
pub mod itch;
pub mod json;
pub mod json_schema;
pub mod jsonrpc;
pub mod kafka;
pub mod kerberos;
pub mod keys;
pub mod l2tp;
pub mod ldap;
pub mod memcache;
pub mod mime_multipart;
pub mod mld;
pub mod modbus;
pub mod moldudp64;
pub mod mongodb;
pub mod mptcp;
pub mod mqtt;
pub mod mysql;
pub mod nbdgm;
pub mod nbns;
pub mod nbss;
pub mod ndp;
pub mod netbios;
pub mod nfs;
pub mod ntlmssp;
pub mod ntp;
pub mod ocsp;
pub mod onc_rpc;
pub mod opcua;
pub mod openvpn;
pub mod ospf;
pub mod ouch;
pub mod pcp;
pub mod pim;
pub mod pop3;
pub mod portmap;
pub mod postgres;
pub mod prefix_int;
pub mod protobuf;
pub mod proxy_protocol;
pub mod qpack;
pub mod quic;
pub mod radius;
pub mod rdp;
pub mod resp;
pub mod rfb;
pub mod rip;
pub mod rtcp;
pub mod rtp;
pub mod rtsp;
pub mod s7comm;
pub mod sbe;
pub mod sdp;
pub mod session;
pub mod sftp;
pub mod sip;
pub mod slmp;
pub mod smb2;
pub mod smtp;
pub mod snmp;
pub mod socks;
pub mod soupbintcp;
pub mod spnego;
pub mod sse;
pub mod ssh;
pub mod stun;
pub mod syslog;
pub mod tds;
pub mod telnet;
pub mod tftp;
pub mod thrift;
pub mod tpkt;
pub mod urlencoded_form;
pub mod vrrp;
pub mod vxlan;
pub mod wake_on_lan;
pub mod websocket;
pub mod whois;
pub mod wireguard;
pub mod x509;
pub mod xml;
pub mod zabbix;
