//! ICMP: answering pings.
//!
//! Use this module when a machine in the world should answer `ping`. It has
//! plain functions that read and build packets. They start no task and take
//! no context. Nothing answers pings unless the world does it, so a machine
//! with no ICMP loop looks silent to `ping`.
//!
//! Answering pings takes a short loop on the ICMP end that
//! [`ip::split_protocols`] returns. It
//! receives each ICMP packet, builds the reply with [`echo_reply`], and
//! sends it back:
//!
//! ```
//! # use fictionet::{Cx, End, stdlib::network::icmp};
//! # async fn answer(fcx: Cx, mut icmp: End, addr: std::net::IpAddr) {
//! while let Ok(packet) = fcx.recv(&mut icmp).await {
//!     if let Some(reply) = icmp::echo_reply(&packet, addr) {
//!         icmp.send(reply);
//!     }
//! }
//! # }
//! ```
//!
//! To answer pings slowly, or only some of the time, change one line of
//! that loop: sleep with [`Cx::sleep`](fictionet::Cx::sleep) before sending, or
//! skip the send when [`Cx::random_f64`](fictionet::Cx::random_f64) is above
//! some threshold.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::sync::Arc;

use fictionet::Packet;
use fictionet::stdlib::network::ip::{self, Fields, Header, protocol};

/// Constructs IPv4 header fields from reply source, reply destination,
/// request TOS, and whether the reply is an error rather than an echo.
pub type Ipv4Fields = Arc<dyn Fn(Ipv4Addr, Ipv4Addr, u8, bool) -> Fields + Send + Sync>;

/// Host choices shared by echo replies and transport errors.
#[derive(Clone, Default)]
pub struct Options {
    /// Accept IPv4 echo requests with a nonzero code and echo that code.
    pub echo_nonzero_code: bool,
    /// Header policy for IPv4 replies. IPv6 retains the default behavior.
    pub ipv4_fields: Option<Ipv4Fields>,
}

impl Options {
    fn fields(&self, from: IpAddr, to: IpAddr, tos: u8, error: bool, default: Fields) -> Fields {
        match (&self.ipv4_fields, from, to) {
            (Some(make), IpAddr::V4(from), IpAddr::V4(to)) => make(from, to, tos, error),
            _ => default,
        }
    }
}

/// The reply to `packet`, if it is an echo request (a ping) sent to `addr`.
///
/// Returns `None` for any other packet. Works for IPv4 and IPv6.
///
/// The reply comes from `addr`, goes to the request's source, and carries
/// the request's identifier, sequence number and data, with a TTL or hop
/// limit of 64 and correct checksums. A request with a wrong ICMP checksum
/// gets no reply, as from a kernel, and so does one from a source that is
/// not one host: the unspecified address, loopback, a multicast address,
/// or over IPv4 network 0, class E (240/4) or the broadcast address. So
/// does a fragment: put fragments back
/// together first, as [`split_protocols`](fictionet::stdlib::network::ip::split_protocols)
/// does. IPv4 options and IPv6 extension headers of the request are not
/// copied into the reply. A request with IPv6 extension headers that a host
/// must not accept, such as an unknown option whose type says to discard
/// the packet, gets no reply; `split_protocols` drops those before they get
/// here, and answers the ones RFC 8200 asks it to.
pub fn echo_reply(packet: &[u8], addr: IpAddr) -> Option<Packet> {
    Options::default().echo_reply(packet, addr)
}

impl Options {
    /// Builds an echo reply using this host's receive and header choices.
    pub fn echo_reply(&self, bytes: &[u8], addr: IpAddr) -> Option<Packet> {
        let ip = Header::parse_whole(bytes)?;
        if ip.dst != addr || !is_one_host(ip.src) {
            return None;
        }
        let icmp = ip.payload(bytes);
        // Type 8 is an echo request over IPv4, 0 its reply; 128 and 129 over
        // IPv6. The checksum covers a pseudo-header only over IPv6.
        let (proto, request, reply, sum) = match addr {
            IpAddr::V4(_) => (protocol::ICMP, 8, 0, ip::checksum(icmp)),
            IpAddr::V6(_) => (
                protocol::ICMPV6,
                128,
                129,
                ip::transport_checksum(ip.src, addr, protocol::ICMPV6, icmp),
            ),
        };
        if ip.protocol != proto
            || icmp.len() < 8
            || icmp[0] != request
            || (icmp[1] != 0 && !(addr.is_ipv4() && self.echo_nonzero_code))
            || sum != 0
        {
            return None;
        }
        let mut message = icmp.to_vec();
        message[0] = reply;
        set_checksum(&mut message, addr, ip.src);
        // Default IPv4 fields echo the request; a host policy may replace them.
        let fields = self.fields(
            addr,
            ip.src,
            bytes[1],
            false,
            Fields {
                id: u16::from_be_bytes([bytes[4], bytes[5]]),
                tos: bytes[1],
                dont_fragment: false,
                ..Fields::default()
            },
        );
        let mut out = ip::packet_with(addr, ip.src, proto, fields, &message).into_vec();
        if addr.is_ipv6() {
            out[..4].copy_from_slice(&bytes[..4]);
        }
        Some(Packet::new(out))
    }
}

/// Sets the checksum of an ICMP or ICMPv6 message (bytes 2 and 3) from
/// `src` to `dst`.
fn set_checksum(icmp: &mut [u8], src: IpAddr, dst: IpAddr) {
    icmp[2..4].copy_from_slice(&[0, 0]);
    let sum = match src {
        IpAddr::V4(_) => ip::checksum(icmp),
        IpAddr::V6(_) => ip::transport_checksum(src, dst, protocol::ICMPV6, icmp),
    };
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
}

/// The ICMP "host unreachable" answer (type 3, code 1) to the IPv4 packet
/// `packet`, sent from `from`, as a router with no route to the packet's
/// destination sends it. A client then fails at once with "No route to
/// host", instead of waiting for a timeout.
///
/// `None` where [`error`] sends no answer.
pub fn host_unreachable(packet: &[u8], from: Ipv4Addr) -> Option<Packet> {
    error(packet, from.into(), 3, 1, 0)
}

/// The ICMP "time exceeded in transit" answer (type 11, code 0) to the IPv4
/// or IPv6 packet `packet`, sent from `from`, as a router sends it when a
/// packet's TTL or hop limit runs out. For IPv6 it is ICMPv6 type 3, code 0.
/// This is what `traceroute` reads.
///
/// `None` where [`error`] sends no answer, or when `from` is not of the
/// packet's family.
pub fn time_exceeded(packet: &[u8], from: IpAddr) -> Option<Packet> {
    let kind = if from.is_ipv4() { 11 } else { 3 };
    error(packet, from, kind, 0, 0)
}

/// The ICMPv6 "destination unreachable, address unreachable" answer (type
/// 1, code 3) to the IPv6 packet `packet`, sent from `from`. Linux reports
/// it to the program as "No route to host", as it does ICMP "host
/// unreachable".
///
/// `None` where [`error`] sends no answer.
pub fn address_unreachable(packet: &[u8], from: Ipv6Addr) -> Option<Packet> {
    error(packet, from.into(), 1, 3, 0)
}

/// The ICMP or ICMPv6 error message of `kind` and `code` about `packet`, a
/// whole IP packet, sent from `from` back to the packet's source. `word` is
/// the message's second 32-bit word: the pointer of a parameter problem,
/// the MTU of "packet too big", and 0 for most others. The message quotes
/// as much of the packet as fits in 576 bytes over IPv4 (RFC 1812) and in
/// the minimum MTU, 1,280 bytes, over IPv6 (RFC 4443).
///
/// `None` where the RFCs forbid an answer (RFC 1122 section 3.2.2, RFC 4443
/// section 2.4):
///
/// - for a packet from an address that is not one host (unspecified,
///   loopback, multicast, or over IPv4 network 0, class E or the broadcast
///   address) or to a multicast or broadcast address;
/// - for an ICMP error: over IPv4 only queries (echo, timestamp,
///   information, mask) are answered; over IPv6, errors (types below 128)
///   and redirects (137) are not, nor the other neighbor discovery
///   messages (133 to 136), which belong to one link;
/// - over IPv4, for a fragment after the first. Over IPv6 such a fragment
///   is answered, as by Linux, since it holds no ICMPv6 type to read;
/// - when `from` is not of the packet's family, or the packet cannot be
///   read.
pub fn error(packet: &[u8], from: IpAddr, kind: u8, code: u8, word: u32) -> Option<Packet> {
    Options::default().error(packet, from, kind, code, word)
}

impl Options {
    /// Builds an ICMP error with this host's header choices and [`error`]'s exclusions.
    pub fn error(
        &self,
        packet: &[u8],
        from: IpAddr,
        kind: u8,
        code: u8,
        word: u32,
    ) -> Option<Packet> {
        let ip = Header::parse(packet)?;
        let later = ip.fragment.is_some_and(|f| f.offset != 0);
        let first = ip.payload(packet).first().copied();
        let (proto, limit) = match (ip.src, ip.dst, from) {
            (IpAddr::V4(_), IpAddr::V4(dst), IpAddr::V4(_)) => {
                if later || !is_one_host(ip.src) {
                    return None;
                }
                if dst.is_broadcast() || dst.is_multicast() {
                    return None;
                }
                if ip.protocol == protocol::ICMP
                    && !first.is_some_and(|k| matches!(k, 0 | 8 | 13..=18))
                {
                    return None;
                }
                (protocol::ICMP, 576 - 28)
            }
            (IpAddr::V6(_), IpAddr::V6(dst), IpAddr::V6(_)) => {
                if !is_one_host(ip.src) || dst.is_multicast() {
                    return None;
                }
                if ip.protocol == protocol::ICMPV6
                    && !later
                    && first.is_none_or(|t| t < 128 || (133..=137).contains(&t))
                {
                    return None;
                }
                (protocol::ICMPV6, 1280 - 48)
            }
            _ => return None,
        };
        let quote = &packet[..ip.payload.end.min(limit)];
        let mut icmp = Vec::with_capacity(8 + quote.len());
        icmp.extend_from_slice(&[kind, code, 0, 0]);
        icmp.extend_from_slice(&word.to_be_bytes());
        icmp.extend_from_slice(quote);
        set_checksum(&mut icmp, from, ip.src);
        let fields = self.fields(from, ip.src, packet[1], true, Fields::default());
        Some(ip::packet_with(from, ip.src, proto, fields, &icmp))
    }
}

/// Whether `src` can be the source of one host: not the unspecified
/// address, a multicast address or loopback (which never comes from the
/// network); over IPv4 also not an address in network 0, a class E
/// address (240/4) or the broadcast address (RFC 1122, sections 3.2.1.3
/// and 3.2.2; RFC 1812, section 4.3.2.7; RFC 4291, section 2.5.2).
fn is_one_host(src: IpAddr) -> bool {
    match src {
        IpAddr::V4(a) => {
            let [first, ..] = a.octets();
            !(first == 0 || first >= 240 || a.is_multicast() || a.is_loopback())
        }
        IpAddr::V6(a) => !(a.is_unspecified() || a.is_multicast() || a.is_loopback()),
    }
}

