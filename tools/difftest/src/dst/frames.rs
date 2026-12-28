//! Frames the simulation writes itself: TCP segments, UDP datagrams (with
//! any checksum), ICMP and `ICMPv6` errors quoting a packet, and IPv4 and
//! IPv6 fragments, over IPv4 or IPv6 in Ethernet.

use std::net::IpAddr;

use crate::wire::{self, Packet, pseudo, sum};

/// The first octet of a frame's IP packet.
pub const ETH: usize = 14;

/// The IP packet a frame carries.
#[must_use]
pub fn ip_of(frame: &[u8]) -> &[u8] {
    frame.get(ETH..).unwrap_or(&[])
}

/// An Ethernet frame carrying the IP `packet`.
#[must_use]
pub fn ethernet(src_mac: [u8; 6], dst_mac: [u8; 6], packet: &[u8]) -> Vec<u8> {
    let mut frame = Vec::with_capacity(ETH + packet.len());
    frame.extend_from_slice(&dst_mac);
    frame.extend_from_slice(&src_mac);
    let v6 = packet.first().is_some_and(|b| b >> 4 == 6);
    frame.extend_from_slice(if v6 { &[0x86, 0xdd] } else { &[0x08, 0x00] });
    frame.extend_from_slice(packet);
    frame
}

/// The IPv4 header fields the simulation sets.
#[derive(Debug, Clone, Copy)]
pub struct Ip4 {
    /// Identification.
    pub id: u16,
    /// Don't fragment.
    pub df: bool,
    /// Time to live.
    pub ttl: u8,
}

impl Default for Ip4 {
    fn default() -> Self {
        Self {
            id: 0x4d2,
            df: true,
            ttl: 64,
        }
    }
}

fn v4_header(
    src: [u8; 4],
    dst: [u8; 4],
    protocol: u8,
    len: usize,
    ip: Ip4,
    fragment: u16,
) -> Vec<u8> {
    let mut h = vec![0x45, 0];
    h.extend_from_slice(&((20 + len) as u16).to_be_bytes());
    h.extend_from_slice(&ip.id.to_be_bytes());
    let flags = if ip.df { 0x4000 } else { 0 } | fragment;
    h.extend_from_slice(&flags.to_be_bytes());
    h.extend_from_slice(&[ip.ttl, protocol, 0, 0]);
    h.extend_from_slice(&src);
    h.extend_from_slice(&dst);
    let check = !(sum(0, &h) as u16);
    h[10..12].copy_from_slice(&check.to_be_bytes());
    h
}

fn v6_header(src: [u8; 16], dst: [u8; 16], next: u8, len: usize) -> Vec<u8> {
    let mut h = vec![0x60, 0, 0, 0];
    h.extend_from_slice(&(len as u16).to_be_bytes());
    h.extend_from_slice(&[next, 64]);
    h.extend_from_slice(&src);
    h.extend_from_slice(&dst);
    h
}

/// An IP packet from `src` to `dst` carrying `payload` of `protocol`.
#[must_use]
pub fn ip_packet(src: IpAddr, dst: IpAddr, protocol: u8, payload: &[u8], ip: Ip4) -> Vec<u8> {
    let mut packet = match (src, dst) {
        (IpAddr::V4(s), IpAddr::V4(d)) => {
            v4_header(s.octets(), d.octets(), protocol, payload.len(), ip, 0)
        }
        (IpAddr::V6(s), IpAddr::V6(d)) => {
            v6_header(s.octets(), d.octets(), protocol, payload.len())
        }
        _ => return Vec::new(),
    };
    packet.extend_from_slice(payload);
    packet
}

/// A TCP segment to write.
#[derive(Debug, Clone, Default)]
pub struct Seg {
    /// Source port.
    pub sport: u16,
    /// Destination port.
    pub dport: u16,
    /// Sequence number.
    pub seq: u32,
    /// Acknowledgment number.
    pub ack: u32,
    /// Flags.
    pub flags: u8,
    /// Window field.
    pub window: u16,
    /// Payload.
    pub payload: Vec<u8>,
    /// Option octets (padded with NOPs to a multiple of 4).
    pub options: Vec<u8>,
}

/// The TCP octets of `seg` from `src` to `dst`, checksummed.
#[must_use]
pub fn tcp(src: IpAddr, dst: IpAddr, seg: &Seg) -> Vec<u8> {
    let mut options = seg.options.clone();
    while !options.len().is_multiple_of(4) {
        options.push(1);
    }
    let len = 20 + options.len() + seg.payload.len();
    let mut t = Vec::with_capacity(len);
    t.extend_from_slice(&seg.sport.to_be_bytes());
    t.extend_from_slice(&seg.dport.to_be_bytes());
    t.extend_from_slice(&seg.seq.to_be_bytes());
    t.extend_from_slice(&seg.ack.to_be_bytes());
    t.extend_from_slice(&[((5 + options.len() / 4) as u8) << 4, seg.flags]);
    t.extend_from_slice(&seg.window.to_be_bytes());
    t.extend_from_slice(&[0, 0, 0, 0]);
    t.extend_from_slice(&options);
    t.extend_from_slice(&seg.payload);
    let check = !(sum(pseudo(src, dst, 6, len), &t) as u16);
    t[16..18].copy_from_slice(&check.to_be_bytes());
    t
}

/// How a UDP datagram's checksum is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Checksum {
    /// The right one.
    Right,
    /// Off by one.
    Bad,
    /// Zero: "no checksum" in IPv4 (RFC 768), forbidden in IPv6 (RFC 8200 8.1).
    Zero,
    /// The payload chosen so the computed checksum is zero, sent as
    /// `0xffff` (RFC 768: "an all zero transmitted checksum value means
    /// that the transmitter generated no checksum"; zero is sent as ones).
    OnesForZero,
}

/// The UDP octets from `src`:`sport` to `dst`:`dport` carrying `payload`.
/// With [`Checksum::OnesForZero`] the last two octets of an even-length
/// payload of at least two octets are rewritten so the sum comes out zero.
#[must_use]
pub fn udp(
    (src, sport): (IpAddr, u16),
    (dst, dport): (IpAddr, u16),
    payload: &[u8],
    checksum: Checksum,
) -> Vec<u8> {
    let len = 8 + payload.len();
    let mut u = Vec::with_capacity(len);
    u.extend_from_slice(&sport.to_be_bytes());
    u.extend_from_slice(&dport.to_be_bytes());
    u.extend_from_slice(&(len as u16).to_be_bytes());
    u.extend_from_slice(&[0, 0]);
    u.extend_from_slice(payload);
    let base = pseudo(src, dst, 17, len);
    if checksum == Checksum::OnesForZero && payload.len() >= 2 && payload.len().is_multiple_of(2) {
        // Make the one's complement sum of everything 0xffff, so the
        // checksum computed over it is 0, then write 0xffff for it.
        let at = len - 2;
        u[at] = 0;
        u[at + 1] = 0;
        let partial = sum(base, &u) as u16;
        let fix = !partial;
        u[at..at + 2].copy_from_slice(&fix.to_be_bytes());
        u[6..8].copy_from_slice(&[0xff, 0xff]);
        return u;
    }
    let mut check = !(sum(base, &u) as u16);
    if check == 0 {
        check = 0xffff;
    }
    match checksum {
        Checksum::Right | Checksum::OnesForZero => u[6..8].copy_from_slice(&check.to_be_bytes()),
        Checksum::Bad => {
            // A field of zero would say that there is no checksum (RFC 768).
            let flip = if check == 0x0101 { 0x0202 } else { 0x0101 };
            u[6..8].copy_from_slice(&(check ^ flip).to_be_bytes());
        }
        Checksum::Zero => {}
    }
    u
}

/// An ICMP (or `ICMPv6`) error of `kind` and `code`, with the 4 octets
/// after the checksum `rest`, quoting `quoted` (as much of it as the
/// message may carry), from `src` to `dst`.
#[must_use]
pub fn icmp_error(
    src: IpAddr,
    dst: IpAddr,
    (kind, code): (u8, u8),
    rest: u32,
    quoted: &[u8],
) -> Vec<u8> {
    let v6 = src.is_ipv6();
    // RFC 1812 4.3.2.3 / RFC 4443 2.4(c): as much as fits in 576 / 1280.
    let room = if v6 { 1280 - 40 - 8 } else { 576 - 20 - 8 };
    let quote = &quoted[..quoted.len().min(room)];
    let m = icmp(src, dst, (kind, code), rest, quote);
    ip_packet(src, dst, if v6 { 58 } else { 1 }, &m, Ip4::default())
}

/// The ICMP (or `ICMPv6`) message of `kind` and `code` from `src` to `dst`,
/// checksummed: the 4 octets `rest`, then `data`.
#[must_use]
pub fn icmp(src: IpAddr, dst: IpAddr, (kind, code): (u8, u8), rest: u32, data: &[u8]) -> Vec<u8> {
    let mut m = vec![kind, code, 0, 0];
    m.extend_from_slice(&rest.to_be_bytes());
    m.extend_from_slice(data);
    let base = if src.is_ipv6() {
        pseudo(src, dst, 58, m.len())
    } else {
        0
    };
    let check = !(sum(base, &m) as u16);
    m[2..4].copy_from_slice(&check.to_be_bytes());
    m
}

/// One fragment: where it starts in the fragmentable part, its octets,
/// and whether more follow.
#[derive(Debug, Clone)]
pub struct Piece {
    /// Offset in octets (a multiple of 8 unless the plan breaks that).
    pub offset: usize,
    /// The octets.
    pub data: Vec<u8>,
    /// More fragments.
    pub more: bool,
}

/// The fragment packets of a datagram from `src` to `dst` of `protocol`
/// whose fragmentable part is cut into `pieces`, with identification `id`.
#[must_use]
pub fn fragments(
    src: IpAddr,
    dst: IpAddr,
    protocol: u8,
    id: u32,
    pieces: &[Piece],
) -> Vec<Vec<u8>> {
    pieces
        .iter()
        .map(|p| match (src, dst) {
            (IpAddr::V4(s), IpAddr::V4(d)) => {
                let field = (p.offset / 8) as u16 & 0x1fff | if p.more { 0x2000 } else { 0 };
                let ip = Ip4 {
                    id: id as u16,
                    df: false,
                    ttl: 64,
                };
                let mut packet =
                    v4_header(s.octets(), d.octets(), protocol, p.data.len(), ip, field);
                packet.extend_from_slice(&p.data);
                packet
            }
            (IpAddr::V6(s), IpAddr::V6(d)) => {
                let mut packet = v6_header(s.octets(), d.octets(), 44, 8 + p.data.len());
                let field = ((p.offset / 8) as u16) << 3 | u16::from(p.more);
                packet.extend_from_slice(&[protocol, 0]);
                packet.extend_from_slice(&field.to_be_bytes());
                packet.extend_from_slice(&id.to_be_bytes());
                packet.extend_from_slice(&p.data);
                packet
            }
            _ => Vec::new(),
        })
        .collect()
}

/// Cuts `data` into pieces of `size` octets (a multiple of 8; the last
/// may be shorter).
#[must_use]
pub fn cut(data: &[u8], size: usize) -> Vec<Piece> {
    let size = (size / 8).max(1) * 8;
    let mut pieces = Vec::new();
    let mut at = 0;
    while at < data.len() {
        let end = (at + size).min(data.len());
        pieces.push(Piece {
            offset: at,
            data: data[at..end].to_vec(),
            more: end < data.len(),
        });
        at = end;
    }
    if pieces.is_empty() {
        pieces.push(Piece {
            offset: 0,
            data: Vec::new(),
            more: false,
        });
    }
    pieces
}

/// What an IP packet is, read far enough to route and fragment it.
#[derive(Debug, Clone)]
pub struct IpView {
    /// Source.
    pub src: IpAddr,
    /// Destination.
    pub dst: IpAddr,
    /// Protocol (the upper layer after any fragment header).
    pub protocol: u8,
    /// IPv4 don't-fragment.
    pub df: bool,
    /// The header's length (IPv4 header, or the IPv6 fixed header).
    pub header: usize,
    /// IPv4 identification.
    pub id: u16,
    /// Whether it is itself a fragment.
    pub fragment: bool,
}

/// Reads the IP packet `p`.
#[must_use]
pub fn view(p: &[u8]) -> Option<IpView> {
    match p.first()? >> 4 {
        4 if p.len() >= 20 => {
            let header = usize::from(p[0] & 0xf) * 4;
            let src: [u8; 4] = p[12..16].try_into().ok()?;
            let dst: [u8; 4] = p[16..20].try_into().ok()?;
            let flags = u16::from_be_bytes([p[6], p[7]]);
            Some(IpView {
                src: IpAddr::from(src),
                dst: IpAddr::from(dst),
                protocol: p[9],
                df: flags & 0x4000 != 0,
                header,
                id: u16::from_be_bytes([p[4], p[5]]),
                fragment: flags & 0x3fff != 0,
            })
        }
        6 if p.len() >= 40 => {
            let src: [u8; 16] = p[8..24].try_into().ok()?;
            let dst: [u8; 16] = p[24..40].try_into().ok()?;
            Some(IpView {
                src: IpAddr::from(src),
                dst: IpAddr::from(dst),
                protocol: p[6],
                df: true,
                header: 40,
                id: 0,
                fragment: p[6] == 44,
            })
        }
        _ => None,
    }
}

/// An ICMP (or `ICMPv6`) message in the packets that carried it.
#[derive(Debug, Clone)]
pub struct IcmpMessage {
    /// The length of each packet, as they went.
    pub packets: Vec<usize>,
    /// Whether an IPv4 packet of it has Don't Fragment.
    pub dont_fragment: bool,
    /// The Identification: IPv4's, or an IPv6 fragment's.
    pub id: Option<u32>,
    /// The message.
    pub octets: Vec<u8>,
    /// Whether every octet went.
    pub whole: bool,
    /// Its first packet.
    pub first: Vec<u8>,
    held: usize,
    end: Option<usize>,
}

/// The ICMP messages from `src` to `dst` among `frames`, none of whose
/// packets goes twice.
pub fn icmp_messages<'a>(
    frames: impl Iterator<Item = &'a [u8]>,
    src: IpAddr,
    dst: IpAddr,
) -> Vec<IcmpMessage> {
    let mut out: Vec<IcmpMessage> = Vec::new();
    let v6 = src.is_ipv6();
    for frame in frames {
        let packet = ip_of(frame);
        let Some(v) = view(packet).filter(|v| (v.src, v.dst) == (src, dst)) else {
            continue;
        };
        let (protocol, front) = if v6 && v.fragment {
            (packet.get(v.header).copied(), v.header + 8)
        } else {
            (Some(v.protocol), v.header)
        };
        if protocol != Some(if v6 { 58 } else { 1 }) {
            continue;
        }
        let Some(Packet::Ip(ip)) = wire::parse(frame).map(|f| f.packet) else {
            continue;
        };
        let (at, more, id) = match ip.fragment {
            Some((at, more, id)) => (at as usize, more, Some(id)),
            None => (0, false, (!v6).then_some(u32::from(v.id))),
        };
        let Some(octets) = packet.get(front..ip.total_len) else {
            continue;
        };
        let k = out
            .iter()
            .position(|m| ip.fragment.is_some() && !m.whole && m.id == id)
            .unwrap_or_else(|| {
                out.push(IcmpMessage {
                    packets: Vec::new(),
                    dont_fragment: false,
                    id,
                    octets: Vec::new(),
                    whole: false,
                    first: packet.to_vec(),
                    held: 0,
                    end: None,
                });
                out.len() - 1
            });
        let m = &mut out[k];
        let end = at + octets.len();
        if m.octets.len() < end {
            m.octets.resize(end, 0);
        }
        m.octets[at..end].copy_from_slice(octets);
        m.packets.push(ip.total_len);
        m.dont_fragment |= v.df && !v6;
        m.held += octets.len();
        if !more {
            m.end = Some(end);
        }
        m.whole = m.end == Some(m.held);
    }
    out
}

/// Fragments the IPv4 packet `p` (DF clear) to fit `mtu`, as a router does
/// (RFC 791 section 3.2).
#[must_use]
pub fn refragment_v4(p: &[u8], mtu: usize) -> Vec<Vec<u8>> {
    let Some(v) = view(p) else {
        return Vec::new();
    };
    let (IpAddr::V4(s), IpAddr::V4(d)) = (v.src, v.dst) else {
        return Vec::new();
    };
    let flags = u16::from_be_bytes([p[6], p[7]]);
    let base = usize::from(flags & 0x1fff) * 8;
    let more_after = flags & 0x2000 != 0;
    let body = &p[v.header..];
    let room = ((mtu.saturating_sub(20)) / 8).max(1) * 8;
    let mut out = Vec::new();
    let mut at = 0;
    while at < body.len() {
        let end = (at + room).min(body.len());
        let more = end < body.len() || more_after;
        let field = (((base + at) / 8) as u16) & 0x1fff | if more { 0x2000 } else { 0 };
        let ip = Ip4 {
            id: v.id,
            df: false,
            ttl: p[8],
        };
        let mut packet = v4_header(s.octets(), d.octets(), v.protocol, end - at, ip, field);
        packet.extend_from_slice(&body[at..end]);
        out.push(packet);
        at = end;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_bad_checksum_is_never_the_zero_that_means_none() {
        // 1410000178001: the right checksum was 0x0101, and the bad one
        // written for it 0, which over IPv4 is valid (RFC 768).
        let (a, b) = (IpAddr::from([10, 0, 0, 2]), IpAddr::from([10, 0, 0, 1]));
        for x in 0..=u16::MAX {
            let field = |c| udp((a, 9), (b, 7), &x.to_be_bytes(), c)[6..8].to_vec();
            let bad = field(Checksum::Bad);
            assert_ne!(bad, [0, 0], "payload {x:#x}");
            assert_ne!(bad, field(Checksum::Right), "payload {x:#x}");
        }
    }
}
