//! Reading frames off the test link: Ethernet, ARP, IPv4, IPv6 (with its
//! fragment header), ICMP, UDP and TCP, with every checksum checked; and
//! writing them to pcap files.

use std::fmt::Write as _;
use std::io::{self, Write};
use std::net::IpAddr;

/// A TCP segment's options.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TcpOptions {
    /// Maximum segment size (RFC 9293 section 3.2).
    pub mss: Option<u16>,
    /// Window scale shift (RFC 7323 section 2).
    pub wscale: Option<u8>,
    /// SACK-permitted (RFC 2018).
    pub sack_permitted: bool,
    /// SACK blocks (RFC 2018).
    pub sack: Vec<(u32, u32)>,
    /// `TSval` and `TSecr` (RFC 7323 section 3).
    pub timestamps: Option<(u32, u32)>,
    /// Whether the options were well formed.
    pub well_formed: bool,
}

/// A TCP segment.
#[derive(Debug, Clone)]
pub struct Tcp {
    /// Source port.
    pub sport: u16,
    /// Destination port.
    pub dport: u16,
    /// Sequence number.
    pub seq: u32,
    /// Acknowledgment number.
    pub ack: u32,
    /// The flags octet (FIN 0x01, SYN 0x02, RST 0x04, PSH 0x08, ACK 0x10, URG 0x20).
    pub flags: u8,
    /// The window field, unscaled.
    pub window: u16,
    /// Options.
    pub options: TcpOptions,
    /// Octets of options (the header beyond its first 20).
    pub options_len: usize,
    /// Payload octets.
    pub payload: Vec<u8>,
    /// Whether the checksum was right.
    pub checksum_ok: bool,
}

/// TCP flag bits.
pub mod flag {
    /// FIN.
    pub const FIN: u8 = 0x01;
    /// SYN.
    pub const SYN: u8 = 0x02;
    /// RST.
    pub const RST: u8 = 0x04;
    /// PSH.
    pub const PSH: u8 = 0x08;
    /// ACK.
    pub const ACK: u8 = 0x10;
    /// URG (RFC 9293 3.1).
    pub const URG: u8 = 0x20;
    /// ECN-Echo (RFC 3168 section 6.1).
    pub const ECE: u8 = 0x40;
    /// Congestion Window Reduced (RFC 3168 section 6.1).
    pub const CWR: u8 = 0x80;
}

impl Tcp {
    /// The sequence space the segment takes (SYN and FIN count one each).
    #[must_use]
    pub fn len(&self) -> u32 {
        self.payload.len() as u32
            + u32::from(self.flags & flag::SYN != 0)
            + u32::from(self.flags & flag::FIN != 0)
    }

    /// Whether the segment takes no sequence space.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Whether `bit` is set.
    #[must_use]
    pub const fn has(&self, bit: u8) -> bool {
        self.flags & bit != 0
    }
}

/// What an IP packet carries.
#[derive(Debug, Clone)]
pub enum Transport {
    /// TCP.
    Tcp(Tcp),
    /// UDP: ports, payload, checksum right.
    Udp {
        /// Source port.
        sport: u16,
        /// Destination port.
        dport: u16,
        /// Payload.
        payload: Vec<u8>,
        /// Whether the checksum was right (a zero IPv4 checksum is right).
        checksum_ok: bool,
    },
    /// ICMP or `ICMPv6`.
    Icmp {
        /// Type.
        kind: u8,
        /// Code.
        code: u8,
        /// The message after the 4-octet header.
        body: Vec<u8>,
        /// Whether the checksum was right.
        checksum_ok: bool,
    },
    /// A non-first fragment, or a protocol not read here.
    Opaque(u8),
}

/// An IP packet.
#[derive(Debug, Clone)]
pub struct Ip {
    /// Source address.
    pub src: IpAddr,
    /// Destination address.
    pub dst: IpAddr,
    /// TTL or hop limit.
    pub ttl: u8,
    /// Fragment: offset in octets, more-fragments, identification.
    pub fragment: Option<(u32, bool, u32)>,
    /// IPv4: don't-fragment.
    pub dont_fragment: bool,
    /// IPv4: whether the header checksum and lengths were right.
    pub header_ok: bool,
    /// The packet's total length.
    pub total_len: usize,
    /// The octets after the headers: for a fragment, its piece of the
    /// fragmentable part.
    pub data_len: usize,
    /// What it carries.
    pub transport: Transport,
}

/// A frame's network packet.
#[derive(Debug, Clone)]
pub enum Packet {
    /// ARP: operation, sender and target protocol addresses.
    Arp {
        /// 1 request, 2 reply.
        op: u16,
        /// Sender address.
        sender: IpAddr,
        /// Target address.
        target: IpAddr,
    },
    /// IPv4 or IPv6.
    Ip(Ip),
    /// Anything else, by `EtherType`.
    Other(u16),
}

/// An Ethernet frame.
#[derive(Debug, Clone)]
pub struct Frame {
    /// Destination address.
    pub dst: [u8; 6],
    /// Source address.
    pub src: [u8; 6],
    /// The packet.
    pub packet: Packet,
    /// The frame's length in octets.
    pub len: usize,
}

const fn be16(b: &[u8], at: usize) -> u16 {
    u16::from_be_bytes([b[at], b[at + 1]])
}

const fn be32(b: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

/// The Internet checksum's ones'-complement sum of `data`, folded.
#[must_use]
pub fn sum(mut acc: u32, data: &[u8]) -> u32 {
    let (pairs, rest) = data.as_chunks::<2>();
    for pair in pairs {
        acc += u32::from(u16::from_be_bytes(*pair));
    }
    if let [last] = rest {
        acc += u32::from(*last) << 8;
    }
    while acc > 0xffff {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    acc
}

/// The pseudo-header sum of RFC 9293 section 3.1 (and RFC 8200 section 8.1).
#[must_use]
pub fn pseudo(src: IpAddr, dst: IpAddr, protocol: u8, len: usize) -> u32 {
    let mut acc = 0;
    match (src, dst) {
        (IpAddr::V4(s), IpAddr::V4(d)) => {
            acc = sum(acc, &s.octets());
            acc = sum(acc, &d.octets());
        }
        (IpAddr::V6(s), IpAddr::V6(d)) => {
            acc = sum(acc, &s.octets());
            acc = sum(acc, &d.octets());
        }
        _ => {}
    }
    acc += u32::from(protocol) + len as u32;
    sum(acc, &[])
}

fn tcp_options(raw: &[u8]) -> TcpOptions {
    let mut options = TcpOptions {
        well_formed: true,
        ..TcpOptions::default()
    };
    let mut at = 0;
    while at < raw.len() {
        match raw[at] {
            0 => break,
            1 => at += 1,
            kind => {
                let Some(&len) = raw.get(at + 1) else {
                    options.well_formed = false;
                    break;
                };
                let len = usize::from(len);
                if len < 2 || at + len > raw.len() {
                    options.well_formed = false;
                    break;
                }
                let body = &raw[at + 2..at + len];
                match (kind, body.len()) {
                    (2, 2) => options.mss = Some(be16(body, 0)),
                    (3, 1) => options.wscale = Some(body[0]),
                    (4, 0) => options.sack_permitted = true,
                    (5, n) if n % 8 == 0 => {
                        options.sack = body
                            .as_chunks::<8>()
                            .0
                            .iter()
                            .map(|b| (be32(b, 0), be32(b, 4)))
                            .collect();
                    }
                    (8, 8) => options.timestamps = Some((be32(body, 0), be32(body, 4))),
                    (2..=5 | 8, _) => options.well_formed = false,
                    _ => {}
                }
                at += len;
            }
        }
    }
    options
}

fn tcp(src: IpAddr, dst: IpAddr, b: &[u8]) -> Transport {
    if b.len() < 20 {
        return Transport::Opaque(6);
    }
    let offset = usize::from(b[12] >> 4) * 4;
    if offset < 20 || offset > b.len() {
        return Transport::Opaque(6);
    }
    Transport::Tcp(Tcp {
        sport: be16(b, 0),
        dport: be16(b, 2),
        seq: be32(b, 4),
        ack: be32(b, 8),
        flags: b[13],
        window: be16(b, 14),
        options: tcp_options(&b[20..offset]),
        options_len: offset - 20,
        payload: b[offset..].to_vec(),
        checksum_ok: sum(pseudo(src, dst, 6, b.len()), b) == 0xffff,
    })
}

fn transport(src: IpAddr, dst: IpAddr, protocol: u8, b: &[u8]) -> Transport {
    match protocol {
        6 => tcp(src, dst, b),
        17 if b.len() >= 8 => Transport::Udp {
            sport: be16(b, 0),
            dport: be16(b, 2),
            payload: b[8..].to_vec(),
            checksum_ok: (src.is_ipv4() && be16(b, 6) == 0)
                || sum(pseudo(src, dst, 17, b.len()), b) == 0xffff,
        },
        1 if b.len() >= 4 => Transport::Icmp {
            kind: b[0],
            code: b[1],
            body: b[4..].to_vec(),
            checksum_ok: sum(0, b) == 0xffff,
        },
        58 if b.len() >= 4 => Transport::Icmp {
            kind: b[0],
            code: b[1],
            body: b[4..].to_vec(),
            checksum_ok: sum(pseudo(src, dst, 58, b.len()), b) == 0xffff,
        },
        other => Transport::Opaque(other),
    }
}

fn ipv4(b: &[u8]) -> Option<Ip> {
    let ihl = usize::from(b.first()? & 0x0f) * 4;
    if b.len() < 20 || ihl < 20 || ihl > b.len() {
        return None;
    }
    let total = usize::from(be16(b, 2));
    let header_ok = sum(0, &b[..ihl]) == 0xffff && total >= ihl && total <= b.len();
    let end = total.clamp(ihl, b.len());
    let src = IpAddr::from([b[12], b[13], b[14], b[15]]);
    let dst = IpAddr::from([b[16], b[17], b[18], b[19]]);
    let flags = be16(b, 6);
    let offset = u32::from(flags & 0x1fff) * 8;
    let more = flags & 0x2000 != 0;
    let fragment = (offset != 0 || more).then_some((offset, more, u32::from(be16(b, 4))));
    let transport = if offset == 0 && !more {
        transport(src, dst, b[9], &b[ihl..end])
    } else {
        Transport::Opaque(b[9])
    };
    Some(Ip {
        src,
        dst,
        ttl: b[8],
        fragment,
        dont_fragment: flags & 0x4000 != 0,
        header_ok,
        total_len: total,
        data_len: end - ihl,
        transport,
    })
}

fn ipv6(b: &[u8]) -> Option<Ip> {
    if b.len() < 40 {
        return None;
    }
    let mut src = [0u8; 16];
    let mut dst = [0u8; 16];
    src.copy_from_slice(&b[8..24]);
    dst.copy_from_slice(&b[24..40]);
    let (src, dst) = (IpAddr::from(src), IpAddr::from(dst));
    let total = 40 + usize::from(be16(b, 4));
    let end = total.min(b.len());
    let (mut next, mut at, mut fragment) = (b[6], 40, None);
    // Hop-by-hop, routing and destination options, then a fragment header.
    while matches!(next, 0 | 43 | 60 | 44) && at + 8 <= end {
        if next == 44 {
            let word = be16(b, at + 2);
            fragment = Some((u32::from(word & 0xfff8), word & 1 != 0, be32(b, at + 4)));
            next = b[at];
            at += 8;
        } else {
            next = b[at];
            at += (usize::from(b[at + 1]) + 1) * 8;
        }
    }
    let first_whole = fragment.is_none_or(|(offset, more, _)| offset == 0 && !more);
    let transport = if first_whole && at <= end {
        transport(src, dst, next, &b[at..end])
    } else {
        Transport::Opaque(next)
    };
    Some(Ip {
        src,
        dst,
        ttl: b[7],
        fragment,
        dont_fragment: false,
        header_ok: total <= b.len(),
        total_len: total,
        data_len: end.saturating_sub(at),
        transport,
    })
}

/// Reads a frame; `None` when it is shorter than an Ethernet header.
#[must_use]
pub fn parse(b: &[u8]) -> Option<Frame> {
    if b.len() < 14 {
        return None;
    }
    let mut dst = [0u8; 6];
    let mut src = [0u8; 6];
    dst.copy_from_slice(&b[0..6]);
    src.copy_from_slice(&b[6..12]);
    let body = &b[14..];
    let packet = match be16(b, 12) {
        0x0806 if body.len() >= 28 => Packet::Arp {
            op: be16(body, 6),
            sender: IpAddr::from([body[14], body[15], body[16], body[17]]),
            target: IpAddr::from([body[24], body[25], body[26], body[27]]),
        },
        0x0800 => ipv4(body).map_or(Packet::Other(0x0800), Packet::Ip),
        0x86dd => ipv6(body).map_or(Packet::Other(0x86dd), Packet::Ip),
        other => Packet::Other(other),
    };
    Some(Frame {
        dst,
        src,
        packet,
        len: b.len(),
    })
}

fn tcp_summary(out: &mut String, t: &Tcp) {
    let names = [
        (flag::SYN, 'S'),
        (flag::FIN, 'F'),
        (flag::RST, 'R'),
        (flag::PSH, 'P'),
        (flag::ECE, 'E'),
        (flag::CWR, 'W'),
    ];
    let mut flags: String = names
        .iter()
        .filter(|(bit, _)| t.has(*bit))
        .map(|(_, c)| *c)
        .collect();
    if t.has(flag::ACK) {
        flags.push('.');
    }
    let _ = write!(
        out,
        " [{flags}] seq={} ack={} win={} len={}",
        t.seq,
        t.ack,
        t.window,
        t.payload.len()
    );
    let o = &t.options;
    if let Some(mss) = o.mss {
        let _ = write!(out, " mss={mss}");
    }
    if let Some(ws) = o.wscale {
        let _ = write!(out, " ws={ws}");
    }
    if o.sack_permitted {
        out.push_str(" sackOK");
    }
    if let Some((val, ecr)) = o.timestamps {
        let _ = write!(out, " ts={val}/{ecr}");
    }
    for (l, r) in &o.sack {
        let _ = write!(out, " sack={l}-{r}");
    }
    if !t.checksum_ok {
        out.push_str(" BAD-CHECKSUM");
    }
}

/// One line about a frame, as tcpdump prints one.
#[must_use]
pub fn summary(frame: &Frame) -> String {
    let mut out = String::new();
    match &frame.packet {
        Packet::Arp { op, sender, target } => {
            let what = if *op == 1 { "who-has" } else { "reply" };
            let _ = write!(out, "ARP {what} {target} tell/is {sender}");
        }
        Packet::Other(kind) => {
            let _ = write!(out, "ethertype {kind:#06x}");
        }
        Packet::Ip(ip) => {
            let _ = write!(out, "{} > {} ttl={}", ip.src, ip.dst, ip.ttl);
            if let Some((offset, more, id)) = ip.fragment {
                let _ = write!(out, " frag(id={id} off={offset} more={more})");
            }
            match &ip.transport {
                Transport::Tcp(t) => {
                    let _ = write!(out, " TCP {}>{}", t.sport, t.dport);
                    tcp_summary(&mut out, t);
                }
                Transport::Udp {
                    sport,
                    dport,
                    payload,
                    checksum_ok,
                } => {
                    let _ = write!(out, " UDP {sport}>{dport} len={}", payload.len());
                    if !checksum_ok {
                        out.push_str(" BAD-CHECKSUM");
                    }
                }
                Transport::Icmp {
                    kind,
                    code,
                    checksum_ok,
                    ..
                } => {
                    let _ = write!(out, " ICMP type={kind} code={code}");
                    if !checksum_ok {
                        out.push_str(" BAD-CHECKSUM");
                    }
                }
                Transport::Opaque(p) => {
                    let _ = write!(out, " proto={p}");
                }
            }
        }
    }
    out
}

/// A TCP segment to build.
#[derive(Debug, Clone, Default)]
pub struct Segment {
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
    /// Options, already encoded (padded to 4 octets here).
    pub options: Vec<u8>,
    /// Payload.
    pub payload: Vec<u8>,
    /// Spoil the checksum.
    pub bad_checksum: bool,
}

/// An Ethernet frame carrying `segment` in IPv4 from `src` to `dst`.
#[must_use]
pub fn build_tcp4(
    macs: ([u8; 6], [u8; 6]),
    src: [u8; 4],
    dst: [u8; 4],
    segment: &Segment,
) -> Vec<u8> {
    let mut options = segment.options.clone();
    while !options.len().is_multiple_of(4) {
        options.push(1);
    }
    let tcp_len = 20 + options.len() + segment.payload.len();
    let mut tcp = Vec::with_capacity(tcp_len);
    tcp.extend_from_slice(&segment.sport.to_be_bytes());
    tcp.extend_from_slice(&segment.dport.to_be_bytes());
    tcp.extend_from_slice(&segment.seq.to_be_bytes());
    tcp.extend_from_slice(&segment.ack.to_be_bytes());
    tcp.push((((20 + options.len()) / 4) as u8) << 4);
    tcp.push(segment.flags);
    tcp.extend_from_slice(&segment.window.to_be_bytes());
    tcp.extend_from_slice(&[0, 0, 0, 0]);
    tcp.extend_from_slice(&options);
    tcp.extend_from_slice(&segment.payload);
    let check = !(sum(
        pseudo(IpAddr::from(src), IpAddr::from(dst), 6, tcp_len),
        &tcp,
    ) as u16)
        ^ u16::from(segment.bad_checksum);
    tcp[16..18].copy_from_slice(&check.to_be_bytes());
    let mut ip = vec![0x45, 0];
    ip.extend_from_slice(&((20 + tcp_len) as u16).to_be_bytes());
    ip.extend_from_slice(&[0x12, 0x34, 0x40, 0, 64, 6, 0, 0]);
    ip.extend_from_slice(&src);
    ip.extend_from_slice(&dst);
    let check = !(sum(0, &ip) as u16);
    ip[10..12].copy_from_slice(&check.to_be_bytes());
    let mut frame = Vec::with_capacity(14 + ip.len() + tcp_len);
    frame.extend_from_slice(&macs.1);
    frame.extend_from_slice(&macs.0);
    frame.extend_from_slice(&[0x08, 0x00]);
    frame.extend_from_slice(&ip);
    frame.extend_from_slice(&tcp);
    frame
}

/// The ECN field of an Ethernet frame's IP header (RFC 3168 section 5).
#[must_use]
pub const fn ecn(frame: &[u8]) -> u8 {
    if frame[14] >> 4 == 4 {
        frame[15] & 3
    } else {
        (frame[15] >> 4) & 3
    }
}

/// Marks an Ethernet frame with an IP packet Congestion Experienced: the
/// ECN field of the IP header is set to 11 (RFC 3168 section 5), and IPv4's
/// header checksum written again.
pub fn mark_ce(frame: &mut [u8]) {
    if frame[14] >> 4 == 6 {
        frame[15] |= 0x30;
        return;
    }
    let ip = &mut frame[14..34];
    ip[1] |= 0b11;
    ip[10..12].copy_from_slice(&[0, 0]);
    let check = !(sum(0, ip) as u16);
    ip[10..12].copy_from_slice(&check.to_be_bytes());
}

/// An ARP reply from (`mac`, `ip`) to (`to_mac`, `to_ip`).
#[must_use]
pub fn build_arp_reply(mac: [u8; 6], ip: [u8; 4], to_mac: [u8; 6], to_ip: [u8; 4]) -> Vec<u8> {
    let mut frame = Vec::with_capacity(60);
    frame.extend_from_slice(&to_mac);
    frame.extend_from_slice(&mac);
    frame.extend_from_slice(&[0x08, 0x06, 0, 1, 0x08, 0, 6, 4, 0, 2]);
    frame.extend_from_slice(&mac);
    frame.extend_from_slice(&ip);
    frame.extend_from_slice(&to_mac);
    frame.extend_from_slice(&to_ip);
    frame.resize(60, 0);
    frame
}

/// A pcap file being written (link type Ethernet).
pub struct Pcap<W: Write> {
    out: W,
}

impl<W: Write> Pcap<W> {
    /// Writes the file header.
    ///
    /// # Errors
    ///
    /// The writer's.
    pub fn new(mut out: W) -> io::Result<Self> {
        let mut header = Vec::with_capacity(24);
        header.extend_from_slice(&0xa1b2_c3d4u32.to_le_bytes());
        header.extend_from_slice(&2u16.to_le_bytes());
        header.extend_from_slice(&4u16.to_le_bytes());
        header.extend_from_slice(&[0; 8]);
        header.extend_from_slice(&65535u32.to_le_bytes());
        header.extend_from_slice(&1u32.to_le_bytes());
        out.write_all(&header)?;
        Ok(Self { out })
    }

    /// Writes one frame seen at `time_us`.
    ///
    /// # Errors
    ///
    /// The writer's.
    pub fn frame(&mut self, time_us: i64, frame: &[u8]) -> io::Result<()> {
        let mut record = Vec::with_capacity(16 + frame.len());
        record.extend_from_slice(&((time_us / 1_000_000) as u32).to_le_bytes());
        record.extend_from_slice(&((time_us % 1_000_000) as u32).to_le_bytes());
        record.extend_from_slice(&(frame.len() as u32).to_le_bytes());
        record.extend_from_slice(&(frame.len() as u32).to_le_bytes());
        record.extend_from_slice(frame);
        self.out.write_all(&record)
    }
}
