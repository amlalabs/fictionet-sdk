#![no_std]
//! The host's ICMP part: a machine of its own above IP, on the protocol
//! number of its family (1 for ICMP, 58 for `ICMPv6`), as a demux route.
//!
//! It answers Echo (RFC 792; RFC 1122 3.2.2.6; RFC 4443 4.1, 4.2) and, for
//! IPv4, Timestamp (RFC 792; RFC 1122 3.2.2.8), sending the reply through IP
//! as a SEND. It hands the user what the user's own Echo and Timestamp
//! requests brought back: replies, and the errors IP passes up about ICMP
//! messages ([`Heard`]). The user sends Echo Requests through it
//! ([`Ask::Echo`]). Errors about other protocols go from IP to their
//! transports, not here.
//!
//! A reply is written in place: the request's packet becomes the reply's,
//! its type and checksum changed, and nothing is copied. An `ICMPv6` Echo
//! Request to a multicast or anycast address is answered from a unicast
//! address of the host (RFC 4443 4.2), which the part asks IP for
//! (`GET_SRCADDR`, RFC 1122 3.4); while one such request waits for the
//! answer, another is not answered (RFC 4443 4.2: such a reply "SHOULD" be
//! sent, and RFC 4443 2.4(f) lets a node limit what it sends).
//!
//! The part holds at most one item each way. Like every machine above IP
//! it always takes what IP gives it (the plan's demux rule), and drops what
//! it has no room to keep: a request it cannot answer now goes unanswered,
//! as RFC 4443 2.4(f) and RFC 1122 3.2.2 let a host limit what ICMP sends,
//! and a reply the user has not taken the last one of is dropped as a lost
//! reply would be. From the user it takes a request only while it holds
//! none.

// The shapes these lints ask for translate to axioms or copied code in
// Aeneas (CONTRIBUTING.md, "Lints").
#![allow(clippy::question_mark, clippy::manual_map)]

mod options;

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_core::net::Address;
use fictionet_core::pool::Packet;
use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up, Wake};
use fictionet_interface_datagrams::{
    Control, IpSend, Options4, Passed, Query, Reply, Request, Up as FromIp,
};

use crate::options::{be32, byte_at, echo_options4, stamp};

/// What IP hands the part: only its own family's ICMP messages, and the
/// answers and results of what it asked, reach it through a demux.
pub type Above<B> = FromIp<B, Span, Passed<Span>>;

/// What the part asks of IP.
pub type Below<B> = Request<B, Span, Passed<Span>>;

/// How many addresses of one kind the configuration lists.
pub const ADDRESSES: usize = 8;

/// The host's facts the part needs.
///
/// Its IPv4 broadcast addresses, to which
/// it sends no reply (RFC 1122 3.2.1.3: a broadcast address "MUST NOT be
/// used as a source address", so no request comes from one), and its IPv6
/// anycast addresses, a request to which is answered from a unicast address
/// (RFC 4443 4.2). The first `len` of each are listed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// The directed and subnet broadcast addresses of the connected networks.
    pub broadcast4: [u32; ADDRESSES],
    /// How many there are.
    pub broadcast4_len: usize,
    /// The host's IPv6 anycast addresses.
    pub anycast6: [u128; ADDRESSES],
    /// How many there are.
    pub anycast6_len: usize,
}

impl Config {
    /// No broadcast or anycast addresses.
    pub const NONE: Self = Self {
        broadcast4: [0; ADDRESSES],
        broadcast4_len: 0,
        anycast6: [0; ADDRESSES],
        anycast6_len: 0,
    };

    const fn broadcast4(&self, a: u32) -> bool {
        let mut i = 0;
        while (i < self.broadcast4_len) & (i < ADDRESSES) {
            if self.broadcast4[i] == a {
                return true;
            }
            i += 1;
        }
        false
    }

    const fn anycast6(&self, a: u128) -> bool {
        let mut i = 0;
        while (i < self.anycast6_len) & (i < ADDRESSES) {
            if self.anycast6[i] == a {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// What the part hands the user: an Echo Reply (type 0 or 129), a Timestamp
/// Reply (type 14), or an ICMP error about an ICMP message the host sent, in
/// the packet it came in, with its IP envelope.
#[derive(Debug)]
pub struct Heard<B> {
    /// The packet the ranges lie in.
    pub packet: B,
    /// The message and its envelope.
    pub control: Control<Span>,
}

/// What the user asks of the part.
#[derive(Debug)]
pub enum Ask<B> {
    /// Send an Echo Request (RFC 792; RFC 4443 4.1) from `source` to
    /// `destination` with this identifier and sequence number. The packet's
    /// first eight octets are left for the ICMP header; the rest is the data.
    Echo {
        /// The request's source.
        source: Address,
        /// The request's destination.
        destination: Address,
        /// Identifier.
        identifier: u16,
        /// Sequence Number.
        sequence: u16,
        /// Eight octets for the header, then the data.
        packet: B,
    },
}

/// The ICMP part of one family.
#[derive(Debug)]
pub struct Icmp<B> {
    config: Config,
    now: u64,
    /// The request for IP, if one waits.
    down: Option<Below<B>>,
    /// The item for the user, if one waits.
    up: Option<Heard<B>>,
    /// An `ICMPv6` Echo Request to a multicast or anycast address, waiting for
    /// a unicast source.
    pending: Option<Heard<B>>,
}

/// Whether `a` may be the destination of a reply: an IPv4 address that
/// names one host (RFC 1122 3.2.1.3: not {0, ..}, limited broadcast,
/// multicast, loopback or Class E).
const fn single_host4(a: u32) -> bool {
    (a >> 24 != 0) & (a != u32::MAX) & (a >> 28 != 14) & (a >> 28 != 15) & (a >> 24 != 127)
}

/// The Internet checksum of the ICMP message `m`, behind the IPv6
/// pseudo-header from `source` to `destination` when given (RFC 4443 2.3),
/// written into octets 2 and 3.
fn sign(m: &mut [u8], pseudo: Option<(u128, u128)>) {
    if m.len() < 8 {
        return;
    }
    m[2] = 0;
    m[3] = 0;
    let mut sum = Internet::new();
    if let Some((s, d)) = pseudo {
        let mut head = [0u8; 40];
        let mut i = 0;
        while i < 16 {
            head[i] = (s >> (120 - 8 * i)) as u8;
            head[16 + i] = (d >> (120 - 8 * i)) as u8;
            i += 1;
        }
        let length = m.len() as u32;
        head[32] = (length >> 24) as u8;
        head[33] = (length >> 16) as u8;
        head[34] = (length >> 8) as u8;
        head[35] = length as u8;
        head[39] = 58;
        sum.run(&head);
    }
    sum.run(m);
    let value = sum.value();
    m[2] = (value >> 8) as u8;
    m[3] = value as u8;
}

/// Writes `value` big-endian at `at` of `m`.
const fn put32(m: &mut [u8], at: usize, value: u32) {
    if at + 4 <= m.len() {
        m[at] = (value >> 24) as u8;
        m[at + 1] = (value >> 16) as u8;
        m[at + 2] = (value >> 8) as u8;
        m[at + 3] = value as u8;
    }
}

impl<B: Packet> Icmp<B> {
    /// A part with nothing waiting, at time `now`.
    #[must_use]
    pub const fn new(config: Config, now: u64) -> Self {
        Self {
            config,
            now,
            down: None,
            up: None,
            pending: None,
        }
    }

    /// Whether the part takes an input now.
    #[must_use]
    pub const fn ready(&self) -> bool {
        self.down.is_none() & self.up.is_none()
    }

    /// The SEND of a reply: from `source` to `destination`, the message the
    /// packet narrowed to it, with IPv4 options `options`. The receiver sent
    /// the request at this size, so the reply may be as large (RFC 1122
    /// 3.2.2.6: "the data received in the ICMP Echo Request MUST be entirely
    /// included in the resulting Echo Reply").
    fn reply(
        &mut self,
        source: Address,
        destination: Address,
        protocol: u8,
        options: Options4,
        message: B,
    ) {
        self.down = Some(Request::Send(IpSend {
            source,
            destination,
            protocol,
            tos: 0,
            hop_limit: None,
            dont_fragment: false,
            options,
            payload: message,
            receiver_limit: Some(65535),
            initializing: false,
        }));
    }

    /// One item from IP.
    fn take(&mut self, item: Above<B>) {
        if !self.ready() {
            return;
        }
        #[allow(
            clippy::match_same_arms,
            reason = "One arm per variant: an or-pattern binds in several variants at once."
        )]
        match item {
            FromIp::Icmp { packet, control } => self.message(packet, control),
            FromIp::Answer {
                reply: Reply::SrcAddr { local_address },
                ..
            } => self.sourced(local_address),
            FromIp::Answer { .. } => {}
            FromIp::Datagram(_) => {}
            FromIp::Error { .. } => {}
            FromIp::Sent { .. } => {}
            FromIp::Refused { .. } => {}
            FromIp::PathMtu { .. } => {}
            FromIp::ProbeDue { .. } => {}
            FromIp::RefusedSetting { .. } => {}
        }
    }

    /// A message IP read and passed on.
    fn message(&mut self, packet: B, control: Control<Span>) {
        let all = packet.as_ref();
        let kind = byte_at(all, control.bytes.start);
        match (control.source, control.destination) {
            (Address::V4(sender), Address::V4(_)) => match kind {
                8 => self.echo4(packet, control, sender, 0),
                13 => self.echo4(packet, control, sender, 14),
                _ => self.up = Some(Heard { packet, control }),
            },
            (Address::V6(sender), Address::V6(to)) => match kind {
                128 => self.echo6(packet, control, sender, to),
                // Multicast Listener Discovery is not this part's.
                130 | 131 | 132 | 143 => {}
                _ => self.up = Some(Heard { packet, control }),
            },
            _ => {}
        }
    }

    /// An Echo Request (`kind` 0 for the reply) or a Timestamp request
    /// (`kind` 14) from `sender`: the reply goes back from the address the
    /// request went to, its options reflected (RFC 1122 3.2.2.6, 3.2.2.8),
    /// for a Timestamp with the receive and transmit timestamps now (RFC
    /// 792).
    fn echo4(&mut self, packet: B, control: Control<Span>, sender: u32, kind: u8) {
        if !single_host4(sender) | self.config.broadcast4(sender) {
            return;
        }
        let Some(Address::V4(me)) = control.spec_dest else {
            return;
        };
        let all = packet.as_ref();
        let header_end = control.header.end;
        if (control.header.start > header_end) | (header_end > all.len()) {
            return;
        }
        let (options, destination) =
            echo_options4(&all[control.header.start..header_end], sender, me, self.now);
        let Some(mut message) = packet.part(control.bytes.start, control.bytes.end) else {
            return;
        };
        let m: &mut [u8] = message.as_mut();
        if m.len() < 8 {
            return;
        }
        m[0] = kind;
        m[1] = 0;
        if kind == 14 {
            if m.len() < 20 {
                return;
            }
            let now = stamp(self.now);
            put32(m, 12, now);
            put32(m, 16, now);
        }
        sign(m, None);
        self.reply(
            Address::V4(me),
            Address::V4(destination),
            1,
            options,
            message,
        );
    }

    /// An `ICMPv6` Echo Request from `sender` to `to` (RFC 4443 4.2): none to
    /// an unspecified or loopback sender; from `to` when it is unicast, else
    /// from the unicast source IP gives.
    fn echo6(&mut self, packet: B, control: Control<Span>, sender: u128, to: u128) {
        if (sender == 0) | (sender == 1) {
            return;
        }
        let group = (to >> 120 == 0xff) | self.config.anycast6(to);
        if !group {
            self.answer6(packet, control, sender, to);
            return;
        }
        if self.pending.is_some() {
            return;
        }
        self.pending = Some(Heard { packet, control });
        self.down = Some(Request::Query(Query::SrcAddr {
            remote: Address::V6(sender),
            tos: 0,
        }));
    }

    /// IP's answer to the part's `GET_SRCADDR`: the waiting request is
    /// answered from it, or not answered when IP has none.
    fn sourced(&mut self, local: Option<Address>) {
        let Some(Heard { packet, control }) = self.pending.take() else {
            return;
        };
        let Address::V6(sender) = control.source else {
            return;
        };
        if let Some(Address::V6(source)) = local {
            self.answer6(packet, control, sender, source);
        }
    }

    /// The Echo Reply to `sender` from `source`, written in the request's
    /// packet.
    fn answer6(&mut self, packet: B, control: Control<Span>, sender: u128, source: u128) {
        let Some(mut message) = packet.part(control.bytes.start, control.bytes.end) else {
            return;
        };
        let m: &mut [u8] = message.as_mut();
        if m.len() < 8 {
            return;
        }
        m[0] = 129;
        m[1] = 0;
        sign(m, Some((source, sender)));
        self.reply(
            Address::V6(source),
            Address::V6(sender),
            58,
            Options4::NONE,
            message,
        );
    }

    /// The user's request.
    fn ask(&mut self, ask: Ask<B>) {
        match ask {
            Ask::Echo {
                source,
                destination,
                identifier,
                sequence,
                packet,
            } => {
                let mut packet = packet;
                let m: &mut [u8] = packet.as_mut();
                if m.len() < 8 {
                    return;
                }
                let (kind, protocol, pseudo) = match (source, destination) {
                    (Address::V4(_), Address::V4(_)) => (8, 1, None),
                    (Address::V6(s), Address::V6(d)) => (128, 58, Some((s, d))),
                    _ => return,
                };
                m[0] = kind;
                m[1] = 0;
                put32(m, 4, (u32::from(identifier) << 16) | u32::from(sequence));
                sign(m, pseudo);
                self.down = Some(Request::Send(IpSend {
                    source,
                    destination,
                    protocol,
                    tos: 0,
                    hop_limit: None,
                    dont_fragment: false,
                    options: Options4::NONE,
                    payload: packet,
                    receiver_limit: None,
                    initializing: false,
                }));
            }
        }
    }

    /// The identifier and sequence number of the Echo message `m`.
    #[must_use]
    pub fn echo_numbers(m: &[u8]) -> (u16, u16) {
        let word = be32(m, 4);
        ((word >> 16) as u16, word as u16)
    }
}

/// From IP, below.
impl<B: Packet> SM<Up<Above<B>>> for Icmp<B> {
    fn step<I: Source<Up<Above<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        if now.0 > self.now {
            self.now = now.0;
        }
        while let Some(Up(item)) = inputs.next() {
            self.take(item);
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

/// From the user, above.
impl<B: Packet> SM<Down<Ask<B>>> for Icmp<B> {
    fn step<I: Source<Down<Ask<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        if now.0 > self.now {
            self.now = now.0;
        }
        while self.ready() {
            match inputs.next() {
                Some(Down(ask)) => {
                    self.ask(ask);
                    did = true;
                }
                None => break,
            }
        }
        if did { Some(now) } else { None }
    }
}

impl<B> Source<Down<Below<B>>> for Icmp<B> {
    fn next(&mut self) -> Option<Down<Below<B>>> {
        match self.down.take() {
            Some(item) => Some(Down(item)),
            None => None,
        }
    }
}

impl<B> Source<Up<Heard<B>>> for Icmp<B> {
    fn next(&mut self) -> Option<Up<Heard<B>>> {
        match self.up.take() {
            Some(item) => Some(Up(item)),
            None => None,
        }
    }
}

impl<B> Holds<Down<Below<B>>> for Icmp<B> {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

impl<B> Holds<Up<Heard<B>>> for Icmp<B> {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

/// Always room: what cannot be kept is dropped.
impl<B: Packet> Room<Up<Above<B>>> for Icmp<B> {
    fn room(&self) -> bool {
        true
    }
}

impl<B: Packet> Room<Down<Ask<B>>> for Icmp<B> {
    fn room(&self) -> bool {
        self.ready()
    }
}

/// The part has no timers: it works only on inputs.
impl<B> Wake for Icmp<B> {
    fn wake(&self) -> Option<Time> {
        None
    }
}
