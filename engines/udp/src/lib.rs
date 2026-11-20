#![no_std]
#![forbid(unsafe_code)]
// Aeneas emits axioms for integer TryFrom. The checksum deliberately
// extracts 16-bit words, and the send path bounds the header length.
#![allow(clippy::cast_possible_truncation)]
// Aeneas leaves Option::map_or and Option::map_or_else opaque.
#![allow(clippy::option_if_let_else)]
// Aeneas leaves Option's Try and residual conversions opaque.
#![allow(clippy::question_mark)]
//! UDP between one IP layer and the applications of one host (RFC 768,
//! RFC 8200 section 8.1, RFC 1122 section 4.1), written from
//! `engines/udp/verification/UdpEngineSpec.lean`. No I/O: inputs from IP and
//! commands from applications are pulled; what goes to IP, answers to
//! commands and deliveries to bound endpoints are given when asked.
//!
//! State is fixed by the types: at most `N` bound endpoints, each holding
//! at most `M` unread deliveries. Bytes stay in the caller's buffers `B`;
//! a delivery names its data by a span.

#[cfg(test)]
extern crate std;

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::{Bytewise, Span};
pub use fictionet_core::endpoints::{Advice, BindError, Binding, Ip};
use fictionet_core::endpoints::{Endpoints, PortRange, port_hash};
pub use fictionet_core::net::Address;
use fictionet_core::{ChaCha20, Queue, Stream};
use fictionet_proto_udp::udp::{self, HEADER_LEN};

mod layer;

pub use layer::HostUp;

/// Whether `a` and `b` are both IPv4 or both IPv6.
const fn same_family(a: &Address, b: &Address) -> bool {
    a.is_v4() == b.is_v4()
}

/// A UDP datagram passed up by IP.
///
/// See RFC 768 IP Interface and RFC 1122 sections 4.1.3.2 and 4.1.3.5
/// for the fields IP passes to UDP.
pub struct Datagram<B> {
    /// Source address from the IP header.
    pub source: Address,
    /// Destination address from the IP header.
    pub destination: Address,
    /// Local address IP selected for delivery.
    pub specific_destination: Address,
    /// Received UDP header and payload.
    pub bytes: B,
    /// IP options received with the datagram.
    pub options: B,
    /// Type of service received from IP.
    pub tos: u8,
    /// Whether IP permits an ICMP error response.
    pub reply_allowed: bool,
    /// Whether IP classified the destination as a directed broadcast.
    pub directed_broadcast: bool,
}

/// An ICMP error IP received about a datagram this host sent, as RFC 1122
/// 3.4 `RECV_ICMP` passes it up (RFC 1122 4.1.3.3).
pub struct IcmpError<B> {
    /// IP address of the host that sent the ICMP message.
    pub sender: Address,
    /// Destination address of the ICMP message.
    pub destination: Address,
    /// IP options accompanying the ICMP message.
    pub options: B,
    /// ICMP message type.
    pub kind: u8,
    /// ICMP message code.
    pub code: u8,
    /// Four type-specific bytes following the ICMP checksum.
    pub rest: [u8; 4],
    /// Quoted original IP header.
    pub original_header: B,
    /// Local source address of the quoted datagram.
    pub local_address: Address,
    /// Remote destination of the quoted datagram.
    pub remote: Address,
    /// The quoted octets of the original UDP datagram, from its header on.
    pub quoted: B,
}

impl<B> IcmpError<B> {
    /// `ICMPv4` Source Quench, type 4 (RFC 792). `ICMPv6` has none; its type 4
    /// is Parameter Problem (RFC 4443).
    const fn is_source_quench(&self) -> bool {
        self.sender.is_v4() && self.kind == 4
    }
}

/// Datagrams and error notifications delivered by IP.
pub enum IpInput<B> {
    /// A UDP datagram received by IP.
    Datagram(Datagram<B>),
    /// An ICMP error quoting a sent UDP datagram.
    Icmp(IcmpError<B>),
}

/// A send (RFC 768 User Interface, RFC 1122 3.4 SEND and 4.1.4). It carries
/// no IP Identification: "Passing an Id parameter is optional" (RFC 1122
/// 3.4), and IP chooses it.
pub struct Send<B> {
    /// The local endpoint on whose behalf to send.
    pub binding: Binding,
    /// Requested source address, if specified.
    pub source: Option<Address>,
    /// Remote IP address.
    pub destination: Address,
    /// Remote UDP port.
    pub destination_port: u16,
    /// UDP payload buffer.
    pub payload: B,
    /// Options passed to IP for this datagram.
    pub options: B,
    /// Requested time to live or hop limit, if specified.
    pub ttl: Option<u8>,
    /// Requested type of service, if specified.
    pub tos: Option<u8>,
    /// Whether IP should prohibit fragmentation.
    pub dont_fragment: bool,
    /// Whether to compute the UDP checksum.
    pub checksum: bool,
}

/// One application request to the UDP engine.
pub enum Command<B> {
    /// Port 0 asks for an ephemeral port.
    Bind {
        /// Local address, or a wildcard for all local addresses.
        address: Option<Address>,
        /// Requested port, or zero for an ephemeral port.
        port: u16,
    },
    /// Close this endpoint and discard any unread deliveries.
    Unbind(Binding),
    /// Send a datagram from a bound endpoint.
    Send(Send<B>),
    /// `GET_SRCADDR(remote`, TOS).
    SourceAddress {
        /// Remote destination for the selection.
        remote: Address,
        /// Requested type of service.
        tos: u8,
    },
    /// `GET_MAXSIZES(local`, remote, TOS).
    MaxSizes {
        /// Local address of the path.
        local_address: Address,
        /// Remote address of the path.
        remote: Address,
        /// Requested type of service.
        tos: u8,
    },
    /// Pass a delivery problem indication to IP.
    Advise(Advice),
}

/// Why an application datagram could not be sent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendError {
    /// The named endpoint has no binding.
    NotBound,
    /// The requested source differs from the bound address.
    SourceMismatch,
    /// The datagram and options exceed the applicable length limit.
    TooLong,
    /// An IPv6 datagram requires a checksum.
    ChecksumRequired,
    /// The source and destination belong to different IP families.
    FamilyMismatch,
    /// The requested source is absent from this host.
    SourceNotLocal,
    /// IP could not select a local source.
    NoSourceAddress,
}

/// The result of an application command.
#[derive(Clone, Copy, Debug)]
pub enum Answer {
    /// Result of a bind request.
    Bound {
        /// Requested local address.
        address: Option<Address>,
        /// Requested port.
        port: u16,
        /// Established binding or the bind error.
        result: Result<Binding, BindError>,
    },
    /// A queued send's chosen source address or the failure.
    Sent(Result<Address, SendError>),
    /// Result of a source address request.
    Source {
        /// Requested remote destination.
        remote: Address,
        /// Requested type of service.
        tos: u8,
        /// Selected local address, if IP found one.
        result: Option<Address>,
    },
    /// Payload limits reported for an IP path.
    MaxSizes {
        /// Local address of the path.
        local_address: Address,
        /// Remote address of the path.
        remote: Address,
        /// Requested type of service.
        tos: u8,
        /// Maximum UDP payload length in bytes for reception.
        receive: usize,
        /// Maximum UDP payload length in bytes for transmission.
        send: usize,
    },
    /// The delivery problem indication queued for IP.
    Advised(Advice),
}

/// A datagram for an application: `data` is the span of its data in
/// `bytes`, the datagram as IP gave it.
pub struct Received<B> {
    /// Remote source address from the IP header.
    pub source: Address,
    /// Source port from the UDP header.
    pub source_port: u16,
    /// Destination address from the IP header.
    pub destination: Address,
    /// Local address selected by IP for delivery.
    pub specific_destination: Address,
    /// Destination port from the UDP header.
    pub destination_port: u16,
    /// Received UDP header and payload.
    pub bytes: B,
    /// Payload span in the received datagram.
    pub data: Span,
    /// IP options received with the datagram.
    pub options: B,
    /// Type of service received from IP.
    pub tos: u8,
    /// Whether a UDP checksum was present and verified.
    pub checksummed: bool,
}

/// An ICMP error with the ports read from the quoted UDP header.
pub struct IcmpReport<B> {
    /// ICMP error supplied by IP.
    pub error: IcmpError<B>,
    /// Original UDP source port.
    pub local_port: u16,
    /// Original UDP destination port.
    pub remote_port: u16,
}

/// One datagram or ICMP error queued for a bound endpoint.
#[repr(C, u128)]
pub enum Delivery<B> {
    /// A validated UDP datagram.
    Datagram(Received<B>),
    /// An ICMP error for a datagram sent from this endpoint.
    IcmpError(IcmpReport<B>),
}

/// One datagram for IP: its addresses, the UDP header and the data, and
/// what RFC 1122 4.1.4 passes to IP as given.
pub struct Outgoing<B> {
    /// Local source address selected for the datagram.
    pub source: Address,
    /// Remote IP address.
    pub destination: Address,
    /// Encoded UDP header ready for IP transmission.
    pub header: [u8; HEADER_LEN],
    /// UDP payload buffer.
    pub payload: B,
    /// Options passed to IP for this datagram.
    pub options: B,
    /// Requested time to live or hop limit, if specified.
    pub ttl: Option<u8>,
    /// Requested type of service, if specified.
    pub tos: Option<u8>,
    /// Whether IP should prohibit fragmentation.
    pub dont_fragment: bool,
}

enum Request<B> {
    Send(Outgoing<B>),
    Advise(Advice),
}

/// What the engine tells IP about the datagram it took last: exactly one
/// per datagram.
enum Verdict<B> {
    PortUnreachable(Datagram<B>),
    Release,
}

/// A request the UDP engine passes down to IP.
pub enum IpOutput<B> {
    /// Send this UDP datagram.
    Send(Outgoing<B>),
    /// Update IP with this delivery problem indication.
    Advise(Advice),
    /// RFC 1122 4.1.3.1: ask IP to send ICMP Port Unreachable for this
    /// datagram, the one the engine took last.
    PortUnreachable(Datagram<B>),
    /// The engine is done with the datagram it took last and asks nothing
    /// more of IP about it.
    Release,
}

/// Reason the engine discarded a datagram, ICMP error, or report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    /// The datagram's addresses belong to different IP families.
    FamilyMismatch,
    /// The source address names a multicast or broadcast group.
    InvalidSource,
    /// The datagram is shorter than the UDP header.
    Short,
    /// The UDP length is invalid or exceeds the received bytes.
    BadLength,
    /// An IPv6 datagram omitted its required checksum.
    Ipv6ZeroChecksum,
    /// An IPv4 datagram omitted a checksum required by configuration.
    NoChecksum,
    /// The checksum did not match the datagram.
    BadChecksum,
    /// A binding has no capacity for this delivery.
    Full,
    /// No endpoint accepted the datagram and the engine did not request a report.
    NoPort,
    /// The ICMP quote does not include both UDP ports.
    IcmpShort,
    /// No endpoint matches the quoted UDP source.
    IcmpNoPort,
    /// RFC 6633 5: "UDP endpoints MUST silently discard received ICMP
    /// Source Quench messages".
    SourceQuench,
    /// A send waiting for IP whose source address the host gave up before
    /// IP took it (RFC 2131 4.4.5: on lease expiry the client "MUST
    /// immediately discontinue use of the previous IP address").
    SourceWithdrawn,
}

/// The engine's settings: the RFCs leave each of these open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Octets of unread datagrams a binding holds, headers included.
    pub receive_buffer: usize,
    /// Unread ICMP error reports a binding holds, apart from its
    /// datagrams, so a full data queue never blocks a report. While any
    /// binding holds this many, the engine takes no input from IP, so no
    /// report is discarded for want of room (RFC 1122 4.1.3.3). At least
    /// one.
    pub report_capacity: usize,
    /// Where port 0 binds pick from, inside 1024..65535 (RFC 6056 3.2).
    pub ephemeral_low: u16,
    /// Last ephemeral port, inclusive.
    pub ephemeral_high: u16,
    /// Ask IP for Port Unreachable (RFC 1122 4.1.3.1, a SHOULD).
    pub report_unreachable: bool,
    /// Discard IPv4 datagrams without a checksum (RFC 1122 4.1.3.4, a MAY).
    pub require_checksum: bool,
}

/// What a queued delivery takes of its row: a datagram its octets with the
/// header, against the receive buffer; an ICMP error report one report.
#[derive(Clone, Copy)]
enum Charge {
    Octets(usize),
    Report,
}

/// What `d` takes of its row.
const fn charge<B>(d: &Delivery<B>) -> Charge {
    match d {
        Delivery::Datagram(r) => Charge::Octets(r.data.end - r.data.start + HEADER_LEN),
        Delivery::IcmpError(_) => Charge::Report,
    }
}

/// What one binding's row counts: the octets its unread datagrams take and
/// how many ICMP error reports wait. The deliveries themselves stay in the
/// row's queue, outside the table, so binding and unbinding move no queue.
#[derive(Clone, Copy)]
struct Counts {
    used: usize,
    reports: usize,
}

/// The UDP engine: `N` binding rows, each with room for `M` deliveries.
pub struct Udp<P, B, const N: usize, const M: usize> {
    ip: P,
    config: Config,
    bindings: Endpoints<Counts, N>,
    /// The secret key of RFC 6056 section 3.3.3's `F()`, drawn once.
    port_key: [u8; 32],
    /// RFC 6056 section 3.3.3's `next_ephemeral`, from a random start; each
    /// port-0 bind moves it on.
    next_ephemeral: u32,
    /// Row `i`'s unread deliveries, oldest first. A vacant row's queue is
    /// empty.
    inboxes: [Queue<Delivery<B>, M>; N],
    /// How many bound rows hold `report_capacity` unread reports. While
    /// any does, no input is taken from IP.
    full: usize,
    answer: Option<Answer>,
    pending: Option<Request<B>>,
    /// The verdict on the datagram taken last, until IP takes it.
    verdict: Option<Verdict<B>>,
    /// The verdict goes before a waiting request.
    verdict_turn: bool,
    /// The row the upward search for a delivery starts at: the one after
    /// the row that gave last, so the bindings take turns.
    next_row: usize,
    /// The count of each `DropReason`, at the reason's place in its list.
    drops: [u64; 13],
}

/// The 16-bit words of an address, in the order of the pseudo-header.
fn add_address(sum: &mut Internet, address: &Address) {
    match address {
        Address::V4(a) => {
            add_word(sum, (*a >> 16) as u16);
            add_word(sum, *a as u16);
        }
        Address::V6(a) => {
            add_word(sum, (*a >> 112) as u16);
            add_word(sum, (*a >> 96) as u16);
            add_word(sum, (*a >> 80) as u16);
            add_word(sum, (*a >> 64) as u16);
            add_word(sum, (*a >> 48) as u16);
            add_word(sum, (*a >> 32) as u16);
            add_word(sum, (*a >> 16) as u16);
            add_word(sum, *a as u16);
        }
    }
}

/// A 16-bit field from its two octets, high first (network order).
fn word(high: u8, low: u8) -> u16 {
    u16::from(high) * 256 + u16::from(low)
}

fn add_word(sum: &mut Internet, word: u16) {
    let [high, low] = word.to_be_bytes();
    sum.byte(high);
    sum.byte(low);
}

/// The checksum of a datagram from `source` to `destination` with these
/// header fields and data: the one's complement of the one's complement
/// sum of the pseudo-header (RFC 768; RFC 8200 8.1, whose 32-bit length
/// and next header add the same words), the header and the data, padded
/// at the end. The words go in before the data, so an odd final octet is
/// the one padded.
fn checksum(
    source: &Address,
    destination: &Address,
    ports: (u16, u16),
    length: u16,
    field: u16,
    data: &[u8],
) -> u16 {
    let mut sum = Internet::new();
    add_address(&mut sum, source);
    add_address(&mut sum, destination);
    add_word(&mut sum, 17);
    add_word(&mut sum, length);
    add_word(&mut sum, ports.0);
    add_word(&mut sum, ports.1);
    add_word(&mut sum, length);
    add_word(&mut sum, field);
    sum.run(data);
    sum.value()
}

/// Empties `queue` where it is, dropping what it held.
fn clear<T, const M: usize>(queue: &mut Queue<T, M>) {
    while !queue.is_empty() {
        let _ = queue.pop();
    }
}

/// A whole header is present and its Checksum field is zero, whatever its
/// Length says (RFC 768 Fields: "An all zero transmitted checksum value
/// means that the transmitter generated no checksum").
fn zero_checksum_field(bytes: &[u8]) -> bool {
    if bytes.len() < HEADER_LEN {
        return false;
    }
    word(bytes[6], bytes[7]) == 0
}

/// A datagram from `source` that RFC 8200 8.1 has discarded and logged as
/// an IPv6 zero checksum: over IPv6, with a whole header whose Checksum
/// field is zero.
fn ipv6_zero_checksum(source: &Address, bytes: &[u8]) -> bool {
    if source.is_v4() {
        return false;
    }
    zero_checksum_field(bytes)
}

/// The header of a datagram: `Short` below 8 octets, `BadLength` for a
/// Length below 8 (RFC 768 Fields).
fn header(bytes: &[u8]) -> Result<udp::Header, DropReason> {
    match udp::Header::parse(bytes) {
        Ok((found, _)) => Ok(found),
        Err(udp::Error::Short) => Err(DropReason::Short),
        Err(udp::Error::Length) => Err(DropReason::BadLength),
    }
}

impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Udp<P, B, N, M> {
    /// An engine with no bindings, its port key and the start of its
    /// ephemeral search drawn from `entropy` (RFC 6056 section 3.3.3), or
    /// `None` when the settings are not valid: the ephemeral range must lie
    /// in 1024..65535 and be ordered, a binding must hold at least one ICMP
    /// error report, and its receive buffer and reports must fit its `M`
    /// rows (every datagram takes at least 8 octets of the buffer). It is
    /// also `None` when `entropy` has fewer than the 36 bytes the draws
    /// take left; then nothing is drawn.
    pub fn new(config: Config, ip: P, entropy: &mut Stream) -> Option<Self> {
        if config.ephemeral_low < 1024 {
            return None;
        }
        if config.ephemeral_low > config.ephemeral_high {
            return None;
        }
        if config.report_capacity == 0 {
            return None;
        }
        if config.report_capacity > M {
            return None;
        }
        if config.receive_buffer / HEADER_LEN > M - config.report_capacity {
            return None;
        }
        if !entropy.can_draw(36) {
            return None;
        }
        let mut port_key = [0u8; 32];
        entropy.fill(&mut port_key);
        let next_ephemeral = entropy.random_u32();
        Some(Self {
            ip,
            config,
            bindings: Endpoints::new(),
            port_key,
            next_ephemeral,
            inboxes: core::array::from_fn(|_| Queue::new()),
            full: 0,
            answer: None,
            pending: None,
            verdict: None,
            verdict_turn: false,
            next_row: 0,
            drops: [0; 13],
        })
    }

    /// How many discards were counted under `reason`, modulo 2^64.
    pub const fn drops(&self, reason: DropReason) -> u64 {
        self.drops[reason as usize]
    }

    /// Counts one discard under `reason`.
    const fn drop(&mut self, reason: DropReason) {
        let at = reason as usize;
        self.drops[at] = self.drops[at].wrapping_add(1);
    }

    /// Counts a discarded datagram; its verdict is a release.
    const fn release(&mut self, reason: DropReason) -> Verdict<B> {
        self.drop(reason);
        Verdict::Release
    }

    /// Updates the engine's view of IP.
    ///
    /// The host's addresses or IP's services changed, as when an address is
    /// acquired or a DHCP lease ends: from now on the engine asks `ip`. The
    /// host and IP own this view and give it here before any later send. A
    /// send still waiting for IP from an address `ip` no longer has is
    /// discarded and counted, so it never reaches IP (RFC 2131 4.4.5: the
    /// client "MUST immediately discontinue use of the previous IP
    /// address"). Bindings and their deliveries stay; a send from a binding
    /// that names a withdrawn address is refused from now on.
    pub fn set_ip(&mut self, ip: P) {
        self.ip = ip;
        let kept = match &self.pending {
            Some(Request::Send(o)) => self.ip.is_local(&o.source),
            _ => true,
        };
        if kept {
            return;
        }
        self.pending = None;
        self.drop(DropReason::SourceWithdrawn);
    }

    /// Whether a command can be taken: none waits, and no answer waits.
    const fn user_room(&self) -> bool {
        if self.pending.is_some() {
            return false;
        }
        self.answer.is_none()
    }

    /// Whether an input from IP can be taken: no verdict waits, and no
    /// binding holds `report_capacity` unread reports (RFC 1122 4.1.3.3:
    /// an ICMP error is taken only when it can be passed up).
    const fn ip_room(&self) -> bool {
        if self.verdict.is_some() {
            return false;
        }
        self.full == 0
    }

    /// Validation of a datagram from IP, with the first failing reason.
    /// RFC 8200 8.1: an IPv6 datagram with a whole header and a zero
    /// Checksum field is discarded and counted as `Ipv6ZeroChecksum`
    /// whatever else is wrong with it, so the error is logged for every
    /// such datagram.
    fn validate(&self, p: &Datagram<B>) -> Result<udp::Header, DropReason> {
        if !same_family(&p.source, &p.destination) {
            return Err(DropReason::FamilyMismatch);
        }
        let bytes = p.bytes.as_ref();
        if ipv6_zero_checksum(&p.source, bytes) {
            return Err(DropReason::Ipv6ZeroChecksum);
        }
        if p.source.is_group() {
            return Err(DropReason::InvalidSource);
        }
        let found = header(bytes)?;
        let length = usize::from(found.length.get());
        if bytes.len() < length {
            return Err(DropReason::BadLength);
        }
        if found.checksum.get() == 0 {
            if self.config.require_checksum {
                return Err(DropReason::NoChecksum);
            }
            return Ok(found);
        }
        let data = &bytes[HEADER_LEN..length];
        let ports = (found.source.get(), found.destination.get());
        if checksum(
            &p.source,
            &p.destination,
            ports,
            found.length.get(),
            found.checksum.get(),
            data,
        ) == 0
        {
            Ok(found)
        } else {
            Err(DropReason::BadChecksum)
        }
    }

    /// RFC 1122 4.1.3.1 SHOULD, under RFC 1122 3.2.2's MUST NOTs: no Port
    /// Unreachable for a datagram to a broadcast or multicast address, nor
    /// where IP forbids it. The verdict is the Port Unreachable request, or
    /// a release.
    fn unreachable(&mut self, p: Datagram<B>) -> Verdict<B> {
        if !self.config.report_unreachable {
            return self.release(DropReason::NoPort);
        }
        if !p.reply_allowed {
            return self.release(DropReason::NoPort);
        }
        if p.destination.is_group() {
            return self.release(DropReason::NoPort);
        }
        if p.directed_broadcast {
            return self.release(DropReason::NoPort);
        }
        Verdict::PortUnreachable(p)
    }

    /// Validates and delivers a datagram. Every datagram has one verdict:
    /// one for no binding goes to `unreachable`, every other is released.
    fn receive(&mut self, p: Datagram<B>) -> Verdict<B> {
        let found = match self.validate(&p) {
            Ok(found) => found,
            Err(reason) => return self.release(reason),
        };
        let Some(at) = self
            .bindings
            .lookup(&p.specific_destination, found.destination.get())
        else {
            return self.unreachable(p);
        };
        let length = usize::from(found.length.get());
        let receive_buffer = self.config.receive_buffer;
        let Some(counts) = self.bindings.get(at) else {
            return Verdict::Release;
        };
        let used = counts.used;
        if receive_buffer - used < length {
            return self.release(DropReason::Full);
        }
        let received = Received {
            source: p.source,
            source_port: found.source.get(),
            destination: p.destination,
            specific_destination: p.specific_destination,
            destination_port: found.destination.get(),
            bytes: p.bytes,
            data: Span {
                start: HEADER_LEN,
                end: length,
            },
            options: p.options,
            tos: p.tos,
            checksummed: found.checksum.get() != 0,
        };
        match self.inboxes[at].push(Delivery::Datagram(received)) {
            Ok(()) => {
                if let Some(counts) = self.bindings.get_mut(at) {
                    counts.used += length;
                }
                Verdict::Release
            }
            Err(_) => self.release(DropReason::Full),
        }
    }

    /// RFC 1122 4.1.3.3: an ICMP error goes up to the endpoint that sent the
    /// original datagram. Reports have their own room, so unread datagrams
    /// never block one, and the error is taken from IP only when every
    /// binding has room for one more (`ip_room`), so none is discarded for
    /// want of room. A binding that reaches `report_capacity` counts as
    /// full. RFC 6633 5: Source Quench is discarded.
    fn receive_icmp(&mut self, e: IcmpError<B>) {
        if e.is_source_quench() {
            return self.drop(DropReason::SourceQuench);
        }
        let quoted = e.quoted.as_ref();
        if quoted.len() < 4 {
            return self.drop(DropReason::IcmpShort);
        }
        let local_port = word(quoted[0], quoted[1]);
        let remote_port = word(quoted[2], quoted[3]);
        let Some(at) = self.bindings.lookup(&e.local_address, local_port) else {
            return self.drop(DropReason::IcmpNoPort);
        };
        let report = IcmpReport {
            error: e,
            local_port,
            remote_port,
        };
        match self.inboxes[at].push(Delivery::IcmpError(report)) {
            Ok(()) => {
                if let Some(counts) = self.bindings.get_mut(at) {
                    counts.reports += 1;
                }
                if self.row_full(at) {
                    self.full += 1;
                }
            }
            Err(_) => self.drop(DropReason::Full),
        }
    }

    /// A report leaves row `at`: its count goes down, and a row that was
    /// full no longer is.
    const fn report_read(&mut self, at: usize) {
        let was_full = self.row_full(at);
        if let Some(counts) = self.bindings.get_mut(at) {
            counts.reports -= 1;
        }
        if was_full {
            self.full -= 1;
        }
    }

    /// Whether row `at` holds `report_capacity` unread reports.
    const fn row_full(&self, at: usize) -> bool {
        let Some(counts) = self.bindings.get(at) else {
            return false;
        };
        counts.reports == self.config.report_capacity
    }

    /// A datagram leaves its verdict for IP; an ICMP error leaves none.
    fn ip_input(&mut self, input: IpInput<B>) {
        match input {
            IpInput::Datagram(p) => {
                let verdict = self.receive(p);
                self.verdict = Some(verdict);
            }
            IpInput::Icmp(e) => self.receive_icmp(e),
        }
    }

    /// A named address that is not one of this host's.
    fn foreign(&self, address: Option<Address>) -> bool {
        match address {
            Some(a) => !self.ip.is_local(&a),
            None => false,
        }
    }

    /// The ephemeral range (RFC 6056 section 3.2).
    const fn ephemeral_ports(&self) -> PortRange {
        PortRange {
            low: self.config.ephemeral_low,
            high: self.config.ephemeral_high,
        }
    }

    /// A named port is granted exactly when free; port 0 gets a free
    /// ephemeral port by RFC 6056 Algorithm 3 (section 3.3.3): the search
    /// starts at `F(local, remote, remote port, key) + next_ephemeral`, and
    /// `next_ephemeral` moves on past the port it gives. A bind names no
    /// remote, so `F()` hashes the unspecified address and port 0 of the
    /// local address's family.
    ///
    /// The RFC's `(next_ephemeral + offset) % num_ephemeral` is taken with
    /// both terms first reduced modulo `num_ephemeral`, which leaves every
    /// port it names the same. Their sum then stays far below 2^32, so the
    /// search's `num_ephemeral` steps never wrap the 32-bit counter and
    /// visit every port of the range once: port 0 is refused only when
    /// every ephemeral port is taken.
    fn bind_result(&mut self, address: Option<Address>, port: u16) -> Result<Binding, BindError> {
        let foreign = self.foreign(address);
        let range = self.ephemeral_ports();
        let (offset, next) = if port == 0 {
            let count = u32::from(range.high - range.low) + 1;
            let (local, remote) = match address {
                Some(Address::V6(a)) => (Address::V6(a), Address::V6(0)),
                Some(Address::V4(a)) => (Address::V4(a), Address::V4(0)),
                None => (Address::V4(0), Address::V4(0)),
            };
            let hash = port_hash(&ChaCha20, &self.port_key, &local, &remote, 0);
            (hash % count, self.next_ephemeral % count)
        } else {
            (0, self.next_ephemeral)
        };
        let (result, after) = self
            .bindings
            .bind_result(address, port, foreign, range, offset, next);
        self.next_ephemeral = after;
        result
    }

    fn bind(&mut self, address: Option<Address>, port: u16) {
        let result = match self.bind_result(address, port) {
            Ok(b) => {
                let counts = Counts {
                    used: 0,
                    reports: 0,
                };
                match self.bindings.insert(b, counts) {
                    Ok(_) => Ok(b),
                    Err(e) => Err(e),
                }
            }
            Err(e) => Err(e),
        };
        self.answer = Some(Answer::Bound {
            address,
            port,
            result,
        });
    }

    /// Unbinding discards what the binding still holds, in place; a full
    /// row no longer counts.
    fn unbind(&mut self, b: Binding) {
        if let Some(at) = self.bindings.find(&b) {
            let was_full = self.row_full(at);
            let _ = self.bindings.remove(at);
            clear(&mut self.inboxes[at]);
            if was_full {
                self.full -= 1;
            }
        }
    }

    /// The source address a send names: the binding's when it names one (a
    /// send naming another is refused), else the one the send names.
    const fn named_source(c: &Send<B>) -> Result<Option<Address>, SendError> {
        match (&c.binding.address, &c.source) {
            (Some(a), Some(b)) => {
                if a.same(b) {
                    Ok(Some(*a))
                } else {
                    Err(SendError::SourceMismatch)
                }
            }
            (Some(a), None) => Ok(Some(*a)),
            (None, x) => Ok(*x),
        }
    }

    /// RFC 1122 3.2.1.6: the TOS default "is all zero bits".
    fn tos_value(c: &Send<B>) -> u8 {
        c.tos.unwrap_or(0)
    }

    /// A named source must be of the destination's family and local (RFC
    /// 1122 4.1.3.6); an unspecified one is IP's `GET_SRCADDR` (4.1.3.5).
    fn choose_source(&self, c: &Send<B>) -> Result<Address, SendError> {
        match Self::named_source(c)? {
            Some(a) => {
                if !same_family(&a, &c.destination) {
                    return Err(SendError::FamilyMismatch);
                }
                if !self.ip.is_local(&a) {
                    return Err(SendError::SourceNotLocal);
                }
                Ok(a)
            }
            None => match self.ip.source(&c.destination, Self::tos_value(c)) {
                Some(a) => Ok(a),
                None => Err(SendError::NoSourceAddress),
            },
        }
    }

    /// The UDP Length with the options fits the IP length field of the
    /// destination's family, and fits `MMS_S` (RFC 791 3.1, RFC 8200 3, RFC
    /// 1122 3.3.3).
    fn fits(&self, c: &Send<B>, source: &Address) -> bool {
        let length = c.payload.as_ref().len();
        let options = c.options.as_ref().len();
        let field: usize = if c.destination.is_v4() {
            65535 - 20
        } else {
            65535
        };
        if field - HEADER_LEN < length {
            return false;
        }
        if field - HEADER_LEN - length < options {
            return false;
        }
        let (_, send) = self
            .ip
            .max_sizes(source, &c.destination, Self::tos_value(c));
        if send < HEADER_LEN {
            return false;
        }
        if send - HEADER_LEN < length {
            return false;
        }
        send - HEADER_LEN - length >= options
    }

    fn send_result(&self, c: &Send<B>) -> Result<Address, SendError> {
        if self.bindings.find(&c.binding).is_none() {
            return Err(SendError::NotBound);
        }
        if !c.checksum & !c.destination.is_v4() {
            return Err(SendError::ChecksumRequired);
        }
        let source = self.choose_source(c)?;
        if self.fits(c, &source) {
            Ok(source)
        } else {
            Err(SendError::TooLong)
        }
    }

    /// The UDP header for a send from `source`, the data fitting the Length
    /// field. A computed zero goes out as all ones; with checksums off
    /// (IPv4 only) the field is zero (RFC 768, RFC 8200 8.1).
    fn header_for(c: &Send<B>, source: &Address) -> [u8; HEADER_LEN] {
        let data = c.payload.as_ref();
        let length = (data.len() + HEADER_LEN) as u16;
        let ports = (c.binding.port, c.destination_port);
        let field = if c.checksum {
            let computed = checksum(source, &c.destination, ports, length, 0, data);
            if computed == 0 { 0xffff } else { computed }
        } else {
            0
        };
        udp::Header::new(c.binding.port, c.destination_port, length, field).pz_write()
    }

    fn send(&mut self, c: Send<B>) {
        let result = self.send_result(&c);
        if let Ok(source) = result {
            let header = Self::header_for(&c, &source);
            self.pending = Some(Request::Send(Outgoing {
                source,
                destination: c.destination,
                header,
                payload: c.payload,
                options: c.options,
                ttl: c.ttl,
                tos: c.tos,
                dont_fragment: c.dont_fragment,
            }));
        }
        self.answer = Some(Answer::Sent(result));
    }

    /// RFC 1122 4.1.4: `GET_MAXSIZES` in UDP payload octets, capped by the
    /// length fields.
    const fn max_payload(v4: bool, size: usize) -> usize {
        let field: usize = if v4 { 65535 - 20 } else { 65535 };
        let capped = if size < field { size } else { field };
        capped.saturating_sub(HEADER_LEN)
    }

    fn command(&mut self, command: Command<B>) {
        match command {
            Command::Bind { address, port } => self.bind(address, port),
            Command::Unbind(b) => self.unbind(b),
            Command::Send(c) => self.send(c),
            Command::SourceAddress { remote, tos } => {
                let result = self.ip.source(&remote, tos);
                self.answer = Some(Answer::Source {
                    remote,
                    tos,
                    result,
                });
            }
            Command::MaxSizes {
                local_address,
                remote,
                tos,
            } => {
                let (receive, send) = self.ip.max_sizes(&local_address, &remote, tos);
                self.answer = Some(Answer::MaxSizes {
                    local_address,
                    remote,
                    tos,
                    receive: Self::max_payload(remote.is_v4(), receive),
                    send: Self::max_payload(remote.is_v4(), send),
                });
            }
            Command::Advise(a) => {
                self.pending = Some(Request::Advise(a));
                self.answer = Some(Answer::Advised(a));
            }
        }
    }

    /// The answer to the last command, given once.
    pub const fn answer(&mut self) -> Option<Answer> {
        self.answer.take()
    }

    /// The next delivery for binding `b`, in arrival order.
    pub fn read(&mut self, b: &Binding) -> Option<Delivery<B>> {
        let Some(at) = self.bindings.find(b) else {
            return None;
        };
        self.take(at)
    }

    /// The next delivery for binding `b`, in arrival order, seen where it
    /// lies: `f` reads it in its queue slot, and what `f` gives back is the
    /// answer. The delivery is then gone, as after `read`, without being
    /// handed out, so an application that wants only part of it never
    /// moves the whole.
    pub fn read_with<R, F: FnOnce(&Delivery<B>) -> R>(&mut self, b: &Binding, f: F) -> Option<R> {
        let Some(at) = self.bindings.find(b) else {
            return None;
        };
        let (charge, value) = match self.inboxes[at].front_mut() {
            Some(delivery) => (charge(delivery), f(delivery)),
            None => return None,
        };
        self.refund(at, charge);
        self.inboxes[at].discard();
        Some(value)
    }

    /// The next delivery of row `at`, in arrival order.
    fn take(&mut self, at: usize) -> Option<Delivery<B>> {
        let Some(delivery) = self.inboxes[at].pop() else {
            return None;
        };
        self.refund(at, charge(&delivery));
        Some(delivery)
    }

    /// Row `at` gives back what a delivery read from it took.
    const fn refund(&mut self, at: usize, charge: Charge) {
        match charge {
            Charge::Octets(octets) => {
                if let Some(counts) = self.bindings.get_mut(at) {
                    counts.used -= octets;
                }
            }
            Charge::Report => self.report_read(at),
        }
    }
}

#[cfg(test)]
mod tests;
