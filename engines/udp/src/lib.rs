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
//! RFC 8200 section 8.1, RFC 1122 section 4.1). No I/O: inputs from IP and
//! commands from applications are pulled; what goes to IP and the answers
//! to commands are given when asked. A datagram held for a receive port
//! goes up only as the answer to a receive request on that port
//! ([`ToUdp::Receive`]: RFC 768's "receive operations on the receive
//! ports", RFC 1122 3.4's RECV).
//!
//! Its sides are the stack's shared records. Below it is "datagrams with
//! network facts" (`fictionet-interface-datagrams`): from IP it takes what
//! IP passes up ([`Upward`]: a datagram, `StackBoundary.Received`, or an
//! ICMP error, `StackBoundary.TransportError`) and the result of each SEND
//! ([`SendResult`]); to IP it gives SENDs ([`IpSend`]), delivery advice
//! ([`Query`]'s `Advise`) and datagrams handed back for a Port Unreachable
//! ([`PortUnreachable`]). Above it is "datagrams with ports"
//! (`fictionet-interface-datagrams-with-ports`, `rfc/udp`'s own records):
//! it takes bind, close, send, query and receive requests and gives their
//! outcomes (a receive's is the datagram held for the port, [`Held`], or
//! none), the ICMP errors for the receive ports, and the results of the
//! SENDs, in order.
//!
//! All memory is the caller's, named by one type, [`Memory`], and given
//! once when the engine is built ([`Pools`]): a pool of receive-port rows,
//! a pool of queue entries for the datagrams after each port's oldest, a
//! pool of ICMP errors waiting to go up, a ring of SEND places, the buckets of the
//! port index, and the packet pool SENDs are written into. [`Fixed`] holds
//! them inline, sized in its type; `fictionet_heap::udp::Heap` allocates
//! them once, sized when it is made. Nothing is allocated after that. A datagram's octets stay in
//! the packet IP gave; the application gets the part of it that is the
//! data. A SEND takes its packet when it is recorded, so what the engine
//! shows IP it can always give.

use fictionet_codec::checksum::internet;
use fictionet_codec::parse::Span;
pub use fictionet_core::Address;
pub use fictionet_core::endpoints::Ip;
use fictionet_core::endpoints::{PortRange, Suitable, port_hash, select_port};
use fictionet_core::pool::{Id, Packet, Packets, Pool};
use fictionet_core::{ChaCha20, Down, Stream, Up};
use fictionet_interface_datagrams as datagrams;
pub use fictionet_interface_datagrams::{
    IcmpMessage, Leading, LinkCast, Options4, PortUnreachable, Query, Reply,
    SendRefusal as IpRefusal, SendResult, TransportError, Upward,
};
use fictionet_interface_datagrams_with_ports as ports;
pub use fictionet_interface_datagrams_with_ports::{
    BindOutcome, BindRefusal, BindRequest, Delivered, FromUdp, IpAddrs, ReceivePort, SendOutcome,
    SendRefusal, ToUdp,
};
use fictionet_proto_udp::udp::{self, HEADER_LEN};

mod kept;
mod layer;
mod memory;

pub use kept::{Entry, Facts, Owed, Report, Row, Waiting};
pub use memory::{Fixed, Memory, Pools};

// The shared records of the engine's sides, in the types of a memory `M`, so
// a user names them by the memory alone (interfaces/README.md, "Records in
// an engine's types").

/// A datagram IP passes up (`StackBoundary.Received`), in the packet it
/// came in.
pub type Datagram<M> = datagrams::Datagram<<M as Memory>::Packet>;

/// An ICMP error IP passes up (`StackBoundary.TransportError`), in the
/// packet it came in.
pub type Errored<M> = datagrams::Errored<<M as Memory>::Packet, Span>;

/// An ICMP error as it goes up to an application, each part in a packet
/// of its own.
pub type IcmpError<M> = TransportError<<M as Memory>::Packet, IcmpMessage>;

/// What IP hands UDP: the shared `Up` record over IP's datagrams and
/// errors.
pub type IpUp<M> = datagrams::Up<Datagram<M>, Errored<M>>;

/// What UDP asks of IP: the shared `Request` record, a handed-back
/// datagram being one UDP was passed.
pub type IpRequest<M> = datagrams::Request<Datagram<M>, <M as Memory>::Packet>;

/// A SEND UDP gives IP (`StackBoundary.IpSend`).
pub type IpSend<M> = datagrams::IpSend<<M as Memory>::Packet, Leading>;

/// An application's send (`Udp.SendRequest`).
pub type SendRequest<M> = ports::SendRequest<<M as Memory>::Packet>;

/// A datagram held for a receive port (`Udp.Held`).
pub type Held<M> = ports::Held<<M as Memory>::Packet>;

/// An application's request, receive ports named by the pool handle UDP
/// gives on bind (`ToUdp`).
pub type Command<M> = ToUdp<Id, <M as Memory>::Packet>;

/// What the engine gives the applications, receive ports named by their
/// pool handles (`FromUdp`).
pub type HostUp<M> = FromUdp<Id, <M as Memory>::Packet, IcmpMessage>;

/// The octets of `all` that `span` names; none when they are not all
/// inside it.
fn span_of(all: &[u8], span: Span) -> &[u8] {
    if (span.start > span.end) | (span.end > all.len()) {
        return &all[..0];
    }
    &all[span.start..span.end]
}

/// A packet of `packets` holding a copy of `octets`, or `None` when the
/// pool has none that big.
fn copied<K: Packets>(packets: &mut K, octets: &[u8]) -> Option<K::Packet> {
    let Some(mut packet) = packets.take(octets.len()) else {
        return None;
    };
    let out = packet.as_mut();
    if out.len() != octets.len() {
        return None;
    }
    out.copy_from_slice(octets);
    Some(packet)
}

/// Whether `a` and `b` are both IPv4 or both IPv6.
const fn same_family(a: &Address, b: &Address) -> bool {
    a.is_v4() == b.is_v4()
}

/// Why the engine discarded a datagram, an ICMP error or a send waiting
/// for IP.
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
    /// The receive port has no room for this datagram or report, or the
    /// entry pool has no free entry (`Udp.ArrivalResult.lost`).
    Full,
    /// No receive port takes the datagram, and no Port Unreachable is
    /// asked for it.
    NoPort,
    /// The ICMP quote does not include both UDP ports, or its original
    /// header does not hold the addresses.
    IcmpShort,
    /// No receive port matches the quoted UDP source.
    IcmpNoPort,
    /// RFC 6633 5: "UDP endpoints MUST silently discard received ICMP
    /// Source Quench messages".
    SourceQuench,
    /// A send waiting for IP whose source address the host gave up before
    /// IP took it (RFC 2131 4.4.5: on lease expiry the client "MUST
    /// immediately discontinue use of the previous IP address").
    SourceWithdrawn,
}

/// How many `DropReason`s there are.
const DROP_REASONS: usize = 13;

/// The engine's settings: the RFCs leave each of these open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Octets of unread datagrams a receive port holds, headers included.
    pub receive_buffer: usize,
    /// Unread ICMP error reports a receive port holds, apart from its
    /// datagrams, so a full data queue never blocks a report.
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

/// The answer to the last request, kept until it goes up as `FromUdp`.
#[derive(Clone, Copy)]
pub(crate) enum Answer {
    /// `FromUdp::Bound`.
    Bound(BindOutcome, Option<Id>),
    /// `FromUdp::Closed`.
    Closed(Id),
    /// `FromUdp::Sent` of a SEND given to IP: the fields of the SEND that
    /// `SendOutcome::Sent` reports, and whether UDP chose the source.
    Sent {
        /// The source.
        source: Address,
        /// The destination.
        destination: Address,
        /// The TOS.
        tos: u8,
        /// The TTL or hop limit, when named.
        ttl: Option<u8>,
        /// Who chose the source: when UDP did, it is reported.
        source_from: SourceFrom,
    },
    /// `FromUdp::Sent` of a refused SEND.
    Refused(SendRefusal),
    /// `FromUdp::Reply`.
    Reply(Reply<Address>),
    /// `FromUdp::Received` of the oldest datagram held for the receive port
    /// with this handle. It stays first in the row until the answer goes up,
    /// its octets already given back to the row's receive buffer.
    Received(Id),
    /// `FromUdp::Received` for the receive port with this handle, which
    /// holds no datagram.
    NoneHeld(Id),
}

/// Who chose a SEND's source.
#[derive(Clone, Copy)]
pub(crate) enum SourceFrom {
    /// The application named it.
    Application,
    /// UDP chose it, through IP.
    Udp,
}

/// What is owed to IP, built into the shared record when IP pulls it.
pub(crate) enum OwedIp<B> {
    /// A SEND: the application's data, its options, the packet taken for
    /// it when the SEND was recorded, and the fields of the datagram and of
    /// the SEND. The packet is written when IP pulls it.
    Send {
        /// The packet the datagram is written into, its length the
        /// datagram's.
        packet: B,
        /// The source chosen.
        source: Address,
        /// The destination.
        destination: Address,
        /// The Source Port.
        src_port: u16,
        /// The Destination Port.
        dst_port: u16,
        /// The data.
        data: B,
        /// The IP options, at most 40 octets.
        options: B,
        /// The TTL or hop limit, when named.
        ttl: Option<u8>,
        /// The TOS.
        tos: u8,
        /// The datagram carries no checksum (IPv4 only).
        checksum_off: bool,
    },
    /// Advice, as the application gave it.
    Advise(Query<Address>),
}

/// The UDP engine over the caller's memory: one type, `M`, names IP's
/// view, the packets and every pool (`Memory`).
pub struct Udp<M: Memory> {
    ip: M::Ip,
    config: Config,
    rows: M::Rows,
    entries: M::Entries,
    reports: M::Reports,
    sends: M::Sends,
    buckets: M::Index,
    packets: M::Packets,
    /// The secret key of RFC 6056 section 3.3.3's `F()`, drawn once.
    port_key: [u8; 32],
    /// RFC 6056 section 3.3.3's `next_ephemeral`, from a random start; each
    /// port-0 bind moves it on.
    next_ephemeral: u32,
    /// The ICMP errors waiting to go up, oldest first, in `reports` as a
    /// list.
    reports_head: Option<Id>,
    reports_tail: Option<Id>,
    /// The SENDs given to IP whose results have not gone up, oldest first,
    /// in `sends` as a ring: the oldest at `sends_start`, `sends_held` of
    /// them, the first `sends_come` of those with their results.
    sends_start: usize,
    sends_held: usize,
    sends_come: usize,
    /// The answer to the last request, until it goes up.
    answer: Option<Answer>,
    /// A SEND or advice owed to IP, built when IP pulls it.
    pending: Option<OwedIp<M::Packet>>,
    /// A datagram handed back for a Port Unreachable, waiting for IP.
    unreachable: Option<Datagram<M>>,
    /// The handed-back datagram goes before a waiting request.
    verdict_turn: bool,
    /// The count of each `DropReason`, at the reason's place in its list.
    drops: [u64; DROP_REASONS],
}

/// The sum of the 16-bit words of an address, as plain numbers; the
/// pseudo-header's order does not change a one's complement sum.
const fn address_words(address: &Address) -> u64 {
    match address {
        Address::V4(a) => ((*a >> 16) as u64) + ((*a & 0xffff) as u64),
        Address::V6(a) => {
            ((*a >> 112) as u64 & 0xffff)
                + ((*a >> 96) as u64 & 0xffff)
                + ((*a >> 80) as u64 & 0xffff)
                + ((*a >> 64) as u64 & 0xffff)
                + ((*a >> 48) as u64 & 0xffff)
                + ((*a >> 32) as u64 & 0xffff)
                + ((*a >> 16) as u64 & 0xffff)
                + (*a as u64 & 0xffff)
        }
    }
}

/// Folds every carry above 16 bits back in (RFC 1071 4.1). Three folds
/// take any sum below 2^40 to 16 bits; a sum that is not zero stays not
/// zero, as with adds with end-around carry.
const fn fold(sum: u64) -> u16 {
    let once = (sum & 0xffff) + (sum >> 16);
    let twice = (once & 0xffff) + (once >> 16);
    let thrice = (twice & 0xffff) + (twice >> 16);
    thrice as u16
}

/// The most octets of options IP takes, all an IPv4 header holds (RFC 791
/// 3.1).
const OPTIONS_BYTES_MAX: usize = 40;

/// A 16-bit field from its two octets, high first (network order).
fn word(high: u8, low: u8) -> u16 {
    u16::from(high) * 256 + u16::from(low)
}

/// The checksum of a datagram from `source` to `destination` with these
/// header fields and data: the one's complement of the one's complement
/// sum of the pseudo-header (RFC 768; RFC 8200 8.1, whose 32-bit length
/// and next header add the same words), the header and the data, padded
/// at the end.
fn checksum(
    source: &Address,
    destination: &Address,
    ports: (u16, u16),
    length: u16,
    field: u16,
    data: &[u8],
) -> u16 {
    // The data's sum, its odd last octet padded; it starts at an even
    // place, after the pseudo-header and the header.
    let data_sum = !internet(data);
    let words = address_words(source)
        + address_words(destination)
        + 17
        + 2 * u64::from(length)
        + u64::from(ports.0)
        + u64::from(ports.1)
        + u64::from(field)
        + u64::from(data_sum);
    !fold(words)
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
    if bytes.len() < HEADER_LEN {
        return Err(DropReason::Short);
    }
    let found = udp::Header::new(
        word(bytes[0], bytes[1]),
        word(bytes[2], bytes[3]),
        word(bytes[4], bytes[5]),
        word(bytes[6], bytes[7]),
    );
    if usize::from(found.length.get()) < HEADER_LEN {
        return Err(DropReason::BadLength);
    }
    Ok(found)
}

/// The IPv4 address in the four octets of `bytes` from `at`.
fn ipv4_at(bytes: &[u8], at: usize) -> Address {
    let mut value: u32 = 0;
    let mut i = at;
    while i < at + 4 {
        value = value * 256 + u32::from(bytes[i]);
        i += 1;
    }
    Address::V4(value)
}

/// The IPv6 address in the sixteen octets of `bytes` from `at`.
fn ipv6_at(bytes: &[u8], at: usize) -> Address {
    let mut value: u128 = 0;
    let mut i = at;
    while i < at + 16 {
        value = value * 256 + u128::from(bytes[i]);
        i += 1;
    }
    Address::V6(value)
}

/// The source and destination of a quoted original header: octets 12 to 19
/// of an IPv4 header (RFC 791 3.1), octets 8 to 39 of an IPv6 header (RFC
/// 8200 3); none when the header is shorter (`Udp.quotedAddrs`).
fn quoted_addrs(v4: bool, original: &[u8]) -> Option<(Address, Address)> {
    if v4 {
        if original.len() < 20 {
            return None;
        }
        return Some((ipv4_at(original, 12), ipv4_at(original, 16)));
    }
    if original.len() < 40 {
        return None;
    }
    Some((ipv6_at(original, 8), ipv6_at(original, 24)))
}

/// Whether `port` takes a datagram from `source` and `source_port`: it
/// names no remote, or this one (`Udp.ReceivePort.FromRemote`).
const fn from_remote(port: &ReceivePort, source: &Address, source_port: u16) -> bool {
    match &port.remote {
        None => true,
        Some((address, remote_port)) => address.same(source) & (*remote_port == source_port),
    }
}

/// Whether two receive ports on one port overlap: either names every local
/// address, or they name the same one.
const fn overlaps(first: Option<Address>, second: Option<Address>) -> bool {
    match (first, second) {
        (Some(one), Some(other)) => one.same(&other),
        _ => true,
    }
}

impl<M: Memory> Udp<M> {
    /// An engine with no receive ports over the caller's `memory`, its port
    /// key and the start of its ephemeral search drawn from `entropy` (RFC
    /// 6056 section 3.3.3), or `None` when the settings are not valid: the
    /// ephemeral range must lie in 1024..65535 and be ordered, a receive
    /// port must hold at least one ICMP error report, and the port index
    /// must have a bucket. It is also `None` when `entropy` has fewer than
    /// the 36 bytes the draws take left; then nothing is drawn.
    pub fn new(config: Config, ip: M::Ip, pools: Pools<M>, entropy: &mut Stream) -> Option<Self> {
        if config.ephemeral_low < 1024 {
            return None;
        }
        if config.ephemeral_low > config.ephemeral_high {
            return None;
        }
        if config.report_capacity == 0 {
            return None;
        }
        if pools.index.as_ref().is_empty() {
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
            rows: pools.rows,
            entries: pools.entries,
            reports: pools.reports,
            sends: pools.sends,
            buckets: pools.index,
            packets: pools.packets,
            port_key,
            next_ephemeral,
            reports_head: None,
            reports_tail: None,
            sends_start: 0,
            sends_held: 0,
            sends_come: 0,
            answer: None,
            pending: None,
            unreachable: None,
            verdict_turn: false,
            drops: [0; DROP_REASONS],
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

    /// Updates the engine's view of IP.
    ///
    /// The host's addresses or IP's services changed, as when an address is
    /// acquired or a DHCP lease ends: from now on the engine asks `ip`. The
    /// host and IP own this view and give it here before any later send. A
    /// send still waiting for IP from an address `ip` no longer has is
    /// discarded and counted, so it never reaches IP (RFC 2131 4.4.5: the
    /// client "MUST immediately discontinue use of the previous IP
    /// address"). Receive ports and their deliveries stay; a send that
    /// names a withdrawn address is refused from now on.
    pub fn set_ip(&mut self, ip: M::Ip) {
        self.ip = ip;
        let kept = match &self.pending {
            Some(OwedIp::Send { source, .. }) => self.ip.is_local(source),
            _ => true,
        };
        if kept {
            return;
        }
        // Its place is the newest, and IP never sees it, so no result
        // comes for it: the place goes too.
        if let Some(OwedIp::Send { .. }) = &self.pending {
            self.sends_held -= 1;
        }
        self.pending = None;
        self.drop(DropReason::SourceWithdrawn);
    }

    /// Whether a request can be taken: none waits, no answer waits, and an
    /// place is free for a SEND's result.
    fn user_room(&self) -> bool {
        if self.pending.is_some() {
            return false;
        }
        if self.answer.is_some() {
            return false;
        }
        self.sends_held < self.sends.as_ref().len()
    }

    /// Validation of a datagram from IP, with the first failing reason.
    /// RFC 8200 8.1: an IPv6 datagram with a whole header and a zero
    /// Checksum field is discarded and counted as `Ipv6ZeroChecksum`
    /// whatever else is wrong with it, so the error is logged for every
    /// such datagram.
    fn validate(
        &self,
        source: &Address,
        destination: &Address,
        bytes: &[u8],
    ) -> Result<udp::Header, DropReason> {
        if !same_family(source, destination) {
            return Err(DropReason::FamilyMismatch);
        }
        if ipv6_zero_checksum(source, bytes) {
            return Err(DropReason::Ipv6ZeroChecksum);
        }
        if source.is_group() {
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
            source,
            destination,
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

    /// The bucket of `port` in the index.
    fn bucket(&self, port: u16) -> usize {
        usize::from(port) % self.buckets.as_ref().len()
    }

    /// The row of the receive port on `port` that takes a datagram to
    /// `address` from `source` and `source_port`: one bound to `address`,
    /// then one bound to every local address (RFC 768 Fields: "Destination
    /// Port has a meaning within the context of a particular internet
    /// destination address"). A datagram with no specific destination is
    /// taken only by a receive port of every local address. A receive port
    /// that names a remote takes only what comes from it.
    fn lookup(
        &self,
        address: Option<Address>,
        port: u16,
        source: &Address,
        source_port: u16,
    ) -> Option<Id> {
        let mut wildcard: Option<Id> = None;
        let mut at = self.buckets.as_ref()[self.bucket(port)];
        while let Some(handle) = at {
            let Some(row) = self.rows.get(&handle) else {
                return None;
            };
            if row.port.port == port && from_remote(&row.port, source, source_port) {
                match (&row.port.address, address) {
                    (Some(bound), Some(wanted)) => {
                        if bound.same(&wanted) {
                            return Some(handle);
                        }
                    }
                    (None, _) => {
                        if wildcard.is_none() {
                            wildcard = Some(handle);
                        }
                    }
                    (Some(_), None) => {}
                }
            }
            at = row.bucket_next;
        }
        wildcard
    }

    /// Whether a receive port on `address` and `port` overlaps a bound one.
    fn conflicts(&self, address: Option<Address>, port: u16) -> bool {
        let mut at = self.buckets.as_ref()[self.bucket(port)];
        while let Some(handle) = at {
            let Some(row) = self.rows.get(&handle) else {
                return false;
            };
            if row.port.port == port && overlaps(row.port.address, address) {
                return true;
            }
            at = row.bucket_next;
        }
        false
    }

    /// Whether some receive port on `port` covers the source `source`: the
    /// sending process's port (`Udp.SendFacts.ownsSourcePort`).
    fn owns(&self, source: &Address, port: u16) -> Option<Id> {
        let mut at = self.buckets.as_ref()[self.bucket(port)];
        while let Some(handle) = at {
            let Some(row) = self.rows.get(&handle) else {
                return None;
            };
            if row.port.port == port {
                match &row.port.address {
                    Some(bound) => {
                        if bound.same(source) {
                            return Some(handle);
                        }
                    }
                    None => return Some(handle),
                }
            }
            at = row.bucket_next;
        }
        None
    }

    /// RFC 1122 4.1.3.1 SHOULD, under RFC 1122 3.2.2's MUST NOTs: no Port
    /// Unreachable for a datagram to a broadcast or multicast address, nor
    /// where IP forbids it. The datagram is handed back to IP
    /// (`PortUnreachable`), or dropped.
    fn unreachable(&mut self, d: Datagram<M>) {
        let wanted = self.config.report_unreachable
            & d.reply_allowed
            & !d.destination().is_group()
            & !d.directed_broadcast;
        if !wanted {
            return self.drop(DropReason::NoPort);
        }
        if self.unreachable.is_some() {
            return self.drop(DropReason::NoPort);
        }
        self.unreachable = Some(d);
    }

    /// Validates a datagram and holds it for the receive port that takes
    /// it, or hands it back for a Port Unreachable, or drops it.
    // Out of line, it keeps the step from IP small for SEND results and
    // ICMP errors; `push` inlined here makes the datagram where it is kept.
    #[inline(never)]
    fn receive(&mut self, d: Datagram<M>) {
        let source = d.source();
        let destination = d.destination();
        let found = match self.validate(&source, &destination, d.bytes()) {
            Ok(found) => found,
            Err(reason) => return self.drop(reason),
        };
        let source_port = found.source.get();
        let specific = d.specific_destination();
        let Some(at) = self.lookup(specific, found.destination.get(), &source, source_port) else {
            return self.unreachable(d);
        };
        let length = usize::from(found.length.get());
        let Some(options) = self.options_of(&d) else {
            return self.drop(DropReason::Full);
        };
        let facts = Facts {
            source,
            destination,
            specific,
            src_port: source_port,
            dst_port: found.destination.get(),
            length: found.length.get(),
            tos: d.tos(),
            checksummed: found.checksum.get() != 0,
        };
        let start = d.start as usize;
        let Some(data) = d.packet.part(start + HEADER_LEN, start + length) else {
            return self.drop(DropReason::BadLength);
        };
        self.push(at, data, options, &facts, length);
    }

    /// The IP options received with `d`, as UDP passes them up (RFC 1122
    /// 4.1.3.2: "UDP MUST pass any IP option that it receives from the IP
    /// layer transparently to the application layer"), in a packet of their
    /// own: for IPv4 every option but No Operation and End of Option List
    /// (`Options4::passed`), for IPv6 the extension headers; a packet of no
    /// octets when there are none. `None` when the pool has no packet.
    fn options_of(&mut self, d: &Datagram<M>) -> Option<M::Packet> {
        let area = d.options();
        if d.ipv6() {
            return copied(&mut self.packets, area);
        }
        if area.is_empty() {
            return copied(&mut self.packets, area);
        }
        let passed = Options4::passed(area);
        copied(&mut self.packets, passed.bytes())
    }

    /// RFC 1122 4.1.3.3: an ICMP error goes up to the receive port that
    /// sent the original datagram, found from the quoted original header
    /// and the quoted UDP ports. Reports have their own room, so unread
    /// datagrams never block one. RFC 6633 5: Source Quench is discarded.
    fn receive_icmp(&mut self, e: &Errored<M>) {
        let error = &e.error;
        let v4 = error.control.source.is_v4();
        if v4 & (error.message.kind == 4) {
            return self.drop(DropReason::SourceQuench);
        }
        let all = e.packet.as_ref();
        let quoted = span_of(all, error.quoted);
        if quoted.len() < 4 {
            return self.drop(DropReason::IcmpShort);
        }
        let local_port = word(quoted[0], quoted[1]);
        let remote_port = word(quoted[2], quoted[3]);
        let original = span_of(all, error.original_header);
        let Some((local, remote)) = quoted_addrs(v4, original) else {
            return self.drop(DropReason::IcmpShort);
        };
        let Some(at) = self.lookup(Some(local), local_port, &remote, remote_port) else {
            return self.drop(DropReason::IcmpNoPort);
        };
        let Some(e) = self.parted(e) else {
            return self.drop(DropReason::Full);
        };
        self.report(at, e);
    }

    /// The ICMP error `e` as it goes up to an application, each of its
    /// parts copied into a packet of the pool; `None` when the pool has no
    /// packet for one.
    fn parted(&mut self, e: &Errored<M>) -> Option<IcmpError<M>> {
        let all = e.packet.as_ref();
        let error = &e.error;
        let control = &error.control;
        let Some(header) = copied(&mut self.packets, span_of(all, control.header)) else {
            return None;
        };
        let Some(bytes) = copied(&mut self.packets, span_of(all, control.bytes)) else {
            return None;
        };
        let Some(original_header) = copied(&mut self.packets, span_of(all, error.original_header))
        else {
            return None;
        };
        let Some(quoted) = copied(&mut self.packets, span_of(all, error.quoted)) else {
            return None;
        };
        Some(TransportError {
            control: datagrams::Control {
                source: control.source,
                destination: control.destination,
                hop_limit: control.hop_limit,
                fragment_header: control.fragment_header,
                header,
                spec_dest: control.spec_dest,
                bytes,
            },
            protocol: error.protocol,
            original_header,
            quoted,
            message: error.message,
        })
    }

    /// Puts ICMP error `e` for row `at` at the back of the reports waiting
    /// to go up, charging the row one of its reports. When the row has its
    /// `report_capacity` waiting, or the report pool has no free place, it
    /// is dropped as `Full`.
    fn report(&mut self, at: Id, e: IcmpError<M>) {
        let Some(row) = self.rows.get_mut(&at) else {
            return self.drop(DropReason::Full);
        };
        if row.reports >= self.config.report_capacity {
            return self.drop(DropReason::Full);
        }
        let Ok(report) = self.reports.take(Report {
            e,
            row: at,
            port: row.port,
            next: None,
        }) else {
            return self.drop(DropReason::Full);
        };
        row.reports += 1;
        match self.reports_tail {
            Some(last) => {
                if let Some(r) = self.reports.get_mut(&last) {
                    r.next = Some(report);
                }
            }
            None => self.reports_head = Some(report),
        }
        self.reports_tail = Some(report);
    }

    /// The oldest ICMP error waiting, taken out, for the receive port it is
    /// for.
    fn take_report(&mut self) -> Option<Up<HostUp<M>>> {
        let Some(at) = self.reports_head else {
            return None;
        };
        let Some(Report { e, row, port, next }) = self.reports.give(at) else {
            return None;
        };
        self.reports_head = next;
        if next.is_none() {
            self.reports_tail = None;
        }
        if let Some(r) = self.rows.get_mut(&row) {
            r.reports -= 1;
        }
        Some(Up(FromUdp::Icmp {
            handle: row,
            port,
            e,
        }))
    }

    /// Holds the datagram with `data`, `options` and `facts` at the back of
    /// row `at`'s queue, charging the row `octets`, its header included. When
    /// the row has no room left for it, or the entry pool has no free entry,
    /// it is dropped as `Full`. The datagram is made where it is kept.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn push(&mut self, at: Id, data: M::Packet, options: M::Packet, facts: &Facts, octets: usize) {
        let Some(row) = self.rows.get_mut(&at) else {
            return self.drop(DropReason::Full);
        };
        if self.config.receive_buffer - row.used < octets {
            return self.drop(DropReason::Full);
        }
        if row.first.is_none() {
            row.first = Some(Owed {
                data,
                options,
                facts: *facts,
            });
            row.used += octets;
            return;
        }
        let owed = Owed {
            data,
            options,
            facts: *facts,
        };
        let Ok(entry) = self.entries.take(Entry { owed, next: None }) else {
            return self.drop(DropReason::Full);
        };
        match row.tail {
            Some(last) => set_entry_next(&mut self.entries, &last, Some(entry)),
            None => row.head = Some(entry),
        }
        row.tail = Some(entry);
        row.used += octets;
    }

    /// The place `back` places after the oldest in the ring of SENDs.
    fn send_place(&self, back: usize) -> usize {
        let at = self.sends_start + back;
        let len = self.sends.as_ref().len();
        if at >= len { at - len } else { at }
    }

    /// Takes the place of a SEND's result at the back of the ring, or
    /// `false` when the ring is full.
    fn reserve(&mut self, handle: Option<Id>) -> bool {
        if self.sends_held >= self.sends.as_ref().len() {
            return false;
        }
        let at = self.send_place(self.sends_held);
        self.sends.as_mut()[at] = Waiting {
            handle,
            result: SendResult::Sent,
        };
        self.sends_held += 1;
        true
    }

    /// IP's result of the oldest SEND without one goes in its place. A
    /// result with no SEND waiting for it is dropped.
    fn result(&mut self, r: SendResult) {
        if self.sends_come >= self.sends_held {
            return;
        }
        let at = self.send_place(self.sends_come);
        self.sends.as_mut()[at].result = r;
        self.sends_come += 1;
    }

    /// The oldest SEND result, once IP has given it, taken out.
    fn take_result(&mut self) -> Option<Up<HostUp<M>>> {
        if self.sends_come == 0 {
            return None;
        }
        let w = self.sends.as_ref()[self.sends_start];
        self.sends_start = self.send_place(1);
        self.sends_held -= 1;
        self.sends_come -= 1;
        Some(Up(FromUdp::IpResult {
            handle: w.handle,
            result: w.result,
        }))
    }

    /// What goes up next, built as it goes: the answer, then the oldest SEND
    /// result once it has come, then the oldest ICMP error. The answer to a
    /// receive request takes the datagram out of its row here (`deliver`).
    fn take_up(&mut self) -> Option<Up<HostUp<M>>> {
        // Read where it is, then cleared: taking it would move it twice.
        if let Some(answer) = &self.answer {
            let up = match answer {
                Answer::Received(at) => {
                    let at = *at;
                    self.answer = None;
                    return deliver::<M>(&mut self.rows, &mut self.entries, at);
                }
                Answer::NoneHeld(at) => FromUdp::Received {
                    handle: *at,
                    held: None,
                },
                Answer::Bound(outcome, handle) => FromUdp::Bound {
                    outcome: *outcome,
                    handle: *handle,
                },
                Answer::Closed(at) => FromUdp::Closed(*at),
                Answer::Sent {
                    source,
                    destination,
                    tos,
                    ttl,
                    source_from,
                } => FromUdp::Sent(SendOutcome::Sent {
                    o: datagrams::IpSend {
                        source: *source,
                        destination: *destination,
                        protocol: 17,
                        tos: *tos,
                        hop_limit: *ttl,
                        dont_fragment: false,
                        options: (),
                        payload: (),
                        receiver_limit: None,
                        initializing: false,
                    },
                    reported_source: match source_from {
                        SourceFrom::Udp => Some(*source),
                        SourceFrom::Application => None,
                    },
                }),
                Answer::Refused(e) => FromUdp::Sent(SendOutcome::Refused(*e)),
                Answer::Reply(reply) => FromUdp::Reply(*reply),
            };
            self.answer = None;
            return Some(Up(up));
        }
        if let Some(r) = self.take_result() {
            return Some(r);
        }
        self.take_report()
    }

    /// Whether something goes up now.
    pub(crate) const fn up_holds(&self) -> bool {
        if self.answer.is_some() {
            return true;
        }
        if self.sends_come > 0 {
            return true;
        }
        self.reports_head.is_some()
    }

    /// What IP hands up: a datagram, an ICMP error, or a SEND's result.
    // Inlined into the step, the datagram is not copied on its way in.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn take_from_ip(&mut self, input: IpUp<M>) {
        match input {
            datagrams::Up::Upward(Upward::Transport { d, .. }) => self.receive(d),
            datagrams::Up::Upward(Upward::Error { e, .. }) => self.receive_icmp(&e),
            datagrams::Up::Done { result, .. } => self.result(result),
            // UDP asks IP nothing that is answered this way, and keeps no
            // path estimates (RFC 1122 4.1.4 leaves path MTU to the
            // application, through GET_MAXSIZES).
            datagrams::Up::Upward(Upward::None)
            | datagrams::Up::Answer { .. }
            | datagrams::Up::PathMtu { .. }
            | datagrams::Up::ProbeDue { .. }
            | datagrams::Up::RefusedSetting { .. } => {}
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

    /// The port a bind gets. A named port is granted exactly when free;
    /// port 0 gets a free ephemeral port by RFC 6056 Algorithm 3 (section
    /// 3.3.3): the search starts at `F(local, remote, remote port, key) +
    /// next_ephemeral`, and `next_ephemeral` moves on past the port it
    /// gives. A bind names no remote to the hash, so `F()` hashes the
    /// unspecified address and port 0 of the local address's family.
    ///
    /// The RFC's `(next_ephemeral + offset) % num_ephemeral` is taken with
    /// both terms first reduced modulo `num_ephemeral`, which leaves every
    /// port it names the same. Their sum then stays far below 2^32, so the
    /// search's `num_ephemeral` steps never wrap the 32-bit counter and
    /// visit every port of the range once: port 0 is refused, with RFC
    /// 6056's ERROR (`NoEphemeralPort`), only when every ephemeral port is
    /// taken.
    fn bind_port(&mut self, req: &BindRequest) -> Result<u16, BindRefusal> {
        if self.foreign(req.address) {
            return Err(BindRefusal::NotLocal);
        }
        if req.port != 0 {
            if self.conflicts(req.address, req.port) {
                return Err(BindRefusal::InUse);
            }
            return Ok(req.port);
        }
        let range = self.ephemeral_ports();
        let count = u32::from(range.high - range.low) + 1;
        let (local, remote) = match req.address {
            Some(Address::V6(a)) => (Address::V6(a), Address::V6(0)),
            Some(Address::V4(a)) => (Address::V4(a), Address::V4(0)),
            None => (Address::V4(0), Address::V4(0)),
        };
        let hash = port_hash(&ChaCha20, &self.port_key, &local, &remote, 0);
        let (found, after) = select_port(
            range,
            hash % count,
            self.next_ephemeral % count,
            self,
            &req.address,
        );
        self.next_ephemeral = after;
        match found {
            Some(port) => Ok(port),
            None => Err(BindRefusal::NoEphemeralPort),
        }
    }

    // Out of line: `command` dispatches.
    #[inline(never)]
    fn bind(&mut self, req: &BindRequest) -> (BindOutcome, Option<Id>) {
        let port = match self.bind_port(req) {
            Ok(port) => port,
            Err(e) => return (BindOutcome::Refused(e), None),
        };
        let receive_port = ReceivePort {
            address: req.address,
            port,
            remote: req.remote,
        };
        let at = self.bucket(port);
        let first = self.buckets.as_ref()[at];
        match self.rows.take(Row::new(receive_port, first)) {
            Ok(handle) => {
                self.buckets.as_mut()[at] = Some(handle);
                (BindOutcome::Bound(receive_port), Some(handle))
            }
            Err(_) => (BindOutcome::Refused(BindRefusal::InUse), None),
        }
    }

    /// Closing takes the receive port with handle `at` out of the index,
    /// discards the datagrams it still holds, and gives the row back
    /// (`Udp.Step`: "A closed port holds nothing more"). ICMP errors already
    /// passed up for it still go up. A handle that names no port closes
    /// nothing.
    // Out of line: `command` dispatches.
    #[inline(never)]
    fn close(&mut self, at: Id) {
        let (port, next, mut entry) = match self.rows.get(&at) {
            Some(row) => (row.port.port, row.bucket_next, row.head),
            None => return,
        };
        let bucket = self.bucket(port);
        let mut prev: Option<Id> = None;
        let mut walk = self.buckets.as_ref()[bucket];
        while let Some(handle) = walk {
            if handle == at {
                break;
            }
            prev = Some(handle);
            walk = bucket_next(&self.rows, &handle);
        }
        match prev {
            Some(p) => set_bucket_next(&mut self.rows, &p, next),
            None => self.buckets.as_mut()[bucket] = next,
        }
        while let Some(e) = entry {
            entry = match self.entries.give(e) {
                Some(taken) => taken.next,
                None => None,
            };
        }
        let _ = self.rows.give(at);
    }

    /// RFC 1122 3.2.1.6: the TOS default "is all zero bits".
    const fn tos_value(req: &SendRequest<M>) -> u8 {
        match req.tos {
            Some(tos) => tos,
            None => 0,
        }
    }

    /// The source of a send: the named one, which must be of the
    /// destination's family and local (RFC 1122 4.1.3.6), or IP's
    /// `GET_SRCADDR` (RFC 1122 3.3.4.3).
    fn choose_source(&self, req: &SendRequest<M>) -> Result<Address, SendRefusal> {
        match req.source {
            Some(a) => {
                if !same_family(&a, &req.destination) {
                    return Err(SendRefusal::FamilyMismatch);
                }
                if !self.ip.is_local(&a) {
                    return Err(SendRefusal::SourceNotLocal);
                }
                Ok(a)
            }
            None => match self.ip.source(&req.destination, Self::tos_value(req)) {
                Some(a) => Ok(a),
                None => Err(SendRefusal::NoSourceAddress),
            },
        }
    }

    /// The options are at most the 40 octets IP takes, and the UDP Length
    /// with them fits the IP length field of the destination's family and
    /// `MMS_S` (RFC 791 3.1, RFC 8200 3, RFC 1122 3.3.3).
    fn fits(&self, req: &SendRequest<M>, source: &Address) -> bool {
        let length = req.data.as_ref().len();
        let options = req.options.as_ref().len();
        // IP takes at most 40 octets of options, all an IPv4 header holds
        // (RFC 791 3.1).
        if options > OPTIONS_BYTES_MAX {
            return false;
        }
        let field: usize = if req.destination.is_v4() {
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
            .max_sizes(source, &req.destination, Self::tos_value(req));
        if send < HEADER_LEN {
            return false;
        }
        if send - HEADER_LEN < length {
            return false;
        }
        send - HEADER_LEN - length >= options
    }

    /// The source of a send UDP takes and the receive port whose port it
    /// is sent from, or why UDP refuses it.
    fn send_source(&self, req: &SendRequest<M>) -> Result<(Address, Option<Id>), SendRefusal> {
        let source = self.choose_source(req)?;
        let sender = if req.src_port == 0 {
            None
        } else {
            match self.owns(&source, req.src_port) {
                Some(handle) => Some(handle),
                None => return Err(SendRefusal::PortNotSenders),
            }
        };
        if self.fits(req, &source) {
            Ok((source, sender))
        } else {
            Err(SendRefusal::DoesNotFit)
        }
    }

    /// Writes the datagram from `source` to `destination` into `out`: the
    /// header, the data fitting the Length field, and the checksum. A
    /// computed zero goes out as all ones; with checksums off, which only
    /// IPv4 allows, the field is zero (RFC 768, RFC 8200 8.1).
    fn write(
        source: &Address,
        destination: &Address,
        ports: (u16, u16),
        checksum_off: bool,
        data: &[u8],
        out: &mut [u8],
    ) {
        let length = (data.len() + HEADER_LEN) as u16;
        let field = if checksum_off & destination.is_v4() {
            0
        } else {
            let computed = checksum(source, destination, ports, length, 0, data);
            if computed == 0 { 0xffff } else { computed }
        };
        let [p0, p1] = ports.0.to_be_bytes();
        let [p2, p3] = ports.1.to_be_bytes();
        let [l0, l1] = length.to_be_bytes();
        let [c0, c1] = field.to_be_bytes();
        out[..HEADER_LEN].copy_from_slice(&[p0, p1, p2, p3, l0, l1, c0, c1]);
        out[HEADER_LEN..HEADER_LEN + data.len()].copy_from_slice(data);
    }

    /// What is owed to IP, built as IP pulls it: a SEND is written into
    /// the packet taken for it when it was recorded.
    pub(crate) fn take_to_ip(&mut self) -> Option<Down<IpRequest<M>>> {
        let unreachable_first = self.verdict_turn | self.pending.is_none();
        if unreachable_first && let Some(d) = self.unreachable.take() {
            self.verdict_turn = false;
            return Some(Down(datagrams::Request::PortUnreachable(PortUnreachable {
                datagram: d,
            })));
        }
        let Some(owed) = self.pending.take() else {
            return None;
        };
        match owed {
            OwedIp::Advise(q) => {
                self.verdict_turn = true;
                Some(Down(datagrams::Request::Query(q)))
            }
            OwedIp::Send {
                mut packet,
                source,
                destination,
                src_port,
                dst_port,
                data,
                options,
                ttl,
                tos,
                checksum_off,
            } => {
                // The options go first, then the datagram (`Leading`);
                // `fits` kept them within forty octets.
                let n = options.as_ref().len();
                let out = packet.as_mut();
                out[..n].copy_from_slice(options.as_ref());
                Self::write(
                    &source,
                    &destination,
                    (src_port, dst_port),
                    checksum_off,
                    data.as_ref(),
                    &mut out[n..],
                );
                self.verdict_turn = true;
                Some(Down(datagrams::Request::Send(datagrams::IpSend {
                    source,
                    destination,
                    protocol: 17,
                    tos,
                    hop_limit: ttl,
                    dont_fragment: false,
                    options: Leading { len: n as u8 },
                    payload: packet,
                    receiver_limit: None,
                    initializing: false,
                })))
            }
        }
    }

    // Out of line: `command` dispatches.
    #[inline(never)]
    fn send(&mut self, req: SendRequest<M>) {
        let (source, sender) = match self.send_source(&req) {
            Ok(found) => found,
            Err(e) => {
                self.answer = Some(Answer::Refused(e));
                return;
            }
        };
        // The packet is taken now, so what is owed to IP can always be
        // given when IP pulls it.
        let length = req.options.as_ref().len() + req.data.as_ref().len() + HEADER_LEN;
        let Some(packet) = self.packets.take(length) else {
            self.answer = Some(Answer::Refused(SendRefusal::DoesNotFit));
            return;
        };
        if !self.reserve(sender) {
            self.answer = Some(Answer::Refused(SendRefusal::DoesNotFit));
            return;
        }
        let tos = Self::tos_value(&req);
        self.answer = Some(Answer::Sent {
            source,
            destination: req.destination,
            tos,
            ttl: req.ttl,
            source_from: match req.source {
                Some(_) => SourceFrom::Application,
                None => SourceFrom::Udp,
            },
        });
        self.pending = Some(OwedIp::Send {
            packet,
            source,
            destination: req.destination,
            src_port: req.src_port,
            dst_port: req.dst_port,
            data: req.data,
            options: req.options,
            ttl: req.ttl,
            tos,
            checksum_off: req.checksum_off,
        });
    }

    /// Each query gives IP's answer, and advice goes to IP as the
    /// application gave it: "The application interface to UDP MUST provide
    /// the full services of the IP/transport interface described in Section
    /// 3.4" (RFC 1122 4.1.4; `Udp.QueryAllowed`).
    // Out of line: `command` dispatches.
    #[inline(never)]
    fn query(&mut self, q: Query<Address>) -> Reply<Address> {
        match q {
            Query::SrcAddr { remote, tos } => Reply::SrcAddr {
                local_address: self.ip.source(&remote, tos),
            },
            Query::MaxSizes {
                local_address,
                remote,
                tos,
            } => {
                let (receive, send) = self.ip.max_sizes(&local_address, &remote, tos);
                Reply::MaxSizes { receive, send }
            }
            Query::Advise {
                positive,
                local_address,
                remote,
                tos,
            } => {
                self.pending = Some(OwedIp::Advise(Query::Advise {
                    positive,
                    local_address,
                    remote,
                    tos,
                }));
                Reply::Advise {
                    positive,
                    local_address,
                    remote,
                    tos,
                }
            }
        }
    }

    /// Takes one request. Each kind of request has its own function, kept
    /// out of line, so this dispatch is small enough to go inline into the
    /// step and the request is not copied on its way in.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn command(&mut self, command: Command<M>) {
        match command {
            ToUdp::Bind(req) => {
                let (outcome, handle) = self.bind(&req);
                self.answer = Some(Answer::Bound(outcome, handle));
            }
            ToUdp::Close(at) => {
                self.close(at);
                self.answer = Some(Answer::Closed(at));
            }
            ToUdp::Send(req) => self.send(req),
            ToUdp::Query(q) => {
                let reply = self.query(q);
                self.answer = Some(Answer::Reply(reply));
            }
            ToUdp::Receive(at) => self.receive_request(at),
        }
    }

    /// A receive request on the receive port with handle `at`: the oldest
    /// datagram held for it is its answer, or none.
    // Out of line: `command` dispatches.
    #[inline(never)]
    fn receive_request(&mut self, at: Id) {
        self.answer = Some(if take_held(&mut self.rows, &at) {
            Answer::Received(at)
        } else {
            Answer::NoneHeld(at)
        });
    }
}

/// Entry `at` is followed by `next` in its queue.
fn set_entry_next<B, D: Pool<Entry<B>, Handle = Id>>(entries: &mut D, at: &Id, next: Option<Id>) {
    if let Some(e) = entries.get_mut(at) {
        e.next = next;
    }
}

/// A receive request on row `at` takes its oldest datagram: the octets it
/// takes of the row's receive buffer are given back now, and the datagram
/// leaves the row when its answer goes up (`deliver`). False when the row
/// is not there or holds nothing.
fn take_held<B, R: Pool<Row<B>, Handle = Id>>(rows: &mut R, at: &Id) -> bool {
    let Some(row) = rows.get_mut(at) else {
        return false;
    };
    let length = match &row.first {
        Some(owed) => owed.facts.length,
        None => return false,
    };
    row.used -= usize::from(length);
    true
}

/// The answer to a receive request that took row `at`'s oldest datagram
/// (`take_held`): the datagram leaves the row, the second oldest moves up,
/// and its record is built.
fn deliver<M: Memory>(
    rows: &mut M::Rows,
    entries: &mut M::Entries,
    at: Id,
) -> Option<Up<HostUp<M>>> {
    let Some(row) = rows.get_mut(&at) else {
        return None;
    };
    let Some(Owed {
        data,
        options,
        facts,
    }) = row.first.take()
    else {
        return None;
    };
    let up = Some(Up(FromUdp::Received {
        handle: at,
        held: Some(ports::Held {
            port: row.port,
            datagram: Delivered {
                src_port: if facts.src_port == 0 {
                    None
                } else {
                    Some(facts.src_port)
                },
                dst_port: facts.dst_port,
                data,
                addrs: IpAddrs {
                    src: facts.source,
                    dst: facts.destination,
                },
                checksummed: facts.checksummed,
                specific_destination: facts.specific,
            },
            options,
            tos: Some(facts.tos),
        }),
    }));
    move_up(row, entries);
    up
}

/// The second oldest datagram of `row`'s queue, if any, moves up into the
/// row, its entry given back.
fn move_up<B, D: Pool<Entry<B>, Handle = Id>>(row: &mut Row<B>, entries: &mut D) {
    let Some(second) = row.head else {
        return;
    };
    match entries.give(second) {
        Some(Entry {
            owed: next,
            next: after,
        }) => {
            row.first = Some(next);
            row.head = after;
            if after.is_none() {
                row.tail = None;
            }
        }
        None => row.head = None,
    }
}

/// The row after `at` in its bucket of the port index.
fn bucket_next<B, R: Pool<Row<B>, Handle = Id>>(rows: &R, at: &Id) -> Option<Id> {
    match rows.get(at) {
        Some(row) => row.bucket_next,
        None => None,
    }
}

/// Row `at` is followed by `next` in its bucket.
fn set_bucket_next<B, R: Pool<Row<B>, Handle = Id>>(rows: &mut R, at: &Id, next: Option<Id>) {
    if let Some(row) = rows.get_mut(at) {
        row.bucket_next = next;
    }
}

/// A port is suitable for a receive port on `address` when the one it
/// makes overlaps no bound one.
impl<M: Memory> Suitable<Option<Address>> for Udp<M> {
    fn suitable(&self, key: &Option<Address>, port: u16) -> bool {
        !self.conflicts(*key, port)
    }
}
