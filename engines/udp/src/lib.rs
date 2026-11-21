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
//! commands from applications are pulled; what goes to IP, answers to
//! commands and deliveries to receive ports are given when asked.
//!
//! Its sides are the stack's shared records. Below it is "datagrams with
//! network facts" (`fictionet-interface-datagrams`): from IP it takes what
//! IP passes up ([`Upward`]: a datagram, `StackBoundary.Received`, or an
//! ICMP error, `StackBoundary.TransportError`) and the result of each SEND
//! ([`SendResult`]); to IP it gives SENDs ([`IpSend`]), delivery advice
//! ([`Query`]'s `Advise`) and datagrams handed back for a Port Unreachable
//! ([`PortUnreachable`]). Above it is "datagrams with ports"
//! (`fictionet-interface-datagrams-with-ports`, `rfc/udp`'s own records):
//! it takes bind, close, send and query requests and gives their outcomes,
//! the datagrams held for each receive port ([`Held`]), the ICMP errors
//! for them, and the results of the SENDs, in order.
//!
//! All memory is the caller's, given once when the engine is built: a pool
//! of receive-port rows, a pool of queue entries (the datagrams and reports
//! waiting for applications, and the SEND results waiting to go up), the
//! buckets of the port index, and the packet pool sends are written into.
//! Nothing is allocated after that, and no size is in a type. A datagram's
//! octets stay in the packet IP gave; the application gets the part of it
//! that is the data.

#[cfg(test)]
extern crate std;

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
pub use fictionet_core::endpoints::Ip;
use fictionet_core::endpoints::{PortRange, Suitable, port_hash, select_port};
pub use fictionet_core::net::Address;
use fictionet_core::pool::{Id, Packet, Packets, Pool};
use fictionet_core::{ChaCha20, Stream, Up};
pub use fictionet_interface_datagrams::{
    IpSend, PortUnreachable, Query, Received, Reply, SendRefusal as IpRefusal, SendResult,
    TransportError, Upward,
};
pub use fictionet_interface_datagrams_with_ports::{
    BindOutcome, BindRefusal, BindRequest, Delivered, Held, IpAddrs, ReceivePort, SendOutcome,
    SendRefusal, SendRequest,
};
use fictionet_proto_udp::udp::{self, HEADER_LEN};

mod layer;
mod rows;

pub use layer::{Command, FromIp, HostUp, ToIp};
pub use rows::{Entry, Row};

/// The ICMP message of an error IP hands up, as UDP reads it: its type,
/// code and the four type-specific octets after the checksum (RFC 792, RFC
/// 4443 2.1). The `M` of [`TransportError`] for UDP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IcmpMessage {
    /// The ICMP type.
    pub kind: u8,
    /// The ICMP code.
    pub code: u8,
    /// The four octets after the checksum.
    pub rest: [u8; 4],
}

/// A datagram IP passes up, over this engine's address and octet types.
pub type Datagram<B, L> = Received<Address, B, Option<Address>, L>;

/// An ICMP error IP passes up, with UDP's reading of the message.
pub type IcmpError<B> = TransportError<B, IcmpMessage>;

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

/// The answer to an application's request: `rfc/udp`'s outcome for it.
#[derive(Clone, Copy, Debug)]
pub enum Answer {
    /// `Udp.Result.bind`.
    Bound(BindOutcome),
    /// `Udp.Result.closed`: the receive port is closed.
    Closed,
    /// `Udp.Result.send`: the SEND given to IP, its octets left out (they
    /// went to IP), or why the send was refused.
    Sent(SendOutcome<()>),
    /// `Udp.Result.reply`: the answer to a query.
    Reply(Reply<Address>),
}

/// The caller's memory: the pools and the port index, given once.
pub struct Memory<R, D, X, K> {
    /// The receive-port rows.
    pub rows: R,
    /// The queue entries.
    pub entries: D,
    /// The port index's buckets, every one `None`. At least one.
    pub buckets: X,
    /// The packet pool sends are written into.
    pub packets: K,
}

/// The UDP engine over the caller's memory (`Memory`).
pub struct Udp<P, B, L, R, D, X, K> {
    ip: P,
    config: Config,
    rows: R,
    entries: D,
    buckets: X,
    packets: K,
    /// The secret key of RFC 6056 section 3.3.3's `F()`, drawn once.
    port_key: [u8; 32],
    /// RFC 6056 section 3.3.3's `next_ephemeral`, from a random start; each
    /// port-0 bind moves it on.
    next_ephemeral: u32,
    /// Rows with unread deliveries, in the order they take turns.
    ready_head: Option<Id>,
    ready_tail: Option<Id>,
    /// The SENDs given to IP, oldest first, each with its result once IP
    /// gives it; they go up in this order.
    results_head: Option<Id>,
    results_tail: Option<Id>,
    /// The oldest SEND given to IP whose result has not come.
    awaiting: Option<Id>,
    /// The answer to the last request, until it goes up.
    answer: Option<Up<HostUp<B>>>,
    /// A SEND or advice waiting for IP.
    pending: Option<ToIp<B, L>>,
    /// A datagram handed back for a Port Unreachable, waiting for IP.
    unreachable: Option<Datagram<B, L>>,
    /// The handed-back datagram goes before a waiting request.
    verdict_turn: bool,
    /// The count of each `DropReason`, at the reason's place in its list.
    drops: [u64; DROP_REASONS],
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

/// Whether two receive ports are the same (`Udp.ReceivePort` equality).
const fn same_port(first: &ReceivePort, second: &ReceivePort) -> bool {
    if first.port != second.port {
        return false;
    }
    let addresses = match (&first.address, &second.address) {
        (Some(one), Some(other)) => one.same(other),
        (None, None) => true,
        _ => false,
    };
    if !addresses {
        return false;
    }
    match (&first.remote, &second.remote) {
        (Some((one, one_port)), Some((other, other_port))) => {
            one.same(other) & (*one_port == *other_port)
        }
        (None, None) => true,
        _ => false,
    }
}

impl<P, B, L, R, D, X, K> Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    /// An engine with no receive ports over the caller's `memory`, its port
    /// key and the start of its ephemeral search drawn from `entropy` (RFC
    /// 6056 section 3.3.3), or `None` when the settings are not valid: the
    /// ephemeral range must lie in 1024..65535 and be ordered, a receive
    /// port must hold at least one ICMP error report, and the port index
    /// must have a bucket. It is also `None` when `entropy` has fewer than
    /// the 36 bytes the draws take left; then nothing is drawn.
    pub fn new(
        config: Config,
        ip: P,
        memory: Memory<R, D, X, K>,
        entropy: &mut Stream,
    ) -> Option<Self> {
        if config.ephemeral_low < 1024 {
            return None;
        }
        if config.ephemeral_low > config.ephemeral_high {
            return None;
        }
        if config.report_capacity == 0 {
            return None;
        }
        if memory.buckets.as_ref().is_empty() {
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
            rows: memory.rows,
            entries: memory.entries,
            buckets: memory.buckets,
            packets: memory.packets,
            port_key,
            next_ephemeral,
            ready_head: None,
            ready_tail: None,
            results_head: None,
            results_tail: None,
            awaiting: None,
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
    pub fn set_ip(&mut self, ip: P) {
        self.ip = ip;
        let kept = match &self.pending {
            Some(ToIp::Send(o)) => self.ip.is_local(&o.source),
            _ => true,
        };
        if kept {
            return;
        }
        self.pending = None;
        self.drop(DropReason::SourceWithdrawn);
    }

    /// Whether a request can be taken: none waits, no answer waits, and an
    /// entry is free for a SEND's result.
    fn user_room(&self) -> bool {
        if self.pending.is_some() {
            return false;
        }
        if self.answer.is_some() {
            return false;
        }
        self.entries.room()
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

    /// The row of exactly `port`.
    fn find(&self, wanted: &ReceivePort) -> Option<Id> {
        let mut at = self.buckets.as_ref()[self.bucket(wanted.port)];
        while let Some(handle) = at {
            let Some(row) = self.rows.get(&handle) else {
                return None;
            };
            if same_port(&row.port, wanted) {
                return Some(handle);
            }
            at = row.bucket_next;
        }
        None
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
    fn owns(&self, source: &Address, port: u16) -> bool {
        let mut at = self.buckets.as_ref()[self.bucket(port)];
        while let Some(handle) = at {
            let Some(row) = self.rows.get(&handle) else {
                return false;
            };
            if row.port.port == port {
                match &row.port.address {
                    Some(bound) => {
                        if bound.same(source) {
                            return true;
                        }
                    }
                    None => return true,
                }
            }
            at = row.bucket_next;
        }
        false
    }

    /// RFC 1122 4.1.3.1 SHOULD, under RFC 1122 3.2.2's MUST NOTs: no Port
    /// Unreachable for a datagram to a broadcast or multicast address, nor
    /// where IP forbids it. The datagram is handed back to IP
    /// (`PortUnreachable`), or dropped.
    fn unreachable(&mut self, d: Datagram<B, L>) {
        let wanted = {
            let datagram = &d.datagram;
            self.config.report_unreachable
                & datagram.reply_allowed
                & !datagram.destination.is_group()
                & !datagram.directed_broadcast
        };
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
    fn receive(&mut self, d: Datagram<B, L>) {
        let found = {
            let datagram = &d.datagram;
            match self.validate(
                &datagram.source,
                &datagram.destination,
                datagram.bytes.as_ref(),
            ) {
                Ok(found) => found,
                Err(reason) => return self.drop(reason),
            }
        };
        let source_port = found.source.get();
        let Some(at) = self.lookup(
            d.datagram.specific_destination,
            found.destination.get(),
            &d.datagram.source,
            source_port,
        ) else {
            return self.unreachable(d);
        };
        let length = usize::from(found.length.get());
        let (port, used) = match self.rows.get(&at) {
            Some(row) => (row.port, row.used),
            None => return,
        };
        if self.config.receive_buffer - used < length {
            return self.drop(DropReason::Full);
        }
        if !self.entries.room() {
            return self.drop(DropReason::Full);
        }
        let datagram = d.datagram;
        let Some(data) = datagram.bytes.part(HEADER_LEN, length) else {
            return self.drop(DropReason::BadLength);
        };
        let held = Held {
            port,
            datagram: Delivered {
                src_port: if source_port == 0 {
                    None
                } else {
                    Some(source_port)
                },
                dst_port: found.destination.get(),
                data,
                addrs: IpAddrs {
                    src: datagram.source,
                    dst: datagram.destination,
                },
                checksummed: found.checksum.get() != 0,
                specific_destination: datagram.specific_destination,
            },
            options: datagram.options,
            tos: Some(datagram.tos),
        };
        if self.push(at, Up(HostUp::Held(held))) {
            if let Some(row) = self.rows.get_mut(&at) {
                row.used += length;
            }
        } else {
            self.drop(DropReason::Full);
        }
    }

    /// RFC 1122 4.1.3.3: an ICMP error goes up to the receive port that
    /// sent the original datagram, found from the quoted original header
    /// and the quoted UDP ports. Reports have their own room, so unread
    /// datagrams never block one. RFC 6633 5: Source Quench is discarded.
    fn receive_icmp(&mut self, e: IcmpError<B>) {
        let v4 = e.control.source.is_v4();
        if v4 & (e.message.kind == 4) {
            return self.drop(DropReason::SourceQuench);
        }
        let quoted = e.quoted.as_ref();
        if quoted.len() < 4 {
            return self.drop(DropReason::IcmpShort);
        }
        let local_port = word(quoted[0], quoted[1]);
        let remote_port = word(quoted[2], quoted[3]);
        let Some((local, remote)) = quoted_addrs(v4, e.original_header.as_ref()) else {
            return self.drop(DropReason::IcmpShort);
        };
        let Some(at) = self.lookup(Some(local), local_port, &remote, remote_port) else {
            return self.drop(DropReason::IcmpNoPort);
        };
        let reports = match self.rows.get(&at) {
            Some(row) => row.reports,
            None => return,
        };
        if reports >= self.config.report_capacity {
            return self.drop(DropReason::Full);
        }
        let port = match self.rows.get(&at) {
            Some(row) => row.port,
            None => return,
        };
        if self.push(at, Up(HostUp::Icmp { port, e })) {
            if let Some(row) = self.rows.get_mut(&at) {
                row.reports += 1;
            }
        } else {
            self.drop(DropReason::Full);
        }
    }

    /// Puts `item` at the back of row `at`'s queue, and the row in the
    /// ready list when its queue was empty. False when the entry pool has
    /// no free entry; the item is dropped.
    fn push(&mut self, at: Id, item: Up<HostUp<B>>) -> bool {
        let Some((tail, was_empty)) = queue_end(&self.rows, &at) else {
            return false;
        };
        let Ok(entry) = self.entries.take(Entry {
            item,
            awaiting: false,
            next: None,
        }) else {
            return false;
        };
        if let Some(last) = tail {
            set_entry_next(&mut self.entries, &last, Some(entry));
        }
        set_queue_tail(&mut self.rows, &at, entry, was_empty);
        if was_empty {
            self.make_ready(at);
        }
        true
    }

    /// Puts row `at` at the back of the ready list.
    fn make_ready(&mut self, at: Id) {
        if let Some(row) = self.rows.get_mut(&at) {
            row.ready_next = None;
        }
        match self.ready_tail {
            Some(last) => {
                if let Some(row) = self.rows.get_mut(&last) {
                    row.ready_next = Some(at);
                }
            }
            None => self.ready_head = Some(at),
        }
        self.ready_tail = Some(at);
    }

    /// Takes the oldest delivery of the row at the front of the ready list
    /// out of its queue, gives back what it took of the row, and moves the
    /// row to the back of the list when it holds more, else off it.
    fn take_delivery(&mut self) -> Option<Up<HostUp<B>>> {
        let Some(at) = self.ready_head else {
            return None;
        };
        let Some(first) = row_head(&self.rows, &at) else {
            return None;
        };
        let Some(entry) = self.entries.give(first) else {
            return None;
        };
        let more = entry.next.is_some();
        if let Some(row) = self.rows.get_mut(&at) {
            row.head = entry.next;
            if !more {
                row.tail = None;
            }
            match &entry.item.0 {
                HostUp::Held(h) => {
                    row.used -= h.datagram.data.as_ref().len() + HEADER_LEN;
                }
                HostUp::Icmp { .. } => row.reports -= 1,
                HostUp::Answer(_) | HostUp::Result(_) => {}
            }
        }
        let next = ready_next(&self.rows, &at);
        self.ready_head = next;
        if next.is_none() {
            self.ready_tail = None;
        }
        if more {
            self.make_ready(at);
        }
        Some(entry.item)
    }

    /// Takes row `at` off the ready list, where it may be anywhere.
    fn unready(&mut self, at: &Id) {
        let mut prev: Option<Id> = None;
        let mut walk = self.ready_head;
        while let Some(handle) = walk {
            let next = ready_next(&self.rows, &handle);
            if handle == *at {
                match prev {
                    Some(p) => set_ready_next(&mut self.rows, &p, next),
                    None => self.ready_head = next,
                }
                if next.is_none() {
                    self.ready_tail = prev;
                }
                return;
            }
            prev = Some(handle);
            walk = next;
        }
    }

    /// Takes the place of a SEND's result at the back of the results
    /// list, or `false` when no entry is free.
    fn reserve(&mut self) -> bool {
        let Ok(entry) = self.entries.take(Entry {
            item: Up(HostUp::Result(SendResult::Sent)),
            awaiting: true,
            next: None,
        }) else {
            return false;
        };
        match self.results_tail {
            Some(last) => {
                if let Some(e) = self.entries.get_mut(&last) {
                    e.next = Some(entry);
                }
            }
            None => self.results_head = Some(entry),
        }
        self.results_tail = Some(entry);
        if self.awaiting.is_none() {
            self.awaiting = Some(entry);
        }
        true
    }

    /// IP's result of the oldest SEND without one goes in its place. A
    /// result with no SEND waiting for it is dropped.
    fn result(&mut self, r: SendResult) {
        let Some(at) = self.awaiting else {
            return;
        };
        let next = match self.entries.get_mut(&at) {
            Some(e) => {
                e.item = Up(HostUp::Result(r));
                e.awaiting = false;
                e.next
            }
            None => None,
        };
        self.awaiting = next;
    }

    /// The oldest SEND result, once IP has given it, taken out.
    fn take_result(&mut self) -> Option<Up<HostUp<B>>> {
        let Some(first) = self.results_head else {
            return None;
        };
        if !entry_ready(&self.entries, &first) {
            return None;
        }
        let Some(e) = self.entries.give(first) else {
            return None;
        };
        self.results_head = e.next;
        if e.next.is_none() {
            self.results_tail = None;
        }
        Some(e.item)
    }

    /// What goes up next, taken out: the answer, then the oldest SEND
    /// result once it has come, then the oldest delivery of the receive
    /// port whose turn it is.
    fn take_up(&mut self) -> Option<Up<HostUp<B>>> {
        if let Some(answer) = self.answer.take() {
            return Some(answer);
        }
        if let Some(r) = self.take_result() {
            return Some(r);
        }
        self.take_delivery()
    }

    /// Drops what goes up next where it is, as `take_up` would take it.
    fn drop_up(&mut self) {
        if self.answer.is_some() {
            self.answer = None;
            return;
        }
        if let Some(first) = self.results_head
            && entry_ready(&self.entries, &first)
        {
            let next = entry_next(&self.entries, &first);
            let _ = self.entries.give(first);
            self.results_head = next;
            if next.is_none() {
                self.results_tail = None;
            }
            return;
        }
        let Some(at) = self.ready_head else {
            return;
        };
        let Some(first) = row_head(&self.rows, &at) else {
            return;
        };
        let (next, octets, report) = entry_charge(&self.entries, &first);
        let _ = self.entries.give(first);
        let more = next.is_some();
        if let Some(row) = self.rows.get_mut(&at) {
            row.head = next;
            if !more {
                row.tail = None;
            }
            row.used -= octets;
            if report {
                row.reports -= 1;
            }
        }
        let after = ready_next(&self.rows, &at);
        self.ready_head = after;
        if after.is_none() {
            self.ready_tail = None;
        }
        if more {
            self.make_ready(at);
        }
    }

    /// What goes up next, read where it is.
    fn up_front(&self) -> Option<&Up<HostUp<B>>> {
        if let Some(answer) = &self.answer {
            return Some(answer);
        }
        if let Some(first) = self.results_head
            && let Some(e) = ready_entry(&self.entries, &first)
        {
            return Some(&e.item);
        }
        let Some(at) = self.ready_head else {
            return None;
        };
        let Some(first) = row_head(&self.rows, &at) else {
            return None;
        };
        match self.entries.get(&first) {
            Some(e) => Some(&e.item),
            None => None,
        }
    }

    /// What IP hands up: a datagram, an ICMP error, or a SEND's result.
    fn take_from_ip(&mut self, input: FromIp<B, L>) {
        match input {
            FromIp::Up(Upward::Transport { d, .. }) => self.receive(d),
            FromIp::Up(Upward::Error { e, .. }) => self.receive_icmp(e),
            FromIp::Up(Upward::None) => {}
            FromIp::Result(r) => self.result(r),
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
    /// visit every port of the range once: port 0 is refused only when
    /// every ephemeral port is taken.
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
            None => Err(BindRefusal::InUse),
        }
    }

    fn bind(&mut self, req: &BindRequest) -> BindOutcome {
        let port = match self.bind_port(req) {
            Ok(port) => port,
            Err(e) => return BindOutcome::Refused(e),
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
                BindOutcome::Bound(receive_port)
            }
            Err(_) => BindOutcome::Refused(BindRefusal::InUse),
        }
    }

    /// Closing takes the row out of the index and the ready list, discards
    /// what it still holds, and gives the row back.
    fn close(&mut self, port: &ReceivePort) {
        let Some(at) = self.find(port) else {
            return;
        };
        let bucket = self.bucket(port.port);
        let (next, mut entry) = match self.rows.get(&at) {
            Some(row) => (row.bucket_next, row.head),
            None => return,
        };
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
        self.unready(&at);
        let _ = self.rows.give(at);
    }

    /// RFC 1122 3.2.1.6: the TOS default "is all zero bits".
    const fn tos_value(req: &SendRequest<B>) -> u8 {
        match req.tos {
            Some(tos) => tos,
            None => 0,
        }
    }

    /// The source of a send: the named one, which must be of the
    /// destination's family and local (RFC 1122 4.1.3.6), or IP's
    /// `GET_SRCADDR` (RFC 1122 3.3.4.3).
    fn choose_source(&self, req: &SendRequest<B>) -> Result<Address, SendRefusal> {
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

    /// The UDP Length with the options fits the IP length field of the
    /// destination's family, and fits `MMS_S` (RFC 791 3.1, RFC 8200 3, RFC
    /// 1122 3.3.3).
    fn fits(&self, req: &SendRequest<B>, source: &Address) -> bool {
        let length = req.data.as_ref().len();
        let options = req.options.as_ref().len();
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

    /// The source of a send UDP takes, or why it refuses it.
    fn send_source(&self, req: &SendRequest<B>) -> Result<Address, SendRefusal> {
        let source = self.choose_source(req)?;
        if (req.src_port != 0) & !self.owns(&source, req.src_port) {
            return Err(SendRefusal::PortNotSenders);
        }
        if self.fits(req, &source) {
            Ok(source)
        } else {
            Err(SendRefusal::DoesNotFit)
        }
    }

    /// Writes the datagram for `req` from `source` into `packet`: the
    /// header, the data fitting the Length field, and the checksum. A
    /// computed zero goes out as all ones; with checksums off, which only
    /// IPv4 allows, the field is zero (RFC 768, RFC 8200 8.1).
    fn write(req: &SendRequest<B>, source: &Address, packet: &mut B) {
        let data = req.data.as_ref();
        let length = (data.len() + HEADER_LEN) as u16;
        let ports = (req.src_port, req.dst_port);
        let field = if req.checksum_off & req.destination.is_v4() {
            0
        } else {
            let computed = checksum(source, &req.destination, ports, length, 0, data);
            if computed == 0 { 0xffff } else { computed }
        };
        let header = udp::Header::new(req.src_port, req.dst_port, length, field).pz_write();
        let out = packet.as_mut();
        let mut i = 0;
        while i < HEADER_LEN {
            out[i] = header[i];
            i += 1;
        }
        out[HEADER_LEN..HEADER_LEN + data.len()].copy_from_slice(data);
    }

    fn send(&mut self, req: SendRequest<B>) -> SendOutcome<()> {
        let source = match self.send_source(&req) {
            Ok(source) => source,
            Err(e) => return SendOutcome::Refused(e),
        };
        let Some(mut packet) = self.packets.take(req.data.as_ref().len() + HEADER_LEN) else {
            return SendOutcome::Refused(SendRefusal::DoesNotFit);
        };
        if !self.reserve() {
            return SendOutcome::Refused(SendRefusal::DoesNotFit);
        }
        Self::write(&req, &source, &mut packet);
        let reported_source = match req.source {
            Some(_) => None,
            None => Some(source),
        };
        let tos = Self::tos_value(&req);
        let o = IpSend {
            source,
            destination: req.destination,
            protocol: 17,
            tos,
            hop_limit: req.ttl,
            dont_fragment: false,
            options: (),
            payload: (),
            receiver_limit: None,
            initializing: false,
        };
        self.pending = Some(ToIp::Send(IpSend {
            source,
            destination: req.destination,
            protocol: 17,
            tos,
            hop_limit: req.ttl,
            dont_fragment: false,
            options: req.options,
            payload: packet,
            receiver_limit: None,
            initializing: false,
        }));
        SendOutcome::Sent { o, reported_source }
    }

    /// Each query gives IP's answer, and advice goes to IP as the
    /// application gave it: "The application interface to UDP MUST provide
    /// the full services of the IP/transport interface described in Section
    /// 3.4" (RFC 1122 4.1.4; `Udp.QueryAllowed`).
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
                self.pending = Some(ToIp::Advise(Query::Advise {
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

    fn command(&mut self, command: Command<B>) {
        let answer = match command {
            Command::Bind(req) => Answer::Bound(self.bind(&req)),
            Command::Close(port) => {
                self.close(&port);
                Answer::Closed
            }
            Command::Send(req) => Answer::Sent(self.send(req)),
            Command::Query(q) => Answer::Reply(self.query(q)),
        };
        self.answer = Some(Up(HostUp::Answer(answer)));
    }
}

/// The newest entry of row `at`'s queue, and whether the queue is empty;
/// none when there is no such row.
fn queue_end<R: Pool<Row, Handle = Id>>(rows: &R, at: &Id) -> Option<(Option<Id>, bool)> {
    match rows.get(at) {
        Some(row) => Some((row.tail, row.head.is_none())),
        None => None,
    }
}

/// Entry `at` is followed by `next` in its queue.
fn set_entry_next<B, D: Pool<Entry<B>, Handle = Id>>(entries: &mut D, at: &Id, next: Option<Id>) {
    if let Some(e) = entries.get_mut(at) {
        e.next = next;
    }
}

/// Row `at`'s queue ends at `entry`, and starts there too when it was
/// empty.
fn set_queue_tail<R: Pool<Row, Handle = Id>>(rows: &mut R, at: &Id, entry: Id, was_empty: bool) {
    if let Some(row) = rows.get_mut(at) {
        row.tail = Some(entry);
        if was_empty {
            row.head = Some(entry);
        }
    }
}

/// The row after `at` in the ready list.
fn ready_next<R: Pool<Row, Handle = Id>>(rows: &R, at: &Id) -> Option<Id> {
    match rows.get(at) {
        Some(row) => row.ready_next,
        None => None,
    }
}

/// The entry after `at` in its queue.
fn entry_next<B, D: Pool<Entry<B>, Handle = Id>>(entries: &D, at: &Id) -> Option<Id> {
    match entries.get(at) {
        Some(e) => e.next,
        None => None,
    }
}

/// The entry after `at` in its queue, and what entry `at` takes of its
/// row: the octets of a datagram with its header, or one report.
fn entry_charge<B: AsRef<[u8]>, D: Pool<Entry<B>, Handle = Id>>(
    entries: &D,
    at: &Id,
) -> (Option<Id>, usize, bool) {
    match entries.get(at) {
        Some(e) => match &e.item.0 {
            HostUp::Held(h) => (e.next, h.datagram.data.as_ref().len() + HEADER_LEN, false),
            HostUp::Icmp { .. } => (e.next, 0, true),
            HostUp::Answer(_) | HostUp::Result(_) => (e.next, 0, false),
        },
        None => (None, 0, false),
    }
}

/// Whether entry `at` holds a SEND result that has come.
fn entry_ready<B, D: Pool<Entry<B>, Handle = Id>>(entries: &D, at: &Id) -> bool {
    match entries.get(at) {
        Some(e) => !e.awaiting,
        None => false,
    }
}

/// Entry `at`, when it holds a SEND result that has come.
fn ready_entry<'a, B, D: Pool<Entry<B>, Handle = Id>>(
    entries: &'a D,
    at: &Id,
) -> Option<&'a Entry<B>> {
    match entries.get(at) {
        Some(e) => {
            if e.awaiting {
                None
            } else {
                Some(e)
            }
        }
        None => None,
    }
}

/// The oldest entry of row `at`'s queue.
fn row_head<R: Pool<Row, Handle = Id>>(rows: &R, at: &Id) -> Option<Id> {
    match rows.get(at) {
        Some(row) => row.head,
        None => None,
    }
}

/// The row after `at` in its bucket of the port index.
fn bucket_next<R: Pool<Row, Handle = Id>>(rows: &R, at: &Id) -> Option<Id> {
    match rows.get(at) {
        Some(row) => row.bucket_next,
        None => None,
    }
}

/// Row `at` is followed by `next` in its bucket.
fn set_bucket_next<R: Pool<Row, Handle = Id>>(rows: &mut R, at: &Id, next: Option<Id>) {
    if let Some(row) = rows.get_mut(at) {
        row.bucket_next = next;
    }
}

/// Row `at` is followed by `next` in the ready list.
fn set_ready_next<R: Pool<Row, Handle = Id>>(rows: &mut R, at: &Id, next: Option<Id>) {
    if let Some(row) = rows.get_mut(at) {
        row.ready_next = next;
    }
}

/// A port is suitable for a receive port on `address` when the one it
/// makes overlaps no bound one.
impl<P, B, L, R, D, X, K> Suitable<Option<Address>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn suitable(&self, key: &Option<Address>, port: u16) -> bool {
        !self.conflicts(*key, port)
    }
}

#[cfg(test)]
mod tests;
