#![no_std]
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
use fictionet_codec::emit::Emit;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_codec::{Fed, Layout};
use fictionet_core::{Matches, Piece, Queue, SM, Source, Table, Time};
use fictionet_proto_udp::udp::{self, HEADER_LEN};

/// An IPv4 address (32 bits, RFC 768 pseudo-header) or an IPv6 address
/// (128 bits, RFC 8200 8.1), most significant bit first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4(u32),
    V6(u128),
}

impl Address {
    pub fn is_v4(&self) -> bool {
        match self {
            Address::V4(_) => true,
            Address::V6(_) => false,
        }
    }

    /// The same address.
    pub fn same(&self, other: &Address) -> bool {
        match (self, other) {
            (Address::V4(a), Address::V4(b)) => *a == *b,
            (Address::V6(a), Address::V6(b)) => *a == *b,
            (Address::V4(_), Address::V6(_)) => false,
            (Address::V6(_), Address::V4(_)) => false,
        }
    }

    /// A multicast or limited-broadcast address: IPv4 class D (RFC 1122
    /// 3.2.1.3) and 255.255.255.255, IPv6 ff00::/8 (RFC 4291 2.7).
    pub fn is_group(&self) -> bool {
        match self {
            Address::V4(a) => {
                // Class D is 224.0.0.0 to 239.255.255.255: the top four bits
                // are 1110.
                if *a >> 28 == 0xe {
                    return true;
                }
                *a == u32::MAX
            }
            Address::V6(a) => *a >> 120 == 0xff,
        }
    }
}

/// Whether `a` and `b` are both IPv4 or both IPv6.
fn same_family(a: &Address, b: &Address) -> bool {
    a.is_v4() == b.is_v4()
}

/// An endpoint: an address, or every local address (`None`), and a port.
#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub address: Option<Address>,
    pub port: u16,
}

impl Binding {
    /// The same endpoint.
    pub fn same(&self, other: &Binding) -> bool {
        if self.port != other.port {
            return false;
        }
        match (&self.address, &other.address) {
            (Some(a), Some(b)) => a.same(b),
            (None, None) => true,
            (Some(_), None) => false,
            (None, Some(_)) => false,
        }
    }

    /// Two endpoints on one port overlap when either is a wildcard or they
    /// name the same address.
    pub fn overlaps(&self, other: &Binding) -> bool {
        if self.port != other.port {
            return false;
        }
        match (&self.address, &other.address) {
            (Some(a), Some(b)) => a.same(b),
            (None, _) => true,
            (Some(_), None) => true,
        }
    }
}

/// Written out: the derived `PartialEq` compares the `Option` field with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for Binding {
    fn eq(&self, other: &Binding) -> bool {
        self.same(other)
    }
}

impl Eq for Binding {}

/// A datagram IP passes up (RFC 768 IP Interface, RFC 1122 4.1.3.2,
/// 4.1.3.5): the IP header's addresses, the specific destination, the
/// UDP datagram as received, the IP options, the TOS, and two of IP's
/// verdicts (see the spec's header).
pub struct Datagram<B> {
    pub source: Address,
    pub destination: Address,
    pub specific_destination: Address,
    pub bytes: B,
    pub options: B,
    pub tos: u8,
    pub reply_allowed: bool,
    pub directed_broadcast: bool,
}

/// An ICMP error IP received about a datagram this host sent, as RFC 1122
/// 3.4 RECV_ICMP passes it up (RFC 1122 4.1.3.3).
pub struct IcmpError<B> {
    pub sender: Address,
    pub destination: Address,
    pub options: B,
    pub kind: u8,
    pub code: u8,
    pub rest: [u8; 4],
    pub original_header: B,
    pub local_address: Address,
    pub remote: Address,
    /// The quoted octets of the original UDP datagram, from its header on.
    pub quoted: B,
}

impl<B> IcmpError<B> {
    /// ICMPv4 Source Quench, type 4 (RFC 792). ICMPv6 has none; its type 4
    /// is Parameter Problem (RFC 4443).
    fn is_source_quench(&self) -> bool {
        self.sender.is_v4() && self.kind == 4
    }
}

pub enum IpInput<B> {
    Datagram(Datagram<B>),
    Icmp(IcmpError<B>),
}

/// A send (RFC 768 User Interface, RFC 1122 3.4 SEND and 4.1.4).
pub struct Send<B> {
    pub binding: Binding,
    pub source: Option<Address>,
    pub destination: Address,
    pub destination_port: u16,
    pub payload: B,
    pub options: B,
    pub ttl: Option<u8>,
    pub tos: Option<u8>,
    pub id: Option<u16>,
    pub dont_fragment: bool,
    pub checksum: bool,
}

/// RFC 1122 3.4 ADVISE_DELIVPROB(sense, local, remote, TOS).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Advice {
    pub positive: bool,
    pub local_address: Address,
    pub remote: Address,
    pub tos: u8,
}

pub enum Command<B> {
    /// Port 0 asks for an ephemeral port.
    Bind {
        address: Option<Address>,
        port: u16,
    },
    Unbind(Binding),
    Send(Send<B>),
    /// GET_SRCADDR(remote, TOS).
    SourceAddress {
        remote: Address,
        tos: u8,
    },
    /// GET_MAXSIZES(local, remote, TOS).
    MaxSizes {
        local_address: Address,
        remote: Address,
        tos: u8,
    },
    Advise(Advice),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindError {
    AddressNotLocal,
    InUse,
    NoEphemeral,
    /// Every one of the `N` binding rows is taken.
    NoRoom,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendError {
    NotBound,
    SourceMismatch,
    TooLong,
    ChecksumRequired,
    FamilyMismatch,
    SourceNotLocal,
    NoSourceAddress,
}

#[derive(Clone, Copy, Debug)]
pub enum Answer {
    Bound {
        address: Option<Address>,
        port: u16,
        result: Result<Binding, BindError>,
    },
    Sent(Result<Address, SendError>),
    Source {
        remote: Address,
        tos: u8,
        result: Option<Address>,
    },
    MaxSizes {
        local_address: Address,
        remote: Address,
        tos: u8,
        receive: usize,
        send: usize,
    },
    Advised(Advice),
}

/// A datagram for an application: `data` is the span of its data in
/// `bytes`, the datagram as IP gave it.
pub struct Received<B> {
    pub source: Address,
    pub source_port: u16,
    pub destination: Address,
    pub specific_destination: Address,
    pub destination_port: u16,
    pub bytes: B,
    pub data: Span,
    pub options: B,
    pub tos: u8,
    pub checksummed: bool,
}

/// An ICMP error with the ports read from the quoted UDP header.
pub struct IcmpReport<B> {
    pub error: IcmpError<B>,
    pub local_port: u16,
    pub remote_port: u16,
}

pub enum Delivery<B> {
    Datagram(Received<B>),
    IcmpError(IcmpReport<B>),
}

/// One datagram for IP: its addresses, the UDP header and the data, and
/// what RFC 1122 4.1.4 passes to IP as given.
pub struct Outgoing<B> {
    pub source: Address,
    pub destination: Address,
    pub header: [u8; HEADER_LEN],
    pub payload: B,
    pub options: B,
    pub ttl: Option<u8>,
    pub tos: Option<u8>,
    pub id: Option<u16>,
    pub dont_fragment: bool,
}

enum Request<B> {
    Send(Outgoing<B>),
    Advise(Advice),
}

pub enum IpOutput<B> {
    Send(Outgoing<B>),
    Advise(Advice),
    /// RFC 1122 4.1.3.1: ask IP to send ICMP Port Unreachable for this
    /// datagram.
    PortUnreachable(Datagram<B>),
}

/// Why a datagram, ICMP error or report was discarded; each is counted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    FamilyMismatch,
    InvalidSource,
    Short,
    BadLength,
    Ipv6ZeroChecksum,
    NoChecksum,
    BadChecksum,
    Full,
    NoPort,
    ReportWaiting,
    IcmpShort,
    IcmpNoPort,
    /// RFC 6633 5: "UDP endpoints MUST silently discard received ICMP
    /// Source Quench messages".
    SourceQuench,
    /// A send waiting for IP whose source address the host gave up before
    /// IP took it (RFC 2131 4.4.5: on lease expiry the client "MUST
    /// immediately discontinue use of the previous IP address").
    SourceWithdrawn,
}

impl DropReason {
    fn index(self) -> usize {
        match self {
            DropReason::FamilyMismatch => 0,
            DropReason::InvalidSource => 1,
            DropReason::Short => 2,
            DropReason::BadLength => 3,
            DropReason::Ipv6ZeroChecksum => 4,
            DropReason::NoChecksum => 5,
            DropReason::BadChecksum => 6,
            DropReason::Full => 7,
            DropReason::NoPort => 8,
            DropReason::ReportWaiting => 9,
            DropReason::IcmpShort => 10,
            DropReason::IcmpNoPort => 11,
            DropReason::SourceQuench => 12,
            DropReason::SourceWithdrawn => 13,
        }
    }
}

/// What IP fixes and the engine only reads (RFC 1122 3.4, 4.1.4). Each
/// answer depends only on the arguments; the host changes the view with
/// `Udp::set_ip`.
pub trait Ip {
    /// Whether `address` is one of this host's unicast addresses.
    fn is_local(&self, address: &Address) -> bool;
    /// GET_SRCADDR(remote, TOS): a local address of the remote's family.
    fn source(&self, remote: &Address, tos: u8) -> Option<Address>;
    /// GET_MAXSIZES(local, remote, TOS): MMS_R and MMS_S.
    fn max_sizes(&self, local: &Address, remote: &Address, tos: u8) -> (usize, usize);
}

/// The engine's settings: the RFCs leave each of these open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Octets of unread datagrams a binding holds, headers included.
    pub receive_buffer: usize,
    /// Unread ICMP error reports a binding holds, apart from its
    /// datagrams, so a full data queue never blocks a report (RFC 1122
    /// 4.1.3.3). At least one.
    pub report_capacity: usize,
    /// Where port 0 binds pick from, inside 1024..65535 (RFC 6056 3.2).
    pub ephemeral_low: u16,
    pub ephemeral_high: u16,
    /// Ask IP for Port Unreachable (RFC 1122 4.1.3.1, a SHOULD).
    pub report_unreachable: bool,
    /// Discard IPv4 datagrams without a checksum (RFC 1122 4.1.3.4, a MAY).
    pub require_checksum: bool,
}

/// What one binding's row counts: the octets its unread datagrams take and
/// how many ICMP error reports wait. The deliveries themselves stay in the
/// row's queue, outside the table, so binding and unbinding move no queue.
#[derive(Clone, Copy)]
struct Counts {
    used: usize,
    reports: usize,
}

/// A test for the binding table: the exact endpoint.
struct Exact(Binding);

impl Matches<Binding> for Exact {
    fn matches(&self, key: &Binding) -> bool {
        key.same(&self.0)
    }
}

/// A test for the binding table: an endpoint that overlaps this one.
struct Overlapping(Binding);

impl Matches<Binding> for Overlapping {
    fn matches(&self, key: &Binding) -> bool {
        key.overlaps(&self.0)
    }
}

/// The UDP engine: `N` binding rows, each with room for `M` deliveries.
pub struct Udp<P, B, const N: usize, const M: usize> {
    ip: P,
    config: Config,
    bindings: Table<Binding, Counts, N>,
    /// Row `i`'s unread deliveries, oldest first. A vacant row's queue is
    /// empty.
    inboxes: [Queue<Delivery<B>, M>; N],
    answer: Option<Answer>,
    pending: Option<Request<B>>,
    report: Option<Datagram<B>>,
    /// The Port Unreachable report goes before a waiting request.
    report_turn: bool,
    drops: [u64; 14],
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

/// The header of a datagram of at least 8 octets, read by the UDP
/// protocol parser. A Length below 8 is refused by the parser.
fn header(bytes: &[u8]) -> Result<udp::Header, DropReason> {
    if bytes.len() < HEADER_LEN {
        return Err(DropReason::Short);
    }
    let first = [
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ];
    let mut parser = udp::Header::parser();
    parser.step(Time(0), &mut Piece::new(first));
    match parser.next() {
        Some(Ok(Fed::Last(found))) => Ok(found),
        Some(Ok(Fed::More(_))) => Err(DropReason::Short),
        Some(Err(_)) => Err(DropReason::BadLength),
        None => Err(DropReason::Short),
    }
}

impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Udp<P, B, N, M> {
    /// An engine with no bindings, or `None` when the settings are not
    /// valid: the ephemeral range must lie in 1024..65535 and be ordered,
    /// a binding must hold at least one ICMP error report, and its
    /// receive buffer and reports must fit its `M` rows (every datagram
    /// takes at least 8 octets of the buffer).
    pub fn new(config: Config, ip: P) -> Option<Self> {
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
        Some(Self {
            ip,
            config,
            bindings: Table::new(),
            inboxes: core::array::from_fn(|_| Queue::new()),
            answer: None,
            pending: None,
            report: None,
            report_turn: false,
            drops: [0; 14],
        })
    }

    /// How many discards were counted under `reason`, modulo 2^64.
    pub fn drops(&self, reason: DropReason) -> u64 {
        self.drops[reason.index()]
    }

    fn drop(&mut self, reason: DropReason) {
        let at = reason.index();
        self.drops[at] = self.drops[at].wrapping_add(1);
    }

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
            Some(Request::Advise(_)) => true,
            None => true,
        };
        if kept {
            return;
        }
        self.pending = None;
        self.drop(DropReason::SourceWithdrawn);
    }

    /// Whether a command can be taken: none waits, and no answer waits.
    fn user_room(&self) -> bool {
        if self.pending.is_some() {
            return false;
        }
        self.answer.is_none()
    }

    /// Demultiplexing: an exact binding first, then a wildcard (RFC 768
    /// Fields).
    fn lookup(&self, address: &Address, port: u16) -> Option<usize> {
        let exact = Exact(Binding {
            address: Some(*address),
            port,
        });
        match self.bindings.find(&exact) {
            Some(at) => Some(at),
            None => self.bindings.find(&Exact(Binding {
                address: None,
                port,
            })),
        }
    }

    /// Validation of a datagram from IP, with the first failing reason.
    fn validate(&self, p: &Datagram<B>) -> Result<udp::Header, DropReason> {
        if !same_family(&p.source, &p.destination) {
            return Err(DropReason::FamilyMismatch);
        }
        if p.source.is_group() {
            return Err(DropReason::InvalidSource);
        }
        let bytes = p.bytes.as_ref();
        let found = header(bytes)?;
        let length = usize::from(found.length);
        if bytes.len() < length {
            return Err(DropReason::BadLength);
        }
        if found.checksum == 0 {
            if !p.source.is_v4() {
                return Err(DropReason::Ipv6ZeroChecksum);
            }
            if self.config.require_checksum {
                return Err(DropReason::NoChecksum);
            }
            return Ok(found);
        }
        let data = &bytes[HEADER_LEN..length];
        let ports = (found.source, found.destination);
        if checksum(
            &p.source,
            &p.destination,
            ports,
            found.length,
            found.checksum,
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
    /// where IP forbids it.
    fn unreachable(&mut self, p: Datagram<B>) {
        if !self.config.report_unreachable {
            return self.drop(DropReason::NoPort);
        }
        if !p.reply_allowed {
            return self.drop(DropReason::NoPort);
        }
        if p.destination.is_group() {
            return self.drop(DropReason::NoPort);
        }
        if p.directed_broadcast {
            return self.drop(DropReason::NoPort);
        }
        if self.report.is_some() {
            return self.drop(DropReason::ReportWaiting);
        }
        self.report = Some(p);
    }

    fn receive(&mut self, p: Datagram<B>) {
        let found = match self.validate(&p) {
            Ok(found) => found,
            Err(reason) => return self.drop(reason),
        };
        let at = match self.lookup(&p.specific_destination, found.destination) {
            Some(at) => at,
            None => return self.unreachable(p),
        };
        let length = usize::from(found.length);
        let receive_buffer = self.config.receive_buffer;
        let used = match self.bindings.get(at) {
            Some(counts) => counts.used,
            None => return,
        };
        if receive_buffer - used < length {
            return self.drop(DropReason::Full);
        }
        let received = Received {
            source: p.source,
            source_port: found.source,
            destination: p.destination,
            specific_destination: p.specific_destination,
            destination_port: found.destination,
            bytes: p.bytes,
            data: Span {
                start: HEADER_LEN,
                end: length,
            },
            options: p.options,
            tos: p.tos,
            checksummed: found.checksum != 0,
        };
        match self.inboxes[at].push(Delivery::Datagram(received)) {
            Ok(()) => {
                if let Some(counts) = self.bindings.get_mut(at) {
                    counts.used += length;
                }
            }
            Err(_) => self.drop(DropReason::Full),
        }
    }

    /// RFC 1122 4.1.3.3: an ICMP error goes up to the endpoint that sent the
    /// original datagram. Reports have their own room, so unread datagrams
    /// never block one. RFC 6633 5: Source Quench is discarded.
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
        let at = match self.lookup(&e.local_address, local_port) {
            Some(at) => at,
            None => return self.drop(DropReason::IcmpNoPort),
        };
        let report_capacity = self.config.report_capacity;
        let reports = match self.bindings.get(at) {
            Some(counts) => counts.reports,
            None => return,
        };
        if reports >= report_capacity {
            return self.drop(DropReason::Full);
        }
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
            }
            Err(_) => self.drop(DropReason::Full),
        }
    }

    fn ip_input(&mut self, input: IpInput<B>) {
        match input {
            IpInput::Datagram(p) => self.receive(p),
            IpInput::Icmp(e) => self.receive_icmp(e),
        }
    }

    /// Whether `b` overlaps a bound endpoint.
    fn conflicts(&self, b: Binding) -> bool {
        self.bindings.find(&Overlapping(b)).is_some()
    }

    /// The first ephemeral port free for `address`.
    fn ephemeral(&self, address: Option<Address>) -> Option<u16> {
        let mut port = self.config.ephemeral_low;
        loop {
            if !self.conflicts(Binding { address, port }) {
                return Some(port);
            }
            if port >= self.config.ephemeral_high {
                return None;
            }
            port += 1;
        }
    }

    /// A named address that is not one of this host's.
    fn foreign(&self, address: &Option<Address>) -> bool {
        match address {
            Some(a) => !self.ip.is_local(a),
            None => false,
        }
    }

    /// A named port is granted exactly when free; port 0 gets the first
    /// free ephemeral port.
    fn bind_result(&self, address: Option<Address>, port: u16) -> Result<Binding, BindError> {
        if self.foreign(&address) {
            return Err(BindError::AddressNotLocal);
        }
        if port != 0 {
            let wanted = Binding { address, port };
            if self.conflicts(wanted) {
                return Err(BindError::InUse);
            }
            return Ok(wanted);
        }
        match self.ephemeral(address) {
            Some(port) => Ok(Binding { address, port }),
            None => Err(BindError::NoEphemeral),
        }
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
                    Err(_) => Err(BindError::NoRoom),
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

    /// Unbinding discards what the binding still holds, in place.
    fn unbind(&mut self, b: Binding) {
        if let Some(at) = self.bindings.find(&Exact(b)) {
            let _ = self.bindings.remove(at);
            clear(&mut self.inboxes[at]);
        }
    }

    /// The source address a send names: the binding's when it names one (a
    /// send naming another is refused), else the one the send names.
    fn named_source(c: &Send<B>) -> Result<Option<Address>, SendError> {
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
    /// 1122 4.1.3.6); an unspecified one is IP's GET_SRCADDR (4.1.3.5).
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
    /// destination's family, and fits MMS_S (RFC 791 3.1, RFC 8200 3, RFC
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
        if self.bindings.find(&Exact(c.binding)).is_none() {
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
        let found = udp::Header {
            source: c.binding.port,
            destination: c.destination_port,
            length,
            checksum: field,
        };
        let mut out = [0; HEADER_LEN];
        if let Ok(mut emitter) = udp::Header::emitter(&found, &[]) {
            let _ = emitter.emit(&mut out);
        }
        out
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
                id: c.id,
                dont_fragment: c.dont_fragment,
            }));
        }
        self.answer = Some(Answer::Sent(result));
    }

    /// RFC 1122 4.1.4: GET_MAXSIZES in UDP payload octets, capped by the
    /// length fields.
    #[expect(
        clippy::implicit_saturating_sub,
        reason = "Aeneas's library has no theorem for saturating_sub; the two cases are proved as written"
    )]
    fn max_payload(v4: bool, size: usize) -> usize {
        let field: usize = if v4 { 65535 - 20 } else { 65535 };
        let capped = if size < field { size } else { field };
        if capped < HEADER_LEN {
            0
        } else {
            capped - HEADER_LEN
        }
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

    /// The next delivery for binding `b`, in arrival order.
    #[expect(
        clippy::question_mark,
        reason = "Aeneas has no model of the ? operator on Option"
    )]
    pub fn read(&mut self, b: &Binding) -> Option<Delivery<B>> {
        let Some(at) = self.bindings.find(&Exact(*b)) else {
            return None;
        };
        let Some(delivery) = self.inboxes[at].pop() else {
            return None;
        };
        if let Some(counts) = self.bindings.get_mut(at) {
            match &delivery {
                Delivery::Datagram(r) => counts.used -= r.data.end - r.data.start + HEADER_LEN,
                Delivery::IcmpError(_) => counts.reports -= 1,
            }
        }
        Some(delivery)
    }
}

/// Datagrams and ICMP errors from IP. A datagram engine takes every input:
/// what it cannot keep it drops and counts.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> SM<IpInput<B>> for Udp<P, B, N, M> {
    fn step<I: Source<IpInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut took = false;
        while let Some(input) = inputs.next() {
            self.ip_input(input);
            took = true;
        }
        if took { Some(now) } else { None }
    }
}

/// Commands from applications, one at a time: a command is taken only when
/// no command and no answer waits.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> SM<Command<B>> for Udp<P, B, N, M> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if !self.user_room() {
            return None;
        }
        match inputs.next() {
            Some(command) => {
                self.command(command);
                Some(now)
            }
            None => None,
        }
    }
}

/// The answer to the last command.
impl<P, B, const N: usize, const M: usize> Source<Answer> for Udp<P, B, N, M> {
    fn next(&mut self) -> Option<Answer> {
        self.answer.take()
    }
}

/// What goes to IP. A waiting request and a Port Unreachable report take
/// turns, so neither starves the other.
impl<P, B, const N: usize, const M: usize> Source<IpOutput<B>> for Udp<P, B, N, M> {
    fn next(&mut self) -> Option<IpOutput<B>> {
        let report_first = self.report_turn | self.pending.is_none();
        if report_first && let Some(r) = self.report.take() {
            self.report_turn = false;
            return Some(IpOutput::PortUnreachable(r));
        }
        match self.pending.take() {
            Some(Request::Send(o)) => {
                self.report_turn = true;
                Some(IpOutput::Send(o))
            }
            Some(Request::Advise(a)) => {
                self.report_turn = true;
                Some(IpOutput::Advise(a))
            }
            None => None,
        }
    }
}

#[cfg(test)]
mod tests;
