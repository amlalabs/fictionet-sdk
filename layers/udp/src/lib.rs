#![no_std]
#![allow(
    clippy::expl_impl_clone_on_copy,
    reason = "A derived clone of a type with an Option field calls Option's clone, which Aeneas leaves as an axiom."
)]
//! UDP (RFC 768, RFC 1122 section 4.1, RFC 8200 section 8.1) as one layer
//! of Fictionet's fused stack.
//!
//! The layer is the host's datagram sockets. A datagram from IP is checked
//! where it lies (`fictionet_proto_udp::datagram`, proved against
//! `rfc/udp`), and its data copied into the receive queue of the socket
//! bound to its port; a datagram from a source no host sends from is
//! dropped, and one for no socket is refused, for IP to answer with Port
//! Unreachable, unless no ICMP error may be sent about it. A socket's
//! queued datagram goes down written in place behind IP's header, unless
//! UDP may not send it: then it is dropped.

mod memory;

pub use memory::{Arenas, Config, Layout, Memory, layout, queues_fit};

use fictionet_core::Address;
use fictionet_core::layer::Rows;
use fictionet_core::layer::{Arrival, Header, Holds, Layer, NoUnit, Pulled, Sending, Takes};
use fictionet_interface_datagrams::{
    Control, Datagram, IcmpMessage, IpSend, LinkCast, PortUnreachable, SendRefusal, Specific,
    TransportError, Up, Upward, length,
};
use fictionet_interface_datagrams_with_ports::{
    BindOutcome, BindRefusal, BindRequest, Delivered, FromUdp, Held, IpAddrs, ReceivePort,
    RecvError, ToUdp,
};

/// What IP hands UDP: a datagram in the packet it came in, or an ICMP
/// error.
pub type FromIp<'a> = Up<Datagram<&'a [u8]>, TransportError<&'a [u8], IcmpMessage>>;

/// UDP's SEND to IP, the datagram written in place behind IP's header: the
/// record carries the datagram's length (RFC 1122 3.4 SEND's `len`).
pub type ToIp = IpSend<u32, ()>;

/// What UDP gives the layer above (`interfaces/datagrams-with-ports`),
/// each port named by its row. The rows' calls carry it today; nothing
/// goes up through the trait.
pub type ToUser<'a> = FromUdp<usize, &'a [u8], IcmpMessage>;

/// What the layer above asks of UDP (`interfaces/datagrams-with-ports`).
/// The rows take it as calls today.
pub type FromUser = ToUdp<usize, ()>;

/// What a receive operation gives the application: `FromUdp` with each
/// octets field the number of its octets, copied in field order into the
/// application's buffer.
pub type ToUserCopied = FromUdp<usize, usize, IcmpMessage>;
use fictionet_proto_udp::datagram::{self, Checksum};

/// UDP's header.
pub const HEADER: usize = 8;
/// UDP's protocol number.
pub const PROTOCOL: u8 = 17;
/// The largest UDP datagram IPv4 carries with no options: the Total Length
/// field's 65,535 octets less the 20-octet header (RFC 791 section 3.1).
pub const LENGTH4_MAX: usize = 65_515;
/// The largest UDP datagram IPv6 carries: the Payload Length field's 65,535
/// octets (RFC 8200 section 3).
pub const LENGTH6_MAX: usize = 65_535;

/// Whether a received datagram carried a checksum (`Udp.Delivered.checksummed`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checksummed {
    /// Its Checksum field was nonzero, and checked.
    Checked,
    /// Its Checksum field was zero: "the transmitter generated no checksum"
    /// (RFC 768).
    Absent,
}

/// An ICMP error queued for a socket: the `TransportError` record IP handed
/// up (`interfaces/datagrams`).
///
/// Its octets are kept in the entry's run in field order: the ICMP message's IP header (`header` octets), the ICMP message
/// (`bytes` octets), the quoted original header (`original` octets), then
/// the quoted octets after it (the rest).
#[derive(Copy, Debug)]
pub struct Reported {
    /// The octets of `control.header`.
    pub header: usize,
    /// The octets of `control.bytes`.
    pub bytes: usize,
    /// The octets of `original_header`.
    pub original: usize,
    /// `control.hop_limit`.
    pub hop_limit: u8,
    /// `control.fragment_header`.
    pub fragment_header: bool,
    /// `control.spec_dest`.
    pub specific: Option<Address>,
    /// `protocol`.
    pub protocol: u8,
    /// `message`.
    pub message: IcmpMessage,
}

/// What a queue entry holds.
#[derive(Copy, Debug)]
pub enum Entry {
    /// A datagram to send.
    Outbound,
    /// A received datagram, its IP options (`options` octets) in front of
    /// its data in the run: what RECV passes up with it (RFC 1122 3.4,
    /// 4.1.3.2, 4.1.3.5).
    Datagram {
        /// The specific destination, `None` when the arrival interface has
        /// no address (RFC 1122 3.2.1.3, 4.1.3.5).
        specific: Option<Address>,
        /// Whether it carried a checksum.
        checksummed: Checksummed,
        /// The octets of IP options in front of the data.
        options: usize,
    },
    /// An ICMP error about a datagram the socket sent (RFC 1122 4.1.3.3).
    Error(Reported),
}

/// One entry in a queue: the other end, and where its octets lie.
#[derive(Copy, Debug)]
pub struct Meta {
    /// This host's address: the destination in the IP header of a
    /// received datagram, the source of one to send (unspecified, all
    /// zeros, for the interface's first of the family), the destination of
    /// an ICMP error's message.
    pub local: Address,
    /// The other end's address; the source of an ICMP error's message.
    pub remote: Address,
    /// The other end's port.
    pub port: u16,
    /// Where its octets start in the queue's octets.
    pub offset: usize,
    /// How many octets.
    pub len: usize,
    /// What it holds.
    pub entry: Entry,
}

impl Meta {
    /// An empty entry.
    pub const EMPTY: Self = Self {
        local: Address::V4([0; 4]),
        remote: Address::V4([0; 4]),
        port: 0,
        offset: 0,
        len: 0,
        entry: Entry::Outbound,
    };

    /// The octets of IP options in front of its data.
    #[must_use]
    pub const fn options(&self) -> usize {
        match self.entry {
            Entry::Datagram { options, .. } => options,
            _ => 0,
        }
    }
}

// Clones written out as copies: a derived clone would call `Option`'s
// clone, which Aeneas's library leaves as an axiom.

impl Clone for Reported {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for Entry {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for Meta {
    fn clone(&self) -> Self {
        *self
    }
}

/// A queue of datagrams: their entries in a ring of `M`, their data, each
/// in one run, in a ring of octets `P`.
pub struct Queue<M, P> {
    /// The entries.
    pub meta: M,
    /// The data.
    pub payload: P,
    /// Where the first entry lies.
    pub start: usize,
    /// How many entries.
    pub len: usize,
    /// Where the next datagram's data goes.
    pub tail: usize,
}

impl<M: AsRef<[Meta]> + AsMut<[Meta]>, P: AsRef<[u8]> + AsMut<[u8]>> Queue<M, P> {
    /// An empty queue on `meta` and `payload`.
    pub const fn new(meta: M, payload: P) -> Self {
        Self {
            meta,
            payload,
            start: 0,
            len: 0,
            tail: 0,
        }
    }

    /// Where data of `len` octets can go, in one run, or `None` when the
    /// queue has no room for it.
    #[must_use]
    pub fn place(&self, len: usize) -> Option<usize> {
        let capacity = self.payload.as_ref().len();
        let entries = self.meta.as_ref().len();
        if self.len == entries {
            return None;
        }
        if self.len == 0 {
            return if len <= capacity { Some(0) } else { None };
        }
        let head = self.meta.as_ref()[self.start].offset;
        if self.tail > head {
            if self.tail + len <= capacity {
                return Some(self.tail);
            }
            return if len < head { Some(0) } else { None };
        }
        if self.tail + len < head {
            Some(self.tail)
        } else {
            None
        }
    }

    /// Appends a datagram whose data is `data`. Answers whether there was
    /// room.
    pub fn push(&mut self, local: Address, remote: Address, port: u16, data: &[u8]) -> bool {
        let Some(at) = self.reserve(local, remote, port, data.len()) else {
            return false;
        };
        self.payload.as_mut()[at..at + data.len()].copy_from_slice(data);
        true
    }

    /// Appends a datagram of `len` octets whose data is written in place
    /// after: answers where it lies, or `None` when there is no room.
    pub fn reserve(
        &mut self,
        local: Address,
        remote: Address,
        port: u16,
        len: usize,
    ) -> Option<usize> {
        let Some(at) = self.place(len) else {
            return None;
        };
        let entries = self.meta.as_ref().len();
        let slot = (self.start + self.len) % entries;
        self.meta.as_mut()[slot] = Meta {
            local,
            remote,
            port,
            offset: at,
            len,
            entry: Entry::Outbound,
        };
        self.len += 1;
        self.tail = at + len;
        Some(at)
    }

    /// Shortens the last datagram appended to `len` octets, at most its
    /// length.
    pub fn shorten_last(&mut self, len: usize) {
        if self.len == 0 {
            return;
        }
        let entries = self.meta.as_ref().len();
        let slot = (self.start + self.len - 1) % entries;
        let m = self.meta.as_ref()[slot];
        if len < m.len {
            self.meta.as_mut()[slot].len = len;
            self.tail = m.offset + len;
        }
    }

    /// The data of the entry `m`: where it lies in the queue's octets,
    /// past a received datagram's IP options.
    #[must_use]
    pub fn data(&self, m: &Meta) -> &[u8] {
        let options = m.options();
        if options > m.len {
            return &[];
        }
        &self.payload.as_ref()[m.offset + options..m.offset + m.len]
    }

    /// The octets of every datagram held.
    #[must_use]
    pub fn octets(&self) -> usize {
        let entries = self.meta.as_ref().len();
        let mut total = 0;
        let mut seen = 0;
        while seen < self.len {
            total += self.meta.as_ref()[(self.start + seen) % entries].len;
            seen += 1;
        }
        total
    }

    /// Appends the entry `m` (its `offset` and `len` set here) whose run is
    /// the octets of the four parts, one after another. Answers
    /// whether there was room.
    pub fn push_parts(
        &mut self,
        m: Meta,
        first: &[u8],
        second: &[u8],
        third: &[u8],
        fourth: &[u8],
    ) -> bool {
        let capacity = self.payload.as_ref().len();
        let Some(len) = total(
            capacity,
            first.len(),
            second.len(),
            third.len(),
            fourth.len(),
        ) else {
            return false;
        };
        let Some(at) = self.place(len) else {
            return false;
        };
        let mut next = self.put(at, first);
        next = self.put(next, second);
        next = self.put(next, third);
        next = self.put(next, fourth);
        let entries = self.meta.as_ref().len();
        let slot = (self.start + self.len) % entries;
        self.meta.as_mut()[slot] = Meta {
            offset: at,
            len,
            ..m
        };
        self.len += 1;
        self.tail = next;
        true
    }

    /// Copies `part` to `at` in the octets, where `place` found room for
    /// it; answers where the next part goes.
    fn put(&mut self, at: usize, part: &[u8]) -> usize {
        if part.is_empty() {
            return at;
        }
        let end = at + part.len();
        self.payload.as_mut()[at..end].copy_from_slice(part);
        end
    }

    /// The first datagram's entry.
    #[must_use]
    pub fn front(&self) -> Option<Meta> {
        if self.len == 0 {
            return None;
        }
        Some(self.meta.as_ref()[self.start])
    }

    /// The first datagram's data: its run past any IP options.
    #[must_use]
    pub fn front_data(&self) -> &[u8] {
        if self.len == 0 {
            return &[];
        }
        let m = self.meta.as_ref()[self.start];
        let options = m.options();
        if options > m.len {
            return &[];
        }
        &self.payload.as_ref()[m.offset + options..m.offset + m.len]
    }

    /// The first entry's whole run: a received datagram's IP options then
    /// its data, or an ICMP error's octets.
    #[must_use]
    pub fn front_run(&self) -> &[u8] {
        if self.len == 0 {
            return &[];
        }
        let m = self.meta.as_ref()[self.start];
        &self.payload.as_ref()[m.offset..m.offset + m.len]
    }

    /// Drops the first datagram.
    pub fn pop(&mut self) {
        if self.len == 0 {
            return;
        }
        let entries = self.meta.as_ref().len();
        self.start = (self.start + 1) % entries;
        self.len -= 1;
        if self.len == 0 {
            self.start = 0;
            self.tail = 0;
        }
    }

    /// Empties the queue.
    pub const fn clear(&mut self) {
        self.start = 0;
        self.len = 0;
        self.tail = 0;
    }
}

/// `a + b + c + d`, when it is at most `capacity`.
const fn total(capacity: usize, a: usize, b: usize, c: usize, d: usize) -> Option<usize> {
    if a > capacity {
        return None;
    }
    let mut sum = a;
    if b > capacity - sum {
        return None;
    }
    sum += b;
    if c > capacity - sum {
        return None;
    }
    sum += c;
    if d > capacity - sum {
        return None;
    }
    Some(sum + d)
}

/// One socket: the port it is bound to (zero for none), the local address
/// it is bound to (`None` for every one), and its two queues.
pub struct Socket<M, P> {
    /// The local port; zero when not bound.
    pub port: u16,
    /// The local address it takes datagrams for, or every one.
    pub address: Option<Address>,
    /// The only remote address and port it takes datagrams from, if any
    /// (RFC 8085 5.1).
    pub remote: Option<(Address, u16)>,
    /// Datagrams received.
    pub rx: Queue<M, P>,
    /// Datagrams to send.
    pub tx: Queue<M, P>,
}

impl<M: AsRef<[Meta]> + AsMut<[Meta]>, P: AsRef<[u8]> + AsMut<[u8]>> Socket<M, P> {
    /// The receive port the socket is: its address (or every one), port,
    /// and the remote it filters on, if any.
    #[must_use]
    pub const fn receive_port(&self) -> ReceivePort {
        ReceivePort {
            address: self.address,
            port: self.port,
            remote: self.remote,
        }
    }

    /// Makes the socket the receive port `req` asks for (RFC 768 User
    /// Interface: "the creation of new receive ports"; RFC 1122 4.1.5:
    /// "Applic layer can specify Local IP addr", "Applic layer specify wild
    /// Local IP addr"). Refused for port zero (RFC 8085 5.1: "A UDP
    /// receiver SHOULD NOT bind to port zero"; no ephemeral port is
    /// selected). A remote it names is the only one the socket takes
    /// datagrams from (RFC 8085 5.1).
    pub const fn bind(&mut self, req: &BindRequest) -> BindOutcome {
        if req.port == 0 {
            return BindOutcome::Refused(BindRefusal::PortZero);
        }
        self.port = req.port;
        self.address = req.address;
        self.remote = req.remote;
        BindOutcome::Bound(self.receive_port())
    }

    /// Closes the receive port: unbinds it, and discards what it holds and
    /// what it has queued to send.
    pub const fn close(&mut self) {
        self.port = 0;
        self.address = None;
        self.remote = None;
        self.rx.clear();
        self.tx.clear();
    }

    /// A receive operation on the receive port (RFC 768 User Interface:
    /// "receive operations on the receive ports that return the data octets
    /// and an indication of source port and source address"; RFC 1122 3.4
    /// RECV and 4.1.4): the oldest entry it holds, taken, its octets copied
    /// to the front of `out` in the order of the record's fields: a
    /// datagram's data then its IP options (`Held`), an ICMP error's
    /// `control.header`, `control.bytes`, `original_header` and `quoted`
    /// (`TransportError`). Each octets field of the record is its length.
    /// `handle` names the receive port in the answer. `None`, with nothing
    /// taken, when `out` is too short for the oldest entry.
    pub fn receive(&mut self, handle: usize, out: &mut [u8]) -> Option<ToUserCopied> {
        let Some(m) = self.rx.front() else {
            return Some(FromUdp::Received { handle, held: None });
        };
        if m.len > out.len() {
            return None;
        }
        let up = self.copied(handle, &m);
        let run = self.rx.front_run();
        let options = m.options();
        if options > run.len() {
            return None;
        }
        let data = run.len() - options;
        out[..data].copy_from_slice(&run[options..]);
        out[data..run.len()].copy_from_slice(&run[..options]);
        self.rx.pop();
        Some(up)
    }

    /// The answer a receive operation gives for the entry `m`.
    const fn copied(&self, handle: usize, m: &Meta) -> ToUserCopied {
        let port = self.receive_port();
        match m.entry {
            Entry::Error(r) => FromUdp::Icmp {
                handle,
                port,
                e: TransportError {
                    control: Control {
                        source: m.remote,
                        destination: m.local,
                        hop_limit: r.hop_limit,
                        fragment_header: r.fragment_header,
                        header: r.header,
                        spec_dest: r.specific,
                        bytes: r.bytes,
                    },
                    protocol: r.protocol,
                    original_header: r.original,
                    quoted: m.len - r.header - r.bytes - r.original,
                    message: r.message,
                },
            },
            Entry::Datagram {
                specific,
                checksummed,
                options,
            } => FromUdp::Received {
                handle,
                held: Some(Held {
                    port,
                    datagram: Delivered {
                        src_port: if m.port == 0 { None } else { Some(m.port) },
                        dst_port: self.port,
                        data: m.len - options,
                        addrs: IpAddrs {
                            src: m.remote,
                            dst: m.local,
                        },
                        checksummed: matches!(checksummed, Checksummed::Checked),
                        specific_destination: specific,
                    },
                    options,
                    tos: None,
                }),
            },
            Entry::Outbound => FromUdp::Received { handle, held: None },
        }
    }
}

/// Whether the datagram to `destination` is for a socket bound to
/// `address`: any address, or the same one. For a datagram to a multicast
/// group or a broadcast address, `destination` is the specific destination
/// IP hands up with it, the host's equivalent address (RFC 1122 section
/// 3.2.1.3; `rfc/udp`'s `ReceivePort.Receives`; see `takes`).
const fn bound_to(address: Option<Address>, destination: &Address) -> bool {
    match (address, destination) {
        (None, _) => true,
        (Some(Address::V4(a)), Address::V4(d)) => {
            (a[0] == d[0]) & (a[1] == d[1]) & (a[2] == d[2]) & (a[3] == d[3])
        }
        (Some(Address::V6(a)), Address::V6(d)) => u128::from_be_bytes(a) == u128::from_be_bytes(*d),
        _ => false,
    }
}

/// A datagram's two addresses as `fictionet_proto_udp` reads them; `None`
/// for two of different families.
const fn udp_addresses(source: &Address, destination: &Address) -> Option<datagram::Addresses> {
    match (*source, *destination) {
        (Address::V4(source), Address::V4(destination)) => Some(datagram::Addresses::V4 {
            source,
            destination,
        }),
        (Address::V6(source), Address::V6(destination)) => Some(datagram::Addresses::V6 {
            source,
            destination,
        }),
        _ => None,
    }
}

/// The UDP layer: the sockets, and which one sends first, in the arenas
/// `M` names.
pub struct Udp<M: Memory> {
    /// The sockets.
    pub rows: M::Rows,
    /// The socket a send looks at first.
    pub turn: usize,
    /// The socket `prepare` chose.
    pub chosen: usize,
    /// The source address of an IPv4 datagram queued with none: the
    /// interface's (RFC 1122 section 4.1.3.4: the source is IP's choice
    /// when the application gives none).
    pub source4: u32,
    /// The same for IPv6.
    pub source6: u128,
    /// The largest datagram, header included, IP sends whole to an IPv4
    /// destination: `MMS_S` (RFC 1122 section 3.3.3: a host that does not
    /// fragment sends no larger one).
    pub size4_max: usize,
    /// The same for an IPv6 destination.
    pub size6_max: usize,
}

impl<M: Memory> Udp<M> {
    /// The layer for `config` on the arenas `arenas`; `None` when an arena
    /// is smaller than `layout(config)` says.
    #[must_use]
    pub fn new(config: &Config, arenas: Arenas<M>) -> Option<Self> {
        let need = layout(config);
        if arenas.rows.count() < need.rows {
            return None;
        }
        if !queues_fit(&arenas.rows, &need) {
            return None;
        }
        Some(Self {
            rows: arenas.rows,
            turn: 0,
            chosen: usize::MAX,
            source4: 0,
            source6: 0,
            size4_max: 0,
            size6_max: 0,
        })
    }
}

/// `local`, or the interface's address of its family (`source4`,
/// `source6`) when it is unspecified.
const fn resolved(local: Address, source4: u32, source6: u128) -> Address {
    match local {
        Address::V4(a) => {
            if u32::from_be_bytes(a) == 0 {
                Address::v4(source4)
            } else {
                local
            }
        }
        Address::V6(a) => {
            if u128::from_be_bytes(a) == 0 {
                Address::v6(source6)
            } else {
                local
            }
        }
    }
}

/// Whether a datagram's checksum checks: zero is no checksum, which IPv4
/// allows and IPv6 does not (RFC 768, RFC 8200 section 8.1).
fn checksum_ok(source: &Address, destination: &Address, octets: &[u8]) -> bool {
    let field = (u16::from(octets[6]) << 8) | u16::from(octets[7]);
    if field == 0 {
        return matches!(destination, Address::V4(_));
    }
    match udp_addresses(source, destination) {
        Some(a) => datagram::verify(&a, octets),
        None => false,
    }
}

/// Whether an IPv4 address is a group address: multicast, class D (RFC
/// 1122 section 3.2.1.3), or the limited broadcast.
const fn group4(a: u32) -> bool {
    ((a >> 28) == 0xe) | (a == u32::MAX)
}

/// Whether an IPv6 address is multicast (RFC 4291 section 2.7).
const fn group6(a: u128) -> bool {
    (a >> 120) == 0xff
}

/// Whether a datagram's source is invalid (RFC 1122 sections 4.1.3.6 and
/// 3.2.1.3; RFC 4291 sections 2.5.3 and 2.7): a broadcast or multicast
/// address, an IPv4 directed broadcast (IP's verdict), or a loopback
/// address from outside the host. Such a datagram is dropped.
const fn source_invalid(source: &Address, d: Datagram<&[u8]>) -> bool {
    match *source {
        Address::V4(a) => {
            let n = u32::from_be_bytes(a);
            group4(n) | d.source_directed_broadcast | (d.from_outside & ((n >> 24) == 127))
        }
        Address::V6(a) => {
            let n = u128::from_be_bytes(a);
            group6(n) | (d.from_outside & (n == 1))
        }
    }
}

/// Whether the source names no single host (RFC 1122 section 3.2.2: "a
/// zero address, a loopback address, a broadcast address, a multicast
/// address, or a Class E address"; RFC 4443 section 2.4 (e.6): the
/// unspecified address, a multicast address, or an anycast address).
const fn not_single_host(source: &Address, d: Datagram<&[u8]>) -> bool {
    match *source {
        Address::V4(a) => {
            let n = u32::from_be_bytes(a);
            (n == 0)
                | ((n >> 24) == 127)
                | group4(n)
                | d.source_directed_broadcast
                | ((n >> 28) == 0xf)
        }
        Address::V6(a) => {
            let n = u128::from_be_bytes(a);
            (n == 0) | group6(n) | d.source_anycast
        }
    }
}

/// Whether no ICMP error may be sent about a datagram (RFC 1122 section
/// 3.2.2; RFC 4443 section 2.4 (e)): it went to a broadcast or multicast
/// address, or a directed broadcast, came as a link-layer broadcast or
/// multicast, or came from an address that names no single host.
const fn unanswerable(source: &Address, destination: &Address, d: Datagram<&[u8]>) -> bool {
    let group = match *destination {
        Address::V4(a) => group4(u32::from_be_bytes(a)),
        Address::V6(a) => group6(u128::from_be_bytes(a)),
    };
    let link = !matches!(d.link, LinkCast::Unicast);
    group | d.directed_broadcast | link | not_single_host(source, d)
}

/// Octet `at` of `p`, zero past its end.
const fn octet(p: &[u8], at: usize) -> u8 {
    if at < p.len() { p[at] } else { 0 }
}

/// The source address in a quoted original IP header: octets 12 to 15 of
/// an IPv4 header (RFC 791 3.1), 8 to 23 of an IPv6 header (RFC 8200 3);
/// `None` when the header is shorter.
const fn quoted_source(v4: bool, h: &[u8]) -> Option<Address> {
    if v4 {
        if h.len() < 20 {
            return None;
        }
        return Some(Address::V4([h[12], h[13], h[14], h[15]]));
    }
    if h.len() < 40 {
        return None;
    }
    let mut a = [0u8; 16];
    let mut i = 0;
    while i < 16 {
        a[i] = h[8 + i];
        i += 1;
    }
    Some(Address::V6(a))
}

/// Whether a quoted UDP header has a zero Checksum field (RFC 768: "An all
/// zero transmitted checksum value means that the transmitter generated no
/// checksum").
const fn zero_checksum(quoted: &[u8]) -> bool {
    if quoted.len() < 8 {
        return false;
    }
    (quoted[6] == 0) & (quoted[7] == 0)
}

/// Whether a datagram carried a checksum: its Checksum field is not zero.
const fn checksummed(octets: &[u8]) -> Checksummed {
    if (octets[6] == 0) & (octets[7] == 0) {
        Checksummed::Absent
    } else {
        Checksummed::Checked
    }
}

/// The IP options of a datagram, read in its packet: the IPv4 options area
/// past the 20-octet header, or the IPv6 extension headers past the
/// 40-octet header, up to the datagram (RFC 1122 3.4: "The parameter opt
/// contains all the IP options received in the datagram").
fn options_in(d: Datagram<&[u8]>) -> &[u8] {
    let packet = d.packet;
    let fixed = if (octet(packet, 0) >> 4) == 6 { 40 } else { 20 };
    let start = d.start as usize;
    if (fixed > start) | (start > packet.len()) {
        return &packet[..0];
    }
    &packet[fixed..start]
}

/// A datagram's specific destination as IP hands it up (RFC 1122 section
/// 3.2.1.3): its destination, the host's own IPv4 address for a broadcast
/// or multicast destination, or `None` when the arrival interface has no
/// address.
const fn specific(destination: &Address, d: Datagram<&[u8]>) -> Option<Address> {
    match d.specific {
        Specific::Destination => Some(*destination),
        Specific::Own4(a) => Some(Address::V4(a)),
        Specific::Unknown => None,
    }
}

/// Whether a socket bound to `address` takes a datagram whose specific
/// destination is `specific`'s: any address takes every one, a named
/// address only its own.
const fn takes(address: Option<Address>, specific: Option<Address>) -> bool {
    match (address, specific) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(_), Some(d)) => bound_to(address, &d),
    }
}

/// Whether a socket that filters on `remote` takes a datagram from
/// `source`, port `source_port`: it names none, or that address and that
/// port, which a datagram with a zero Source Port has not (RFC 768: "If not
/// used, a value of zero is inserted"; `Udp.Host.ReceivePort.FromRemote`).
const fn from_remote(remote: Option<(Address, u16)>, source: &Address, source_port: u16) -> bool {
    match remote {
        None => true,
        Some((a, port)) => (port == source_port) & (source_port != 0) & bound_to(Some(a), source),
    }
}

/// Whether UDP may send a datagram queued from `local` to `remote` from
/// the interface addresses `source4` and `source6`: the two are of one
/// family, and the source, named or the interface's, is the interface's
/// address and that address is a host's (RFC 768; RFC 1122 sections
/// 4.1.3.6 and 3.2.1.3).
const fn source_ok(local: &Address, remote: &Address, source4: u32, source6: u128) -> bool {
    match (*local, *remote) {
        (Address::V4(a), Address::V4(_)) => {
            let n = u32::from_be_bytes(a);
            (source4 != 0) & !group4(source4) & ((n == 0) | (n == source4))
        }
        (Address::V6(a), Address::V6(_)) => {
            let n = u128::from_be_bytes(a);
            (source6 != 0) & !group6(source6) & ((n == 0) | (n == source6))
        }
        _ => false,
    }
}

/// Whether a datagram of `len` data octets fits: the UDP Length field and
/// IP's length field (`length_max`), and `size_max`, IP's `MMS_S` (RFC
/// 768; RFC 1122 section 3.3.3).
const fn fits(len: usize, length_max: usize, size_max: usize) -> bool {
    if len > length_max - HEADER {
        return false;
    }
    HEADER + len <= size_max
}

/// Whether a datagram of `len` data octets to `remote` fits (`fits`),
/// with `size4_max` or `size6_max` as its family's `MMS_S`.
const fn fits_family(remote: &Address, len: usize, size4_max: usize, size6_max: usize) -> bool {
    match *remote {
        Address::V4(_) => fits(len, LENGTH4_MAX, size4_max),
        Address::V6(_) => fits(len, LENGTH6_MAX, size6_max),
    }
}

/// The SEND of a datagram of `len` octets from `local` to `remote` (RFC
/// 1122 3.4, 4.1.4).
const fn send_of(local: Address, remote: Address, len: usize) -> ToIp {
    IpSend {
        source: local,
        destination: remote,
        protocol: PROTOCOL,
        tos: 0,
        hop_limit: None,
        dont_fragment: false,
        options: (),
        payload: length(len),
        receiver_limit: None,
        initializing: false,
    }
}

impl<M: Memory> Udp<M> {
    /// The socket bound to `port` that takes datagrams whose specific
    /// destination is `specific`'s from `source`, port `source_port`.
    fn find(
        &self,
        port: u16,
        specific: Option<Address>,
        source: &Address,
        source_port: u16,
    ) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && (s.port == port)
                    & (port != 0)
                    & takes(s.address, specific)
                    & from_remote(s.remote, source, source_port)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// A datagram from IP: checked where it lies in its packet, and its
    /// data queued for the socket bound to its port; refused when there is
    /// none (RFC 1122 4.1.3.1), unless no ICMP error may be sent about it.
    /// The entry keeps its IP options and specific destination (RFC 1122
    /// 4.1.3.2, 4.1.3.5).
    pub fn take<'a>(
        &mut self,
        d: Datagram<&'a [u8]>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        let (source, destination) = d.addresses();
        let bytes = d.datagram();
        let Ok(u) = datagram::read(bytes) else {
            return Arrival::Done;
        };
        let length = u.octets.len();
        if !checksum_ok(&source, &destination, &bytes[..length]) {
            return Arrival::Done;
        }
        if source_invalid(&source, d) {
            return Arrival::Done;
        }
        let source_port = u.header.source.get();
        let port = u.header.destination.get();
        let specific = specific(&destination, d);
        let Some(at) = self.find(port, specific, &source, source_port) else {
            if unanswerable(&source, &destination, d) {
                return Arrival::Done;
            }
            return Arrival::Refused(PortUnreachable { datagram: d });
        };
        let options = options_in(d);
        let entry = Entry::Datagram {
            specific,
            checksummed: checksummed(bytes),
            options: options.len(),
        };
        let m = Meta {
            local: destination,
            remote: source,
            port: source_port,
            offset: 0,
            len: 0,
            entry,
        };
        if let Some(s) = self.rows.row_mut(at) {
            let _ =
                s.rx.push_parts(m, options, &bytes[HEADER..length], &[], &[]);
        }
        Arrival::Done
    }

    /// An ICMP error IP handed up about a datagram a socket sent, its
    /// record carrying its octets (`control.header`, `control.bytes`,
    /// `original_header`, `quoted`): queued whole for that socket, to go up
    /// through its receive calls (RFC 1122 4.1.3.3: "UDP MUST pass to the
    /// application layer all ICMP error messages that it receives from the
    /// IP layer"; RFC 4443 2.4 (a)). Discarded when it is a Source Quench
    /// (RFC 6633 5), when no socket sent the quoted datagram, or when it
    /// reports a zero-checksum IPv6 datagram whose source is not this
    /// host's (RFC 6936 section 4, item 10).
    #[cold]
    #[inline(never)]
    pub fn report(&mut self, e: TransportError<&[u8], IcmpMessage>) {
        let header = e.control.header;
        let bytes = e.control.bytes;
        let original = e.original_header;
        let quoted = e.quoted;
        let v4 = matches!(e.control.source, Address::V4(_));
        if v4 & (octet(bytes, 0) == 4) {
            return;
        }
        let Some(source) = quoted_source(v4, original) else {
            return;
        };
        if quoted.len() < 4 {
            return;
        }
        let port = (u16::from(quoted[0]) << 8) | u16::from(quoted[1]);
        let Some(at) = self.sender(port, &source) else {
            return;
        };
        if !v4 & zero_checksum(quoted) & !self.own6(&source) {
            return;
        }
        let m = Meta {
            local: e.control.destination,
            remote: e.control.source,
            port: 0,
            offset: 0,
            len: 0,
            entry: Entry::Error(Reported {
                header: header.len(),
                bytes: bytes.len(),
                original: original.len(),
                hop_limit: e.control.hop_limit,
                fragment_header: e.control.fragment_header,
                specific: e.control.spec_dest,
                protocol: e.protocol,
                message: e.message,
            }),
        };
        if let Some(s) = self.rows.row_mut(at) {
            let _ = s.rx.push_parts(m, header, bytes, original, quoted);
        }
    }

    /// The socket that sent a datagram from `source`, port `port`: bound
    /// to that port, and to that address or every one (`Udp.Host.ReceivePort.Sent`).
    fn sender(&self, port: u16, source: &Address) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && (s.port == port) & (port != 0) & bound_to(s.address, source)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// Whether `a` is this host's IPv6 address.
    const fn own6(&self, a: &Address) -> bool {
        match *a {
            Address::V6(o) => (self.source6 != 0) & (u128::from_be_bytes(o) == self.source6),
            Address::V4(_) => false,
        }
    }

    /// The next socket with a datagram to send, from `turn` on.
    fn next_sender(&self) -> Option<usize> {
        let count = self.rows.count();
        let mut at = if self.turn < count { self.turn } else { 0 };
        let mut seen = 0;
        while seen < count {
            if let Some(s) = self.rows.row(at)
                && s.tx.len > 0
            {
                return Some(at);
            }
            seen += 1;
            at += 1;
            if at == count {
                at = 0;
            }
        }
        None
    }

    /// The entry of the first datagram queued on the socket at `at`.
    fn first(&self, at: usize) -> Option<Meta> {
        let Some(s) = self.rows.row(at) else {
            return None;
        };
        s.tx.front()
    }

    /// Whether UDP may send the datagram queued with `m`: its addresses
    /// are the interface's (`source_ok`) and it fits (`fits_family`).
    const fn sendable(&self, m: &Meta) -> bool {
        if !source_ok(&m.local, &m.remote, self.source4, self.source6) {
            return false;
        }
        fits_family(&m.remote, m.len, self.size4_max, self.size6_max)
    }

    /// Drops the first datagram queued on the socket at `at`.
    #[cold]
    #[inline(never)]
    fn refuse(&mut self, at: usize) {
        if let Some(s) = self.rows.row_mut(at) {
            s.tx.pop();
        }
    }
}

impl<'a, M: Memory> Takes<'a> for Udp<M> {
    type Below = FromIp<'a>;
    type Above = ToUser<'a>;
    type Refusal = PortUnreachable<Datagram<&'a [u8]>>;
    type UpperRefusal = RecvError;

    #[allow(
        clippy::inline_always,
        reason = "a transport's arrival is one body with IP's: out of line it costs a call and spills every poll"
    )]
    #[inline(always)]
    fn arrive(
        &mut self,
        _now: u64,
        below: FromIp<'a>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        match below {
            Up::Upward(Upward::Transport { d, .. }) => self.take(d),
            Up::Upward(Upward::Error { e, .. }) => {
                self.report(e);
                Arrival::Done
            }
            _ => Arrival::Done,
        }
    }

    fn refused(&mut self, _now: u64, _why: RecvError) {}

    fn held(&'a self) -> Option<ToUser<'a>> {
        None
    }

    fn held_refused(&self, _why: RecvError) {}

    /// What UDP hands up with no datagram, it answers to calls.
    #[allow(
        clippy::inline_always,
        reason = "asked before every prepare: it answers nothing and must cost nothing"
    )]
    #[inline(always)]
    fn pull(&mut self, _now: u64) -> Pulled<ToUser<'a>> {
        Pulled::Nothing
    }
}

impl<M: Memory> Layer for Udp<M> {
    type Request = NoUnit;
    type Requested = ToIp;
    type Unsendable = SendRefusal;

    /// No layer above sends a unit through UDP: there is no request.
    fn header(&self, _request: &NoUnit) -> Sending<ToIp, SendRefusal> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &NoUnit) {}

    /// The next datagram a socket queued that UDP may send; each one before
    /// it that UDP may not send is dropped.
    #[allow(
        clippy::inline_always,
        reason = "the loop keeps it out of the fused pass otherwise: about 100 more instructions a round trip"
    )]
    #[inline(always)]
    fn prepare(&mut self, _now: u64) -> Option<Header<ToIp>> {
        loop {
            let Some(at) = self.next_sender() else {
                self.chosen = usize::MAX;
                return None;
            };
            let Some(m) = self.first(at) else {
                return None;
            };
            if self.sendable(&m) {
                self.chosen = at;
                return Some(Header {
                    len: HEADER + m.len,
                    requested: send_of(
                        resolved(m.local, self.source4, self.source6),
                        m.remote,
                        HEADER + m.len,
                    ),
                    least: 0,
                });
            }
            self.refuse(at);
        }
    }

    fn emit(&mut self, _now: u64, out: &mut [u8]) {
        let at = self.chosen;
        self.chosen = usize::MAX;
        let source4 = self.source4;
        let source6 = self.source6;
        let Some(s) = self.rows.row_mut(at) else {
            return;
        };
        let Some(m) = s.tx.front() else {
            return;
        };
        let length = HEADER + m.len;
        if out.len() != length {
            return;
        }
        out[HEADER..].copy_from_slice(s.tx.front_data());
        let port = s.port;
        let local = resolved(m.local, source4, source6);
        if let Some(addresses) = udp_addresses(&local, &m.remote) {
            let _ = datagram::write(&addresses, port, m.port, Checksum::Computed, out);
        }
        s.tx.pop();
        self.turn = at + 1;
    }

    /// The datagram `prepare` chose can never go: IP answered its SEND with
    /// an error (RFC 1122 3.4). It is dropped, as one UDP may not send
    /// (RFC 768: UDP does not guarantee delivery), and the next socket's
    /// turn comes, as after `emit`.
    fn unsent(&mut self, _now: u64, _why: SendRefusal) {
        let at = self.chosen;
        self.chosen = usize::MAX;
        self.refuse(at);
        self.turn = at + 1;
    }

    fn wrap(&mut self, _now: u64, _request: &NoUnit, _out: &mut [u8]) {}

    #[inline]
    fn wake(&self) -> u64 {
        match self.next_sender() {
            Some(_) => 0,
            None => u64::MAX,
        }
    }
}

impl<M: Memory> Holds for Udp<M> {
    /// UDP holds no unit of its own.
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}
