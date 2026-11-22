#![no_std]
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

use core::marker::PhantomData;

use fictionet_core::Address;
use fictionet_core::layer::Rows;
use fictionet_core::layer::{Arrival, Header, Layer, NoUnit, Takes};
use fictionet_interface_datagrams::{
    Datagram, IcmpMessage, IpSend, LinkCast, PortUnreachable, Specific, TransportError, Up, Upward,
};
use fictionet_interface_datagrams_with_ports::{FromUdp, RecvError, ToUdp};

/// What IP hands UDP: a datagram in the packet it came in, or an ICMP
/// error.
pub type FromIp<'a> = Up<Datagram<&'a [u8]>, TransportError<&'a [u8], IcmpMessage>>;

/// UDP's SEND to IP, the datagram written in place behind IP's header.
pub type ToIp = IpSend<(), ()>;

/// What UDP gives the layer above (`interfaces/datagrams-with-ports`),
/// each port named by its row. The rows' calls carry it today; nothing
/// goes up through the trait.
pub type ToUser<'a> = FromUdp<usize, &'a [u8], IcmpMessage>;

/// What the layer above asks of UDP (`interfaces/datagrams-with-ports`).
/// The rows take it as calls today.
pub type FromUser = ToUdp<usize, ()>;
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

/// One datagram in a queue: the other end, and where its data lies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Meta {
    /// This host's address: the destination of a received datagram, the
    /// source of one to send (unspecified, all zeros, for the interface's
    /// first of the family).
    pub local: Address,
    /// The other end's address.
    pub remote: Address,
    /// The other end's port.
    pub port: u16,
    /// Where its data starts in the queue's octets.
    pub offset: usize,
    /// How long its data is.
    pub len: usize,
}

impl Meta {
    /// An empty entry.
    pub const EMPTY: Self = Self {
        local: Address::V4([0; 4]),
        remote: Address::V4([0; 4]),
        port: 0,
        offset: 0,
        len: 0,
    };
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

    /// The data of the entry `m`: where it lies in the queue's octets.
    #[must_use]
    pub fn data(&self, m: &Meta) -> &[u8] {
        &self.payload.as_ref()[m.offset..m.offset + m.len]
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

    /// The first datagram's entry.
    #[must_use]
    pub fn front(&self) -> Option<Meta> {
        if self.len == 0 {
            return None;
        }
        Some(self.meta.as_ref()[self.start])
    }

    /// The first datagram's data.
    #[must_use]
    pub fn front_data(&self) -> &[u8] {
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

/// One socket: the port it is bound to (zero for none), the local address
/// it is bound to (`None` for every one), and its two queues.
pub struct Socket<M, P> {
    /// The local port; zero when not bound.
    pub port: u16,
    /// The local address it takes datagrams for, or every one.
    pub address: Option<Address>,
    /// Datagrams received.
    pub rx: Queue<M, P>,
    /// Datagrams to send.
    pub tx: Queue<M, P>,
}

/// Whether the datagram to `destination` is for a socket bound to
/// `address`: any address, or the same one. A datagram to a multicast
/// group or a broadcast address goes to a socket bound to the host's
/// equivalent address (RFC 1122 section 3.2.1.3; `rfc/udp`'s
/// `ReceivePort.Receives`), which IP does not yet hand UDP: until it does,
/// such a datagram goes only to sockets bound to any address.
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

/// The UDP layer: the sockets, and which one sends first.
pub struct Udp<M, P, R> {
    /// The sockets.
    pub rows: R,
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
    /// The sockets' queues' types.
    pub queues: PhantomData<(M, P)>,
}

impl<M, P, R> Udp<M, P, R> {
    /// The layer on `rows`.
    pub const fn new(rows: R) -> Self {
        Self {
            rows,
            turn: 0,
            chosen: usize::MAX,
            source4: 0,
            source6: 0,
            size4_max: 0,
            size6_max: 0,
            queues: PhantomData,
        }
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

/// The SEND of a datagram from `local` to `remote` (RFC 1122 3.4, 4.1.4).
const fn send_of(local: Address, remote: Address) -> ToIp {
    IpSend {
        source: local,
        destination: remote,
        protocol: PROTOCOL,
        tos: 0,
        hop_limit: None,
        dont_fragment: false,
        options: (),
        payload: (),
        receiver_limit: None,
        initializing: false,
    }
}

impl<M, P, R> Udp<M, P, R>
where
    M: AsRef<[Meta]> + AsMut<[Meta]>,
    P: AsRef<[u8]> + AsMut<[u8]>,
    R: Rows<Socket<M, P>>,
{
    /// The socket bound to `port` that takes datagrams whose specific
    /// destination is `specific`'s.
    fn find(&self, port: u16, specific: Option<Address>) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && (s.port == port) & (port != 0) & takes(s.address, specific)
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
        let Some(at) = self.find(port, specific(&destination, d)) else {
            if unanswerable(&source, &destination, d) {
                return Arrival::Done;
            }
            return Arrival::Refused(PortUnreachable { datagram: d });
        };
        if let Some(s) = self.rows.row_mut(at) {
            let _ =
                s.rx.push(destination, source, source_port, &bytes[HEADER..length]);
        }
        Arrival::Done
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

impl<'a, M, P, R> Takes<'a> for Udp<M, P, R>
where
    M: AsRef<[Meta]> + AsMut<[Meta]>,
    P: AsRef<[u8]> + AsMut<[u8]>,
    R: Rows<Socket<M, P>>,
{
    type Below = FromIp<'a>;
    type Above = ToUser<'a>;
    type Refusal = PortUnreachable<Datagram<&'a [u8]>>;
    type UpperRefusal = RecvError;

    #[inline]
    fn arrive(
        &mut self,
        _now: u64,
        below: FromIp<'a>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        // ICMP errors are not yet acted on.
        let Up::Upward(Upward::Transport { d, .. }) = below else {
            return Arrival::Done;
        };
        self.take(d)
    }

    fn refused(&mut self, _now: u64, _why: RecvError) {}
}

impl<M, P, R> Layer for Udp<M, P, R>
where
    M: AsRef<[Meta]> + AsMut<[Meta]>,
    P: AsRef<[u8]> + AsMut<[u8]>,
    R: Rows<Socket<M, P>>,
{
    type Request = NoUnit;
    type Requested = ToIp;

    fn header(&self, _request: &NoUnit) -> Option<Header<ToIp>> {
        None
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
                    requested: send_of(resolved(m.local, self.source4, self.source6), m.remote),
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

    fn wrap(&mut self, _now: u64, _request: &NoUnit, _out: &mut [u8]) {}

    #[inline]
    fn wake(&self) -> u64 {
        match self.next_sender() {
            Some(_) => 0,
            None => u64::MAX,
        }
    }
}
