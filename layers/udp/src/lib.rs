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

use fictionet_core::layer::{Arrival, Header, Layer};
use fictionet_layer_boundary::{Addresses, Blank, Datagram, NoRequest, PortRefusal, Rows};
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
    /// The addresses, this host's as the destination for a received
    /// datagram and as the source for one to send.
    pub addresses: Addresses,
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
        addresses: Addresses::V4 {
            source: 0,
            destination: 0,
        },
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
    pub fn push(&mut self, addresses: Addresses, port: u16, data: &[u8]) -> bool {
        let Some(at) = self.place(data.len()) else {
            return false;
        };
        self.payload.as_mut()[at..at + data.len()].copy_from_slice(data);
        let entries = self.meta.as_ref().len();
        let slot = (self.start + self.len) % entries;
        self.meta.as_mut()[slot] = Meta {
            addresses,
            port,
            offset: at,
            len: data.len(),
        };
        self.len += 1;
        self.tail = at + data.len();
        true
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
    pub address: Option<Addresses>,
    /// Datagrams received.
    pub rx: Queue<M, P>,
    /// Datagrams to send.
    pub tx: Queue<M, P>,
}

/// Whether the datagram to `destination` is for a socket bound to
/// `address`: any address, or the same one.
const fn bound_to(address: Option<Addresses>, destination: &Addresses) -> bool {
    match (address, destination) {
        (None, _) => true,
        (Some(Addresses::V4 { source, .. }), Addresses::V4 { destination: d, .. }) => source == *d,
        (Some(Addresses::V6 { source, .. }), Addresses::V6 { destination: d, .. }) => source == *d,
        _ => false,
    }
}

/// The datagram's addresses as `fictionet_proto_udp` reads them.
const fn udp_addresses(a: &Addresses) -> datagram::Addresses {
    match *a {
        Addresses::V4 {
            source,
            destination,
        } => datagram::Addresses::V4 {
            source: source.to_be_bytes(),
            destination: destination.to_be_bytes(),
        },
        Addresses::V6 {
            source,
            destination,
        } => datagram::Addresses::V6 {
            source: source.to_be_bytes(),
            destination: destination.to_be_bytes(),
        },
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

/// The addresses `a` with `source4` or `source6`, the interface's, in
/// place of an unspecified source.
const fn resolved(a: Addresses, source4: u32, source6: u128) -> Addresses {
    match a {
        Addresses::V4 {
            source,
            destination,
        } => Addresses::V4 {
            source: if source == 0 { source4 } else { source },
            destination,
        },
        Addresses::V6 {
            source,
            destination,
        } => Addresses::V6 {
            source: if source == 0 { source6 } else { source },
            destination,
        },
    }
}

/// Whether a datagram's checksum checks: zero is no checksum, which IPv4
/// allows and IPv6 does not (RFC 768, RFC 8200 section 8.1).
fn checksum_ok(addresses: &Addresses, octets: &[u8]) -> bool {
    let field = (u16::from(octets[6]) << 8) | u16::from(octets[7]);
    if field == 0 {
        return matches!(addresses, Addresses::V4 { .. });
    }
    datagram::verify(&udp_addresses(addresses), octets)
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

/// Whether a datagram's source is one it may not come from: a broadcast or
/// multicast address, or a loopback address, which never comes in from a
/// network (RFC 1122 sections 4.1.3.6 and 3.2.1.3 (g); RFC 4291 sections
/// 2.5.3 and 2.7). Such a datagram is dropped.
const fn source_invalid(a: &Addresses) -> bool {
    match *a {
        Addresses::V4 { source, .. } => group4(source) | ((source >> 24) == 127),
        Addresses::V6 { source, .. } => group6(source) | (source == 1),
    }
}

/// Whether no ICMP error may be sent about a datagram (RFC 1122 section
/// 3.2.2; RFC 4443 section 2.4 (e)): it went to a broadcast or multicast
/// address, or came from an address that names no single host (zero, or
/// class E; broadcast, multicast and loopback sources were dropped).
const fn unanswerable(a: &Addresses) -> bool {
    match *a {
        Addresses::V4 {
            source,
            destination,
        } => group4(destination) | (source == 0) | ((source >> 28) == 0xf),
        Addresses::V6 {
            source,
            destination,
        } => group6(destination) | (source == 0),
    }
}

/// The datagram's addresses with its specific destination (RFC 1122
/// section 3.2.1.3) as the destination: the destination itself, or for an
/// IPv4 broadcast or multicast destination the interface's address
/// `source4`; `None` when the interface has none.
const fn specific(a: &Addresses, source4: u32) -> Option<Addresses> {
    match *a {
        Addresses::V4 {
            source,
            destination,
        } => {
            if !group4(destination) {
                return Some(*a);
            }
            if source4 == 0 {
                return None;
            }
            Some(Addresses::V4 {
                source,
                destination: source4,
            })
        }
        Addresses::V6 { .. } => Some(*a),
    }
}

/// Whether a socket bound to `address` takes a datagram whose specific
/// destination is `specific`'s: any address takes every one, a named
/// address only its own.
const fn takes(address: Option<Addresses>, specific: Option<Addresses>) -> bool {
    match (address, specific) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(_), Some(d)) => bound_to(address, &d),
    }
}

/// Whether UDP may send a datagram queued with `addresses` from the
/// interface addresses `source4` and `source6`: its source, named or the
/// interface's, is the interface's address and that address is a host's
/// (RFC 1122 sections 4.1.3.6 and 3.2.1.3).
const fn source_ok(addresses: &Addresses, source4: u32, source6: u128) -> bool {
    match *addresses {
        Addresses::V4 { source, .. } => {
            (source4 != 0) & !group4(source4) & ((source == 0) | (source == source4))
        }
        Addresses::V6 { source, .. } => {
            (source6 != 0) & !group6(source6) & ((source == 0) | (source == source6))
        }
    }
}

/// Whether a datagram of `len` data octets fits: the UDP Length field and
/// IP's length field (`LENGTH4_MAX`, `LENGTH6_MAX`), and `size_max`, IP's
/// `MMS_S` (RFC 768; RFC 1122 section 3.3.3).
const fn fits(len: usize, length_max: usize, size_max: usize) -> bool {
    if len > length_max - HEADER {
        return false;
    }
    HEADER + len <= size_max
}

/// Whether a datagram of `len` data octets to `addresses` fits
/// (`fits`), with `size4_max` or `size6_max` as its family's `MMS_S`.
const fn fits_family(
    addresses: &Addresses,
    len: usize,
    size4_max: usize,
    size6_max: usize,
) -> bool {
    match *addresses {
        Addresses::V4 { .. } => fits(len, LENGTH4_MAX, size4_max),
        Addresses::V6 { .. } => fits(len, LENGTH6_MAX, size6_max),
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
    fn find(&self, port: u16, specific: Option<Addresses>) -> Option<usize> {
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

    /// A datagram from IP: checked, and its data queued for the socket
    /// bound to its port; refused when there is none, unless no ICMP error
    /// may be sent about it.
    pub fn take(&mut self, below: &Datagram, octets: &[u8]) -> Arrival<Blank, PortRefusal> {
        let Ok(d) = datagram::read(octets) else {
            return Arrival::Done;
        };
        let length = d.octets.len();
        if !checksum_ok(&below.addresses, &octets[..length]) {
            return Arrival::Done;
        }
        if source_invalid(&below.addresses) {
            return Arrival::Done;
        }
        let source_port = d.header.source.get();
        let port = d.header.destination.get();
        let Some(at) = self.find(port, specific(&below.addresses, self.source4)) else {
            if unanswerable(&below.addresses) {
                return Arrival::Done;
            }
            return Arrival::Refused(PortRefusal::Unreachable);
        };
        if let Some(s) = self.rows.row_mut(at) {
            let _ =
                s.rx.push(below.addresses, source_port, &octets[HEADER..length]);
        }
        Arrival::Done
    }

    /// The next socket with a datagram to send, from `turn` on.
    fn next_sender(&self) -> Option<usize> {
        let count = self.rows.count();
        let mut seen = 0;
        while seen < count {
            let at = (self.turn + seen) % count;
            if let Some(s) = self.rows.row(at)
                && s.tx.len > 0
            {
                return Some(at);
            }
            seen += 1;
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

    /// Whether UDP may send the datagram queued with `m`: its source is
    /// the interface's (`source_ok`) and it fits (`fits_family`).
    const fn sendable(&self, m: &Meta) -> bool {
        if !source_ok(&m.addresses, self.source4, self.source6) {
            return false;
        }
        fits_family(&m.addresses, m.len, self.size4_max, self.size6_max)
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

impl<M, P, R> Layer for Udp<M, P, R>
where
    M: AsRef<[Meta]> + AsMut<[Meta]>,
    P: AsRef<[u8]> + AsMut<[u8]>,
    R: Rows<Socket<M, P>>,
{
    type Below = Datagram;
    type Above = Blank;
    type Request = NoRequest;
    type Requested = Datagram;
    type Refusal = PortRefusal;
    type UpperRefusal = Blank;

    #[inline]
    fn arrive(
        &mut self,
        _now: u64,
        below: &Datagram,
        octets: &[u8],
    ) -> Arrival<Blank, PortRefusal> {
        self.take(below, octets)
    }

    fn refused(&mut self, _now: u64, _below: &Datagram, _octets: &[u8], _why: Blank) {}

    fn header(&self, _request: &NoRequest) -> Option<Header<Datagram>> {
        None
    }

    fn want(&mut self, _now: u64, _request: &NoRequest) {}

    /// The next datagram a socket queued that UDP may send; each one before
    /// it that UDP may not send is dropped.
    #[allow(
        clippy::inline_always,
        reason = "the loop keeps it out of the fused pass otherwise: about 100 more instructions a round trip"
    )]
    #[inline(always)]
    fn prepare(&mut self, _now: u64) -> Option<Header<Datagram>> {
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
                    requested: Datagram {
                        addresses: resolved(m.addresses, self.source4, self.source6),
                        protocol: PROTOCOL,
                    },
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
        let addresses = resolved(m.addresses, source4, source6);
        let _ = datagram::write(
            &udp_addresses(&addresses),
            port,
            m.port,
            Checksum::Computed,
            out,
        );
        s.tx.pop();
        self.turn = at + 1;
    }

    fn wrap(&mut self, _now: u64, _request: &NoRequest, _out: &mut [u8]) {}

    #[inline]
    fn wake(&self) -> u64 {
        match self.next_sender() {
            Some(_) => 0,
            None => u64::MAX,
        }
    }
}
