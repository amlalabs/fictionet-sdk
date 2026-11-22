#![no_std]
#![allow(
    clippy::inline_always,
    reason = "the fused pass is the design: the arrival inlines into the stack's one call"
)]
//! UDP (RFC 768, RFC 1122 section 4.1, RFC 8200 section 8.1) as one layer
//! of Fictionet's fused stack.
//!
//! The layer is the host's datagram sockets. A datagram from IP is checked
//! where it lies (`fictionet_proto_udp::datagram`, proved against
//! `rfc/udp`), and its data copied into the receive queue of the socket
//! bound to its port; a datagram for no socket is refused, and IP answers
//! it with Port Unreachable. A socket's queued datagram goes down written
//! in place behind IP's header.

use core::marker::PhantomData;

use fictionet_core::layer::{Arrival, Header, Layer};
use fictionet_layer_boundary::{Addresses, Blank, Datagram, Kind, Message, PortRefusal, Rows};
use fictionet_proto_udp::datagram::{self, Checksum};

/// UDP's header.
pub const HEADER: usize = 8;
/// UDP's protocol number.
pub const PROTOCOL: u8 = 17;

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
    /// The last ICMP error about a datagram this socket sent, for the
    /// application (RFC 1122 section 4.1.3.3: "UDP MUST pass to the
    /// application layer all ICMP error messages that it receives from the
    /// IP layer"); taken by the application.
    pub error: Option<Reported>,
}

/// An ICMP error about a datagram a socket sent: the message, and the
/// datagram's addresses (this host's the source) and destination port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reported {
    /// The message.
    pub message: Message,
    /// The reported datagram's addresses.
    pub addresses: Addresses,
    /// Its destination port.
    pub port: u16,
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

impl<M, P, R> Udp<M, P, R>
where
    M: AsRef<[Meta]> + AsMut<[Meta]>,
    P: AsRef<[u8]> + AsMut<[u8]>,
    R: Rows<Socket<M, P>>,
{
    /// The socket bound to `port` that takes datagrams to `destination`.
    fn find(&self, port: u16, destination: &Addresses) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && (s.port == port) & (port != 0) & bound_to(s.address, destination)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// An ICMP error about a datagram this host sent, `quoted` the quoted
    /// datagram from its UDP header on: kept for the socket that sent it,
    /// bound to the quoted source port (RFC 1122 section 4.1.3.3, RFC 4443
    /// section 2.4 (a)); discarded when no socket sent it, or when it is a
    /// Source Quench (RFC 6633 section 5: "UDP endpoints MUST silently
    /// discard received ICMP Source Quench messages").
    #[cold]
    #[inline(never)]
    pub fn report(&mut self, below: &Datagram, message: Message, quoted: &[u8]) {
        if matches!(message, Message::Quench) {
            return;
        }
        if quoted.len() < 4 {
            return;
        }
        let source_port = (u16::from(quoted[0]) << 8) | u16::from(quoted[1]);
        let port = (u16::from(quoted[2]) << 8) | u16::from(quoted[3]);
        let Some(at) = self.find(source_port, &below.addresses.reversed()) else {
            return;
        };
        if let Some(s) = self.rows.row_mut(at) {
            s.error = Some(Reported {
                message,
                addresses: below.addresses,
                port,
            });
        }
    }

    /// A datagram from IP: checked, and its data queued for the socket
    /// bound to its port; refused when there is none.
    pub fn take(&mut self, below: &Datagram, octets: &[u8]) -> Arrival<Blank, PortRefusal> {
        if let Kind::Error(message) = below.kind {
            self.report(below, message, octets);
            return Arrival::Done;
        }
        let Ok(d) = datagram::read(octets) else {
            return Arrival::Done;
        };
        let length = d.octets.len();
        if !checksum_ok(&below.addresses, &octets[..length]) {
            return Arrival::Done;
        }
        let source_port = d.header.source.get();
        let port = d.header.destination.get();
        let Some(at) = self.find(port, &below.addresses) else {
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
}

impl<M, P, R> Layer for Udp<M, P, R>
where
    M: AsRef<[Meta]> + AsMut<[Meta]>,
    P: AsRef<[u8]> + AsMut<[u8]>,
    R: Rows<Socket<M, P>>,
{
    type Below = Datagram;
    type Above = Blank;
    type Request = Blank;
    type Requested = Datagram;
    type Refusal = PortRefusal;
    type UpperRefusal = Blank;

    // The transports are where a frame's call ends: inlined at the one
    // hot site, though a held unit's cold path calls them too.
    #[inline(always)]
    fn arrive(
        &mut self,
        _now: u64,
        below: &Datagram,
        octets: &[u8],
    ) -> Arrival<Blank, PortRefusal> {
        self.take(below, octets)
    }

    fn refused(&mut self, _now: u64, _below: &Datagram, _octets: &[u8], _why: Blank) {}

    fn held(&self) -> &[u8] {
        &[]
    }

    fn refused_held(&mut self, _now: u64, _why: Blank) {}

    fn release(&mut self) {}

    fn header(&self, _request: &Blank) -> Option<Header<Datagram>> {
        None
    }

    fn want(&mut self, _now: u64, _request: &Blank) {}

    #[inline]
    fn prepare(&mut self, _now: u64) -> Option<Header<Datagram>> {
        let Some(at) = self.next_sender() else {
            self.chosen = usize::MAX;
            return None;
        };
        let Some(s) = self.rows.row(at) else {
            return None;
        };
        let Some(m) = s.tx.front() else {
            return None;
        };
        self.chosen = at;
        Some(Header {
            len: HEADER + m.len,
            requested: Datagram {
                addresses: resolved(m.addresses, self.source4, self.source6),
                protocol: PROTOCOL,
                kind: Kind::Payload,
            },
        })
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

    fn wrap(&mut self, _now: u64, _request: &Blank, _out: &mut [u8]) {}

    #[inline]
    fn wake(&self) -> u64 {
        match self.next_sender() {
            Some(_) => 0,
            None => u64::MAX,
        }
    }
}
