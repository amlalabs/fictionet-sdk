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

use fictionet_core::Address;
use fictionet_core::layer::Rows;
use fictionet_core::layer::{Arrival, Header, Layer};
use fictionet_interface_datagrams::{
    Datagram, Errored, IcmpMessage, IpSend, PortUnreachable, TransportError, Up, Upward,
};
use fictionet_interface_datagrams_with_ports::{FromUdp, RecvError, ToUdp};

/// What IP hands UDP: a datagram or an ICMP error, its octets beside it.
pub type FromIp = Up<Datagram<()>, Errored<()>>;

/// UDP's SEND to IP, the datagram written in place behind IP's header.
pub type ToIp = IpSend<(), ()>;

/// What UDP gives the layer above (`interfaces/datagrams-with-ports`),
/// each port named by its row. The rows' calls carry it today; nothing
/// goes up through the trait.
pub type ToUser = FromUdp<usize, (), IcmpMessage>;

/// What the layer above asks of UDP (`interfaces/datagrams-with-ports`).
/// The rows take it as calls today.
pub type FromUser = ToUdp<usize, ()>;
use fictionet_proto_udp::datagram::{self, Checksum};

/// UDP's header.
pub const HEADER: usize = 8;
/// UDP's protocol number.
pub const PROTOCOL: u8 = 17;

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
        let Some(at) = self.place(data.len()) else {
            return false;
        };
        self.payload.as_mut()[at..at + data.len()].copy_from_slice(data);
        let entries = self.meta.as_ref().len();
        let slot = (self.start + self.len) % entries;
        self.meta.as_mut()[slot] = Meta {
            local,
            remote,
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
    pub address: Option<Address>,
    /// Datagrams received.
    pub rx: Queue<M, P>,
    /// Datagrams to send.
    pub tx: Queue<M, P>,
    /// The last ICMP error about a datagram this socket sent, for the
    /// application (RFC 1122 section 4.1.3.3: "UDP MUST pass to the
    /// application layer all ICMP error messages that it receives from the
    /// IP layer"), with the reported datagram's destination and its port;
    /// taken by the application.
    pub error: Option<(TransportError<(), IcmpMessage>, Address, u16)>,
}

/// Whether the datagram to `destination` is for a socket bound to
/// `address`: any address, or the same one.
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
    /// The socket bound to `port` that takes datagrams to `destination`.
    fn find(&self, port: u16, destination: &Address) -> Option<usize> {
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

    /// An ICMP error `e` about a datagram this host sent, read in
    /// `packet`: kept for the socket that sent it, bound to the quoted
    /// source port and address (RFC 1122 section 4.1.3.3, RFC 4443 section
    /// 2.4 (a)); discarded when no socket sent it, or when it is a Source
    /// Quench (RFC 6633 section 5: "UDP endpoints MUST silently discard
    /// received ICMP Source Quench messages").
    #[cold]
    #[inline(never)]
    pub fn report(&mut self, e: &Errored<()>, packet: &[u8]) {
        let message = e.message_in(packet);
        if !e.ipv6_in(packet) & (message.kind == 4) {
            return;
        }
        let quoted = e.quoted_in(packet);
        if quoted.len() < 4 {
            return;
        }
        let source_port = (u16::from(quoted[0]) << 8) | u16::from(quoted[1]);
        let port = (u16::from(quoted[2]) << 8) | u16::from(quoted[3]);
        let (source, destination) = e.original_ends_in(packet);
        let Some(at) = self.find(source_port, &source) else {
            return;
        };
        if let Some(s) = self.rows.row_mut(at) {
            s.error = Some((e.record_in(packet), destination, port));
        }
    }

    /// A datagram from IP: checked where it lies in its packet, and its
    /// data queued for the socket bound to its port; refused when there is
    /// none (RFC 1122 4.1.3.1). An ICMP error goes to the socket that sent
    /// the datagram it reports.
    pub fn take(&mut self, below: &FromIp, octets: &[u8]) -> Arrival<ToUser, PortUnreachable<()>> {
        let d = match below {
            Up::Upward(Upward::Transport { d, .. }) => d,
            Up::Upward(Upward::Error { e, .. }) => {
                self.report(e, octets);
                return Arrival::Done;
            }
            _ => return Arrival::Done,
        };
        let (source, destination) = d.ends_in(octets);
        let bytes = d.bytes_in(octets);
        let Ok(u) = datagram::read(bytes) else {
            return Arrival::Done;
        };
        let length = u.octets.len();
        if !checksum_ok(&source, &destination, &bytes[..length]) {
            return Arrival::Done;
        }
        let source_port = u.header.source.get();
        let port = u.header.destination.get();
        let Some(at) = self.find(port, &destination) else {
            return Arrival::Refused(PortUnreachable { datagram: () });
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
    type Below = FromIp;
    type Above = ToUser;
    type Request = FromUser;
    type Requested = ToIp;
    type Refusal = PortUnreachable<()>;
    type UpperRefusal = RecvError;

    // The transports are where a frame's call ends: inlined at the one hot
    // site, though a held unit's cold path calls them too.
    #[inline(always)]
    fn arrive(
        &mut self,
        _now: u64,
        below: &FromIp,
        octets: &[u8],
    ) -> Arrival<ToUser, PortUnreachable<()>> {
        self.take(below, octets)
    }

    fn refused(&mut self, _now: u64, _below: &FromIp, _octets: &[u8], _why: RecvError) {}

    fn held(&self) -> &[u8] {
        &[]
    }

    fn refused_held(&mut self, _now: u64, _why: RecvError) {}

    fn release(&mut self) {}

    fn header(&self, _request: &FromUser) -> Option<Header<ToIp>> {
        None
    }

    fn want(&mut self, _now: u64, _request: &FromUser) {}

    #[inline]
    fn prepare(&mut self, _now: u64) -> Option<Header<ToIp>> {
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
            requested: send_of(resolved(m.local, self.source4, self.source6), m.remote),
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
        let local = resolved(m.local, source4, source6);
        if let Some(addresses) = udp_addresses(&local, &m.remote) {
            let _ = datagram::write(&addresses, port, m.port, Checksum::Computed, out);
        }
        s.tx.pop();
        self.turn = at + 1;
    }

    fn wrap(&mut self, _now: u64, _request: &FromUser, _out: &mut [u8]) {}

    #[inline]
    fn wake(&self) -> u64 {
        match self.next_sender() {
            Some(_) => 0,
            None => u64::MAX,
        }
    }
}
