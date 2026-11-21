//! A UDP socket, as smoltcp's `socket::udp::Socket` is used: made on two
//! packet buffers, bound to a port, then `send_slice` and `recv`.
//!
//! Underneath is a UDP engine (`fictionet_engine_udp::Udp`) with one
//! receive port, the socket's. A datagram IP delivers goes through the
//! engine, which checks it and hands it back for a Port Unreachable when
//! it takes it for no port, and the delivery it gives is copied into the
//! socket's receive buffer. A datagram the socket sends goes from its send
//! buffer through the engine, which writes its header and checksum.
//!
//! What differs from smoltcp: binding port 0 is refused, as smoltcp
//! refuses it; a datagram over 2040 octets is dropped by the engine, whose
//! receive buffer is set to 2048 octets: a datagram's octets and header,
//! one Ethernet MTU's worth.

use fictionet_core::endpoints::{Ip, One};
use fictionet_core::net::Address;
use fictionet_core::pool::{FreeList, Id, Slot};
use fictionet_core::{Down, SM, Source, Stream, Time, Up};
use fictionet_engine_udp::{
    BindOutcome, BindRequest, Command, Config, Datagram, Entry, FromIp, FromUdp, HostUp, Memory,
    Row, SendRequest, SendResult, ToIp, Udp, Upward, Waiting,
};

use crate::buf::{Buf, HEAD, Packets};
use crate::phy::PacketMeta;
use crate::storage::ManagedSlice;
use crate::wire::{IpAddress, IpEndpoint, IpListenEndpoint};

/// Where a datagram came from or goes, and from which local address.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UdpMetadata {
    /// The remote endpoint.
    pub endpoint: IpEndpoint,
    /// The local address it came to, or goes from.
    pub local_address: Option<IpAddress>,
    /// Facts about the packet.
    pub meta: PacketMeta,
}

impl<T: Into<IpEndpoint>> From<T> for UdpMetadata {
    fn from(endpoint: T) -> Self {
        Self {
            endpoint: endpoint.into(),
            local_address: None,
            meta: PacketMeta::default(),
        }
    }
}

impl core::fmt::Display for UdpMetadata {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.endpoint.fmt(f)
    }
}

/// One packet's place in a packet buffer.
#[derive(Debug, Clone, Copy)]
pub struct PacketMetadata {
    size: usize,
    /// `None` for padding at the end of the payload ring.
    header: Option<UdpMetadata>,
}

impl PacketMetadata {
    /// An empty place.
    pub const EMPTY: Self = Self {
        size: 0,
        header: None,
    };
}

/// A ring of packets: metadata places and one payload ring, each packet's
/// octets contiguous, on the caller's storage.
#[derive(Debug)]
pub struct PacketBuffer<'a> {
    metadata: ManagedSlice<'a, PacketMetadata>,
    payload: ManagedSlice<'a, u8>,
    meta_read: usize,
    meta_len: usize,
    payload_read: usize,
    payload_len: usize,
}

/// The buffer is full.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Full;

impl<'a> PacketBuffer<'a> {
    /// A buffer over the caller's metadata places and payload octets.
    pub fn new<MS, PS>(metadata_storage: MS, payload_storage: PS) -> Self
    where
        MS: Into<ManagedSlice<'a, PacketMetadata>>,
        PS: Into<ManagedSlice<'a, u8>>,
    {
        Self {
            metadata: metadata_storage.into(),
            payload: payload_storage.into(),
            meta_read: 0,
            meta_len: 0,
            payload_read: 0,
            payload_len: 0,
        }
    }

    /// Whether no packet waits.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.meta_len == 0
    }

    /// Whether no packet place is free.
    #[must_use]
    pub fn is_full(&self) -> bool {
        self.meta_len == self.metadata.len()
    }

    /// The packet places.
    #[must_use]
    pub fn packet_capacity(&self) -> usize {
        self.metadata.len()
    }

    /// The payload octets.
    #[must_use]
    pub fn payload_capacity(&self) -> usize {
        self.payload.len()
    }

    fn push_meta(&mut self, meta: PacketMetadata) {
        let at = (self.meta_read + self.meta_len) % self.metadata.len();
        self.metadata[at] = meta;
        self.meta_len += 1;
    }

    /// A place for a packet of `size` octets with `header`, its octets to
    /// fill.
    fn enqueue(&mut self, size: usize, header: UdpMetadata) -> Result<&mut [u8], Full> {
        let cap = self.payload.len();
        if self.metadata.is_empty() || self.is_full() || size > cap {
            return Err(Full);
        }
        let write = (self.payload_read + self.payload_len) % cap.max(1);
        let free = cap - self.payload_len;
        let to_end = cap - write;
        let at = if size <= to_end {
            if size > free {
                return Err(Full);
            }
            write
        } else {
            // Pad to the end of the ring, then start at its beginning.
            if to_end + size > free || self.meta_len + 2 > self.metadata.len() {
                return Err(Full);
            }
            self.push_meta(PacketMetadata {
                size: to_end,
                header: None,
            });
            self.payload_len += to_end;
            0
        };
        self.push_meta(PacketMetadata {
            size,
            header: Some(header),
        });
        self.payload_len += size;
        Ok(&mut self.payload[at..at + size])
    }

    /// Drops padding at the front.
    fn skip_padding(&mut self) {
        while self.meta_len > 0 {
            let meta = self.metadata[self.meta_read];
            if meta.header.is_some() {
                break;
            }
            self.advance(meta.size);
        }
    }

    fn advance(&mut self, size: usize) {
        self.meta_read = (self.meta_read + 1) % self.metadata.len();
        self.meta_len -= 1;
        self.payload_read = (self.payload_read + size) % self.payload.len().max(1);
        self.payload_len -= size;
        if self.payload_len == 0 {
            self.payload_read = 0;
        }
    }

    /// The oldest packet, left in place.
    fn peek(&mut self) -> Option<(UdpMetadata, &[u8])> {
        self.skip_padding();
        if self.meta_len == 0 {
            return None;
        }
        let meta = self.metadata[self.meta_read];
        let header = meta.header?;
        let at = self.payload_read;
        Some((header, &self.payload[at..at + meta.size]))
    }

    /// Drops the oldest packet.
    fn pop(&mut self) {
        self.skip_padding();
        if self.meta_len > 0 {
            let size = self.metadata[self.meta_read].size;
            self.advance(size);
        }
    }
}

/// Why `bind` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindError {
    /// The socket is bound.
    InvalidState,
    /// The port is zero, or the engine refused the endpoint.
    Unaddressable,
}

/// Why a send failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    /// The socket is unbound, or the remote is unspecified.
    Unaddressable,
    /// The send buffer has no room.
    BufferFull,
}

/// Why a receive failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecvError {
    /// No datagram waits.
    Exhausted,
    /// The datagram was longer than the buffer given.
    Truncated,
}

impl core::fmt::Display for BindError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::fmt::Display for SendError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::fmt::Display for RecvError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for BindError {}
impl std::error::Error for SendError {}
impl std::error::Error for RecvError {}

/// What the engine asks of IP for the socket: the interface's address as
/// its source, every bound address taken as local.
#[derive(Debug, Clone, Copy)]
pub(crate) struct HostIp {
    pub(crate) source: Option<Address>,
    pub(crate) mtu: usize,
}

impl Ip for HostIp {
    fn is_local(&self, _: &Address) -> bool {
        true
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        match self.source {
            Some(source) if source.is_v4() == remote.is_v4() => Some(source),
            _ => None,
        }
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (65507, self.mtu.saturating_sub(28))
    }
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
}

/// Deliveries a socket's engine holds: its receive buffer over the
/// shortest datagram, and one report.
const ROWS: usize = 2048 / 8 + 1;

type Rows = FreeList<Row<Buf>, Box<[Slot<Row<Buf>>]>>;
type Entries = FreeList<Entry<Buf>, Box<[Slot<Entry<Buf>>]>>;
type Reports = FreeList<
    fictionet_engine_udp::IcmpError<Buf>,
    Box<[Slot<fictionet_engine_udp::IcmpError<Buf>>]>,
>;
type Sends = Box<[Waiting]>;
type Engine = Udp<HostIp, Buf, (), Rows, Entries, Reports, Sends, Box<[Option<Id>]>, Packets>;

/// A datagram the socket gives the interface.
pub(crate) struct Outgoing {
    pub(crate) source: IpAddress,
    pub(crate) destination: IpAddress,
    pub(crate) bytes: Buf,
    pub(crate) ttl: Option<u8>,
}

/// What the socket's engine says IP should do with the datagram it took.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Verdict {
    /// Nothing more.
    Release,
    /// Send ICMP Port Unreachable.
    PortUnreachable,
}

/// A UDP socket.
pub struct Socket<'a> {
    engine: Box<Engine>,
    /// The engine's handle of the socket's receive port, when bound.
    binding: Option<Id>,
    endpoint: IpListenEndpoint,
    rx: PacketBuffer<'a>,
    tx: PacketBuffer<'a>,
    hop_limit: Option<u8>,
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("endpoint", &self.endpoint)
            .finish_non_exhaustive()
    }
}

impl<'a> Socket<'a> {
    /// A closed socket on its receive and send buffers.
    ///
    /// # Panics
    ///
    /// Never: the engine's settings are valid.
    #[must_use]
    pub fn new(rx_buffer: PacketBuffer<'a>, tx_buffer: PacketBuffer<'a>) -> Self {
        let config = Config {
            receive_buffer: 2048,
            report_capacity: 1,
            ephemeral_low: 49152,
            ephemeral_high: 65535,
            report_unreachable: true,
            require_checksum: false,
        };
        let ip = HostIp {
            source: None,
            mtu: 1500,
        };
        let mut entropy = Stream::new([0x55; 32]);
        let memory = Memory {
            rows: FreeList::new((0..1).map(|_| Slot::empty()).collect()),
            entries: FreeList::new((0..ROWS).map(|_| Slot::empty()).collect()),
            reports: FreeList::new((0..1).map(|_| Slot::empty()).collect()),
            sends: (0..ROWS).map(|_| Waiting::EMPTY).collect(),
            buckets: vec![None; 1].into_boxed_slice(),
            packets: Packets,
        };
        let engine =
            Box::new(Engine::new(config, ip, memory, &mut entropy).expect("valid settings"));
        Self {
            engine,
            binding: None,
            endpoint: IpListenEndpoint::default(),
            rx: rx_buffer,
            tx: tx_buffer,
            hop_limit: None,
        }
    }

    /// Binds the socket to `endpoint`.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when bound.
    pub fn bind<T: Into<IpListenEndpoint>>(&mut self, endpoint: T) -> Result<(), BindError> {
        let endpoint = endpoint.into();
        if endpoint.port == 0 {
            return Err(BindError::Unaddressable);
        }
        if self.is_open() {
            return Err(BindError::InvalidState);
        }
        let command = Command::Bind(BindRequest {
            address: endpoint.addr.map(IpAddress::to_engine),
            port: endpoint.port,
            remote: None,
        });
        match self.call(command) {
            Some(FromUdp::Bound {
                outcome: BindOutcome::Bound(_),
                handle: Some(binding),
            }) => {
                self.binding = Some(binding);
                self.endpoint = endpoint;
                Ok(())
            }
            _ => Err(BindError::Unaddressable),
        }
    }

    /// Unbinds the socket and drops what it holds.
    pub fn close(&mut self) {
        if let Some(binding) = self.binding.take() {
            let _ = self.call(Command::Close(binding));
        }
        self.endpoint = IpListenEndpoint::default();
        while !self.rx.is_empty() {
            self.rx.pop();
        }
        while !self.tx.is_empty() {
            self.tx.pop();
        }
    }

    /// What the socket is bound to.
    #[must_use]
    pub const fn endpoint(&self) -> IpListenEndpoint {
        self.endpoint
    }

    /// Whether it is bound.
    #[must_use]
    pub const fn is_open(&self) -> bool {
        self.binding.is_some()
    }

    /// Whether a datagram can be queued to send.
    #[must_use]
    pub fn can_send(&self) -> bool {
        !self.tx.is_full()
    }

    /// Whether a datagram waits to be read.
    #[must_use]
    pub const fn can_recv(&self) -> bool {
        !self.rx.is_empty()
    }

    /// The hop limit for datagrams sent, or the interface's default.
    #[must_use]
    pub const fn hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// Sets the hop limit.
    pub const fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        self.hop_limit = hop_limit;
    }

    /// The packet places of the receive buffer.
    #[must_use]
    pub fn packet_recv_capacity(&self) -> usize {
        self.rx.packet_capacity()
    }

    /// The packet places of the send buffer.
    #[must_use]
    pub fn packet_send_capacity(&self) -> usize {
        self.tx.packet_capacity()
    }

    /// The payload octets of the receive buffer.
    #[must_use]
    pub fn payload_recv_capacity(&self) -> usize {
        self.rx.payload_capacity()
    }

    /// The payload octets of the send buffer.
    #[must_use]
    pub fn payload_send_capacity(&self) -> usize {
        self.tx.payload_capacity()
    }

    /// A place in the send buffer for a datagram of `size` octets to `meta`.
    ///
    /// # Errors
    ///
    /// `Unaddressable` when unbound or the remote is unspecified;
    /// `BufferFull` when there is no room.
    pub fn send(
        &mut self,
        size: usize,
        meta: impl Into<UdpMetadata>,
    ) -> Result<&mut [u8], SendError> {
        let meta = meta.into();
        if self.binding.is_none() || meta.endpoint.port == 0 || meta.endpoint.addr.is_unspecified()
        {
            return Err(SendError::Unaddressable);
        }
        self.tx
            .enqueue(size, meta)
            .map_err(|_| SendError::BufferFull)
    }

    /// Queues a copy of `data` to send to `meta`.
    ///
    /// # Errors
    ///
    /// As `send`.
    pub fn send_slice(
        &mut self,
        data: &[u8],
        meta: impl Into<UdpMetadata>,
    ) -> Result<(), SendError> {
        self.send(data.len(), meta)?.copy_from_slice(data);
        Ok(())
    }

    /// The oldest datagram and where it came from; it is read.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits.
    pub fn recv(&mut self) -> Result<(&[u8], UdpMetadata), RecvError> {
        self.rx.skip_padding();
        if self.rx.meta_len == 0 {
            return Err(RecvError::Exhausted);
        }
        let meta = self.rx.metadata[self.rx.meta_read];
        let Some(header) = meta.header else {
            return Err(RecvError::Exhausted);
        };
        let at = self.rx.payload_read;
        self.rx.advance(meta.size);
        Ok((&self.rx.payload[at..at + meta.size], header))
    }

    /// Copies the oldest datagram into `data`; it is read.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits, `Truncated` when `data` is shorter.
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<(usize, UdpMetadata), RecvError> {
        let Some((meta, octets)) = self.rx.peek() else {
            return Err(RecvError::Exhausted);
        };
        if octets.len() > data.len() {
            self.rx.pop();
            return Err(RecvError::Truncated);
        }
        let n = octets.len();
        data[..n].copy_from_slice(octets);
        self.rx.pop();
        Ok((n, meta))
    }

    /// The oldest datagram, left unread.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits.
    pub fn peek(&mut self) -> Result<(&[u8], &UdpMetadata), RecvError> {
        self.rx.skip_padding();
        if self.rx.meta_len == 0 {
            return Err(RecvError::Exhausted);
        }
        let place = &self.rx.metadata[self.rx.meta_read];
        let Some(header) = &place.header else {
            return Err(RecvError::Exhausted);
        };
        let at = self.rx.payload_read;
        Ok((&self.rx.payload[at..at + place.size], header))
    }

    /// Steps the engine on one command and gives its answer.
    fn call(&mut self, command: Command<Buf>) -> Option<HostUp<Buf>> {
        let mut one = One(Some(Down(command)));
        let _ = SM::<Down<Command<Buf>>>::step(&mut *self.engine, Time(0), &mut one);
        let mut answer = None;
        while let Some(Up(up)) = Source::<Up<HostUp<Buf>>>::next(&mut *self.engine) {
            match up {
                FromUdp::Held { .. } | FromUdp::Icmp { .. } | FromUdp::IpResult { .. } => {}
                a => answer = Some(a),
            }
        }
        answer
    }

    // ---- What the interface does with the socket.

    /// Whether the socket is bound to `port` on `address`.
    pub(crate) fn accepts(&self, address: IpAddress, port: u16) -> bool {
        self.binding.is_some()
            && self.endpoint.port == port
            && self.endpoint.addr.is_none_or(|a| a == address)
    }

    /// Tells the engine the interface's address and MTU.
    pub(crate) fn set_ip(&mut self, source: Option<IpAddress>, mtu: usize) {
        self.engine.set_ip(HostIp {
            source: source.map(IpAddress::to_engine),
            mtu,
        });
    }

    /// Hands the engine a datagram IP delivered, gives its verdict, and
    /// copies the delivery into the receive buffer.
    pub(crate) fn input(&mut self, now: Time, datagram: Datagram<Buf, ()>) -> Verdict {
        let mut one = One(Some(Up(FromIp::Up(Upward::Transport {
            protocol: 17,
            d: datagram,
        }))));
        let _ = SM::<Up<FromIp<Buf, ()>>>::step(&mut *self.engine, now, &mut one);
        let mut verdict = Verdict::Release;
        while let Some(Down(out)) = Source::<Down<ToIp<Buf, ()>>>::next(&mut *self.engine) {
            if let ToIp::PortUnreachable(_) = out {
                verdict = Verdict::PortUnreachable;
            }
        }
        while let Some(Up(up)) = Source::<Up<HostUp<Buf>>>::next(&mut *self.engine) {
            if let FromUdp::Held { held, .. } = up {
                let data = held.datagram.data.as_ref();
                let meta = UdpMetadata {
                    endpoint: IpEndpoint::new(
                        IpAddress::from_engine(held.datagram.addrs.src),
                        held.datagram.src_port.unwrap_or(0),
                    ),
                    local_address: held
                        .datagram
                        .specific_destination
                        .map(IpAddress::from_engine),
                    meta: PacketMeta::default(),
                };
                if let Ok(place) = self.rx.enqueue(data.len(), meta) {
                    place.copy_from_slice(data);
                }
            }
        }
        verdict
    }

    /// The next datagram from the send buffer, through the engine, or
    /// `None`.
    pub(crate) fn dispatch(&mut self, now: Time) -> Option<Outgoing> {
        self.binding?;
        loop {
            let (meta, octets) = self.tx.peek()?;
            let data = Buf::copy_of(octets, HEAD);
            let send = SendRequest {
                src_port: self.endpoint.port,
                source: meta.local_address.map(IpAddress::to_engine),
                destination: meta.endpoint.addr.to_engine(),
                dst_port: meta.endpoint.port,
                data,
                options: Buf::empty(),
                ttl: self.hop_limit,
                tos: None,
                checksum_off: false,
            };
            self.tx.pop();
            let mut one = One(Some(Down(Command::Send(send))));
            let _ = SM::<Down<Command<Buf>>>::step(&mut *self.engine, now, &mut one);
            while Source::<Up<HostUp<Buf>>>::next(&mut *self.engine).is_some() {}
            let mut found = None;
            while let Some(Down(out)) = Source::<Down<ToIp<Buf, ()>>>::next(&mut *self.engine) {
                if let ToIp::Send(out) = out {
                    // The interface sends what it is given; the SEND's
                    // result goes back to the engine at once.
                    let mut done = One(Some(Up(FromIp::Done(SendResult::Sent))));
                    let _ = SM::<Up<FromIp<Buf, ()>>>::step(&mut *self.engine, now, &mut done);
                    while Source::<Up<HostUp<Buf>>>::next(&mut *self.engine).is_some() {}
                    found = Some(Outgoing {
                        source: IpAddress::from_engine(out.source),
                        destination: IpAddress::from_engine(out.destination),
                        bytes: out.payload,
                        ttl: out.hop_limit,
                    });
                }
            }
            if found.is_some() {
                return found;
            }
        }
    }

    /// Whether a datagram waits to be sent.
    pub(crate) const fn holds_output(&self) -> bool {
        self.binding.is_some() && !self.tx.is_empty()
    }
}
