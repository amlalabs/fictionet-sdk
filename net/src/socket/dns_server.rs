//! A DNS server on the stack: the engine's responder answering what a UDP
//! socket and TCP sockets of a [`SocketSet`] receive.
//!
//! The responder is [`fictionet_engine_dns::responder`]. Each reply goes
//! back the way its query came (RFC 7766 section 5): a datagram between the
//! endpoints the responder's `udp_reply` picks (RFC 2181 sections 4.1 and
//! 4.2: to the endpoint the query came from, from the port it came to and
//! from the address it came to when that is one of the host's), and on TCP
//! on the same connection, framed (RFC 1035 section 4.2.2).
//!
//! One query never holds up the others. A datagram whose reply can never
//! be sent (it came from port 0 or from an unspecified address, which
//! cannot be answered, or the reply is longer than the UDP socket's whole
//! send buffer) is taken off the queue unanswered; only a send buffer that
//! is full for now keeps the datagram for the next poll. A TCP reply is
//! written across polls as the connection's send buffer empties, so a reply
//! longer than that buffer still goes out whole. A TCP connection that has
//! sent no whole query for [`DnsServer::idle_ms`] is reset, so idle or
//! never-reading clients cannot hold every connection (RFC 7766 section
//! 6.2.3, RFC 1035 section 4.2.2).
//!
//! UDP replies are rate limited per source prefix as BIND's `rate-limit`
//! does ([`fictionet_engine_dns::responder::rate`]): off by default, as in
//! BIND; set [`DnsServer::rate`] to turn it on.
//!
//! No allocation: every buffer is the caller's.

#![deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]

use fictionet_engine_dns::Address as EngineAddress;
use fictionet_engine_dns::responder::rate::{Account, RateLimit, Verdict};
use fictionet_engine_dns::responder::stream::serve;
use fictionet_engine_dns::responder::udp::udp_reply;
use fictionet_engine_dns::responder::{Ask, Memory, Outcome, Server, Transport};

use crate::iface::{IFACE_MAX_ADDR_COUNT, SocketHandle, SocketSet};
use crate::phy::PacketMeta;
use crate::socket::dns::{engine_address, engine_endpoint, ip_from_engine};
use crate::socket::{tcp, udp};
use crate::time::Instant;
use crate::wire::{IpAddress, IpCidr, IpEndpoint};

/// The octets of the largest DNS message framed for TCP: a 65,535-octet
/// message and its two-octet length (RFC 1035 section 4.2.2).
pub const FRAME_MAX: usize = 65_537;

/// The default idle period before a TCP connection is reset: 30 seconds.
///
/// It is BIND's and Unbound's default. A connection that has sent no whole
/// query for this long is reset (RFC 7766 section 6.2.3: "it is
/// RECOMMENDED that the default server application-level idle period be
/// on the order of seconds").
pub const IDLE_MS_DEFAULT: u64 = 30_000;

/// One TCP socket the server answers on, with the stream octets it has
/// read and not yet taken and the reply frames it has not yet sent.
pub struct Connection<'b> {
    handle: SocketHandle,
    /// The stream octets read and not yet taken: the first `held`.
    stream: &'b mut [u8],
    held: usize,
    /// Reply frames written and not yet sent: `out[sent..written]`.
    out: &'b mut [u8],
    sent: usize,
    written: usize,
    /// Since when the connection has sent no whole query, in milliseconds:
    /// none until the server first sees it connected.
    idle_from_ms: Option<u64>,
}

impl<'b> Connection<'b> {
    /// The TCP socket `handle`, with `stream` for the octets it receives
    /// and `out` for the reply frames it sends. None when either is shorter
    /// than [`FRAME_MAX`], which a whole frame needs.
    #[must_use]
    pub const fn new(
        handle: SocketHandle,
        stream: &'b mut [u8],
        out: &'b mut [u8],
    ) -> Option<Self> {
        if (stream.len() < FRAME_MAX) | (out.len() < FRAME_MAX) {
            return None;
        }
        Some(Self {
            handle,
            stream,
            held: 0,
            out,
            sent: 0,
            written: 0,
            idle_from_ms: None,
        })
    }

    /// The TCP socket.
    #[must_use]
    pub const fn handle(&self) -> SocketHandle {
        self.handle
    }

    /// Forgets the connection that ended: nothing read, nothing to send.
    const fn clear(&mut self) {
        self.held = 0;
        self.sent = 0;
        self.written = 0;
        self.idle_from_ms = None;
    }

    /// Whether every reply frame written has been handed to the socket.
    const fn flushed(&self) -> bool {
        self.sent == self.written
    }

    /// Hands the socket as much of the unsent reply frames as it takes.
    fn flush(&mut self, socket: &mut tcp::Member<'_>) {
        let written = self.written.min(self.out.len());
        self.written = written;
        self.sent = self.sent.min(written);
        if self.sent < written
            && let Some(unsent) = self.out.get(self.sent..written)
            && let Ok(n) = socket.send_slice(unsent)
        {
            self.sent = self.sent.saturating_add(n).min(written);
        }
        if self.flushed() {
            self.sent = 0;
            self.written = 0;
        }
    }
}

/// The buffers one poll uses: a datagram as received and one reply before
/// framing. 65,535 octets each hold any message.
pub struct Buffers<'b> {
    /// A datagram as received.
    pub datagram: &'b mut [u8],
    /// One reply before framing; a missing name is put here.
    pub reply: &'b mut [u8],
}

/// What a poll did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Polled {
    /// Every query received was answered or dropped.
    Done {
        /// Replies sent: datagrams, and TCP connections that got frames.
        replies: usize,
    },
    /// A query asks about a name that does not exist, which is in the
    /// first `length` octets of the reply buffer ([`Ask::Missing`]). The
    /// query stays received; the next poll answers it.
    Missing {
        /// The name's length in the reply buffer.
        length: usize,
    },
}

/// What became of one datagram's reply.
enum Sent {
    /// Sent: the datagram is done.
    Out,
    /// It can never be sent: the datagram is done, unanswered.
    Never,
    /// The send buffer is full for now: the datagram waits for the next
    /// poll.
    Later,
}

/// The server: the responder, its port, its UDP socket and TCP sockets.
pub struct DnsServer<'b, M: Memory> {
    /// The responder and its zones.
    pub responder: Server<M>,
    /// The port its TCP sockets listen on again after a connection ends.
    pub port: u16,
    /// The UDP socket, bound to the server's port.
    pub udp: SocketHandle,
    /// The TCP sockets.
    pub tcp: &'b mut [Connection<'b>],
    /// How long a TCP connection may send no whole query before the server
    /// resets it, in milliseconds. The timer restarts on each whole query,
    /// not on any part of one (RFC 7766 section 6.2.3: "servers SHOULD
    /// reset the idle timeout on the receipt of a full DNS message").
    pub idle_ms: u64,
    /// Rate limiting of UDP replies per source prefix: none by default
    /// (BIND's `responses-per-second` 0).
    pub rate: RateLimit<&'b mut [Account]>,
}

impl<'b, M: Memory> DnsServer<'b, M> {
    /// The server for `responder` on `port`, answering on the UDP socket
    /// `udp` and the TCP sockets `tcp`, with the idle period
    /// [`IDLE_MS_DEFAULT`] and no rate limiting.
    pub const fn new(
        responder: Server<M>,
        port: u16,
        udp: SocketHandle,
        tcp: &'b mut [Connection<'b>],
    ) -> Self {
        Self {
            responder,
            port,
            udp,
            tcp,
            idle_ms: IDLE_MS_DEFAULT,
            rate: RateLimit::unlimited(&mut []),
        }
    }

    /// Answers what the sockets have received by `now`. `addresses` are
    /// the host's (`Interface::ip_addrs`): a datagram's reply is sent from
    /// one of them.
    ///
    /// # Panics
    ///
    /// Panics if [`Self::udp`] does not refer to a valid UDP socket in
    /// `sockets`, or if any connection in [`Self::tcp`] does not refer to a
    /// valid TCP socket in `sockets`.
    pub fn poll(
        &mut self,
        now: Instant,
        addresses: &[IpCidr],
        sockets: &mut SocketSet<'_>,
        buffers: &mut Buffers<'_>,
        ask: Ask,
    ) -> Polled {
        let now_ms = u64::try_from(now.total_millis()).unwrap_or(0);
        let mut replies = 0usize;
        match self.poll_udp(now_ms, addresses, sockets, buffers, ask) {
            Polled::Done { replies: n } => replies = replies.saturating_add(n),
            missing @ Polled::Missing { .. } => return missing,
        }
        let mut i = 0usize;
        while i < self.tcp.len() {
            match self.poll_tcp(i, now_ms, sockets, buffers, ask) {
                Polled::Done { replies: n } => replies = replies.saturating_add(n),
                missing @ Polled::Missing { .. } => return missing,
            }
            i = i.saturating_add(1);
        }
        Polled::Done { replies }
    }

    /// Each datagram received: its reply sent to where it came from, whole,
    /// truncated or not at all as the rate limit at `now_ms` says.
    fn poll_udp(
        &mut self,
        now_ms: u64,
        addresses: &[IpCidr],
        sockets: &mut SocketSet<'_>,
        buffers: &mut Buffers<'_>,
        ask: Ask,
    ) -> Polled {
        let mut own = [EngineAddress::ZERO; IFACE_MAX_ADDR_COUNT];
        let mut owned = 0usize;
        for cidr in addresses {
            let addr = cidr.address();
            if !addr.is_unspecified()
                && let Some(slot) = own.get_mut(owned)
            {
                *slot = engine_address(addr);
                owned = owned.saturating_add(1);
            }
        }
        let own_slice = own.get(..owned).unwrap_or(&[]);
        let socket = sockets.get_mut::<udp::Socket<'_>>(self.udp);
        let port = socket.endpoint().port;
        let mut replies = 0usize;
        while socket.can_recv() {
            let Ok((size, meta)) = socket.peek_slice(buffers.datagram) else {
                break;
            };
            let meta = *meta;
            let Some(datagram) = buffers.datagram.get(..size) else {
                break;
            };
            match self
                .responder
                .answer(Transport::Udp, datagram, buffers.reply, ask)
            {
                Outcome::Missing { length } => return Polled::Missing { length },
                Outcome::Dropped => {}
                Outcome::Reply { length } => {
                    let client = engine_endpoint(meta.endpoint.addr, meta.endpoint.port);
                    let length = match self.rate.reply(&client, now_ms) {
                        Verdict::Send => Some(length),
                        Verdict::Drop => None,
                        Verdict::Slip => {
                            match self
                                .responder
                                .answer_truncated(datagram, buffers.reply, ask)
                            {
                                Outcome::Reply { length } => Some(length),
                                Outcome::Dropped | Outcome::Missing { .. } => None,
                            }
                        }
                    };
                    if let Some(length) = length
                        && let Some(reply) = buffers.reply.get(..length)
                    {
                        match send_reply(socket, port, &meta, reply, own_slice) {
                            Sent::Out => replies = replies.saturating_add(1),
                            Sent::Never => {}
                            Sent::Later => break,
                        }
                    }
                }
            }
            let _ = socket.recv_slice(buffers.datagram);
        }
        Polled::Done { replies }
    }

    /// Connection `i` at `now_ms`: listen when closed, reset it when it
    /// has been idle too long, read what arrived, send what is unsent and,
    /// once all is sent, answer every whole frame.
    fn poll_tcp(
        &mut self,
        i: usize,
        now_ms: u64,
        sockets: &mut SocketSet<'_>,
        buffers: &mut Buffers<'_>,
        ask: Ask,
    ) -> Polled {
        let port = self.port;
        let idle_ms = self.idle_ms;
        let Some(conn) = self.tcp.get_mut(i) else {
            return Polled::Done { replies: 0 };
        };
        let socket = sockets.get_mut::<tcp::Socket<'_>>(conn.handle);
        if !socket.is_open() {
            conn.clear();
            let _ = socket.listen(port);
            return Polled::Done { replies: 0 };
        }
        if !socket.is_active() {
            return Polled::Done { replies: 0 };
        }
        let idle_from_ms = *conn.idle_from_ms.get_or_insert(now_ms);
        if now_ms.saturating_sub(idle_from_ms) >= idle_ms {
            // RFC 1035 section 4.2.2: "a unilateral close or reset may be
            // used instead of a graceful close".
            socket.abort();
            conn.clear();
            return Polled::Done { replies: 0 };
        }
        conn.held = conn.held.min(conn.stream.len());
        if socket.can_recv()
            && let Some(room) = conn.stream.get_mut(conn.held..)
            && let Ok(n) = socket.recv_slice(room)
        {
            conn.held = conn.held.saturating_add(n).min(conn.stream.len());
        }
        conn.flush(socket);
        let mut replies = 0usize;
        if conn.flushed() {
            let held_slice = conn.stream.get(..conn.held).unwrap_or(&[]);
            let served = serve(
                &mut self.responder,
                held_slice,
                conn.out,
                buffers.reply,
                ask,
            );
            let consumed = served.consumed.min(conn.held);
            crate::storage::shift_left(conn.stream, consumed, conn.held, 0);
            conn.held = conn.held.saturating_sub(consumed);
            if consumed > 0 {
                conn.idle_from_ms = Some(now_ms);
            }
            conn.written = served.written.min(conn.out.len());
            if conn.written > 0 {
                replies = 1;
                conn.flush(socket);
            }
            if let Some(length) = served.missing {
                return Polled::Missing { length };
            }
        }
        let peer_done = matches!(socket.state(), tcp::State::CloseWait);
        if peer_done & conn.flushed() & (socket.send_queue() == 0) {
            socket.close();
        }
        Polled::Done { replies }
    }
}

/// Sends `reply` to the query that came with `meta` to the UDP socket on
/// `port`, from the endpoints `udp_reply` picks among the host's addresses
/// `own`. A reply that can never be sent is dropped: the query came from
/// port 0 or from an unspecified address (RFC 768: a source port of zero
/// means none was given), or the reply is longer than the socket's whole
/// send buffer or than the interface's MTU lets go whole.
fn send_reply(
    socket: &mut udp::Socket<'_>,
    port: u16,
    meta: &udp::UdpMetadata,
    reply: &[u8],
    own: &[EngineAddress],
) -> Sent {
    let to = match meta.local_address {
        Some(addr) => addr,
        None => unspecified_like(meta.endpoint.addr),
    };
    let local = engine_endpoint(to, port);
    let remote = engine_endpoint(meta.endpoint.addr, meta.endpoint.port);
    let Some(route) = udp_reply(local, remote, own) else {
        return Sent::Never;
    };
    let back = udp::UdpMetadata {
        endpoint: IpEndpoint::new(ip_from_engine(&route.remote), route.remote.port),
        local_address: Some(ip_from_engine(&route.local)),
        meta: PacketMeta::default(),
    };
    match socket.send_slice(reply, back) {
        Ok(()) => Sent::Out,
        Err(udp::SendError::Unaddressable | udp::SendError::TooLarge) => Sent::Never,
        Err(udp::SendError::BufferFull) => {
            let fits = (reply.len() <= socket.payload_send_capacity())
                & (socket.packet_send_capacity() > 0);
            if fits { Sent::Later } else { Sent::Never }
        }
    }
}

/// The unspecified address of `addr`'s family.
const fn unspecified_like(addr: IpAddress) -> IpAddress {
    match addr {
        IpAddress::Ipv4(_) => IpAddress::v4(0, 0, 0, 0),
        IpAddress::Ipv6(_) => IpAddress::v6(0, 0, 0, 0, 0, 0, 0, 0),
    }
}
