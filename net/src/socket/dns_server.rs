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
//! No allocation: every buffer is the caller's.

use fictionet_engine_dns::Address as EngineAddress;
use fictionet_engine_dns::responder::stream::serve;
use fictionet_engine_dns::responder::udp::udp_reply;
use fictionet_engine_dns::responder::{Ask, Memory, Outcome, Server, Transport};

use crate::iface::{IFACE_MAX_ADDR_COUNT, SocketHandle, SocketSet};
use crate::phy::PacketMeta;
use crate::socket::dns::{engine_address, engine_endpoint, ip_from_engine};
use crate::socket::{tcp, udp};
use crate::wire::{IpAddress, IpCidr, IpEndpoint};

/// One TCP socket the server answers on, with the stream octets it has
/// read and not yet taken: room for a whole frame is 65,537 octets.
pub struct Connection<'b> {
    /// The TCP socket.
    pub handle: SocketHandle,
    /// The stream octets read and not yet taken: the first `held`.
    pub stream: &'b mut [u8],
    /// How many of `stream` hold octets.
    pub held: usize,
}

/// The buffers one poll uses: a datagram as received, one reply before
/// framing, and the reply frames for one TCP connection. 65,535 octets
/// each hold any message.
pub struct Buffers<'b> {
    /// A datagram as received.
    pub datagram: &'b mut [u8],
    /// One reply before framing; a missing name is put here.
    pub reply: &'b mut [u8],
    /// The reply frames for one TCP connection.
    pub frames: &'b mut [u8],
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
}

impl<M: Memory> DnsServer<'_, M> {
    /// Answers what the sockets have received. `addresses` are the host's
    /// (`Interface::ip_addrs`): a datagram's reply is sent from one of them.
    pub fn poll(
        &mut self,
        addresses: &[IpCidr],
        sockets: &mut SocketSet<'_>,
        buffers: &mut Buffers<'_>,
        ask: Ask,
    ) -> Polled {
        let mut replies = 0;
        match self.poll_udp(addresses, sockets, buffers, ask) {
            Polled::Done { replies: n } => replies += n,
            missing @ Polled::Missing { .. } => return missing,
        }
        let mut i = 0;
        while i < self.tcp.len() {
            match self.poll_tcp(i, sockets, buffers, ask) {
                Polled::Done { replies: n } => replies += n,
                missing @ Polled::Missing { .. } => return missing,
            }
            i += 1;
        }
        Polled::Done { replies }
    }

    /// Each datagram received: its reply sent to where it came from.
    fn poll_udp(
        &mut self,
        addresses: &[IpCidr],
        sockets: &mut SocketSet<'_>,
        buffers: &mut Buffers<'_>,
        ask: Ask,
    ) -> Polled {
        let mut own = [EngineAddress::ZERO; IFACE_MAX_ADDR_COUNT];
        let mut owned = 0;
        for cidr in addresses {
            let addr = cidr.address();
            if (owned < own.len()) & !addr.is_unspecified() {
                own[owned] = engine_address(addr);
                owned += 1;
            }
        }
        let socket = sockets.get_mut::<udp::Socket<'_>>(self.udp);
        let port = socket.endpoint().port;
        let mut replies = 0;
        while socket.can_recv() {
            let Ok((size, meta)) = socket.peek_slice(buffers.datagram) else {
                break;
            };
            let meta = *meta;
            match self.responder.answer(
                Transport::Udp,
                &buffers.datagram[..size],
                buffers.reply,
                ask,
            ) {
                Outcome::Missing { length } => return Polled::Missing { length },
                Outcome::Dropped => {}
                Outcome::Reply { length } => {
                    let to = match meta.local_address {
                        Some(addr) => addr,
                        None => unspecified_like(meta.endpoint.addr),
                    };
                    let local = engine_endpoint(to, port);
                    let remote = engine_endpoint(meta.endpoint.addr, meta.endpoint.port);
                    if let Some(route) = udp_reply(local, remote, &own[..owned]) {
                        let back = udp::UdpMetadata {
                            endpoint: IpEndpoint::new(
                                ip_from_engine(&route.remote),
                                route.remote.port,
                            ),
                            local_address: Some(ip_from_engine(&route.local)),
                            meta: PacketMeta::default(),
                        };
                        if socket.send_slice(&buffers.reply[..length], back).is_err() {
                            break;
                        }
                        replies += 1;
                    }
                }
            }
            let _ = socket.recv_slice(buffers.datagram);
        }
        Polled::Done { replies }
    }

    /// Connection `i`: listen when closed, read what arrived, answer every
    /// whole frame and send the replies on the connection.
    fn poll_tcp(
        &mut self,
        i: usize,
        sockets: &mut SocketSet<'_>,
        buffers: &mut Buffers<'_>,
        ask: Ask,
    ) -> Polled {
        let port = self.port;
        let conn = &mut self.tcp[i];
        let socket = sockets.get_mut::<tcp::Socket<'_>>(conn.handle);
        if !socket.is_open() {
            conn.held = 0;
            let _ = socket.listen(port);
            return Polled::Done { replies: 0 };
        }
        if !socket.is_active() {
            return Polled::Done { replies: 0 };
        }
        if socket.can_recv()
            && let Ok(n) = socket.recv_slice(&mut conn.stream[conn.held..])
        {
            conn.held += n;
        }
        let room = socket.send_capacity() - socket.send_queue();
        let frames_room = if room < buffers.frames.len() {
            room
        } else {
            buffers.frames.len()
        };
        let served = serve(
            &mut self.responder,
            &conn.stream[..conn.held],
            &mut buffers.frames[..frames_room],
            buffers.reply,
            ask,
        );
        if served.written > 0 {
            let _ = socket.send_slice(&buffers.frames[..served.written]);
        }
        conn.stream.copy_within(served.consumed..conn.held, 0);
        conn.held -= served.consumed;
        if let Some(length) = served.missing {
            return Polled::Missing { length };
        }
        let peer_done = matches!(socket.state(), tcp::State::CloseWait);
        if peer_done & (socket.send_queue() == 0) {
            socket.close();
        }
        Polled::Done {
            replies: usize::from(served.written > 0),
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
