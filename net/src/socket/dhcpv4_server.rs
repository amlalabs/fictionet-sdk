//! A DHCP server on the stack: the engine's server
//! ([`fictionet_engine_dhcp::server`]) answering what a UDP socket bound to
//! the 'DHCP server' port (67) receives.
//!
//! Where each reply goes is the engine's decision, its `Dest` (RFC 2131
//! section 4.1, `ReplyDestOk` in `engines/dhcp/verification`): to a relay
//! agent's 'giaddr' on port 67, to a client's 'ciaddr', to the limited
//! broadcast address with a link-layer broadcast, or to the offered address
//! at the client's hardware address. This module only carries it out, every
//! reply through the UDP socket, from port 67 and the engine's source
//! address (RFC 2131 section 4.1: "DHCP messages from a client to a server
//! are sent to the 'DHCP server' port (67), and DHCP messages from a server
//! to a client are sent to the 'DHCP client' port (68)"). For the last the
//! stack first learns the offered address at the client's Ethernet address,
//! which no ARP could find, the client having no address yet ("the server
//! unicasts DHCPOFFER and DHCPACK messages to the client's hardware address
//! and 'yiaddr' address"), as a server on an operating system adds an ARP
//! entry; the datagram then goes through IP and the link like any other.
//!
//! The UDP socket has the stack read the datagram first: checksums,
//! addresses and fragments are the stack's (RFC 1122 sections 3.2.1.2 and
//! 4.1.3.4).
//!
//! No allocation: the engine's memory and the sockets' buffers are the
//! caller's.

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

use fictionet_engine_dhcp::server::{
    Binding, Dest, Link, Memory, Outcome, REPLY_BYTES_MAX, Server,
};

use crate::iface::{InterfaceOf, SocketHandle, SocketSet};
use crate::phy::PacketMeta;
use crate::socket::udp;
use crate::time::Instant;
use crate::wire::{EthernetAddress, HardwareAddress, IpAddress, IpEndpoint, Ipv4Address};

/// What the caller's store must keep before the reply goes out (RFC 2131
/// section 3.1 step 4: the server "commits the binding for the client to
/// persistent storage and responds with a DHCPACK message").
#[derive(Clone, Copy, Debug)]
pub enum Change<'a> {
    /// Binding row `row` is now `binding`.
    Bound {
        /// The row.
        row: usize,
        /// What it holds.
        binding: &'a Binding,
    },
    /// `address` is marked not available (RFC 2131 section 4.3.3).
    Declined {
        /// The address.
        address: u32,
    },
    /// The client gave back `address` (RFC 2131 section 4.3.4).
    Released {
        /// The address.
        address: u32,
    },
}

/// What a poll did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Polled {
    /// Datagrams taken from the UDP socket.
    pub received: usize,
    /// Replies sent.
    pub replies: usize,
    /// Replies the UDP socket had no room for.
    pub unsent: usize,
}

/// The server: the engine and its UDP socket, bound to port 67.
pub struct DhcpServer<'c, M: Memory> {
    /// The engine.
    pub engine: Server<'c, M>,
    /// The UDP socket, bound to port 67.
    pub udp: SocketHandle,
}

impl<'c, M: Memory> DhcpServer<'c, M> {
    /// A server answering what `udp`, a socket bound to port 67, receives.
    pub const fn new(engine: Server<'c, M>, udp: SocketHandle) -> Self {
        Self { engine, udp }
    }

    /// Brings the engine's clock to `now` and answers every datagram the
    /// UDP socket holds, calling `store` with each change before its reply
    /// is sent. A datagram stays in the socket while the socket has no room
    /// to send; the next poll, after the interface has sent what is queued,
    /// takes it.
    ///
    /// # Panics
    ///
    /// Panics if [`Self::udp`] does not refer to a valid UDP socket in
    /// `sockets`.
    pub fn poll<S, const R: usize, const MB: usize>(
        &mut self,
        now: Instant,
        iface: &mut InterfaceOf<R, MB>,
        sockets: &mut SocketSet<'_>,
        store: &mut S,
    ) -> Polled
    where
        S: FnMut(Change<'_>),
    {
        self.advance(now);
        let mut polled = Polled::default();
        let mut reply = [0u8; REPLY_BYTES_MAX];
        loop {
            let socket = sockets.get_mut::<udp::Socket<'_>>(self.udp);
            if !socket.can_send() {
                break;
            }
            let Ok((payload, meta)) = socket.recv() else {
                break;
            };
            polled.received = polled.received.saturating_add(1);
            let interface = interface_of(iface, meta.local_address);
            let outcome = self.engine.receive(payload, interface, &mut reply);
            let Some((length, dest)) = self.settle(outcome, store) else {
                continue;
            };
            let Some(bytes) = reply.get(..length) else {
                continue;
            };
            if send(socket, iface, bytes, dest) {
                polled.replies = polled.replies.saturating_add(1);
            } else {
                polled.unsent = polled.unsent.saturating_add(1);
            }
        }
        polled
    }

    /// The engine's clock to `now`; a moment before it changes nothing.
    fn advance(&mut self, now: Instant) {
        let Ok(now_ms) = u64::try_from(now.total_millis()) else {
            return;
        };
        let at = self.engine.now_ms();
        if now_ms > at {
            let _ = self.engine.tick(now_ms.saturating_sub(at));
        }
    }

    /// What `outcome` asks of the store, given to `store`; the reply to
    /// send, when there is one.
    fn settle<S: FnMut(Change<'_>)>(
        &self,
        outcome: Outcome,
        store: &mut S,
    ) -> Option<(usize, Dest)> {
        match outcome {
            Outcome::Reply { length, dest } => Some((length, dest)),
            Outcome::Commit { row, length, dest } => {
                if let Some(binding) = self.engine.bindings().get(row) {
                    store(Change::Bound { row, binding });
                }
                Some((length, dest))
            }
            Outcome::Declined { address } => {
                store(Change::Declined { address });
                None
            }
            Outcome::Released { address } => {
                store(Change::Released { address });
                None
            }
            Outcome::Refused | Outcome::Silent => None,
        }
    }
}

/// Sends `payload` where `dest` says, through `socket`; whether it was
/// queued. To a client's hardware address on Ethernet, `iface` first
/// learns the address the reply goes to at that hardware address. A link
/// with no hardware addresses (an IP medium) takes a datagram to the
/// client's address as it is.
fn send<const R: usize, const MB: usize>(
    socket: &mut udp::Socket<'_>,
    iface: &mut InterfaceOf<R, MB>,
    payload: &[u8],
    dest: Dest,
) -> bool {
    if let (Link::Hardware { address, .. }, HardwareAddress::Ethernet(_)) =
        (dest.link, iface.hardware_addr())
        && let Some(mac) = crate::storage::copy_array::<6>(&address)
    {
        // The engine names a hardware address only when 'hlen' is 6, an
        // Ethernet address.
        iface.learn_neighbour4(
            Ipv4Address::from_bits(dest.destination),
            EthernetAddress(mac),
        );
    }
    let back = udp::UdpMetadata {
        endpoint: IpEndpoint::new(
            IpAddress::Ipv4(Ipv4Address::from_bits(dest.destination)),
            dest.port,
        ),
        local_address: Some(IpAddress::Ipv4(Ipv4Address::from_bits(dest.source))),
        meta: PacketMeta::default(),
    };
    socket.send_slice(payload, back).is_ok()
}

/// The address of the interface a datagram came in on (the engine's
/// `rxIface`): the address it was sent to when that is one of the
/// interface's, else (a broadcast) the interface's first IPv4 address.
fn interface_of<const R: usize, const MB: usize>(
    iface: &InterfaceOf<R, MB>,
    local: Option<IpAddress>,
) -> u32 {
    if let Some(IpAddress::Ipv4(a)) = local
        && iface.has_ip_addr(a)
    {
        return a.to_bits();
    }
    match iface.ipv4_addr() {
        Some(a) => a.to_bits(),
        None => 0,
    }
}
