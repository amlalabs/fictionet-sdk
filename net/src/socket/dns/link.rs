//! DNS over TCP for the DNS sockets (RFC 7766): the TCP connection a DNS
//! socket is given ([`Socket::set_tcp`]) carries the engine's TCP queries.
//!
//! The engine asks for a connection (`Output::Connect`), sends framed
//! queries on it (`Output::Query` on `Route::Tcp`, RFC 1035 section 4.2.2)
//! and closes it (`Output::Close`); this module opens the TCP socket, tells
//! the engine when the connection is up (`Input::Established`), failed
//! (`Input::ConnectFailed`) or closed (`Input::Closed`), and gives each
//! whole reply frame to the same reply step as a UDP reply.
//!
//! Every query frame the engine sends goes into its connection's queue
//! ([`Sends`]) and from there into the TCP socket's send buffer, as much
//! as the buffer takes on each poll, so a frame longer than the room the
//! buffer has, or than the whole buffer, still goes out whole and once.

use fictionet_engine_dns::query::query_wire;
use fictionet_engine_dns::{
    Connection as EngineConnection, Endpoint as EngineEndpoint, Input as EngineInput,
    Question as EngineQuestion, Route as EngineRoute,
};
use fictionet_proto_dns::dns_message::Scratch;

use super::{
    DNS_MAX_NAME_SIZE, DnsArrival, DnsEngine, DnsRuntime, MAX_ATTEMPTS, MAX_DNS_QUERY_WIRE,
    MAX_LOOKUPS, Socket, decode_reply, ip_from_engine, take_reply,
};
use crate::iface::{Context, SocketHandle, SocketStorage};
use crate::socket::{Socket as SetSocket, tcp};
use crate::storage::ManagedSlice;
use crate::wire::{IpEndpoint, IpListenEndpoint};

/// The largest DNS message a TCP frame carries: its length field is 16
/// bits (RFC 1035 section 4.2.2).
const TCP_MESSAGE_MAX: usize = 65_535;

/// The octets in front of each frame in a connection's queue: the engine
/// handle of the lookup that sent it.
const OWNER: usize = 8;

/// The longest query frame: two octets of length, the 12-octet header, a
/// name of at most 255 octets, QTYPE and QCLASS, and an 11-octet OPT
/// with no options (RFC 1035 sections 4.1 and 4.2.2, RFC 6891 section
/// 6.1.2).
const QUERY_FRAME_MAX: usize = 2 + 12 + DNS_MAX_NAME_SIZE + 4 + 11;

/// The fewest octets [`Socket::set_tcp`] takes for a connection's queue.
///
/// That is room for every query frame the engine can have waiting on one
/// connection (each of its lookups sends at most one per server) and the
/// one frame a cancelled lookup left partly written. With this room no
/// query the engine sends over TCP is ever left out.
pub const TCP_SENDS_MIN: usize = (MAX_LOOKUPS * MAX_ATTEMPTS + 1) * (OWNER + QUERY_FRAME_MAX);

/// The query frames on a connection not yet all in its TCP socket's send
/// buffer, in the order the engine sent them. Each entry is the handle of
/// the lookup that sent it (eight octets, big-endian) and the frame; the
/// first `written` octets of the first frame are in the send buffer.
pub struct Sends<'a> {
    octets: ManagedSlice<'a, u8>,
    queued: usize,
    written: usize,
}

impl<'a> Sends<'a> {
    /// An empty queue in `octets`.
    pub const fn new(octets: ManagedSlice<'a, u8>) -> Self {
        Self {
            octets,
            queued: 0,
            written: 0,
        }
    }

    /// The queue, leaving an empty one with no room in its place.
    const fn take(&mut self) -> Self {
        core::mem::replace(self, Self::new(ManagedSlice::Borrowed(&mut [])))
    }

    /// Drops every frame.
    const fn clear(&mut self) {
        self.queued = 0;
        self.written = 0;
    }

    /// The octets of the entry at `at`: the owner and the frame.
    fn entry_len(&self, at: usize) -> usize {
        let size = u16::from_be_bytes([self.octets[at + OWNER], self.octets[at + OWNER + 1]]);
        OWNER + 2 + usize::from(size)
    }

    /// The lookup that sent the frame of the entry at `at`.
    fn owner(&self, at: usize) -> u64 {
        let mut owner = [0u8; OWNER];
        owner.copy_from_slice(&self.octets[at..at + OWNER]);
        u64::from_be_bytes(owner)
    }

    /// Removes the entry at `at`; the entries after it move up.
    fn remove(&mut self, at: usize) {
        let end = at + self.entry_len(at);
        self.octets.copy_within(end..self.queued, at);
        self.queued -= end - at;
    }

    /// Queues `frame`, sent by lookup `owner`, unless the room left is too
    /// short for it. True if it was queued.
    fn push(&mut self, owner: u64, frame: &[u8]) -> bool {
        let start = self.queued + OWNER;
        let end = start + frame.len();
        if end > self.octets.len() {
            return false;
        }
        self.octets[self.queued..start].copy_from_slice(&owner.to_be_bytes());
        self.octets[start..end].copy_from_slice(frame);
        self.queued = end;
        true
    }

    /// Writes the queued frames, in order, into `sock`'s send buffer as
    /// far as it has room (SEND, RFC 9293 section 3.10.2, which takes what
    /// the buffer has room for and refuses in a state that takes no data);
    /// a frame written whole leaves the queue.
    fn write(&mut self, sock: &mut tcp::Socket<'_>) {
        while self.queued > 0 {
            let end = self.entry_len(0);
            let rest = &self.octets[OWNER + self.written..end];
            // Written in place into the send buffer's free room, one run
            // at a time, then held for sending.
            let room = sock.conn.send_buffer.free_mut();
            let n = room.len().min(rest.len());
            if n == 0 {
                return;
            }
            room[..n].copy_from_slice(&rest[..n]);
            if sock.conn.send_written(n).is_err() {
                return;
            }
            self.written += n;
            if OWNER + self.written < end {
                continue;
            }
            self.remove(0);
            self.written = 0;
        }
    }

    /// Keeps the frames whose lookup `keep` accepts and drops the others,
    /// except a frame partly written: the rest of it must follow, or the
    /// frames after it would be read out of step.
    fn retain(&mut self, mut keep: impl FnMut(u64) -> bool) {
        let mut at = if self.written > 0 {
            self.entry_len(0)
        } else {
            0
        };
        while at < self.queued {
            if keep(self.owner(at)) {
                at += self.entry_len(at);
            } else {
                self.remove(at);
            }
        }
    }
}

/// Where a DNS socket's TCP connection is.
#[derive(Clone, Copy)]
pub enum Link {
    /// Not in use by the engine.
    Free,
    /// Opening, for the engine's open from `local` to `remote`.
    Opening {
        local: EngineEndpoint,
        remote: EngineEndpoint,
    },
    /// Up, as the engine's connection `key`.
    Open { key: u64 },
}

/// A DNS socket's TCP connection: the TCP socket, the octets received on
/// it not yet taken as whole frames, the query frames not yet all in its
/// send buffer, and where it is.
pub struct Tcp<'a> {
    pub handle: SocketHandle,
    pub frames: ManagedSlice<'a, u8>,
    pub held: usize,
    pub sends: Sends<'a>,
    pub link: Link,
}

impl Tcp<'_> {
    /// The connection is no longer the engine's: nothing held, nothing
    /// queued.
    const fn free(&mut self) {
        self.held = 0;
        self.sends.clear();
        self.link = Link::Free;
    }
}

/// The TCP socket at `handle` among `sockets`.
fn tcp_at<'s, 'a>(
    sockets: &'s mut [SocketStorage<'a>],
    handle: SocketHandle,
) -> Option<&'s mut tcp::Socket<'a>> {
    match sockets
        .get_mut(handle.0)
        .and_then(|slot| slot.socket.as_mut())
    {
        Some(SetSocket::Tcp(sock)) => Some(sock),
        _ => None,
    }
}

/// The socket slot of the DNS socket whose connection is the engine's
/// connection `key`.
const fn link_of(sockets: &[SocketStorage<'_>], key: u64) -> Option<usize> {
    let mut at = 0;
    while at < sockets.len() {
        if let Some(SetSocket::Dns(sock)) = &sockets[at].socket
            && let Some(tcp) = &sock.tcp
            && matches!(tcp.link, Link::Open { key: own } if own == key)
        {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// The socket slot of a DNS socket whose connection is free and whose TCP
/// socket is closed, ready to open.
fn free_link(sockets: &mut [SocketStorage<'_>]) -> Option<(usize, SocketHandle)> {
    let mut at = 0;
    while at < sockets.len() {
        let handle = match &sockets[at].socket {
            Some(SetSocket::Dns(Socket {
                tcp:
                    Some(Tcp {
                        handle,
                        link: Link::Free,
                        ..
                    }),
                ..
            })) => Some(*handle),
            _ => None,
        };
        if let Some(handle) = handle
            && let Some(sock) = tcp_at(sockets, handle)
            && !sock.is_open()
        {
            return Some((at, handle));
        }
        at += 1;
    }
    None
}

/// The DNS socket's connection at socket slot `at`.
const fn tcp_of<'s, 'a>(
    sockets: &'s mut [SocketStorage<'a>],
    at: usize,
) -> Option<&'s mut Tcp<'a>> {
    match &mut sockets[at].socket {
        Some(SetSocket::Dns(sock)) => sock.tcp.as_mut(),
        _ => None,
    }
}

/// `Output::Connect`: opens a free DNS connection from `local`'s address,
/// on an ephemeral port, to `remote`. With none free, or when the TCP
/// socket refuses the open, the open fails at once
/// (`Input::ConnectFailed`).
pub(super) fn connect<const ADDRESSES: usize>(
    engine: &mut DnsEngine,
    sockets: &mut [SocketStorage<'_>],
    cx: &mut Context<ADDRESSES>,
    local: EngineEndpoint,
    remote: EngineEndpoint,
) {
    let opened = match free_link(sockets) {
        None => false,
        Some((at, handle)) => {
            let port = cx.ephemeral_port();
            let to = IpEndpoint::new(ip_from_engine(&remote), remote.port);
            let from = IpListenEndpoint {
                addr: Some(ip_from_engine(&local)),
                port,
            };
            let started = tcp_at(sockets, handle)
                .is_some_and(|sock| sock.connect_with_context(cx, to, from).is_ok());
            if started && let Some(tcp) = tcp_of(sockets, at) {
                tcp.held = 0;
                tcp.link = Link::Opening { local, remote };
            }
            started
        }
    };
    if !opened {
        let _ = engine.step(EngineInput::ConnectFailed { local, remote });
    }
}

/// `Output::Query` on `Route::Tcp` of lookup `owner`: the query framed
/// with its two-octet length (RFC 1035 section 4.2.2) goes into the queue
/// of the connection `key`, and the queue into its send buffer as far as
/// it has room; what does not fit follows on later polls. True if it was
/// queued.
pub(super) fn send(
    sockets: &mut [SocketStorage<'_>],
    scratch: &mut Scratch,
    owner: u64,
    key: u64,
    id: u16,
    question: &EngineQuestion,
    opt: Option<u16>,
) -> bool {
    let Some(at) = link_of(sockets, key) else {
        return false;
    };
    let mut frame = [0u8; MAX_DNS_QUERY_WIRE + 2];
    let Some(len) = query_wire(id, question, opt, scratch, &mut frame[2..]) else {
        return false;
    };
    let size = (len as u16).to_be_bytes();
    frame[0] = size[0];
    frame[1] = size[1];
    let queued = match tcp_of(sockets, at) {
        Some(tcp) => tcp.sends.push(owner, &frame[..len + 2]),
        None => false,
    };
    write(sockets, at);
    queued
}

/// The queue of the DNS socket's connection at slot `at` goes into its TCP
/// socket's send buffer as far as the buffer has room.
fn write(sockets: &mut [SocketStorage<'_>], at: usize) {
    let Some(tcp) = tcp_of(sockets, at) else {
        return;
    };
    let handle = tcp.handle;
    let mut sends = tcp.sends.take();
    if let Some(sock) = tcp_at(sockets, handle) {
        sends.write(sock);
    }
    if let Some(tcp) = tcp_of(sockets, at) {
        tcp.sends = sends;
    }
}

/// Drops from every connection's queue the frames not yet written whose
/// lookup `keep` refuses, given the sockets, so nothing more is sent for
/// it.
pub(super) fn retract(
    sockets: &mut [SocketStorage<'_>],
    keep: impl Fn(&[SocketStorage<'_>], u64) -> bool,
) {
    let mut at = 0;
    while at < sockets.len() {
        if let Some(tcp) = tcp_of(sockets, at) {
            let mut sends = tcp.sends.take();
            sends.retain(|owner| keep(sockets, owner));
            if let Some(tcp) = tcp_of(sockets, at) {
                tcp.sends = sends;
            }
        }
        at += 1;
    }
}

/// `Output::Close`: the engine closed its connection `key`; the TCP socket
/// closes and the connection is free again.
pub(super) fn close(sockets: &mut [SocketStorage<'_>], key: u64) {
    let Some(at) = link_of(sockets, key) else {
        return;
    };
    let Some(tcp) = tcp_of(sockets, at) else {
        return;
    };
    let handle = tcp.handle;
    tcp.free();
    if let Some(sock) = tcp_at(sockets, handle) {
        sock.close();
    }
}

impl DnsRuntime {
    /// The engine was rebuilt: its connections are gone, so every DNS
    /// connection is reset and free.
    pub(super) fn reset_links(sockets: &mut [SocketStorage<'_>]) {
        let mut at = 0;
        while at < sockets.len() {
            let handle = match tcp_of(sockets, at) {
                Some(tcp) if !matches!(tcp.link, Link::Free) => {
                    tcp.free();
                    Some(tcp.handle)
                }
                _ => None,
            };
            if let Some(handle) = handle
                && let Some(sock) = tcp_at(sockets, handle)
            {
                sock.abort();
            }
            at += 1;
        }
    }

    /// Whether a DNS connection is opening or up.
    pub(super) fn links_busy(sockets: &[SocketStorage<'_>]) -> bool {
        sockets.iter().any(|slot| match &slot.socket {
            Some(SetSocket::Dns(sock)) => sock
                .tcp
                .as_ref()
                .is_some_and(|tcp| !matches!(tcp.link, Link::Free)),
            _ => false,
        })
    }

    /// Each DNS connection, for this poll: an open that came up or failed
    /// is told to the engine, and on a connection that is up the queued
    /// query frames go on into its send buffer, the whole reply frames
    /// received are taken (`take_reply`), and its end is told to the
    /// engine. True if a query changed.
    pub(super) fn poll_links(&mut self, sockets: &mut [SocketStorage<'_>]) -> bool {
        let mut changed = false;
        let mut at = 0;
        while at < sockets.len() {
            changed |= self.poll_link(sockets, at);
            at += 1;
        }
        changed
    }

    /// The DNS connection of the socket at slot `at`, if it has one.
    fn poll_link(&mut self, sockets: &mut [SocketStorage<'_>], at: usize) -> bool {
        let Some(engine) = self.engine.as_mut() else {
            return false;
        };
        let Some(tcp) = tcp_of(sockets, at) else {
            return false;
        };
        let (handle, link) = (tcp.handle, tcp.link);
        let Some(sock) = tcp_at(sockets, handle) else {
            return false;
        };
        match link {
            Link::Free => false,
            Link::Opening { local, remote } => {
                if matches!(sock.state(), tcp::State::Established) {
                    let key = self.next_key;
                    self.next_key = key.wrapping_add(1).max(1);
                    let connection = EngineConnection {
                        key,
                        local,
                        remote,
                        client: true,
                        activity: engine.now(),
                    };
                    let _ = engine.step(EngineInput::Established(connection));
                    if let Some(tcp) = tcp_of(sockets, at) {
                        tcp.link = Link::Open { key };
                    }
                } else if !sock.is_active() {
                    let _ = engine.step(EngineInput::ConnectFailed { local, remote });
                    if let Some(tcp) = tcp_of(sockets, at) {
                        tcp.free();
                    }
                }
                false
            }
            Link::Open { key } => {
                write(sockets, at);
                self.read_link(sockets, at, handle, key)
            }
        }
    }

    /// The connection `key` of the socket at slot `at` is up: every octet
    /// received is read and each whole reply frame in it is taken, and
    /// when the server has closed its end (after its last octet was read)
    /// or a frame does not fit the framing buffer, the engine is told
    /// (`Input::Closed`) and the connection is freed.
    fn read_link(
        &mut self,
        sockets: &mut [SocketStorage<'_>],
        at: usize,
        handle: SocketHandle,
        key: u64,
    ) -> bool {
        let Some(tcp) = tcp_of(sockets, at) else {
            return false;
        };
        let mut frames = core::mem::replace(&mut tcp.frames, ManagedSlice::Borrowed(&mut []));
        let mut held = tcp.held;
        let mut changed = false;
        // Each read copies the first run of the receive ring (the second
        // run is first after it) into the framing buffer after the octets
        // held, and the whole frames read are taken before the next read.
        // Reading stops when nothing more was read, or when the frame at
        // the front fills the buffer and so can never fit it.
        let full = loop {
            let room = &mut frames[held..];
            let read = if let Some(sock) = tcp_at(sockets, handle)
                && let Ok(n) = sock.recv(|ready| {
                    let n = ready.len().min(room.len());
                    room[..n].copy_from_slice(&ready[..n]);
                    (n, n)
                }) {
                n
            } else {
                0
            };
            held += read;
            let (taken, settled) = self.take_frames(sockets, key, &frames[..held]);
            changed |= settled;
            frames.copy_within(taken..held, 0);
            held -= taken;
            let full = held == frames.len();
            if (read == 0) | full {
                break full;
            }
        };
        let ended = match tcp_at(sockets, handle) {
            Some(sock) => !matches!(sock.state(), tcp::State::Established),
            None => false,
        };
        if let Some(tcp) = tcp_of(sockets, at) {
            tcp.frames = frames;
            tcp.held = held;
        }
        if ended | full {
            if let Some(engine) = self.engine.as_mut() {
                let _ = engine.step(EngineInput::Closed { key });
            }
            if let Some(tcp) = tcp_of(sockets, at) {
                tcp.free();
            }
            if let Some(sock) = tcp_at(sockets, handle) {
                sock.close();
            }
        }
        changed
    }

    /// Each whole reply frame at the front of `held`, in order, from the
    /// connection `key`. Answers the octets taken and whether a lookup
    /// settled.
    fn take_frames(
        &mut self,
        sockets: &mut [SocketStorage<'_>],
        key: u64,
        held: &[u8],
    ) -> (usize, bool) {
        let mut settled = false;
        let mut taken = 0;
        while held.len() - taken >= 2 {
            let size = usize::from(u16::from_be_bytes([held[taken], held[taken + 1]]));
            if held.len() - taken < 2 + size {
                break;
            }
            let payload = &held[taken + 2..taken + 2 + size];
            settled |= matches!(self.take_frame(sockets, key, payload), DnsArrival::Settled);
            taken += 2 + size;
        }
        (taken, settled)
    }

    /// One whole reply frame on the connection `key`, through the same
    /// reply step as a datagram.
    fn take_frame(
        &mut self,
        sockets: &mut [SocketStorage<'_>],
        key: u64,
        payload: &[u8],
    ) -> DnsArrival {
        let Some(engine) = self.engine.as_mut() else {
            return DnsArrival::Claimed;
        };
        let Some(msg) = decode_reply(&mut self.parser, payload, TCP_MESSAGE_MAX) else {
            return DnsArrival::Claimed;
        };
        let route = EngineRoute::Tcp { key };
        take_reply(engine, sockets, &route, &msg, payload)
    }
}
