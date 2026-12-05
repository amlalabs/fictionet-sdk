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
    fn entry_len(&self, at: usize) -> Option<usize> {
        let len_at = at.checked_add(OWNER)?;
        let len_end = len_at.checked_add(2)?;
        let header = self.octets.get(len_at..len_end)?;
        let size = usize::from(u16::from_be_bytes(crate::storage::copy_array::<2>(header)?));
        OWNER.checked_add(2)?.checked_add(size)
    }

    /// The lookup that sent the frame of the entry at `at`.
    fn owner(&self, at: usize) -> Option<u64> {
        let end = at.checked_add(OWNER)?;
        let bytes = self.octets.get(at..end)?;
        Some(u64::from_be_bytes(crate::storage::copy_array::<OWNER>(
            bytes,
        )?))
    }

    /// Removes the entry at `at`; the entries after it move up.
    fn remove(&mut self, at: usize) {
        let Some(len) = self.entry_len(at) else {
            self.clear();
            return;
        };
        let Some(end) = at.checked_add(len) else {
            self.clear();
            return;
        };
        let queued = self.queued.min(self.octets.len());
        if end > queued {
            self.clear();
            return;
        }
        crate::storage::shift_left(self.octets.as_mut(), end, queued, at);
        self.queued = queued.saturating_sub(len);
    }

    /// Queues `frame`, sent by lookup `owner`, unless the room left is too
    /// short for it. True if it was queued.
    fn push(&mut self, owner: u64, frame: &[u8]) -> bool {
        let Some(start) = self.queued.checked_add(OWNER) else {
            return false;
        };
        let Some(end) = start.checked_add(frame.len()) else {
            return false;
        };
        if end > self.octets.len() {
            return false;
        }
        let Some(owner_dst) = self.octets.get_mut(self.queued..start) else {
            return false;
        };
        let _ = crate::storage::copy_prefix(owner_dst, &owner.to_be_bytes());
        let Some(frame_dst) = self.octets.get_mut(start..end) else {
            return false;
        };
        let _ = crate::storage::copy_prefix(frame_dst, frame);
        self.queued = end;
        true
    }

    /// Writes the queued frames, in order, into `sock`'s send buffer as
    /// far as it has room (SEND, RFC 9293 section 3.10.2, which takes what
    /// the buffer has room for and refuses in a state that takes no data);
    /// a frame written whole leaves the queue.
    fn write(&mut self, sock: &mut tcp::Socket<'_>) {
        while self.queued > 0 {
            let Some(end) = self.entry_len(0) else {
                self.clear();
                return;
            };
            let Some(offset) = OWNER.checked_add(self.written) else {
                self.clear();
                return;
            };
            let Some(rest) = self.octets.get(offset..end) else {
                self.clear();
                return;
            };
            // Written in place into the send buffer's free room, one run
            // at a time, then held for sending.
            let room = sock.conn.send_buffer.free_mut();
            let n = crate::storage::copy_prefix(room, rest);
            if n == 0 {
                return;
            }
            if sock.conn.send_written(n).is_err() {
                return;
            }
            self.written = self.written.saturating_add(n);
            if OWNER.saturating_add(self.written) < end {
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
            let Some(first_len) = self.entry_len(0) else {
                self.clear();
                return;
            };
            first_len
        } else {
            0
        };
        while at < self.queued {
            let Some(owner) = self.owner(at) else {
                self.clear();
                return;
            };
            if keep(owner) {
                let Some(len) = self.entry_len(at) else {
                    self.clear();
                    return;
                };
                if len == 0 {
                    self.clear();
                    return;
                }
                let Some(next) = at.checked_add(len) else {
                    self.clear();
                    return;
                };
                at = next;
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
fn link_of(sockets: &[SocketStorage<'_>], key: u64) -> Option<usize> {
    sockets.iter().position(|slot| {
        matches!(
            &slot.socket,
            Some(SetSocket::Dns(Socket {
                tcp: Some(Tcp {
                    link: Link::Open { key: own },
                    ..
                }),
                ..
            })) if *own == key
        )
    })
}

/// The socket slot of a DNS socket whose connection is free and whose TCP
/// socket is closed, ready to open.
fn free_link(sockets: &mut [SocketStorage<'_>]) -> Option<(usize, SocketHandle)> {
    let mut at = 0usize;
    while at < sockets.len() {
        let handle = match sockets.get(at).and_then(|s| s.socket.as_ref()) {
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
        at = at.saturating_add(1);
    }
    None
}

/// The DNS socket's connection at socket slot `at`.
fn tcp_of<'s, 'a>(sockets: &'s mut [SocketStorage<'a>], at: usize) -> Option<&'s mut Tcp<'a>> {
    match sockets.get_mut(at).and_then(|s| s.socket.as_mut()) {
        Some(SetSocket::Dns(sock)) => sock.tcp.as_mut(),
        _ => None,
    }
}

/// `Output::Connect`: opens a free DNS connection from `local`'s address,
/// on an ephemeral port, to `remote`. With none free, or when the TCP
/// socket refuses the open, the open fails at once
/// (`Input::ConnectFailed`).
pub(super) fn connect(
    engine: &mut DnsEngine,
    sockets: &mut [SocketStorage<'_>],
    cx: &mut Context,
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
            let started =
                tcp_at(sockets, handle).is_some_and(|sock| sock.connect(cx, to, from).is_ok());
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
    let Some(body) = frame.get_mut(2..) else {
        return false;
    };
    let Some(len) = query_wire(id, question, opt, scratch, body) else {
        return false;
    };
    let size = (len as u16).to_be_bytes();
    let _ = crate::storage::copy_prefix(&mut frame, &size);
    let Some(framed_len) = len.checked_add(2) else {
        return false;
    };
    let Some(framed) = frame.get(..framed_len) else {
        return false;
    };
    let queued = match tcp_of(sockets, at) {
        Some(tcp) => tcp.sends.push(owner, framed),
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
    let mut at = 0usize;
    while at < sockets.len() {
        if let Some(tcp) = tcp_of(sockets, at) {
            let mut sends = tcp.sends.take();
            sends.retain(|owner| keep(sockets, owner));
            if let Some(tcp) = tcp_of(sockets, at) {
                tcp.sends = sends;
            }
        }
        at = at.saturating_add(1);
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
        let mut at = 0usize;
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
            at = at.saturating_add(1);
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
        let mut at = 0usize;
        while at < sockets.len() {
            changed |= self.poll_link(sockets, at);
            at = at.saturating_add(1);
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
        let mut held = tcp.held.min(frames.len());
        let mut changed = false;
        // Each read copies the first run of the receive ring (the second
        // run is first after it) into the framing buffer after the octets
        // held, and the whole frames read are taken before the next read.
        // Reading stops when nothing more was read, or when the frame at
        // the front fills the buffer and so can never fit it.
        let full = loop {
            let room = frames.as_mut().get_mut(held..).unwrap_or(&mut []);
            let read = if let Some(sock) = tcp_at(sockets, handle)
                && let Ok(n) = sock.recv(|ready| {
                    let n = crate::storage::copy_prefix(room, ready);
                    (n, n)
                }) {
                n
            } else {
                0
            };
            held = held.saturating_add(read).min(frames.len());
            let (taken, settled) =
                self.take_frames(sockets, key, frames.as_ref().get(..held).unwrap_or(&[]));
            changed |= settled;
            let taken = taken.min(held);
            crate::storage::shift_left(frames.as_mut(), taken, held, 0);
            held = held.saturating_sub(taken);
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
        let mut taken = 0usize;
        while let Some(rest) = held.get(taken..) {
            let Some(header) = crate::storage::copy_array::<2>(rest) else {
                break;
            };
            let size = usize::from(u16::from_be_bytes(header));
            let Some(frame_end) = 2usize.checked_add(size) else {
                break;
            };
            let Some(payload) = rest.get(2..frame_end) else {
                break;
            };
            settled |= matches!(self.take_frame(sockets, key, payload), DnsArrival::Settled);
            let Some(next) = taken.checked_add(frame_end) else {
                break;
            };
            taken = next;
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

#[cfg(kani)]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_sends_push_no_panic() {
        let mut buf: [u8; 16] = kani::any();
        let queued: usize = kani::any();
        let owner: u64 = kani::any();
        let frame: [u8; 4] = kani::any();
        let frame_len: usize = kani::any();
        kani::assume(frame_len <= 4);

        let mut sends = Sends::new(ManagedSlice::Borrowed(&mut buf[..]));
        sends.queued = queued;
        let _ = sends.push(owner, &frame[..frame_len]);
    }

    #[kani::proof]
    #[kani::unwind(4)]
    fn kani_sends_retain_no_panic() {
        let mut buf: [u8; 12] = kani::any();
        let mut sends = Sends::new(ManagedSlice::Borrowed(&mut buf[..]));
        let q: usize = kani::any();
        let w: usize = kani::any();
        kani::assume(q <= 12 && w <= 12);
        sends.queued = q;
        sends.written = w;
        sends.retain(|o| (o & 1) == 0);
        assert!(sends.queued <= 12);
    }

    #[kani::proof]
    #[kani::unwind(14)]
    fn kani_take_frames_arbitrary_bytes_no_panic() {
        let held: [u8; 8] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 8);
        let mut runtime = DnsRuntime::new();
        let mut storage: [SocketStorage<'_>; 0] = [];
        let (taken, _) = runtime.take_frames(&mut storage, 1, &held[..len]);
        assert!(taken <= len);
    }
}

#[cfg(test)]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod tests {
    use super::*;

    #[test]
    fn sends_push_near_max_queued_does_not_overflow() {
        let mut buf = [0u8; 32];
        let mut sends = Sends::new(ManagedSlice::Borrowed(&mut buf[..]));
        sends.queued = usize::MAX - 4;
        assert!(!sends.push(1, &[0, 2, 0xaa, 0xbb]));
    }
}
