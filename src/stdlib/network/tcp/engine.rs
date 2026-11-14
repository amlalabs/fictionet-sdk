//! The TCP endpoint as a [layer](fictionet::stdlib::layer): whole IP
//! packets below, one byte-stream child per connection above.
//!
//! [`TcpLayer`] owns everything one machine's TCP keeps: the smoltcp
//! context and socket set, the listeners with their backlogs and SYN
//! cookies, the handshake answers and segment options a listener supplies,
//! the chunks each connection retains, keepalive, retransmission and TIME-WAIT,
//! the orphans of closed connections, and what a closed port or a SYN from
//! port 0 gets. Its time and entropy come from the [`Env`] of each call; it
//! never polls an interface, sleeps, or spawns a task. Resource availability
//! wakes its owner through the explicit environment's waker.
//!
//! The async [`Endpoint`](super::Endpoint) runs one of these behind its
//! handles: its task feeds packets in and sends packets out, and its
//! listeners and connections send commands and read the events that come
//! up. A world can instead put applications straight on the children with
//! [`Children`](fictionet::stdlib::layer::Children).

use super::*;
use fictionet::{Checksums, Packet};

use core::convert::Infallible;
use std::sync::Weak;

use fictionet::Entropy;
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Charge, Child, ChildId, Chunk, Closing, CommandOf, Env, EventOf,
    Layer, MessageCommand, MessageEvent, Messages, MuxEvent, MuxOp, PacketCommand, PacketEvent,
    Packets, Pool, ScopeSource, Slots, StreamCommand, StreamEvent,
};
use fictionet::stdlib::network::Transport;
use fictionet::stdlib::network::blocks::PacketBlocks;
use fictionet::stdlib::network::packet::{CheckedIpPacket, Sort};
use fictionet::stdlib::network::transport::{
    Request, Tcp, TcpControl, TcpNotice, TcpOpening, TcpOrigin,
};

#[cfg(test)]
#[path = "tests.rs"]
mod tests;

/// Events waiting for the layer above, past which no new data, connection
/// or packet is taken in until the layer above takes some.
const UP_ROOM: usize = 64;
/// The most bytes one data event carries.
pub(super) const DATA_MAX: usize = 64 * 1024;
/// Initial socket and listener places, grown together before admitting more.
const STORAGE_FLOOR: usize = 4;

/// An event for the layer above.
type Up = MuxEvent<ByteStream, Messages<TcpNotice, TcpControl>, TcpOpening>;

/// The time smoltcp counts in, from the run's.
pub(super) fn smol(now: Instant) -> smoltcp::time::Instant {
    smoltcp::time::Instant::from_micros(now.since_start().as_micros() as i64)
}

/// The run's time, from smoltcp's.
pub(super) fn unsmol(at: smoltcp::time::Instant) -> Instant {
    Instant::from_since_start(Duration::from_micros(at.total_micros().max(0) as u64))
}

/// The first SYN and the listener's accepted reply.
struct Attempt {
    syn: Arc<[TcpOption]>,
    added: Vec<TcpOption>,
    syn_ipv4: Option<Vec<Ipv4Option>>,
    ipv4_reply: Ipv4Reply,
}

/// One arriving segment, as much as a reset in answer to it needs.
#[derive(Clone, Copy)]
struct Arrived {
    /// Its source.
    from: SocketAddr,
    /// Its destination.
    to: SocketAddr,
    seq: u32,
    /// Its acknowledgment number, when the ACK flag is set.
    ack: Option<u32>,
    /// SEG.LEN: its payload bytes, plus one each for SYN and FIN.
    len: u32,
    /// Its payload bytes.
    payload: usize,
}

impl Arrived {
    /// `t`, a segment from `from` to `to` that smoltcp parsed, with
    /// `payload` bytes of data.
    fn of(from: SocketAddr, to: SocketAddr, t: &[u8], payload: usize) -> Arrived {
        let flags = t[13];
        Arrived {
            from,
            to,
            seq: u32::from_be_bytes([t[4], t[5], t[6], t[7]]),
            ack: (flags & 0x10 != 0).then(|| u32::from_be_bytes([t[8], t[9], t[10], t[11]])),
            len: payload as u32 + u32::from(flags & 0x02 != 0) + u32::from(flags & 0x01 != 0),
            payload,
        }
    }

    /// The RST that answers this segment when it may not open or join a
    /// connection (RFC 9293 section 3.10.7.1): with the sequence number
    /// the segment acknowledged, or with sequence number 0 and an ACK of
    /// the segment when it had no ACK. It has window 0 and `options`, whole
    /// options from [`encode`], as its only options.
    fn reset(&self, options: &[u8]) -> Vec<u8> {
        let (seq, ack) = match self.ack {
            Some(ack) => (ack, None),
            None => (0, Some(self.seq.wrapping_add(self.len))),
        };
        segment(self.to, self.from, seq, ack, 0x04, 0, options)
    }
}

/// Sets ECE on `packet`, a segment from `local` to `remote` whose TCP
/// header and payload are the bytes at `tcp`, and mends its sum: the
/// congestion the peer's packets met is echoed back to it (RFC 3168
/// section 6.1.3). A segment sent in place shares its bytes with the chunk
/// the socket keeps, so the flag goes on a copy of its own.
pub(super) fn echo_congestion(
    packet: &mut Packet,
    tcp: std::ops::Range<usize>,
    local: IpAddr,
    remote: IpAddr,
) {
    if packet.get_mut().is_none() {
        *packet = Packet::new(packet.to_vec());
    }
    let bytes = packet.get_mut().expect("a packet of its own");
    let t = &mut bytes[tcp];
    t[13] |= 0x40;
    t[16..18].fill(0);
    let sum = transport_checksum(local, remote, TCP, t);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
}

/// A TCP segment with no payload from `from` to `to`, in an IP packet with
/// the header [`packet`](fictionet::stdlib::network::ip::packet) writes.
/// `flags` gets ACK added when there is an `ack`, and `options` are whole
/// options, padded here with End of Option List.
fn segment(
    from: SocketAddr,
    to: SocketAddr,
    seq: u32,
    ack: Option<u32>,
    flags: u8,
    window: u16,
    options: &[u8],
) -> Vec<u8> {
    let area = options.len().div_ceil(4) * 4;
    let mut t = vec![0; 20 + area];
    t[0..2].copy_from_slice(&from.port().to_be_bytes());
    t[2..4].copy_from_slice(&to.port().to_be_bytes());
    t[4..8].copy_from_slice(&seq.to_be_bytes());
    t[8..12].copy_from_slice(&ack.unwrap_or(0).to_be_bytes());
    t[12] = ((20 + area) / 4) as u8 * 16;
    t[13] = flags | if ack.is_some() { 0x10 } else { 0 };
    t[14..16].copy_from_slice(&window.to_be_bytes());
    t[20..20 + options.len()].copy_from_slice(options);
    let sum = transport_checksum(from.ip(), to.ip(), TCP, &t);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    fictionet::stdlib::network::ip::packet(from.ip(), to.ip(), TCP, &t).into_vec()
}

/// An HMAC-SHA256 key of 32 bytes from the run's random stream.
fn secret(entropy: &dyn Entropy) -> ring::hmac::Key {
    let mut key = [0; 32];
    entropy.fill_random(&mut key);
    ring::hmac::Key::new(ring::hmac::HMAC_SHA256, &key)
}

/// Appends the address and port of each of `ends`.
pub(super) fn put_ends(message: &mut Vec<u8>, ends: [SocketAddr; 2]) {
    for end in ends {
        match end.ip() {
            IpAddr::V4(a) => message.extend_from_slice(&a.octets()),
            IpAddr::V6(a) => message.extend_from_slice(&a.octets()),
        }
        message.extend_from_slice(&end.port().to_be_bytes());
    }
}

/// The key of an endpoint's initial sequence numbers, which each of its
/// connections' procs keeps a copy of.
#[derive(Clone)]
pub(super) struct Sequences(ring::hmac::Key);

impl Sequences {
    /// A key drawn from `entropy`.
    pub(super) fn new(entropy: &dyn Entropy) -> Sequences {
        Sequences(secret(entropy))
    }

    /// The initial sequence number of a connection from `local` to
    /// `remote` that starts at `now`, as RFC 6528 section 3 has it: the
    /// first 32 bits of an HMAC-SHA256 of the endpoints, plus a clock that
    /// ticks every 4 microseconds. A peer learns nothing from its own
    /// connections' numbers about those of another address or port, and
    /// a new connection on the same endpoints starts past the old one.
    fn initial(&self, local: SocketAddr, remote: SocketAddr, now: smoltcp::time::Instant) -> u32 {
        let mut message = Vec::with_capacity(36);
        put_ends(&mut message, [local, remote]);
        let tag = ring::hmac::sign(&self.0, &message);
        let t = tag.as_ref();
        let clock = (now.total_micros().max(0) as u64 / 4) as u32;
        u32::from_be_bytes([t[0], t[1], t[2], t[3]]).wrapping_add(clock)
    }

    /// The smoltcp context of a machine with address `addr` at `now`,
    /// whose initial sequence numbers come from this key.
    pub(super) fn context(&self, addr: IpAddr, now: Instant) -> TcpContext {
        let sequences = self.clone();
        let config = Config {
            initial_seq: Box::new(move |local, remote, now| {
                sequences.initial(local.into(), remote.into(), now)
            }),
            ip_addr: addr.into(),
        };
        TcpContext::new(config, MTU, smol(now))
    }
}

/// The packets going into and out of smoltcp.
///
/// smoltcp reads a packet where it arrived, in the chunk the layer below
/// handed up, and writes each packet it sends into a block of the engine's
/// [`Pool`]. A block goes back to that pool when whoever took the packet
/// last drops it, so in a steady exchange the engine sends in the same
/// blocks again and allocates none. Data blocks are charged on admission;
/// control blocks have their own reserve, so a full data budget cannot
/// prevent an acknowledgement from leaving.
#[derive(Default)]
pub(super) struct Output {
    /// What smoltcp sent since the endpoint last looked at its packets.
    pub(super) tx: Vec<Packet>,
    /// Packets the endpoint has looked at, for the layer below to take.
    out: VecDeque<Packet>,
    /// Where smoltcp's packets are written, once the engine's storage is
    /// reserved.
    pool: Option<Pool>,
    /// The original owner pays for data and replenishes control blocks.
    budget: Option<Budget>,
    /// Acquired before processing input that may need an immediate reply.
    reply: Option<Chunk>,
    /// A data allocation retried after memory becomes available.
    data: Option<Chunk>,
    waiting_control: bool,
    waiting_data: bool,
    /// Gets the engine visited when an outstanding control block returns.
    task: Option<Waker>,
    /// What its packets are written in.
    blocks: Blocks,
    /// The IPv4 header fields of what the endpoint sends.
    wire: Wire,
    /// The next identification, when the endpoint shares one counter.
    next_id: u16,
}

/// Two outputs go on the same when they hold the same packets, written
/// and ready, write the same way, and wait for the same blocks. A
/// connection's output draws on no pool or budget, so those are not read.
#[cfg(feature = "explore")]
impl PartialEq for Output {
    fn eq(&self, other: &Output) -> bool {
        self.tx == other.tx
            && self.out == other.out
            && self.reply == other.reply
            && self.data == other.data
            && self.waiting_control == other.waiting_control
            && self.waiting_data == other.waiting_data
            && self.blocks == other.blocks
            && self.wire == other.wire
            && self.next_id == other.next_id
    }
}

#[cfg(feature = "explore")]
impl Eq for Output {}

#[cfg(feature = "explore")]
impl std::hash::Hash for Output {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.tx.hash(state);
        self.out.hash(state);
        self.next_id.hash(state);
    }
}

/// What an [`Output`] writes its packets in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Blocks {
    /// Blocks of the engine's pool, paid by its budget; a piece of a chunk
    /// the socket alone holds goes out in place.
    #[default]
    Pooled,
    /// Blocks of the network's [`PacketBlocks`], paid by the network. A
    /// connection proc's segments are the network's once posted, so a drop
    /// elsewhere never changes what the proc counts, and a fork's copy of
    /// one, which is unpaid, has the same capacity and counts the same. The
    /// proc counts the ones it has not posted by their capacity.
    Network,
}

/// The bytes of one of the engine's packet blocks: room for a header in
/// front of an MTU of packet, and slack.
pub(super) const PACKET_SLOT: usize = 2048;

/// The TTL, Don't Fragment and identification one IPv4 segment gets from
/// the wire, or nothing to change.
#[derive(Clone, Copy)]
struct Stamp(Option<(u8, bool, Option<u16>)>);

impl Stamp {
    /// Writes the fields into the IPv4 header at the front of `packet` and
    /// mends its sum. The TCP sum does not cover them.
    fn apply(self, packet: &mut [u8]) {
        let Some((ttl, dont_fragment, id)) = self.0 else {
            return;
        };
        let len = usize::from(packet[0] & 15) * 4;
        if let Some(id) = id {
            packet[4..6].copy_from_slice(&id.to_be_bytes());
        }
        packet[6] = packet[6] & !0x40 | if dont_fragment { 0x40 } else { 0 };
        packet[8] = ttl;
        fictionet::stdlib::network::ip::set_header_checksum(&mut packet[..len]);
    }
}

impl Output {
    /// Whether the output allowance is used up: smoltcp may not send
    /// until the layer below takes some packets.
    pub(super) fn full(&self) -> bool {
        self.tx.len() + self.out.len() >= EGRESS_PACKETS
    }

    /// Writes one segment: the IP and TCP headers in front of `piece`, the
    /// payload the socket retains, or of the payload `tcp` carries itself.
    /// A piece that is all of a chunk the socket alone holds, with room for
    /// the headers in front, goes out as that chunk, with no copy; any
    /// other is copied after the headers into a block of the pool. The
    /// sums are computed here, so the packet is marked verified.
    fn emit(
        &mut self,
        ip: smoltcp::wire::IpRepr,
        tcp: TcpRepr<'_>,
        piece: Option<stcp::Piece<'_>>,
    ) -> Result<(), ()> {
        let mut next = self.next_id;
        let emitted = self.emit_with(
            ip,
            tcp,
            piece,
            &mut || {
                let id = next;
                next = id.wrapping_add(1);
                Some(id)
            },
            None,
        );
        self.next_id = next;
        emitted
    }

    /// Writes one segment as [`emit`](Self::emit) does, with the IPv4
    /// identification, when the wire shares one counter, from `shared`:
    /// a connection's proc draws it from its machine's counter in the
    /// network's state. `None` leaves the connection's own. A connection's
    /// output writes in `network`, the network's blocks; the engine's
    /// writes in its own pool and is given none.
    pub(super) fn emit_with(
        &mut self,
        ip: smoltcp::wire::IpRepr,
        tcp: TcpRepr<'_>,
        piece: Option<stcp::Piece<'_>>,
        shared: &mut impl FnMut() -> Option<u16>,
        network: Option<&PacketBlocks>,
    ) -> Result<(), ()> {
        if self.full() {
            return Err(());
        }
        assert!(!IpAddr::from(ip.dst_addr()).is_unspecified());
        let len = ip.buffer_len();
        if len > MTU {
            return Ok(());
        }
        let payload = piece.as_ref().map_or(0, stcp::Piece::len);
        let header = len - payload;
        let ipv4 = matches!(ip, smoltcp::wire::IpRepr::Ipv4(_));
        let stamp = self.stamp(ipv4, tcp.is_reset(), shared);
        // Writes the headers, and the sums over them and the payload that
        // follows them in `bytes`.
        let headers = |bytes: &mut [u8]| {
            ip.emit(&mut *bytes);
            stamp.apply(bytes);
            tcp.emit(
                &mut TcpPacket::new_unchecked(&mut bytes[ip.header_len()..]),
                &ip.src_addr(),
                &ip.dst_addr(),
            );
        };
        let mut piece = piece;
        let in_place = match piece.as_mut() {
            Some(piece) if self.blocks == Blocks::Pooled => piece.in_place(header, headers),
            _ => None,
        };
        let packet = match (in_place, piece) {
            (Some(packet), _) => packet,
            (None, Some(piece)) => self
                .block(len, piece.is_probe(), network, |bytes| {
                    bytes[header..].copy_from_slice(piece.bytes());
                    headers(bytes);
                })
                .ok_or(())?,
            (None, None) => self.block(len, true, network, headers).ok_or(())?,
        };
        let checksums = Checksums {
            ip_header: true,
            transport: true,
        };
        self.tx.push(Packet::verified(packet, checksums));
        Ok(())
    }

    /// The IPv4 header fields the wire gives the next segment, a reset or
    /// not, with its identification from `shared` when the wire shares one
    /// counter. Nothing for IPv6, or with core's own wire.
    fn stamp(&self, ipv4: bool, reset: bool, shared: &mut impl FnMut() -> Option<u16>) -> Stamp {
        if !ipv4 || self.wire == Wire::default() {
            return Stamp(None);
        }
        let id = (self.wire.identification == Identification::Shared)
            .then(shared)
            .flatten();
        let fields = if reset {
            self.wire.resets
        } else {
            self.wire.segments
        };
        Stamp(Some((fields.ttl, fields.dont_fragment, id)))
    }

    /// Sends a segment the engine wrote itself, a reset or a SYN cookie's
    /// SYN-ACK, with the wire's header fields.
    fn push(&mut self, mut packet: Vec<u8>) {
        let ipv4 = packet.first().is_some_and(|b| b >> 4 == 4);
        let flags = usize::from(packet.first().map_or(0, |b| b & 15)) * 4 + 13;
        let reset = packet.get(flags).is_some_and(|f| f & 4 != 0);
        let mut next = self.next_id;
        let stamp = self.stamp(ipv4, reset, &mut || {
            let id = next;
            next = id.wrapping_add(1);
            Some(id)
        });
        self.next_id = next;
        stamp.apply(&mut packet);
        self.tx.push(Packet::new(packet));
    }

    /// The output of one connection's proc, with the wire's header fields:
    /// each segment is written in an allocation of its own that nothing
    /// pays for, since it is the network's once posted. Its IPv4
    /// identifications come from the machine's counter when the wire
    /// shares one, and from the socket otherwise.
    pub(super) fn for_connection(wire: Wire) -> Output {
        Output {
            wire,
            blocks: Blocks::Network,
            ..Output::default()
        }
    }

    /// The bytes of the packets it holds that have not left, by their
    /// capacity.
    pub(super) fn unposted(&self) -> usize {
        (self.tx.iter().chain(&self.out))
            .map(|packet| packet.chunk().capacity())
            .sum()
    }

    /// The wire's header fields and choices.
    pub(super) fn wire(&self) -> Wire {
        self.wire
    }

    /// Whether data waits for a block that its budget refused, while
    /// control segments may still leave.
    pub(super) fn waiting_data(&self) -> bool {
        self.waiting_data
    }

    /// Hands what smoltcp sent since the last call on as ready to leave,
    /// after `mark` sees each packet.
    pub(super) fn ready_sent(&mut self, mut mark: impl FnMut(&mut Packet)) {
        for mut packet in self.tx.drain(..) {
            mark(&mut packet);
            self.out.push_back(packet);
        }
    }

    /// The next packet ready to leave.
    pub(super) fn take_ready(&mut self) -> Option<Packet> {
        self.out.pop_front()
    }

    /// Puts back a packet [`take_ready`](Self::take_ready) gave, first in
    /// line, when it could not leave yet.
    pub(super) fn put_back(&mut self, packet: Packet) {
        self.out.push_front(packet);
    }

    /// Whether it holds packets that have not left.
    pub(super) fn holds(&self) -> bool {
        !self.tx.is_empty() || !self.out.is_empty()
    }

    /// A copy of a connection's output, as a fork of its proc holds it:
    /// unpaid copies of the packets that have not left, which the fork
    /// sends on its own. It shares nothing with this one.
    pub(super) fn fork_for_connection(&self) -> Output {
        debug_assert_eq!(self.blocks, Blocks::Network, "a connection's output");
        Output {
            tx: self.tx.iter().map(fictionet_buf::Fork::fork).collect(),
            out: self.out.iter().map(fictionet_buf::Fork::fork).collect(),
            blocks: Blocks::Network,
            wire: self.wire,
            next_id: self.next_id,
            ..Output::default()
        }
    }

    /// Keeps room for a reply before the socket consumes an incoming
    /// segment: processing may advance acknowledgement state immediately.
    fn reserve_reply(&mut self) -> bool {
        if self.reply.is_none()
            && let (Some(pool), Some(budget)) = (&self.pool, &self.budget)
        {
            self.reply = pool.take_control(0).or_else(|| pool.take(budget, 0));
            while self.reply.is_none()
                && self
                    .task
                    .as_ref()
                    .is_some_and(|task| pool.wait_for_return(task))
            {
                self.reply = pool.take_control(0);
            }
        }
        self.waiting_control = self.reply.is_none();
        !self.waiting_control
    }

    fn reserve_data(&mut self) -> bool {
        if self.data.is_none()
            && let (Some(pool), Some(budget)) = (&self.pool, &self.budget)
        {
            self.data = pool.take(budget, 0);
        }
        self.waiting_data = self.data.is_none();
        !self.waiting_data
    }

    /// A paid packet, with every byte written before it is exposed. Data
    /// never spends the reserve needed for replies and window updates.
    /// A connection's output writes each in a block of the network's.
    fn block(
        &mut self,
        len: usize,
        control: bool,
        network: Option<&PacketBlocks>,
        write: impl FnOnce(&mut [u8]),
    ) -> Option<Chunk> {
        if self.blocks == Blocks::Network {
            let network = network.expect("a connection's output is given the network's blocks");
            return Some(network.write(len, write));
        }
        let mut block = if control {
            if !self.reserve_reply() {
                return None;
            }
            self.reply.take()?
        } else {
            if !self.reserve_data() {
                return None;
            }
            self.data.take()?
        };
        block.fill(|room| {
            write(&mut room[..len]);
            len
        })?;
        Some(block)
    }
}

/// A socket's name inside [`TcpLayer`]: its slot in the socket set, and
/// the slot's generation when the socket took it.
///
/// A slot is reused once its socket goes, in the next generation, so an
/// id outlives its socket harmlessly: it no longer finds a socket or a
/// connection. Ids order by slot, which is the socket set's own scan
/// order, so every order the engine keeps by id is a function of the
/// sockets' history alone.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) struct Id {
    slot: SocketHandle,
    generation: u64,
}

impl std::hash::Hash for Id {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.generation.rotate_left(32) ^ self.slot.index() as u64);
    }
}

/// What the engine keeps for one slot of the socket set.
#[derive(Default)]
struct Slot {
    /// The generation of the slot's socket, or of the next one while the
    /// slot is empty.
    generation: u64,
    /// The slot holds a socket.
    used: bool,
    /// The connection of the slot's socket. A listening socket has none.
    conn: Option<Conn>,
}

/// The sockets and their connections, in one slab indexed by the socket
/// set's slots. Each slot carries a generation, so a stale [`Id`] finds
/// nothing. Slots are reused lowest first, as the socket set reuses
/// them, and are never moved: the slab grows to the most sockets held at
/// once and keeps its slots. Transport changes and application credit
/// share the socket set's retained queue.
pub(super) struct Sockets {
    set: SocketSet<SegmentsOnWire>,
    /// One per slot of `set`, empty slots included.
    slots: Vec<Slot>,
    /// How many slots hold a socket.
    live: usize,
    /// The socket refreshed last, so the next refresh starts after it.
    after: Option<Id>,
}

impl Sockets {
    fn new() -> Self {
        Self {
            set: SocketSet::default(),
            slots: Vec::new(),
            live: 0,
            after: None,
        }
    }

    fn add(&mut self, socket: EngineSocket) -> Id {
        let slot = self.set.add(socket);
        if slot.index() == self.slots.len() {
            self.slots.push(Slot::default());
        }
        let entry = &mut self.slots[slot.index()];
        assert!(!entry.used && entry.conn.is_none(), "a free slot");
        entry.used = true;
        self.live += 1;
        Id {
            slot,
            generation: entry.generation,
        }
    }

    /// The slot of `id`, while its socket is there.
    fn slot(&self, id: Id) -> Option<&Slot> {
        self.slots
            .get(id.slot.index())
            .filter(|s| s.used && s.generation == id.generation)
    }

    fn slot_mut(&mut self, id: Id) -> Option<&mut Slot> {
        self.slots
            .get_mut(id.slot.index())
            .filter(|s| s.used && s.generation == id.generation)
    }

    /// Removes the socket of `id` and its connection, if it still has one.
    /// The slot's next socket gets the next generation.
    fn remove(&mut self, id: Id) -> EngineSocket {
        let entry = self.slot_mut(id).expect("a live socket");
        entry.used = false;
        entry.conn = None;
        entry.generation += 1;
        self.live -= 1;
        self.set.remove(id.slot)
    }

    /// Whether the socket of `id` is still there.
    fn contains(&self, id: Id) -> bool {
        self.slot(id).is_some()
    }

    /// How many sockets there are.
    fn len(&self) -> usize {
        self.live
    }

    /// The socket set's handle on the socket of `id`.
    fn handle(&self, id: Id) -> SocketHandle {
        assert!(self.contains(id), "a live socket");
        id.slot
    }

    fn get(&self, id: Id) -> &EngineSocket {
        self.set.get(self.handle(id))
    }

    fn get_mut(&mut self, id: Id) -> &mut EngineSocket {
        assert!(self.contains(id), "a live socket");
        self.set.get_mut(id.slot)
    }

    /// The connection of `id`, while its socket has one.
    fn conn(&self, id: Id) -> Option<&Conn> {
        self.slot(id)?.conn.as_ref()
    }

    fn conn_mut(&mut self, id: Id) -> Option<&mut Conn> {
        self.slot_mut(id)?.conn.as_mut()
    }

    /// Gives the socket of `id` its connection.
    fn insert_conn(&mut self, id: Id, conn: Conn) {
        let entry = self.slot_mut(id).expect("a live socket");
        assert!(entry.conn.is_none(), "one connection per socket");
        entry.conn = Some(conn);
    }

    /// Takes the connection of `id` away, keeping its socket.
    fn take_conn(&mut self, id: Id) -> Option<Conn> {
        self.slot_mut(id)?.conn.take()
    }

    /// The socket of `id` and its connection, together.
    fn socket_and_conn(&mut self, id: Id) -> (&mut EngineSocket, &mut Conn) {
        assert!(self.contains(id), "a live socket");
        let conn = self.slots[id.slot.index()]
            .conn
            .as_mut()
            .expect("a connection");
        (self.set.get_mut(id.slot), conn)
    }

    /// Every connection, in slot order.
    fn conns(&self) -> impl Iterator<Item = (Id, &Conn)> {
        self.set.iter().filter_map(|(slot, _)| {
            let conn = self.slots[slot.index()].conn.as_ref()?;
            Some((self.id_of(slot), conn))
        })
    }

    /// The id of the socket in `slot`.
    fn id_of(&self, slot: SocketHandle) -> Id {
        let s = &self.slots[slot.index()];
        assert!(s.used, "a live socket");
        Id {
            slot,
            generation: s.generation,
        }
    }

    fn mark(&mut self, id: Id) {
        assert!(self.contains(id), "a live socket");
        self.set.mark_changed(id.slot);
    }

    fn acknowledge(&mut self, id: Id) {
        if self.contains(id) {
            self.set.acknowledge_changed(id.slot);
        }
    }

    fn pending(&self) -> usize {
        self.set.changed().len()
    }

    fn next(&mut self) -> Option<Id> {
        let id = self.id_of(self.set.changed().next()?);
        self.after = Some(id);
        Some(id)
    }

    /// Orders the pending observations by id, starting after the socket
    /// refreshed last.
    fn prepare_refresh(&mut self) -> usize {
        let (after, slots) = (self.after, &self.slots);
        self.set.order_changed(|slot| {
            let id = Id {
                slot,
                generation: slots[slot.index()].generation,
            };
            (after.is_some_and(|after| id <= after), id)
        });
        self.pending()
    }
}

/// Hashes an [`Id`] by one multiplication. The engine makes the ids
/// itself from its own slots, so a keyed hash defends against nothing
/// here; maps keyed by addresses the peer chooses keep the default one.
#[derive(Default)]
pub(super) struct IdHasher(u64);

/// The hasher of a map keyed by [`Id`].
pub(super) type ById = std::hash::BuildHasherDefault<IdHasher>;

impl std::hash::Hasher for IdHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(8) ^ u64::from(b)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0 ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

/// One machine's TCP as a layer: `Packets<CheckedIpPacket, Packet>` below, the
/// [`Tcp`] mux above. See the [module docs](super).
///
/// The endpoint owns the input path and supplies checked packets sorted to TCP.
/// Each independent network has its own IP and TCP layers.
///
/// # The layer above
///
/// Connections are children. A listener ([`TcpControl::Listen`]) takes
/// handshakes into its backlog, and each [`TcpControl::Accept`] lets one
/// that finished open a child, as `accept(2)` would; until then it counts
/// against the backlog, so a host that stops accepting gets SYN cookies or
/// dropped SYNs, as the listener's settings say. A [`TcpControl::Connect`]
/// opens its child at once, with [`TcpOrigin::Connected`]: the child gets
/// credit to write once the handshake is done, and a handshake that fails
/// is reported with [`TcpNotice::ConnectFailed`] and closes the child.
///
/// A child's stream works as a socket does. Data comes up within the
/// credit the layer above grants, straight from the receive buffer, so the
/// window opens only as the layer above reads. Credit for writing is the
/// room in the send buffer, and [`StreamEvent::Written`] says the send
/// buffer took the bytes, nothing more. [`StreamCommand::End`] sends the
/// FIN after every queued byte is acknowledged. [`StreamEvent::Ended`]
/// comes after the peer's FIN and every byte before it, and
/// [`StreamEvent::Reset`] when the connection was reset (at once) or
/// closed (after what was left to read).
///
/// Closing a child is `close(2)`: the connection finishes closing on its
/// own, with a FIN after what was written, or a RST if the layer above
/// left received bytes unread. A connection keeps what [`TcpControl::Hold`]
/// gave it until it is reset, reaches TIME-WAIT, times out or is forgotten,
/// whether or not its child is still open, and then [`TcpNotice::Gone`]
/// names it.
///
/// # Time, entropy and memory
///
/// The endpoint keeps one timer, armed after each step for the earliest
/// retransmission, keepalive, handshake, orphan or TIME-WAIT it waits
/// for, and disarmed while its output is full: room below gets it
/// stepped instead. While it waits for memory to send, it keeps only the
/// times that need none, and memory freed gets it stepped.
/// The endpoint draws from the [`Env`]'s entropy only for each new socket's
/// IPv4 identification, when [`Settings::ipv4_id`] asks for it, and for its
/// keys and first ephemeral port when it is made.
///
/// Each socket's places for the chunks it retains are charged to the
/// [`Env`]'s budget before the socket is made: a SYN or a cookie that does
/// not fit is dropped, and a connect fails as refused. A socket keeps the
/// chunks segments arrived in, with the payment they came with, and bytes
/// that came unpaid are charged to the budget it was made with as they
/// arrive, or not taken. Data comes up in those chunks, and writes are kept
/// as the chunks they came in. The endpoint copies a byte to gather short
/// pieces, and to send one in a packet of its own when its chunk has no
/// room for the headers in front, or a packet sent before still holds it.
/// Packet storage and event queues are reserved on the first environment's
/// budget; socket and listener bookkeeping reserves further capacity there
/// before growth.
/// Answers, segment-option callbacks and the cookie codec run inside the endpoint
/// and their allocations are not measured.
pub struct TcpLayer {
    pub(super) addr: IpAddr,
    pub(super) context: TcpContext,
    pub(super) sockets: Sockets,
    /// What each socket's places for retained chunks are charged to the
    /// budget, given back when the socket goes.
    reserved: HashMap<Id, Charge, ById>,
    pub(super) output: Output,
    /// Listener maintenance in ascending port order.
    pub(super) listeners: BTreeMap<u16, Listen>,
    /// Connections by (local, remote), to note RSTs and FINs.
    pub(super) by_tuple: HashMap<(SocketAddr, SocketAddr), Id>,
    /// Local ports in use by listeners (counted once) and connections.
    pub(super) ports: HashMap<u16, usize>,
    next_port: u16,
    /// Connections the layer above closed, removed once they close.
    pub(super) orphans: Vec<Id>,
    /// Handshakes that may have left SYN-RECEIVED since housekeeping last
    /// looked: those a segment reached, and those aborted. Only a segment
    /// or an abort moves a handshake on, so housekeeping looks at these
    /// alone, however many handshakes wait.
    pub(super) touched: Vec<Id>,
    /// Retired orphans, in the order housekeeping first saw TIME-WAIT.
    pub(super) time_wait: VecDeque<Id>,
    pub(super) stopped: bool,
    /// Each new socket's receive and send buffer, in bytes.
    buffer: usize,
    /// Connections per listening port not accepted yet: [`Options::backlog`].
    backlog: usize,
    /// The key of this endpoint's SYN cookies.
    cookie_key: [u8; 32],
    pub(super) settings: Settings,
    /// Sources whose ownership the enclosing network verifies.
    isolated_peer: Option<Box<dyn Fn(IpAddr) -> bool + Send>>,
    /// The children: which socket each one is.
    children: Slots<Id>,
    /// Events for the layer above that may pass ones it refused.
    urgent: VecDeque<Up>,
    /// Events for the layer above, in order.
    up: VecDeque<Up>,
    /// Something changed that the next step must look at.
    work: bool,
    /// The interface's clock and the handshake expiry already ran for the
    /// packets of this step.
    primed: bool,
    /// The output allowance was used up in the last step.
    saturated: bool,
    /// The end went to the layer below.
    ended: bool,
    /// How many sockets and listeners `storage` pays routing for; 0 until
    /// the first budget paid the fixed storage.
    storage_places: usize,
    /// The fixed storage and routing, charged to the first budget the
    /// engine sees. Last, so it is given back after what it pays for.
    storage: Option<Charge>,
}

/// The local port owners and the allocator's next candidate.
/// This is an ownership projection, not a snapshot of the TCP machine.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bindings {
    /// Ports owned by listeners, in ascending order.
    pub listeners: Vec<u16>,
    /// Outgoing connection endpoints, in ascending order.
    pub clients: Vec<(SocketAddr, SocketAddr)>,
    /// Reservation counts, in ascending port order.
    pub reservations: Vec<(u16, usize)>,
    /// The next ephemeral candidate.
    pub next_port: u16,
}

/// One listening port.
#[derive(Default)]
pub(super) struct Listen {
    /// Connections not accepted yet, including incomplete handshakes.
    pub(super) backlog: usize,
    /// Sockets in LISTEN, waiting for a SYN.
    pub(super) idle: Vec<Id>,
    /// Sockets that got a SYN and wait for the handshake to finish, each
    /// with when it is given up ([`Conn::gives_up`]), soonest first. So the
    /// handshakes due to be dropped are found without looking at the rest.
    pub(super) embryonic: BTreeSet<(smoltcp::time::Instant, Id)>,
    /// Connections ready for `accept`.
    pub(super) ready: VecDeque<Id>,
    /// How many of `embryonic`, the handshakes under way, each peer address
    /// has.
    pub(super) per_peer: HashMap<IpAddr, usize>,
    /// How many more connections the layer above accepts.
    accept: usize,
    /// Its say in its handshakes: [`Listener::answer`].
    answer: Option<Box<dyn Answer>>,
}

impl Listen {
    /// Where handshake `h` is in `embryonic`, if it is there.
    fn embryo(&self, h: Id, sockets: &Sockets) -> Option<(smoltcp::time::Instant, Id)> {
        let key = (sockets.conn(h)?.gives_up?, h);
        self.embryonic.contains(&key).then_some(key)
    }

    /// Takes handshake `h` out of `embryonic`. Returns whether it was there.
    fn hatch(&mut self, h: Id, sockets: &Sockets) -> bool {
        self.embryo(h, sockets)
            .is_some_and(|key| self.embryonic.remove(&key))
    }

    /// Takes back a socket that left `embryonic` because a RST returned it
    /// from SYN-RECEIVED to LISTEN, and forgets its connection. One spare
    /// listening socket is enough (`ingress` makes one when there is none),
    /// and every socket costs a little on every packet, so a burst of SYNs
    /// must not leave a pool behind. Returns whether the socket is kept as
    /// the spare; otherwise the caller removes it.
    fn relisten(
        &mut self,
        h: Id,
        sockets: &mut Sockets,
        by_tuple: &mut HashMap<(SocketAddr, SocketAddr), Id>,
    ) -> bool {
        if let Some(c) = sockets.take_conn(h) {
            by_tuple.remove(&(c.local, c.remote));
            self.left(c.remote.ip());
        }
        let spare = self.idle.is_empty();
        if spare {
            self.idle.push(h);
        }
        spare
    }

    /// One handshake from `peer` left `embryonic`: done, or gone.
    pub(super) fn left(&mut self, peer: IpAddr) {
        if let Some(n) = self.per_peer.get_mut(&peer) {
            *n -= 1;
            if *n == 0 {
                self.per_peer.remove(&peer);
            }
        }
    }
}

pub(super) struct Conn {
    pub(super) local: SocketAddr,
    pub(super) remote: SocketAddr,
    /// ECN was offered in the SYN.
    ecn: bool,
    /// Echo congestion until the peer acknowledges it with CWR.
    congestion_echo: bool,
    /// A RST arrived for this connection, or this side aborted it, or it
    /// closed while a segment was taken.
    pub(super) rst: bool,
    /// A RST arrived for this connection, or this side aborted it: its
    /// stream was reset.
    reset: bool,
    /// A FIN arrived for this connection.
    pub(super) fin: bool,
    /// This side ended its stream.
    pub(super) shut: bool,
    /// The layer above closed it: the connection is in `orphans`.
    pub(super) orphaned: bool,
    /// Closed by the layer above, and only TIME-WAIT recovery state remains.
    pub(super) retired: bool,
    /// This side connected, so it holds its local port.
    pub(super) side: Side,
    /// Our initial sequence number, from the SYN sent for this attempt.
    pub(super) iss: Option<u32>,
    /// An ICMPv4 destination-unreachable code for this pending connect.
    unreachable: Option<u8>,
    /// What the handshake carried, for a connection a listener took.
    pub(super) handshake: Handshake,
    /// When a handshake still waiting for its last ACK is dropped, or when
    /// an orphan in FIN-WAIT-2 is forgotten.
    pub(super) gives_up: Option<smoltcp::time::Instant>,
    /// Kept until a reset, retirement or socket removal: [`TcpControl::Hold`].
    held: Vec<Box<dyn std::any::Any + Send>>,
    /// Its child, until the connection is gone.
    pub(super) child: Option<ChildId>,
    /// The layer above still holds the child.
    open: bool,
    /// The [`TcpControl::Connect`] that asked for it.
    request: Option<Request>,
    /// The handshake is done: the child's stream carries bytes.
    live: bool,
    /// Bytes the layer above lets come up.
    recv_credit: u64,
    /// The receive window the layer above lent for its child's bytes
    /// ([`MuxOp::Window`]): while it keeps it, they come up made in it,
    /// already paid for on the child's budget, instead of charged to the
    /// endpoint's.
    window: Option<Weak<Charge>>,
    /// Send-buffer room granted to the layer above and not yet used.
    send_granted: u64,
    /// [`StreamEvent::Ended`] went up.
    ended_sent: bool,
    /// [`StreamEvent::Reset`] went up.
    reset_sent: bool,
    /// Its socket reached TIME-WAIT or closed on its own (its timeout, or
    /// the end of TIME-WAIT) while the layer above held the child: what
    /// it held was let go and [`TcpNotice::Gone`] said.
    released: bool,
}

impl Conn {
    pub(super) fn new(local: SocketAddr, remote: SocketAddr, side: Side) -> Conn {
        Conn {
            local,
            remote,
            ecn: false,
            congestion_echo: false,
            rst: false,
            reset: false,
            fin: false,
            shut: false,
            orphaned: false,
            retired: false,
            side,
            iss: None,
            unreachable: None,
            handshake: Handshake::default(),
            gives_up: None,
            held: Vec::new(),
            child: None,
            open: false,
            request: None,
            live: false,
            recv_credit: 0,
            window: None,
            send_granted: 0,
            ended_sent: false,
            reset_sent: false,
            released: false,
        }
    }
}

/// A socket whose receive window and send buffer are `buffer` bytes each.
/// It keeps the chunks segments and writes come in, not rings, so an idle
/// connection holds no buffer; the blocks it makes to gather short pieces
/// are charged to `budget`.
pub(super) fn new_socket(buffer: usize, budget: &Budget, pool: &Pool) -> EngineSocket {
    let mut s = stcp::Socket::new(buffer, buffer, budget.clone(), pool);
    s.set_tsval_generator(Some(|now| (now.total_micros() / 1000) as u32));
    s.set_nagle_enabled(false);
    s
}

/// What a read, write or connect on a child would get now, for the async
/// handles that wait on the events.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Nothing yet: wait for an event of the child.
    Wait,
    /// Done: the end of the stream, or an open connection.
    Done,
    /// Failed with this.
    Failed(ConnError),
}

/// The reservations a listener keeps for its connections are visited. The
/// sockets and the engine's output keep their charges in smoltcp's state
/// and the engine's own, which the audit cannot visit yet: it names them.
impl fictionet_buf::Audit for TcpLayer {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        for charge in self.reserved.values() {
            held.charge(charge);
        }
        held.unseen::<Sockets>();
        held.unseen::<Output>();
    }
}

impl TcpLayer {
    /// Reads port ownership without driving the layer or consuming events.
    pub fn bindings(&self) -> Bindings {
        let mut clients: Vec<_> = self
            .sockets
            .conns()
            .filter(|(_, c)| c.side == Side::Client)
            .map(|(_, c)| (c.local, c.remote))
            .collect();
        clients.sort_unstable();
        let mut reservations: Vec<_> = self.ports.iter().map(|(&p, &n)| (p, n)).collect();
        reservations.sort_unstable();
        Bindings {
            listeners: self.listeners.keys().copied().collect(),
            clients,
            reservations,
            next_port: self.next_port,
        }
    }

    /// TCP for a machine with address `addr` and `options`, made at `now`.
    /// Draws its keys and first ephemeral port from `entropy`.
    pub fn new(
        scopes: &ScopeSource,
        addr: IpAddr,
        options: Options,
        entropy: &dyn Entropy,
        now: Instant,
    ) -> TcpLayer {
        let mut output = Output {
            wire: options.wire,
            ..Output::default()
        };
        if options.wire.identification == Identification::Shared {
            output.next_id = entropy.random_below(1 << 16) as u16;
        }
        let mut cookie_key = [0; 32];
        entropy.fill_random(&mut cookie_key);
        let context = Sequences::new(entropy).context(addr, now);
        TcpLayer {
            storage: None,
            storage_places: 0,
            addr,
            context,
            sockets: Sockets::new(),
            reserved: HashMap::default(),
            output,
            listeners: BTreeMap::new(),
            by_tuple: HashMap::new(),
            ports: HashMap::new(),
            next_port: EPHEMERAL + entropy.random_below(65536 - EPHEMERAL as u64) as u16,
            orphans: Vec::new(),
            touched: Vec::new(),
            time_wait: VecDeque::new(),
            stopped: false,
            buffer: options.buffer,
            backlog: options.backlog,
            cookie_key,
            settings: options.settings,
            isolated_peer: None,
            children: Slots::new(scopes, usize::MAX),
            urgent: VecDeque::new(),
            up: VecDeque::new(),
            work: false,
            primed: false,
            saturated: false,
            ended: false,
        }
    }

    /// Keeps per-source flood limits only for sources `isolated` accepts:
    /// those the enclosing network keeps from being spoofed. A peer at its
    /// limit with such an address has its SYNs dropped instead of getting
    /// SYN cookies.
    pub fn limit_isolated_peers(&mut self, isolated: impl Fn(IpAddr) -> bool + Send + 'static) {
        self.isolated_peer = Some(Box::new(isolated));
    }

    /// The machine's address.
    pub fn addr(&self) -> IpAddr {
        self.addr
    }

    /// Charges the places for the chunks one more socket retains, or `None`
    /// if they do not fit.
    fn reserve(&mut self, budget: &Budget) -> Option<Charge> {
        if !self.reserve_storage(budget) || !self.make_room() {
            return None;
        }
        budget.charge(stcp::PLACES)
    }

    /// Packet buffers and event queues have fixed limits. Socket and listener
    /// routing grows on the same budget; its high water mark remains paid until
    /// the engine drops, including empty hash buckets and reusable socket slots.
    fn storage_bytes(places: usize) -> Option<usize> {
        // The output queues' places, and the packets the engine builds
        // itself (resets and handshake answers), an MTU each at most. The
        // Control packets use the pool's reserve; data blocks pay on
        // admission. The two pending blocks have fixed descriptor places.
        let fixed = 2 * UP_ROOM * size_of::<Up>()
            + EGRESS_PACKETS * MTU
            + 2 * EGRESS_PACKETS * size_of::<Packet>()
            + 2 * size_of::<Option<Chunk>>();
        // Include socket scheduling, child slots, connection and listener indexes,
        // and the terminal events a batch of socket removals can produce.
        // Four times the entries covers geometric vector/hash capacity and tree
        // nodes.
        let entry = size_of::<Option<EngineSocket>>()
            + size_of::<Slot>()
            + size_of::<Listen>()
            + size_of::<Charge>()
            + size_of::<(SocketAddr, SocketAddr)>()
            + 4 * size_of::<Up>()
            + 32 * size_of::<usize>();
        places.checked_mul(4 * entry)?.checked_add(fixed)
    }

    fn reserve_storage(&mut self, budget: &Budget) -> bool {
        if self.storage_places != 0 {
            return true;
        }
        let charge = self
            .storage
            .get_or_insert_with(|| budget.charge(0).unwrap());
        let places = STORAGE_FLOOR;
        let before = charge.bytes();
        if !charge.grow_to(Self::storage_bytes(places).unwrap()) {
            return false;
        }
        let pool = self
            .output
            .pool
            .get_or_insert_with(|| Pool::new(charge.budget(), PACKET_SLOT, EGRESS_PACKETS));
        if !pool.reserve_control(charge.budget(), EGRESS_PACKETS) {
            // Both or neither: the storage goes back until the reserve fits.
            charge.shrink_to(before);
            return false;
        }
        self.output.budget = Some(charge.budget().clone());
        self.up.reserve_exact(UP_ROOM);
        self.urgent.reserve_exact(UP_ROOM);
        self.output.tx.reserve_exact(EGRESS_PACKETS);
        self.output.out.reserve_exact(EGRESS_PACKETS);
        self.storage_places = places;
        true
    }

    fn make_room(&mut self) -> bool {
        if self.sockets.len() + self.listeners.len() < self.storage_places {
            return true;
        }
        let Some(places) = self.storage_places.checked_mul(2) else {
            return false;
        };
        let Some(bytes) = Self::storage_bytes(places) else {
            return false;
        };
        if !self.storage.as_mut().unwrap().grow_to(bytes) {
            return false;
        }
        self.storage_places = places;
        true
    }

    /// Adds a socket made by [`new_socket`], drawing its IPv4
    /// identification from `entropy` when the settings ask for it.
    pub(super) fn add_socket(&mut self, entropy: &dyn Entropy, mut s: EngineSocket) -> Id {
        s.set_settings(self.settings.socket);
        s.set_syn_mss(self.output.wire.mss);
        if let Some(id) = self.settings.ipv4_id {
            s.set_ipv4_identification(id(entropy));
        }
        s.set_timeout(self.settings.timeout.map(Into::into));
        s.set_keep_alive(self.settings.keep_alive.map(Into::into));
        if s.state() != TcpState::SynReceived {
            s.set_tsval_generator(self.settings.timestamp_clock);
        }
        if let (Some(offset), Some(local), Some(remote)) = (
            self.settings.timestamp_offset,
            s.local_endpoint(),
            s.remote_endpoint(),
        ) {
            s.set_timestamp_offset(offset(
                &self.cookie_key,
                SocketAddr::from(local).ip(),
                SocketAddr::from(remote).ip(),
            ));
        }
        self.sockets.add(s)
    }

    /// Removes a socket, with the chunks it retains, and gives back the
    /// charge for their places.
    pub(super) fn remove_socket(&mut self, h: Id) {
        self.sockets.remove(h);
        self.reserved.remove(&h);
    }

    pub(super) fn sock(&mut self, h: Id) -> &mut EngineSocket {
        self.sockets.get_mut(h)
    }

    pub(super) fn get(&self, h: Id) -> &EngineSocket {
        self.sockets.get(h)
    }

    /// The connection of `h`. Panics if its socket has none.
    fn conn(&self, h: Id) -> &Conn {
        self.sockets.conn(h).expect("a connection")
    }

    pub(super) fn take_port(&mut self, port: u16) {
        *self.ports.entry(port).or_default() += 1;
    }

    fn free_port(&mut self, port: u16) {
        if let Some(n) = self.ports.get_mut(&port) {
            *n -= 1;
            if *n == 0 {
                self.ports.remove(&port);
            }
        }
    }

    /// Forgets a connection socket entirely.
    pub(super) fn remove_conn(&mut self, h: Id) {
        if let Some(c) = self.sockets.take_conn(h) {
            self.by_tuple.remove(&(c.local, c.remote));
            if c.side == Side::Client {
                self.free_port(c.local.port());
            }
            if let Some(id) = c.child {
                self.children.remove(id);
                self.notice(TcpNotice::Gone(id));
            }
        }
        self.remove_socket(h);
    }

    /// Sends the FIN after every queued byte is acknowledged.
    /// This preserves the endpoint's shutdown packet order.
    pub(super) fn close_if_drained(&mut self, h: Id) {
        if self.conn(h).shut && self.get(h).send_queue() == 0 {
            self.sock(h).close();
        }
    }

    /// Resets the connection and says so, keeping the socket until its RST
    /// can be sent. It is gone: what it held is let go.
    fn abort(&mut self, h: Id) {
        let c = self.sockets.conn_mut(h).unwrap();
        c.rst = true;
        c.reset = true;
        c.held.clear();
        let child = c.child;
        let tell = c.open && c.live && !c.reset_sent;
        if tell {
            c.reset_sent = true;
        }
        self.sock(h).abort();
        self.touched.push(h);
        if let Some(id) = child {
            if tell {
                self.urgent
                    .push_back(MuxEvent::Child(id, StreamEvent::Reset));
            }
            self.notice(TcpNotice::Gone(id));
        }
        self.work = true;
    }

    /// Lets a socket the layer above no longer holds finish closing; it is
    /// removed once it has closed. Unread data means the application lost
    /// bytes, so the peer gets a RST, as from a kernel.
    pub(super) fn orphan(&mut self, h: Id, abort: bool) {
        if let Some(c) = self.sockets.conn_mut(h) {
            c.open = false;
            c.recv_credit = 0;
        }
        if self.stopped {
            self.remove_conn(h);
            return;
        }
        if abort || self.get(h).can_recv() {
            self.abort(h);
        } else {
            self.sockets.conn_mut(h).unwrap().shut = true;
            self.close_if_drained(h);
        }
        // An orphan should not live on keepalives. A peer that never
        // closes its side keeps it only for the configured orphan timeout
        // (tcp_fin_timeout): see `expire_orphans`.
        let timeout = self.settings.orphan_timeout;
        let s = self.sock(h);
        s.set_keep_alive(None);
        s.set_timeout(Some(timeout.into()));
        self.sockets.conn_mut(h).unwrap().orphaned = true;
        self.orphans.push(h);
        self.work = true;
    }

    /// Why a connection can no longer carry bytes, once its socket closed.
    pub(super) fn closed_reason(&self, h: Id) -> ConnError {
        let c = self.conn(h);
        if self.stopped {
            ConnError::Closed
        } else if let Some(code) = c.unreachable {
            ConnError::Unreachable(code)
        } else if c.rst {
            ConnError::Reset
        } else {
            ConnError::TimedOut
        }
    }

    /// Records the sequence number of an outgoing SYN, for ICMP checks, or
    /// of a SYN-ACK, for the connection's [`Handshake`].
    pub(super) fn sent(&mut self, packet: &mut Packet) {
        let Some(ip) = Header::parse_whole(packet) else {
            return;
        };
        let t = ip.payload(packet);
        if ip.protocol != TCP || t.len() < 20 {
            return;
        }
        let local = SocketAddr::new(ip.src, u16::from_be_bytes([t[0], t[1]]));
        let mut destination = ip.dst;
        if destination.is_ipv4() {
            for option in Ipv4Packet::new_unchecked(&*packet)
                .options_iter()
                .expect("validated IPv4 header")
            {
                match option {
                    Ipv4Option::LooseSourceRoute { pointer, routes }
                    | Ipv4Option::StrictSourceRoute { pointer, routes }
                        if usize::from(pointer) <= 3 + routes.len() * 4 =>
                    {
                        destination = (*routes.last().expect("unconsumed route slot")).into();
                        break;
                    }
                    _ => {}
                }
            }
        }
        let remote = SocketAddr::new(destination, u16::from_be_bytes([t[2], t[3]]));
        let mut refreshed = None;
        if let Some(h) = self.by_tuple.get(&(local, remote)) {
            let c = self.sockets.conn_mut(*h).unwrap();
            let seq = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
            match (c.side, t[13] & 0x12) {
                (Side::Client, 0x02) => {
                    c.iss.get_or_insert(seq);
                }
                (Side::Server, 0x12) => {
                    c.handshake.iss = seq;
                    if c.iss.replace(seq).is_some()
                        && local.is_ipv4()
                        && let Some(answer) = self
                            .listeners
                            .get(&local.port())
                            .and_then(|listener| listener.answer.as_ref())
                    {
                        refreshed = answer.retransmit_ipv4_options(&c.handshake);
                    }
                }
                _ => {}
            }
            if c.ecn && t[13] & 0x04 == 0 && (t[13] & 0x12 == 0x12 || c.congestion_echo) {
                echo_congestion(packet, ip.payload.clone(), local.ip(), remote.ip());
            }
        }
        if let Some(options) = refreshed
            && let Ok(mut bytes) = encode_ipv4_options(&options)
        {
            bytes.resize(bytes.len().div_ceil(4) * 4, 0);
            let header_len = 20 + bytes.len();
            let Ok(length) = u16::try_from(packet.len() + header_len - ip.payload.start) else {
                return;
            };
            // The header grows, so the packet is written again with the new
            // options in place of the old.
            let mut rebuilt = Vec::with_capacity(packet.len() + bytes.len());
            rebuilt.extend_from_slice(&packet[..20]);
            rebuilt.extend_from_slice(&bytes);
            rebuilt.extend_from_slice(&packet[ip.payload.start..]);
            rebuilt[0] = 0x40 | (header_len / 4) as u8;
            rebuilt[2..4].copy_from_slice(&length.to_be_bytes());
            fictionet::stdlib::network::ip::set_header_checksum(&mut rebuilt[..header_len]);
            *packet = Packet::new(rebuilt);
        }
    }

    /// Only the quoted, still-pending attempt can be failed by ICMPv4.
    fn unreachable(&mut self, message: &[u8]) {
        if message.len() < 8
            || message[0] != 3
            || message[1] == 4
            || message[1] > 15
            || checksum(message) != 0
        {
            return;
        }
        let quoted = &message[8..];
        let Some(ip) = Header::parse_truncated(quoted) else {
            return;
        };
        if !ip.src.is_ipv4()
            || ip.protocol != TCP
            || ip.fragment.is_some()
            || !Ipv4Packet::new_unchecked(quoted).verify_checksum()
        {
            return;
        }
        let t = ip.payload(quoted);
        let total = u16::from_be_bytes([quoted[2], quoted[3]]) as usize;
        // The minimum ICMP quote has only the ports and sequence number.
        if t.len() < 8 || total < ip.payload.start + 20 || (t.len() >= 14 && t[13] & 0x17 != 2) {
            return;
        }
        if quoted.len() >= total
            && TcpRepr::parse_with(
                &TcpPacket::new_unchecked(t),
                &ip.src.into(),
                &ip.dst.into(),
                self.settings.ignore_malformed_options,
                TcpSum::Check,
            )
            .is_err()
        {
            return;
        }
        let local = SocketAddr::new(ip.src, u16::from_be_bytes([t[0], t[1]]));
        let remote = SocketAddr::new(ip.dst, u16::from_be_bytes([t[2], t[3]]));
        let seq = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
        let Some(&h) = self.by_tuple.get(&(local, remote)) else {
            return;
        };
        let c = self.conn(h);
        if c.side != Side::Client
            || c.iss != Some(seq)
            || !matches!(
                self.get(h).state(),
                TcpState::SynSent | TcpState::SynReceived
            )
        {
            return;
        }
        self.sockets.conn_mut(h).unwrap().unreachable = Some(message[1]);
        self.abort(h);
    }

    /// Feeds one whole IP packet into smoltcp, charging new sockets'
    /// buffers to `budget` and drawing their IPv4 identification from
    /// `entropy`. Returns whether it was a TCP segment for this endpoint
    /// that carried data.
    ///
    /// The IP layer has already checked the packet's header and taken out
    /// any IPv6 extension headers ([`IpLayer`](fictionet::stdlib::network::packet::IpLayer)).
    pub(super) fn ingress(
        &mut self,
        entropy: &dyn Entropy,
        budget: &Budget,
        now: smoltcp::time::Instant,
        packet: Packet,
    ) -> bool {
        if !self.reserve_storage(budget) || !self.output.reserve_reply() {
            return false;
        }
        // Whatever the packet is, it may be answered directly.
        self.work = true;
        // A segment a stack in this process wrote or checked, unchanged
        // since, needs no second check of its sum.
        let sum = match packet.checksums().transport {
            true => TcpSum::Verified,
            false => TcpSum::Check,
        };
        let packet = packet.into_chunk();
        let addr = self.addr;
        let Some(ip) = Header::parse_whole(&packet) else {
            return false;
        };
        if !self.context.has_ip_addr(ip.dst) {
            return false;
        }
        if ip.protocol == ICMP && addr.is_ipv4() {
            if Ipv4Packet::new_unchecked(&packet).verify_checksum() {
                self.unreachable(ip.payload(&packet));
            }
            return false;
        }
        // smoltcp takes TCP only right after the IPv6 header, as the IP
        // layer leaves it.
        if ip.protocol != TCP
            || ip.payload.len() < 20
            || (ip.dst.is_ipv6() && ip.payload.start != 40)
        {
            return false;
        }
        // Validate before a rejected packet can change connection bookkeeping.
        let Ok(ip_repr) = smoltcp::wire::IpRepr::parse(&packet) else {
            return false;
        };
        let t = &packet[ip.payload.clone()];
        let Ok(mut repr) = TcpRepr::parse_with(
            &TcpPacket::new_unchecked(t),
            &ip.src.into(),
            &ip.dst.into(),
            self.settings.ignore_malformed_options,
            sum,
        ) else {
            // A valid header with an unreadable option suffix gets the reset
            // suggested by RFC 9293 section 3.1. Parsing the prefix still
            // validates the checksum, header length and control flags. No
            // rejected segment may change connection bookkeeping.
            if unicast(ip.src)
                && let Ok(repr) = TcpRepr::parse_with(
                    &TcpPacket::new_unchecked(t),
                    &ip.src.into(),
                    &ip.dst.into(),
                    true,
                    sum,
                )
                && t[13] & 4 == 0
            {
                let src = SocketAddr::new(ip.src, u16::from_be_bytes([t[0], t[1]]));
                let dst = SocketAddr::new(ip.dst, u16::from_be_bytes([t[2], t[3]]));
                self.output
                    .push(Arrived::of(src, dst, t, repr.payload.len()).reset(&[]));
            }
            return false;
        };
        // Options for extensions the stack does not implement are ignored.
        repr.ignore_extensions(self.output.wire.window_scale, self.output.wire.sack);
        // A host discards what comes from an address that is not one
        // host's (RFC 1122 section 3.2.1.3), as smoltcp does on its own
        // path. The SYN cookies and refusals here answer before smoltcp
        // sees the segment, so the check comes first.
        if !unicast(ip.src) || ip.dst.is_unspecified() {
            return false;
        }
        let data = !repr.payload.is_empty();
        let src = SocketAddr::new(ip.src, u16::from_be_bytes([t[0], t[1]]));
        let dst = SocketAddr::new(ip.dst, u16::from_be_bytes([t[2], t[3]]));
        let arrived = Arrived::of(src, dst, t, repr.payload.len());
        let flags = t[13];
        let ip_ecn = if ip.src.is_ipv4() {
            packet[1] & 3
        } else {
            packet[1] >> 4 & 3
        };
        let congestion = ip_ecn == 3;
        let ecn = flags & 0xc0 == 0xc0 && (self.settings.ecn_syn)(ip_ecn, t[12] & 15);
        let (syn, rst, ack) = (flags & 6 == 2, flags & 4 != 0, flags & 16 != 0);
        // A SYN from source port 0 that the settings drop goes before any
        // listener is looked for: nothing is sent and nothing is counted.
        if syn && !ack && src.port() == 0 && self.settings.source_port_zero == SourcePortZero::Drop
        {
            return false;
        }
        if syn
            && !ack
            && !self.by_tuple.contains_key(&(dst, src))
            && !self.listeners.contains_key(&dst.port())
        {
            self.notice(TcpNotice::Refused {
                peer: src,
                local: dst,
            });
        }
        let new =
            !self.by_tuple.contains_key(&(dst, src)) && self.listeners.contains_key(&dst.port());
        // LISTEN ignores segments without SYN, ACK or RST (RFC 9293).
        // Idle sockets are allocated lazily, so handle this before dispatch.
        if new && !syn && !ack && !rst {
            return false;
        }
        // A SYN for a listener that smoltcp is to take: its options, and
        // what the listener's answer adds to the SYN-ACK.
        let mut attempt = None;
        if new && syn && !ack {
            let Some(taken) = self.attempt(
                entropy,
                budget,
                arrived,
                t,
                ecn,
                if src.is_ipv4() {
                    Some(ipv4_options(&packet).expect("validated IPv4 header"))
                } else {
                    None
                },
                now,
            ) else {
                return false;
            };
            attempt = Some(taken);
        }
        if new && ack && !syn && !rst && !self.take_cookie(entropy, budget, arrived, t, now) {
            return false;
        }
        let handle = self.by_tuple.get(&(dst, src)).copied();
        let before = handle.map(|h| self.get(h).state());
        // An ACK that would complete a kept handshake while the connections
        // waiting for accept fill the backlog is dropped, as one returning
        // a cookie is: the socket sends its SYN-ACK again, and the
        // handshake completes once accept has taken one, or is given up.
        if let Some(h) = handle
            && before == Some(TcpState::SynReceived)
            && ack
            && !syn
            && !rst
            && self.conn(h).side == Side::Server
            && self
                .listeners
                .get(&dst.port())
                .is_some_and(|l| l.ready.len() >= l.backlog)
        {
            return false;
        }
        // The options of an ACK that may complete a handshake.
        let completing = (before == Some(TcpState::SynReceived)).then(|| segment_options(t));
        self.context.set_now(now);
        let consumed = !self.output.full();
        if consumed {
            let cx = &mut self.context;
            // An established tuple belongs to its socket even after reset.
            // Only a listening owner allows the general listener lookup.
            let owner = handle
                .map(|h| self.sockets.handle(h))
                .filter(|&h| self.sockets.set.get(h).state() != TcpState::Listen);
            let accepted = match owner {
                Some(h) => self
                    .sockets
                    .set
                    .get(h)
                    .accepts(cx, &ip_repr, &repr)
                    .then_some(h),
                None => self
                    .sockets
                    .set
                    .iter()
                    .find(|(_, socket)| socket.accepts(cx, &ip_repr, &repr))
                    .map(|(h, _)| h),
            };
            // The payload as a piece of the packet's chunk: the socket keeps
            // it as it is.
            let tcp = TcpPacket::new_unchecked(t);
            let start = ip.payload.start + usize::from(tcp.header_len());
            let payload = packet.slice(start..start + repr.payload.len());
            let reply = match accepted {
                Some(h) => self.sockets.set.get_mut(h).process(
                    cx,
                    &ip_repr,
                    &repr,
                    tcp.options(),
                    &payload,
                ),
                None if self.settings.closed_port == ClosedPort::Reset && !rst => {
                    Some(stcp::Socket::rst_reply(&ip_repr, &repr))
                }
                None => None,
            };
            if let Some((ip, tcp)) = reply {
                self.output
                    .emit(ip, tcp, None)
                    .expect("output room was checked");
            }
        }
        if let Some(h) = handle {
            if let Some(c) = self.sockets.conn_mut(h)
                && c.ecn
            {
                if flags & 0x80 != 0 {
                    c.congestion_echo = false;
                }
                if congestion {
                    c.congestion_echo = true;
                }
            }
            if before == Some(TcpState::SynReceived) {
                self.touched.push(h);
            }
            let after = self.get(h).state();
            let c = self.sockets.conn_mut(h).unwrap();
            // This segment finished the handshake of a connect: the
            // connection is live from here, even if a later segment in the
            // same batch resets it before the child is next brought up to
            // date. Its connect then succeeds, and its stream is reset.
            if before == Some(TcpState::SynSent)
                && !matches!(after, TcpState::SynSent | TcpState::Closed)
                && c.child.is_some()
                && c.open
            {
                c.live = true;
            }
            if (rst || after == TcpState::Closed)
                && before != Some(after)
                && matches!(after, TcpState::Closed | TcpState::Listen)
            {
                c.rst = true;
                c.reset |= rst;
                c.held.clear();
                if let Some(id) = c.child {
                    if rst && c.open && c.live && !c.reset_sent {
                        c.reset_sent = true;
                        self.urgent
                            .push_back(MuxEvent::Child(id, StreamEvent::Reset));
                    }
                    self.notice(TcpNotice::Gone(id));
                }
            }
            let c = self.sockets.conn_mut(h).unwrap();
            if flags & 1 != 0
                && before != Some(after)
                && matches!(
                    after,
                    TcpState::CloseWait | TcpState::Closing | TcpState::TimeWait
                )
            {
                c.fin = true;
                // ACK an accepted FIN immediately, even if the application
                // drops its handle after reading EOF.
                self.sockets.get_mut(h).set_ack_delay(None);
            }
            self.close_if_drained(h);
            // A RST in SYN-RECEIVED put the socket back in LISTEN. It is
            // taken back now: a later SYN in the same batch may land on it,
            // and must not find it still named for the old peer.
            if after == TcpState::Listen
                && let Some(l) = self.listeners.get_mut(&dst.port())
                && l.hatch(h, &self.sockets)
                && !l.relisten(h, &mut self.sockets, &mut self.by_tuple)
            {
                self.remove_socket(h);
            }
            if let Some(ack) = completing
                && !matches!(
                    after,
                    TcpState::SynReceived | TcpState::Listen | TcpState::Closed
                )
                && self.conn(h).side == Side::Server
            {
                self.completed(h, arrived, ack);
            }
        }
        if let Some(Attempt {
            syn,
            added,
            syn_ipv4,
            ipv4_reply,
        }) = attempt
        {
            // At most one idle socket took the SYN.
            let l = self.listeners.get_mut(&dst.port()).unwrap();
            let sockets = &self.sockets;
            if let Some(i) = l
                .idle
                .iter()
                .position(|&h| sockets.get(h).state() == TcpState::SynReceived)
            {
                let h = l.idle.swap_remove(i);
                let gives_up = now + self.settings.handshake_timeout.into();
                l.embryonic.insert((gives_up, h));
                let s = self.sockets.get(h);
                let local = s.local_endpoint().map(SocketAddr::from).unwrap_or(dst);
                let remote = s.remote_endpoint().map(SocketAddr::from).unwrap_or(src);
                *l.per_peer.entry(remote.ip()).or_default() += 1;
                let offset = self.settings.timestamp_offset.map_or(0, |offset| {
                    offset(&self.cookie_key, local.ip(), remote.ip())
                });
                self.sock(h).set_timestamp_offset(offset);
                let wire: Vec<_> = added.iter().filter_map(TcpOption::to_wire).collect();
                self.sock(h)
                    .set_syn_options(&wire)
                    .expect("`attempt` checked that the answer can be sent");
                self.sock(h)
                    .set_syn_ipv4_options(&ipv4_reply.options, ipv4_reply.destination)
                    .expect("attempt checked IPv4 options");
                let mut conn = Conn::new(local, remote, Side::Server);
                conn.ecn = ecn;
                conn.handshake.syn_ipv4 = syn_ipv4.map(Arc::from);
                conn.handshake.syn_ack_ipv4 = local.is_ipv4().then(|| ipv4_reply.options.into());
                conn.handshake.syn = Some(syn);
                conn.handshake.syn_ack = Some(added.into());
                conn.handshake.irs = arrived.seq;
                conn.gives_up = Some(gives_up);
                self.sockets.insert_conn(h, conn);
                self.by_tuple.insert((local, remote), h);
            }
        }
        data
    }

    /// Answers a SYN for a listening port that no connection has. Returns
    /// its options, and what the listener's [`Answer::syn`] adds to the
    /// SYN-ACK, when smoltcp is to take it; a listening socket is ready to.
    /// Otherwise the SYN has been dropped, refused with a RST, or answered
    /// with a SYN cookie here, and smoltcp never sees it.
    #[allow(clippy::too_many_arguments)]
    fn attempt(
        &mut self,
        entropy: &dyn Entropy,
        budget: &Budget,
        arrived: Arrived,
        t: &[u8],
        ecn: bool,
        syn_ipv4: Option<Vec<Ipv4Option>>,
        now: smoltcp::time::Instant,
    ) -> Option<Attempt> {
        let (src, dst) = (arrived.from, arrived.to);
        let l = &self.listeners[&dst.port()];
        let peer_full = self
            .settings
            .backlog_per_peer
            .is_some_and(|limit| l.per_peer.get(&src.ip()).is_some_and(|&n| n >= limit));
        if l.ready.len() >= l.backlog && self.settings.reset_full_queue {
            self.output.push(arrived.reset(&[]));
            return None;
        }
        if l.ready.len() >= l.backlog
            || (peer_full
                && self
                    .isolated_peer
                    .as_ref()
                    .is_some_and(|isolated| isolated(src.ip())))
        {
            return None;
        }
        let wire = self.output.wire;
        let syn: Arc<[TcpOption]> = segment_options(t)
            .iter()
            .filter(|option| match option {
                TcpOption::SackPermitted | TcpOption::Sack(_) => wire.sack,
                TcpOption::WindowScale(_) => wire.window_scale,
                _ => true,
            })
            .cloned()
            .collect();
        let cookie = l.embryonic.len() + l.ready.len() >= l.backlog || peer_full;
        let asked = Syn {
            options: &syn,
            ipv4_options: syn_ipv4.as_deref().unwrap_or_default(),
            to: dst,
            from: src,
            seq: arrived.seq,
            cookie,
        };
        let added = match l.answer.as_ref().map(|answer| answer.syn(&asked)) {
            None => Vec::new(),
            Some(SynAnswer::Accept(added)) => added,
            Some(SynAnswer::Refuse(refusal)) => {
                // Options that cannot be sent leave a plain RST.
                let options = encode(&refusal).unwrap_or_default();
                self.output.push(arrived.reset(&options));
                return None;
            }
        };
        let Some(encoded) = encode(&added) else {
            self.output.push(arrived.reset(&[]));
            return None;
        };
        let ipv4_reply = if dst.is_ipv4() {
            l.answer.as_ref().map_or_else(
                || Some(Ipv4Reply::default()),
                |answer| answer.ipv4_options(&asked),
            )?
        } else {
            Ipv4Reply::default()
        };
        if encode_ipv4_options(&ipv4_reply.options).is_err() {
            self.output.push(arrived.reset(&[]));
            return None;
        }
        if cookie {
            let codec = self.settings.cookies?;
            let input = CookieInput {
                key: &self.cookie_key,
                local: dst,
                remote: src,
                sequence: arrived.seq,
                now: Duration::from_micros(now.total_micros().max(0) as u64),
                options: &syn,
                ecn,
            };
            let CookieReply {
                sequence: iss,
                options: kept,
                ecn,
            } = codec.issue(&input);
            let timestamps = kept
                .iter()
                .any(|o| matches!(o, TcpOption::Timestamps { .. }));
            let interface = (MTU - if dst.is_ipv6() { 40 } else { 20 } - 20) as u16;
            let own_mss = match self.output.wire.mss {
                Mss::Interface => interface,
                Mss::Fixed(mss) => mss,
                Mss::Peer { max } => syn
                    .iter()
                    .find_map(|option| match option {
                        TcpOption::MaxSegmentSize(mss) if *mss != 0 => Some(*mss),
                        _ => None,
                    })
                    .map_or(max, |mss| mss.min(max)),
            };
            let mut options = vec![2, 4];
            options.extend_from_slice(&own_mss.to_be_bytes());
            options.extend_from_slice(&encode(&kept)?);
            options.extend_from_slice(&encoded);
            if options.len() > 40 {
                return None;
            }
            let window = if timestamps {
                self.settings
                    .socket
                    .syn_window_with_timestamps
                    .or(self.settings.socket.syn_window)
            } else {
                self.settings.socket.syn_window
            }
            .unwrap_or(self.buffer.min(usize::from(u16::MAX)) as u16);
            let ack = arrived.seq.wrapping_add(1);
            let reply = segment(
                dst,
                src,
                iss,
                Some(ack),
                0x02 | if ecn { 0x40 } else { 0 },
                window,
                &options,
            );
            let reply = if let (IpAddr::V4(local), IpAddr::V4(peer)) = (dst.ip(), src.ip()) {
                fictionet::stdlib::network::ip::packet_with_ipv4_options(
                    local,
                    ipv4_reply.destination.unwrap_or(peer),
                    TCP,
                    fictionet::stdlib::network::ip::Fields::default(),
                    &ipv4_reply.options,
                    &reply[20..],
                )
                .expect("checked IPv4 reply")
                .into_vec()
            } else {
                reply
            };
            self.output.push(reply);
            return None;
        }
        if l.idle.is_empty() {
            // The listening socket that takes the SYN keeps its buffers for
            // the connection: they are charged before it is made.
            let charge = self.reserve(budget)?;
            let mut s = new_socket(
                self.buffer,
                budget,
                self.output.pool.as_ref().expect("reserved storage"),
            );
            s.listen(dst.port()).expect("a new socket can listen");
            let h = self.add_socket(entropy, s);
            self.reserved.insert(h, charge);
            self.listeners.get_mut(&dst.port()).unwrap().idle.push(h);
        }
        Some(Attempt {
            syn,
            added,
            syn_ipv4,
            ipv4_reply,
        })
    }

    /// Takes an ACK for a listening port that no connection has. When it
    /// returns a SYN cookie this endpoint made, a connection opens for it in
    /// SYN-RECEIVED, which the ACK then completes. Returns whether to go on
    /// with the ACK: not when it returns a cookie but the connections
    /// waiting for `accept` fill the backlog, or its buffers do not fit
    /// the budget.
    fn take_cookie(
        &mut self,
        entropy: &dyn Entropy,
        budget: &Budget,
        arrived: Arrived,
        t: &[u8],
        now: smoltcp::time::Instant,
    ) -> bool {
        let (src, dst) = (arrived.from, arrived.to);
        let Some(ack) = arrived.ack else {
            return true;
        };
        let (irs, iss) = (arrived.seq.wrapping_sub(1), ack.wrapping_sub(1));
        let Some(codec) = self.settings.cookies else {
            return true;
        };
        let options = segment_options(t);
        let input = CookieInput {
            key: &self.cookie_key,
            local: dst,
            remote: src,
            sequence: irs,
            now: Duration::from_micros(now.total_micros().max(0) as u64),
            options: &options,
            ecn: false,
        };
        let Some(kept) = codec.validate(&input, iss) else {
            return true;
        };
        let l = &self.listeners[&dst.port()];
        if l.ready.len() >= l.backlog
            || (self
                .settings
                .backlog_per_peer
                .is_some_and(|limit| l.per_peer.get(&src.ip()).is_some_and(|&n| n >= limit))
                && self
                    .isolated_peer
                    .as_ref()
                    .is_some_and(|isolated| isolated(src.ip())))
        {
            return false;
        }
        let Some(charge) = self.reserve(budget) else {
            return false;
        };
        let mut s = new_socket(
            self.buffer,
            budget,
            self.output.pool.as_ref().expect("reserved storage"),
        );
        s.listen(dst.port()).expect("a new socket can listen");
        s.accept_syn_cookie(dst.into(), src.into(), irs, iss, kept.mss, now);
        let h = self.add_socket(entropy, s);
        self.reserved.insert(h, charge);
        self.sockets.get_mut(h).restore_cookie_options(
            kept.scale,
            kept.sack,
            kept.timestamp.and_then(|(offset, remote)| {
                self.settings
                    .timestamp_clock
                    .map(|clock| (clock, offset, remote))
            }),
        );
        let l = self.listeners.get_mut(&dst.port()).unwrap();
        let gives_up = now + self.settings.handshake_timeout.into();
        l.embryonic.insert((gives_up, h));
        *l.per_peer.entry(src.ip()).or_default() += 1;
        let mut conn = Conn::new(dst, src, Side::Server);
        conn.gives_up = Some(gives_up);
        conn.ecn = kept.ecn;
        conn.handshake.origin = HandshakeOrigin::Cookie;
        (conn.handshake.irs, conn.handshake.iss) = (irs, iss);
        self.sockets.insert_conn(h, conn);
        self.by_tuple.insert((dst, src), h);
        true
    }

    /// The ACK `arrived`, with options `ack`, completed the handshake of
    /// `h`, a connection a listener took. Its listener's [`Answer::ack`]
    /// says whether it stays. One it takes waits for `accept` from now on,
    /// so the next ACK that returns a SYN cookie counts it. One it refuses
    /// gets a RST in answer to that ACK and is forgotten at once.
    fn completed(&mut self, h: Id, arrived: Arrived, ack: Arc<[TcpOption]>) {
        let port = arrived.to.port();
        let l = self.listeners.get_mut(&port).expect("a listener");
        l.hatch(h, &self.sockets);
        let c = self.sockets.conn_mut(h).expect("a connection");
        c.gives_up = None;
        c.handshake.ack = ack;
        c.handshake.ack_payload = arrived.payload;
        // A SYN cookie's: what the listener kept of the SYN, if anything.
        if c.handshake.syn_ack.is_none()
            && let Some(kept) = l
                .answer
                .as_ref()
                .and_then(|a| a.cookie(arrived.from, &c.handshake))
        {
            c.handshake.syn = Some(kept.syn);
            c.handshake.syn_ack = Some(kept.syn_ack);
            c.handshake.syn_ipv4 = kept.syn_ipv4;
            c.handshake.syn_ack_ipv4 = kept.syn_ack_ipv4;
        }
        let handshake = &self.sockets.conn(h).expect("a connection").handshake;
        let answer = l
            .answer
            .as_ref()
            .map_or(AckAnswer::Accept, |a| a.ack(handshake));
        match answer {
            AckAnswer::Accept => {
                if let Some(segments) = l.answer.as_ref().and_then(|a| a.segments(handshake)) {
                    let wire: Vec<_> = handshake
                        .ack
                        .iter()
                        .filter_map(TcpOption::to_wire)
                        .collect();
                    let options = stcp::encode_options_within(&wire, 40)
                        .expect("received handshake options fit a TCP header");
                    let irs = handshake.irs;
                    let s = self.sockets.get_mut(h);
                    s.set_segment_options(SegmentsOnWire(segments));
                    s.process_handshake_data(irs.wrapping_add(1), &options);
                }
                if arrived.from.port() == 0
                    && self.settings.source_port_zero == SourcePortZero::CloseAfterHandshake
                {
                    // Closed as an application that gets no usable peer
                    // address closes it the moment it is accepted: the
                    // listener never sees it.
                    l.left(arrived.from.ip());
                    self.orphan(h, false);
                    return;
                }
                // Its handshake is done: it no longer counts against its
                // peer's handshakes under way.
                l.left(arrived.from.ip());
                l.ready.push_back(h);
                self.offer(port);
                return;
            }
            AckAnswer::Refuse(refusal) => {
                // Options that cannot be sent leave a plain RST.
                let options = encode(&refusal).unwrap_or_default();
                self.output.push(arrived.reset(&options));
            }
            AckAnswer::Drop => {}
        }
        if let Some(c) = self.sockets.take_conn(h) {
            self.by_tuple.remove(&(c.local, c.remote));
            l.left(c.remote.ip());
        }
        self.remove_socket(h);
    }

    /// Drops the handshakes still waiting for their last ACK
    /// [`Settings::handshake_timeout`] after their SYN, without a RST.
    fn expire_handshakes(&mut self, now: smoltcp::time::Instant) {
        let mut gone = Vec::new();
        for l in self.listeners.values_mut() {
            // Only those due, soonest first. One that left SYN-RECEIVED
            // is housekeeping's.
            let due: Vec<_> = l
                .embryonic
                .iter()
                .take_while(|&&(at, _)| at <= now)
                .copied()
                .filter(|&(_, h)| self.sockets.get(h).state() == TcpState::SynReceived)
                .collect();
            for key @ (_, h) in due {
                l.embryonic.remove(&key);
                if let Some(c) = self.sockets.take_conn(h) {
                    self.by_tuple.remove(&(c.local, c.remote));
                    l.left(c.remote.ip());
                }
                gone.push(h);
            }
        }
        for h in gone {
            self.remove_socket(h);
        }
    }

    /// Forgets each orphan [`Settings::orphan_timeout`] after it entered FIN-WAIT-2,
    /// whatever its peer sends meanwhile, without a RST.
    /// Later segments from the peer get a RST, as there is no connection.
    /// Otherwise a peer that acknowledges the FIN and then sends an ACK
    /// now and then would keep the connection forever.
    fn expire_orphans(&mut self, now: smoltcp::time::Instant) {
        let mut i = 0;
        while i < self.orphans.len() {
            let h = self.orphans[i];
            let fin_wait_2 = self.get(h).state() == TcpState::FinWait2;
            let Some(c) = self.sockets.conn_mut(h) else {
                i += 1;
                continue;
            };
            match (fin_wait_2, c.gives_up) {
                (true, Some(at)) if at <= now => {
                    self.orphans.swap_remove(i);
                    self.remove_conn(h);
                    continue;
                }
                (true, None) => c.gives_up = Some(now + self.settings.orphan_timeout.into()),
                (true, Some(_)) => {}
                (false, _) => c.gives_up = None,
            }
            i += 1;
        }
    }

    /// When the next handshake waiting for its last ACK is due to be
    /// dropped, or the next orphan in FIN-WAIT-2 forgotten.
    pub(super) fn next_expiry(&self) -> Option<smoltcp::time::Instant> {
        let handshakes = self
            .listeners
            .values()
            .filter_map(|l| l.embryonic.first().map(|&(at, _)| at));
        let orphans = self
            .orphans
            .iter()
            .filter_map(|h| self.sockets.conn(*h)?.gives_up);
        handshakes.chain(orphans).min()
    }

    /// Moves finished handshakes to the accept queues and removes orphans
    /// that have closed.
    pub(super) fn housekeeping(&mut self) {
        let mut ready = BTreeSet::new();
        let mut gone = Vec::new();
        // Handshakes still to be looked at next turn.
        let mut later = Vec::new();
        for h in std::mem::take(&mut self.touched) {
            let Some(c) = self.sockets.conn(h) else {
                continue;
            };
            let peer = c.remote.ip();
            let Some(l) = self.listeners.get_mut(&c.local.port()) else {
                continue;
            };
            let Some(key) = l.embryo(h, &self.sockets) else {
                continue;
            };
            let s = self.sockets.get(h);
            match s.state() {
                TcpState::SynReceived => {}
                // An aborted socket keeps its endpoint until smoltcp sends
                // its RST, which the output allowance may leave for the
                // next turn.
                TcpState::Closed if s.remote_endpoint().is_some() => later.push(h),
                // `ingress` takes back a socket a RST returns to LISTEN.
                TcpState::Listen => {
                    l.embryonic.remove(&key);
                    if !l.relisten(h, &mut self.sockets, &mut self.by_tuple) {
                        gone.push(h);
                    }
                }
                TcpState::Closed | TcpState::TimeWait => {
                    l.embryonic.remove(&key);
                    if let Some(c) = self.sockets.take_conn(h) {
                        self.by_tuple.remove(&(c.local, c.remote));
                        l.left(c.remote.ip());
                    }
                    gone.push(h);
                }
                _ => {
                    l.embryonic.remove(&key);
                    // Its handshake is done: it no longer counts against
                    // its peer's handshakes under way.
                    l.left(peer);
                    l.ready.push_back(h);
                    ready.insert(self.conn(h).local.port());
                }
            }
        }
        self.touched = later;
        for h in gone {
            self.remove_socket(h);
        }
        let mut i = 0;
        while i < self.orphans.len() {
            let h = self.orphans[i];
            let state = self.get(h).state();
            if state == TcpState::Closed && self.get(h).remote_endpoint().is_none() {
                // An aborted socket is already CLOSED, but keeps its
                // endpoint until smoltcp sends the RST. The output
                // allowance may leave that packet for the next turn.
                self.orphans.swap_remove(i);
                self.remove_conn(h);
            } else {
                // smoltcp owns the explicit TIME-WAIT expiry and exposes
                // it through poll_at. Retransmitted FINs restart its ten-
                // second timer; egress moves the socket to CLOSED at expiry.
                // The orphan timeout must not interrupt that with a RST.
                if state == TcpState::TimeWait && !self.conn(h).retired {
                    self.sock(h).set_timeout(None);
                    let c = self.sockets.conn_mut(h).unwrap();
                    c.retired = true;
                    c.held.clear();
                    if let Some(id) = c.child.take() {
                        self.children.remove(id);
                        self.notice(TcpNotice::Gone(id));
                    }
                    self.time_wait.push_back(h);
                }
                i += 1;
            }
        }
        self.time_wait.retain(|h| self.sockets.conn(*h).is_some());
        if self.time_wait.len() > MAX_TIME_WAIT {
            while self.time_wait.len() > MAX_TIME_WAIT {
                let h = self.time_wait.pop_front().unwrap();
                self.remove_conn(h);
            }
            self.orphans.retain(|h| self.sockets.conn(*h).is_some());
        }
        for port in ready {
            self.offer(port);
        }
    }

    /// The endpoint stopped: every socket is aborted, the orphans are
    /// forgotten, and every command after this fails as closed.
    pub(super) fn stop(&mut self) {
        self.stopped = true;
        let handles: Vec<Id> = self.sockets.conns().map(|(h, _)| h).collect();
        for h in handles {
            self.sock(h).abort();
            let c = self.sockets.conn_mut(h).unwrap();
            c.held.clear();
            let child = c.child;
            if let Some(id) = child
                && c.open
                && c.live
                && !c.reset_sent
            {
                c.reset_sent = true;
                self.urgent
                    .push_back(MuxEvent::Child(id, StreamEvent::Reset));
            }
            if let Some(id) = child {
                self.notice(TcpNotice::Gone(id));
            }
        }
        for h in std::mem::take(&mut self.orphans) {
            self.remove_conn(h);
        }
        self.time_wait.clear();
        self.work = true;
    }

    // -----------------------------------------------------------------------
    // The layer above

    /// Says `notice` on the control port.
    fn notice(&mut self, notice: TcpNotice) {
        self.up
            .push_back(MuxEvent::Control(MessageEvent::Message(notice)));
    }

    /// Opens a child for socket `h`, as `origin` made it.
    fn open_child(&mut self, h: Id, origin: TcpOrigin) {
        self.sockets.mark(h);
        let child: Child = self
            .children
            .insert(h)
            .unwrap_or_else(|_| unreachable!("children are bounded by sockets"));
        let c = self.sockets.conn_mut(h).unwrap();
        c.child = Some(child.id());
        c.open = true;
        let opening = TcpOpening {
            local: c.local,
            remote: c.remote,
            origin,
        };
        self.up
            .push_back(MuxEvent::Opened(child, opening, self.buffer as u64));
    }

    fn ready_listener(&self) -> Option<u16> {
        self.listeners.iter().find_map(|(&port, listener)| {
            (listener.accept > 0 && !listener.ready.is_empty()).then_some(port)
        })
    }

    /// Opens a child for each connection of `port`'s accept queue that the
    /// layer above accepts, while it has room.
    fn offer(&mut self, port: u16) {
        loop {
            if self.up.len() >= UP_ROOM {
                return;
            }
            let Some(l) = self.listeners.get_mut(&port) else {
                return;
            };
            if l.accept == 0 {
                return;
            }
            let Some(h) = l.ready.pop_front() else {
                return;
            };
            l.accept -= 1;
            let c = self.sockets.conn(h).expect("a connection");
            let handshake = c.handshake.clone();
            self.open_child(h, TcpOrigin::Accepted(handshake));
            let c = self.sockets.conn_mut(h).unwrap();
            c.live = true;
            // The peer may have reset it while it waited: its child opens
            // gone, and is told so now rather than when it is closed.
            if let Some(id) = c.child
                && self.gone(id)
            {
                self.notice(TcpNotice::Gone(id));
            }
            self.grant(h);
        }
    }

    /// Grants the child of `h` the send-buffer room it has not been
    /// granted yet, while it may write.
    fn grant(&mut self, h: Id) {
        let s = self.sockets.get(h);
        let writable = matches!(s.state(), TcpState::Established | TcpState::CloseWait);
        let free = (s.send_capacity() - s.send_queue()) as u64;
        let c = self.sockets.conn_mut(h).unwrap();
        let Some(id) = c.child else {
            return;
        };
        if !writable || c.shut {
            c.send_granted = 0;
        } else if free > c.send_granted {
            self.up
                .push_back(MuxEvent::Credit(id, free - c.send_granted));
            c.send_granted = free;
        }
    }

    /// Brings the child of `h` up to date: its connect's outcome, its
    /// write credit, the data it may read, and its end or reset.
    fn refresh(&mut self, h: Id) {
        let Some(c) = self.sockets.conn(h) else {
            return;
        };
        let (Some(id), true) = (c.child, c.open) else {
            return;
        };
        let state = self.get(h).state();
        if !c.live {
            match state {
                TcpState::SynSent | TcpState::SynReceived | TcpState::Listen => return,
                TcpState::Closed => return self.connect_failed(h, id),
                _ => self.sockets.conn_mut(h).unwrap().live = true,
            }
        }
        let c = self.sockets.conn_mut(h).unwrap();
        if matches!(state, TcpState::TimeWait | TcpState::Closed) && !c.rst && !c.released {
            // The transport is done with it, whether or not the layer above
            // still holds the child: limits that count it stop counting.
            c.released = true;
            c.held.clear();
            self.notice(TcpNotice::Gone(id));
        }
        if self.conn(h).reset_sent {
            return;
        }
        self.grant(h);
        let (s, c) = self.sockets.socket_and_conn(h);
        let mut moved = false;
        while c.recv_credit > 0 && s.can_recv() && self.up.len() < UP_ROOM {
            let n = (c.recv_credit as usize).min(DATA_MAX);
            // The chunk the bytes arrived in, or a piece of it, with the
            // payment it came with. In the window the layer above lent,
            // which paid for every byte its credit lets come up, it moves
            // into that window instead.
            let Ok(Some(mut chunk)) = s.pop(n) else {
                break;
            };
            if let Some(window) = c.window.as_ref().and_then(Weak::upgrade) {
                chunk.move_into_window(window);
            }
            let got = chunk.len();
            c.recv_credit -= got as u64;
            self.up
                .push_back(MuxEvent::Child(id, StreamEvent::Data(chunk)));
            moved = true;
        }
        if moved {
            // The window opened: tell the peer.
            self.work = true;
        }
        if s.can_recv() {
            return;
        }
        let end = match s.pop(0) {
            Ok(_) => false,
            Err(stcp::RecvError::Finished) => true,
            Err(stcp::RecvError::InvalidState) => c.fin && !c.rst,
        };
        if end && !c.ended_sent {
            c.ended_sent = true;
            self.up.push_back(MuxEvent::Child(id, StreamEvent::Ended));
        }
        if state == TcpState::Closed {
            c.reset_sent = true;
            self.up.push_back(MuxEvent::Child(id, StreamEvent::Reset));
        }
    }

    /// The connect of `h`, with child `id`, failed before its handshake
    /// finished: says why, closes the child, and lets the socket go.
    fn connect_failed(&mut self, h: Id, id: ChildId) {
        let error = match self.closed_reason(h) {
            ConnError::Reset => ConnError::Refused,
            e => e,
        };
        let c = self.sockets.conn_mut(h).unwrap();
        c.child = None;
        c.held.clear();
        let request = c.request;
        self.children.remove(id);
        self.notice(TcpNotice::Gone(id));
        if let Some(request) = request {
            self.notice(TcpNotice::ConnectFailed { request, error });
        }
        self.up.push_back(MuxEvent::Closed(id));
        self.orphan(h, false);
    }

    /// Brings changed children up to date, rotating after the last served child.
    fn refresh_all(&mut self) {
        while self.up.len() < UP_ROOM {
            let Some(port) = self.ready_listener() else {
                break;
            };
            self.offer(port);
        }
        let count = self.sockets.prepare_refresh();
        for _ in 0..count {
            if self.up.len() >= UP_ROOM {
                break;
            }
            let Some(h) = self.sockets.next() else {
                break;
            };
            self.refresh(h);
            self.sockets.acknowledge(h);
            if self
                .sockets
                .conn(h)
                .is_some_and(|c| c.open && c.recv_credit > 0)
                && self.sockets.get(h).can_recv()
            {
                self.sockets.mark(h);
            }
        }
        if self.up.len() < UP_ROOM {
            self.sockets.after = None;
        }
    }

    /// Opens a connection to `remote`, as [`TcpControl::Connect`] asks.
    fn connect(&mut self, env: &Env<'_, ()>, request: Request, remote: SocketAddr) {
        let failed = |layer: &mut TcpLayer, error| {
            layer.notice(TcpNotice::ConnectFailed { request, error });
        };
        let addr = self.addr;
        if remote.is_ipv4() != addr.is_ipv4() || remote.ip().is_unspecified() {
            return failed(self, ConnError::Refused);
        }
        if self.stopped {
            return failed(self, ConnError::Closed);
        }
        let mut port = None;
        for _ in 0..(65536 - EPHEMERAL as u32) {
            let p = self.next_port;
            self.next_port = if p == u16::MAX { EPHEMERAL } else { p + 1 };
            if !self.ports.contains_key(&p) {
                port = Some(p);
                break;
            }
        }
        // Every ephemeral port is taken: the kernel says EADDRNOTAVAIL.
        let Some(port) = port else {
            return failed(self, ConnError::Refused);
        };
        let Some(charge) = self.reserve(env.budget()) else {
            return failed(self, ConnError::Refused);
        };
        let local = SocketAddr::new(addr, port);
        let mut s = new_socket(
            self.buffer,
            env.budget(),
            self.output.pool.as_ref().expect("reserved storage"),
        );
        if s.connect(&mut self.context, remote, local).is_err() {
            return failed(self, ConnError::Refused);
        }
        let h = self.add_socket(env.entropy(), s);
        self.reserved.insert(h, charge);
        let mut conn = Conn::new(local, remote, Side::Client);
        conn.request = Some(request);
        self.sockets.insert_conn(h, conn);
        self.by_tuple.insert((local, remote), h);
        self.take_port(port);
        self.open_child(h, TcpOrigin::Connected(request));
        self.work = true;
    }

    /// Does what a control command asks.
    fn control(&mut self, env: &Env<'_, ()>, command: TcpControl) {
        match command {
            TcpControl::Listen {
                port,
                backlog,
                answer,
            } => {
                if self.listeners.contains_key(&port) || self.ports.contains_key(&port) {
                    return self.notice(TcpNotice::ListenFailed { port });
                }
                if !self.make_room() {
                    return self.notice(TcpNotice::ListenFailed { port });
                }
                let backlog = backlog.map_or(self.backlog, |n| n.clamp(1, MAX_BACKLOG));
                self.listeners.insert(
                    port,
                    Listen {
                        backlog,
                        answer,
                        ..Listen::default()
                    },
                );
                self.take_port(port);
                self.notice(TcpNotice::Listening { port });
            }
            TcpControl::Unlisten { port } => {
                let Some(l) = self.listeners.remove(&port) else {
                    return;
                };
                self.free_port(port);
                for h in l.idle {
                    self.remove_socket(h);
                }
                // Connections that never reached accept are reset.
                for h in l.embryonic.into_iter().map(|(_, h)| h).chain(l.ready) {
                    self.orphan(h, true);
                }
            }
            TcpControl::Connect { request, remote } => self.connect(env, request, remote),
            TcpControl::AbortPeers(which) => {
                let hs: Vec<Id> = self
                    .sockets
                    .conns()
                    .filter(|(_, c)| which(c.remote.ip()))
                    .map(|(h, _)| h)
                    .collect();
                for h in hs {
                    self.abort(h);
                }
            }
            TcpControl::Accept { port, count } => {
                if let Some(l) = self.listeners.get_mut(&port) {
                    l.accept = l.accept.saturating_add(count);
                    self.offer(port);
                }
            }
            TcpControl::Backlog { port, backlog } => {
                if let Some(l) = self.listeners.get_mut(&port) {
                    l.backlog = backlog.clamp(1, MAX_BACKLOG);
                }
            }
            TcpControl::Answer { port, answer } => {
                if let Some(l) = self.listeners.get_mut(&port) {
                    l.answer = Some(answer);
                }
            }
            TcpControl::Abort(id) => {
                if !self.gone(id)
                    && let Some(&h) = self.children.get(id)
                {
                    self.abort(h);
                }
            }
            TcpControl::KeepAlive { child, interval } => {
                if let Some(&h) = self.children.get(child)
                    && self.sockets.conn(h).is_some_and(|c| !c.orphaned)
                {
                    let socket = self.sock(h);
                    socket.set_keep_alive(interval.map(Into::into));
                    socket.restart_keep_alive(smol(env.now()));
                    self.work = true;
                }
            }
            TcpControl::Hold { child, item } => match self.children.get(child).copied() {
                Some(h) if !self.gone(child) => {
                    self.sockets.conn_mut(h).unwrap().held.push(item);
                }
                _ => drop(item),
            },
        }
    }

    /// Whether a command is refused: `Some(true)` for a child that is
    /// closed or cannot write any more, `Some(false)` for a write the send
    /// buffer has no room for yet, which credit never asks for.
    fn refuses(&self, op: &MuxOp<ByteStream, Messages<TcpNotice, TcpControl>>) -> Option<bool> {
        let MuxOp::Child(id, command) = op else {
            return None;
        };
        let Some(h) = self.open_socket(*id) else {
            return Some(true);
        };
        let StreamCommand::Write(chunk) = command else {
            return None;
        };
        let c = self.conn(h);
        let s = self.get(h);
        if c.shut
            || c.reset_sent
            || !matches!(s.state(), TcpState::Established | TcpState::CloseWait)
        {
            return Some(true);
        }
        (s.send_capacity() - s.send_queue() < chunk.len()).then_some(false)
    }

    /// Lets `units` more bytes come up for child `id`, in `window` from now
    /// on if the layer above lent one.
    fn credit(&mut self, id: ChildId, units: u64, window: Option<Weak<Charge>>) {
        let Some(h) = self.open_socket(id) else {
            return;
        };
        let c = self.sockets.conn_mut(h).unwrap();
        c.recv_credit = c.recv_credit.saturating_add(units);
        if window.is_some() {
            c.window = window;
        }
        self.sockets.mark(h);
        self.refresh_all();
    }

    /// The socket of child `id`, while the layer above holds the child.
    fn open_socket(&self, id: ChildId) -> Option<Id> {
        self.mapped(id).filter(|h| self.conn(*h).open)
    }

    /// Prepares for the packets of one step: the context's clock, and
    /// the handshakes given up, before anything more is sent for them.
    fn prime(&mut self, now: smoltcp::time::Instant) {
        if !self.primed {
            self.context.set_now(now);
            self.expire_handshakes(now);
            self.primed = true;
        }
    }

    /// Steps, and arms the endpoint's timer for the next time it needs
    /// ([`arm`](Self::arm)).
    ///
    /// A step that leaves more to do and a time that has come, such as
    /// the acknowledgement of a window it opened, is followed by another
    /// at once, until the time is later than now or there is none, or the
    /// output is full. A step that leaves nothing to do yet reports a time
    /// that has come did nothing for it: that time is armed all the same,
    /// and its refusal ends the stack.
    /// What a step can move, to tell whether one moved anything: the
    /// packets made for below, the events made for above, and the
    /// connections still held.
    fn moves(&self) -> (usize, usize, usize, usize) {
        (
            self.output.out.len() + self.output.tx.len(),
            self.up.len(),
            self.urgent.len(),
            self.sockets.live,
        )
    }

    fn step(&mut self, env: &mut Env<'_, ()>) {
        loop {
            let next = self.step_once(smol(env.now()));
            let due = next.is_some_and(|at| at <= env.now()) && !self.output.full();
            if !(due && self.work) {
                return self.arm(env, next);
            }
        }
    }

    /// One step: everything smoltcp has to send, the orphans and
    /// handshakes, and every child's events. Returns when the endpoint
    /// next needs time.
    fn step_once(&mut self, now: smoltcp::time::Instant) -> Option<Instant> {
        // What this step changes, such as a socket it lets go, asks for
        // another.
        self.work = false;
        self.prime(now);
        while self.egress(now) {}
        self.expire_orphans(now);
        self.housekeeping();
        self.saturated = self.output.full();
        self.flush_transmit();
        self.refresh_all();
        let next = self.schedule(now);
        self.primed = false;
        next
    }

    /// Arms the endpoint's timer for `next`, or disarms it when there is
    /// none or the output is full: room below gets the endpoint stepped
    /// then ([`take_command`](Layer::take_command)).
    fn arm(&self, env: &mut Env<'_, ()>, next: Option<Instant>) {
        match next {
            Some(at) if !self.output.full() => {
                let _ = env.arm((), at);
            }
            _ => {
                env.disarm(&());
            }
        }
    }

    /// Send one segment per ready socket, preserving rotation when output fills.
    fn egress(&mut self, now: smoltcp::time::Instant) -> bool {
        self.context.set_now(now);
        let count = self.sockets.set.prepare(&mut self.context, now);
        let mut emitted = false;
        for _ in 0..count {
            let Some(handle) = self.sockets.set.next_ready() else {
                break;
            };
            let sent = self.sockets.set.get_mut(handle).dispatch(
                &mut self.context,
                stcp::DispatchMode::All,
                |_, (ip, tcp, piece)| {
                    self.output.emit(ip, tcp, piece)?;
                    emitted = true;
                    Ok::<_, ()>(())
                },
            );
            // Data may wait for memory while a reserved ACK or probe can
            // still leave. A control pass never advances unsent data.
            let sent = if sent.is_err() && self.output.waiting_data && !self.output.full() {
                self.sockets.set.get_mut(handle).dispatch(
                    &mut self.context,
                    stcp::DispatchMode::Control,
                    |_, (ip, tcp, piece)| {
                        self.output.emit(ip, tcp, piece)?;
                        emitted = true;
                        Ok::<_, ()>(())
                    },
                )
            } else {
                sent
            };
            self.sockets.set.dispatched(handle, sent.is_err());
            if sent.is_err() {
                return emitted;
            }
        }
        self.sockets.set.finish_egress();
        emitted
    }

    /// When the endpoint next needs time, after a step at `now`: the
    /// earliest of smoltcp's poll times and the handshakes and orphans
    /// due to be dropped.
    fn schedule(&mut self, now: smoltcp::time::Instant) -> Option<Instant> {
        self.context.set_now(now);
        self.sockets.set.schedule(&mut self.context);
        let at = if self.output.waiting_control {
            // Nothing can be sent until a control block comes back, and
            // the pool's wake for its return gets the endpoint stepped. A
            // poll time of smoltcp's needs a block, so none is kept.
            None
        } else if self.output.waiting_data {
            // While data waits for memory, the step sent what it could
            // without it: keep the acknowledgement and probe times, which
            // need none, and not unsent data, which waits for memory.
            self.sockets
                .set
                .iter()
                .filter_map(|(_, socket)| {
                    match socket.poll_at(&mut self.context, stcp::DispatchMode::Control) {
                        smoltcp::socket::PollAt::Ingress => None,
                        smoltcp::socket::PollAt::Time(at) => Some(at),
                        smoltcp::socket::PollAt::Now => Some(now),
                    }
                })
                .min()
        } else {
            self.sockets.set.next_deadline()
        };
        [at, self.next_expiry()]
            .into_iter()
            .flatten()
            .min()
            .map(unsmol)
    }

    fn flush_transmit(&mut self) {
        let mut sent = std::mem::take(&mut self.output.tx);
        for p in &mut sent {
            self.sent(p);
        }
        self.output.out.extend(sent.drain(..));
        self.output.tx = sent;
    }

    // -----------------------------------------------------------------------
    // What the async handles ask

    /// The socket of child `id`, while it is mapped.
    fn mapped(&self, id: ChildId) -> Option<Id> {
        self.children.get(id).copied()
    }

    /// What a read on child `id` gets now that nothing is left to come up.
    pub(super) fn read_verdict(&mut self, id: ChildId) -> Verdict {
        let Some(h) = self.mapped(id) else {
            return Verdict::Failed(ConnError::Closed);
        };
        if self.stopped {
            return Verdict::Failed(ConnError::Closed);
        }
        let c = self.conn(h);
        if c.reset {
            return Verdict::Failed(self.closed_reason(h));
        }
        let (fin, rst) = (c.fin, c.rst);
        let s = self.sock(h);
        if s.can_recv() {
            return Verdict::Wait;
        }
        match s.pop(0) {
            Ok(_) => Verdict::Wait,
            Err(stcp::RecvError::Finished) => Verdict::Done,
            Err(stcp::RecvError::InvalidState) if fin && !rst => Verdict::Done,
            Err(stcp::RecvError::InvalidState) => Verdict::Failed(self.closed_reason(h)),
        }
    }

    /// What a write on child `id` gets with no credit left.
    pub(super) fn write_verdict(&self, id: ChildId) -> Verdict {
        let Some(h) = self.mapped(id) else {
            return Verdict::Failed(ConnError::Closed);
        };
        if self.stopped || self.conn(h).shut {
            return Verdict::Failed(ConnError::Closed);
        }
        match self.get(h).state() {
            TcpState::Established | TcpState::CloseWait => Verdict::Wait,
            TcpState::Closed => Verdict::Failed(self.closed_reason(h)),
            // The FIN went out already.
            _ => Verdict::Failed(ConnError::Closed),
        }
    }

    /// Whether the connect of child `id` finished, failed, or waits.
    pub(super) fn connect_verdict(&self, id: ChildId) -> Verdict {
        let Some(h) = self.mapped(id) else {
            return Verdict::Failed(ConnError::Closed);
        };
        if self.stopped {
            return Verdict::Failed(ConnError::Closed);
        }
        match self.get(h).state() {
            TcpState::SynSent | TcpState::SynReceived => Verdict::Wait,
            // The handshake finished before it closed: the connect
            // succeeded, and the stream says how it ended.
            TcpState::Closed if self.conn(h).live => Verdict::Done,
            TcpState::Closed => Verdict::Failed(match self.closed_reason(h) {
                ConnError::Reset => ConnError::Refused,
                e => e,
            }),
            _ => Verdict::Done,
        }
    }

    /// Why ending child `id`'s stream fails, if its connection closed
    /// before this side ended it.
    pub(super) fn end_verdict(&self, id: ChildId) -> Option<ConnError> {
        let h = self.mapped(id)?;
        (self.get(h).state() == TcpState::Closed && !self.conn(h).shut)
            .then(|| self.closed_reason(h))
    }

    /// Whether the connection of child `id` is gone, whether or not the
    /// layer above still holds the child: reset by either side, retired
    /// into TIME-WAIT, in TIME-WAIT or closed on its own (see
    /// [`Conn::released`]), forgotten, or the endpoint stopped.
    pub(super) fn gone(&self, id: ChildId) -> bool {
        self.stopped
            || self
                .mapped(id)
                .and_then(|h| self.sockets.conn(h))
                .is_none_or(|c| c.rst || c.retired || c.released)
    }

    /// The peer addresses of every connection.
    pub(super) fn peers(&self) -> BTreeSet<IpAddr> {
        self.sockets.conns().map(|(_, c)| c.remote.ip()).collect()
    }

    /// The mapped children, in socket order.
    pub(super) fn child_ids(&self) -> Vec<ChildId> {
        self.sockets.conns().filter_map(|(_, c)| c.child).collect()
    }

    /// Whether the last step used up the output allowance, so more may be
    /// waiting to go once the layer below takes it.
    pub(super) fn saturated(&self) -> bool {
        self.saturated
    }

    /// Whether a step has something to do or packets wait to go.
    pub(super) fn busy(&self) -> bool {
        self.work || !self.output.tx.is_empty() || !self.output.out.is_empty()
    }

    /// The socket of child `id`.
    #[cfg(test)]
    pub(super) fn socket_of(&self, id: ChildId) -> Id {
        self.mapped(id).expect("a mapped child")
    }

    /// Opens a child for `h`, a connection a test took out of its accept
    /// queue by hand, as an accept would. A connection the test already
    /// orphaned gets a child the layer above has closed.
    #[cfg(test)]
    pub(super) fn adopt(&mut self, h: Id) -> ChildId {
        let handshake = self.conn(h).handshake.clone();
        self.open_child(h, TcpOrigin::Accepted(handshake));
        let c = self.sockets.conn_mut(h).unwrap();
        c.live = true;
        c.open = !c.orphaned;
        let id = c.child.unwrap();
        self.grant(h);
        id
    }
}

impl Layer for TcpLayer {
    type Lower = Packets<CheckedIpPacket, Packet>;
    type Upper = Tcp;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;

    fn report_bytes(_: &()) -> Option<usize> {
        Some(0)
    }

    fn is_terminal(&self) -> bool {
        self.stopped && self.output.out.is_empty()
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: EventOf<Self::Lower>,
    ) -> Result<Admit<EventOf<Self::Lower>>, Infallible> {
        self.output.task = Some(env.waker());
        let packet = match event {
            PacketEvent::Ended => {
                if !self.stopped {
                    self.stop();
                }
                return Ok(Admit::Taken);
            }
            PacketEvent::Packet(packet) => packet,
        };
        if self.stopped {
            return Ok(Admit::Closed(PacketEvent::Packet(packet)));
        }
        if !self.reserve_storage(env.budget()) {
            return Ok(Admit::Blocked(PacketEvent::Packet(packet)));
        }
        if self.output.full() || self.up.len() >= UP_ROOM || self.urgent.len() >= UP_ROOM {
            return Ok(Admit::Blocked(PacketEvent::Packet(packet)));
        }
        if !self.output.reserve_reply() {
            return Ok(Admit::Blocked(PacketEvent::Packet(packet)));
        }
        if packet.sort() != Sort::Transport(Transport::Tcp) {
            return Ok(Admit::Taken);
        }
        let now = smol(env.now());
        self.prime(now);
        // After a packet with data, egress immediately, so smoltcp can ACK
        // every second segment as it means to. With one egress per batch,
        // a whole window of data got one ACK. The sender's slow start grows
        // by one segment per ACK, so its window then grew by one segment
        // per round trip. Pure ACKs are still handled as a batch.
        let packet = packet.into_packet();
        if self.ingress(env.entropy(), env.budget(), now, packet) {
            self.egress(now);
        }
        // The step the packet asks for arms the timer again; until then
        // a full output keeps none.
        if self.output.full() {
            env.disarm(&());
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, ()>,
        command: CommandOf<Self::Upper>,
    ) -> Result<Admit<CommandOf<Self::Upper>>, Infallible> {
        if !self.reserve_storage(env.budget()) {
            return Ok(Admit::Blocked(command));
        }
        match self.refuses(command.op()) {
            Some(true) => return Ok(Admit::Closed(command)),
            Some(false) => return Ok(Admit::Blocked(command)),
            None => {}
        }
        // The commands that can repeat without end each add an event: a
        // control its answer to `up`, a write its completion to `urgent`.
        // Each waits for room in that queue alone, so a write never waits
        // behind events the layer above refused. The rest add a bounded
        // number per child.
        let full = match command.op() {
            MuxOp::Control(MessageCommand::Send(_)) => self.up.len() >= UP_ROOM,
            MuxOp::Child(_, StreamCommand::Write(_)) => self.urgent.len() >= UP_ROOM,
            _ => false,
        };
        if full {
            return Ok(Admit::Blocked(command));
        }
        match command.into_op() {
            MuxOp::Control(MessageCommand::Send(control)) => self.control(env, control),
            MuxOp::Control(MessageCommand::End) => {}
            MuxOp::Child(id, StreamCommand::Write(chunk)) => {
                let h = self.open_socket(id).expect("admitted");
                let n = chunk.len();
                // The socket keeps the chunk itself until it is
                // acknowledged. One it has no memory to make room for
                // waits for memory, as any refused charge does.
                if let Err((_, chunk)) = self.sock(h).push(chunk) {
                    let write = MuxOp::Child(id, StreamCommand::Write(chunk));
                    return Ok(Admit::Blocked(MuxCommand::from_op(write)));
                }
                let c = self.sockets.conn_mut(h).unwrap();
                c.send_granted = c.send_granted.saturating_sub(n as u64);
                self.urgent
                    .push_back(MuxEvent::Child(id, StreamEvent::Written(n as u64)));
                self.work = true;
            }
            MuxOp::Child(id, StreamCommand::End) => {
                let h = self.open_socket(id).expect("admitted");
                let c = self.sockets.conn_mut(h).unwrap();
                c.shut = true;
                c.send_granted = 0;
                self.close_if_drained(h);
                self.work = true;
            }
            MuxOp::Child(id, StreamCommand::Reset) => {
                let h = self.open_socket(id).expect("admitted");
                self.abort(h);
            }
            MuxOp::Credit(id, units) => self.credit(id, units, None),
            MuxOp::Window(id, units, window) => self.credit(id, units, Some(window)),
            MuxOp::Close(id, why) => {
                // TCP's only way to say why is how it closes. A connection
                // the receiver never took, past its limit, refused by the
                // application or for want of memory, is reset, as Linux
                // resets a connection still in the accept queue of a
                // listener that closes. One it took closes as a process's
                // socket does when the process is done or dies: a FIN, or
                // a reset if bytes it never read are left.
                if let Some(h) = self.open_socket(id) {
                    let refused = matches!(why, Closing::Prohibited | Closing::ResourceShortage);
                    self.orphan(h, refused);
                }
            }
        }
        Ok(Admit::Taken)
    }

    fn on_timer(&mut self, _: &mut Env<'_, ()>, (): ()) -> Result<(), Infallible> {
        // The time the last step armed for has come: the next advance
        // steps, and arms again.
        self.work = true;
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
        self.output.task = Some(env.waker());
        if !self.reserve_storage(env.budget()) {
            return Ok(false);
        }
        if self.output.waiting_control && self.output.reserve_reply()
            || self.output.waiting_data && self.output.reserve_data()
        {
            self.work = true;
        }
        // What a step moves: packets made for below, events made for
        // above, or a connection let go when its time came. A step asked
        // for that moves none of them, as one after room freed below with
        // nothing to send, is no change.
        let before = self.moves();
        if self.work {
            self.step(env);
        } else {
            self.refresh_all();
        }
        let moved = self.moves() != before;
        if moved {
            env.made_output();
        }
        Ok(moved)
    }

    fn take_command(&mut self, env: &mut Env<'_, Self::Report>) -> Option<CommandOf<Self::Lower>> {
        let full = self.output.full();
        let command = match self.output.out.pop_front() {
            Some(packet) => {
                // Room again: smoltcp may have more to send, and the step
                // that sends it arms the timer again.
                self.work |= full;
                Some(PacketCommand::Send(packet))
            }
            None if self.stopped && self.output.tx.is_empty() && !self.ended => {
                self.ended = true;
                Some(PacketCommand::End)
            }
            None => None,
        };
        // A stopped endpoint whose output is all taken needs no more time.
        if self.is_terminal() {
            env.disarm(&());
        }
        command
    }

    fn take_event(&mut self) -> Option<EventOf<Self::Upper>> {
        let full = self.up.len() >= UP_ROOM;
        let event = self.urgent.pop_front().or_else(|| self.up.pop_front());
        self.work |= full
            && self.up.len() < UP_ROOM
            && (self.sockets.pending() != 0 || self.ready_listener().is_some());
        event
    }

    fn take_urgent(&mut self) -> Option<EventOf<Self::Upper>> {
        self.urgent.pop_front()
    }
}
