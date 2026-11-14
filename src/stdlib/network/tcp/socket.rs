//! Socket construction, packet output and clocks shared by TCP procs.

use super::*;
use fictionet::stdlib::layer::{Chunk, Pool};
use fictionet::stdlib::network::blocks::PacketBlocks;
use fictionet::{Checksums, Packet};

pub(super) const DATA_MAX: usize = 64 * 1024;

/// The time smoltcp counts in, from the run's.
pub(super) fn smol(now: Instant) -> smoltcp::time::Instant {
    smoltcp::time::Instant::from_micros(now.since_start().as_micros() as i64)
}

/// The run's time, from smoltcp's.
pub(super) fn unsmol(at: smoltcp::time::Instant) -> Instant {
    Instant::from_since_start(Duration::from_micros(at.total_micros().max(0) as u64))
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
pub(super) struct Sequences {
    key: ring::hmac::Key,
    seed: [u8; 32],
}

impl PartialEq for Sequences {
    fn eq(&self, other: &Self) -> bool {
        self.seed == other.seed
    }
}
impl Eq for Sequences {}
impl std::hash::Hash for Sequences {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        std::hash::Hash::hash(&self.seed, h);
    }
}

impl Sequences {
    /// A key drawn from `entropy`.
    pub(super) fn new(entropy: &mut fictionet::Stream) -> Sequences {
        let mut seed = [0; 32];
        entropy.fill(&mut seed);
        Sequences {
            key: ring::hmac::Key::new(ring::hmac::HMAC_SHA256, &seed),
            seed,
        }
    }

    /// The initial sequence number of a connection from `local` to
    /// `remote` that starts at `now`, as RFC 6528 section 3 has it: the
    /// first 32 bits of an HMAC-SHA256 of the endpoints, plus a clock that
    /// ticks every 4 microseconds. A peer learns nothing from its own
    /// connections' numbers about those of another address or port, and
    /// a new connection on the same endpoints starts past the old one.
    pub(super) fn initial(
        &self,
        local: SocketAddr,
        remote: SocketAddr,
        now: smoltcp::time::Instant,
    ) -> u32 {
        let mut message = Vec::with_capacity(36);
        put_ends(&mut message, [local, remote]);
        let tag = ring::hmac::sign(&self.key, &message);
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

/// Bounded transport output, with one small control block kept ahead of data.
#[derive(Default)]
pub(super) struct Output {
    pub(super) packets: VecDeque<Packet>,
    ready: usize,
    places: Option<fictionet_buf::Charge>,
    pub(super) budget: Option<Budget>,
    reply: Option<Chunk>,
    waiting_data: bool,
    wire: Wire,
}

pub(super) const PACKET_SLOT: usize = 2048;
const CONTROL: usize = 128;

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
    pub(super) fn for_connection(wire: Wire) -> Self {
        Self {
            wire,
            ..Self::default()
        }
    }
    pub(super) fn wire(&self) -> Wire {
        self.wire
    }
    pub(super) fn full(&self) -> bool {
        self.packets.len() >= EGRESS_PACKETS
    }
    pub(super) fn holds(&self) -> bool {
        !self.packets.is_empty()
    }
    pub(super) fn waiting_data(&self) -> bool {
        self.waiting_data
    }
    pub(super) fn reserve_reply(&mut self) -> bool {
        if !self.reserve_packet() {
            return false;
        }
        let Some(budget) = &self.budget else {
            return true;
        };
        if self.reply.is_none() {
            self.reply = Chunk::block(budget, 0, CONTROL)
        }
        self.reply.is_some()
    }
    pub(super) fn ready_sent(&mut self, mut sent: impl FnMut(&mut Packet)) {
        for packet in self.packets.iter_mut().skip(self.ready) {
            sent(packet);
        }
        self.ready = self.packets.len();
    }
    pub(super) fn take_ready(&mut self) -> Option<Packet> {
        if self.ready == 0 {
            return None;
        }
        self.ready -= 1;
        self.packets.pop_front()
    }
    pub(super) fn fork_for_connection(&self) -> Self {
        let mut packets = VecDeque::with_capacity(self.packets.capacity());
        packets.extend(self.packets.iter().map(fictionet_buf::Fork::fork));
        Self {
            packets,
            ready: self.ready,
            wire: self.wire,
            waiting_data: self.waiting_data,
            ..Self::default()
        }
    }
    pub(super) fn fork_control(&mut self, original: &Self) {
        if let Some(budget) = &self.budget {
            self.places = Some(
                budget
                    .charge(self.packets.capacity() * std::mem::size_of::<Packet>())
                    .expect("fork storage fits its budget"),
            );
        }
        if original.reply.is_some() {
            assert!(self.reserve_reply());
        }
    }
    fn reserve_packet(&mut self) -> bool {
        if self.packets.len() < self.packets.capacity() {
            return true;
        }
        let old = self.packets.capacity();
        let capacity = EGRESS_PACKETS;
        if capacity <= old {
            return false;
        }
        let moving = if let Some(budget) = &self.budget {
            let places = self
                .places
                .get_or_insert_with(|| fictionet_buf::Charge::nothing(budget));
            let Some(moving) = places.grow_to_moving(
                capacity * std::mem::size_of::<Packet>(),
                old * std::mem::size_of::<Packet>(),
            ) else {
                return false;
            };
            Some(moving)
        } else {
            None
        };
        self.packets.reserve_exact(capacity - self.packets.len());
        drop(moving);
        true
    }
    pub(super) fn emit_with(
        &mut self,
        ip: smoltcp::wire::IpRepr,
        tcp: TcpRepr<'_>,
        piece: Option<stcp::Piece<'_>>,
        shared: &mut impl FnMut() -> Option<u16>,
        network: Option<&PacketBlocks>,
    ) -> Result<(), ()> {
        if self.full() || !self.reserve_packet() {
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
            Some(piece) if self.budget.is_some() => piece.in_place(header, headers),
            _ => None,
        };
        let mut packet = match (in_place, piece) {
            (Some(packet), _) => packet,
            (None, Some(piece)) => self
                .block(len, piece.is_probe(), network, |bytes| {
                    bytes[header..].copy_from_slice(piece.bytes());
                    headers(bytes);
                })
                .ok_or(())?,
            (None, None) => self.block(len, true, network, headers).ok_or(())?,
        };
        if let Some(budget) = &self.budget {
            if !packet.repay(budget) {
                return Err(());
            }
        }
        let checksums = Checksums {
            ip_header: true,
            transport: true,
        };
        self.packets.push_back(Packet::verified(packet, checksums));
        Ok(())
    }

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

    fn block(
        &mut self,
        len: usize,
        control: bool,
        network: Option<&PacketBlocks>,
        write: impl FnOnce(&mut [u8]),
    ) -> Option<Chunk> {
        let Some(budget) = &self.budget else {
            return Some(
                network
                    .expect("network output has packet blocks")
                    .write(len, write),
            );
        };
        let mut block = if control && len <= CONTROL {
            if !self.reserve_reply() {
                return None;
            }
            self.reply.take()?
        } else {
            let block = Chunk::block(budget, 0, PacketBlocks::capacity(len));
            self.waiting_data = block.is_none();
            block?
        };
        block.fill(|room| {
            write(&mut room[..len]);
            len
        })?;
        Some(block)
    }
}

impl fictionet::stdlib::layer::Audit for Output {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.packets.audit(held);
        self.places.audit(held);
        self.reply.audit(held);
    }
}
#[cfg(feature = "explore")]
impl PartialEq for Output {
    fn eq(&self, other: &Self) -> bool {
        self.packets == other.packets
            && self.ready == other.ready
            && self.reply.is_some() == other.reply.is_some()
            && self.waiting_data == other.waiting_data
            && self.wire == other.wire
    }
}
#[cfg(feature = "explore")]
impl Eq for Output {}
#[cfg(feature = "explore")]
impl std::hash::Hash for Output {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.packets.hash(h);
        self.ready.hash(h);
        self.reply.is_some().hash(h);
        self.waiting_data.hash(h);
    }
}

/// A socket whose receive window and send buffer are `buffer` bytes each.
/// It keeps the chunks segments and writes come in, not rings, so an idle
/// connection holds no buffer; the blocks it makes to gather short pieces
/// are charged to `budget`.
pub(super) fn new_socket(
    buffer: usize,
    budget: &Budget,
    pool: &Pool,
) -> Option<stcp::Socket<Answered>> {
    let mut s = stcp::Socket::new(buffer, buffer, budget.clone(), pool)?;
    s.set_tsval_generator(Some(|now| (now.total_micros() / 1000) as u32));
    s.set_nagle_enabled(false);
    Some(s)
}

pub(super) fn segment(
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

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::layer::{Admit, Driver, PacketCommand, StreamCommand};
    use fictionet::stdlib::network::{Flow, NetState, Port, Protocol};

    #[test]
    fn releasing_one_control_payment_wakes_the_pending_syn() {
        for repay in [false, true] {
            let budget = Budget::new(1 << 20);
            let local: SocketAddr = "10.0.0.1:50000".parse().unwrap();
            let remote = "10.0.0.2:80".parse().unwrap();
            let flow = Flow {
                port: Port {
                    machine: NetState::<()>::default().add_machine(),
                    protocol: Protocol::Tcp,
                    number: local.port(),
                },
                local: local.ip(),
                remote,
            };
            let mut entropy = fictionet::Stream::new(fictionet::Seed::from_u64(1));
            let tcp: TcpLayer = TcpLayer::connect(
                flow,
                Options::default(),
                &mut entropy,
                Instant::ZERO,
                budget.clone(),
            )
            .unwrap();
            let mut driver = Driver::new(tcp, entropy, budget.clone(), Instant::ZERO);
            let mut world = fictionet::stdlib::layer::LayerWorld::new(usize::MAX);
            assert!(matches!(
                world
                    .enter(Instant::ZERO, |room| driver
                        .command(room, StreamCommand::Write(Chunk::default())))
                    .unwrap(),
                Admit::Blocked(_)
            ));
            let held = budget.charge(budget.limit() - budget.used()).unwrap();
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            let Some(PacketCommand::Send(mut control)) =
                world.enter(driver.now(), |room| driver.take_command(room))
            else {
                panic!("the first SYN uses its reserved control payment");
            };
            driver.set_now(
                driver
                    .deadline()
                    .expect("the SYN has a retransmission deadline"),
            );
            let before = driver.refusals();
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            driver.wake_when_freed(before);
            assert!(!driver.exhausted());
            assert!(
                world
                    .enter(driver.now(), |room| driver.take_command(room))
                    .is_none()
            );
            assert!(!driver.woken());
            assert!(driver.deadline().is_none_or(|at| at > Instant::ZERO));
            let recipient = Budget::unlimited();
            if repay {
                assert!(control.repay(&recipient));
            } else {
                drop(control);
            }
            assert!(
                driver.woken(),
                "one released payment suffices for the pending SYN"
            );
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            let Some(PacketCommand::Send(packet)) =
                world.enter(driver.now(), |room| driver.take_command(room))
            else {
                panic!("the pending SYN must retry");
            };
            assert!(packet.checksums().transport);
            drop((packet, held, driver));
            assert_eq!(budget.used(), 0);
        }
    }
}
