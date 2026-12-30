//! Goodput of one long TCP transfer on smoltcp 0.14.0 and on this crate,
//! over an emulated link on a simulated clock.
//!
//! The program is written once for each crate's socket calls, `smol` and
//! `ours`, the same steps on each; `ours` runs on a `Net`. Two interfaces,
//! a sender (10.0.0.1) and a receiver (10.0.0.2), are joined by a link
//! emulated here, the same for both stacks:
//!
//! - each direction has a bandwidth (octets per millisecond), a one-way
//!   delay, and a drop-tail queue: a packet that finds `queue` packets
//!   waiting or being sent is dropped;
//! - each packet that enters the queue is lost with probability `loss`
//!   (in both directions), and with probability `reorder` held back an
//!   extra millisecond; both come from a generator with a fixed seed;
//! - the clock is simulated, in nanoseconds: it jumps to the next packet
//!   arrival or the next time either interface asks to be polled
//!   (`poll_at`), so wall time and machine load change nothing.
//!
//! Both stacks get the same link, MTU 1500 (IP medium), 1 MiB send and
//! receive buffers on every socket (so both offer window scaling), and
//! their default TCP options: no timestamps, Nagle on, 10 ms ACK delay.
//! The only option a row sets is the congestion controller, named in the
//! row. smoltcp's default build has none (`CongestionControl::None`); this
//! crate's default is `Reno` (RFC 5681). With the feature `bench-smoltcp-cc`, smoltcp
//! is built with Reno and CUBIC as well and the matched rows run.
//!
//! The application writes a pattern of `bytes` octets as fast as the
//! sending socket takes it and reads as fast as the receiving socket gives
//! it; every octet read is compared with the pattern. Goodput is the
//! octets delivered per simulated second, from the `connect` call (the
//! handshake included) to the last octet read.
//!
//! What the stacks do on the wire is read from the packets, the same code
//! for both: data segments, retransmissions (data below the highest
//! sequence number already sent), the sender's flight (highest sequence
//! sent minus highest acknowledgment it has received, at each data
//! segment: what its congestion window and the peer's window let out),
//! the receiver's advertised window, SACK blocks, and stalls (more than one
//! RTT plus 25 ms with no data segment sent: a retransmission timeout, or
//! Nagle holding the last short segment). A table row per stack gives, in
//! order: goodput, time to complete, data segments sent, those shorter than
//! 1460 octets, retransmitted segments, those sent right after a stall,
//! stalls and their total length, the largest and mean flight, the largest
//! window the receiver advertised, packets dropped by the full queue and by
//! random loss (both directions), ACKs carrying SACK blocks, and
//! instructions and cycles per delivered MiB. `GOODPUT_TRACE=1` prints
//! each retransmission, stall and dropped data segment and the flight once
//! per RTT; `GOODPUT_TRACE=2` also each ACK the sender receives.
//!
//! Instructions and cycles count the stacks' own work: `poll`, `poll_at`,
//! the sender's check for room (`can_send`, or `status` here), and
//! `send_slice` and `recv_slice` on both interfaces (with the device's
//! queue push and pop inside `poll`), and nothing of the emulator or the
//! byte check.
//!
//! With the feature `bench-lwip`, a row for lwIP 2.1.3 runs too
//! (`benches/lwip/bench.c`): one lwIP with the two ends as two interfaces,
//! its raw API, 1 MiB buffers and window scaling, and otherwise its default
//! TCP options: its own Reno, no SACK blocks sent, an ACK for every second
//! segment or after 250 ms. Its clock counts milliseconds. The seed chooses
//! where its timer stands when a run begins. Its work counts
//! one copy of each packet more in each direction: its driver moves packets
//! between the link and lwIP's own buffers.
//!
//! Run: `cargo bench -p fictionet-net-bench --features bench-smoltcp-cc --bench
//! goodput`, optionally followed by `--` and words that select scenarios
//! by name. Under `cargo test --benches` it runs a short transfer per row.
//!
//! These rows are one run each, with one seed. What a loss or lwIP's timer hits
//! differs from seed to seed, so stacks are compared by `--seeds=1001`: per
//! scenario and stack the median goodput of 1,001 seeds, the lowest and the
//! highest, and the median count of stalls.

use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::rc::Rc;

use fictionet_bench_support::{Counter, Counts};

const MIB: u64 = 1 << 20;
/// Octets each flow transfers.
const BYTES: usize = 16 * MIB as usize;
/// Each socket's send and receive buffer.
const BUFFER: usize = 1 << 20;
const MTU: usize = 1500;
const SEED: u64 = 0x5eed_0f90_09d7_u64;
/// Extra delay of a reordered packet.
const REORDER_EXTRA_NS: u64 = 1_000_000;
/// A transfer not done after this much simulated time is reported as such.
const SIM_LIMIT_NS: u64 = 1_800 * 1_000_000_000;
/// The silence before a retransmission that marks it a timeout's. This
/// crate's retransmission timer never runs less than 1 s (RFC 6298, rule
/// 2.4) and restarts only when SND.UNA advances, so a sender waiting for it
/// sends nothing for about that long or more; a loss recovery round waits
/// one RTT, at most twice the base RTT with the queue full, and so less
/// than 1 s on every link here.
const TIMEOUT_SILENCE_NS: u64 = 1_000_000_000;

/// One link and its load.
#[derive(Clone, Copy)]
struct Scenario {
    name: &'static str,
    mbit: u64,
    rtt_ms: u64,
    /// Loss per packet, in parts per million.
    loss_ppm: u64,
    /// Reordering per packet, in parts per million.
    reorder_ppm: u64,
    flows: usize,
}

impl Scenario {
    const fn bytes_per_ms(&self) -> u64 {
        self.mbit * 125
    }

    const fn one_way_ns(&self) -> u64 {
        self.rtt_ms * 1_000_000 / 2
    }

    /// The bottleneck queue: one bandwidth-delay product of full packets.
    const fn queue(&self) -> usize {
        let bdp = self.bytes_per_ms() * self.rtt_ms;
        let packets = bdp.div_ceil(MTU as u64) as usize;
        if packets < 8 { 8 } else { packets }
    }
}

const SCENARIOS: [Scenario; 8] = [
    Scenario {
        name: "1G 1ms 0%",
        mbit: 1000,
        rtt_ms: 1,
        loss_ppm: 0,
        reorder_ppm: 0,
        flows: 1,
    },
    Scenario {
        name: "100M 50ms 0%",
        mbit: 100,
        rtt_ms: 50,
        loss_ppm: 0,
        reorder_ppm: 0,
        flows: 1,
    },
    Scenario {
        name: "100M 50ms 1%",
        mbit: 100,
        rtt_ms: 50,
        loss_ppm: 10_000,
        reorder_ppm: 0,
        flows: 1,
    },
    Scenario {
        name: "100M 50ms reorder 1%",
        mbit: 100,
        rtt_ms: 50,
        loss_ppm: 0,
        reorder_ppm: 10_000,
        flows: 1,
    },
    Scenario {
        name: "10M 200ms 0%",
        mbit: 10,
        rtt_ms: 200,
        loss_ppm: 0,
        reorder_ppm: 0,
        flows: 1,
    },
    Scenario {
        name: "10M 200ms 1%",
        mbit: 10,
        rtt_ms: 200,
        loss_ppm: 10_000,
        reorder_ppm: 0,
        flows: 1,
    },
    Scenario {
        name: "100M 50ms 0% 2 flows",
        mbit: 100,
        rtt_ms: 50,
        loss_ppm: 0,
        reorder_ppm: 0,
        flows: 2,
    },
    Scenario {
        name: "100M 50ms 1% 2 flows",
        mbit: 100,
        rtt_ms: 50,
        loss_ppm: 10_000,
        reorder_ppm: 0,
        flows: 2,
    },
];

/// splitmix64: the link's loss and reordering draws.
struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    const fn chance(&mut self, ppm: u64) -> bool {
        ppm > 0 && self.next() % 1_000_000 < ppm
    }
}

/// The packets between the device ends and the emulator. Side 0 is the
/// sender's interface, side 1 the receiver's.
struct Ports {
    /// Packets arrived at each side, for its next `poll`.
    ready: [VecDeque<Vec<u8>>; 2],
    /// Packets each side transmitted since the emulator last looked.
    outbox: [Vec<Vec<u8>>; 2],
    /// Empty packet buffers.
    pool: Vec<Vec<u8>>,
}

type Shared = Rc<RefCell<Ports>>;

fn ports() -> Shared {
    let mut pool = Vec::with_capacity(8192);
    for _ in 0..4096 {
        pool.push(Vec::with_capacity(MTU));
    }
    Rc::new(RefCell::new(Ports {
        ready: [VecDeque::with_capacity(4096), VecDeque::with_capacity(4096)],
        outbox: [Vec::with_capacity(4096), Vec::with_capacity(4096)],
        pool,
    }))
}

/// A packet on the wire, ordered by arrival (then by when it was sent).
struct InFlight {
    arrival: u64,
    order: u64,
    packet: Vec<u8>,
}

impl PartialEq for InFlight {
    fn eq(&self, other: &Self) -> bool {
        (self.arrival, self.order) == (other.arrival, other.order)
    }
}

impl Eq for InFlight {}

impl PartialOrd for InFlight {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for InFlight {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.arrival, self.order).cmp(&(other.arrival, other.order))
    }
}

/// One direction of the link.
struct Direction {
    bytes_per_ms: u64,
    one_way_ns: u64,
    queue: usize,
    loss_ppm: u64,
    reorder_ppm: u64,
    rng: Rng,
    /// When the packets in the queue (the one being sent included) finish
    /// being sent.
    finishes: VecDeque<u64>,
    busy_until: u64,
    wire: BinaryHeap<Reverse<InFlight>>,
    order: u64,
    tail_drops: u64,
    losses: u64,
    reordered: u64,
}

impl Direction {
    const fn new(s: &Scenario, seed: u64) -> Self {
        Self {
            bytes_per_ms: s.bytes_per_ms(),
            one_way_ns: s.one_way_ns(),
            queue: s.queue(),
            loss_ppm: s.loss_ppm,
            reorder_ppm: s.reorder_ppm,
            rng: Rng(seed),
            finishes: VecDeque::new(),
            busy_until: 0,
            wire: BinaryHeap::new(),
            order: 0,
            tail_drops: 0,
            losses: 0,
            reordered: 0,
        }
    }

    /// Takes `packet` sent at `now`; gives it back when dropped.
    fn send(&mut self, now: u64, packet: Vec<u8>) -> Option<Vec<u8>> {
        while self.finishes.front().is_some_and(|&f| f <= now) {
            self.finishes.pop_front();
        }
        if self.finishes.len() >= self.queue {
            self.tail_drops += 1;
            return Some(packet);
        }
        let start = now.max(self.busy_until);
        let finish = start + packet.len() as u64 * 1_000_000 / self.bytes_per_ms;
        self.busy_until = finish;
        self.finishes.push_back(finish);
        if self.rng.chance(self.loss_ppm) {
            self.losses += 1;
            return Some(packet);
        }
        let mut arrival = finish + self.one_way_ns;
        if self.rng.chance(self.reorder_ppm) {
            self.reordered += 1;
            arrival += REORDER_EXTRA_NS;
        }
        self.order += 1;
        self.wire.push(Reverse(InFlight {
            arrival,
            order: self.order,
            packet,
        }));
        None
    }

    fn next_arrival(&self) -> Option<u64> {
        self.wire.peek().map(|Reverse(p)| p.arrival)
    }

    fn arrived(&mut self, now: u64) -> Option<Vec<u8>> {
        if self.next_arrival()? <= now {
            return self.wire.pop().map(|Reverse(p)| p.packet);
        }
        None
    }
}

/// A TCP segment's fields, read from an IPv4 packet.
struct Segment {
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    payload: u32,
    window_scale: Option<u8>,
    sack_permitted: bool,
    sack_blocks: u32,
    timestamps: bool,
}

const SYN: u8 = 0x02;
const ACK: u8 = 0x10;

const fn be16(b: &[u8], at: usize) -> u16 {
    u16::from_be_bytes([b[at], b[at + 1]])
}

const fn be32(b: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

fn parse(p: &[u8]) -> Option<Segment> {
    if p.len() < 40 || p[0] >> 4 != 4 || p[9] != 6 {
        return None;
    }
    let ihl = usize::from(p[0] & 15) * 4;
    let total = usize::from(be16(p, 2));
    let tcp = p.get(ihl..total)?;
    let doff = usize::from(tcp[12] >> 4) * 4;
    let mut s = Segment {
        src_port: be16(tcp, 0),
        dst_port: be16(tcp, 2),
        seq: be32(tcp, 4),
        ack: be32(tcp, 8),
        flags: tcp[13],
        window: be16(tcp, 14),
        payload: (tcp.len() - doff) as u32,
        window_scale: None,
        sack_permitted: false,
        sack_blocks: 0,
        timestamps: false,
    };
    let options = tcp.get(20..doff)?;
    let mut i = 0;
    while i < options.len() {
        match options[i] {
            0 => break,
            1 => i += 1,
            kind => {
                let len = usize::from(*options.get(i + 1)?);
                if len < 2 {
                    break;
                }
                match kind {
                    3 => s.window_scale = options.get(i + 2).copied(),
                    4 => s.sack_permitted = true,
                    5 => s.sack_blocks = (len as u32 - 2) / 8,
                    8 => s.timestamps = true,
                    _ => {}
                }
                i += len;
            }
        }
    }
    Some(s)
}

const fn seq_lt(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) < 0
}

/// What one flow did on the wire.
#[derive(Default, Clone)]
struct Wire {
    data_segments: u64,
    /// Data segments shorter than the 1460-octet MSS (the last one of the
    /// transfer included).
    short_segments: u64,
    retransmissions: u64,
    retransmitted_octets: u64,
    /// Retransmissions sent after a stall: timeouts.
    timeout_retransmissions: u64,
    stalls: u64,
    stall_ns: u64,
    last_data_ns: Option<u64>,
    snd_max: Option<u32>,
    /// Highest acknowledgment the sender has received.
    una: Option<u32>,
    max_flight: u64,
    flight_sum: u128,
    /// Window scale each side offered: sender, receiver.
    scale: [Option<u8>; 2],
    sack_permitted: [bool; 2],
    timestamps: [bool; 2],
    acks: u64,
    sack_acks: u64,
    max_rwnd: u64,
    /// The sender's initial sequence number, for the trace.
    isn: u32,
    /// When the trace next prints the flight.
    next_sample_ns: u64,
    /// The first loss episode: the highest sequence number sent before its
    /// first retransmission, until an ACK reaches it.
    episode: Episode,
    /// Retransmissions of the first loss episode, its first included, after
    /// at least `TIMEOUT_SILENCE_NS` with no data segment sent: timeouts.
    episode_timeouts: u64,
}

/// Where a flow is in its first loss episode.
#[derive(Default, Clone, Copy, PartialEq, Eq)]
enum Episode {
    #[default]
    Before,
    Open(u32),
    Over,
}

/// `GOODPUT_TRACE=1` prints each retransmission, stall and drop of a
/// data segment; `GOODPUT_TRACE=2` also each ACK the sender receives.
fn tracing() -> bool {
    std::env::var_os("GOODPUT_TRACE").is_some()
}

fn tracing_acks() -> bool {
    std::env::var_os("GOODPUT_TRACE").is_some_and(|v| v == "2")
}

impl Wire {
    /// The shift the receiver's windows are scaled by (RFC 7323: only when
    /// both offered it).
    fn receiver_shift(&self) -> u32 {
        match self.scale {
            [Some(_), Some(b)] => u32::from(b),
            _ => 0,
        }
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one segment's bookkeeping, its trace lines included"
    )]
    fn sent_by_sender(&mut self, s: &Segment, now: u64, stall_after: u64) {
        if s.flags & SYN != 0 {
            self.scale[0] = s.window_scale;
            self.sack_permitted[0] = s.sack_permitted;
            self.timestamps[0] = s.timestamps;
            self.snd_max = Some(s.seq.wrapping_add(1));
            self.isn = s.seq;
            return;
        }
        if s.payload == 0 {
            return;
        }
        let gap = self.last_data_ns.map(|t| now - t);
        let stalled = gap.is_some_and(|g| g > stall_after);
        if let Some(g) = gap
            && stalled
        {
            self.stalls += 1;
            self.stall_ns += g;
            if g >= TIMEOUT_SILENCE_NS
                && self.episode != Episode::Over
                && seq_lt(s.seq, self.snd_max.unwrap_or(s.seq))
            {
                self.episode_timeouts += 1;
            }
            if tracing() {
                println!(
                    "    {:.3} ms: stall of {:.3} ms ends",
                    fl(now) / 1e6,
                    fl(g) / 1e6
                );
            }
        }
        self.last_data_ns = Some(now);
        self.data_segments += 1;
        if s.payload < 1460 {
            self.short_segments += 1;
        }
        let end = s.seq.wrapping_add(s.payload);
        let max = self.snd_max.unwrap_or(s.seq);
        if seq_lt(s.seq, max) {
            self.retransmissions += 1;
            if self.episode == Episode::Before {
                self.episode = Episode::Open(max);
            }
            let old = if seq_lt(end, max) {
                s.payload
            } else {
                max.wrapping_sub(s.seq)
            };
            self.retransmitted_octets += u64::from(old);
            if stalled {
                self.timeout_retransmissions += 1;
            }
            if tracing() {
                let rel = |x: u32| x.wrapping_sub(self.isn);
                println!(
                    "    {:.3} ms: retransmit {}+{}, una {}, snd_max {}",
                    fl(now) / 1e6,
                    rel(s.seq),
                    s.payload,
                    rel(self.una.unwrap_or(s.seq)),
                    rel(max)
                );
            }
        }
        if seq_lt(max, end) {
            self.snd_max = Some(end);
        }
        let top = self.snd_max.unwrap_or(end);
        let flight = u64::from(top.wrapping_sub(self.una.unwrap_or(s.seq)));
        self.max_flight = self.max_flight.max(flight);
        self.flight_sum += u128::from(flight);
        if tracing() && now >= self.next_sample_ns {
            self.next_sample_ns = now + stall_after - 25_000_000;
            println!(
                "    {:.3} ms: flight {} octets, {} data segments so far",
                fl(now) / 1e6,
                flight,
                self.data_segments
            );
        }
    }

    const fn sent_by_receiver(&mut self, s: &Segment) {
        if s.flags & SYN != 0 {
            self.scale[1] = s.window_scale;
            self.sack_permitted[1] = s.sack_permitted;
            self.timestamps[1] = s.timestamps;
            return;
        }
        self.acks += 1;
        if s.sack_blocks > 0 {
            self.sack_acks += 1;
        }
    }

    fn arrived_at_sender(&mut self, s: &Segment, now: u64) {
        if s.flags & ACK == 0 {
            return;
        }
        if tracing_acks() {
            println!(
                "    {:.3} ms: ACK {} arrives, window {}, {} SACK blocks",
                fl(now) / 1e6,
                s.ack.wrapping_sub(self.isn),
                u64::from(s.window)
                    << if s.flags & SYN == 0 {
                        self.receiver_shift()
                    } else {
                        0
                    },
                s.sack_blocks
            );
        }
        match self.una {
            Some(u) if !seq_lt(u, s.ack) => {}
            _ => self.una = Some(s.ack),
        }
        if let Episode::Open(recover) = self.episode
            && !seq_lt(s.ack, recover)
        {
            self.episode = Episode::Over;
        }
        if s.flags & SYN == 0 {
            let rwnd = u64::from(s.window) << self.receiver_shift();
            self.max_rwnd = self.max_rwnd.max(rwnd);
        }
    }

    fn mean_flight(&self) -> u64 {
        if self.data_segments == 0 {
            return 0;
        }
        (self.flight_sum / u128::from(self.data_segments)) as u64
    }
}

/// The emulated link: both directions and what crossed it.
struct Link {
    /// 0: sender to receiver; 1: receiver to sender.
    dirs: [Direction; 2],
    wire: Vec<Wire>,
    stall_after: u64,
}

impl Link {
    fn new(s: &Scenario, seed: u64) -> Self {
        Self {
            dirs: [Direction::new(s, seed), Direction::new(s, seed ^ 0xa5a5)],
            wire: vec![Wire::default(); s.flows],
            stall_after: s.rtt_ms * 1_000_000 + 25_000_000,
        }
    }

    fn flow(&self, s: &Segment, side: usize) -> Option<usize> {
        let port = if side == 0 { s.src_port } else { s.dst_port };
        let flow = usize::from(port.checked_sub(CLIENT_PORT)?);
        (flow < self.wire.len()).then_some(flow)
    }

    /// Puts what each side transmitted on the wire. Gives whether there
    /// was any.
    #[allow(
        clippy::iter_with_drain,
        reason = "the outbox goes back with its allocation"
    )]
    fn take_outboxes(&mut self, ports: &Shared, now: u64) -> bool {
        let mut p = ports.borrow_mut();
        let mut any = false;
        for side in 0..2 {
            let sent = std::mem::take(&mut p.outbox[side]);
            for packet in &sent {
                if let Some(s) = parse(packet)
                    && let Some(f) = self.flow(&s, side)
                {
                    if side == 0 {
                        self.wire[f].sent_by_sender(&s, now, self.stall_after);
                    } else {
                        self.wire[f].sent_by_receiver(&s);
                    }
                }
            }
            let mut sent = sent;
            any |= !sent.is_empty();
            for packet in sent.drain(..) {
                if let Some(dropped) = self.dirs[side].send(now, packet) {
                    if tracing()
                        && side == 0
                        && let Some(s) = parse(&dropped)
                        && let Some(f) = self.flow(&s, 0)
                    {
                        println!(
                            "    {:.3} ms: link drops {}+{}",
                            fl(now) / 1e6,
                            s.seq.wrapping_sub(self.wire[f].isn),
                            s.payload
                        );
                    }
                    p.pool.push(dropped);
                }
            }
            p.outbox[side] = sent;
        }
        any
    }

    /// Moves the packets that have arrived by `now` to their side's ready
    /// queue. Gives whether there were any.
    fn deliver(&mut self, ports: &Shared, now: u64) -> bool {
        let mut p = ports.borrow_mut();
        let mut any = false;
        for dir in 0..2 {
            while let Some(packet) = self.dirs[dir].arrived(now) {
                if dir == 1
                    && let Some(s) = parse(&packet)
                    && let Some(f) = self.flow(&s, 1)
                {
                    self.wire[f].arrived_at_sender(&s, now);
                }
                p.ready[1 - dir].push_back(packet);
                any = true;
            }
        }
        any
    }

    fn next_arrival(&self) -> Option<u64> {
        match (self.dirs[0].next_arrival(), self.dirs[1].next_arrival()) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
    }
}

const CLIENT_PORT: u16 = 10000;
const SERVER_PORT: u16 = 80;

/// The octet at `offset` of flow `flow`'s data.
fn pattern(flow: usize, len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    let mut rng = Rng(SEED ^ (flow as u64 + 1));
    while out.len() < len {
        out.extend_from_slice(&rng.next().to_le_bytes());
    }
    out.truncate(len);
    out
}

/// One flow's result.
struct FlowOutcome {
    delivered: u64,
    done_ns: Option<u64>,
    /// Octets delivered when the first flow finished (at the end, when
    /// none did).
    at_first_done: u64,
}

/// One row's result.
struct Outcome {
    flows: Vec<FlowOutcome>,
    end_ns: u64,
    link: Link,
    counts: Option<Counts>,
    /// Times the clock moved 1 µs because an interface asked to be polled
    /// again at once and nothing had happened.
    nudges: u64,
}

/// Starts the counter, if any.
fn start(counter: Option<&Counter>) {
    if let Some(c) = counter {
        c.enable();
    }
}

fn stop(counter: Option<&Counter>) {
    if let Some(c) = counter {
        c.disable();
    }
}

mod support;

/// One interface's end of the emulated link, as each stack's `phy` asks
/// for it: smoltcp's tokens, or Fictionet's lent frame bytes. Defines
/// `Dev`, `Device for Dev` and `dev(ports, side)`.
macro_rules! dev {
    (smoltcp) => {
        use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};

        /// One interface's end of the emulated link.
        pub struct Dev {
            ports: Shared,
            side: usize,
        }

        const fn dev(ports: Shared, side: usize) -> Dev {
            Dev { ports, side }
        }

        pub struct Rx(Vec<u8>, Shared);
        pub struct Tx(Shared, usize);

        impl RxToken for Rx {
            fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
                let r = f(&self.0);
                self.1.borrow_mut().pool.push(self.0);
                r
            }
        }

        impl TxToken for Tx {
            fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
                let mut ports = self.0.borrow_mut();
                let mut packet = ports.pool.pop().unwrap_or_default();
                packet.clear();
                packet.resize(len, 0);
                let r = f(&mut packet);
                ports.outbox[self.1].push(packet);
                r
            }
        }

        impl Device for Dev {
            type RxToken<'a> = Rx;
            type TxToken<'a> = Tx;

            fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
                let packet = self.ports.borrow_mut().ready[self.side].pop_front()?;
                Some((
                    Rx(packet, self.ports.clone()),
                    Tx(self.ports.clone(), self.side),
                ))
            }

            fn transmit(&mut self, _: Instant) -> Option<Tx> {
                Some(Tx(self.ports.clone(), self.side))
            }

            fn capabilities(&self) -> DeviceCapabilities {
                let mut caps = DeviceCapabilities::default();
                caps.medium = Medium::Ip;
                caps.max_transmission_unit = MTU;
                caps
            }
        }
    };
    (fictionet_net) => {
        use fictionet_net::phy::{Device, DeviceCapabilities, Medium};

        /// One interface's end of the emulated link: the packet received and
        /// not yet released, and the packet being filled.
        pub struct Dev {
            ports: Shared,
            side: usize,
            held: Vec<u8>,
            out: Vec<u8>,
        }

        const fn dev(ports: Shared, side: usize) -> Dev {
            Dev {
                ports,
                side,
                held: Vec::new(),
                out: Vec::new(),
            }
        }

        impl Device for Dev {
            fn capabilities(&self) -> DeviceCapabilities {
                let mut caps = DeviceCapabilities::default();
                caps.medium = Medium::Ip;
                caps.max_transmission_unit = MTU;
                caps
            }

            fn receive(&mut self, _: Instant) -> Option<&[u8]> {
                self.held = self.ports.borrow_mut().ready[self.side].pop_front()?;
                Some(&self.held)
            }

            fn release(&mut self) {
                let packet = std::mem::take(&mut self.held);
                self.ports.borrow_mut().pool.push(packet);
            }

            fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
                let mut packet = self.ports.borrow_mut().pool.pop().unwrap_or_default();
                packet.clear();
                packet.resize(len, 0);
                self.out = packet;
                Some(&mut self.out)
            }

            fn send(&mut self) {
                let packet = std::mem::take(&mut self.out);
                self.ports.borrow_mut().outbox[self.side].push(packet);
            }
        }
    };
}

mod smol {
    use super::{
        BUFFER, CLIENT_PORT, FlowOutcome, Link, MTU, Outcome, SERVER_PORT, SIM_LIMIT_NS, Scenario,
        Shared, pattern, ports, start, stop,
    };
    use fictionet_bench_support::Counter;

    use super::support::Fixed;
    use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
    use smoltcp::socket::tcp;
    use smoltcp::time::Instant;
    use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr};

    /// The row's one setting: the congestion controller.
    pub type Setup = fn(&mut tcp::Socket<'static>);

    dev!(smoltcp);

    fn iface(device: &mut Dev, last: u8) -> Interface {
        let config = Config::fixed(HardwareAddress::Ip);
        let mut iface = Interface::new(config, device, Instant::from_millis(0));
        iface.update_ip_addrs(|addrs| {
            addrs
                .push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
                .unwrap();
        });
        iface
    }

    fn socket(setup: Setup) -> tcp::Socket<'static> {
        let mut s = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; BUFFER]),
            tcp::SocketBuffer::new(vec![0; BUFFER]),
        );
        setup(&mut s);
        s
    }

    /// Transfers `bytes` octets on each of the scenario's flows.
    #[allow(
        clippy::too_many_lines,
        reason = "the whole transfer loop reads best in one piece"
    )]
    #[allow(
        clippy::many_single_char_names,
        reason = "a and b are the two ends, the same letters in every bench"
    )]
    pub fn run(
        scenario: &Scenario,
        bytes: usize,
        setup: Setup,
        seed: u64,
        counter: Option<&Counter>,
    ) -> Outcome {
        let shared = ports();
        let mut link = Link::new(scenario, seed);
        let mut da = dev(shared.clone(), 0);
        let mut db = dev(shared.clone(), 1);
        let mut a = iface(&mut da, 1);
        let mut b = iface(&mut db, 2);
        let mut sa = SocketSet::new(Vec::with_capacity(scenario.flows));
        let mut sb = SocketSet::new(Vec::with_capacity(scenario.flows));
        let n = scenario.flows;
        let mut clients: Vec<SocketHandle> = Vec::with_capacity(n);
        let mut servers: Vec<SocketHandle> = Vec::with_capacity(n);
        let data: Vec<Vec<u8>> = (0..n).map(|f| pattern(f, bytes)).collect();
        let mut got: Vec<Vec<u8>> = (0..n).map(|_| vec![0; bytes]).collect();
        let mut sent = vec![0usize; n];
        let mut read = vec![0usize; n];
        let mut done: Vec<Option<u64>> = vec![None; n];
        let mut at_first_done = vec![0u64; n];
        if let Some(c) = counter {
            c.reset();
        }
        for f in 0..n {
            let port = SERVER_PORT + f as u16;
            let mut server = socket(setup);
            server.listen(port).unwrap();
            servers.push(sb.add(server));
            let mut client = socket(setup);
            client
                .connect(
                    a.context(),
                    (IpAddress::v4(10, 0, 0, 2), port),
                    CLIENT_PORT + f as u16,
                )
                .unwrap();
            clients.push(sa.add(client));
        }
        let mut now: u64 = 0;
        let mut nudges = 0u64;
        loop {
            let t = Instant::from_micros((now / 1000) as i64);
            let mut progress = link.deliver(&shared, now);
            let mut fresh = [(0usize, 0usize); 2];
            start(counter);
            a.poll(t, &mut da, &mut sa);
            b.poll(t, &mut db, &mut sb);
            for f in 0..n {
                let c = sa.get_mut::<tcp::Socket<'_>>(clients[f]);
                if sent[f] < bytes && c.can_send() {
                    let k = c.send_slice(&data[f][sent[f]..]).unwrap();
                    sent[f] += k;
                    progress |= k > 0;
                }
                let s = sb.get_mut::<tcp::Socket<'_>>(servers[f]);
                let from = read[f];
                while read[f] < bytes && s.can_recv() {
                    read[f] += s.recv_slice(&mut got[f][read[f]..]).unwrap();
                }
                fresh[f] = (from, read[f]);
            }
            let wake_a = a.poll_at(t, &sa);
            let wake_b = b.poll_at(t, &sb);
            stop(counter);
            progress |= link.take_outboxes(&shared, now);
            for f in 0..n {
                let (from, to) = fresh[f];
                if from == to {
                    continue;
                }
                progress = true;
                if got[f][from..to] != data[f][from..to] {
                    let at = (from..to).find(|&i| got[f][i] != data[f][i]).unwrap();
                    panic!("flow {f}: octet {at} differs from what was sent");
                }
                if to == bytes && done[f].is_none() {
                    if done.iter().all(Option::is_none) {
                        for g in 0..n {
                            at_first_done[g] = read[g] as u64;
                        }
                    }
                    done[f] = Some(now);
                }
            }
            if done.iter().all(Option::is_some) || now > SIM_LIMIT_NS {
                break;
            }
            let mut next = link.next_arrival().unwrap_or(u64::MAX);
            for wake in [wake_a, wake_b].into_iter().flatten() {
                let at = wake.total_micros().max(0) as u64 * 1000;
                next = next.min(at);
            }
            assert!(
                next != u64::MAX,
                "{}: nothing left to happen at {now} ns",
                scenario.name
            );
            if next <= now {
                if !progress {
                    nudges += 1;
                    now += 1000;
                }
            } else {
                now = next;
            }
        }
        let counts = counter.map(Counter::read);
        if done.iter().all(Option::is_none) {
            for g in 0..n {
                at_first_done[g] = read[g] as u64;
            }
        }
        Outcome {
            flows: (0..n)
                .map(|f| FlowOutcome {
                    delivered: read[f] as u64,
                    done_ns: done[f],
                    at_first_done: at_first_done[f],
                })
                .collect(),
            end_ns: now,
            link,
            counts,
            nudges,
        }
    }
}

mod ours {
    use super::{
        BUFFER, CLIENT_PORT, FlowOutcome, Link, MTU, Outcome, SERVER_PORT, SIM_LIMIT_NS, Scenario,
        Shared, pattern, ports, start, stop,
    };
    use fictionet_bench_support::Counter;

    use super::support::{SECRETS, net_limits};
    use fictionet_core::{Address, Cidr, Endpoint};
    use fictionet_layer_udp::MIN_RECEIVE_BUFFER;
    use fictionet_net::address::HardwareAddress;
    use fictionet_net::socket::tcp;
    use fictionet_net::time::Instant;
    use fictionet_net::{Limits, Net, OwnedNet, TcpListener, TcpStream};

    dev!(fictionet_net);

    fn net(device: &mut Dev, last: u8, limits: Limits) -> OwnedNet {
        let mut net = Net::builder(HardwareAddress::Ip, SECRETS, limits)
            .build(device, Instant::from_millis(0))
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
            .unwrap();
        net
    }

    /// Transfers `bytes` octets on each of the scenario's flows.
    #[allow(
        clippy::too_many_lines,
        reason = "the whole transfer loop reads best in one piece"
    )]
    #[allow(
        clippy::many_single_char_names,
        reason = "a and b are the two ends, the same letters in every bench"
    )]
    pub fn run(
        scenario: &Scenario,
        bytes: usize,
        options: tcp::TcpOptions,
        seed: u64,
        counter: Option<&Counter>,
    ) -> Outcome {
        let shared = ports();
        let mut link = Link::new(scenario, seed);
        let mut da = dev(shared.clone(), 0);
        let mut db = dev(shared.clone(), 1);
        let n = scenario.flows;
        // TCP only: no UDP socket, and the least UDP queue the limits take.
        let mut a = net(&mut da, 1, net_limits(n, BUFFER, 0, 1, MIN_RECEIVE_BUFFER));
        let mut b = net(&mut db, 2, net_limits(n, BUFFER, 0, 1, MIN_RECEIVE_BUFFER));
        let mut clients: Vec<TcpStream> = Vec::with_capacity(n);
        let mut listeners: Vec<TcpListener> = Vec::with_capacity(n);
        let mut servers: Vec<Option<TcpStream>> = Vec::with_capacity(n);
        let data: Vec<Vec<u8>> = (0..n).map(|f| pattern(f, bytes)).collect();
        let mut got: Vec<Vec<u8>> = (0..n).map(|_| vec![0; bytes]).collect();
        let mut sent = vec![0usize; n];
        let mut read = vec![0usize; n];
        let mut done: Vec<Option<u64>> = vec![None; n];
        let mut at_first_done = vec![0u64; n];
        if let Some(c) = counter {
            c.reset();
        }
        for f in 0..n {
            let port = SERVER_PORT + f as u16;
            listeners.push(b.listen_with(port, options).unwrap());
            servers.push(None);
            let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), port);
            let client = a
                .connect_with(remote, CLIENT_PORT + f as u16, options)
                .unwrap();
            clients.push(client);
        }
        let mut now: u64 = 0;
        let mut nudges = 0u64;
        loop {
            let t = Instant::from_micros((now / 1000) as i64);
            let mut progress = link.deliver(&shared, now);
            let mut fresh = [(0usize, 0usize); 2];
            start(counter);
            a.poll(t, &mut da);
            b.poll(t, &mut db);
            for f in 0..n {
                let mut c = a.tcp_mut(&clients[f]);
                if sent[f] < bytes && c.status().unwrap().can_send {
                    let k = c.send(&data[f][sent[f]..]).unwrap();
                    sent[f] += k;
                    progress |= k > 0;
                }
                if servers[f].is_none() {
                    servers[f] = b.accept(&mut listeners[f]).unwrap();
                }
                let from = read[f];
                if let Some(server) = &servers[f] {
                    let mut s = b.tcp_mut(server);
                    while read[f] < bytes
                        && let Ok(k @ 1..) = s.recv(&mut got[f][read[f]..])
                    {
                        read[f] += k;
                    }
                }
                fresh[f] = (from, read[f]);
            }
            let wake_a = a.poll_at(t);
            let wake_b = b.poll_at(t);
            stop(counter);
            progress |= link.take_outboxes(&shared, now);
            for f in 0..n {
                let (from, to) = fresh[f];
                if from == to {
                    continue;
                }
                progress = true;
                if got[f][from..to] != data[f][from..to] {
                    let at = (from..to).find(|&i| got[f][i] != data[f][i]).unwrap();
                    panic!("flow {f}: octet {at} differs from what was sent");
                }
                if to == bytes && done[f].is_none() {
                    if done.iter().all(Option::is_none) {
                        for g in 0..n {
                            at_first_done[g] = read[g] as u64;
                        }
                    }
                    done[f] = Some(now);
                }
            }
            if done.iter().all(Option::is_some) || now > SIM_LIMIT_NS {
                break;
            }
            let mut next = link.next_arrival().unwrap_or(u64::MAX);
            for wake in [wake_a, wake_b].into_iter().flatten() {
                let at = wake.total_micros().max(0) as u64 * 1000;
                next = next.min(at);
            }
            assert!(
                next != u64::MAX,
                "{}: nothing left to happen at {now} ns",
                scenario.name
            );
            if next <= now {
                if !progress {
                    nudges += 1;
                    now += 1000;
                }
            } else {
                now = next;
            }
        }
        let counts = counter.map(Counter::read);
        if done.iter().all(Option::is_none) {
            for g in 0..n {
                at_first_done[g] = read[g] as u64;
            }
        }
        Outcome {
            flows: (0..n)
                .map(|f| FlowOutcome {
                    delivered: read[f] as u64,
                    done_ns: done[f],
                    at_first_done: at_first_done[f],
                })
                .collect(),
            end_ns: now,
            link,
            counts,
            nudges,
        }
    }
}

/// The transfer on lwIP 2.1.3, which holds both ends (`benches/lwip/bench.c`).
#[cfg(feature = "bench-lwip")]
#[allow(
    unsafe_code,
    reason = "calls into lwIP's C program, with buffers that outlive the run"
)]
mod lwip {
    use super::{
        FlowOutcome, Link, Outcome, Rng, SIM_LIMIT_NS, Scenario, Shared, pattern, ports, start,
        stop,
    };
    use fictionet_bench_support::Counter;

    /// The longest packet `lwip_goodput_output` writes (`FRAME` in bench.c).
    const FRAME: usize = 1600;

    #[link(name = "lwip_goodput", kind = "static")]
    unsafe extern "C" {
        fn lwip_goodput_new(phase: u32) -> i32;
        fn lwip_goodput_flow(data: *const u8, got: *mut u8, len: usize);
        fn lwip_goodput_input(side: i32, packet: *const u8, len: usize);
        fn lwip_goodput_poll(ms: u32) -> u32;
        fn lwip_goodput_output(side: i32, packet: *mut u8) -> usize;
        fn lwip_goodput_read(flow: i32) -> usize;
    }

    /// Moves what lwIP sent to the link's outboxes.
    fn take_output(shared: &Shared) {
        let mut ports = shared.borrow_mut();
        for side in 0..2 {
            loop {
                let mut packet = ports.pool.pop().unwrap_or_default();
                packet.clear();
                packet.resize(FRAME, 0);
                // SAFETY: `packet` has the FRAME octets that may be written.
                let len = unsafe { lwip_goodput_output(side as i32, packet.as_mut_ptr()) };
                packet.truncate(len);
                if len == 0 {
                    ports.pool.push(packet);
                    break;
                }
                ports.outbox[side].push(packet);
            }
        }
    }

    /// Hands lwIP what arrived and polls it at `now`. Gives when it wants the
    /// next poll.
    fn poll(shared: &Shared, now: u64, counter: Option<&Counter>) -> u64 {
        let ms = now / 1_000_000;
        start(counter);
        for side in 0..2 {
            loop {
                let packet = shared.borrow_mut().ready[side].pop_front();
                let Some(packet) = packet else { break };
                // SAFETY: lwIP copies the `packet.len()` octets.
                unsafe { lwip_goodput_input(side as i32, packet.as_ptr(), packet.len()) };
                shared.borrow_mut().pool.push(packet);
            }
        }
        // SAFETY: plain values.
        let sleep = unsafe { lwip_goodput_poll(ms as u32) };
        stop(counter);
        (ms + u64::from(sleep)) * 1_000_000
    }

    /// Transfers `bytes` octets on each of the scenario's flows. `seed` also
    /// chooses where lwIP's timer stands when the run begins: a device does
    /// not start one then.
    pub fn run(scenario: &Scenario, bytes: usize, seed: u64, counter: Option<&Counter>) -> Outcome {
        let shared = ports();
        let mut link = Link::new(scenario, seed);
        let n = scenario.flows;
        let data: Vec<Vec<u8>> = (0..n).map(|f| pattern(f, bytes)).collect();
        let mut got: Vec<Vec<u8>> = (0..n).map(|_| vec![0; bytes]).collect();
        let mut read = vec![0; n];
        let mut done: Vec<Option<u64>> = vec![None; n];
        let mut at_first_done = None;
        if let Some(c) = counter {
            c.reset();
        }
        let phase = (Rng(seed ^ 0x5a5a).next() % 500) as u32;
        // SAFETY: lwIP is driven from this thread only. `data` and `got` hold
        // `bytes` octets each and outlive every call below.
        unsafe {
            assert_eq!(lwip_goodput_new(phase), 0, "lwIP: both ends up");
            for f in 0..n {
                lwip_goodput_flow(data[f].as_ptr(), got[f].as_mut_ptr(), bytes);
            }
        }
        let mut now: u64 = 0;
        let mut nudges = 0u64;
        loop {
            let mut progress = link.deliver(&shared, now);
            let wake = poll(&shared, now, counter);
            take_output(&shared);
            progress |= link.take_outboxes(&shared, now);
            let before = read.clone();
            for f in 0..n {
                // SAFETY: plain values.
                read[f] = unsafe { lwip_goodput_read(f as i32) };
                if read[f] == bytes && done[f].is_none() {
                    done[f] = Some(now);
                }
            }
            progress |= read != before;
            if at_first_done.is_none() && done.iter().any(Option::is_some) {
                at_first_done = Some(read.clone());
            }
            if done.iter().all(Option::is_some) || now > SIM_LIMIT_NS {
                break;
            }
            let next = link.next_arrival().map_or(wake, |at| at.min(wake));
            if next > now {
                now = next;
            } else if !progress {
                nudges += 1;
                now += 1000;
            }
        }
        let counts = counter.map(Counter::read);
        for f in 0..n {
            assert!(
                got[f][..read[f]] == data[f][..read[f]],
                "flow {f}: what arrived differs from what was sent"
            );
        }
        let at_first_done = at_first_done.unwrap_or_else(|| read.clone());
        Outcome {
            flows: (0..n)
                .map(|f| FlowOutcome {
                    delivered: read[f] as u64,
                    done_ns: done[f],
                    at_first_done: at_first_done[f] as u64,
                })
                .collect(),
            end_ns: now,
            link,
            counts,
            nudges,
        }
    }
}

fn smol_none(s: &mut smoltcp::socket::tcp::Socket<'static>) {
    s.set_congestion_control(smoltcp::socket::tcp::CongestionControl::None);
}

#[cfg(feature = "bench-smoltcp-cc")]
fn smol_reno(s: &mut smoltcp::socket::tcp::Socket<'static>) {
    s.set_congestion_control(smoltcp::socket::tcp::CongestionControl::Reno);
}

#[cfg(feature = "bench-smoltcp-cc")]
fn smol_cubic(s: &mut smoltcp::socket::tcp::Socket<'static>) {
    s.set_congestion_control(smoltcp::socket::tcp::CongestionControl::Cubic);
}

const OURS_RENO: fictionet_net::socket::tcp::TcpOptions =
    fictionet_net::socket::tcp::TcpOptions::new()
        .congestion_control(fictionet_net::socket::tcp::Algorithm::Reno);

const OURS_CUBIC: fictionet_net::socket::tcp::TcpOptions =
    fictionet_net::socket::tcp::TcpOptions::new()
        .congestion_control(fictionet_net::socket::tcp::Algorithm::Cubic);

/// A stack and its congestion controller.
enum Row {
    Smol(&'static str, smol::Setup),
    Ours(&'static str, fictionet_net::socket::tcp::TcpOptions),
    #[cfg(feature = "bench-lwip")]
    Lwip(&'static str),
}

impl Row {
    const fn name(&self) -> &'static str {
        match self {
            Self::Smol(name, _) | Self::Ours(name, _) => name,
            #[cfg(feature = "bench-lwip")]
            Self::Lwip(name) => name,
        }
    }

    fn run(&self, s: &Scenario, bytes: usize, seed: u64, counter: Option<&Counter>) -> Outcome {
        match self {
            Self::Smol(_, setup) => smol::run(s, bytes, *setup, seed, counter),
            Self::Ours(_, options) => ours::run(s, bytes, *options, seed, counter),
            #[cfg(feature = "bench-lwip")]
            Self::Lwip(_) => lwip::run(s, bytes, seed, counter),
        }
    }
}

/// The scenarios the recovery check runs: a slow-start overshoot into a
/// full queue drops many segments of one window, and Reno once waited for
/// its retransmission timer to repair the last of them.
const RECOVERY_CHECKED: [&str; 3] = ["10M 200ms 0%", "1G 1ms 0%", "100M 50ms 0% 2 flows"];

/// Octets each flow of the recovery check transfers: enough for the first
/// loss episode and the congestion avoidance after it.
const RECOVERY_BYTES: usize = 4 << 20;

/// smoltcp 0.14.0 Reno's goodput (Mbit/s) on `RECOVERY_CHECKED` with
/// `RECOVERY_BYTES` per flow, as this harness measures it with the feature
/// `bench-smoltcp-cc`, under which the check runs smoltcp's rows itself.
#[cfg(not(feature = "bench-smoltcp-cc"))]
const SMOLTCP_RENO: [f64; 3] = [3.5512, 31.4228, 22.3219];

/// Goodput of a row, Mbit/s: octets delivered over the time to the last.
fn goodput_of(o: &Outcome) -> f64 {
    let delivered: u64 = o.flows.iter().map(|f| f.delivered).sum();
    let end = o
        .flows
        .iter()
        .map(|f| f.done_ns.unwrap_or(o.end_ns))
        .max()
        .unwrap_or(o.end_ns);
    mbit(delivered, end)
}

/// Ours Reno on `RECOVERY_CHECKED`: every flow has a loss episode, repairs
/// it with no retransmission timeout, and the goodput is at least smoltcp
/// Reno's.
///
/// # Panics
///
/// When any of that fails, or an octet goes undelivered.
pub fn check_recovery() {
    for (i, name) in RECOVERY_CHECKED.iter().enumerate() {
        let s = SCENARIOS
            .iter()
            .find(|s| s.name == *name)
            .expect("a scenario of the table");
        let o = ours::run(s, RECOVERY_BYTES, OURS_RENO, SEED, None);
        let delivered: u64 = o.flows.iter().map(|f| f.delivered).sum();
        assert_eq!(
            delivered,
            RECOVERY_BYTES as u64 * s.flows as u64,
            "{name}: every octet delivered"
        );
        for (f, w) in o.link.wire.iter().enumerate() {
            assert!(
                w.episode != Episode::Before,
                "{name}: flow {f} had no loss episode"
            );
            assert_eq!(
                w.episode_timeouts, 0,
                "{name}: flow {f} waited for the retransmission timer in its first loss episode"
            );
        }
        #[cfg(feature = "bench-smoltcp-cc")]
        let smol = {
            let _ = i;
            goodput_of(&smol::run(s, RECOVERY_BYTES, smol_reno, SEED, None))
        };
        #[cfg(not(feature = "bench-smoltcp-cc"))]
        let smol = SMOLTCP_RENO[i];
        let ours = goodput_of(&o);
        println!("RECOVERY\t{name}\tours reno {ours:.2}\tsmoltcp reno {smol:.2}");
        assert!(
            ours >= smol,
            "{name}: ours Reno {ours:.2} Mbit/s, below smoltcp Reno's {smol:.2}"
        );
    }
}

/// A run gives the same whatever ran before it: lwIP keeps its state.
///
/// # Panics
///
/// When a run after another one differs from the first.
fn check_repeats() {
    let [short, long, ..] = &SCENARIOS;
    for row in rows() {
        let run = |s| goodput_of(&row.run(s, RECOVERY_BYTES, SEED, None));
        let first = run(long);
        run(short);
        assert!(
            run(long).total_cmp(&first).is_eq(),
            "{} on {}: the order of the runs changes the goodput",
            row.name(),
            long.name
        );
    }
}

/// Each stack's median goodput over `seeds` runs with other losses, late
/// packets and lwIP timers, the lowest and the highest, and its median stalls.
fn print_medians(s: &Scenario, seeds: u64) {
    for row in rows() {
        let (mut goodput, mut stalls): (Vec<f64>, Vec<u64>) = (0..seeds)
            .map(|i| {
                let o = row.run(s, BYTES, SEED + i, None);
                let stalls = o.link.wire.iter().map(|w| w.stalls).sum::<u64>();
                (goodput_of(&o), stalls)
            })
            .unzip();
        goodput.sort_by(f64::total_cmp);
        stalls.sort_unstable();
        let middle = goodput.len() / 2;
        println!(
            "MEDIAN\t{}\t{}\t{:.2}\t{:.2}\t{:.2}\t{}",
            s.name,
            row.name(),
            goodput[middle],
            goodput[0],
            goodput[goodput.len() - 1],
            stalls[middle]
        );
    }
}

fn rows() -> Vec<Row> {
    let mut rows = vec![Row::Smol("smoltcp none (default)", smol_none)];
    #[cfg(feature = "bench-smoltcp-cc")]
    {
        rows.push(Row::Smol("smoltcp reno", smol_reno));
        rows.push(Row::Smol("smoltcp cubic", smol_cubic));
    }
    rows.push(Row::Ours("ours reno (default)", OURS_RENO));
    rows.push(Row::Ours("ours cubic", OURS_CUBIC));
    #[cfg(feature = "bench-lwip")]
    rows.push(Row::Lwip("lwip"));
    rows
}

/// A count as a float, for a ratio or a printed figure.
#[allow(
    clippy::cast_precision_loss,
    reason = "counts of octets, nanoseconds and instructions stay below 2^52"
)]
const fn fl(count: u64) -> f64 {
    count as f64
}

fn mbit(octets: u64, ns: u64) -> f64 {
    fl(octets) * 8.0 * 1000.0 / fl(ns.max(1))
}

#[allow(clippy::too_many_lines, reason = "one table, its columns in order")]
fn print_scenario(s: &Scenario, bytes: usize, results: &[(&str, Outcome)]) {
    println!();
    println!(
        "== {} == {} Mbit/s ({} B/ms) each way, RTT {} ms, queue {} packets, loss {}%, reorder {}% (+1 ms), MTU {MTU}, {} x {} MiB, buffers {} KiB, seed {SEED:#x}",
        s.name,
        s.mbit,
        s.bytes_per_ms(),
        s.rtt_ms,
        s.queue(),
        fl(s.loss_ppm) / 10_000.0,
        fl(s.reorder_ppm) / 10_000.0,
        s.flows,
        bytes as u64 / MIB,
        BUFFER / 1024,
    );
    println!(
        "  {:24} {:>9} {:>9} {:>8} {:>7} {:>7} {:>8} {:>7} {:>8} {:>8} {:>8} {:>9} {:>11} {:>8} {:>12} {:>12}",
        "stack",
        "Mbit/s",
        "time s",
        "data seg",
        "short",
        "retx",
        "stall rx",
        "stalls",
        "stall s",
        "maxfl kB",
        "avgfl kB",
        "rwnd kB",
        "drop q/loss",
        "sack acks",
        "instr/MiB",
        "cycles/MiB"
    );
    for (name, o) in results {
        let delivered: u64 = o.flows.iter().map(|f| f.delivered).sum();
        let total = bytes as u64 * o.flows.len() as u64;
        let end = o
            .flows
            .iter()
            .map(|f| f.done_ns.unwrap_or(o.end_ns))
            .max()
            .unwrap_or(o.end_ns);
        let finished = delivered == total;
        let w = &o.link.wire;
        let sum = |g: fn(&Wire) -> u64| w.iter().map(g).sum::<u64>();
        let max = |g: fn(&Wire) -> u64| w.iter().map(g).max().unwrap_or(0);
        let per_mib = |c: Option<u64>| match c {
            Some(c) if delivered > 0 => format!("{:.0}", fl(c) * fl(MIB) / fl(delivered)),
            _ => "-".to_string(),
        };
        let link = &o.link.dirs;
        println!(
            "  {:24} {:>9.2} {:>9.3} {:>8} {:>7} {:>7} {:>8} {:>7} {:>8.2} {:>8.1} {:>8.1} {:>9.1} {:>11} {:>8} {:>12} {:>12}{}",
            name,
            mbit(delivered, end),
            fl(end) / 1e9,
            sum(|x| x.data_segments),
            sum(|x| x.short_segments),
            sum(|x| x.retransmissions),
            sum(|x| x.timeout_retransmissions),
            sum(|x| x.stalls),
            fl(sum(|x| x.stall_ns)) / 1e9,
            fl(max(|x| x.max_flight)) / 1000.0,
            fl(max(Wire::mean_flight)) / 1000.0,
            fl(max(|x| x.max_rwnd)) / 1000.0,
            format!(
                "{}/{}",
                link[0].tail_drops + link[1].tail_drops,
                link[0].losses + link[1].losses
            ),
            sum(|x| x.sack_acks),
            per_mib(o.counts.map(|c| c.instructions)),
            per_mib(o.counts.and_then(|c| c.cycles)),
            if finished {
                String::new()
            } else {
                format!("  NOT DONE: {delivered} of {total} octets")
            },
        );
        if o.flows.len() > 1 {
            let first: u64 = o.flows.iter().map(|f| f.at_first_done).sum();
            let shares: Vec<String> = o
                .flows
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    format!(
                        "flow {i} {:.2} Mbit/s, share while both ran {:.1}%",
                        mbit(f.delivered, f.done_ns.unwrap_or(o.end_ns)),
                        100.0 * fl(f.at_first_done) / fl(first.max(1))
                    )
                })
                .collect();
            println!("  {:24} {}", "", shares.join("; "));
        }
        let w0 = &w[0];
        println!(
            "  {:24} wscale {:?}/{:?}, sack-permitted {}/{}, timestamps {}/{}, receiver ACKs {}, data drops q/loss {}/{}, ACK drops q/loss {}/{}, reordered {}, nudges {}",
            "",
            w0.scale[0],
            w0.scale[1],
            w0.sack_permitted[0],
            w0.sack_permitted[1],
            w0.timestamps[0],
            w0.timestamps[1],
            sum(|x| x.acks),
            link[0].tail_drops,
            link[0].losses,
            link[1].tail_drops,
            link[1].losses,
            link[0].reordered + link[1].reordered,
            o.nudges,
        );
    }
}

/// Runs the goodput comparison and recovery checks.
///
/// # Panics
///
/// Panics for invalid benchmark settings or a failed recovery check.
pub fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let bench = args.iter().any(|a| a == "--bench");
    let filters: Vec<&String> = args.iter().filter(|a| !a.starts_with('-')).collect();
    let chosen =
        |s: &&Scenario| filters.is_empty() || filters.iter().any(|f| s.name.contains(f.as_str()));
    if let Some(seeds) = args.iter().find_map(|a| a.strip_prefix("--seeds=")) {
        let seeds = seeds.parse().expect("--seeds= and a count");
        SCENARIOS
            .iter()
            .filter(chosen)
            .for_each(|s| print_medians(s, seeds));
        return;
    }
    // Under `cargo test --benches`, a short transfer per row, and the
    // recovery check.
    if !bench {
        check_recovery();
        check_repeats();
    }
    let bytes = if bench { BYTES } else { 256 * 1024 };
    let counter = if bench { Counter::open() } else { None };
    if bench {
        match &counter {
            Some(_) => println!("Instructions and cycles: {}.", Counter::WHAT),
            None => println!("Instructions and cycles: no counter here."),
        }
    }
    let mut summary = Vec::new();
    for s in SCENARIOS.iter().filter(chosen) {
        let mut results = Vec::new();
        for row in rows() {
            let name = row.name();
            if tracing() {
                println!("  -- trace of {} on {name}", s.name);
            }
            let outcome = row.run(s, bytes, SEED, counter.as_ref());
            if !bench {
                let total = bytes as u64 * s.flows as u64;
                let delivered: u64 = outcome.flows.iter().map(|f| f.delivered).sum();
                assert_eq!(delivered, total, "{} {name}: every octet delivered", s.name);
            }
            results.push((name, outcome));
        }
        print_scenario(s, bytes, &results);
        summary.push((s.name, results));
    }
    println!();
    println!("Goodput (Mbit/s, simulated) and instructions per delivered MiB:");
    for (scenario, results) in &summary {
        for (name, o) in results {
            let delivered: u64 = o.flows.iter().map(|f| f.delivered).sum();
            let end = o
                .flows
                .iter()
                .map(|f| f.done_ns.unwrap_or(o.end_ns))
                .max()
                .unwrap_or(o.end_ns);
            let instr = o.counts.map_or_else(
                || "-".to_string(),
                |c| format!("{:.0}", fl(c.instructions) * fl(MIB) / fl(delivered.max(1))),
            );
            println!(
                "GOODPUT\t{scenario}\t{name}\t{:.2}\t{instr}",
                mbit(delivered, end)
            );
        }
    }
}
