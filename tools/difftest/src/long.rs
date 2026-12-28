//! `--part long`: two Fictionet hosts for many simulated minutes.
//!
//! The other parts end within seconds of traffic. What stops a stack after
//! half a minute at full rate needs longer: a number space that runs out
//! (IPv4 Identifications: 65,536 datagrams without DF and then two minutes
//! of silence), a clock that wraps, a table a stranger filled. Each seed
//! draws a path (device MTU, path MTU, delay), flows, the clock's start and
//! what a stranger floods the first host with, and runs 3 to 30 minutes on
//! the simulated clock. The link loses nothing but what is too large for
//! the path, so one rule holds for every flow: it is never silent for
//! [`SILENCE_US`]. Every octet is compared with the stream's.

use std::collections::VecDeque;
use std::fmt::Write as _;
use std::net::{IpAddr, SocketAddr};
use std::sync::Mutex;
use std::time::Instant;

use crate::app::{Ahead, NO_SOURCE};
use crate::dst::frames::{self, Checksum, Ip4, Seg};
use crate::dst::judge::TENTATIVE_US;
use crate::dst::plan::Rng;
use crate::dst::world::router_ip;
use crate::ours;
use crate::scenarios::{SUBJECT_MAC, peer_host, peer_ip, subject_host, subject_ip};
use crate::stack::{HostConfig, Received, Stack, TcpOptions};
use crate::wire;

use fictionet_difftest_guest::mismatch;

/// The longest a flow may move nothing, in simulated microseconds. The
/// timer of a lost segment, backed off once, is over by then.
pub const SILENCE_US: i64 = 5_000_000;

/// Frames after which a run ends, whatever its time.
const FRAMES: u64 = 6_000_000;

/// The flows' first port; each takes two.
const PORT: u16 = 5000;

/// What a flow carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// Octets as fast as TCP takes them, from the first host or to it.
    Bulk { from_first: bool },
    /// One octet from the second host, sent back, and the next.
    Echo,
    /// A datagram of `size` octets from the first host every `every_us`.
    Datagrams { size: usize, every_us: i64 },
}

/// What the stranger sends the first host.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Flood {
    Nothing,
    /// SYNs to the listening port, each from another address and port.
    Syns,
    /// SYNs and ACKs to a closed port.
    Closed,
    /// Datagrams to a closed port.
    Datagrams,
    /// First fragments whose datagrams never come whole.
    Fragments,
    /// Echo requests.
    Pings,
    /// Packet Too Big messages that quote no segment of ours.
    TooBigs,
    /// ARP requests, or Neighbor Solicitations, from new addresses.
    Neighbors,
}

/// A run, as its seed draws it.
#[derive(Debug, Clone)]
pub struct Plan {
    v6: bool,
    mtu: usize,
    path: usize,
    delay_us: i64,
    minutes: i64,
    start_us: i64,
    tcp: TcpOptions,
    flows: Vec<Kind>,
    flood: Flood,
    flood_every_us: i64,
}

impl Plan {
    /// The plan of `seed`.
    #[must_use]
    pub fn draw(seed: u64) -> Self {
        let mut r = Rng::new(seed ^ 0x10_4617);
        let v6 = r.chance(40);
        let mtu = r.pick(&[1500, 1500, 1500, 9000, 1280]);
        let path = if v6 {
            r.pick(&[mtu, 1280])
        } else {
            r.pick(&[mtu, 1280, 576, 552, 296, 68])
        };
        let mut flows = vec![Kind::Echo];
        if r.chance(80) {
            flows.push(Kind::Bulk { from_first: true });
        }
        if r.chance(60) {
            flows.push(Kind::Bulk { from_first: false });
        }
        if r.chance(60) {
            flows.push(Kind::Datagrams {
                size: r.pick(&[1, 400, 1400, 4000]),
                every_us: r.pick(&[200, 1_000, 10_000]),
            });
        }
        let buffer = r.pick(&[4_096, 65_535, 65_535, 1 << 20]);
        Self {
            v6,
            mtu,
            path: path.min(mtu),
            delay_us: r.pick(&[200, 2_000, 10_000, 50_000]),
            minutes: r.range(3, 30) as i64,
            // At 0, and a minute before milliseconds pass 2^31 and 2^32.
            start_us: r.pick(&[
                0,
                ((1 << 31) - 60_000) * 1_000,
                ((1 << 32) - 60_000) * 1_000,
            ]),
            tcp: TcpOptions {
                rx_bytes: buffer,
                tx_bytes: buffer,
                timestamps: r.chance(50),
                ..TcpOptions::default()
            },
            flows,
            flood: r.pick(&[
                Flood::Nothing,
                Flood::Syns,
                Flood::Closed,
                Flood::Datagrams,
                Flood::Fragments,
                Flood::Pings,
                Flood::TooBigs,
                Flood::Neighbors,
            ]),
            flood_every_us: r.pick(&[500, 2_000, 20_000]),
        }
    }
}

/// What a run gave.
#[derive(Debug, Clone, Default)]
pub struct Outcome {
    /// Rules broken.
    pub broken: Vec<String>,
    /// Frames on the link, the stranger's included.
    pub frames: u64,
    /// Simulated time run.
    pub elapsed_us: i64,
    /// Octets or datagrams each flow moved.
    pub moved: Vec<u64>,
}

/// A flow under way.
struct Flow {
    kind: Kind,
    /// Its sockets at the first and at the second host.
    at: [usize; 2],
    /// Whether its connection is asked for.
    dialed: bool,
    ahead: Ahead,
    sent: u64,
    read: u64,
    /// When it last moved, or first had to, and when it asks next.
    last_us: i64,
    next_us: i64,
    told: bool,
    /// The last refusal of a datagram.
    refusal: Option<String>,
    /// Octets in each datagram.
    size: usize,
}

/// One way of the link: frames and when each arrives.
type Wire = VecDeque<(i64, Vec<u8>)>;

struct Run<'a> {
    plan: &'a Plan,
    seed: u64,
    hosts: [Box<ours::Host>; 2],
    /// Toward the first host, and toward the second.
    wires: [Wire; 2],
    flows: Vec<Flow>,
    out: Outcome,
    buffer: Vec<u8>,
    stranger: u64,
    /// What each host sent the other over IPv4 without DF, TCP and then UDP:
    /// how many datagrams, and when the last went. An Identification is one
    /// source's, destination's and protocol's (RFC 791 3.2, RFC 6864 4.3).
    without_df: [[(u64, i64); 2]; 2],
}

impl Run<'_> {
    /// Puts what host `from` sent on the link. What does not fit the path
    /// goes as a router does it: cut up without DF, else refused with a
    /// Packet Too Big.
    fn carry(&mut self, now: i64, from: usize, sent: Vec<Vec<u8>>) {
        let (to, back) = (1 - from, from);
        let at = now + self.plan.delay_us;
        for frame in sent {
            self.out.frames += 1;
            let packet = frames::ip_of(&frame);
            if frame.len() >= 34
                && frame[12..14] == [8, 0]
                && packet[6] & 0x40 == 0
                && IpAddr::from([packet[16], packet[17], packet[18], packet[19]])
                    == [subject_ip(false), peer_ip(false)][to]
                && let Some(which) = [6, 17].iter().position(|p| *p == packet[9])
            {
                let sent = &mut self.without_df[from][which];
                *sent = (sent.0 + 1, now);
            }
            if frame.len() < 34
                || packet.len() <= self.plan.path
                || frame[12] == 0x08 && frame[13] == 6
            {
                self.wires[to].push_back((at, frame));
                continue;
            }
            let v4 = packet[0] >> 4 == 4;
            let df = !v4 || packet[6] & 0x40 != 0;
            let (mut dst, mut src) = ([0; 6], [0; 6]);
            dst.copy_from_slice(&frame[..6]);
            src.copy_from_slice(&frame[6..12]);
            if df {
                let Some(view) = frames::view(packet) else {
                    continue;
                };
                let kind = if v4 { (3, 4) } else { (2, 0) };
                let error = frames::icmp_error(
                    router_ip(!v4),
                    view.src,
                    kind,
                    self.plan.path as u32,
                    packet,
                );
                self.wires[back].push_back((at, frames::ethernet(dst, src, &error)));
            } else {
                for piece in frames::refragment_v4(packet, self.plan.path) {
                    self.wires[to].push_back((at, frames::ethernet(src, dst, &piece)));
                }
            }
        }
    }

    /// The stranger's next frame.
    #[allow(clippy::too_many_lines, reason = "a frame of each kind of flood")]
    fn stranger(&mut self, now: i64) {
        let v6 = self.plan.v6;
        self.stranger += 1;
        let n = self.stranger;
        let low = (n.wrapping_mul(0x9e37_79b9) >> 8) as u32;
        let from = if v6 {
            IpAddr::from([0xfd00, 0, 0, 0, 0xbad, 0, (low >> 16) as u16, low as u16])
        } else if n.is_multiple_of(2) {
            // On the link, where nobody answers, and off it.
            IpAddr::from([10, 0, 0, 3 + (n / 2 % 250) as u8])
        } else {
            IpAddr::from([
                172,
                16 + (low >> 16 & 15) as u8,
                (low >> 8) as u8,
                low as u8,
            ])
        };
        let to = subject_ip(v6);
        let port = 1024 + (low % 60_000) as u16;
        let segment = |dport: u16, flags: u8| {
            let seg = Seg {
                sport: port,
                dport,
                seq: low,
                ack: if flags & wire::flag::ACK == 0 {
                    0
                } else {
                    low ^ 0x5555
                },
                flags,
                window: 1024,
                ..Seg::default()
            };
            frames::ip_packet(from, to, 6, &frames::tcp(from, to, &seg), Ip4::default())
        };
        let packet = match self.plan.flood {
            Flood::Nothing => return,
            Flood::Syns => segment(PORT, wire::flag::SYN),
            Flood::Closed if n.is_multiple_of(3) => segment(9, wire::flag::ACK),
            Flood::Closed => segment(9, wire::flag::SYN),
            Flood::Datagrams => {
                let d = frames::udp((from, port), (to, 9), &[7; 32], Checksum::Right);
                frames::ip_packet(from, to, 17, &d, Ip4::default())
            }
            Flood::Fragments => {
                let d = frames::udp((from, port), (to, 9), &[7; 1024], Checksum::Right);
                let pieces = frames::cut(&d, 512);
                let mut all = frames::fragments(from, to, 17, low, &pieces);
                all.swap_remove(0)
            }
            Flood::Pings => {
                let kind = if v6 { (128, 0) } else { (8, 0) };
                frames::icmp_error(from, to, kind, low, &[7; 32])
            }
            Flood::TooBigs => {
                let quoted = frames::ip_packet(
                    to,
                    peer_ip(v6),
                    6,
                    &frames::tcp(
                        to,
                        peer_ip(v6),
                        &Seg {
                            sport: port,
                            dport: PORT,
                            seq: low,
                            payload: vec![0; 1200],
                            ..Seg::default()
                        },
                    ),
                    Ip4::default(),
                );
                let kind = if v6 { (2, 0) } else { (3, 4) };
                frames::icmp_error(from, to, kind, if v6 { 1280 } else { 68 }, &quoted)
            }
            Flood::Neighbors => {
                let frame = neighbor(from, to, n);
                self.wires[0].push_back((now + self.plan.delay_us, frame));
                self.out.frames += 1;
                return;
            }
        };
        let frame = frames::ethernet([2, 0, 0, 0, 0, 99], SUBJECT_MAC, &packet);
        self.wires[0].push_back((now + self.plan.delay_us, frame));
        self.out.frames += 1;
    }

    /// Every flow's applications, after a poll.
    #[allow(clippy::too_many_lines, reason = "a program of each kind of flow")]
    fn applications(&mut self, now: i64) {
        for i in 0..self.flows.len() {
            if !self.flows[i].dialed {
                self.dial(i, now);
            }
            let before = self.flows[i].read;
            match self.flows[i].kind {
                Kind::Bulk { from_first } => {
                    let from = usize::from(!from_first);
                    self.write(i, from, u64::MAX);
                    self.read(i, 1 - from);
                }
                Kind::Echo => {
                    // The second host asks, the first answers.
                    let flow = &self.flows[i];
                    if flow.sent == flow.read && now >= flow.next_us {
                        let next = flow.sent + 1;
                        self.write(i, 1, next);
                    }
                    let [first, second] = self.flows[i].at;
                    let mut octet = [0; 1];
                    while let Received::Data(1) = self.hosts[0].tcp_recv(first, &mut octet) {
                        self.hosts[0].tcp_send(first, &octet);
                    }
                    let _ = second;
                    self.read(i, 1);
                }
                Kind::Datagrams { every_us, .. } => {
                    let to = SocketAddr::new(peer_ip(self.plan.v6), PORT + 2 * i as u16);
                    let flow = &mut self.flows[i];
                    while now >= flow.next_us {
                        flow.next_us += every_us;
                        let data = flow.ahead.octets(i as u64, 0, flow.size).to_vec();
                        match self.hosts[0].udp_send(flow.at[0], &data, to) {
                            Ok(()) => flow.sent += 1,
                            // Longer than this device takes whole.
                            Err(e) if e == "TooLarge" => flow.size /= 2,
                            Err(e) => flow.refusal = Some(e),
                        }
                    }
                    // A datagram longer than the path takes does not go: the
                    // program is told what does, and sends that.
                    let ip = if self.plan.v6 { 40 } else { 20 };
                    while let Some(mtu) = self.hosts[0].udp_path_mtu(flow.at[0], ip) {
                        flow.size = flow.size.min(mtu.saturating_sub(ip + 8)).max(1);
                    }
                    while let Some((data, _)) = self.hosts[1].udp_recv(flow.at[1]) {
                        if mismatch(i as u64, 0, &data).is_some() {
                            self.out.broken.push(format!(
                                "long-octets: flow {i}, datagram {} is not the one sent",
                                flow.read
                            ));
                        }
                        flow.read += 1;
                    }
                }
            }
            let flow = &mut self.flows[i];
            if flow.read != before {
                flow.last_us = now;
                if flow.kind == Kind::Echo {
                    flow.next_us = now + 100_000;
                }
            } else if now - flow.last_us > SILENCE_US && !flow.told {
                flow.told = true;
                let states = match flow.kind {
                    Kind::Datagrams { .. } => format!(
                        "; {} sends of {} octets taken, the last refusal {:?}",
                        flow.sent, flow.size, flow.refusal
                    ),
                    _ => format!(
                        "; first host {:?} with {} octets queued, second {:?} with {}",
                        self.hosts[0].tcp_state(flow.at[0]),
                        self.hosts[0].tcp_send_queue(flow.at[0]),
                        self.hosts[1].tcp_state(flow.at[1]),
                        self.hosts[1].tcp_send_queue(flow.at[1]),
                    ),
                };
                // A host that sent every Identification there is and holds
                // the next datagram back until one is free again.
                let which = usize::from(matches!(flow.kind, Kind::Datagrams { .. }));
                let used_up = self
                    .without_df
                    .iter()
                    .map(|host| host[which])
                    .any(|(n, at)| n >= 65_536 && now - at > SILENCE_US / 2);
                // None of its datagrams ever came, and they are longer than
                // the path takes: the program, told so, would have sent
                // shorter ones.
                let headers = if self.plan.v6 { 48 } else { 28 };
                let over_path = matches!(flow.kind, Kind::Datagrams { .. })
                    && flow.read == 0
                    && flow.size + headers > self.plan.path;
                let rule = if over_path {
                    "long-silence-udp-over-path"
                } else if used_up {
                    "long-silence-identifications"
                } else {
                    "long-silence"
                };
                self.out.broken.push(format!(
                    "{rule}: flow {i} ({:?}) moved nothing from {:.3} s on ({} of its units moved before){states}",
                    flow.kind,
                    (flow.last_us - self.plan.start_us) as f64 / 1e6,
                    flow.read,
                ));
            }
        }
    }

    /// The second host connects. While its IPv6 address is under test it has
    /// no source for that and is asked again (RFC 4862 5.4; `connect` on
    /// Linux gives `EADDRNOTAVAIL`).
    fn dial(&mut self, i: usize, now: i64) {
        let port = PORT + 2 * i as u16;
        let to = SocketAddr::new(subject_ip(self.plan.v6), port);
        let asked = self.hosts[1].tcp_connect(self.flows[i].at[1], to, port + 1);
        let tested = !self.plan.v6 || now - self.plan.start_us >= TENTATIVE_US;
        self.flows[i].dialed = tested || asked != Err(NO_SOURCE.into());
        if let Err(e) = asked
            && self.flows[i].dialed
        {
            self.out
                .broken
                .push(format!("long-refused: flow {i} did not open: {e}"));
        }
    }

    fn write(&mut self, i: usize, host: usize, until: u64) {
        let flow = &mut self.flows[i];
        // Octets the stack took and dropped unsent (a listener's early
        // octets its connection's send buffer did not hold) the program
        // writes again, as the DST world's does (300003173702: 24800 of
        // them taken, the rest of the stream went on from past them).
        flow.sent = flow
            .sent
            .saturating_sub(self.hosts[host].tcp_abandoned(flow.at[host]));
        while flow.sent < until {
            let n = (until - flow.sent).min(16_384) as usize;
            let data = flow.ahead.octets(self.seed ^ i as u64, flow.sent, n);
            let taken = self.hosts[host].tcp_send(flow.at[host], data);
            if taken == 0 {
                return;
            }
            flow.sent += taken as u64;
        }
    }

    fn read(&mut self, i: usize, host: usize) {
        let flow = &mut self.flows[i];
        while let Received::Data(n) = self.hosts[host].tcp_recv(flow.at[host], &mut self.buffer) {
            if let Some(at) = mismatch(self.seed ^ i as u64, flow.read, &self.buffer[..n]) {
                let at = flow.read + at as u64;
                self.out.broken.push(format!(
                    "long-octets: flow {i}, octet {at} is not the stream's"
                ));
            }
            flow.read += n as u64;
        }
    }
}

/// An ARP request or a Neighbor Solicitation of `from` for `to`.
fn neighbor(from: IpAddr, to: IpAddr, n: u64) -> Vec<u8> {
    let mac = [2, 0xba, 0xd0, (n >> 16) as u8, (n >> 8) as u8, n as u8];
    match (from, to) {
        (IpAddr::V4(from), IpAddr::V4(to)) => {
            let mut f = vec![0xff; 6];
            f.extend_from_slice(&mac);
            f.extend_from_slice(&[8, 6, 0, 1, 8, 0, 6, 4, 0, 1]);
            f.extend_from_slice(&mac);
            f.extend_from_slice(&from.octets());
            f.extend_from_slice(&[0; 6]);
            f.extend_from_slice(&to.octets());
            f.resize(60, 0);
            f
        }
        (_, IpAddr::V6(to_ip)) => {
            let mut body = to_ip.octets().to_vec();
            body.extend_from_slice(&[1, 1]);
            body.extend_from_slice(&mac);
            let mut packet = frames::icmp_error(from, to, (135, 0), 0, &body);
            // Neighbor Discovery goes with a hop limit of 255 (RFC 4861
            // 7.1.1), which no checksum covers.
            packet[7] = 255;
            frames::ethernet(mac, SUBJECT_MAC, &packet)
        }
        _ => Vec::new(),
    }
}

fn host(config: HostConfig, plan: &Plan) -> Box<ours::Host> {
    let config = HostConfig {
        mtu: plan.mtu,
        tcp: plan.tcp,
        router4: Some(router_ip(false)),
        ..config
    };
    Box::new(ours::Host::new(&config, plan.start_us))
}

/// Runs `plan`.
///
/// # Panics
///
/// When a flow cannot be opened.
#[must_use]
#[allow(clippy::too_many_lines, reason = "the one event loop of a run")]
pub fn run(plan: &Plan, seed: u64) -> Outcome {
    let mut hosts = [
        host(subject_host(seed), plan),
        host(peer_host(seed ^ 0x55), plan),
    ];
    let start = plan.start_us;
    let flows = plan
        .flows
        .iter()
        .enumerate()
        .map(|(i, &kind)| {
            let port = PORT + 2 * i as u16;
            let at = if matches!(kind, Kind::Datagrams { .. }) {
                [hosts[0].udp_socket(port + 1), hosts[1].udp_socket(port)]
            } else {
                let at = [0, 1].map(|h: usize| hosts[h].tcp_socket(&plan.tcp));
                let listens = hosts[0].tcp_listen(at[0], port);
                listens.unwrap_or_else(|e| panic!("flow {i} does not listen: {e}"));
                at
            };
            // IPv6 addresses are tested first (RFC 4862 5.4).
            let asks_at = start + 3_000_000;
            Flow {
                kind,
                at,
                dialed: matches!(kind, Kind::Datagrams { .. }),
                ahead: Ahead::default(),
                sent: 0,
                read: 0,
                last_us: match kind {
                    Kind::Bulk { .. } => start,
                    Kind::Echo | Kind::Datagrams { .. } => asks_at,
                },
                next_us: asks_at,
                told: false,
                refusal: None,
                size: match kind {
                    Kind::Datagrams { size, .. } => size,
                    _ => 0,
                },
            }
        })
        .collect();
    let mut run = Run {
        plan,
        seed,
        hosts,
        wires: [Wire::new(), Wire::new()],
        flows,
        out: Outcome::default(),
        buffer: vec![0; 65_536],
        stranger: 0,
        without_df: [[(0, start); 2]; 2],
    };
    let end = start + plan.minutes * 60_000_000;
    let mut flood_at = start + 4_000_000;
    let mut now = start;
    while now < end && run.out.frames < FRAMES && run.out.broken.len() < 8 {
        if plan.flood != Flood::Nothing && now >= flood_at {
            run.stranger(now);
            flood_at = now + plan.flood_every_us;
        }
        for h in 0..2 {
            while run.wires[h].front().is_some_and(|(at, _)| *at <= now) {
                if let Some((_, frame)) = run.wires[h].pop_front() {
                    run.hosts[h].receive(frame);
                }
            }
            let mut sent = Vec::new();
            run.hosts[h].poll(now, &mut sent);
            run.carry(now, h, sent);
        }
        run.applications(now);
        for h in 0..2 {
            let mut sent = Vec::new();
            run.hosts[h].poll(now, &mut sent);
            run.carry(now, h, sent);
        }
        let mut next = [
            run.hosts[0].poll_at(now),
            run.hosts[1].poll_at(now),
            run.wires[0].front().map(|w| w.0),
            run.wires[1].front().map(|w| w.0),
            (plan.flood != Flood::Nothing).then_some(flood_at),
            Some(now + SILENCE_US / 5),
        ]
        .into_iter()
        .chain(run.flows.iter().map(|f| match f.kind {
            Kind::Bulk { .. } => None,
            _ => (f.next_us > now).then_some(f.next_us),
        }))
        .flatten()
        .min()
        .unwrap_or(end);
        if next <= now {
            next = now + 1;
        }
        now = next;
    }
    run.out.elapsed_us = now - start;
    run.out.moved = run.flows.iter().map(|f| f.read).collect();
    run.out
}

/// Runs `seeds` seeds from `seed` over `threads` threads: the report, and
/// whether no rule was broken.
#[must_use]
pub fn run_all(seed: u64, seeds: u64, threads: usize) -> (String, bool) {
    let started = Instant::now();
    let queue = Mutex::new(seed..seed + seeds);
    let done: Mutex<Vec<(u64, Plan, Outcome)>> = Mutex::default();
    std::thread::scope(|scope| {
        for _ in 0..threads.max(1) {
            scope.spawn(|| {
                loop {
                    let Some(seed) = queue.lock().ok().and_then(|mut q| q.next()) else {
                        return;
                    };
                    let plan = Plan::draw(seed);
                    let run = std::panic::AssertUnwindSafe(|| run(&plan, seed));
                    let out = std::panic::catch_unwind(run).unwrap_or_else(|_| Outcome {
                        broken: vec!["long-panic: the run panicked (its text is above)".into()],
                        ..Outcome::default()
                    });
                    if let Ok(mut done) = done.lock() {
                        done.push((seed, plan, out));
                    }
                }
            });
        }
    });
    let mut done = done.into_inner().unwrap_or_default();
    done.sort_unstable_by_key(|d| d.0);
    let mut text = String::new();
    for (seed, plan, out) in &done {
        let _ = writeln!(
            text,
            "long seed {seed}: {:.0} s, {} frames, moved {:?}, {} broken; {plan:?}",
            out.elapsed_us as f64 / 1e6,
            out.frames,
            out.moved,
            out.broken.len()
        );
        for b in &out.broken {
            let _ = writeln!(text, "  FINDING [ours wrong] {b}");
        }
    }
    let broken = done.iter().filter(|d| !d.2.broken.is_empty()).count();
    let _ = writeln!(
        text,
        "long: {} of {seeds} seeds run, {broken} with a rule broken, {:.0} simulated minutes, {} frames, {:.1} s",
        done.len(),
        done.iter()
            .map(|d| d.2.elapsed_us as f64 / 6e7)
            .sum::<f64>(),
        done.iter().map(|d| d.2.frames).sum::<u64>(),
        started.elapsed().as_secs_f64()
    );
    (text, broken == 0 && done.len() as u64 == seeds)
}

#[cfg(test)]
mod tests {
    use super::{Plan, run};

    /// 300003173702: the listener took octets before its handshake was
    /// done; its connection's send buffer held only part of them. The
    /// program must write the rest again, or its stream skips them.
    #[test]
    fn a_flow_out_of_identifications_is_told_so_beside_other_traffic() {
        // The host held TCP back while its UDP datagrams went on.
        let seed = 300_005_525_757;
        let out = run(&Plan::draw(seed), seed);
        let bare = |b: &&String| b.starts_with("long-silence:");
        assert_eq!(out.broken.iter().find(bare), None, "{:?}", out.broken);
    }

    #[test]
    fn a_program_dials_again_while_its_ipv6_address_is_under_test() {
        let seed = 300_000_000_002;
        let mut plan = Plan::draw(seed);
        assert!(plan.v6);
        plan.minutes = 1;
        let out = run(&plan, seed);
        assert_eq!(out.broken, Vec::<String>::new());
        assert!(out.moved.iter().all(|n| *n > 0), "{:?}", out.moved);
    }

    #[test]
    fn an_echo_is_silent_from_its_first_octet_on() {
        // It asks 3 s after the start, once IPv6 addresses are tested.
        // Nothing is carried on a path of 40 octets, so it stays silent.
        let mut plan = Plan::draw(300_000_000_000);
        (plan.v6, plan.path, plan.minutes) = (false, 40, 1);
        plan.flows.truncate(1);
        let out = run(&plan, 1);
        let [silence] = &out.broken[..] else {
            panic!("{:?}", out.broken);
        };
        assert!(
            silence.contains("moved nothing from 3.000 s on"),
            "{silence}"
        );
    }

    #[test]
    fn octets_a_listener_dropped_unsent_are_written_again() {
        let seed = 300_003_173_702;
        let out = run(&Plan::draw(seed), seed);
        assert_eq!(out.broken, Vec::<String>::new());
        // The bulk flow moved its stream past the octets dropped unsent.
        assert!(out.moved[1] > 1_000_000, "{:?}", out.moved);
    }
}
