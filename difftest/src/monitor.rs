//! The rules on every frame.
//!
//! Rules checked on every frame a run put on the link, for whichever stack
//! sent it, each by the RFC text that requires it. The monitor reads the
//! run's log after the run: frames as each side sent them, and as the link
//! delivered them to the other side.

use std::collections::{HashMap, HashSet};
use std::net::IpAddr;

use crate::link::Direction;
use crate::wire::{self, Packet, Tcp, Transport, flag};

/// A frame sent or delivered.
#[derive(Debug, Clone)]
pub struct Event {
    /// When, in microseconds from the start.
    pub time_us: i64,
    /// Which way: `Out` from the stack under test.
    pub direction: Direction,
    /// Sent (`true`) or delivered (`false`).
    pub sent: bool,
    /// The frame.
    pub frame: Vec<u8>,
    /// Sent frames: whether the link dropped it.
    pub dropped: bool,
}

/// A rule a frame broke.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    /// The rule's short name.
    pub rule: &'static str,
    /// Who sent the frame: `Out` is the stack under test.
    pub sender: Direction,
    /// When.
    pub time_us: i64,
    /// What happened.
    pub detail: String,
}

impl Violation {
    /// Whether the rule is an RFC requirement (else a divergence worth a
    /// look, as a FIN held back for a retransmission timeout).
    #[must_use]
    pub fn must(&self) -> bool {
        !matches!(self.rule, "fin-ack-delay" | "slow")
    }
}

const fn seq_lt(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) < 0
}

const fn seq_le(a: u32, b: u32) -> bool {
    a == b || seq_lt(a, b)
}

type Key = (IpAddr, u16, IpAddr, u16);

/// One side of a connection, as the wire shows it.
#[derive(Default)]
struct Side {
    syn: Option<wire::TcpOptions>,
    isn: Option<u32>,
    snd_max: Option<u32>,
    fin: Option<u32>,
    last_ack: Option<u32>,
    last_tsval: Option<u32>,
    reset: bool,
    /// What this side was delivered from its peer.
    heard_tsvals: HashSet<u32>,
    heard_right_edge: Option<u32>,
    heard_end: Option<u32>,
    heard_una: Option<u32>,
    /// Data delivered out of order: (start, end).
    ooo: Vec<(u32, u32)>,
    /// Which stack this side is.
    who: Option<Direction>,
    /// In-order data delivered, waiting for this side's ACK: (time, end).
    owed_acks: Vec<(i64, u32, bool)>,
    /// The sequence number of a FIN delivered, not yet in order.
    heard_fin: Option<u32>,
    /// The right edge this side last offered its peer.
    own_right_edge: Option<u32>,
    /// Sends of each starting sequence number: times.
    sends: HashMap<u32, Vec<i64>>,
}

/// The rules' state over a run.
#[derive(Default)]
pub struct Monitor {
    sides: HashMap<Key, Side>,
    /// The link address each side sends from: the stack under test's
    /// (`Out`) and the peer's (`In`), from the first frame each sent.
    macs: [Option<[u8; 6]>; 2],
    /// What broke, in order.
    pub violations: Vec<Violation>,
}

const fn side_index(d: Direction) -> usize {
    match d {
        Direction::Out => 0,
        Direction::In => 1,
    }
}

const fn other(d: Direction) -> Direction {
    match d {
        Direction::Out => Direction::In,
        Direction::In => Direction::Out,
    }
}

const fn key_of(ip: &wire::Ip, t: &Tcp) -> Key {
    (ip.src, t.sport, ip.dst, t.dport)
}

/// Data (and a FIN) delivered to `side`: what of it is in order now, and
/// so owed an acknowledgment. Octets past the right edge `side` itself
/// last offered (a zero-window probe) are not taken, and are owed nothing.
fn take(side: &mut Side, now: i64, start: u32, mut data_end: u32, mut fin: bool) {
    if let Some(edge) = side.own_right_edge
        && seq_lt(edge, data_end)
    {
        data_end = edge;
        fin = false;
    }
    if seq_lt(start, data_end) {
        side.ooo.push((start, data_end));
    }
    if fin {
        side.heard_fin = Some(data_end);
    }
    let before = side.heard_end;
    let mut grew = true;
    while grew {
        grew = false;
        let Some(h) = side.heard_end else { return };
        let mut i = 0;
        while i < side.ooo.len() {
            let (s, e) = side.ooo[i];
            if seq_le(s, h) {
                if seq_lt(h, e) {
                    side.heard_end = Some(e);
                    grew = true;
                }
                side.ooo.swap_remove(i);
            } else {
                i += 1;
            }
        }
    }
    if side.heard_end != before
        && let Some(h) = side.heard_end
    {
        side.owed_acks.push((now, h, false));
    }
    if let (Some(f), Some(h)) = (side.heard_fin, side.heard_end)
        && f == h
    {
        side.heard_end = Some(h.wrapping_add(1));
        side.heard_fin = None;
        side.owed_acks.push((now, h.wrapping_add(1), true));
    }
}

const fn reverse(k: &Key) -> Key {
    (k.2, k.3, k.0, k.1)
}

fn scaled(both: bool, shift: Option<u8>, window: u16) -> u32 {
    if both {
        u32::from(window) << shift.unwrap_or(0).min(14)
    } else {
        u32::from(window)
    }
}

impl Monitor {
    fn flag(&mut self, rule: &'static str, sender: Direction, time_us: i64, detail: String) {
        if self
            .violations
            .iter()
            .filter(|v| v.rule == rule && v.sender == sender)
            .count()
            < 3
        {
            self.violations.push(Violation {
                rule,
                sender,
                time_us,
                detail,
            });
        }
    }

    /// Checks a run's log.
    pub fn check(&mut self, events: &[Event]) {
        for event in events {
            let Some(frame) = wire::parse(&event.frame) else {
                continue;
            };
            if event.sent {
                self.link_address(event, &frame);
                self.sent(event, &frame);
            } else if self.astray(event.direction, &frame) {
                // The receiver's link takes only frames to its own address
                // (IEEE 802.3 clause 4.2.4.1.2): this one never reached it.
            } else if let Packet::Ip(ip) = &frame.packet
                && let Transport::Tcp(t) = &ip.transport
            {
                self.delivered(event.time_us, ip, t);
            }
        }
        self.owed_at_end(events.last().map_or(0, |e| e.time_us));
    }

    /// A unicast frame going the way `toward` names (`In` to the stack
    /// under test) whose receiver's link address is known, to some other
    /// address.
    fn astray(&self, toward: Direction, frame: &wire::Frame) -> bool {
        let receiver = self.macs[side_index(other(toward))];
        frame.dst[0] & 1 == 0 && receiver.is_some_and(|mac| mac != frame.dst)
    }

    /// Learns the sender's link address; flags a unicast frame sent to an
    /// address that is not the receiver's. A host resolves a neighbour's
    /// link address before it sends to it, and queues the packet while it
    /// waits (RFC 4861 section 7.2.2, RFC 826).
    fn link_address(&mut self, event: &Event, frame: &wire::Frame) {
        let who = event.direction;
        if self.macs[side_index(who)].is_none() && frame.src[0] & 1 == 0 {
            self.macs[side_index(who)] = Some(frame.src);
        }
        if self.astray(who, frame) {
            let to = frame.dst.map(|b| format!("{b:02x}")).join(":");
            self.flag(
                "link-address",
                who,
                event.time_us,
                format!(
                    "frame to link address {to}, not the receiver's: never delivered (RFC 4861 7.2.2, RFC 826: resolve the neighbour's address first) ({})",
                    wire::summary(frame)
                ),
            );
        }
    }

    fn sent(&mut self, event: &Event, frame: &wire::Frame) {
        let who = event.direction;
        let now = event.time_us;
        let Packet::Ip(ip) = &frame.packet else {
            return;
        };
        if !ip.header_ok {
            self.flag(
                "ip-header",
                who,
                now,
                "IPv4 header checksum or length wrong (RFC 791 3.1)".into(),
            );
        }
        if ip.ttl == 0 {
            self.flag(
                "ttl-zero",
                who,
                now,
                "sent with TTL/hop limit 0 (RFC 1122 3.2.1.7)".into(),
            );
        }
        match &ip.transport {
            Transport::Tcp(t) => self.sent_tcp(now, who, ip, t),
            Transport::Udp {
                checksum_ok: false, ..
            }
            | Transport::Icmp {
                checksum_ok: false, ..
            } => {
                self.flag("checksum", who, now, wire::summary(frame));
            }
            _ => {}
        }
    }

    fn sent_tcp(&mut self, now: i64, who: Direction, ip: &wire::Ip, t: &Tcp) {
        if !t.checksum_ok {
            self.flag(
                "checksum",
                who,
                now,
                format!("TCP checksum wrong, seq {}", t.seq),
            );
        }
        let key = key_of(ip, t);
        if t.has(flag::SYN) {
            self.sent_syn(key, t);
            return;
        }
        if t.options.mss.is_some() || t.options.wscale.is_some() || t.options.sack_permitted {
            self.flag(
                "syn-only-option",
                who,
                now,
                format!(
                    "MSS, window scale or SACK-permitted on a non-SYN segment seq {}",
                    t.seq
                ),
            );
        }
        let peer_syn = self.sides.get(&reverse(&key)).and_then(|s| s.syn.clone());
        let own_syn = self.sides.get(&key).and_then(|s| s.syn.clone());
        self.options_rules(now, who, t, own_syn.as_ref(), peer_syn.as_ref());
        self.mss_rule(now, who, ip, t, peer_syn.as_ref());
        self.window_rule(now, who, key, t);
        self.ack_rules(now, who, key, t);
        if t.has(flag::ACK) && !t.has(flag::RST) {
            let both = own_syn.as_ref().is_some_and(|o| o.wscale.is_some())
                && peer_syn.as_ref().is_some_and(|o| o.wscale.is_some());
            let shift = own_syn.as_ref().and_then(|o| o.wscale);
            let edge = t.ack.wrapping_add(scaled(both, shift, t.window));
            let side = self.sides.entry(key).or_default();
            if side.own_right_edge.is_none_or(|e| seq_lt(e, edge)) {
                side.own_right_edge = Some(edge);
            }
        }
        self.track_send(now, who, key, t);
    }

    fn sent_syn(&mut self, key: Key, t: &Tcp) {
        let side = self.sides.entry(key).or_default();
        if side.isn != Some(t.seq) {
            *side = Side::default();
        }
        side.syn = Some(t.options.clone());
        side.isn = Some(t.seq);
        side.snd_max = Some(t.seq.wrapping_add(1));
        if let Some((val, _)) = t.options.timestamps {
            side.last_tsval = Some(val);
        }
    }

    fn options_rules(
        &mut self,
        now: i64,
        who: Direction,
        t: &Tcp,
        own: Option<&wire::TcpOptions>,
        peer: Option<&wire::TcpOptions>,
    ) {
        let (Some(own), Some(peer)) = (own, peer) else {
            return;
        };
        let negotiated = own.timestamps.is_some() && peer.timestamps.is_some();
        match (negotiated, t.options.timestamps.is_some(), t.has(flag::RST)) {
            (true, false, false) => self.flag(
                "ts-missing",
                who,
                now,
                format!(
                    "timestamps negotiated but none on seq {} (RFC 7323 3.2 MUST)",
                    t.seq
                ),
            ),
            (false, true, _) if peer.timestamps.is_none() => self.flag(
                "ts-not-negotiated",
                who,
                now,
                format!(
                    "TSopt sent after the peer's SYN had none, seq {} (RFC 7323 3.2)",
                    t.seq
                ),
            ),
            _ => {}
        }
        if !t.options.sack.is_empty() && !peer.sack_permitted {
            self.flag(
                "sack-not-permitted",
                who,
                now,
                "SACK blocks sent though the peer's SYN had no SACK-permitted (RFC 2018 section 3)"
                    .into(),
            );
        }
    }

    fn mss_rule(
        &mut self,
        now: i64,
        who: Direction,
        ip: &wire::Ip,
        t: &Tcp,
        peer: Option<&wire::TcpOptions>,
    ) {
        if t.payload.is_empty() {
            return;
        }
        let default = if ip.src.is_ipv4() { 536 } else { 1220 };
        let send_mss = peer.and_then(|o| o.mss).map_or(default, usize::from);
        if t.payload.len() + t.options_len > send_mss {
            self.flag(
                "mss",
                who,
                now,
                format!(
                    "segment of {} data + {} option octets over the peer's MSS {send_mss} (RFC 9293 3.7.1)",
                    t.payload.len(),
                    t.options_len
                ),
            );
        }
    }

    fn window_rule(&mut self, now: i64, who: Direction, key: Key, t: &Tcp) {
        let Some(side) = self.sides.get(&key) else {
            return;
        };
        let Some(edge) = side.heard_right_edge else {
            return;
        };
        let end = t.seq.wrapping_add(t.payload.len() as u32);
        // One octet past the window is a zero-window probe (RFC 9293 3.8.6.1).
        if !t.payload.is_empty() && seq_lt(edge.wrapping_add(1), end) {
            let detail = format!(
                "data {}..{} past the peer's right edge {} (RFC 9293 3.8.6: send within the window)",
                t.seq, end, edge
            );
            self.flag("window", who, now, detail);
        }
    }

    /// Data (or a FIN) this side was owed an acknowledgment for, that
    /// `ack` acknowledges only now: late after 0.5 s.
    fn late_acks(&mut self, now: i64, who: Direction, key: Key, ack: u32) {
        let side = self.sides.entry(key).or_default();
        let late: Vec<(i64, u32, bool)> = side
            .owed_acks
            .iter()
            .filter(|(at, end, _)| seq_le(*end, ack) && now - at > 500_000)
            .copied()
            .collect();
        side.owed_acks.retain(|(_, end, _)| seq_lt(ack, *end));
        for (at, end, fin) in late {
            let ms = (now - at) / 1000;
            if fin {
                let detail = format!(
                    "a FIN delivered (in order from {at} us) acknowledged only after {ms} ms, at {end}"
                );
                self.flag("fin-ack-delay", who, now, detail);
            } else {
                let detail = format!(
                    "data up to {end} in order from {at} us acknowledged only after {ms} ms (RFC 9293 3.8.6.3: less than 0.5 s, MUST-40)"
                );
                self.flag("ack-delay", who, now, detail);
            }
        }
    }

    fn ack_rules(&mut self, now: i64, who: Direction, key: Key, t: &Tcp) {
        if !t.has(flag::ACK) || t.has(flag::RST) {
            return;
        }
        let side = self.sides.entry(key).or_default();
        let back = side.last_ack.is_some_and(|last| seq_lt(t.ack, last));
        let beyond = side.heard_end.is_some_and(|end| seq_lt(end, t.ack));
        let last = side.last_ack;
        let heard = side.heard_end;
        side.last_ack = Some(
            side.last_ack
                .map_or(t.ack, |l| if seq_lt(l, t.ack) { t.ack } else { l }),
        );
        let echo_bad = match t.options.timestamps {
            Some((_, ecr)) => !side.heard_tsvals.is_empty() && !side.heard_tsvals.contains(&ecr),
            None => false,
        };
        let tsval_back = match (t.options.timestamps, side.last_tsval) {
            (Some((val, _)), Some(last)) => seq_lt(val, last),
            _ => false,
        };
        if let Some((val, _)) = t.options.timestamps {
            side.last_tsval = Some(val);
        }
        side.who = Some(who);
        self.late_acks(now, who, key, t.ack);
        if back {
            self.flag(
                "ack-backward",
                who,
                now,
                format!("ACK {} below an earlier ACK {:?}", t.ack, last),
            );
        }
        if beyond {
            self.flag("ack-unsent", who, now, format!("ACK {} beyond every octet delivered ({heard:?}): acknowledges data never received", t.ack));
        }
        if echo_bad {
            self.flag(
                "tsecr",
                who,
                now,
                format!(
                    "TSecr {:?} is no TSval the peer sent (RFC 7323 4.3)",
                    t.options.timestamps
                ),
            );
        }
        if tsval_back {
            self.flag(
                "tsval-backward",
                who,
                now,
                "TSval went backward (RFC 7323 5.4)".into(),
            );
        }
    }

    fn track_send(&mut self, now: i64, who: Direction, key: Key, t: &Tcp) {
        let side = self.sides.entry(key).or_default();
        if t.has(flag::RST) {
            side.reset = true;
            return;
        }
        let end = t.seq.wrapping_add(t.len());
        if let Some(max) = side.snd_max
            && seq_lt(max, t.seq)
        {
            let detail = format!(
                "segment at {} though nothing past {max} was ever sent: {} octets counted as sent never left (RFC 9293 3.3.1: SND.NXT moves by sending)",
                t.seq,
                t.seq.wrapping_sub(max)
            );
            self.flag("seq-skipped", who, now, detail);
            let side = self.sides.entry(key).or_default();
            side.snd_max = Some(t.seq);
        }
        let side = self.sides.entry(key).or_default();
        if let Some(fin) = side.fin
            && seq_lt(fin.wrapping_add(1), end)
        {
            self.flag(
                "after-fin",
                who,
                now,
                format!("sequence {end} past the FIN at {fin}"),
            );
            return;
        }
        let side = self.sides.entry(key).or_default();
        if t.has(flag::FIN) {
            side.fin = Some(end.wrapping_sub(1));
        }
        // A keep-alive (one octet below SND.NXT, RFC 9293 3.8.4) repeats by
        // its own interval, not by retransmission backoff.
        let keep_alive = t.payload.len() <= 1 && side.snd_max == Some(end);
        if !t.is_empty() && !keep_alive {
            side.sends.entry(t.seq).or_default().push(now);
            if side.snd_max.is_none_or(|m| seq_lt(m, end)) {
                side.snd_max = Some(end);
            }
        }
    }

    fn delivered(&mut self, now: i64, ip: &wire::Ip, t: &Tcp) {
        // The receiver's view: the key of the receiver's own sends.
        let key = reverse(&key_of(ip, t));
        let sender_syn = self.sides.get(&key_of(ip, t)).and_then(|s| s.syn.clone());
        let side = self.sides.entry(key).or_default();
        if let Some((val, _)) = t.options.timestamps {
            side.heard_tsvals.insert(val);
        }
        if t.has(flag::SYN) {
            side.heard_end = Some(t.seq.wrapping_add(t.len()));
            side.ooo.clear();
            side.heard_fin = None;
        } else if !t.is_empty() && side.heard_end.is_some() {
            let data_end = t.seq.wrapping_add(t.payload.len() as u32);
            take(side, now, t.seq, data_end, t.has(flag::FIN));
        }
        if t.has(flag::ACK) && !t.has(flag::SYN) {
            let both = side.syn.as_ref().is_some_and(|o| o.wscale.is_some())
                && sender_syn.as_ref().is_some_and(|o| o.wscale.is_some());
            let shift = sender_syn.as_ref().and_then(|o| o.wscale);
            let edge = t.ack.wrapping_add(scaled(both, shift, t.window));
            if side.heard_right_edge.is_none_or(|e| seq_lt(e, edge)) {
                side.heard_right_edge = Some(edge);
            }
            if side.heard_una.is_none_or(|u| seq_lt(u, t.ack)) {
                side.heard_una = Some(t.ack);
            }
        }
        if t.has(flag::RST) {
            side.reset = true;
            side.owed_acks.clear();
        }
    }

    fn owed_at_end(&mut self, end_us: i64) {
        let mut late = Vec::new();
        for (key, side) in &self.sides {
            if side.reset || side.fin.is_some() {
                continue;
            }
            for (at, seq, fin) in &side.owed_acks {
                if end_us - at > 500_000 {
                    late.push((*key, side.who.unwrap_or(Direction::Out), *at, *seq, *fin));
                }
            }
        }
        for (key, who, at, seq, fin) in late {
            self.flag(
                if fin { "fin-ack-delay" } else { "ack-delay" },
                who,
                at,
                format!("{key:?}: in-order data up to {seq} never acknowledged within 0.5 s (RFC 9293 3.8.6.3, MUST-40)"),
            );
        }
    }

    /// Retransmissions of one sequence number whose gaps did not grow, for
    /// a sender: (sequence, the times sent).
    #[must_use]
    pub fn flat_backoff(&self, subject: IpAddr) -> Vec<(u32, Vec<i64>)> {
        let mut out = Vec::new();
        for ((src, ..), side) in &self.sides {
            if *src != subject {
                continue;
            }
            for (seq, times) in &side.sends {
                if times.len() >= 3 {
                    let gaps: Vec<i64> = times.windows(2).map(|w| w[1] - w[0]).collect();
                    if gaps.windows(2).any(|g| g[1] * 10 < g[0] * 15) {
                        out.push((*seq, times.clone()));
                    }
                }
            }
        }
        out
    }
}
