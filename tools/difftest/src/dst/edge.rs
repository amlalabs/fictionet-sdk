//! Round 11: the middlebox next to each stack.
//!
//! What no stack's API asks for, done to the frames a side sends before the
//! link logs them (so the monitor and the judge read the wire as the other
//! side sees it) and undone on the frames delivered to it: a tiny MSS
//! written into its SYNs, URG and the urgent pointer set on its data
//! segments, its sequence and timestamp spaces moved to wrap past 2^32, and
//! the drops and widened SACK blocks of a renege ([`super::plan::Extra`]).
//! Every rewrite keeps the checksum right by RFC 1624's incremental update,
//! so it works on the first fragment of a packet too.

use super::frames;
use super::plan::{
    Carried, Carry, Lose, LoseAfterOpen, Renege, Scenario, Shrink, ShrinkTo, TsJump, Urgent,
    UrgentPointer, WindowCap, Wrap,
};

/// Round 13: how many segments of a connection go as overlapping fragments.
///
/// Each goes so the first time it is sent. A receiver may drop each
/// whole, and its sender resends it after a timeout that Karn's algorithm
/// keeps backed off while every segment is resent (RFC 6298 5): more would
/// starve the connection (smoke seed 18998064: 117 octets a minute).
pub const OVERLAP_MAX: usize = 4;

/// Round 13: how long a [`Shrink`] lasts at most from its first cut (µs).
pub const SHRINK_US: i64 = 2_000_000;
use crate::link::Direction;
use crate::wire::flag;

/// What the middlebox did on one connection, for the judge.
#[derive(Debug, Clone, Default)]
pub struct EdgeLog {
    /// SYNs whose MSS option was rewritten.
    pub mss_written: u32,
    /// Data segments marked urgent, per sender (`[Out, In]`).
    pub urgent_marks: [u32; 2],
    /// The offsets added to each sender's sequence numbers and `TSval`s
    /// (`[Out, In]`), once learned from its first SYN and `TSopt`.
    pub shift: [(Option<u32>, Option<u32>); 2],
    /// The renege: the two segments dropped (start, end), and when a SACK
    /// block was first widened over the second.
    pub renege_dropped: Vec<(u32, u32)>,
    /// How many of the receiver's ACKs had a block widened.
    pub renege_widened: u32,
    /// When the first was.
    pub renege_first_at: Option<i64>,
    /// The SYN sent to the side in TIME-WAIT: (when, its sequence number,
    /// whether its `TSopt` was newer, the stack under test's state then).
    pub time_wait_syn: Option<(i64, u32, bool, crate::stack::TcpState)>,
    /// The SYNs sent to the listener from other ports: (when, source
    /// port, sequence number).
    pub flood: Vec<(i64, u16, u32)>,
    /// Round 12: segments delivered to the stack under test carried as
    /// the connection's [`Carried`] says, and the frames that took.
    pub carried: (u32, u32),
    /// Round 13: the peer's ACKs whose window field was cut.
    pub shrunk: u32,
    /// When each was cut: the world logs the frame as sent at that time,
    /// with the window the link wrote.
    pub shrunk_at: Vec<i64>,
    /// Round 13: the peer's segments whose `TSopt` the link took off.
    pub ts_stripped: u32,
    /// Round 13: the peer's segments with a `TSval` stepped forward.
    pub ts_jumped: u32,
    /// Round 13: the peer's RSTs lost.
    pub rsts_lost: u32,
    /// Round 13: segments delivered to the stack under test as IPv6
    /// fragments with an overlap: (when, first octet, end of the data).
    pub overlap6: Vec<(i64, u32, u32)>,
    /// Round 13: the same for IPv4 (the receiver may take or drop them).
    pub overlap4: Vec<(i64, u32, u32)>,
    /// Round 13: frames lost by the connection's [`Lose`].
    pub lost: u32,
    /// Segments lost by the connection's [`LoseAfterOpen`].
    pub lost_after_open: u32,
}

#[derive(Debug, Default)]
struct RenegeState {
    max_end: Option<u32>,
    count: u32,
    block: Option<(u32, u32)>,
    done: bool,
}

#[derive(Debug)]
struct ConnEdge {
    subject_port: u16,
    peer_port: u16,
    mss: Option<(Direction, u16)>,
    urgent: [Option<Urgent>; 2],
    wrap: [Option<Wrap>; 2],
    renege: Option<Renege>,
    sack_offered: [bool; 2],
    urgent_max_end: [Option<u32>; 2],
    urgent_count: [u32; 2],
    renege_state: RenegeState,
    carry: Option<Carried>,
    carry_seen: u32,
    shrink: Option<Shrink>,
    ts_jump: Option<TsJump>,
    rst_hold_us: Option<i64>,
    /// The window scale each side's SYN offered (`[Out, In]`).
    wscale: [Option<u8>; 2],
    /// The peer's ACKs after its SYN, and when the first was cut.
    peer_acks: u32,
    shrink_from: Option<i64>,
    /// The furthest octet the stack under test sent.
    subject_max: Option<u32>,
    /// When the peer first sent, and every `TSval` it sent stepped
    /// forward (it may resend a segment with an older one after the step).
    peer_first_at: Option<i64>,
    jumped: std::collections::BTreeSet<u32>,
    /// When the peer's first RST went.
    rst_first_at: Option<i64>,
    /// The sequence numbers already carried as overlapping fragments.
    overlapped: Vec<u32>,
    lose: Option<Lose>,
    lose_after_open: Option<LoseAfterOpen>,
    /// The data segments since the receiver's window opened, once it did;
    /// and whether it is shut.
    since_open: Option<u32>,
    shut: bool,
    window_cap: Option<WindowCap>,
    /// When the connection's first frame with data went (the handshake
    /// is never lost by its [`Lose`]).
    first_at: Option<i64>,
    log: EdgeLog,
}

/// The middlebox of one run.
#[derive(Debug)]
pub struct Edge {
    conns: Vec<ConnEdge>,
    /// The link MTU in IP octets; carried packets must fit within it.
    mtu: usize,
    /// The next IP identification of a fragmented segment.
    next_id: u32,
    /// Those given to IPv4 segments so far.
    own_ids: Vec<u32>,
    /// The network's own among them, not kept from a datagram.
    made_ids: Vec<u32>,
    /// The IPv4 numbers of segments cut up with an overlap, and when last:
    /// pieces of them may still wait at the host.
    left_ids: Vec<(u32, i64)>,
}

const fn index(d: Direction) -> usize {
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

const fn after(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) > 0
}

/// Writes `new` over `buf[at..]` and keeps the one's complement checksum
/// at `buf[check..check + 2]` right (RFC 1624 equation 3); 16-bit words
/// are counted from `base`.
pub fn patch(buf: &mut [u8], base: usize, check: usize, at: usize, new: &[u8]) {
    let mut acc = u32::from(!u16::from_be_bytes([buf[check], buf[check + 1]]));
    for (k, &b) in new.iter().enumerate() {
        let pos = at + k;
        let old = buf[pos];
        if old == b {
            continue;
        }
        let shift = if (pos - base).is_multiple_of(2) { 8 } else { 0 };
        acc += (!(u32::from(old) << shift)) & 0xffff;
        acc += u32::from(b) << shift;
        buf[pos] = b;
    }
    while acc > 0xffff {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    let c = !(acc as u16);
    buf[check..check + 2].copy_from_slice(&c.to_be_bytes());
}

/// The TCP header of an IP packet in `frame`: its offset, the payload
/// length, and whether it is a fragment that carries no TCP header.
pub(crate) fn tcp_at(frame: &[u8]) -> Option<(usize, usize)> {
    let p = frames::ip_of(frame);
    let v = frames::view(p)?;
    let field = |at: usize| Some(u16::from_be_bytes([*p.get(at)?, *p.get(at + 1)?]));
    let (ip_len, protocol, header, offset) = if v.src.is_ipv4() {
        (field(2)?, v.protocol, v.header, field(6)? & 0x1fff)
    } else if v.fragment {
        (40 + field(4)?, *p.get(40)?, v.header + 8, field(42)? >> 3)
    } else {
        (40 + field(4)?, v.protocol, v.header, 0)
    };
    if protocol != 6 || offset != 0 {
        return None;
    }
    let ip_len = usize::from(ip_len);
    let t = frames::ETH + header;
    if frame.len() < t + 20 {
        return None;
    }
    let doff = usize::from(frame[t + 12] >> 4) * 4;
    let more = v.fragment;
    let payload = if more {
        // A first fragment: the payload length is not all here; only
        // whether there is any matters.
        1
    } else {
        (frames::ETH + ip_len).saturating_sub(t + doff)
    };
    Some((t, payload))
}

/// The options of the TCP header at `t`: (kind, offset of the option).
pub(crate) fn options(frame: &[u8], t: usize) -> Vec<(u8, usize)> {
    let doff = usize::from(frame[t + 12] >> 4) * 4;
    let end = (t + doff).min(frame.len());
    let mut out = Vec::new();
    let mut i = t + 20;
    while i < end {
        match frame[i] {
            0 => break,
            1 => i += 1,
            kind => {
                let Some(&len) = frame.get(i + 1) else { break };
                let len = usize::from(len);
                if len < 2 || i + len > end {
                    break;
                }
                out.push((kind, i));
                i += len;
            }
        }
    }
    out
}

const fn get32(frame: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([frame[at], frame[at + 1], frame[at + 2], frame[at + 3]])
}

fn add32(frame: &mut [u8], t: usize, at: usize, by: u32) {
    let v = get32(frame, at).wrapping_add(by);
    patch(frame, t, t + 16, at, &v.to_be_bytes());
}

impl ConnEdge {
    /// Whether this frame is the one `lose` takes.
    fn loses_after_open(
        &mut self,
        lose: LoseAfterOpen,
        d: Direction,
        frame: &[u8],
        t: usize,
        payload: usize,
    ) -> bool {
        let flags = frame[t + 13];
        if flags & (flag::SYN | flag::RST) != 0 {
            return false;
        }
        if d != lose.way {
            let shut = frame[t + 14] == 0 && frame[t + 15] == 0;
            if self.shut && !shut && self.since_open.is_none() {
                self.since_open = Some(0);
            }
            self.shut = shut;
            return false;
        }
        match &mut self.since_open {
            Some(n) if payload > 0 => {
                *n = n.saturating_add(1);
                *n == u32::from(lose.nth)
            }
            _ => false,
        }
    }

    /// Round 13's rewrites of a frame going `d` (TCP header at `t`, with
    /// data when `payload` > 0); gives whether the middlebox drops it.
    #[allow(clippy::too_many_lines, reason = "each round 13 rewrite in its order")]
    fn round13_out(
        &mut self,
        d: Direction,
        now: i64,
        frame: &mut [u8],
        t: usize,
        payload: usize,
        opts: &[(u8, usize)],
    ) -> bool {
        let flags = frame[t + 13];
        let syn = flags & flag::SYN != 0;
        let seq = get32(frame, t + 4);
        if payload > 0 && !syn {
            self.first_at.get_or_insert(now);
        }
        if let (Some(lose), Some(first)) = (self.lose, self.first_at)
            && lose.loses(d, now - first)
        {
            self.log.lost += 1;
            return true;
        }
        if let Some(lose) = self.lose_after_open
            && self.loses_after_open(lose, d, frame, t, payload)
        {
            self.log.lost_after_open += 1;
            return true;
        }
        if d == Direction::Out {
            let fin = u32::from(flags & flag::FIN != 0);
            let end = seq
                .wrapping_add(payload as u32)
                .wrapping_add(u32::from(syn))
                .wrapping_add(fin);
            if flags & flag::RST == 0 && self.subject_max.is_none_or(|m| after(end, m)) {
                self.subject_max = Some(end);
            }
            return false;
        }
        self.peer_first_at.get_or_insert(now);
        // A peer that lost the connection: its RSTs lost for a while.
        if flags & flag::RST != 0
            && let Some(hold) = self.rst_hold_us
        {
            let first = *self.rst_first_at.get_or_insert(now);
            if now < first + hold {
                self.log.rsts_lost += 1;
                return true;
            }
        }
        // The peer's clock steps forward.
        if let Some(jump) = self.ts_jump
            && self.peer_first_at.is_some_and(|f| now >= f + jump.after_us)
            && let Some((_, at)) = opts
                .iter()
                .find(|(kind, at)| *kind == 8 && frame[at + 1] == 10)
        {
            let tsval = get32(frame, at + 2).wrapping_add(jump.by);
            self.jumped.insert(tsval);
            patch(frame, t, t + 16, at + 2, &tsval.to_be_bytes());
            self.log.ts_jumped += 1;
        }
        // The peer's window held small for a while.
        let cap_now = self.window_cap.and_then(|cap| {
            let since = now - self.peer_first_at?;
            if since < cap.until_us {
                Some(cap.octets)
            } else {
                cap.then.filter(|t| since < t.1).map(|t| t.0)
            }
        });
        if let Some(octets) = cap_now
            && flags & flag::RST == 0
        {
            let window = u16::from_be_bytes([frame[t + 14], frame[t + 15]]);
            // A SYN's window is not scaled (RFC 7323 2.2).
            let shift = match self.wscale {
                [Some(_), Some(s)] if !syn => u32::from(s.min(14)),
                _ => 0,
            };
            let most = (octets >> shift).clamp(1, 65_535) as u16;
            if most < window {
                patch(frame, t, t + 16, t + 14, &most.to_be_bytes());
                self.log.shrunk += 1;
                self.log.shrunk_at.push(now);
            }
        }
        // The peer's window cut on a run of its ACKs.
        if let Some(sh) = self.shrink
            && !syn
            && flags & flag::ACK != 0
            && flags & flag::RST == 0
        {
            self.peer_acks += 1;
            let k = self.peer_acks;
            let from = u32::from(sh.from);
            // At most 2 s from the first cut: a zero window drew a probe
            // per ACK, and the run of ACKs could last for an hour
            // (18007290).
            let fresh = self.shrink_from.is_none_or(|t| now - t < SHRINK_US);
            if k >= from && k < from + u32::from(sh.count) && fresh {
                self.shrink_from.get_or_insert(now);
                let window = u16::from_be_bytes([frame[t + 14], frame[t + 15]]);
                let shift = match self.wscale {
                    [Some(_), Some(s)] => u32::from(s.min(14)),
                    _ => 0,
                };
                let cut = match sh.to {
                    ShrinkTo::Zero => 0,
                    ShrinkTo::Fraction(n) => window >> n.min(15),
                    ShrinkTo::BelowSent => {
                        let ack = get32(frame, t + 8);
                        let room = self.subject_max.map_or(0, |m| m.wrapping_sub(ack));
                        if room == 0 || room >= 1 << 31 {
                            0
                        } else {
                            ((room / 2) >> shift).min(u32::from(window)) as u16
                        }
                    }
                };
                if cut < window {
                    patch(frame, t, t + 16, t + 14, &cut.to_be_bytes());
                    self.log.shrunk += 1;
                    self.log.shrunk_at.push(now);
                }
            }
        }
        false
    }
}

impl Edge {
    /// The middlebox of `s`.
    #[must_use]
    pub fn new(s: &Scenario) -> Self {
        Self {
            conns: s
                .conns
                .iter()
                .map(|c| ConnEdge {
                    subject_port: c.subject_port,
                    peer_port: c.peer_port,
                    mss: c.extra.mss,
                    urgent: c.extra.urgent,
                    wrap: c.extra.wrap,
                    renege: c.extra.renege,
                    sack_offered: [false; 2],
                    urgent_max_end: [None; 2],
                    urgent_count: [0; 2],
                    renege_state: RenegeState::default(),
                    carry: c.extra.carry,
                    carry_seen: 0,
                    shrink: c.extra.shrink,
                    ts_jump: c.extra.ts_jump,
                    rst_hold_us: c.extra.rst_hold_us,
                    wscale: [None; 2],
                    peer_acks: 0,
                    shrink_from: None,
                    subject_max: None,
                    peer_first_at: None,
                    jumped: std::collections::BTreeSet::new(),
                    rst_first_at: None,
                    overlapped: Vec::new(),
                    lose: c.extra.lose,
                    lose_after_open: c.extra.lose_after_open,
                    since_open: None,
                    shut: false,
                    window_cap: c.extra.window_cap,
                    first_at: None,
                    log: EdgeLog::default(),
                })
                .collect(),
            mtu: usize::from(s.mtu),
            next_id: 0xc000,
            own_ids: Vec::new(),
            made_ids: Vec::new(),
            left_ids: Vec::new(),
        }
    }

    /// The logs, per connection.
    #[must_use]
    pub fn logs(self) -> Vec<EdgeLog> {
        self.conns.into_iter().map(|c| c.log).collect()
    }

    /// The log of connection `i`.
    pub fn log_mut(&mut self, i: usize) -> &mut EdgeLog {
        &mut self.conns[i].log
    }

    /// The connection a segment from `sport` to `dport` going `d` is on.
    fn find(&self, d: Direction, sport: u16, dport: u16) -> Option<usize> {
        self.conns.iter().position(|c| {
            if d == Direction::Out {
                (c.subject_port, c.peer_port) == (sport, dport)
            } else {
                (c.peer_port, c.subject_port) == (sport, dport)
            }
        })
    }

    /// A frame a side sends going `d`, at `now`: rewritten in place; gives
    /// whether the middlebox drops it.
    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "each rewrite in its order"
    )]
    pub fn outbound(&mut self, d: Direction, now: i64, frame: &mut [u8]) -> bool {
        let Some((t, payload)) = tcp_at(frame) else {
            return false;
        };
        let sport = u16::from_be_bytes([frame[t], frame[t + 1]]);
        let dport = u16::from_be_bytes([frame[t + 2], frame[t + 3]]);
        let Some(k) = self.find(d, sport, dport) else {
            return false;
        };
        let c = &mut self.conns[k];
        let si = index(d);
        let flags = frame[t + 13];
        let syn = flags & flag::SYN != 0;
        let opts = options(frame, t);
        if syn {
            c.sack_offered[si] = opts.iter().any(|(kind, _)| *kind == 4);
            c.wscale[si] = opts
                .iter()
                .find(|(kind, at)| *kind == 3 && frame[at + 1] == 3)
                .map(|(_, at)| frame[at + 2]);
            if let Some((way, mss)) = c.mss
                && way == d
                && let Some((_, at)) = opts
                    .iter()
                    .find(|(kind, at)| *kind == 2 && frame[at + 1] == 4)
            {
                patch(frame, t, t + 16, at + 2, &mss.to_be_bytes());
                c.log.mss_written += 1;
            }
        }
        // The move of the sender's spaces.
        if let Some(w) = c.wrap[si] {
            let seq = get32(frame, t + 4);
            if syn
                && c.log.shift[si].0.is_none()
                && let Some(before) = w.seq_before
            {
                c.log.shift[si].0 = Some(0u32.wrapping_sub(before).wrapping_sub(seq));
            }
            if let Some(off) = c.log.shift[si].0 {
                add32(frame, t, t + 4, off);
            }
            if let Some((_, at)) = opts
                .iter()
                .find(|(kind, at)| *kind == 8 && frame[at + 1] == 10)
            {
                let tsval = get32(frame, at + 2);
                if c.log.shift[si].1.is_none()
                    && let Some(before) = w.ts_before
                {
                    c.log.shift[si].1 = Some(0u32.wrapping_sub(before).wrapping_sub(tsval));
                }
                if let Some(off) = c.log.shift[si].1 {
                    add32(frame, t, at + 2, off);
                }
            }
        }
        let seq = get32(frame, t + 4);
        let end = seq.wrapping_add(payload as u32);
        // Urgent data.
        if let Some(u) = c.urgent[si]
            && payload > 0
            && !syn
            && c.urgent_max_end[si].is_none_or(|m| after(end, m))
        {
            c.urgent_max_end[si] = Some(end);
            c.urgent_count[si] += 1;
            if (c.urgent_count[si] - 1).is_multiple_of(u32::from(u.every.max(1))) {
                let len = payload.min(65_535) as u16;
                let pointer = match u.pointer {
                    UrgentPointer::End => len,
                    UrgentPointer::Inside(k) => 1 + k % len.max(1),
                    UrgentPointer::Beyond(k) => len.saturating_add(k),
                };
                let flags = frame[t + 13] | flag::URG;
                patch(frame, t, t + 16, t + 13, &[flags]);
                patch(frame, t, t + 16, t + 18, &pointer.to_be_bytes());
                c.log.urgent_marks[si] += 1;
            }
        }
        // The renege.
        if let Some(rg) = c.renege
            && c.sack_offered == [true, true]
        {
            let st = &mut c.renege_state;
            if d == rg.toward && payload > 0 && !syn {
                if st.max_end.is_none_or(|m| after(end, m)) {
                    st.max_end = Some(end);
                    st.count += 1;
                    let nth = u32::from(rg.nth);
                    if st.count == nth || st.count == nth + 1 {
                        if st.count == nth + 1 {
                            st.block = Some((seq, end));
                        }
                        c.log.renege_dropped.push((seq, end));
                        return true;
                    }
                }
            } else if d == other(rg.toward)
                && flags & flag::ACK != 0
                && let Some((a, b)) = st.block
                && !st.done
            {
                let ack = get32(frame, t + 8);
                if after(a, ack) {
                    if let Some((_, at)) = opts.iter().find(|(kind, _)| *kind == 5) {
                        let n = (usize::from(frame[at + 1]) - 2) / 8;
                        for j in 0..n {
                            let left = at + 2 + 8 * j;
                            if get32(frame, left) == b {
                                patch(frame, t, t + 16, left, &a.to_be_bytes());
                                c.log.renege_widened += 1;
                                c.log.renege_first_at.get_or_insert(now);
                                break;
                            }
                        }
                    }
                } else {
                    st.done = true;
                }
            }
        }
        c.round13_out(d, now, frame, t, payload, &opts)
    }

    /// A frame delivered going `d` (to the side that sends going the other
    /// way): the side's own spaces moved back.
    pub fn inbound(&self, d: Direction, frame: &mut [u8]) {
        let rx = index(other(d));
        if let Some((t, _)) = tcp_at(frame) {
            let sport = u16::from_be_bytes([frame[t], frame[t + 1]]);
            let dport = u16::from_be_bytes([frame[t + 2], frame[t + 3]]);
            let Some(k) = self.find(d, sport, dport) else {
                return;
            };
            let (seq_off, ts_off) = self.conns[k].log.shift[rx];
            if frame[t + 13] & flag::ACK == 0 {
                return;
            }
            let opts = options(frame, t);
            if let Some(off) = seq_off {
                let back = 0u32.wrapping_sub(off);
                add32(frame, t, t + 8, back);
                if let Some((_, at)) = opts.iter().find(|(kind, _)| *kind == 5) {
                    let n = (usize::from(frame[at + 1]).saturating_sub(2)) / 8;
                    for j in 0..2 * n {
                        add32(frame, t, at + 2 + 4 * j, back);
                    }
                }
            }
            if let Some(off) = ts_off
                && let Some((_, at)) = opts
                    .iter()
                    .find(|(kind, at)| *kind == 8 && frame[at + 1] == 10)
            {
                add32(frame, t, at + 6, 0u32.wrapping_sub(off));
            }
            // Round 13: a TSecr echoing a TSval stepped forward goes back
            // to the peer as the peer sent it.
            let c = &self.conns[k];
            if rx == index(Direction::In)
                && let Some(jump) = c.ts_jump
                && let Some((_, at)) = opts
                    .iter()
                    .find(|(kind, at)| *kind == 8 && frame[at + 1] == 10)
                && c.jumped.contains(&get32(frame, at + 6))
            {
                add32(frame, t, at + 6, 0u32.wrapping_sub(jump.by));
            }
            return;
        }
        // An ICMP error quoting a segment the side sent.
        let p = frames::ip_of(frame);
        let Some(v) = frames::view(p) else { return };
        let icmp_proto = if v.src.is_ipv4() { 1 } else { 58 };
        if v.protocol != icmp_proto || v.fragment {
            return;
        }
        let icmp = frames::ETH + v.header;
        let quoted = icmp + 8;
        let Some(qv) = frame.get(quoted..).and_then(frames::view) else {
            return;
        };
        if qv.protocol != 6 {
            return;
        }
        let qt = quoted + qv.header;
        if frame.len() < qt + 8 {
            return;
        }
        let sport = u16::from_be_bytes([frame[qt], frame[qt + 1]]);
        let dport = u16::from_be_bytes([frame[qt + 2], frame[qt + 3]]);
        let Some(k) = self.find(other(d), sport, dport) else {
            return;
        };
        if let Some(off) = self.conns[k].log.shift[rx].0 {
            let v = get32(frame, qt + 4).wrapping_sub(off);
            patch(frame, icmp, icmp + 2, qt + 4, &v.to_be_bytes());
        }
    }
}

/// The options area of an IPv6 Hop-by-Hop or Destination Options header,
/// `len` octets (RFC 8200 4.2): unknown options of action "skip" (type
/// 0x1e, RFC 4727's experimental type) where `unknown`, or where padding
/// alone would run over 7 octets (Linux refuses longer runs of padding,
/// `ip6_parse_tlv`, RFC 4942 2.1.9.5), then Pad1 or `PadN`.
fn tlv_area(len: usize, unknown: bool) -> Vec<u8> {
    let mut a = Vec::with_capacity(len);
    while a.len() + 4 <= len && (len - a.len() > 7 || (unknown && a.is_empty())) {
        a.extend_from_slice(&[0x1e, 2, 0, 0]);
    }
    match len - a.len() {
        0 => {}
        1 => a.push(0),
        rest => {
            a.push(1);
            a.push((rest - 2) as u8);
            a.extend(std::iter::repeat_n(0, rest - 2));
        }
    }
    a
}

/// An IPv6 Hop-by-Hop or Destination Options header of 8 (`n` + 1) octets
/// whose next header is `next`.
fn options_header(next: u8, n: u8, unknown: bool) -> Vec<u8> {
    let mut h = vec![next, n];
    h.extend(tlv_area(8 * (usize::from(n) + 1) - 2, unknown));
    h
}

/// The IPv6 fixed header of a packet from `p`'s addresses, with `next`
/// and a payload of `len` octets.
fn v6_fixed(p: &[u8], next: u8, len: usize) -> Vec<u8> {
    let mut h = p[..40].to_vec();
    h[4..6].copy_from_slice(&(len as u16).to_be_bytes());
    h[6] = next;
    h
}

/// An IPv6 Fragment header (RFC 8200 4.5).
fn fragment_header(next: u8, offset: usize, more: bool, id: u32) -> [u8; 8] {
    let field = ((offset / 8) as u16) << 3 | u16::from(more);
    let f = field.to_be_bytes();
    let i = id.to_be_bytes();
    [next, 0, f[0], f[1], i[0], i[1], i[2], i[3]]
}

/// The IPv4 header of `p` with `opts` added (RFC 791 3.1), its lengths and
/// checksum set. Octets past the packet's total length (a short frame's
/// Ethernet padding) are left out.
fn v4_with_options(p: &[u8], opts: &[u8]) -> Vec<u8> {
    let ihl = usize::from(p[0] & 0xf) * 4;
    let total = usize::from(u16::from_be_bytes([p[2], p[3]])).min(p.len());
    let mut q = p[..20].to_vec();
    q.extend_from_slice(opts);
    q.extend_from_slice(&p[ihl..total]);
    q[0] = 0x40 | ((20 + opts.len()) / 4) as u8;
    let total = q.len() as u16;
    q[2..4].copy_from_slice(&total.to_be_bytes());
    q[10..12].copy_from_slice(&[0, 0]);
    let check = !(crate::wire::sum(0, &q[..20 + opts.len()]) as u16);
    q[10..12].copy_from_slice(&check.to_be_bytes());
    q
}

impl Edge {
    /// Round 12: the frame the link delivers to the stack under test,
    /// carried as its connection's [`Carried`] says (one frame or more).
    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "each carry in its order"
    )]
    pub fn carry_in(&mut self, now: i64, frame: Vec<u8>) -> Vec<Vec<u8>> {
        let Some((t, _)) = tcp_at(&frame) else {
            return vec![frame];
        };
        let p = frames::ip_of(&frame);
        let Some(v) = frames::view(p) else {
            return vec![frame];
        };
        // A router's fragment under a number the network gave a segment of
        // its own before: the host may still hold that one, and take this
        // for a piece of it (990100007288). Real hosts meet this too when
        // numbers come again; it says nothing of the stack.
        if v.fragment
            && v.src.is_ipv4()
            && self.own_ids.contains(&v.id.into())
            && let (Some(sport), Some(dport), Some(seq)) = (
                frame.get(t..t + 2),
                frame.get(t + 2..t + 4),
                frame.get(t + 4..t + 8),
            )
        {
            let port = |b: &[u8]| u16::from_be_bytes([b[0], b[1]]);
            let seq = u32::from_be_bytes([seq[0], seq[1], seq[2], seq[3]]);
            if let Some(k) = self.find(Direction::In, port(sport), port(dport)) {
                self.conns[k].log.overlap4.push((now, seq, seq));
            }
            return vec![frame];
        }
        // Only a whole segment straight after the fixed header.
        if v.fragment || (v.src.is_ipv6() && p[6] != 6) {
            return vec![frame];
        }
        let sport = u16::from_be_bytes([frame[t], frame[t + 1]]);
        let dport = u16::from_be_bytes([frame[t + 2], frame[t + 3]]);
        let Some(k) = self.find(Direction::In, sport, dport) else {
            return vec![frame];
        };
        let c = &mut self.conns[k];
        let Some(how) = c.carry else {
            return vec![frame];
        };
        c.carry_seen += 1;
        if !(c.carry_seen - 1).is_multiple_of(u32::from(how.every.max(1))) {
            return vec![frame];
        }
        let doff = usize::from(frame[t + 12] >> 4) * 4;
        let eth = &frame[..frames::ETH];
        let wrap = |packet: &[u8]| {
            let mut f = eth.to_vec();
            f.extend_from_slice(packet);
            f
        };
        let v6 = v.src.is_ipv6();
        let tcp: Vec<u8> = if v6 {
            let len = usize::from(u16::from_be_bytes([p[4], p[5]]));
            p[40..(40 + len).min(p.len())].to_vec()
        } else {
            let total = usize::from(u16::from_be_bytes([p[2], p[3]]));
            p[v.header..total.min(p.len())].to_vec()
        };
        // A datagram without DF keeps its Identification when it is cut up
        // (RFC 791 3.2): a number of the network's own could be that of
        // another datagram of its sender (990100007288). With DF it has
        // none to keep (RFC 6864 4.1).
        let keeps = !v6 && p[6] & 0x40 == 0;
        let id = if keeps {
            let id = u32::from(u16::from_be_bytes([p[4], p[5]]));
            if self.made_ids.contains(&id) {
                // Pieces under the network's own number may still wait at
                // the host: the two would be one datagram there (745).
                return vec![frame];
            }
            id
        } else {
            while !v6 && self.own_ids.contains(&self.next_id) {
                self.next_id = self.next_id.wrapping_add(1);
            }
            self.next_id
        };
        // A number its sender gives two datagrams that may be cut up within
        // the time pieces wait ("Sources emitting non-atomic datagrams MUST
        // NOT repeat IPv4 ID values within one MDL", RFC 6864 4.3): pieces
        // of the one before make this one overlap too. 300204119449
        // (ours>lwip): lwIP gives each TCP packet of 576 octets or less 0.
        let shared = keeps
            && self
                .left_ids
                .iter()
                .any(|(x, at)| *x == id && now < at + super::judge::REASSEMBLY_US);
        let packets: Vec<Vec<u8>> = match (how.carry, v6) {
            (Carry::HopByHop(n), true) => {
                let h = options_header(6, n, false);
                let mut q = v6_fixed(p, 0, h.len() + tcp.len());
                q.extend_from_slice(&h);
                q.extend_from_slice(&tcp);
                vec![q]
            }
            (Carry::DestOpts(n), true) => {
                let h = options_header(6, n, true);
                let mut q = v6_fixed(p, 60, h.len() + tcp.len());
                q.extend_from_slice(&h);
                q.extend_from_slice(&tcp);
                vec![q]
            }
            (Carry::Atomic, true) => {
                let mut q = v6_fixed(p, 44, 8 + tcp.len());
                q.extend_from_slice(&fragment_header(6, 0, false, id));
                q.extend_from_slice(&tcp);
                vec![q]
            }
            (Carry::Chain(size), true) => {
                // The first fragment holds every header through TCP's
                // (RFC 8200 4.5, RFC 7112).
                let size = usize::from(size).max(8 + doff).div_ceil(8) * 8;
                let mut body = options_header(6, 0, true);
                body.extend_from_slice(&tcp);
                if body.len() <= size {
                    return vec![frame];
                }
                let hbh = options_header(44, 0, false);
                frames::cut(&body, size)
                    .into_iter()
                    .map(|piece| {
                        let mut q = v6_fixed(p, 0, hbh.len() + 8 + piece.data.len());
                        q.extend_from_slice(&hbh);
                        q.extend_from_slice(&fragment_header(60, piece.offset, piece.more, id));
                        q.extend_from_slice(&piece.data);
                        q
                    })
                    .collect()
            }
            (Carry::Fragments(size, reversed), _) => {
                let floor = if v6 { doff.div_ceil(8) * 8 } else { 8 };
                let size = usize::from(size).max(floor) / 8 * 8;
                if tcp.len() <= size {
                    return vec![frame];
                }
                let mut q = frames::fragments(v.src, v.dst, 6, id, &frames::cut(&tcp, size));
                if reversed {
                    q.reverse();
                }
                q
            }
            (Carry::V4Options(n, record_route), false) => {
                let len = 4 * usize::from(n.clamp(1, 10));
                let mut opts = if record_route {
                    let mut o = vec![7, (len - 1) as u8, 4];
                    o.resize(len - 1, 0);
                    o
                } else {
                    vec![1; len - 1]
                };
                opts.push(0);
                vec![v4_with_options(p, &opts)]
            }
            // Round 14: a Router Alert, value 0 (RFC 2113 2.1: "Router
            // shall examine packet"; RFC 2711 2.1: MLD); a host ignores it
            // (RFC 2113 2.2, RFC 2711 2.2).
            (Carry::RouterAlert, false) => vec![v4_with_options(p, &[148, 4, 0, 0])],
            (Carry::RouterAlert, true) => {
                let h = [6, 0, 5, 2, 0, 0, 1, 0];
                let mut q = v6_fixed(p, 0, h.len() + tcp.len());
                q.extend_from_slice(&h);
                q.extend_from_slice(&tcp);
                vec![q]
            }
            (Carry::Overlap(size, same), _) => {
                // Past any TCP header (60 octets at most), so the overlap
                // is in the data; each segment only the first time.
                let size = usize::from(size).max(72) / 8 * 8;
                let seq = u32::from_be_bytes([tcp[4], tcp[5], tcp[6], tcp[7]]);
                let mut pieces = frames::cut(&tcp, size);
                if pieces.len() < 2
                    || c.overlapped.contains(&seq)
                    || c.overlapped.len() >= OVERLAP_MAX
                {
                    return vec![frame];
                }
                c.overlapped.push(seq);
                let last = pieces.len() - 1;
                let start = pieces[last].offset - 8;
                let end = (pieces[last].offset + 8).min(tcp.len());
                let mut data = tcp[start..end].to_vec();
                if !same {
                    for b in &mut data {
                        *b ^= 0x5a;
                    }
                }
                pieces.insert(
                    last,
                    frames::Piece {
                        offset: start,
                        data,
                        more: end < tcp.len(),
                    },
                );
                // A SYN's data begins past the SYN.
                let first = seq.wrapping_add(u32::from(tcp[13] & flag::SYN != 0));
                let data_end = first.wrapping_add(tcp.len().saturating_sub(doff) as u32);
                if v6 {
                    c.log.overlap6.push((now, first, data_end));
                } else {
                    c.log.overlap4.push((now, first, data_end));
                }
                frames::fragments(v.src, v.dst, 6, id, &pieces)
            }
            _ => return vec![frame],
        };
        // A link cannot deliver an IP packet larger than its MTU (RFC 8200
        // section 5, RFC 1122 section 3.3.2); do not inflate a full-MTU
        // packet past what the receiving link can accept.
        if packets.iter().any(|q| q.len() > self.mtu) {
            return vec![frame];
        }
        if !v6 {
            self.own_ids.push(id);
            if packets.len() > 1 && (shared || matches!(how.carry, Carry::Overlap(..))) {
                self.left_ids.retain(|(x, _)| *x != id);
                self.left_ids.push((id, now));
            }
            if !keeps {
                self.made_ids.push(id);
            }
        }
        self.next_id = self.next_id.wrapping_add(1);
        let c = &mut self.conns[k];
        if shared && packets.len() > 1 && !matches!(how.carry, Carry::Overlap(..)) {
            let seq = u32::from_be_bytes([tcp[4], tcp[5], tcp[6], tcp[7]]);
            let first = seq.wrapping_add(u32::from(tcp[13] & flag::SYN != 0));
            let data_end = first.wrapping_add(tcp.len().saturating_sub(doff) as u32);
            c.log.overlap4.push((now, first, data_end));
        }
        c.log.carried.0 += 1;
        c.log.carried.1 += packets.len() as u32;
        packets.iter().map(|q| wrap(q)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_patch_keeps_the_checksum_right_at_any_offset() {
        let src = "10.0.0.1".parse().unwrap();
        let dst = "10.0.0.2".parse().unwrap();
        let seg = frames::Seg {
            sport: 1,
            dport: 2,
            seq: 0xffff_fff0,
            ack: 7,
            flags: flag::ACK,
            window: 100,
            payload: vec![1, 2, 3],
            ..frames::Seg::default()
        };
        let mut t = frames::tcp(src, dst, &seg);
        for (at, new) in [(4, vec![9, 8, 7, 6]), (13, vec![0x30]), (19, vec![5, 6])] {
            patch(&mut t, 0, 16, at, &new);
            let mut ok = crate::wire::sum(crate::wire::pseudo(src, dst, 6, t.len()), &t);
            while ok > 0xffff {
                ok = (ok & 0xffff) + (ok >> 16);
            }
            assert_eq!(ok, 0xffff, "after patching at {at}");
        }
    }

    /// The TCP octets of each carried packet sequence, put back together
    /// as the receiver must (RFC 8200 4.5, RFC 791 3.2), with each header
    /// checked: IPv4 checksum and lengths, IPv6 extension headers in units
    /// of 8 octets, no padding run over 7 octets, the first IPv6 fragment
    /// holding the TCP header.
    #[allow(clippy::too_many_lines, reason = "each header's checks")]
    fn reassembled(frames: &[Vec<u8>]) -> Vec<u8> {
        let mut parts: Vec<(usize, Vec<u8>)> = Vec::new();
        for f in frames {
            let p = &f[frames::ETH..];
            if p[0] >> 4 == 4 {
                let ihl = usize::from(p[0] & 0xf) * 4;
                let total = usize::from(u16::from_be_bytes([p[2], p[3]]));
                assert_eq!(total, p.len());
                let mut sum = crate::wire::sum(0, &p[..ihl]);
                while sum > 0xffff {
                    sum = (sum & 0xffff) + (sum >> 16);
                }
                assert_eq!(sum, 0xffff, "IPv4 header checksum");
                let field = u16::from_be_bytes([p[6], p[7]]);
                parts.push((usize::from(field & 0x1fff) * 8, p[ihl..].to_vec()));
                continue;
            }
            assert_eq!(usize::from(u16::from_be_bytes([p[4], p[5]])) + 40, p.len());
            let mut next = p[6];
            let mut at = 40;
            let mut offset = 0;
            loop {
                match next {
                    0 | 60 => {
                        let len = 8 * (usize::from(p[at + 1]) + 1);
                        let mut run = 0;
                        let mut i = at + 2;
                        while i < at + len {
                            match p[i] {
                                0 => {
                                    run += 1;
                                    i += 1;
                                }
                                1 => {
                                    run += usize::from(p[i + 1]) + 2;
                                    i += usize::from(p[i + 1]) + 2;
                                }
                                t => {
                                    assert_eq!(t & 0xc0, 0, "an unknown option is skipped");
                                    run = 0;
                                    i += usize::from(p[i + 1]) + 2;
                                }
                            }
                            assert!(run <= 7, "padding run {run}");
                        }
                        assert_eq!(i, at + len);
                        next = p[at];
                        at += len;
                    }
                    44 => {
                        let field = u16::from_be_bytes([p[at + 2], p[at + 3]]);
                        offset = usize::from(field >> 3) * 8;
                        next = p[at];
                        at += 8;
                        break;
                    }
                    _ => break,
                }
            }
            parts.push((offset, p[at..].to_vec()));
            if offset == 0 && next == 60 {
                // The Destination Options header and the TCP header are in
                // the first fragment.
                let len = 8 * (usize::from(p[at + 1]) + 1);
                assert!(p.len() >= at + len + 20);
            }
        }
        parts.sort_by_key(|x| x.0);
        let mut out = Vec::new();
        for (offset, data) in parts {
            assert_eq!(offset, out.len(), "fragments meet");
            out.extend_from_slice(&data);
        }
        out
    }

    #[test]
    fn every_carry_delivers_the_same_segment() {
        let seg = frames::Seg {
            sport: 2,
            dport: 1,
            seq: 7,
            ack: 9,
            flags: flag::ACK,
            window: 100,
            payload: (0..1200).map(|i| i as u8).collect(),
            ..frames::Seg::default()
        };
        for (src, dst) in [("10.0.0.2", "10.0.0.1"), ("fd00::2", "fd00::1")] {
            let src: std::net::IpAddr = src.parse().unwrap();
            let dst: std::net::IpAddr = dst.parse().unwrap();
            let tcp = frames::tcp(src, dst, &seg);
            let packet = frames::ip_packet(src, dst, 6, &tcp, frames::Ip4::default());
            let frame = frames::ethernet([2; 6], [1; 6], &packet);
            let v6 = src.is_ipv6();
            let carries: Vec<Carry> = if v6 {
                vec![
                    Carry::HopByHop(0),
                    Carry::HopByHop(3),
                    Carry::DestOpts(0),
                    Carry::DestOpts(3),
                    Carry::Atomic,
                    Carry::Chain(80),
                    Carry::Chain(512),
                    Carry::Fragments(64, false),
                    Carry::Fragments(1024, true),
                    Carry::RouterAlert,
                ]
            } else {
                vec![
                    Carry::Fragments(8, false),
                    Carry::Fragments(24, true),
                    Carry::Fragments(1024, false),
                    Carry::V4Options(1, false),
                    Carry::V4Options(10, true),
                    Carry::RouterAlert,
                ]
            };
            for carry in carries {
                let mut s =
                    crate::dst::plan::generate(1, 0, &crate::dst::plan::DrawSettings::from_env());
                s.conns.truncate(1);
                s.conns[0].subject_port = 1;
                s.conns[0].peer_port = 2;
                s.conns[0].extra.carry = Some(Carried { carry, every: 1 });
                let mut edge = Edge::new(&s);
                let out = edge.carry_in(0, frame.clone());
                let mut whole = reassembled(&out);
                if matches!(carry, Carry::Chain(_)) {
                    let len = 8 * (usize::from(whole[1]) + 1);
                    whole.drain(..len);
                }
                assert_eq!(whole, tcp, "{carry:?}");
                assert_eq!(edge.logs()[0].carried, (1, out.len() as u32), "{carry:?}");
                let fragmented = matches!(carry, Carry::Chain(_) | Carry::Fragments(..));
                assert_eq!(out.len() > 1, fragmented, "{carry:?}");
            }
        }
    }

    /// No two datagrams of a host are cut up under one number, whichever of
    /// them has a number of its own (745).
    #[test]
    fn the_networks_numbers_meet_none_of_a_hosts() {
        let (src, dst) = ("10.0.0.2", "10.0.0.1");
        let (src, dst) = (src.parse().unwrap(), dst.parse().unwrap());
        let frame = |seq, id, df| {
            let seg = frames::Seg {
                sport: 2,
                dport: 1,
                seq,
                flags: flag::ACK,
                payload: vec![1; 1200],
                ..frames::Seg::default()
            };
            let tcp = frames::tcp(src, dst, &seg);
            let ip = frames::Ip4 { id, df, ttl: 64 };
            frames::ethernet([2; 6], [1; 6], &frames::ip_packet(src, dst, 6, &tcp, ip))
        };
        let mut s = crate::dst::plan::generate(1, 0, &crate::dst::plan::DrawSettings::default());
        s.conns.truncate(1);
        s.conns[0].subject_port = 1;
        s.conns[0].peer_port = 2;
        let carry = Carry::Fragments(1024, false);
        s.conns[0].extra.carry = Some(Carried { carry, every: 1 });
        let mut edge = Edge::new(&s);
        let mut sent = |f| {
            let out = edge.carry_in(0, f);
            let id = frames::view(frames::ip_of(&out[0])).unwrap().id;
            (out.len() > 1).then_some(id)
        };
        // A number of the host's, where the network's begin.
        assert_eq!(sent(frame(1, 0xc000, false)), Some(0xc000));
        assert_eq!(sent(frame(5000, 0, true)), Some(0xc001));
        // The host reaches the one the network gave: it goes whole.
        assert_eq!(sent(frame(9000, 0xc001, false)), None);
        assert_eq!(sent(frame(13_000, 0xc002, false)), Some(0xc002));
    }

    /// A pure ACK over IPv4 is 54 octets and goes on the wire padded to
    /// Ethernet's 60; the padding is no part of the packet (RFC 894), so the
    /// carried packet holds the segment alone (seed 12001097: every stack
    /// under test dropped the carried ACK, whose padding became TCP data
    /// and broke its checksum).
    #[test]
    fn a_padded_frame_is_carried_without_its_padding() {
        let seg = frames::Seg {
            sport: 2,
            dport: 1,
            seq: 7,
            ack: 9,
            flags: flag::ACK,
            window: 100,
            ..frames::Seg::default()
        };
        let src: std::net::IpAddr = "10.0.0.2".parse().unwrap();
        let dst: std::net::IpAddr = "10.0.0.1".parse().unwrap();
        let tcp = frames::tcp(src, dst, &seg);
        let packet = frames::ip_packet(src, dst, 6, &tcp, frames::Ip4::default());
        let mut frame = frames::ethernet([2; 6], [1; 6], &packet);
        frame.resize(60, 0);
        for carry in [
            Carry::Fragments(8, false),
            Carry::V4Options(1, false),
            Carry::V4Options(10, true),
            Carry::RouterAlert,
        ] {
            let mut s =
                crate::dst::plan::generate(1, 0, &crate::dst::plan::DrawSettings::from_env());
            s.conns.truncate(1);
            s.conns[0].subject_port = 1;
            s.conns[0].peer_port = 2;
            s.conns[0].extra.carry = Some(Carried { carry, every: 1 });
            let mut edge = Edge::new(&s);
            let out = edge.carry_in(0, frame.clone());
            assert_eq!(reassembled(&out), tcp, "{carry:?}");
        }
    }

    /// Round 13: a frame of connection 0 (ports 1 and 2), from the peer
    /// (`In`) or the stack under test, over IPv4.
    fn r13_frame(
        d: Direction,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        ts: Option<(u32, u32)>,
        len: usize,
    ) -> Vec<u8> {
        let (sport, dport, src, dst) = if d == Direction::In {
            (2, 1, "10.0.0.2", "10.0.0.1")
        } else {
            (1, 2, "10.0.0.1", "10.0.0.2")
        };
        let src: std::net::IpAddr = src.parse().unwrap();
        let dst: std::net::IpAddr = dst.parse().unwrap();
        let options = ts.map_or_else(Vec::new, |(v, e)| {
            let mut o = vec![1, 1, 8, 10];
            o.extend_from_slice(&v.to_be_bytes());
            o.extend_from_slice(&e.to_be_bytes());
            o
        });
        let seg = frames::Seg {
            sport,
            dport,
            seq,
            ack,
            flags,
            window,
            payload: vec![7; len],
            options,
        };
        let tcp = frames::tcp(src, dst, &seg);
        let packet = frames::ip_packet(src, dst, 6, &tcp, frames::Ip4::default());
        frames::ethernet([2; 6], [1; 6], &packet)
    }

    fn r13_edge(set: impl FnOnce(&mut crate::dst::plan::Extra)) -> Edge {
        let mut s = crate::dst::plan::generate(1, 0, &crate::dst::plan::DrawSettings::from_env());
        s.conns.truncate(1);
        s.conns[0].subject_port = 1;
        s.conns[0].peer_port = 2;
        s.conns[0].extra = crate::dst::plan::Extra::default();
        set(&mut s.conns[0].extra);
        Edge::new(&s)
    }

    fn checksum_ok(frame: &[u8]) -> bool {
        let p = frames::ip_of(frame);
        let v = frames::view(p).unwrap();
        let t = &p[v.header..];
        let mut sum = crate::wire::sum(crate::wire::pseudo(v.src, v.dst, 6, t.len()), t);
        while sum > 0xffff {
            sum = (sum & 0xffff) + (sum >> 16);
        }
        sum == 0xffff
    }

    fn window_of(frame: &[u8]) -> u16 {
        let t = frames::ETH + 20;
        u16::from_be_bytes([frame[t + 14], frame[t + 15]])
    }

    #[test]
    fn the_first_ipv6_fragment_of_a_segment_is_rewritten_like_a_whole_one() {
        // A sender told of a small path may put a Fragment header before the
        // segment instead of sending less in it (RFC 8200 4.5).
        let (peer, own): (std::net::IpAddr, std::net::IpAddr) =
            ("fd00::2".parse().unwrap(), "fd00::1".parse().unwrap());
        let mut options = vec![1, 1, 8, 10];
        options.extend_from_slice(&100u32.to_be_bytes());
        options.extend_from_slice(&900u32.to_be_bytes());
        let seg = frames::Seg {
            sport: 2,
            dport: 1,
            seq: 5,
            ack: 6,
            flags: flag::ACK,
            window: 4000,
            payload: vec![7; 200],
            options,
        };
        let tcp = frames::tcp(peer, own, &seg);
        let mut edge = r13_edge(|x| {
            x.wrap[1] = Some(Wrap {
                seq_before: None,
                ts_before: Some(1),
            });
        });
        let mut sent: Vec<Vec<u8>> = frames::fragments(peer, own, 6, 9, &frames::cut(&tcp, 104))
            .iter()
            .map(|p| frames::ethernet([2; 6], [1; 6], p))
            .collect();
        for f in &mut sent {
            assert!(!edge.outbound(Direction::In, 0, f));
        }
        let mut wanted = tcp;
        patch(&mut wanted, 0, 16, 24, &u32::MAX.to_be_bytes());
        assert_eq!(reassembled(&sent), wanted);
    }

    #[test]
    fn a_shrink_cuts_the_window_of_a_run_of_the_peers_acks() {
        // Round 13: the 2nd and 3rd ACK after the SYN offer window 0.
        let mut edge = r13_edge(|x| {
            x.shrink = Some(Shrink {
                from: 2,
                count: 2,
                to: ShrinkTo::Zero,
            });
        });
        let windows: Vec<u16> = (0..4)
            .map(|k| {
                let mut f = r13_frame(Direction::In, 100, 500 + k, flag::ACK, 4000, None, 0);
                assert!(!edge.outbound(Direction::In, 0, &mut f));
                assert!(checksum_ok(&f));
                window_of(&f)
            })
            .collect();
        assert_eq!(windows, vec![4000, 0, 0, 4000]);
        // Below what was sent: the right edge halfway between SEG.ACK and
        // the furthest octet sent (no window scale).
        let mut edge = r13_edge(|x| {
            x.shrink = Some(Shrink {
                from: 1,
                count: 1,
                to: ShrinkTo::BelowSent,
            });
        });
        let mut data = r13_frame(Direction::Out, 1000, 100, flag::ACK, 9000, None, 1000);
        edge.outbound(Direction::Out, 0, &mut data);
        let mut ack = r13_frame(Direction::In, 100, 1200, flag::ACK, 5000, None, 0);
        edge.outbound(Direction::In, 1, &mut ack);
        assert_eq!(window_of(&ack), 400);
        assert!(checksum_ok(&ack));
        let logs = edge.logs();
        assert_eq!((logs[0].shrunk, logs[0].shrunk_at.len()), (1, 1));
    }

    #[test]
    fn a_ts_jump_steps_the_peers_tsval_and_moves_its_echo_back() {
        let by = 1 << 20;
        let mut edge = r13_edge(|x| {
            x.ts_jump = Some(TsJump { after_us: 100, by });
        });
        let tsval = |f: &[u8]| get32(f, frames::ETH + 20 + 24);
        let tsecr = |f: &[u8]| get32(f, frames::ETH + 20 + 28);
        let mut before = r13_frame(Direction::In, 1, 1, flag::ACK, 100, Some((10, 5)), 0);
        edge.outbound(Direction::In, 0, &mut before);
        assert_eq!(tsval(&before), 10);
        let mut later = r13_frame(Direction::In, 1, 1, flag::ACK, 100, Some((20, 5)), 0);
        edge.outbound(Direction::In, 200, &mut later);
        assert_eq!(tsval(&later), 20 + by);
        assert!(checksum_ok(&later));
        // The stack under test's echoes, delivered to the peer.
        let mut echo_new = r13_frame(Direction::Out, 1, 1, flag::ACK, 100, Some((7, 20 + by)), 0);
        edge.inbound(Direction::Out, &mut echo_new);
        assert_eq!(tsecr(&echo_new), 20);
        assert!(checksum_ok(&echo_new));
        let mut echo_old = r13_frame(Direction::Out, 1, 1, flag::ACK, 100, Some((7, 10)), 0);
        edge.inbound(Direction::Out, &mut echo_old);
        assert_eq!(tsecr(&echo_old), 10);
        // 18100415 (ours>gvisor): after the step the peer resends its
        // SYN,ACK with the TSval it first gave it, older than the step's
        // first; its echo goes back too (else the peer's RTT sample from
        // TSecr is the step, and it never resends).
        let mut stale = r13_frame(
            Direction::In,
            1,
            1,
            flag::SYN | flag::ACK,
            100,
            Some((15, 5)),
            0,
        );
        edge.outbound(Direction::In, 300, &mut stale);
        assert_eq!(tsval(&stale), 15 + by);
        let mut echo_stale = r13_frame(Direction::Out, 1, 1, flag::ACK, 100, Some((8, 15 + by)), 0);
        edge.inbound(Direction::Out, &mut echo_stale);
        assert_eq!(tsecr(&echo_stale), 15);
        assert_eq!(edge.logs()[0].ts_jumped, 2);
    }

    #[test]
    fn the_peers_rsts_are_lost_for_the_hold_after_its_first() {
        let mut edge = r13_edge(|x| x.rst_hold_us = Some(1000));
        let lost: Vec<bool> = [0, 500, 999, 1000, 5000]
            .into_iter()
            .map(|now| {
                let mut f = r13_frame(Direction::In, 1, 0, flag::RST, 0, None, 0);
                edge.outbound(Direction::In, now, &mut f)
            })
            .collect();
        assert_eq!(lost, vec![true, true, true, false, false]);
        let mut ack = r13_frame(Direction::In, 1, 1, flag::ACK, 100, None, 0);
        assert!(!edge.outbound(Direction::In, 10, &mut ack));
        assert_eq!(edge.logs()[0].rsts_lost, 3);
    }

    #[test]
    fn an_overlap_carry_adds_a_fragment_across_the_last_boundary_once_per_segment() {
        let seg = frames::Seg {
            sport: 2,
            dport: 1,
            seq: 7,
            ack: 9,
            flags: flag::ACK,
            window: 100,
            payload: (0..1200).map(|i| i as u8).collect(),
            ..frames::Seg::default()
        };
        for (src, dst, same) in [
            ("10.0.0.2", "10.0.0.1", true),
            ("fd00::2", "fd00::1", true),
            ("fd00::2", "fd00::1", false),
        ] {
            let src: std::net::IpAddr = src.parse().unwrap();
            let dst: std::net::IpAddr = dst.parse().unwrap();
            let tcp = frames::tcp(src, dst, &seg);
            let packet = frames::ip_packet(src, dst, 6, &tcp, frames::Ip4::default());
            let frame = frames::ethernet([2; 6], [1; 6], &packet);
            let mut edge = r13_edge(|x| {
                x.carry = Some(Carried {
                    carry: Carry::Overlap(256, same),
                    every: 1,
                });
            });
            let out = edge.carry_in(5, frame.clone());
            // 1220 octets of TCP in pieces of 256: 5, and the overlap.
            assert_eq!(out.len(), 6, "{src} {same}");
            let again = edge.carry_in(6, frame.clone());
            assert_eq!(again, vec![frame], "the same segment once only");
            let log = &edge.logs()[0];
            if src.is_ipv6() {
                assert_eq!(log.overlap6, vec![(5, 7, 7 + 1200)]);
            } else {
                assert_eq!(log.overlap4, vec![(5, 7, 7 + 1200)]);
            }
        }
    }

    #[test]
    fn a_number_given_twice_joins_the_pieces_left_of_the_one_before() {
        // 300204119449 (ours>lwip).
        let run = |overlap: bool, id: u16, at: i64| {
            let frame = |seq: u32, id: u16| {
                let seg = frames::Seg {
                    sport: 2,
                    dport: 1,
                    seq,
                    flags: flag::ACK,
                    payload: vec![1; 400],
                    ..frames::Seg::default()
                };
                let (src, dst) = ("10.0.0.2".parse().unwrap(), "10.0.0.1".parse().unwrap());
                let tcp = frames::tcp(src, dst, &seg);
                let ip4 = frames::Ip4 {
                    id,
                    ..frames::Ip4::default()
                };
                let mut packet = frames::ip_packet(src, dst, 6, &tcp, ip4);
                packet[6] &= !0x40;
                frames::ethernet([2; 6], [1; 6], &packet)
            };
            let mut edge = r13_edge(|x| {
                x.carry = Some(Carried {
                    carry: if overlap {
                        Carry::Overlap(72, true)
                    } else {
                        Carry::Fragments(72, false)
                    },
                    every: 1,
                });
            });
            assert!(edge.carry_in(5, frame(7, 0)).len() > 1);
            edge.conns[0].carry = Some(Carried {
                carry: Carry::Fragments(16, true),
                every: 1,
            });
            assert!(edge.carry_in(at, frame(407, id)).len() > 1);
            edge.logs()[0].overlap4.contains(&(at, 407, 807))
        };
        assert!(run(true, 0, 9));
        assert!(!run(true, 1, 9), "control: a number of its own");
        assert!(!run(false, 0, 9), "control: the one before was whole");
        let late = 6 + super::super::judge::REASSEMBLY_US;
        assert!(!run(true, 0, late), "control: its pieces are gone");
    }

    #[test]
    fn an_overlapped_syn_with_data_logs_its_data_not_the_syn() {
        // Seed 100140 against Linux 6.18.68 with TCP_FASTOPEN_CONNECT: a SYN
        // with 1400 octets came in overlapping fragments, and the ACK of the
        // SYN,ACK after it, which is the SYN's, read as the data's.
        let seg = frames::Seg {
            sport: 2,
            dport: 1,
            seq: 7,
            flags: flag::SYN,
            window: 100,
            payload: vec![3; 1200],
            ..frames::Seg::default()
        };
        let src: std::net::IpAddr = "fd00::2".parse().unwrap();
        let dst: std::net::IpAddr = "fd00::1".parse().unwrap();
        let tcp = frames::tcp(src, dst, &seg);
        let packet = frames::ip_packet(src, dst, 6, &tcp, frames::Ip4::default());
        let mut edge = r13_edge(|x| {
            x.carry = Some(Carried {
                carry: Carry::Overlap(256, false),
                every: 1,
            });
        });
        let _ = edge.carry_in(5, frames::ethernet([2; 6], [1; 6], &packet));
        assert_eq!(edge.logs()[0].overlap6, vec![(5, 8, 8 + 1200)]);
    }

    #[test]
    fn a_lose_drops_the_connections_frames_in_its_windows_only() {
        let mut edge = r13_edge(|x| {
            x.lose = Some(Lose {
                way: Some(Direction::Out),
                after_us: 100,
                len_us: 50,
                gap_us: 25,
                count: 2,
            });
        });
        // The handshake is never lost (18102671 ours>lwip: the SYN,ACKs of a
        // listener lost for 37 s, it went back to LISTEN): the first frame
        // with data, at 1000, starts the clock: losses over [1100, 1150)
        // and [1175, 1225), the stack under test's only.
        let mut syn = r13_frame(Direction::Out, 0, 0, flag::SYN, 100, None, 0);
        assert!(!edge.outbound(Direction::Out, 0, &mut syn));
        let lost: Vec<bool> = [1000, 1099, 1100, 1149, 1150, 1175, 1224, 1225, 5000]
            .into_iter()
            .map(|now| {
                let mut f = r13_frame(Direction::Out, 1, 1, flag::ACK, 100, None, 10);
                edge.outbound(Direction::Out, now, &mut f)
            })
            .collect();
        assert_eq!(
            lost,
            vec![false, false, true, true, false, true, true, false, false]
        );
        let mut f = r13_frame(Direction::In, 1, 1, flag::ACK, 100, None, 0);
        assert!(!edge.outbound(Direction::In, 1120, &mut f));
        assert_eq!(edge.logs()[0].lost, 4);
    }

    #[test]
    fn at_most_overlap_max_segments_go_as_overlapping_fragments() {
        let mut edge = r13_edge(|x| {
            x.carry = Some(Carried {
                carry: Carry::Overlap(256, true),
                every: 1,
            });
        });
        let src: std::net::IpAddr = "10.0.0.2".parse().unwrap();
        let dst: std::net::IpAddr = "10.0.0.1".parse().unwrap();
        let carried: Vec<usize> = (0..OVERLAP_MAX as u32 + 2)
            .map(|k| {
                let seg = frames::Seg {
                    sport: 2,
                    dport: 1,
                    seq: 7 + 1200 * k,
                    ack: 9,
                    flags: flag::ACK,
                    window: 100,
                    payload: vec![1; 1200],
                    ..frames::Seg::default()
                };
                let tcp = frames::tcp(src, dst, &seg);
                let packet = frames::ip_packet(src, dst, 6, &tcp, frames::Ip4::default());
                edge.carry_in(0, frames::ethernet([2; 6], [1; 6], &packet))
                    .len()
            })
            .collect();
        let mut want = vec![6; OVERLAP_MAX];
        want.extend([1, 1]);
        assert_eq!(carried, want);
    }

    #[test]
    fn a_shrink_ends_two_seconds_after_its_first_cut() {
        // DST round 13, 18007290 (ours>ours): a zero window on 37 ACKs; the
        // sender's probes at 1, 2, 4 ... 60 s each drew one of them, so the
        // window stayed shut for half an hour. The run ends 2 s after its
        // first cut, whatever its count.
        let mut edge = r13_edge(|x| {
            x.shrink = Some(Shrink {
                from: 1,
                count: 40,
                to: ShrinkTo::Zero,
            });
        });
        let windows: Vec<u16> = [0, 1_000_000, 1_999_999, 2_000_000, 64_000_000]
            .into_iter()
            .map(|now| {
                let mut f = r13_frame(Direction::In, 100, 500, flag::ACK, 4000, None, 0);
                edge.outbound(Direction::In, now, &mut f);
                window_of(&f)
            })
            .collect();
        assert_eq!(windows, vec![0, 0, 0, 4000, 4000]);
    }

    #[test]
    fn carry_in_does_not_inflate_packets_past_link_mtu() {
        for (src_s, dst_s, carry) in [
            ("10.0.0.2", "10.0.0.1", Carry::RouterAlert),
            ("10.0.0.2", "10.0.0.1", Carry::V4Options(4, false)),
            ("fd00::2", "fd00::1", Carry::RouterAlert),
        ] {
            let src: std::net::IpAddr = src_s.parse().unwrap();
            let dst: std::net::IpAddr = dst_s.parse().unwrap();
            let v6 = src.is_ipv6();
            let mtu = 1500u16;
            let ip_hdr = if v6 { 40 } else { 20 };
            let full_payload = usize::from(mtu) - ip_hdr - 20;
            let make_frame = |payload_len: usize| {
                let seg = frames::Seg {
                    sport: 2,
                    dport: 1,
                    seq: 7,
                    ack: 9,
                    flags: flag::ACK,
                    window: 100,
                    payload: vec![1; payload_len],
                    ..frames::Seg::default()
                };
                let tcp = frames::tcp(src, dst, &seg);
                let packet = frames::ip_packet(src, dst, 6, &tcp, frames::Ip4::default());
                frames::ethernet([2; 6], [1; 6], &packet)
            };
            let mut s =
                crate::dst::plan::generate(1, 0, &crate::dst::plan::DrawSettings::from_env());
            s.mtu = mtu;
            s.conns.truncate(1);
            s.conns[0].v6 = v6;
            s.conns[0].subject_port = 1;
            s.conns[0].peer_port = 2;
            s.conns[0].extra.carry = Some(Carried { carry, every: 1 });
            let mut edge = Edge::new(&s);
            let full = make_frame(full_payload);
            let carried_full = edge.carry_in(0, full.clone());
            assert_eq!(carried_full.len(), 1);
            assert!(
                frames::ip_of(&carried_full[0]).len() <= usize::from(mtu),
                "carry {carry:?} must not exceed link MTU {mtu}"
            );
            assert_eq!(carried_full[0], full);
            // Control: a smaller segment with room for the header is still carried.
            let small = make_frame(200);
            let carried_small = edge.carry_in(1, small.clone());
            assert_eq!(carried_small.len(), 1);
            assert!(frames::ip_of(&carried_small[0]).len() > frames::ip_of(&small).len());
            assert!(frames::ip_of(&carried_small[0]).len() <= usize::from(mtu));
        }
    }
}
