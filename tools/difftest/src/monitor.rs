//! The rules on every frame.
//!
//! Rules checked on every frame a run put on the link, for whichever stack
//! sent it, each by the RFC text that requires it. The monitor reads the
//! run's log after the run: frames as each side sent them, and as the link
//! delivered them to the other side.

use std::collections::BTreeMap;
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

/// What a sender sent before its first acknowledgment: the initial-window
/// rules' numbers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FirstWindow {
    /// Segments of new data.
    pub segments: u64,
    /// Octets of new data.
    pub octets: u64,
    /// How many times the sender sent its SYN or SYN,ACK again.
    pub syn_resends: u32,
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
    /// For the initial-window rules: what the sender sent first.
    pub first_window: Option<FirstWindow>,
}

impl Violation {
    /// A violation with no initial-window numbers.
    #[must_use]
    pub const fn new(rule: &'static str, sender: Direction, time_us: i64, detail: String) -> Self {
        Self {
            rule,
            sender,
            time_us,
            detail,
            first_window: None,
        }
    }

    /// Whether the rule is an RFC requirement (else a divergence worth a
    /// look, as a FIN held back for a retransmission timeout).
    #[must_use]
    pub fn must(&self) -> bool {
        !matches!(
            self.rule,
            "fin-ack-delay"
                | "idle-restart-window"
                | "mss-floor"
                | "slow"
                | "initial-window-unknown-smss"
                | "loss-window-inferred"
                | "not-exercised"
                | "probe-octet"
                | "not-applicable"
                | "told"
                | "short-buffer"
                | "read-after-end"
        )
    }
}

/// The fewest octets of data and options Linux puts in a full-sized segment.
///
/// Whatever the peer's MSS (`tcp_min_snd_mss`, default 48,
/// `net/ipv4/tcp_output.c` `__tcp_mtu_to_mss`; the floor against the
/// small-MSS resource attacks of CVE-2019-11479). RFC 9293 3.7.1 has no
/// floor: a segment within it over a smaller MSS is a note, `mss-floor`.
pub const MIN_SND_MSS: u64 = 48;

/// The most segments the initial window may hold for an SMSS of `smss`.
///
/// RFC 5681 section 3.1, equation (1): "If SMSS > 2190 bytes: IW = 2 *
/// SMSS bytes and MUST NOT be more than 2 segments", 3 above 1095, else 4.
#[must_use]
pub const fn iw_segments(smss: u64) -> u64 {
    if smss > 2190 {
        2
    } else if smss > 1095 {
        3
    } else {
        4
    }
}

/// RFC 5681 section 3.1, equation (1): the initial window in octets for
/// an SMSS of `smss`.
#[must_use]
pub const fn initial_window(smss: u64) -> u64 {
    iw_segments(smss) * smss
}

/// The most octets any SMSS in `lo..=hi` lets the initial window hold.
/// `initial_window` is not monotonic (3 * 1096 < 4 * 1095), so each
/// band's top is a candidate.
#[must_use]
pub fn initial_window_max(lo: u64, hi: u64) -> u64 {
    [hi, hi.min(2190), hi.min(1095)]
        .into_iter()
        .filter(|s| *s >= lo)
        .map(initial_window)
        .max()
        .unwrap_or(0)
}

const fn seq_lt(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) < 0
}

const fn seq_le(a: u32, b: u32) -> bool {
    a == b || seq_lt(a, b)
}

type Key = (IpAddr, u16, IpAddr, u16);

/// One side of a connection, as the wire shows it.
/// In-order data delivered to one side and waiting for its ACK.
#[derive(Clone, Copy)]
struct OwedAck {
    at: i64,
    end: u32,
    fin: bool,
    from_ooo: bool,
}

impl OwedAck {
    const fn new(at: i64, end: u32, fin: bool, from_ooo: bool) -> Self {
        Self {
            at,
            end,
            fin,
            from_ooo,
        }
    }
}

#[derive(Default)]
struct Side {
    syn: Option<wire::TcpOptions>,
    isn: Option<u32>,
    snd_max: Option<u32>,
    fin: Option<u32>,
    last_ack: Option<u32>,
    last_tsval: Option<u32>,
    reset: bool,
    /// The earliest delivery of each timestamp value from the peer.
    heard_tsvals: BTreeMap<u32, i64>,
    /// The timestamp this side last echoed, with its earliest delivery time.
    echoed_timestamp: Option<(u32, i64)>,
    /// A window update may have refreshed TS.Recent before the receiver echoed it.
    window_timestamp: Option<(u32, i64)>,
    heard_right_edge: Option<u32>,
    heard_end: Option<u32>,
    heard_una: Option<u32>,
    /// Data delivered out of order: (start, end).
    ooo: Vec<(u32, u32)>,
    /// Which stack this side is.
    who: Option<Direction>,
    /// In-order data delivered, waiting for this side's ACK.
    owed_acks: Vec<OwedAck>,
    /// The sequence number of a FIN delivered, not yet in order.
    heard_fin: Option<u32>,
    /// The right edge this side last offered its peer.
    own_right_edge: Option<u32>,
    /// Sends of each starting sequence number: times, and the
    /// [`Side::generation`] each went in.
    sends: BTreeMap<u32, Vec<(i64, u32)>>,
    /// The send window as RFC 9293 section 3.10.7.4 keeps it from the
    /// segments delivered to this side: SND.WL1, SND.WL2 and the right
    /// edge SND.UNA + SND.WND of the segment that last set it.
    wl: Option<(u32, u32, u32)>,
    /// The right edge of the latest segment delivered to this side whose
    /// ACK lay in SND.UNA..=SND.MAX (any SEG.SEQ): the update as Linux
    /// takes it, so a stack that takes either is never flagged.
    latest_edge: Option<u32>,
    /// Segments delivered to this side so far, and that count when this
    /// side last sent.
    heard_count: u64,
    heard_at_send: u64,
    /// When this side last sent a segment, and last had one delivered.
    last_sent_us: Option<i64>,
    last_heard_us: Option<i64>,
    /// After a retransmission by the timer, the data octets sent since,
    /// until an ACK of new data; whether it was flagged; and whether the
    /// wire identifies the timer (else the 50 ms heuristic inferred it).
    loss_window: Option<(u64, bool, bool)>,
    /// The data segments counted in the open loss window: (SEG.SEQ, octets).
    loss_segments: Vec<(u32, u64)>,
    /// Each starting sequence number's first send: the segments delivered
    /// to this side by then, and the segment's end.
    first_sent: BTreeMap<u32, (u64, u32)>,
    /// Whether nothing this side sent has been acknowledged yet.
    initial_open: bool,
    /// The least SMSS a Packet Too Big delivered to this side during its
    /// initial flight leaves room for (its MTU less the IP and TCP
    /// headers and 40 octets of options).
    initial_ptb_smss: Option<u64>,
    /// A resend from the first data octet during the initial flight: when
    /// it went and where its last segment ended. A resend split over
    /// segments at one instant (a lowered MSS) is one resend.
    first_resend: Option<(i64, u32)>,
    /// How many times this side sent its SYN or SYN,ACK again without a
    /// new request.
    syn_resends: u32,
    /// The ACK number that answers the latest delivered SYN without ACK.
    syn_reply_ack: Option<u32>,
    /// How many SYNs delivered with that ACK are still unanswered.
    syn_replies_owed: u32,
    /// The flags of the last SYN this side sent.
    syn_flags: u8,
    /// The segments carrying new data sent into an open window while
    /// `initial_open`: when, their new octets, the duplicate ACKs heard
    /// before each, and whether it was a resend from the first data octet
    /// (old octets and new in one segment: no further segment).
    initial_flight: Vec<(i64, u64, u64, bool)>,
    /// The largest window delivered to this side (`MAX.SND.WND`, RFC 5961 5.2).
    max_heard_window: u32,
    /// Data a receiver may discard: delivered with an ACK below
    /// `SND.UNA - MAX.SND.WND` (RFC 5961 5.2, which RFC 9293 3.10.7.4 says SHOULD be
    /// done), or without a Timestamps option once timestamps were negotiated (RFC 7323
    /// 3.2: SHOULD be dropped). No ACK is owed for it; an ACK that covers
    /// it shows the receiver took it after all: (start, end, FIN).
    maybe: Vec<(u32, u32, bool)>,
    /// Duplicate ACKs (RFC 5681 2: no data, no SYN or FIN, the ACK not
    /// moving) heard while `initial_open` and data was outstanding: each
    /// of the first two lets one more new segment go (RFC 3042 Limited
    /// Transmit, which RFC 5681 3.2 says SHOULD be used).
    initial_dupacks: u64,
    /// The largest data segment this side sent, and the peer's MSS (or
    /// the default without one): the sender's SMSS lies between them.
    largest: u64,
    peer_mss: u64,
    /// The furthest right edge of the segments delivered at one instant
    /// that could set the send window: a sender takes each segment's
    /// window as it processes it and may send between them.
    instant_edge: Option<(i64, u32)>,
    /// Moves when an ACK of new data or a wider window is delivered, a
    /// Packet Too Big for this side's segment, or a zero-window probe is
    /// left out as an answer to a segment just delivered: a retransmission series
    /// restarts (RFC 6298 section 5.3 restarts the timer; a window that
    /// opens ends the zero-window probes; the resend at a lowered path MTU
    /// is no timer's).
    generation: u32,
    /// When this side last sent data (new or again).
    last_data_at: Option<i64>,
    /// Round 12: the data sent after an idle time with nothing
    /// outstanding, until an ACK of new data (RFC 5681 4.1).
    idle_flight: Option<IdleFlight>,
    /// The ISNs and options of this side's SYNs before its latest one with
    /// a new ISN (SYN,ACKs answering forged or replayed SYNs): the other
    /// side may still be on one of those connections.
    before: Vec<(u32, wire::TcpOptions)>,
    /// The `TSval` of a SYN of this side on its ISN that carried a `TSopt`
    /// (a crossed SYN may, and its `SYN,ACK` not: RFC 7323 3.2 lets the
    /// other side send `TSopt`).
    syn_tsval: Option<u32>,
    /// The highest right edge of the SACK blocks delivered to this side.
    heard_sack_edge: Option<u32>,
    /// Pure duplicate ACKs delivered to this side since its SND.UNA last
    /// moved (RFC 5681 2).
    dupacks: u32,
    /// The right edge of the last segment delivered to this side with an
    /// ACK at or past SND.UNA, whatever its other checks: the window a
    /// stack that takes every such update (no PAWS, no SND.WL1/WL2 test)
    /// holds.
    last_heard_edge: Option<u32>,
}

/// The data a side sent after an idle time (RFC 5681 4.1 restart window).
#[derive(Debug, Clone, Copy)]
struct IdleFlight {
    /// When the first segment went and how long the side had been idle.
    start: i64,
    idle_us: i64,
    /// `Side::generation` then: an ACK of new data ends the flight.
    generation: u32,
    segments: u64,
    octets: u64,
    flagged: bool,
}

/// The idle time after which the restart window is judged: longer than
/// any retransmission timeout of the draws' paths (RFC 6298 2.4's 1 s
/// floor, with room for a path's variance).
pub const IDLE_RESTART_US: i64 = 2_000_000;

/// A side's send window at the end of a log ([`Monitor::send_window`]).
#[derive(Debug, Clone, Copy)]
pub struct SendWindow {
    /// SND.UNA.
    pub una: u32,
    /// When the side last sent.
    pub last_sent_us: Option<i64>,
    /// Whether the window is zero (right edge at SND.UNA).
    pub zero: bool,
}

/// The rules' state over a run.
#[derive(Default)]
pub struct Monitor {
    sides: BTreeMap<Key, Side>,
    /// The link address each side sends from: the stack under test's
    /// (`Out`) and the peer's (`In`), from the first frame each sent.
    macs: [Option<[u8; 6]>; 2],
    /// What broke, in order.
    pub violations: Vec<Violation>,
    /// Deliveries the receiver may drop whole, (time, source port,
    /// destination port, sequence number): segments carried in
    /// overlapping fragments (round 13). Their data is owed no ACK.
    pub may_drop: Vec<(i64, u16, u16, u32)>,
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
fn take(side: &mut Side, now: i64, start: u32, data_end: u32, fin: bool) {
    take_bounded(side, now, start, data_end, fin, true);
}

/// [`take`], trimming to the window offered only when `bounded`.
fn take_bounded(
    side: &mut Side,
    now: i64,
    start: u32,
    mut data_end: u32,
    mut fin: bool,
    bounded: bool,
) {
    if bounded
        && let Some(edge) = side.own_right_edge
        && seq_lt(edge, data_end)
    {
        // Past the window offered: RFC 9293 3.10.7.4 lets the receiver
        // trim it ("one could ... trim"), or keep it.
        let cut = if seq_lt(edge, start) { start } else { edge };
        side.maybe.push((cut, data_end, fin));
        data_end = edge;
        fin = false;
    } else if bounded && fin && side.own_right_edge == Some(data_end) {
        // The FIN's sequence number is the right edge offered: outside the
        // window (RCV.NXT + RCV.WND), so the receiver may trim it (RFC 9293
        // 3.10.7.4) and owes no ACK for it; one that covers it shows the
        // receiver took it after all.
        side.maybe.push((data_end, data_end, true));
        fin = false;
    }
    if seq_lt(start, data_end) {
        side.ooo.push((start, data_end));
    }
    if fin {
        side.heard_fin = Some(data_end);
    }
    let before = side.heard_end;
    let direct = before
        .filter(|&b| seq_le(start, b) && seq_lt(b, data_end))
        .map(|_| data_end);
    let mut grew = true;
    while grew {
        grew = false;
        let Some(mut h) = side.heard_end else { return };
        let mut i = 0;
        while i < side.ooo.len() {
            let (s, e) = side.ooo[i];
            if seq_le(s, h) {
                // Against the end as it grows in this pass, so a shorter
                // range taken after a longer one never moves it back.
                if seq_lt(h, e) {
                    h = e;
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
        if let Some(d) = direct
            && seq_lt(d, h)
        {
            side.owed_acks.push(OwedAck::new(now, d, false, false));
            side.owed_acks.push(OwedAck::new(now, h, false, true));
        } else {
            side.owed_acks
                .push(OwedAck::new(now, h, false, direct.is_none()));
        }
    }
    if let (Some(f), Some(h)) = (side.heard_fin, side.heard_end)
        && f == h
    {
        side.heard_end = Some(h.wrapping_add(1));
        side.heard_fin = None;
        side.owed_acks
            .push(OwedAck::new(now, h.wrapping_add(1), true, !fin));
    }
}

/// Whether a segment of `side`'s initial flight starting at `seq` is a
/// resend from the first data octet (ISN + 1). Nothing is acknowledged while
/// the flight is open, so such a resend that carries new octets covers every
/// earlier segment: still one segment in flight (Linux collapses such a
/// resend, `tcp_retrans_try_collapse`).
fn from_first_octet(side: &Side, seq: u32) -> bool {
    !side.initial_flight.is_empty() && side.isn.is_some_and(|isn| seq_le(seq, isn.wrapping_add(1)))
}

const PAWS_IDLE_US: i64 = 24 * 24 * 60 * 60 * 1_000_000;

/// RFC 7323 sections 4.3, 5.3 and 5.5. An observed echo establishes a
/// timestamp the receiver has already recorded. Use its earliest possible
/// delivery to bound how long that observation can support a PAWS rejection.
fn stale_timestamp(side: &mut Side, now: i64, t: &Tcp, peer: Option<&wire::TcpOptions>) -> bool {
    let Some((val, _)) = t.options.timestamps else {
        return false;
    };
    side.heard_tsvals.entry(val).or_insert(now);
    let negotiated = side.syn.as_ref().is_some_and(|o| o.timestamps.is_some())
        && peer.is_some_and(|o| o.timestamps.is_some());
    negotiated
        && t.flags & (flag::SYN | flag::RST) == 0
        && (side.echoed_timestamp.is_some_and(|(echo, heard)| {
            now - heard <= PAWS_IDLE_US && (1..(1 << 31)).contains(&echo.wrapping_sub(val))
        }) || side.window_timestamp.is_some_and(|(recent, delivered)| {
            now - delivered <= PAWS_IDLE_US && (1..(1 << 31)).contains(&recent.wrapping_sub(val))
        }))
}

/// The window update of RFC 9293 3.10.7.4 on `side`, for an ACK in
/// SND.UNA..=SND.NXT whose right edge is `edge`. Only a segment `sure` to
/// be acceptable (at RCV.NXT) may move an edge left; any other only widens
/// it, so the monitor never holds the sender to a window it may have
/// dropped.
fn update_window(
    side: &mut Side,
    now: i64,
    at_next: bool,
    t: &Tcp,
    edge: u32,
    peer: Option<&wire::TcpOptions>,
) {
    let mut sure = at_next;
    if at_next
        && side.syn.as_ref().is_some_and(|o| o.timestamps.is_some())
        && peer.is_some_and(|o| o.timestamps.is_some())
        && let Some((val, _)) = t.options.timestamps
    {
        // The previous ACK may have refreshed TS.Recent without an outgoing echo.
        // RFC 7323 sections 4.3 and 5.3.
        sure = side.window_timestamp.is_none_or(|(recent, delivered)| {
            now - delivered > PAWS_IDLE_US || !seq_lt(val, recent)
        });
        if sure && side.last_ack.is_some_and(|last| seq_le(t.seq, last)) {
            side.window_timestamp = Some((val, now));
        }
    }
    if sure || side.latest_edge.is_none_or(|e| seq_lt(e, edge)) {
        side.latest_edge = Some(edge);
    }
    side.instant_edge = Some(match side.instant_edge {
        Some((at, e)) if at == now && seq_lt(edge, e) => (at, e),
        _ => (now, edge),
    });
    let take = match side.wl {
        None => true,
        Some((wl1, wl2, _)) => seq_lt(wl1, t.seq) || (wl1 == t.seq && seq_le(wl2, t.ack)),
    };
    let wider = side.wl.is_none_or(|(_, _, e)| seq_lt(e, edge));
    if take && (sure || wider) {
        side.wl = Some((t.seq, t.ack, edge));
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
        self.flag_first_window(rule, sender, time_us, detail, None);
    }

    fn flag_first_window(
        &mut self,
        rule: &'static str,
        sender: Direction,
        time_us: i64,
        detail: String,
        first_window: Option<FirstWindow>,
    ) {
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
                first_window,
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
            } else if let Packet::Ip(ip) = &frame.packet
                && let Transport::Icmp {
                    kind, code, body, ..
                } = &ip.transport
            {
                self.path_mtu_told(ip.src.is_ipv6(), *kind, *code, body);
            }
        }
        self.owed_at_end(events.last().map_or(0, |e| e.time_us));
        self.initial_window_rules();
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
            // Who sent it: a side may send nothing after its SYN, and what
            // it owes (an ACK) is still its own.
            self.sides.entry(key).or_default().who = Some(who);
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
        // The peer's SYN this segment acknowledges: of the peer's SYNs on
        // these ends (its latest and those before it with other ISNs), the
        // one whose ISN is nearest below the ACK. With it, whether a SYN of
        // the peer's on that ISN carried a TSopt.
        let (peer_syn, peer_syn_ts) = self.sides.get(&reverse(&key)).map_or((None, false), |s| {
            let latest = (s.syn.clone(), s.syn_tsval.is_some());
            match s.isn {
                Some(isn) if t.has(flag::ACK) => s
                    .before
                    .iter()
                    .map(|(old, o)| (*old, (Some(o.clone()), o.timestamps.is_some())))
                    .chain(std::iter::once((isn, latest.clone())))
                    .min_by_key(|(old, _)| t.ack.wrapping_sub(old.wrapping_add(1)))
                    .map_or(latest, |(_, chosen)| chosen),
                _ => latest,
            }
        });
        let own_syn = self.sides.get(&key).and_then(|s| s.syn.clone());
        self.options_rules(
            now,
            who,
            t,
            own_syn.as_ref(),
            peer_syn.as_ref(),
            peer_syn_ts,
        );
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
        let default_mss = if ip.src.is_ipv4() { 536 } else { 1220 };
        let smss = peer_syn
            .as_ref()
            .and_then(|o| o.mss)
            .map_or(default_mss, u64::from);
        self.track_send(now, who, key, t, smss);
    }

    /// RFC 5681 section 3.1 on a data segment `t` this side sent: records
    /// the initial flight (judged at the end of the run, once the largest
    /// segment is known), and checks the loss window after a
    /// retransmission by the timer. `timer` is the monitor's inference: a
    /// resend of the first unacknowledged octet with nothing delivered to
    /// the sender since it last sent, 50 ms or more after its last send
    /// and the last segment it had. `smss` is the peer's MSS, the most the
    /// sender's SMSS can be.
    #[allow(
        clippy::too_many_lines,
        reason = "the initial flight and the loss window of RFC 5681 3.1 together"
    )]
    fn congestion_rules(
        &mut self,
        now: i64,
        who: Direction,
        key: Key,
        t: &Tcp,
        smss: u64,
        timer: bool,
    ) {
        let side = self.sides.entry(key).or_default();
        if t.payload.is_empty() {
            return;
        }
        let len = t.payload.len() as u64;
        let end = t.seq.wrapping_add(t.payload.len() as u32);
        let new = side.snd_max.map_or(0, |m| {
            if seq_lt(m, end) {
                u64::from(end.wrapping_sub(m))
            } else {
                0
            }
        });
        // The window as the sender knows it: a segment into a shut window
        // is a zero-window probe (RFC 9293 3.8.6.1), sent by the probe
        // timer whatever cwnd is; a timer resend into it is no loss.
        let open = [side.wl.map(|(_, _, e)| e), side.latest_edge]
            .into_iter()
            .flatten()
            .any(|e| seq_lt(t.seq, e));
        side.largest = side.largest.max(len);
        side.peer_mss = smss;
        // A retransmission timeout ends the initial flight: the loss
        // window (RFC 5681 3.1) bounds what goes after it. (A resend into a
        // shut window is a zero-window probe, and a resend not at SND.UNA
        // no timeout.)
        if timer
            && len > 0
            && open
            && side.heard_una == Some(t.seq)
            && side.snd_max.is_some_and(|m| seq_lt(t.seq, m))
        {
            side.initial_open = false;
        }
        // The rest of a resend from the first octet, sent at the same
        // instant right after it (fan-out 2026-11-30, 13875141: the timer
        // resends 1448 octets as 1440 and 12 after a lowered MTU, the 12
        // with 4 new octets).
        let split_rest = side
            .first_resend
            .is_some_and(|(at, e)| at == now && e == t.seq);
        if side.initial_open && (from_first_octet(side, t.seq) || split_rest) {
            side.first_resend = Some((now, end));
        }
        if side.initial_open && open && new > 0 {
            let from_first = from_first_octet(side, t.seq) || split_rest;
            side.initial_flight
                .push((now, new, side.initial_dupacks, from_first));
        }
        // RFC 5681 4.1: "a TCP SHOULD set cwnd to no more than RW before
        // beginning transmission if the TCP has not sent data in an
        // interval exceeding the retransmission timeout", RW = min(IW,
        // cwnd).
        if side
            .idle_flight
            .is_some_and(|f| f.generation != side.generation)
        {
            side.idle_flight = None;
        }
        let idle_us = side.last_data_at.map_or(0, |at| now - at);
        if !side.initial_open
            && open
            && new > 0
            && side.idle_flight.is_none()
            && idle_us >= IDLE_RESTART_US
            && side.snd_max.is_some()
            && side.heard_una == side.snd_max
        {
            side.idle_flight = Some(IdleFlight {
                start: now,
                idle_us,
                generation: side.generation,
                segments: 0,
                octets: 0,
                flagged: false,
            });
        }
        side.last_data_at = Some(now);
        let mut restart = None;
        let lo = side.largest.min(smss);
        if let Some(f) = side.idle_flight.as_mut()
            && open
            && new > 0
        {
            f.segments += 1;
            f.octets += new;
            if !f.flagged && f.segments > iw_segments(lo) && f.octets > initial_window_max(lo, smss)
            {
                f.flagged = true;
                restart = Some(*f);
            }
        }
        if let Some(f) = restart {
            self.flag(
                "idle-restart-window",
                who,
                now,
                format!(
                    "{} segments, {} octets of new data sent from {} us, after {} ms with no data sent and all acknowledged, before any was acknowledged: over the restart window RW = min(IW, cwnd) (IW at most {} segments) (RFC 5681 4.1: SHOULD set cwnd to no more than RW)",
                    f.segments,
                    f.octets,
                    f.start,
                    f.idle_us / 1000,
                    iw_segments(lo),
                ),
            );
        }
        let side = self.sides.entry(key).or_default();
        let first = side.first_sent.get(&t.seq).copied();
        side.first_sent
            .entry(t.seq)
            .or_insert((side.heard_count, end));
        let retransmission = side.snd_max.is_some_and(|m| seq_lt(t.seq, m));
        // Another resend of the segment at SND.UNA while a loss window is
        // open is the timer again (backed off): a new loss window.
        let again = side.loss_window.is_some() && len > 0;
        if (timer || again) && retransmission && open && side.heard_una == Some(t.seq) {
            // The wire identifies the timer when nothing was delivered to
            // the sender since this segment first went (no ACK could have
            // set off a fast retransmit, RFC 5681 3.2, or RFC 6675 and RFC
            // 8985 loss detection) and data past it was sent (so it is no
            // tail loss probe, RFC 8985 7.3, which resends the last
            // segment).
            let identified = side.loss_window.is_some_and(|(_, _, i)| i)
                || first.is_some_and(|(heard, first_end)| {
                    heard == side.heard_count && side.snd_max.is_some_and(|m| seq_lt(first_end, m))
                });
            side.loss_window = Some((0, false, identified));
            side.loss_segments.clear();
        }
        if let Some((sent, flagged, identified)) = side.loss_window {
            side.loss_segments.push((t.seq, len));
            let total = sent + len;
            // Under Linux's floor a full-sized segment is the floor's.
            let smss = smss.max(MIN_SND_MSS);
            side.loss_window = Some((total, flagged || total > smss, identified));
            if !flagged && total > smss {
                let detail = format!(
                    "{total} octets of data sent after a retransmission timeout, before any new data was acknowledged: over LW = 1 SMSS (at most the peer's MSS, {smss}) (RFC 5681 3.1: \"upon a timeout cwnd MUST be set to no more than the loss window, LW, which equals 1 full-sized segment\")"
                );
                if identified {
                    self.flag(
                        "loss-window",
                        who,
                        now,
                        format!("{detail}; timer identified: nothing was delivered to the sender between the resent segment's first send and its resend, and data past it had been sent, so no ACK and no tail loss probe sent it"),
                    );
                } else {
                    self.flag(
                        "loss-window-inferred",
                        who,
                        now,
                        format!("{detail}; timer inferred by the monitor's 50 ms wire heuristic (the resend came 50 ms or more after the sender's last send and the last segment delivered to it, with nothing delivered between), not identified: a segment had been delivered since the resent one first went, or nothing past it was sent"),
                    );
                }
            }
        }
    }

    /// RFC 5681 section 3.1 on each side's initial flight, the data sent
    /// before any was acknowledged: "MUST NOT be more than" 2, 3 or 4
    /// segments by SMSS, and IW = that many SMSS octets. The sender's SMSS
    /// is known when its largest segment equals the peer's MSS (the most
    /// it may be). Zero-window probes are not counted. Otherwise it lies between the two, and only what no
    /// SMSS there allows is a MUST failure; what only the peer's MSS would
    /// forbid is a note.
    #[allow(
        clippy::too_many_lines,
        reason = "the initial-window rules of RFC 5681 3.1 together"
    )]
    fn initial_window_rules(&mut self) {
        let mut found = Vec::new();
        for (key, side) in &self.sides {
            let Some(who) = side.who else { continue };
            if side.initial_flight.is_empty() {
                continue;
            }
            // A segment over the peer's MSS is the "mss" rule's; SMSS may
            // be no more than the peer's MSS (RFC 9293 3.7.1), so the
            // initial window is judged at that.
            // Under Linux's floor, SMSS is the floor's (MIN_SND_MSS).
            let hi = if side.peer_mss < MIN_SND_MSS && side.largest <= MIN_SND_MSS {
                side.peer_mss.max(side.largest)
            } else {
                side.peer_mss
            };
            let over = side.largest > hi;
            let lo = side.largest.min(hi);
            let exact = lo == hi;
            let smss = if over {
                format!("SMSS of at most the peer's MSS {hi} (its segments exceed it)")
            } else if exact {
                format!("SMSS {lo} (its largest segment, equal to the peer's MSS)")
            } else {
                format!("SMSS between {lo} (its largest segment) and {hi} (the peer's MSS)")
            };
            // A Packet Too Big during the initial flight lowers SMSS
            // (RFC 8201 4, RFC 1191 3): what goes after it may follow the
            // initial window of the lower SMSS (2, 3 or 4 segments by
            // SMSS, RFC 5681 3.1). Fan-out 2026-11-30, 13820285: 229, 42
            // and 1460 octets at SMSS 1460, a Packet Too Big of 1000, then
            // a fourth segment of 960.
            let first_window = FirstWindow {
                segments: side.initial_flight.iter().filter(|f| !f.3).count() as u64,
                octets: side.initial_flight.iter().map(|f| f.1).sum(),
                syn_resends: side.syn_resends,
            };
            let max_segments = iw_segments(lo).max(side.initial_ptb_smss.map_or(0, iw_segments));
            let max_octets = initial_window_max(lo, hi);
            let mut octets = 0;
            let (mut over_segments, mut over_octets, mut over_peer) = (None, None, None);
            let mut count = 0;
            for (at, new, dupacks, from_first) in &side.initial_flight {
                if !from_first {
                    count += 1;
                }
                octets += new;
                let limited = (*dupacks).min(2);
                if over_segments.is_none() && count > max_segments + limited {
                    over_segments = Some((*at, count));
                }
                if over_octets.is_none() && octets > max_octets + limited * hi {
                    over_octets = Some((*at, octets));
                }
                if over_peer.is_none() && (count > iw_segments(hi) || octets > initial_window(hi)) {
                    over_peer = Some((*at, count, octets));
                }
            }
            if let Some((at, count)) = over_segments {
                found.push((who, key.1, at, first_window, "initial-window-segments", format!(
                    "{count} segments of new data sent before any was acknowledged, for an {smss}: over the {max_segments} RFC 5681 3.1 allows (\"MUST NOT be more than {max_segments} segments\")"
                )));
            }
            if let Some((at, octets)) = over_octets {
                found.push((who, key.1, at, first_window, "initial-window", format!(
                    "{octets} octets of data sent before any was acknowledged, for an {smss}: over IW = {max_octets} (RFC 5681 3.1 MUST: 2, 3 or 4 SMSS by SMSS)"
                )));
            }
            // RFC 5681 section 3.1: "if the SYN or SYN/ACK is lost, the
            // initial window used by a sender after a correctly
            // transmitted SYN MUST be one segment consisting of at most
            // SMSS bytes." A side that sent its SYN again took the first
            // as lost; the segment's size is the "mss" rule's.
            if side.syn_resends > 0
                && let Some((at, ..)) = side
                    .initial_flight
                    .iter()
                    .skip(1)
                    .find(|(_, _, dupacks, from_first)| *dupacks == 0 && !from_first)
            {
                found.push((who, key.1, *at, first_window, "initial-window-syn-lost", format!(
                    "{} segments of new data sent before any was acknowledged, after this side retried its handshake (SYN resends: {}): over the one segment RFC 5681 3.1 allows (\"if the SYN or SYN/ACK is lost, the initial window used by a sender after a correctly transmitted SYN MUST be one segment consisting of at most SMSS bytes\")",
                    side.initial_flight.iter().filter(|f| !f.3).count(),
                    side.syn_resends
                )));
            }
            if !exact
                && over_segments.is_none()
                && over_octets.is_none()
                && let Some((at, count, octets)) = over_peer
            {
                found.push((who, key.1, at, first_window, "initial-window-unknown-smss", format!(
                    "{count} segments, {octets} octets sent before any was acknowledged: within RFC 5681 3.1 for some {smss}, over it if SMSS were the peer's MSS {hi} ({} segments, IW {}); the sender's SMSS is not known",
                    iw_segments(hi),
                    initial_window(hi)
                )));
            }
        }
        found.sort_by_key(|f| f.2);
        for (who, port, at, first_window, rule, detail) in found {
            self.flag_first_window(
                rule,
                who,
                at,
                format!("port {port}: {detail}"),
                Some(first_window),
            );
        }
    }

    fn sent_syn(&mut self, key: Key, t: &Tcp) {
        let side = self.sides.entry(key).or_default();
        let solicited =
            t.has(flag::ACK) && side.syn_reply_ack == Some(t.ack) && side.syn_replies_owed > 0;
        if solicited {
            side.syn_replies_owed -= 1;
        }
        if side.syn_replies_owed == 0 || !t.has(flag::ACK) {
            side.syn_reply_ack = None;
            side.syn_replies_owed = 0;
        }
        let resent = side.isn == Some(t.seq)
            && side.syn.is_some()
            && side.syn_flags == t.flags & flag::ACK
            && !solicited;
        // A new ISN is a new connection on the same ends; a passive side's
        // first SYN,ACK keeps what it heard of the peer's SYN.
        if side.isn.is_some_and(|isn| isn != t.seq) {
            // What it heard of the peer's timestamps stays echoable (the
            // peer's SYN may have come just before this new SYN,ACK).
            let heard = std::mem::take(&mut side.heard_tsvals);
            let mut before = std::mem::take(&mut side.before);
            before.extend(side.isn.zip(side.syn.take()));
            *side = Side::default();
            side.heard_tsvals = heard;
            side.before = before;
            // A SYN,ACK answers a SYN it heard: RCV.NXT is its ACK (a
            // listener that lost its half-open row to an ICMP error and
            // answers the resent SYN anew is in SYN-RECEIVED, 2011879).
            if t.has(flag::ACK) {
                side.heard_end = Some(t.ack);
            }
        } else if solicited && side.heard_end != Some(t.ack) {
            // The same ISN answering another SYN it heard (a listener back
            // in LISTEN whose ISN clock had not moved, 12003894): RCV.NXT
            // is this SYN,ACK's ACK, and the ACKs before it were another
            // connection's.
            side.heard_end = Some(t.ack);
            side.ooo.clear();
            side.last_ack = None;
        }
        side.syn_resends += u32::from(resent);
        side.syn_flags = t.flags & flag::ACK;
        side.syn = Some(t.options.clone());
        if side.syn_tsval.is_none() {
            side.syn_tsval = t.options.timestamps.map(|(v, _)| v);
        }
        side.isn = Some(t.seq);
        side.snd_max = Some(t.seq.wrapping_add(1));
        side.initial_open = true;
        side.initial_flight.clear();
        side.initial_dupacks = 0;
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
        peer_syn_ts: bool,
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
            // RFC 7323 5.2: a RST SHOULD carry TSopt when the segment that
            // caused it did, negotiated or not.
            (false, true, false) if !peer_syn_ts => self.flag(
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
            let floor = (t.payload.len() + t.options_len) as u64 <= MIN_SND_MSS;
            self.flag(
                if floor { "mss-floor" } else { "mss" },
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
            return;
        }
        // The window now: new data (past every octet sent before) must not
        // go past the right edge of the window the peer gave last, by the
        // update rule of section 3.10.7.4 or by the latest acceptable ACK,
        // whichever is further right. "If this happens [the window
        // shrinks], the sender SHOULD NOT send new data (SHLD-15), but
        // SHOULD retransmit normally the old unacknowledged data between
        // SND.UNA and SND.UNA+SND.WND (SHLD-16)" (RFC 9293 3.8.6). Every
        // segment delivered at this instant is a view too: the sender may
        // have sent between them, as Linux does per skb (8003825).
        let views = [
            side.wl.map(|(_, _, e)| e),
            side.latest_edge,
            side.instant_edge
                .filter(|&(at, _)| at == now)
                .map(|(_, e)| e),
        ];
        let Some(now_edge) = views
            .into_iter()
            .flatten()
            .reduce(|a, b| if seq_lt(a, b) { b } else { a })
        else {
            return;
        };
        let new_data = side.snd_max.is_some_and(|m| seq_lt(m, end));
        if !t.payload.is_empty() && new_data && seq_lt(now_edge.wrapping_add(1), end) {
            let detail = format!(
                "new data {}..{} past the right edge {} of the window the peer gave last (RFC 9293 3.8.6 SHLD-15: no new data past a shrunk window; 3.10.7.4: SND.WND, SND.WL1, SND.WL2)",
                t.seq, end, now_edge
            );
            self.flag("window-now", who, now, detail);
        }
    }

    /// Data (or a FIN) this side was owed an acknowledgment for, that
    /// `t.ack` acknowledges only now: late after 0.5 s. A prompt ACK whose SACK
    /// blocks report a hole starting at `t.ack` shows the receiver dropped or
    /// reneged an earlier out-of-order segment (RFC 9293 3.10.7.4 SHOULD hold;
    /// RFC 2018 3, 8).
    fn late_acks(&mut self, now: i64, who: Direction, key: Key, t: &Tcp) {
        let ack = t.ack;
        let side = self.sides.entry(key).or_default();
        if t.options.sack.iter().any(|(l, _)| seq_lt(ack, *l)) {
            side.owed_acks
                .retain(|o| !(o.from_ooo && seq_lt(ack, o.end) && now - o.at <= 500_000));
        }
        let late: Vec<OwedAck> = side
            .owed_acks
            .iter()
            .filter(|o| seq_le(o.end, ack) && now - o.at > 500_000)
            .copied()
            .collect();
        side.owed_acks.retain(|o| seq_lt(ack, o.end));
        for o in late {
            let ms = (now - o.at) / 1000;
            if o.fin {
                let detail = format!(
                    "a FIN delivered (in order from {} us) acknowledged only after {ms} ms, at {}",
                    o.at, o.end
                );
                self.flag("fin-ack-delay", who, now, detail);
            } else {
                let detail = format!(
                    "data up to {} in order from {} us acknowledged only after {ms} ms (RFC 9293 3.8.6.3: less than 0.5 s, MUST-40)",
                    o.end, o.at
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
        if side.heard_end.is_some_and(|end| seq_lt(end, t.ack)) && !side.maybe.is_empty() {
            // The receiver took data RFC 5961 5.2 or PAWS (RFC 7323 5.3)
            // let it discard: the part this ACK covers. A segment that starts
            // at or past it may still have been dropped (300001416998: a
            // reordered segment with a TSval below TS.Recent), so it stays
            // unknown until an ACK covers it.
            let owed = side.owed_acks.len();
            let (taken, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut side.maybe)
                .into_iter()
                .partition(|&(start, _, _)| seq_lt(start, t.ack));
            side.maybe = kept;
            for (start, end, fin) in taken {
                take_bounded(side, now, start, end, fin, false);
            }
            side.owed_acks.truncate(owed);
        }
        let beyond = side.heard_end.is_some_and(|end| seq_lt(end, t.ack));
        let last = side.last_ack;
        let heard = side.heard_end;
        side.last_ack = Some(
            side.last_ack
                .map_or(t.ack, |l| if seq_lt(l, t.ack) { t.ack } else { l }),
        );
        let echo_bad = t.options.timestamps.is_some_and(|(_, echo)| {
            if let Some(&delivered) = side.heard_tsvals.get(&echo) {
                side.echoed_timestamp = Some((echo, delivered));
                false
            } else {
                !side.heard_tsvals.is_empty()
            }
        });
        let tsval_back = match (t.options.timestamps, side.last_tsval) {
            (Some((val, _)), Some(last)) => seq_lt(val, last),
            _ => false,
        };
        if let Some((val, _)) = t.options.timestamps {
            side.last_tsval = Some(val);
        }
        side.who = Some(who);
        self.late_acks(now, who, key, t);
        if back {
            self.flag(
                "ack-backward",
                who,
                now,
                format!("ACK {} below an earlier ACK {last:?}", t.ack),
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

    fn track_send(&mut self, now: i64, who: Direction, key: Key, t: &Tcp, smss: u64) {
        let side = self.sides.entry(key).or_default();
        if t.has(flag::RST) {
            side.reset = true;
            return;
        }
        let quiet = side.heard_count == side.heard_at_send;
        let since_sent = side.last_sent_us.map_or(i64::MAX, |s| now - s);
        let since_heard = side.last_heard_us.map_or(i64::MAX, |h| now - h);
        side.heard_at_send = side.heard_count;
        side.last_sent_us = Some(now);
        self.congestion_rules(
            now,
            who,
            key,
            t,
            smss,
            quiet && since_sent.min(since_heard) >= 50_000,
        );
        let side = self.sides.entry(key).or_default();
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
        // A zero-window probe of the same octet looks the same, but its
        // octet is not acknowledged; a keep-alive's is.
        let keep_alive =
            t.payload.len() <= 1 && side.snd_max == Some(end) && side.heard_una == Some(end);
        // A zero-window probe sent again in answer to a segment just
        // delivered (within 10 ms) is no timer's: the probe timer's backoff
        // (RFC 9293 3.8.6.1 SHLD-30) is judged on the timer's own.
        let shut = [side.wl.map(|(_, _, e)| e), side.latest_edge]
            .into_iter()
            .flatten()
            .all(|e| !seq_lt(t.seq, e));
        let answered = shut
            && side.snd_max.is_some_and(|m| seq_lt(t.seq, m))
            && side.last_heard_us.is_some_and(|h| now - h < 10_000);
        if !t.is_empty() && !keep_alive && !answered {
            let generation = side.generation;
            side.sends.entry(t.seq).or_default().push((now, generation));
        }
        // A probe left out as an answer may as well be the timer's: the
        // series is not judged across it.
        if answered {
            side.generation += 1;
        }
        if !t.is_empty() && !keep_alive && side.snd_max.is_none_or(|m| seq_lt(m, end)) {
            side.snd_max = Some(end);
        }
    }

    #[allow(
        clippy::too_many_lines,
        reason = "the receiver's view of one segment, step by step as RFC 9293 3.10.7.4 takes it"
    )]
    fn delivered(&mut self, now: i64, ip: &wire::Ip, t: &Tcp) {
        // The receiver's view: the key of the receiver's own sends.
        let key = reverse(&key_of(ip, t));
        let sender_syn = self.sides.get(&key_of(ip, t)).and_then(|s| s.syn.clone());
        let may_drop = self.may_drop.contains(&(now, t.sport, t.dport, t.seq));
        let side = self.sides.entry(key).or_default();
        side.heard_count += 1;
        side.last_heard_us = Some(now);
        let rcv_nxt = side.heard_end;
        if t.has(flag::RST) {
            // RFC 9293 3.10.7.4 first check: a RST is taken only inside
            // the window (any in SYN-SENT), and its ACK and window fields
            // are never read.
            let inside = match (rcv_nxt, side.own_right_edge) {
                (Some(nxt), Some(edge)) => {
                    seq_le(nxt, t.seq) && (seq_lt(t.seq, edge) || t.seq == nxt)
                }
                _ => true,
            };
            if inside {
                side.reset = true;
                side.owed_acks.clear();
            }
            return;
        }
        if !t.has(flag::SYN) && side.heard_end.is_none() {
            // No SYN heard yet: the receiver is in SYN-SENT, which drops a
            // segment without SYN or RST (RFC 9293 3.10.7.3 "fifth"), or
            // in LISTEN or CLOSED, which answer it with a reset. Its ACK,
            // window and timestamp are never taken.
            return;
        }
        if t.has(flag::SYN)
            && t.has(flag::ACK)
            && side.heard_end.is_none()
            && side.syn_flags & flag::ACK == 0
            && side.isn.is_some_and(|iss| {
                !(seq_lt(iss, t.ack)
                    && seq_le(t.ack, side.snd_max.unwrap_or_else(|| iss.wrapping_add(1))))
            })
        {
            // SYN-SENT resets a SYN,ACK whose ACK is not acceptable ("If
            // SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset ... and
            // discard the segment", RFC 9293 3.10.7.3 first check): it
            // sets no RCV.NXT and no window (8103519).
            return;
        }
        let unsent = side.snd_max.is_some_and(|m| seq_lt(m, t.ack));
        let advertised_edge = if t.has(flag::ACK) && !t.has(flag::SYN) && !unsent {
            let both = side.syn.as_ref().is_some_and(|o| o.wscale.is_some())
                && sender_syn.as_ref().is_some_and(|o| o.wscale.is_some());
            let shift = sender_syn.as_ref().and_then(|o| o.wscale);
            let edge = t.ack.wrapping_add(scaled(both, shift, t.window));
            // Keep the last offer independently of the PAWS-filtered window.
            if side.heard_una.is_none_or(|una| seq_le(una, t.ack)) {
                side.last_heard_edge = Some(edge);
            }
            Some(edge)
        } else {
            None
        };
        if stale_timestamp(side, now, t, sender_syn.as_ref()) {
            // PAWS (RFC 7323 5.3) by the TSecr this side last sent: the
            // receiver's TS.Recent may be older, so it may take the data.
            if !t.payload.is_empty() {
                let end = t.seq.wrapping_add(t.payload.len() as u32);
                side.maybe.push((t.seq, end, t.has(flag::FIN)));
            }
            return;
        }
        if t.has(flag::SYN) {
            if !t.has(flag::ACK) {
                let ack = t.seq.wrapping_add(1);
                if side.syn_reply_ack == Some(ack) {
                    side.syn_replies_owed += 1;
                } else {
                    side.syn_reply_ack = Some(ack);
                    side.syn_replies_owed = 1;
                }
            }
            // The first SYN heard sets RCV.NXT; a later one (a resend, an
            // old duplicate or a forged SYN) moves nothing the receiver has
            // (RFC 9293 3.10.7.4: answered with an ACK, or a reset).
            if side.heard_end.is_none() {
                side.heard_end = Some(t.seq.wrapping_add(t.len()));
                side.ooo.clear();
                side.heard_fin = None;
            }
        } else if !t.is_empty() && side.heard_end.is_some() {
            let data_end = t.seq.wrapping_add(t.payload.len() as u32);
            // RFC 7323 3.2: with timestamps negotiated, a non-RST segment
            // without TSopt SHOULD be silently dropped.
            let no_stamp = side.syn.as_ref().is_some_and(|o| o.timestamps.is_some())
                && sender_syn.as_ref().is_some_and(|o| o.timestamps.is_some())
                && t.options.timestamps.is_none();
            let too_old = no_stamp
                || may_drop
                || t.has(flag::ACK)
                    && side.max_heard_window > 0
                    && side
                        .heard_una
                        .is_some_and(|una| seq_lt(t.ack, una.wrapping_sub(side.max_heard_window)));
            if too_old {
                side.maybe.push((t.seq, data_end, t.has(flag::FIN)));
            } else {
                take(side, now, t.seq, data_end, t.has(flag::FIN));
            }
        }
        // Only the first SYN,ACK: a later one (a resend, an old duplicate
        // or a replay) reaches a synchronized receiver, which answers it
        // and moves no window (RFC 9293 3.10.7.4 fourth check).
        if t.has(flag::ACK) && t.has(flag::SYN) && !unsent && side.wl.is_none() {
            // SYN-SENT: "SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ, SND.WL2
            // <- SEG.ACK"; a SYN's window is never scaled (RFC 7323 2.2).
            let edge = t.ack.wrapping_add(u32::from(t.window));
            side.wl = Some((t.seq, t.ack, edge));
            side.latest_edge = Some(edge);
            let advanced = side.heard_una.is_none_or(|u| seq_lt(u, t.ack));
            side.heard_una = Some(t.ack);
            if side.heard_right_edge.is_none_or(|e| seq_lt(e, edge)) {
                side.heard_right_edge = Some(edge);
            }
            if advanced {
                // Advancing SND.UNA on a simultaneous-open SYN,ACK samples
                // RTT and restarts the retransmission timer (RFC 6298 5.3).
                side.generation += 1;
            }
        }
        if let Some(edge) = advertised_edge {
            side.max_heard_window = side.max_heard_window.max(edge.wrapping_sub(t.ack));
            let widened = side.heard_right_edge.is_none_or(|e| seq_lt(e, edge));
            if widened {
                side.heard_right_edge = Some(edge);
            }
            let una = side.heard_una;
            let advanced = una.is_none_or(|u| seq_lt(u, t.ack));
            // The third duplicate ACK (RFC 5681 2: data outstanding, no
            // data, no SYN or FIN, the same ACK and window): what is resent next is fast
            // retransmit's (3.2), and a timer series restarts after it
            // (DST round 13, 18008716: 0, 0.85 s on the third, 1.85 s).
            let duplicate = !advanced
                && side.snd_max.is_some_and(|m| seq_lt(t.ack, m))
                && t.payload.is_empty()
                && !t.has(flag::SYN)
                && !t.has(flag::FIN)
                && side.latest_edge == Some(edge);
            let third_dupack = duplicate && {
                side.dupacks += 1;
                side.dupacks == 3
            };
            if advanced {
                side.heard_una = Some(t.ack);
                side.loss_window = None;
                side.dupacks = 0;
            }
            // A window that opens again (past the edge last given) ends a
            // series of zero-window probes as much as a new maximum does.
            let reopened = side.latest_edge.is_some_and(|e| seq_lt(e, edge));
            // New SACK information: what is resent next may be loss
            // recovery's (RFC 6675 5, RFC 8985), not the timer's, and a
            // timer series restarts after it (fan-out 2026-11-30,
            // 13619737: a segment SACKed past a hole, the hole resent at
            // once, the timer's resend 1 s later).
            let sack_edge = t
                .options
                .sack
                .iter()
                .map(|(_, r)| *r)
                .reduce(|a, b| if seq_lt(a, b) { b } else { a });
            let new_sack =
                sack_edge.is_some_and(|r| side.heard_sack_edge.is_none_or(|h| seq_lt(h, r)));
            if new_sack {
                side.heard_sack_edge = sack_edge;
            }
            if advanced || widened || reopened || new_sack || third_dupack {
                side.generation += 1;
            }
            if side
                .isn
                .is_some_and(|isn| seq_lt(isn.wrapping_add(1), t.ack))
            {
                side.initial_open = false;
            } else if side.initial_open
                && !side.initial_flight.is_empty()
                && t.payload.is_empty()
                && !t.has(flag::FIN)
                && !advanced
            {
                side.initial_dupacks += 1;
                // DupThresh: loss recovery (RFC 5681 3.2, RFC 6675 5) sets
                // what may go from here, not the initial window.
                if side.initial_dupacks >= 3 {
                    side.initial_open = false;
                }
            }
            if una.is_none_or(|u| seq_le(u, t.ack)) {
                update_window(
                    side,
                    now,
                    rcv_nxt == Some(t.seq),
                    t,
                    edge,
                    sender_syn.as_ref(),
                );
            }
        }
    }

    /// A Packet Too Big (`ICMPv6` type 2) or Fragmentation Needed (ICMP type
    /// 3 code 4) delivered, quoting a TCP segment longer than the MTU it
    /// names: the sender of that segment resends at once at the lowered
    /// size, and that resend is no timer's. Linux does so
    /// (`tcp_v4_mtu_reduced` and `tcp_v6_mtu_reduced` call
    /// `tcp_simple_retransmit`, which does not back off), and RFC 1191 and
    /// RFC 8201 let the sender retransmit at the new size. A retransmission
    /// series restarts there, and the resend is not taken for a timer's
    /// (no loss window opens). A segment the link refused as too large
    /// never left: it is taken out of the open loss window, so the resend
    /// at the new size is not counted twice.
    fn path_mtu_told(&mut self, v6: bool, kind: u8, code: u8, body: &[u8]) {
        let ptb = (v6 && kind == 2) || (!v6 && kind == 3 && code == 4);
        if !ptb || body.len() < 4 {
            return;
        }
        let mtu = if v6 {
            u32::from_be_bytes([body[0], body[1], body[2], body[3]]) as usize
        } else {
            usize::from(u16::from_be_bytes([body[2], body[3]]))
        };
        let quoted = &body[4..];
        let Some(v) = crate::dst::frames::view(quoted) else {
            return;
        };
        let quoted_len = if v6 {
            40 + usize::from(u16::from_be_bytes([quoted[4], quoted[5]]))
        } else {
            usize::from(u16::from_be_bytes([quoted[2], quoted[3]]))
        };
        let Some(p) = quoted.get(v.header..v.header + 4) else {
            return;
        };
        if v.protocol != 6 || quoted_len <= mtu {
            return;
        }
        let key = (
            v.src,
            u16::from_be_bytes([p[0], p[1]]),
            v.dst,
            u16::from_be_bytes([p[2], p[3]]),
        );
        if let Some(side) = self.sides.get_mut(&key) {
            if side.initial_open {
                let headers = if v6 { 40 + 20 + 40 } else { 20 + 20 + 40 };
                let smss = (mtu as u64).saturating_sub(headers);
                side.initial_ptb_smss = Some(side.initial_ptb_smss.map_or(smss, |m| m.min(smss)));
            }
            side.generation += 1;
            // Something reached the sender: what it sends at once is the
            // notice's resend, not a retransmission timeout's.
            side.heard_count += 1;
            let seq = quoted
                .get(v.header + 4..v.header + 8)
                .map(|b| u32::from_be_bytes([b[0], b[1], b[2], b[3]]));
            if let (Some((sent, flagged, identified)), Some(seq)) = (side.loss_window, seq)
                && let Some(i) = side.loss_segments.iter().position(|(s, _)| *s == seq)
            {
                let (_, len) = side.loss_segments.remove(i);
                side.loss_window = Some((sent.saturating_sub(len), flagged, identified));
            }
        }
    }

    fn owed_at_end(&mut self, end_us: i64) {
        let mut late = Vec::new();
        for (key, side) in &self.sides {
            if side.reset || side.fin.is_some() {
                continue;
            }
            for o in &side.owed_acks {
                if end_us - o.at > 500_000 {
                    late.push((*key, side.who.unwrap_or(Direction::Out), o.at, o.end, o.fin));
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

    /// The connection the side `who` sends on, at the end of the log: its
    /// SND.UNA, when it last sent, and whether its send window is zero by
    /// either view the wire gives: as RFC 9293 section 3.10.7.4 sets it
    /// from the segments delivered to it, or as the last of them offered
    /// (what a stack that takes every update holds).
    #[must_use]
    pub fn send_window(&self, who: Direction) -> Option<SendWindow> {
        self.sides.values().find_map(|s| {
            if s.who != Some(who) || s.reset {
                return None;
            }
            let una = s.heard_una?;
            let shut = |edge: Option<u32>| edge.is_some_and(|e| seq_le(e, una));
            Some(SendWindow {
                una,
                last_sent_us: s.last_sent_us,
                zero: shut(s.wl.map(|w| w.2)) || shut(s.last_heard_edge),
            })
        })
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
            for (seq, sends) in &side.sends {
                // A series ends where an ACK of new data or a wider window
                // came between two sends.
                for series in sends.chunk_by(|a, b| a.1 == b.1) {
                    let times: Vec<i64> = series.iter().map(|s| s.0).collect();
                    if times.len() >= 3 {
                        let gaps: Vec<i64> = times.windows(2).map(|w| w[1] - w[0]).collect();
                        // RFC 6298 2.5: "A maximum value MAY be placed on
                        // RTO provided it is at least 60 seconds."
                        if gaps
                            .windows(2)
                            .any(|g| g[1] * 10 < g[0] * 15 && g[1] < 59_900_000)
                        {
                            out.push((*seq, times));
                        }
                    }
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn syn_packet() -> (Tcp, wire::Ip) {
        let syn = Tcp {
            sport: 1024,
            dport: 80,
            seq: 300,
            ack: 0,
            flags: flag::SYN,
            window: 4096,
            options: wire::TcpOptions::default(),
            options_len: 0,
            payload: Vec::new(),
            checksum_ok: true,
        };
        let ip = wire::Ip {
            src: IpAddr::from([192, 0, 2, 1]),
            dst: IpAddr::from([192, 0, 2, 2]),
            ttl: 64,
            fragment: None,
            dont_fragment: false,
            header_ok: true,
            total_len: 40,
            data_len: 20,
            transport: Transport::Tcp(syn.clone()),
        };
        (syn, ip)
    }

    #[test]
    fn a_segment_over_a_tiny_mss_within_linuxs_48_octet_floor_is_a_note() {
        // Round 11 (a peer's MSS of 1 to 60): Linux sends 48 octets of data
        // and options to an MSS under 48 (tcp_min_snd_mss); over the floor
        // is the MUST failure.
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        let peer = wire::TcpOptions {
            mss: Some(20),
            ..wire::TcpOptions::default()
        };
        let rules = |t: &Tcp| {
            let mut monitor = Monitor::default();
            monitor.mss_rule(0, Direction::Out, &ip, t, Some(&peer));
            monitor
                .violations
                .iter()
                .map(|v| (v.rule, v.must()))
                .collect::<Vec<_>>()
        };
        t.payload = vec![7; 36];
        t.options_len = 12;
        assert_eq!(rules(&t), [("mss-floor", false)]);
        t.payload = vec![7; 48];
        t.options_len = 0;
        assert_eq!(rules(&t), [("mss-floor", false)]);
        t.payload = vec![7; 49];
        assert_eq!(rules(&t), [("mss", true)]);
        t.payload = vec![7; 20];
        assert_eq!(rules(&t), []);
    }

    #[test]
    fn an_initial_window_under_a_tiny_mss_is_judged_at_linuxs_floor() {
        // Round 11, 10000087 (ours>smol): to a peer MSS of 28, three
        // segments of 48 octets: within IW for an SMSS of 48, the floor.
        let flight = |largest: u64| {
            let mut monitor = Monitor::default();
            let (t, ip) = syn_packet();
            let side = Side {
                who: Some(Direction::Out),
                peer_mss: 28,
                largest,
                initial_flight: vec![(0, largest, 0, false); 3],
                ..Side::default()
            };
            monitor.sides.insert(key_of(&ip, &t), side);
            monitor.initial_window_rules();
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        assert!(flight(48).is_empty(), "{:?}", flight(48));
        assert!(flight(49).contains(&"initial-window"));
    }

    #[test]
    fn a_packet_too_big_in_the_initial_flight_lets_the_lower_smss_window_follow() {
        // Fan-out 2026-11-30, 13820285 (ours>ours): 229, 42 and 1460 octets
        // at SMSS 1460; a Packet Too Big of 1000 quoting the 1460; then
        // 960 new octets, the fourth segment, within the initial window of
        // SMSS 960 (4 segments, RFC 5681 3.1).
        let flight = |mtu: Option<u16>| {
            let mut monitor = Monitor::default();
            let (t, ip) = syn_packet();
            let side = Side {
                who: Some(Direction::Out),
                peer_mss: 1460,
                largest: 1460,
                initial_open: true,
                initial_flight: vec![
                    (0, 229, 0, false),
                    (0, 42, 0, false),
                    (0, 1460, 0, false),
                    (1, 960, 0, false),
                ],
                ..Side::default()
            };
            monitor.sides.insert(key_of(&ip, &t), side);
            if let Some(mtu) = mtu {
                let big = Tcp {
                    seq: 571,
                    flags: flag::ACK,
                    ..t
                };
                monitor.path_mtu_told(false, 3, 4, &frag_needed_body(&ip, &big, 1500, mtu));
            }
            monitor.initial_window_rules();
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        assert!(
            flight(None).contains(&"initial-window-segments"),
            "control: {:?}",
            flight(None)
        );
        assert!(flight(Some(1000)).is_empty(), "{:?}", flight(Some(1000)));
    }

    #[test]
    fn a_resend_from_the_first_octet_split_at_one_instant_is_one_resend() {
        // Fan-out 2026-11-30, 13875141 (smol>ours, ours the peer): after its
        // SYN,ACK was lost, one 1448-octet segment (lost); the timer's
        // resend after the MTU fell is 1440 octets and 12 more at the same
        // instant, 8 resent and 4 new: one resend, not a second segment of
        // the initial window (RFC 5681 3.1).
        let (syn, ip) = syn_packet();
        let rules = |rest_at: i64| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.sent_tcp(1_000_000, Direction::Out, &ip, &syn);
            let syn_ack = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 500,
                ack: syn.seq + 1,
                flags: flag::SYN | flag::ACK,
                window: 60_000,
                ..syn.clone()
            };
            let back = wire::Ip {
                src: ip.dst,
                dst: ip.src,
                transport: Transport::Tcp(syn_ack.clone()),
                ..ip.clone()
            };
            monitor.delivered(1_000_100, &back, &syn_ack);
            let data = |offset: u32, len: usize| Tcp {
                seq: syn.seq + 1 + offset,
                ack: 501,
                flags: flag::ACK,
                payload: vec![7; len],
                ..syn.clone()
            };
            monitor.sent_tcp(1_000_200, Direction::Out, &ip, &data(0, 1448));
            // Data from the peer 5 ms before the timer's resend: the
            // monitor cannot tell the resend is the timer's.
            let theirs = Tcp {
                seq: 501,
                flags: flag::ACK,
                payload: vec![1; 100],
                ..syn_ack.clone()
            };
            monitor.delivered(3_995_000, &back, &theirs);
            monitor.sent_tcp(4_000_000, Direction::Out, &ip, &data(0, 1440));
            monitor.sent_tcp(rest_at, Direction::Out, &ip, &data(1440, 12));
            monitor.initial_window_rules();
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        assert!(
            !rules(4_000_000).contains(&"initial-window-syn-lost"),
            "{:?}",
            rules(4_000_000)
        );
        // Control: the same 12 octets sent on their own later are a second
        // segment.
        assert!(
            rules(4_000_100).contains(&"initial-window-syn-lost"),
            "{:?}",
            rules(4_000_100)
        );
    }

    #[test]
    fn a_timer_resend_under_a_tiny_mss_is_judged_at_linuxs_floor() {
        // Round 11, 11009061 (ours>ours): to a peer MSS of 30, the timer
        // resends 36 octets from SND.UNA (48 less a 12-octet TSopt), one
        // segment at Linux's floor; LW is one SMSS (RFC 5681 3.1).
        let (syn, ip) = syn_packet();
        let sender = key_of(&ip, &syn);
        let seg = |seq: u32, len: usize| Tcp {
            seq,
            ack: 501,
            flags: flag::ACK,
            payload: vec![7; len],
            ..syn.clone()
        };
        let loss_window = |resend: usize| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                reverse(&sender),
                Side {
                    syn: Some(wire::TcpOptions {
                        mss: Some(30),
                        ..wire::TcpOptions::default()
                    }),
                    ..Side::default()
                },
            );
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(299),
                    heard_una: Some(1000),
                    latest_edge: Some(100_000),
                    initial_open: false,
                    ..Side::default()
                },
            );
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1000, 36));
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1036, 36));
            monitor.sent_tcp(1_000_000, Direction::Out, &ip, &seg(1000, resend));
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "loss-window")
                .count()
        };
        assert_eq!(loss_window(36), 0);
        assert_eq!(loss_window(49), 1);
    }

    #[test]
    fn two_syn_acks_answering_two_syns_delivered_at_once_are_no_resend() {
        // Round 11, 11002783 (gvisor>ours, port 51229): the stack under
        // test sent its SYN twice at one instant; both arrived, and the
        // peer answered each.
        let (syn, ip) = syn_packet();
        let syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        let server = reverse(&key_of(&ip, &syn));
        let mut monitor = Monitor::default();
        monitor.delivered(0, &ip, &syn);
        monitor.delivered(0, &ip, &syn);
        monitor.sent_syn(server, &syn_ack);
        monitor.sent_syn(server, &syn_ack);
        assert_eq!(monitor.sides[&server].syn_resends, 0);
        monitor.sent_syn(server, &syn_ack);
        assert_eq!(monitor.sides[&server].syn_resends, 1);
    }

    #[test]
    fn a_syn_ack_answering_a_duplicate_syn_does_not_imply_loss() {
        let (syn, ip) = syn_packet();
        let syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        let server = reverse(&key_of(&ip, &syn));
        let mut monitor = Monitor::default();
        monitor.delivered(0, &ip, &syn);
        monitor.sent_syn(server, &syn_ack);
        monitor.delivered(100, &ip, &syn);
        monitor.sent_syn(server, &syn_ack);
        assert_eq!(monitor.sides[&server].syn_resends, 0);

        monitor.sent_syn(server, &syn_ack);
        assert_eq!(monitor.sides[&server].syn_resends, 1);
    }

    /// A Fragmentation Needed for `t` sent by `ip.src`, naming `mtu`.
    fn frag_needed_body(ip: &wire::Ip, t: &Tcp, len: u16, mtu: u16) -> Vec<u8> {
        let (IpAddr::V4(src), IpAddr::V4(dst)) = (ip.src, ip.dst) else {
            unreachable!()
        };
        let mut body = vec![0, 0];
        body.extend_from_slice(&mtu.to_be_bytes());
        let mut quoted = vec![0x45, 0, 0, 0, 0, 0, 0x40, 0, 64, 6, 0, 0];
        quoted[2..4].copy_from_slice(&len.to_be_bytes());
        quoted.extend_from_slice(&src.octets());
        quoted.extend_from_slice(&dst.octets());
        quoted.extend_from_slice(&t.sport.to_be_bytes());
        quoted.extend_from_slice(&t.dport.to_be_bytes());
        quoted.extend_from_slice(&t.seq.to_be_bytes());
        body.extend_from_slice(&quoted);
        body
    }

    #[test]
    fn the_resend_after_a_packet_too_big_is_not_a_flat_backoff() {
        let (mut t, mut ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 1460];
        ip.total_len = 1500;
        let subject = ip.src;
        let sends = |told: Option<u16>| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &t);
            monitor.sent_tcp(1_000_000, Direction::Out, &ip, &t);
            if let Some(mtu) = told {
                monitor.path_mtu_told(false, 3, 4, &frag_needed_body(&ip, &t, 1500, mtu));
            }
            monitor.sent_tcp(1_000_001, Direction::Out, &ip, &t);
            monitor.flat_backoff(subject)
        };
        assert_eq!(sends(None), vec![(300, vec![0, 1_000_000, 1_000_001])]);
        assert_eq!(sends(Some(1400)), Vec::new());
        // A Fragmentation Needed naming an MTU the packet fits moves nothing.
        assert_eq!(
            sends(Some(1500)),
            vec![(300, vec![0, 1_000_000, 1_000_001])]
        );
    }

    #[test]
    fn a_resend_on_new_sack_information_starts_a_new_backoff_series() {
        // Fan-out 2026-11-30, 13619737 (ours>ours): the segment at SND.UNA
        // is lost, later ones are SACKed; a segment from the peer whose
        // SACK block shows more past the hole arrives and the hole is resent
        // at once (RFC 6675 5); the timer's resend comes 1 s after that.
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 1000];
        let subject = ip.src;
        let back_t = Tcp {
            sport: t.dport,
            dport: t.sport,
            seq: 500,
            ack: t.seq,
            flags: flag::ACK,
            payload: Vec::new(),
            ..t.clone()
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(back_t.clone()),
            ..ip
        };
        let syn_ack = Tcp {
            seq: 499,
            flags: flag::SYN | flag::ACK,
            ..back_t.clone()
        };
        let sends = |sack: bool| {
            let mut monitor = Monitor::default();
            monitor.delivered(-10, &back, &syn_ack);
            monitor.sent_tcp(0, Direction::Out, &ip, &t);
            let mut ack = back_t.clone();
            if sack {
                ack.options.sack = vec![(t.seq + 1000, t.seq + 4000)];
            }
            monitor.delivered(778_000, &back, &ack);
            monitor.sent_tcp(778_758, Direction::Out, &ip, &t);
            monitor.sent_tcp(1_777_821, Direction::Out, &ip, &t);
            monitor.flat_backoff(subject)
        };
        assert_eq!(
            sends(false),
            vec![(300, vec![0, 778_758, 1_777_821])],
            "control"
        );
        assert_eq!(sends(true), Vec::new());
    }

    /// DST seed 15002295 (difftest lane 2026-11-30, ours>gvisor): zero-window
    /// probes at 1, 2, 4, 8 and 16 s, the one at 2 s 3 ms after the peer's
    /// FIN arrived. That one is taken as an answer to the FIN and left out;
    /// the series must not then run from 1 s to 4 s across it (gaps 3 s and
    /// 4 s, "did not double"), since it may as well be the timer's.
    #[test]
    fn a_probe_left_out_as_an_answer_ends_the_series() {
        let (mut t, mut ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7];
        ip.total_len = 41;
        let subject = ip.src;
        let mut p = t.clone();
        p.sport = t.dport;
        p.dport = t.sport;
        p.seq = 500;
        p.ack = 300;
        p.window = 0;
        p.payload = Vec::new();
        let mut pip = ip.clone();
        pip.src = ip.dst;
        pip.dst = ip.src;
        pip.total_len = 40;
        let mut fin = p.clone();
        fin.flags = flag::ACK | flag::FIN;
        let mut monitor = Monitor::default();
        monitor.delivered(0, &pip, &p);
        monitor.sent_tcp(1_000_000, Direction::Out, &ip, &t);
        monitor.delivered(2_000_000, &pip, &fin);
        monitor.sent_tcp(2_003_000, Direction::Out, &ip, &t);
        for at in [4_003_000, 8_003_000, 16_003_000] {
            monitor.sent_tcp(at, Direction::Out, &ip, &t);
        }
        assert_eq!(monitor.flat_backoff(subject), Vec::new());
    }

    /// A client that sent its SYN twice, had the SYN,ACK, and then sent
    /// `segments` (sequence offset from the first data octet, length) 1 s
    /// apart, each followed by a reset outside the window: the rules that
    /// fired.
    fn after_syn_lost(segments: &[(u32, usize)]) -> Vec<&'static str> {
        let (syn, ip) = syn_packet();
        let mut monitor = Monitor::default();
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.sent_tcp(1_000_000, Direction::Out, &ip, &syn);
        let syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(syn_ack.clone()),
            ..ip.clone()
        };
        monitor.delivered(1_000_100, &back, &syn_ack);
        for (i, (offset, len)) in segments.iter().enumerate() {
            let data = Tcp {
                seq: syn.seq + 1 + offset,
                ack: 501,
                flags: flag::ACK,
                payload: vec![7; *len],
                ..syn.clone()
            };
            let at = 2_000_000 + 1_000_000 * i as i64;
            monitor.sent_tcp(at, Direction::Out, &ip, &data);
            // As in 7101763, a reset outside the window reaches the sender
            // before the next send: dropped (RFC 9293 3.10.7.4), but heard.
            let reset = Tcp {
                seq: 501 + u32::from(syn.window),
                ack: 0,
                flags: flag::RST,
                window: 0,
                ..syn_ack.clone()
            };
            monitor.delivered(at + 1_000, &back, &reset);
        }
        monitor.initial_window_rules();
        monitor.violations.iter().map(|v| v.rule).collect()
    }

    #[test]
    fn a_resend_of_the_first_octet_with_new_data_is_one_segment_after_a_lost_syn() {
        // 7101763: one 121-octet segment, then the timer's resend of those
        // 121 octets with 402 new ones in one 523-octet segment.
        assert_eq!(after_syn_lost(&[(0, 121), (0, 523)]), Vec::<&str>::new());
        // Two segments of new data after a lost SYN are two.
        assert_eq!(
            after_syn_lost(&[(0, 121), (121, 121)]),
            vec!["initial-window-syn-lost"]
        );
    }

    #[test]
    fn a_timer_resend_after_a_delivery_logged_with_the_last_send_ends_the_initial_flight() {
        // Round 12, 12500272 (ours>smol, stress): the SYN,ACK is resent;
        // the client's last data arrives at the instant the server sends
        // its one segment (the log has the delivery after the send); the
        // segment is lost, and 3 s later the timer resends it as 1440 + 12
        // octets (4 new) at a lowered path MTU: a loss window of 1452
        // octets (RFC 5681 3.1), not more of the initial window.
        let (syn, ip) = syn_packet();
        let mut monitor = Monitor::default();
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.sent_tcp(1_000_000, Direction::Out, &ip, &syn);
        let syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(syn_ack.clone()),
            ..ip.clone()
        };
        monitor.delivered(1_000_100, &back, &syn_ack);
        let data = |seq: u32, len: usize| Tcp {
            seq,
            ack: 501,
            flags: flag::ACK,
            payload: vec![7; len],
            ..syn.clone()
        };
        let first = syn.seq + 1;
        monitor.sent_tcp(1_000_540, Direction::Out, &ip, &data(first, 1448));
        let theirs = Tcp {
            seq: 501,
            ack: first,
            flags: flag::ACK,
            payload: vec![3; 142],
            ..syn_ack.clone()
        };
        monitor.delivered(1_000_540, &back, &theirs);
        monitor.sent_tcp(4_000_000, Direction::Out, &ip, &data(first, 1440));
        monitor.sent_tcp(4_000_000, Direction::Out, &ip, &data(first + 1440, 12));
        monitor.initial_window_rules();
        let rules: Vec<_> = monitor.violations.iter().map(|v| v.rule).collect();
        assert!(!rules.contains(&"initial-window-syn-lost"), "{rules:?}");
    }

    #[test]
    fn a_segment_without_syn_dropped_in_syn_sent_sets_no_window() {
        // 7104486: the peer's SYN,ACK (window scale 7) is lost; its ACK
        // without SYN reaches the client in SYN-SENT, which drops it (RFC
        // 9293 3.10.7.3 "fifth"), so its window is no MAX.SND.WND.
        let (mut syn, ip) = syn_packet();
        syn.options.wscale = Some(0);
        let client = key_of(&ip, &syn);
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let mut syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            window: 256,
            ..syn.clone()
        };
        syn_ack.options.wscale = Some(7);
        let mut monitor = Monitor::default();
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.sent_tcp(500, Direction::In, &back, &syn_ack);
        let ack = Tcp {
            seq: 501,
            flags: flag::ACK,
            options: wire::TcpOptions::default(),
            ..syn_ack.clone()
        };
        monitor.delivered(1_000_000, &back, &ack);
        let side = &monitor.sides[&client];
        assert_eq!(side.max_heard_window, 0);
        assert_eq!(side.wl, None);
        assert_eq!(side.heard_una, None);
    }

    #[test]
    fn a_listener_answering_with_a_new_isn_still_takes_the_ack() {
        // 2011879: a Port Unreachable ends the listener's half-open row;
        // the client's resent SYN gets a SYN,ACK with a new ISN, and the
        // client's ACK (with its TSval) reaches a receiver in SYN-RECEIVED.
        let (mut syn, ip) = syn_packet();
        syn.options.timestamps = Some((10, 0));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let mut syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        syn_ack.options.timestamps = Some((70, 10));
        let server = reverse(&key_of(&ip, &syn));
        let mut monitor = Monitor::default();
        monitor.delivered(0, &ip, &syn);
        monitor.sent_tcp(10, Direction::In, &back, &syn_ack);
        monitor.delivered(1_000_000, &ip, &syn);
        syn_ack.seq = 90_000;
        syn_ack.options.timestamps = Some((1070, 10));
        monitor.sent_tcp(1_000_010, Direction::In, &back, &syn_ack);
        let ack = Tcp {
            seq: syn.seq + 1,
            ack: 90_001,
            flags: flag::ACK,
            options: wire::TcpOptions {
                timestamps: Some((1010, 1070)),
                ..wire::TcpOptions::default()
            },
            ..syn.clone()
        };
        monitor.delivered(1_000_020, &ip, &ack);
        let side = &monitor.sides[&server];
        assert_eq!(side.heard_end, Some(syn.seq + 1));
        assert!(side.heard_tsvals.contains_key(&1010));
        assert_eq!(side.heard_una, Some(90_001));
    }

    #[test]
    fn a_segment_acknowledging_the_first_syn_ack_keeps_its_options() {
        // Round 12, 12000414 (gvisor>ours): the client's SYN and the
        // server's SYN,ACK both carry a TSopt; a forged SYN without one
        // gets a second SYN,ACK, without TSopt and with a new ISN. The
        // client, which never acknowledged that one, still sends TSopt on
        // the connection it has (RFC 7323 3.2).
        let (mut syn, ip) = syn_packet();
        syn.options.timestamps = Some((10, 0));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let mut syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        syn_ack.options.timestamps = Some((70, 10));
        let rules = |ack: u32| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.sent_tcp(10, Direction::In, &back, &syn_ack);
            let mut again = syn_ack.clone();
            again.seq = 7_000_000;
            again.ack = syn.seq + 3;
            again.options.timestamps = None;
            monitor.sent_tcp(400, Direction::In, &back, &again);
            // 12010946 (ours>ours): forged SYNs got several SYN,ACKs, each
            // with a new ISN; the client is still on the first.
            again.seq = 7_050_000;
            monitor.sent_tcp(405, Direction::In, &back, &again);
            let seg = Tcp {
                seq: syn.seq + 1,
                ack,
                flags: flag::ACK,
                options: wire::TcpOptions {
                    timestamps: Some((410, 70)),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            monitor.sent_tcp(410, Direction::Out, &ip, &seg);
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        assert!(
            !rules(501).contains(&"ts-not-negotiated"),
            "{:?}",
            rules(501)
        );
        assert!(rules(7_000_001).contains(&"ts-not-negotiated"));
    }

    #[test]
    fn a_syn_ack_with_the_same_isn_answering_another_syn_takes_its_ack() {
        // Round 12, 12003894 (ours>smol): a listener back in LISTEN answers
        // forged SYNs with new SYN,ACKs; two SYNs with different sequence
        // numbers within one millisecond get the same ISN (its clock) and
        // each SYN,ACK acknowledges its own SYN. The ACKs after the second
        // acknowledge that SYN, which the receiver heard.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let mut monitor = Monitor::default();
        let answer = |monitor: &mut Monitor, at: i64, peer_seq: u32| {
            let forged = Tcp {
                seq: peer_seq,
                ..syn.clone()
            };
            monitor.delivered(at, &ip, &forged);
            let syn_ack = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 500,
                ack: peer_seq + 1,
                flags: flag::SYN | flag::ACK,
                ..syn.clone()
            };
            monitor.sent_tcp(at + 1, Direction::Out, &back, &syn_ack);
        };
        answer(&mut monitor, 0, 300);
        answer(&mut monitor, 10, 40_000);
        let ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 501,
            ack: 40_001,
            flags: flag::ACK,
            ..syn.clone()
        };
        monitor.sent_tcp(20, Direction::Out, &back, &ack);
        // 12003016 (ours>gvisor): then the side's real SYN, below the
        // forged one, and its ACKs: no ACK went backward on one connection.
        answer(&mut monitor, 30, 200);
        let ack = Tcp { ack: 201, ..ack };
        monitor.sent_tcp(40, Direction::Out, &back, &ack);
        let rules: Vec<_> = monitor.violations.iter().map(|v| v.rule).collect();
        assert!(!rules.contains(&"ack-unsent"), "{rules:?}");
        assert!(!rules.contains(&"ack-backward"), "{rules:?}");
    }

    #[test]
    fn a_tsopt_after_a_crossed_syn_with_one_is_allowed() {
        // Round 12, 12014324 (smol>ours): a simultaneous open; the other
        // side's SYN carries a TSopt, its SYN,ACK (same ISN) none. RFC 7323
        // 3.2: a TCP "MAY send a TSopt in other segments only if it
        // received a TSopt in the initial <SYN> or <SYN,ACK> segment".
        let (mut syn, ip) = syn_packet();
        syn.options.timestamps = Some((10, 0));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let rules = |their_syn_ts: bool| {
            let mut theirs = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 500,
                flags: flag::SYN,
                ..syn.clone()
            };
            theirs.options.timestamps = their_syn_ts.then_some((5, 0));
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::In, &back, &theirs);
            monitor.sent_tcp(1, Direction::Out, &ip, &syn);
            let mut syn_ack = syn.clone();
            syn_ack.flags = flag::SYN | flag::ACK;
            syn_ack.ack = 501;
            syn_ack.options.timestamps = Some((11, 5));
            monitor.sent_tcp(2, Direction::Out, &ip, &syn_ack);
            theirs.flags = flag::SYN | flag::ACK;
            theirs.ack = syn.seq + 1;
            theirs.options.timestamps = None;
            monitor.sent_tcp(3, Direction::In, &back, &theirs);
            let ack = Tcp {
                seq: syn.seq + 1,
                ack: 501,
                flags: flag::ACK,
                options: wire::TcpOptions {
                    timestamps: Some((12, 5)),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            monitor.sent_tcp(4, Direction::Out, &ip, &ack);
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        assert!(
            !rules(true).contains(&"ts-not-negotiated"),
            "{:?}",
            rules(true)
        );
        assert!(rules(false).contains(&"ts-not-negotiated"));
    }

    #[test]
    fn older_timestamp_cannot_narrow_the_window_before_an_echo() {
        let (mut ack, ip) = syn_packet();
        ack.flags = flag::ACK;
        ack.ack = 500;
        ack.options.timestamps = Some((30, 15));

        let sender = key_of(&ip, &ack);
        let receiver = reverse(&sender);
        let mut monitor = Monitor::default();
        monitor.sides.insert(
            sender,
            Side {
                syn: Some(ack.options.clone()),
                ..Side::default()
            },
        );
        monitor.sides.insert(
            receiver,
            Side {
                syn: Some(ack.options.clone()),
                heard_end: Some(ack.seq),
                last_ack: Some(ack.seq),
                heard_una: Some(ack.ack),
                snd_max: Some(ack.ack),
                ..Side::default()
            },
        );

        monitor.delivered(20, &ip, &ack);
        let right = ack.ack + u32::from(ack.window);
        assert_eq!(monitor.sides[&receiver].latest_edge, Some(right));

        ack.window = 0;
        ack.options.timestamps = Some((29, 15));
        monitor.delivered(21, &ip, &ack);
        assert_eq!(monitor.sides[&receiver].latest_edge, Some(right));

        ack.options.timestamps = Some((31, 15));
        monitor.delivered(22, &ip, &ack);
        assert_eq!(monitor.sides[&receiver].latest_edge, Some(ack.ack));
    }

    #[test]
    fn a_send_between_the_acks_of_one_instant_may_use_any_of_their_edges() {
        // 8003825: a burst of ACKs delivered at one instant moves the right
        // edge back and forth; the receiver of the burst takes each ACK's
        // window as it processes it and sends between them (Linux does so
        // per skb), so its new data may end at the edge of an earlier ACK
        // of the same instant.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let ack1 = Tcp {
            seq: 301,
            ack: 1000,
            flags: flag::ACK,
            window: 500,
            ..syn.clone()
        };
        let ack2 = Tcp {
            ack: 1100,
            window: 380,
            ..ack1.clone()
        };
        let peer = key_of(&ip, &ack1);
        let sender = reverse(&peer);
        let data = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 1400,
            ack: 301,
            flags: flag::ACK,
            window: 4096,
            payload: vec![0; 100],
            ..syn
        };
        // New data 1400..1500 sent at `send_at` after the burst at 5,000 us.
        let window_now = |send_at: i64| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(peer, Side::default());
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    heard_una: Some(900),
                    snd_max: Some(1400),
                    ..Side::default()
                },
            );
            monitor.delivered(5_000, &ip, &ack1);
            monitor.delivered(5_000, &ip, &ack2);
            monitor.sent_tcp(send_at, Direction::Out, &back, &data);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "window-now")
                .count()
        };
        assert_eq!(window_now(5_000), 0);
        // Control: once the instant is over, the last ACK's edge (1480)
        // holds, and new data past it is flagged.
        assert_eq!(window_now(6_000), 1);
    }

    #[test]
    fn a_syn_ack_that_syn_sent_resets_sets_no_receive_next() {
        // 8103519: the peer answers the SYN with a SYN,ACK for an old
        // incarnation (ACK != ISS + 1). SYN-SENT resets it and discards it
        // (RFC 9293 3.10.7.3 first check), so it sets no RCV.NXT; the ACK
        // of the later, valid SYN,ACK acknowledges what was sent.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let old = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 7_000,
            ack: 9_999,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        let valid = Tcp {
            seq: 500,
            ack: syn.seq + 1,
            ..old.clone()
        };
        let ack = Tcp {
            seq: syn.seq + 1,
            ack: 501,
            flags: flag::ACK,
            ..syn.clone()
        };
        let client = key_of(&ip, &syn);
        let mut monitor = Monitor::default();
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.delivered(10, &ip, &syn);
        monitor.sent_tcp(10, Direction::In, &back, &old);
        monitor.delivered(20, &back, &old);
        assert_eq!(monitor.sides[&client].heard_end, None);
        monitor.sent_tcp(1_000_000, Direction::In, &back, &valid);
        monitor.delivered(1_000_010, &back, &valid);
        monitor.sent_tcp(1_000_010, Direction::Out, &ip, &ack);
        assert_eq!(monitor.sides[&client].heard_end, Some(501));
        assert!(
            !monitor.violations.iter().any(|v| v.rule == "ack-unsent"),
            "{:?}",
            monitor.violations
        );
    }

    #[test]
    fn a_burst_after_an_idle_time_is_judged_against_the_restart_window() {
        // Round 12 (RFC 5681 4.1): 1,000 octets sent and acknowledged,
        // then `idle_us` with nothing sent, then `count` segments of 1,000
        // before any is acknowledged; the peer's MSS is 1,240, so RW is at
        // most 4 segments, 4,960 octets.
        let (syn, ip) = syn_packet();
        let sender = key_of(&ip, &syn);
        let seg = |seq: u32, len: usize| Tcp {
            seq,
            ack: 501,
            flags: flag::ACK,
            payload: vec![7; len],
            ..syn.clone()
        };
        let restart = |idle_us: i64, count: u32| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                reverse(&sender),
                Side {
                    syn: Some(wire::TcpOptions {
                        mss: Some(1240),
                        ..wire::TcpOptions::default()
                    }),
                    ..Side::default()
                },
            );
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(999),
                    heard_una: Some(1000),
                    latest_edge: Some(1_000_000),
                    initial_open: false,
                    ..Side::default()
                },
            );
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1000, 1000));
            // Its ACK.
            let side = monitor.sides.get_mut(&sender).unwrap();
            side.heard_una = Some(2000);
            side.generation += 1;
            for k in 0..count {
                monitor.sent_tcp(idle_us, Direction::Out, &ip, &seg(2000 + 1000 * k, 1000));
            }
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "idle-restart-window")
                .count()
        };
        assert_eq!(restart(3_000_000, 5), 1);
        // Within the restart window, or after a short pause: nothing.
        assert_eq!(restart(3_000_000, 4), 0);
        assert_eq!(restart(1_000_000, 5), 0);
    }

    #[test]
    fn a_segment_the_link_refused_as_too_large_is_not_counted_in_the_loss_window() {
        // 9106399: the timer's resend (940 octets at SND.UNA, then 8) goes
        // into a link whose MTU just fell to 552; the link refuses the 940
        // and its router sends the sender a Fragmentation Needed. The
        // sender resends at once at the new size (492 + 448, from 8 past
        // SND.UNA, as its first send cut the octets): 948 octets went out
        // after the timeout, within LW = 1 SMSS (1240).
        let (syn, ip) = syn_packet();
        let sender = key_of(&ip, &syn);
        let seg = |seq: u32, len: usize| Tcp {
            seq,
            ack: 501,
            flags: flag::ACK,
            payload: vec![7; len],
            ..syn.clone()
        };
        let loss_window = |told: bool| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                reverse(&sender),
                Side {
                    syn: Some(wire::TcpOptions {
                        mss: Some(1240),
                        ..wire::TcpOptions::default()
                    }),
                    ..Side::default()
                },
            );
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(299),
                    heard_una: Some(1000),
                    latest_edge: Some(100_000),
                    initial_open: false,
                    ..Side::default()
                },
            );
            // First sends: 8 octets at 1000, then 940.
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1000, 8));
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1008, 940));
            // The timer's resend at 1 s: 940 at 1000, refused by the link,
            // and the last 8.
            monitor.sent_tcp(1_000_000, Direction::Out, &ip, &seg(1000, 940));
            monitor.sent_tcp(1_000_000, Direction::Out, &ip, &seg(1940, 8));
            if told {
                let body = frag_needed_body(&ip, &seg(1000, 940), 992, 552);
                monitor.path_mtu_told(false, 3, 4, &body);
            }
            monitor.sent_tcp(1_000_001, Direction::Out, &ip, &seg(1008, 492));
            monitor.sent_tcp(1_000_001, Direction::Out, &ip, &seg(1500, 448));
            monitor
                .violations
                .iter()
                .filter(|v| v.rule.starts_with("loss-window"))
                .count()
        };
        assert_eq!(loss_window(true), 0);
        // Control: without the Fragmentation Needed the refused 940 octets
        // count, and 940 + 8 + 492 is over LW.
        assert_eq!(loss_window(false), 1);
    }

    #[test]
    fn the_resend_at_once_after_a_packet_too_big_opens_no_loss_window() {
        // 1407930 (round 10 Linux batch, in-process ours>ours): three
        // 1460-octet segments go, nothing comes back for 111 ms, then a
        // Fragmentation Needed of 1492 quoting the last; the sender resends
        // all three at once at the new size (1452 + 8 each), as Linux's
        // tcp_simple_retransmit does (no cwnd reduction). That is the
        // notice's resend, not a retransmission timeout's.
        let (syn, ip) = syn_packet();
        let sender = key_of(&ip, &syn);
        let seg = |seq: u32, len: usize| Tcp {
            seq,
            ack: 501,
            flags: flag::ACK,
            payload: vec![7; len],
            ..syn.clone()
        };
        let loss_window = |told: bool| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                reverse(&sender),
                Side {
                    syn: Some(wire::TcpOptions {
                        mss: Some(1460),
                        ..wire::TcpOptions::default()
                    }),
                    ..Side::default()
                },
            );
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(299),
                    heard_una: Some(1000),
                    latest_edge: Some(100_000),
                    ..Side::default()
                },
            );
            for k in 0..3 {
                monitor.sent_tcp(91_570, Direction::Out, &ip, &seg(1000 + 1460 * k, 1460));
            }
            if told {
                let body = frag_needed_body(&ip, &seg(3920, 1460), 1500, 1492);
                monitor.path_mtu_told(false, 3, 4, &body);
            }
            for k in 0..3 {
                monitor.sent_tcp(202_477, Direction::Out, &ip, &seg(1000 + 1460 * k, 1452));
                monitor.sent_tcp(202_477, Direction::Out, &ip, &seg(2452 + 1460 * k, 8));
            }
            monitor
                .violations
                .iter()
                .filter(|v| v.rule.starts_with("loss-window"))
                .count()
        };
        assert_eq!(loss_window(true), 0);
        // Control: the same resends 111 ms after the last send with no
        // notice look like the timer's, and go over LW.
        assert_eq!(loss_window(false), 1);
    }

    #[test]
    fn an_ack_owed_by_a_side_that_only_sent_its_syn_ack_is_that_sides() {
        // 10019836 (round 10, ours>gvisor): the peer answers the SYN with
        // a SYN,ACK and sends nothing more; the octet the stack under test
        // then sends is never acknowledged. The ACK is the peer's to send,
        // so the peer is the one flagged.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        let data = Tcp {
            seq: syn.seq + 1,
            ack: 501,
            flags: flag::ACK | flag::PSH,
            payload: vec![7],
            ..syn.clone()
        };
        let mut monitor = Monitor::default();
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.delivered(100, &ip, &syn);
        monitor.sent_tcp(100, Direction::In, &back, &syn_ack);
        monitor.delivered(200, &back, &syn_ack);
        monitor.sent_tcp(200, Direction::Out, &ip, &data);
        monitor.delivered(300, &ip, &data);
        monitor.owed_at_end(2_000_000);
        let owed: Vec<_> = monitor
            .violations
            .iter()
            .filter(|v| v.rule == "ack-delay")
            .map(|v| v.sender)
            .collect();
        assert_eq!(owed, vec![Direction::In]);
    }

    #[test]
    fn data_carried_in_overlapping_fragments_is_owed_no_ack() {
        // Round 13, 18999016 (ours>ours, every stack under test alike): the
        // peer's 8122 octets reach the receiver as IPv4 fragments with an
        // overlap; it may drop the datagram whole (Linux has since 2018,
        // RFC 5722 4 says so for IPv6), and acknowledges the resend 3 s
        // later. Only a delivery the receiver may drop is owed nothing.
        let owed = |may_drop: bool| {
            let (syn, ip) = syn_packet();
            let back = wire::Ip {
                src: ip.dst,
                dst: ip.src,
                ..ip.clone()
            };
            let syn_ack = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 500,
                ack: syn.seq + 1,
                flags: flag::SYN | flag::ACK,
                ..syn.clone()
            };
            let ack = Tcp {
                seq: syn.seq + 1,
                ack: 501,
                flags: flag::ACK,
                ..syn.clone()
            };
            let data = Tcp {
                payload: vec![7; 100],
                flags: flag::ACK | flag::PSH,
                ..ack.clone()
            };
            let mut monitor = Monitor::default();
            if may_drop {
                monitor
                    .may_drop
                    .push((300, data.sport, data.dport, data.seq));
            }
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.delivered(100, &ip, &syn);
            monitor.sent_tcp(100, Direction::In, &back, &syn_ack);
            monitor.delivered(200, &back, &syn_ack);
            monitor.sent_tcp(200, Direction::Out, &ip, &ack);
            monitor.delivered(250, &ip, &ack);
            monitor.sent_tcp(300, Direction::Out, &ip, &data);
            monitor.delivered(300, &ip, &data);
            monitor.owed_at_end(4_000_000);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-delay")
                .count()
        };
        assert_eq!(owed(false), 1, "control");
        assert_eq!(owed(true), 0);
    }

    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "the handshake, three deliveries and three ACKs, in order"
    )]
    fn an_ack_past_one_droppable_segment_leaves_a_later_one_unknown() {
        // 300001416998 (ours>smol): reordering delivers segments the
        // receiver may drop (in the seed by PAWS, RFC 7323 5.3: a TSval
        // below TS.Recent; here as fragments with an overlap). Its ACK
        // covers the first only. The other, past a hole, may have been
        // dropped: when a resend fills the hole, the receiver owes no ACK
        // for it until an ACK covers it (it acknowledged it 1 s later,
        // after the sender's timeout, and the monitor read a late ACK).
        let late = |second_may_drop: bool| {
            let (syn, ip) = syn_packet();
            let back = wire::Ip {
                src: ip.dst,
                dst: ip.src,
                ..ip.clone()
            };
            let syn_ack = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 500,
                ack: syn.seq + 1,
                flags: flag::SYN | flag::ACK,
                ..syn.clone()
            };
            let ack = Tcp {
                seq: syn.seq + 1,
                ack: 501,
                flags: flag::ACK,
                ..syn.clone()
            };
            // 301..401, the hole 401..501, then 501..601.
            let first = Tcp {
                payload: vec![7; 100],
                flags: flag::ACK | flag::PSH,
                ..ack.clone()
            };
            let hole = Tcp {
                seq: first.seq + 100,
                ..first.clone()
            };
            let second = Tcp {
                seq: first.seq + 200,
                ..first.clone()
            };
            let reply = |at: u32| Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 501,
                ack: at,
                flags: flag::ACK,
                ..syn.clone()
            };
            let mut monitor = Monitor::default();
            monitor
                .may_drop
                .push((300, first.sport, first.dport, first.seq));
            if second_may_drop {
                monitor
                    .may_drop
                    .push((310, second.sport, second.dport, second.seq));
            }
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.delivered(100, &ip, &syn);
            monitor.sent_tcp(100, Direction::In, &back, &syn_ack);
            monitor.delivered(200, &back, &syn_ack);
            monitor.sent_tcp(200, Direction::Out, &ip, &ack);
            monitor.delivered(250, &ip, &ack);
            monitor.sent_tcp(300, Direction::Out, &ip, &first);
            monitor.delivered(300, &ip, &first);
            monitor.sent_tcp(310, Direction::Out, &ip, &second);
            monitor.delivered(310, &ip, &second);
            monitor.sent_tcp(330, Direction::In, &back, &reply(first.seq + 100));
            monitor.delivered(340, &back, &reply(first.seq + 100));
            monitor.sent_tcp(1000, Direction::Out, &ip, &hole);
            monitor.delivered(1000, &ip, &hole);
            monitor.sent_tcp(1010, Direction::In, &back, &reply(hole.seq + 100));
            monitor.delivered(1020, &back, &reply(hole.seq + 100));
            monitor.sent_tcp(1_600_000, Direction::Out, &ip, &second);
            monitor.delivered(1_600_000, &ip, &second);
            monitor.sent_tcp(1_600_010, Direction::In, &back, &reply(second.seq + 100));
            monitor.delivered(1_600_020, &back, &reply(second.seq + 100));
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-delay")
                .count()
        };
        assert_eq!(
            late(false),
            1,
            "control: the receiver had 501..601 and acknowledged it late"
        );
        assert_eq!(late(true), 0);
    }

    #[test]
    fn a_resend_on_the_third_duplicate_ack_starts_a_new_backoff_series() {
        // DST round 13, 18008716 (ours>ours): a segment is lost; three pure
        // duplicate ACKs (no SACK) arrive and it is resent at once (fast
        // retransmit, RFC 5681 3.2); the timer's resend comes 1 s after
        // that: 0, 0.85, 1.85 s is no backoff series.
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 767];
        let subject = ip.src;
        let back_t = Tcp {
            sport: t.dport,
            dport: t.sport,
            seq: 500,
            ack: t.seq,
            flags: flag::ACK,
            payload: Vec::new(),
            ..t.clone()
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(back_t.clone()),
            ..ip
        };
        let syn_ack = Tcp {
            seq: 499,
            flags: flag::SYN | flag::ACK,
            ..back_t.clone()
        };
        let sends = |dupacks: i64| {
            let mut monitor = Monitor::default();
            monitor.delivered(-10, &back, &syn_ack);
            monitor.delivered(-5, &back, &back_t);
            monitor.sent_tcp(0, Direction::Out, &ip, &t);
            for k in 0..dupacks {
                monitor.delivered(800_000 + k * 10_000, &back, &back_t);
            }
            monitor.sent_tcp(848_688, Direction::Out, &ip, &t);
            monitor.sent_tcp(1_848_138, Direction::Out, &ip, &t);
            monitor.flat_backoff(subject)
        };
        assert_eq!(
            sends(2),
            vec![(300, vec![0, 848_688, 1_848_138])],
            "control: two duplicate ACKs start no fast retransmit"
        );
        assert_eq!(sends(3), Vec::new());
    }

    #[test]
    fn simultaneous_open_syn_ack_restarts_backoff_series() {
        // Simultaneous open: SYN at 0 s, FIN+ACK at 1 s before our SYN is
        // ACKed; peer SYN,ACK at 2 s acknowledges our SYN (sampling RTT and
        // restarting RTO per RFC 6298 5.3); FIN+ACK retransmits at 5 s and
        // 11 s double cleanly (3 s -> 6 s).
        let (mut syn, ip) = syn_packet();
        syn.seq = 100;
        let subject = ip.src;
        let fin = Tcp {
            seq: 101,
            ack: 501,
            flags: flag::FIN | flag::ACK,
            ..syn.clone()
        };
        let peer_syn = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: 0,
            flags: flag::SYN,
            window: 60_000,
            ..syn.clone()
        };
        let peer_syn_ack = Tcp {
            ack: 101,
            flags: flag::SYN | flag::ACK,
            ..peer_syn.clone()
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(peer_syn.clone()),
            ..ip
        };
        let run = |third_fin_us: i64| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.delivered(500_000, &back, &peer_syn);
            monitor.sent_tcp(1_000_000, Direction::Out, &ip, &fin);
            monitor.delivered(2_000_000, &back, &peer_syn_ack);
            monitor.sent_tcp(5_000_000, Direction::Out, &ip, &fin);
            monitor.sent_tcp(third_fin_us, Direction::Out, &ip, &fin);
            monitor.flat_backoff(subject)
        };
        assert_eq!(run(11_000_000), Vec::new());
        // Control: non-doubling intervals after SYN,ACK are still flagged.
        let mut monitor = Monitor::default();
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.delivered(500_000, &back, &peer_syn);
        monitor.sent_tcp(1_000_000, Direction::Out, &ip, &fin);
        monitor.delivered(2_000_000, &back, &peer_syn_ack);
        monitor.sent_tcp(5_000_000, Direction::Out, &ip, &fin);
        monitor.sent_tcp(8_000_000, Direction::Out, &ip, &fin);
        monitor.sent_tcp(11_000_000, Direction::Out, &ip, &fin);
        assert_eq!(
            monitor.flat_backoff(subject),
            vec![(101, vec![5_000_000, 8_000_000, 11_000_000])]
        );
    }

    #[test]
    fn paws_stale_segment_after_unacknowledged_newer_tsval_is_not_ack_delay() {
        // An in-order retransmit with a newer TSval refreshes TS.Recent before
        // the receiver echoes it; a delayed earlier segment with an older TSval
        // that arrives right after is discarded by PAWS (RFC 7323 5.3) and
        // starts no delayed-ACK clock.
        let with_ts =
            |base: &Tcp, seq: u32, ack_no: u32, flags: u8, len: usize, ts: (u32, u32)| Tcp {
                seq,
                ack: ack_no,
                flags,
                window: 60_000,
                payload: vec![7; len],
                options: wire::TcpOptions {
                    timestamps: Some(ts),
                    ..wire::TcpOptions::default()
                },
                ..base.clone()
            };
        let (mut syn, ip) = syn_packet();
        syn.seq = 100;
        syn.options.timestamps = Some((1000, 0));
        let peer_base = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            ..syn.clone()
        };
        let peer_sa = with_ts(&peer_base, 500, 101, flag::SYN | flag::ACK, 0, (5000, 1000));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(peer_sa.clone()),
            ..ip
        };
        let run = |second_tsval: u32| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.sent_tcp(50, Direction::In, &back, &peer_sa);
            monitor.delivered(100, &back, &peer_sa);
            let a1 = with_ts(&syn, 101, 501, flag::ACK, 0, (1001, 5000));
            let d1 = with_ts(&peer_base, 501, 101, flag::ACK, 100, (5120, 1001));
            let d2 = with_ts(&peer_base, 601, 101, flag::ACK, 100, (second_tsval, 1001));
            let a2 = with_ts(&syn, 101, 601, flag::ACK, 0, (1010, 5120));
            let d3 = with_ts(&peer_base, 601, 101, flag::ACK, 100, (6200, 1010));
            let a3 = with_ts(&syn, 101, 701, flag::ACK, 0, (1020, 6200));
            monitor.sent_tcp(200, Direction::Out, &ip, &a1);
            monitor.delivered(1_500_000, &back, &d1);
            monitor.delivered(1_500_000, &back, &d2);
            monitor.sent_tcp(1_500_000, Direction::Out, &ip, &a2);
            monitor.delivered(2_600_000, &back, &d3);
            monitor.sent_tcp(2_650_000, Direction::Out, &ip, &a3);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-delay")
                .count()
        };
        assert_eq!(
            run(5080),
            0,
            "PAWS-stale segment must not trigger ack-delay"
        );
        assert_eq!(
            run(5120),
            1,
            "control: non-stale segment still triggers ack-delay"
        );
    }

    #[test]
    fn prompt_sack_hole_clears_out_of_order_ack_delay() {
        let (mut syn, ip) = syn_packet();
        syn.seq = 100;
        let peer_base = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            ..syn.clone()
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(peer_base.clone()),
            ..ip
        };
        let seg = |base: &Tcp, seq: u32, ack: u32, flags: u8, len: usize, sack: Vec<(u32, u32)>| {
            let mut t = Tcp {
                seq,
                ack,
                flags,
                payload: vec![7; len],
                ..base.clone()
            };
            t.options.sack = sack;
            t
        };
        let run = |with_sack_hole: bool| {
            let mut monitor = Monitor::default();
            let sa = seg(&peer_base, 500, 101, flag::SYN | flag::ACK, 0, vec![]);
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.delivered(10, &ip, &syn);
            monitor.sent_tcp(20, Direction::In, &back, &sa);
            monitor.delivered(30, &back, &sa);
            let a0 = seg(&syn, 101, 501, flag::ACK, 0, vec![]);
            monitor.sent_tcp(40, Direction::Out, &ip, &a0);
            monitor.delivered(50, &ip, &a0);
            // Out-of-order segments arrive before the gap 501..601 fills.
            let ooo1 = seg(&peer_base, 601, 101, flag::ACK, 100, vec![]);
            let ooo2 = seg(&peer_base, 701, 101, flag::ACK, 100, vec![]);
            let gap = seg(&peer_base, 501, 101, flag::ACK, 100, vec![]);
            monitor.delivered(100, &back, &ooo1);
            monitor.delivered(110, &back, &ooo2);
            monitor.delivered(200, &back, &gap);
            // Receiver dropped ooo1 (601..701) when its early table was full,
            // and promptly reports the hole with SACK 701..801.
            let sack = if with_sack_hole {
                vec![(701, 801)]
            } else {
                vec![]
            };
            let a1 = seg(&syn, 101, 601, flag::ACK, 0, sack);
            monitor.sent_tcp(250, Direction::Out, &ip, &a1);
            // Peer later retransmits 601..701 after RTO and receiver ACKs 801.
            monitor.delivered(2_000_000, &back, &ooo1);
            let a2 = seg(&syn, 101, 801, flag::ACK, 0, vec![]);
            monitor.sent_tcp(2_000_050, Direction::Out, &ip, &a2);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-delay")
                .count()
        };
        assert_eq!(
            run(true),
            0,
            "prompt SACK hole shows OOO segment was dropped"
        );
        assert_eq!(run(false), 1, "control: without SACK hole, late ACK flags");
    }
}
