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
                | "initial-window-ten"
                | "loss-window-inferred"
                | "not-exercised"
                | "measured"
                | "next-hop-should"
                | "route-choice"
                | "probe-octet"
                | "not-applicable"
                | "told"
                | "short-buffer"
                | "read-after-end"
                | "wrong-octet-sent"
                | "wrong-octet-unsettled"
                | "left-out"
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

pub(crate) const fn seq_lt(a: u32, b: u32) -> bool {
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
    /// It came past a hole the receiver's last ACK showed: it is owed
    /// from when the hole's first octet comes again.
    past_hole: bool,
}

impl OwedAck {
    const fn new(at: i64, end: u32, fin: bool, from_ooo: bool) -> Self {
        Self {
            at,
            end,
            fin,
            from_ooo,
            past_hole: false,
        }
    }

    const fn past(mut self, hole: bool) -> Self {
        self.past_hole = hole;
        self
    }
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "what the wire showed of one side, each an independent fact"
)]
#[derive(Default)]
struct Side {
    syn: Option<wire::TcpOptions>,
    isn: Option<u32>,
    snd_max: Option<u32>,
    /// Text passed over by the segments of one instant.
    skipped: Option<Skipped>,
    fin: Option<u32>,
    last_ack: Option<u32>,
    /// The acknowledgment number of its last SYN,ACK.
    syn_ack: Option<u32>,
    last_tsval: Option<(i64, u32)>,
    reset: bool,
    /// The earliest delivery of each timestamp value from the peer.
    heard_tsvals: BTreeMap<u32, i64>,
    /// The timestamp this side last echoed, with its earliest delivery time.
    echoed_timestamp: Option<(u32, i64)>,
    /// A window update may have refreshed TS.Recent before the receiver echoed it.
    window_timestamp: Option<(u32, i64)>,
    /// The newest `TSval` of a segment that may have set TS.Recent, at or
    /// before the last ACK sent but not surely at RCV.NXT, and when.
    maybe_recent: Option<(u32, i64)>,
    heard_right_edge: Option<u32>,
    heard_end: Option<u32>,
    heard_una: Option<u32>,
    /// The same, without the ACKs of segments wholly before RCV.NXT, which
    /// are dropped with them (RFC 9293 3.10.7.4).
    taken_una: Option<u32>,
    /// Data delivered out of order: (start, end).
    ooo: Vec<(u32, u32)>,
    /// Which stack this side is.
    who: Option<Direction>,
    /// In-order data delivered, waiting for this side's ACK.
    owed_acks: Vec<OwedAck>,
    /// The sequence number of a FIN delivered, not yet in order.
    heard_fin: Option<u32>,
    /// The sequence number of the FIN taken in order: text past it is
    /// ignored (RFC 9293 3.10.7.4, CLOSE-WAIT and after: "Ignore the segment
    /// text"; 1415500000031).
    fin_taken: Option<u32>,
    /// The furthest right edge this side offered its peer.
    own_right_edge: Option<u32>,
    /// The right edge of its last ACK: not as far when its buffer filled
    /// and it took back some of the window it had offered.
    last_right_edge: Option<u32>,
    /// Sends of each starting sequence number: times, and the
    /// [`Side::generation`] each went in.
    sends: BTreeMap<u32, Vec<(i64, u32)>>,
    /// The highest ACK delivered to this side in a segment it surely took:
    /// not one carried in overlapping fragments ([`Monitor::may_drop`]),
    /// which it may have dropped whole, nor one wholly below RCV.NXT.
    sure_una: Option<u32>,
    /// The send window as RFC 9293 section 3.10.7.4 keeps it from the
    /// segments delivered to this side: SND.WL1, SND.WL2 and the right
    /// edge SND.UNA + SND.WND of the segment that last set it.
    wl: Option<(u32, u32, u32)>,
    /// Whether `wl` came from a segment that may not have been acceptable:
    /// its SEG.SEQ is then no SND.WL1 to hold a later update against.
    wl_unsure: bool,
    /// The furthest SEG.SEQ and SEG.ACK, by the update rule's order, of a
    /// segment delivered to this side that it may have taken as an update:
    /// its SND.WL1 and SND.WL2 may be there, and a segment before them,
    /// acceptable or not, then sets no window (DST 1447000010095).
    wl_reach: Option<(u32, u32)>,
    /// Ranges delivered to this side ahead of what it had in order then,
    /// and not yet acknowledged: a receiver may drop such a segment.
    early: Vec<(u32, u32)>,
    /// RCV.NXT as this side's last ACK gave it, when that ACK showed a
    /// hole below text the monitor had counted in order: what comes past it
    /// is early too, however it lines up with that text.
    shown_hole: Option<u32>,
    /// The same, kept by a side that reads the ACK field and the window of
    /// a segment out of order when it arrives, as Linux does (`tcp_ack`):
    /// such a segment moves SND.WL1 too, and a window on an earlier
    /// sequence number after it sets nothing. Its last is SND.WND, which
    /// counts from SND.UNA wherever that moves (RFC 9293 3.8.6:
    /// "SND.UNA+SND.WND").
    wl_arrival: Option<(u32, u32, u32)>,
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
    /// When this side last sent sequence space, and last had a segment
    /// delivered that may call for a resend: one with no data or FIN, or
    /// with SACK blocks (RFC 5681 2, RFC 6675 2).
    last_sent_seq_us: Option<i64>,
    last_heard_dup_us: Option<i64>,
    /// After a retransmission by the timer, the data octets sent since,
    /// until an ACK of new data; whether it was flagged; and whether the
    /// wire identifies the timer (else the 50 ms heuristic inferred it).
    loss_window: Option<(u64, bool, bool)>,
    /// The data segments counted in the open loss window: (SEG.SEQ, octets).
    loss_segments: Vec<(u32, u64)>,
    /// Duplicate ACKs (RFC 5681 2) heard while the loss window is open, and
    /// the segments of new data sent on them: each of the first two lets
    /// one go past the window (RFC 3042; RFC 5681 3.2: "On the first and
    /// second duplicate ACKs received at a sender, a TCP SHOULD send a
    /// segment of previously unsent data"; 1416000033223).
    loss_dupacks: (u64, u64),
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
    /// Whether this side retried its SYN or SYN,ACK without a new request.
    syn_resent: bool,
    /// How many times this side sent its SYN or SYN,ACK on its ISN, a
    /// SYN,ACK sent again for a SYN heard again included.
    syn_sends: u32,
    /// Whether one of those was the first SYN,ACK after its own SYN (a
    /// simultaneous open): Linux sends it with `tcp_send_synack`, by
    /// `tcp_transmit_skb`, and it is no retransmission in `total_retrans`.
    syn_crossed: bool,
    /// Whether a segment that acknowledges this side's SYN was delivered
    /// to it, ending its handshake, and that segment's `TSecr`, if it had
    /// a Timestamps option.
    handshake_ended: bool,
    handshake_echo: Option<u32>,
    /// The round trip from its SYN or SYN,ACK to the segment that ended the
    /// handshake (RFC 6298 2.2's first sample).
    handshake_rtt: RoundTrip,
    rtt: RoundTrip,
    /// The ACK number that answers the latest delivered SYN without ACK.
    syn_reply_ack: Option<u32>,
    /// The ACKs of its SYN,ACKs on its ISN that answered SYNs the other end
    /// did not send: half-open connections of their own.
    strange_acks: Vec<u32>,
    /// How many SYNs delivered with that ACK are still unanswered.
    syn_replies_owed: u32,
    /// The first SYN delivered to this side had no Timestamps option: none
    /// were agreed, whatever the same SYN says when it is sent again (RFC
    /// 7323 3.2).
    agreed_bare: bool,
    /// The flags of the last SYN this side sent.
    syn_flags: u8,
    /// The window on this side's SYN, never scaled (RFC 7323 2.2).
    syn_window: u16,
    /// The segments carrying new data sent into an open window while
    /// `initial_open`, and the resends of segments a Packet Too Big said
    /// were dropped (`Sent::resend`).
    initial_flight: Vec<Sent>,
    /// The largest window delivered to this side (`MAX.SND.WND`, RFC 5961 5.2).
    max_heard_window: u32,
    /// When a Packet Too Big or Fragmentation Needed about this side's
    /// segments came last, and the octets they quoted then.
    told_too_big: Vec<(i64, u32)>,
    /// Data a receiver may discard: delivered with an ACK below
    /// `SND.UNA - MAX.SND.WND` (RFC 5961 5.2, which RFC 9293 3.10.7.4 says SHOULD be
    /// done), or without a Timestamps option once timestamps were negotiated (RFC 7323
    /// 3.2: SHOULD be dropped). No ACK is owed for it; an ACK that covers
    /// it shows the receiver took it after all: (start, end, FIN).
    maybe: Vec<(u32, u32, bool)>,
    /// The last SYN,ACK delivered after another with a different ISN, before
    /// this side acknowledged any: its first ACK tells which one it took.
    later_syn_ack: Option<Tcp>,
    /// Some of it begins at RCV.NXT and came after this side's last ACK, so
    /// RCV.NXT may be past what the wire shows.
    maybe_next: bool,
    /// Duplicate ACKs (RFC 5681 2: no data, no SYN or FIN, the ACK not
    /// moving) heard while `initial_open` and data was outstanding: each
    /// of the first two lets one more new segment go (RFC 3042 Limited
    /// Transmit, which RFC 5681 3.2 says SHOULD be used).
    initial_dupacks: u64,
    /// The largest data segment this side sent, and the peer's MSS (or
    /// the default without one): the sender's SMSS lies between them.
    largest: u64,
    peer_mss: u64,
    /// The longest packet of data this side sent, its headers and their
    /// options too (octets of IP).
    largest_packet: usize,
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
    /// New SACK information came, and SND.UNA did not go again since: that
    /// resend may be loss recovery's.
    hole_told: bool,
    /// Where the text ended when the last tail loss probe went
    /// (`TLP.end_seq`, RFC 8985 7.3).
    probe_end: Option<u32>,
    /// From when the retransmission timer runs (RFC 6298 5.1, 5.3, 5.5).
    timer_from: Option<i64>,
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
    /// The octets past SND.UNA that SACK blocks delivered to this side told
    /// of, of those it sent.
    heard_sacked: Vec<(u32, u32)>,
    /// What of them went again since the segment at SND.UNA last did, from first
    /// octet to end: after a timeout a sender may forget the reports (RFC 2018 8).
    sacked_sent_again: Vec<(u32, u32)>,
    /// RCV.NXT as the first SYN delivered to this side set it.
    heard_first: Option<u32>,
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
/// any retransmission timeout of the draws' paths (the smoothed RTT and at
/// least 200 ms, as Linux's, with room for a path's variance).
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

/// Sequence numbers a side passed over in an instant. The segments of one
/// instant may be seen in another order than they were sent in
/// (300010149608: five of Linux's at one time, the last one first).
#[derive(Debug, Clone)]
struct Skipped {
    at: i64,
    /// From the first number of each gap to the one after its last.
    gaps: Vec<(u32, u32)>,
}

impl Skipped {
    /// Text from `seq` to `end` went after all.
    fn fill(&mut self, seq: u32, end: u32) {
        let before = |(from, to)| (from, if seq_lt(seq, to) { seq } else { to });
        let after = |(from, to)| (if seq_lt(from, end) { end } else { from }, to);
        self.gaps = self
            .gaps
            .iter()
            .flat_map(|gap| [before(*gap), after(*gap)])
            .filter(|(from, to)| seq_lt(*from, *to))
            .collect();
    }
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
    /// Ends that went to CLOSED with no FIN or RST of their own (own
    /// port, remote port, time): the user timeout's silent close (RFC
    /// 9293 3.10.8: "flush all queues ... enter the CLOSED state"; Linux
    /// `tcp_write_err`). What they still owed an ACK for, not yet 0.5 s old
    /// then, is owed no more.
    pub closed: Vec<(u16, u16, i64)>,
    /// The most runs of out-of-order text the stack under test holds, when
    /// known: a segment that would open one more is not held
    /// (`rfc/tcp/DEVIATIONS.md`, "A segment past the cap of held runs is
    /// not held and not reported"; RFC 9293 3.10.7.4: such segments
    /// "SHOULD be held", not MUST). Its text is owed no ACK until one
    /// shows it was taken.
    pub held_runs: Option<usize>,
    /// The fewest octets a full-sized segment of the peer has when the test
    /// set its kernel so (`tcp_min_snd_mss`), in place of [`MIN_SND_MSS`].
    pub peer_min_snd_mss: Option<u64>,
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

/// Whether text `start..end` past RCV.NXT would open one more run of
/// out-of-order text where `side` holds `most` already: it touches none
/// (the stack under test's `fits`, crates/layers/tcp assemble.rs: a run it
/// overlaps or abuts). DST 1441500000025: 1-octet segments past a hole,
/// 4 runs held, the segment at 1907 refused while RCV.NXT was 1906.
fn opens_run_past(side: &Side, start: u32, end: u32, most: usize) -> bool {
    let Some(next) = side.heard_end else {
        return false;
    };
    if !seq_lt(next, start) {
        return false;
    }
    let mut held: Vec<(u32, u32)> = side
        .ooo
        .iter()
        .filter(|&&(_, e)| seq_lt(next, e))
        .map(|&(s, e)| (if seq_lt(s, next) { next } else { s }, e))
        .collect();
    held.sort_by_key(|&(s, _)| s.wrapping_sub(next));
    let mut runs: Vec<(u32, u32)> = Vec::new();
    for (s, e) in held {
        match runs.last_mut() {
            Some(last) if seq_le(s, last.1) => {
                if seq_lt(last.1, e) {
                    last.1 = e;
                }
            }
            _ => runs.push((s, e)),
        }
    }
    let touches = runs
        .iter()
        .any(|&(s, e)| seq_le(s, end) && seq_le(start, e));
    !touches && runs.len() >= most
}

/// What an ACK of `side` says of the text it may have dropped or taken.
fn take_unknown(side: &mut Side, now: i64, ack: u32) {
    if side.maybe.is_empty() || side.heard_end.is_none_or(|end| !seq_lt(end, ack)) {
        return;
    }
    // The receiver took data RFC 5961 5.2 or PAWS (RFC 7323 5.3)
    // let it discard: the part this ACK covers. A segment that starts
    // at or past it may still have been dropped (300001416998: a
    // reordered segment with a TSval below TS.Recent), so it stays
    // unknown until an ACK covers it.
    let owed = side.owed_acks.len();
    let (taken, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut side.maybe)
        .into_iter()
        .partition(|&(start, _, _)| seq_lt(start, ack));
    side.maybe = kept;
    // This ACK is RCV.NXT: text that goes past it was not taken to
    // its end (stream lab 1122055), but may have been to the edge of
    // the window, when nothing else explains the ACK. What is past
    // it stays unknown: of a burst that arrives at once, the first
    // ACK may answer a segment before this one (1000423, 1200000005529).
    let (whole, past): (Vec<_>, Vec<_>) =
        taken.into_iter().partition(|&(_, end, _)| seq_le(end, ack));
    for (start, end, fin) in whole {
        // RCV.NXT past the octet after a FIN is past text it took there, so
        // it had not taken that FIN (RFC 9293 3.10.7.4, eighth step: past it
        // there is no text). 300204066484 (ours>lwip): lwIP's FIN came at a
        // window of 0, and 733 octets more under its number.
        let taken = fin && end.wrapping_add(1) == ack;
        take_bounded(side, now, start, end, taken, false);
        if fin && end == ack {
            side.maybe.push((end, end, true));
        }
    }
    for (start, end, fin) in past {
        side.maybe.push((ack, end, fin));
        if side.heard_end.is_some_and(|end| seq_lt(end, ack)) {
            take_bounded(side, now, start, ack, false, false);
        }
    }
    side.owed_acks.truncate(owed);
}

/// The first ACK of `side` tells which SYN,ACK it took: the first one it was
/// given, or a later one with another ISN. A SYN-SENT side may have dropped
/// the first (607153: Linux answered the SYN sent again with a new ISN).
fn take_later_syn_ack(side: &mut Side, ack: u32) {
    let Some(t) = side.later_syn_ack.take() else {
        return;
    };
    let next = t.seq.wrapping_add(t.len());
    if ack != next {
        return;
    }
    side.heard_end = Some(next);
    side.heard_first = Some(next);
    side.heard_fin = None;
    side.ooo.clear();
    side.early.clear();
    side.maybe.clear();
    side.owed_acks.clear();
    side.own_right_edge = None;
    side.last_right_edge = None;
    let edge = t.ack.wrapping_add(u32::from(t.window));
    side.wl = Some((t.seq, t.ack, edge));
    side.wl_arrival = Some((t.seq, t.ack, u32::from(t.window)));
    side.latest_edge = Some(edge);
}

/// `data_end` and `fin` cut to the FIN `side` took in order: text past it
/// is ignored (RFC 9293 3.10.7.4, CLOSE-WAIT and after).
const fn before_fin_taken(side: &Side, start: u32, data_end: u32, fin: bool) -> (u32, bool) {
    match side.fin_taken {
        Some(f) if seq_lt(f, data_end) => (if seq_lt(f, start) { start } else { f }, false),
        Some(_) => (data_end, false),
        None => (data_end, fin),
    }
}

/// The ACKs owed for text that grew the in-order end to `h`: `direct`, the
/// end of the arrival itself when it came at the end. Past a hole the
/// receiver showed, text is out of order to it however it lines up with the
/// text counted (DST 1438000000281, 1439000000053).
fn owe_in_order(side: &mut Side, now: i64, start: u32, direct: Option<u32>, h: u32) {
    let past_hole = side.shown_hole.is_some_and(|s| seq_lt(s, start));
    if let Some(d) = direct
        && seq_lt(d, h)
    {
        side.owed_acks
            .push(OwedAck::new(now, d, false, false).past(past_hole));
        side.owed_acks
            .push(OwedAck::new(now, h, false, true).past(past_hole));
    } else {
        side.owed_acks
            .push(OwedAck::new(now, h, false, direct.is_none()).past(past_hole));
    }
}

/// The hole the receiver showed fills from its first octet: what came past
/// it is in order to the receiver only now (RFC 9293 3.4: an ACK is
/// RCV.NXT), and owed its ACK from now.
fn fill_shown_hole(side: &mut Side, now: i64, start: u32, data_end: u32) {
    if let Some(h) = side.shown_hole
        && seq_le(start, h)
        && seq_lt(h, data_end)
    {
        for o in side.owed_acks.iter_mut().filter(|o| o.past_hole) {
            o.at = now;
        }
    }
}

/// `side` offers its peer the window from `ack` to `edge`.
fn offer(side: &mut Side, ack: u32, edge: u32) {
    if side.own_right_edge.is_none_or(|e| seq_lt(e, edge)) {
        side.own_right_edge = Some(edge);
    }
    if side.last_ack.is_none_or(|last| seq_le(last, ack)) {
        side.last_right_edge = Some(edge);
    }
}

/// [`take`], trimming to the window offered last only when `bounded`.
fn take_bounded(
    side: &mut Side,
    now: i64,
    start: u32,
    mut data_end: u32,
    mut fin: bool,
    bounded: bool,
) {
    (data_end, fin) = before_fin_taken(side, start, data_end, fin);
    if bounded
        && let Some(edge) = side.last_right_edge
        && seq_lt(edge, data_end)
    {
        // Past the window offered: RFC 9293 3.10.7.4 lets the receiver
        // trim it ("one could ... trim"), or keep it.
        let cut = if seq_lt(edge, start) { start } else { edge };
        side.maybe.push((cut, data_end, fin));
        data_end = edge;
        fin = false;
    } else if bounded && fin && side.last_right_edge == Some(data_end) {
        // The FIN's sequence number is the right edge offered: outside the
        // window (RCV.NXT + RCV.WND), so the receiver may trim it (RFC 9293
        // 3.10.7.4) and owes no ACK for it; one that covers it shows the
        // receiver took it after all.
        side.maybe.push((data_end, data_end, true));
        fin = false;
    }
    if seq_lt(start, data_end) {
        side.ooo.push((start, data_end));
        if side.heard_end.is_some_and(|h| seq_lt(h, start))
            || side.shown_hole.is_some_and(|h| seq_lt(h, start))
        {
            side.early.push((start, data_end));
        }
    }
    if fin {
        side.heard_fin = Some(data_end);
    }
    fill_shown_hole(side, now, start, data_end);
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
        owe_in_order(side, now, start, direct, h);
    }
    if let (Some(f), Some(h)) = (side.heard_fin, side.heard_end)
        && f == h
    {
        side.heard_end = Some(h.wrapping_add(1));
        side.heard_fin = None;
        side.fin_taken = Some(h);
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

/// A data segment of a side's initial flight.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct Sent {
    /// When it went.
    at: i64,
    /// Its first sequence number and its length.
    seq: u32,
    len: u64,
    /// Its octets past any sent before.
    new: u64,
    /// The duplicate ACKs heard before it.
    dupacks: u64,
    /// A resend from the first data octet (old octets and new in one
    /// segment: no further segment).
    from_first: bool,
    /// From which flight index on it is out of the network: a Packet Too
    /// Big quoting it was delivered to the sender then.
    dropped: Option<usize>,
    /// A resend, with no new octets, of a segment a Packet Too Big quoted.
    resend: bool,
}

impl Sent {
    /// A segment of `new` octets, all new, at `at`.
    #[cfg(test)]
    fn fresh(at: i64, seq: u32, new: u64) -> Self {
        Self {
            at,
            seq,
            len: new,
            new,
            ..Self::default()
        }
    }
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

/// Text that begins before RCV.NXT and goes past it refreshes TS.Recent, as
/// text at RCV.NXT does: "`SEG.TSval` >= TS.Recent and SEG.SEQ <=
/// Last.ACK.sent" (RFC 7323 4.3), whatever its acknowledgment is.
/// Should TS.Recent be newer than it, what is older than it is stale too.
/// Text wholly before RCV.NXT sets none: "If the segment is outside the
/// window, reject it" (5.3 R2) comes before "record its timestamp", the next step.
fn refresh_recent(side: &mut Side, now: i64, rcv_nxt: Option<u32>, t: &Tcp) {
    let end = t.seq.wrapping_add(t.len());
    if let Some((val, _)) = t.options.timestamps
        && rcv_nxt.is_none_or(|n| seq_lt(n, end))
        && side
            .last_ack
            .is_some_and(|l| seq_lt(t.seq, l) && seq_lt(l, end))
        && side
            .window_timestamp
            .is_none_or(|(recent, _)| !seq_lt(val, recent))
    {
        side.window_timestamp = Some((val, now));
    }
}

/// Whether SACK `blocks` delivered to `side` tell of octets it sent that are
/// "previously unacknowledged and un-SACKed" (RFC 6675 2).
fn new_octets_sacked(side: &mut Side, blocks: &[(u32, u32)]) -> bool {
    let (Some(una), Some(max)) = (side.heard_una, side.snd_max) else {
        return false;
    };
    mark_sacked(&mut side.heard_sacked, una, max, blocks)
}

/// Whether what `side` heard of with SACK says that the octet at SND.UNA is
/// lost (RFC 6675 4, `IsLost`): three separate runs reported past it, or more
/// than two segments' octets, each segment of the most SMSS may be.
fn tells_of_a_loss(side: &Side) -> bool {
    let runs = side.heard_sacked.iter();
    let octets: u64 = runs.map(|(l, r)| u64::from(r.wrapping_sub(*l))).sum();
    side.heard_sacked.len() >= 3 || octets > 2 * side.peer_mss
}

/// Adds `blocks` to `sacked`, the runs `SACKed` between SND.UNA and SND.MAX
/// (RFC 6675 3, `Update`), and says whether they held octets new to it. A
/// block of octets never sent, or whose end is not past its start, tells
/// nothing.
pub(crate) fn mark_sacked(
    sacked: &mut Vec<(u32, u32)>,
    una: u32,
    max: u32,
    blocks: &[(u32, u32)],
) -> bool {
    sacked.retain(|(_, r)| seq_lt(una, *r));
    let mut new = false;
    for &(l, r) in blocks {
        if !seq_lt(l, r) || !seq_lt(una, r) || seq_lt(max, r) {
            continue;
        }
        let (mut l, mut r) = (if seq_lt(l, una) { una } else { l }, r);
        if sacked.iter().any(|(a, b)| seq_le(*a, l) && seq_le(r, *b)) {
            continue;
        }
        new = true;
        sacked.retain(|&(a, b)| {
            let apart = seq_lt(b, l) || seq_lt(r, a);
            if !apart {
                l = if seq_lt(a, l) { a } else { l };
                r = if seq_lt(r, b) { b } else { r };
            }
            apart
        });
        sacked.push((l, r));
    }
    new
}

/// TS.Recent for a segment at RCV.NXT, whatever its ACK: when `SEG.TSval`
/// is at least TS.Recent and SEG.SEQ at most Last.ACK.sent (RFC 7323 4.3),
/// recorded in the third step of 5.3, before the fourth reads the ACK. Whether the
/// segment surely passed PAWS: only such a one may move a window edge left.
fn record_recent(
    side: &mut Side,
    now: i64,
    rcv_nxt: Option<u32>,
    t: &Tcp,
    peer: Option<&wire::TcpOptions>,
) -> bool {
    let at_next = rcv_nxt == Some(t.seq);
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
        }) && side.maybe_recent.is_none_or(|(recent, delivered)| {
            now - delivered > PAWS_IDLE_US || !seq_lt(val, recent)
        });
        // Before its first ACK, a side that had the other's SYN has one to
        // send for it (a simultaneous open, RFC 9293 3.5).
        let last = side.last_ack.or(side.heard_first);
        if sure && last.is_some_and(|last| seq_le(t.seq, last)) {
            side.window_timestamp = Some((val, now));
        }
    }
    // Not surely at RCV.NXT, but at or before the last ACK sent: "If
    // SEG.TSval >= TS.Recent and SEG.SEQ <= Last.ACK.sent", TS.Recent may
    // be its TSval (RFC 7323 4.3), and an older TSval after it may fail
    // PAWS (5.3). DST 1439000040458: text at the ACK 59528, TSval
    // ...834, and then a duplicate of an older window update, TSval
    // ...737, which the receiver dropped by PAWS.
    if !at_next
        && side.syn.as_ref().is_some_and(|o| o.timestamps.is_some())
        && peer.is_some_and(|o| o.timestamps.is_some())
        && let Some((val, _)) = t.options.timestamps
        && side.last_ack.is_some_and(|last| seq_le(t.seq, last))
        && side
            .maybe_recent
            .is_none_or(|(recent, _)| !seq_lt(val, recent))
    {
        side.maybe_recent = Some((val, now));
    }
    // With text there that this side may have taken, the segment may be an
    // old one, below RCV.NXT (1062661: text without its timestamp was taken,
    // and an older ACK after it gave a smaller window).
    sure && !side.maybe_next
}

/// The window update of RFC 9293 3.10.7.4 on `side`, for an ACK in
/// SND.UNA..=SND.NXT whose right edge is `edge`, with all that came in order
/// before it ending at `rcv_nxt`. Only a segment `sure` to
/// be acceptable (at RCV.NXT) may move an edge left; any other only widens
/// it, so the monitor never holds the sender to a window it may have
/// dropped.
fn update_window(
    side: &mut Side,
    now: i64,
    rcv_nxt: Option<u32>,
    t: &Tcp,
    edge: u32,
    peer: Option<&wire::TcpOptions>,
) {
    let sure = record_recent(side, now, rcv_nxt, t, peer);
    if sure || side.latest_edge.is_none_or(|e| seq_lt(e, edge)) {
        side.latest_edge = Some(edge);
    }
    side.instant_edge = Some(match side.instant_edge {
        Some((at, e)) if at == now && seq_lt(edge, e) => (at, e),
        Some((at, _)) if at == now => (now, edge),
        // The first of an instant: what the side sends then may have gone
        // before it, by the window it had (905000012636).
        _ => match side.wl {
            Some((_, _, e)) if seq_lt(edge, e) => (now, e),
            _ => (now, edge),
        },
    });
    let takes = |wl: Option<(u32, u32, u32)>| match wl {
        None => true,
        Some((wl1, wl2, _)) => seq_lt(wl1, t.seq) || (wl1 == t.seq && seq_le(wl2, t.ack)),
    };
    // A segment wholly before RCV.NXT is not acceptable and sets no window.
    // RCV.NXT is at the last ACK sent, or past it up to all that came.
    let old = |nxt: Option<u32>| {
        nxt.is_some_and(|l| {
            let end = t.seq.wrapping_add(t.len());
            seq_lt(end, l) || (end == l && !t.is_empty())
        })
    };
    let narrower = side
        .wl_arrival
        .is_some_and(|(_, wl2, window)| seq_lt(edge, wl2.wrapping_add(window)));
    if takes(side.wl_arrival) && !old(side.last_ack) && !(narrower && old(rcv_nxt)) {
        side.wl_arrival = Some((t.seq, t.ack, edge.wrapping_sub(t.ack)));
    }
    // A segment surely taken narrows the window only when it is newer than
    // every update the side may have taken: one past RCV.NXT but within
    // the window the side offered may have set SND.WL1 ahead of it.
    let reach = side.wl_reach.map(|(wl1, wl2)| (wl1, wl2, 0));
    let firm = sure && takes(reach);
    let within = side.own_right_edge.is_none_or(|e| seq_le(t.seq, e));
    if takes(reach) && within && !old(side.last_ack) {
        side.wl_reach = Some((t.seq, t.ack));
    }
    let take = takes(side.wl);
    let wider = side.wl.is_none_or(|(_, _, e)| seq_lt(e, edge));
    if take && (firm || wider) || side.wl_unsure && wider {
        side.wl = Some((t.seq, t.ack, edge));
        side.wl_unsure = !sure;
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
                // The stack under test receives what the peer sent.
                let cap = self.held_runs.filter(|_| event.direction == Direction::In);
                self.delivered_within(event.time_us, ip, t, cap);
            } else if let Packet::Ip(ip) = &frame.packet
                && let Transport::Icmp {
                    kind, code, body, ..
                } = &ip.transport
            {
                self.path_mtu_told(event.time_us, ip.src.is_ipv6(), *kind, *code, body);
            }
        }
        self.owed_at_end(events.last().map_or(0, |e| e.time_us));
        self.initial_window_rules();
        self.skipped_at_end();
    }

    /// Text passed over in the last instant each side sent in.
    fn skipped_at_end(&mut self) {
        let left: Vec<_> = self
            .sides
            .values_mut()
            .filter_map(|side| Some((side.who?, side.skipped.take()?)))
            .collect();
        for (who, skipped) in left {
            self.flag_skipped(who, &skipped);
        }
    }

    /// `seq-skipped`, if a gap is left of what an instant passed over.
    fn flag_skipped(&mut self, who: Direction, skipped: &Skipped) {
        if let Some((from, to)) = skipped.gaps.first() {
            let detail = format!(
                "segment at {to} though nothing past {from} was ever sent: {} octets counted as sent never left (RFC 9293 3.3.1: SND.NXT moves by sending)",
                to.wrapping_sub(*from)
            );
            self.flag("seq-skipped", who, skipped.at, detail);
        }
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

    #[allow(
        clippy::too_many_lines,
        reason = "the rules on one segment sent, one after the other"
    )]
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
            self.sent_syn(now, key, t);
            let side = self.sides.entry(key).or_default();
            side.handshake_rtt.sent_syn(t, now);
            // Who sent it: a side may send nothing after its SYN, and what
            // it owes (an ACK) is still its own.
            side.who = Some(who);
            return;
        }
        // A half-open connection answers a segment it cannot take with an
        // empty ACK at ISN + 1 (RFC 9293 3.10.7.4 first check). When it is
        // that of a SYN the other end did not send, the ACK says nothing of
        // the connection the other end is on.
        if t.is_empty()
            && self.sides.get(&key).is_some_and(|s| {
                s.isn.is_some_and(|isn| t.seq == isn.wrapping_add(1))
                    && s.strange_acks.contains(&t.ack)
                    && s.heard_end.is_some_and(|nxt| seq_lt(nxt, t.ack))
            })
        {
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
        // What it was told by the first SYN it heard was agreed.
        let agreed = self.sides.get(&key).and_then(|s| {
            let bare = s.agreed_bare;
            s.syn.clone().map(|o| wire::TcpOptions {
                timestamps: o.timestamps.filter(|_| !bare),
                ..o
            })
        });
        self.options_rules(now, who, t, agreed.as_ref(), peer_syn.as_ref(), peer_syn_ts);
        self.mss_rule(now, who, ip, t, peer_syn.as_ref());
        self.window_rule(now, who, key, t);
        self.ack_rules(now, who, key, t);
        if t.has(flag::ACK) && !t.has(flag::RST) {
            let both = own_syn.as_ref().is_some_and(|o| o.wscale.is_some())
                && peer_syn.as_ref().is_some_and(|o| o.wscale.is_some());
            let shift = own_syn.as_ref().and_then(|o| o.wscale);
            let edge = t.ack.wrapping_add(scaled(both, shift, t.window));
            let side = self.sides.entry(key).or_default();
            offer(side, t.ack, edge);
        }
        let default_mss = if ip.src.is_ipv4() { 536 } else { 1220 };
        let smss = peer_syn
            .as_ref()
            .and_then(|o| o.mss)
            .map_or(default_mss, u64::from);
        self.sent_packet(key, t, ip.total_len);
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
        let floor = self.min_snd_mss(who);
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
        // no timeout.) So does a resend at SND.UNA once SACK reported what
        // came after it: loss recovery, which by time needs no third
        // duplicate ACK (RFC 8985 6.2).
        if (timer || !side.heard_sacked.is_empty())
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
            side.initial_flight.push(Sent {
                at: now,
                seq: t.seq,
                len,
                new,
                dupacks: side.initial_dupacks,
                from_first,
                ..Sent::default()
            });
        } else if side.initial_open
            && open
            && side.initial_flight.iter().any(|f| {
                f.dropped.is_some()
                    && seq_le(f.seq, t.seq)
                    && seq_lt(t.seq, f.seq.wrapping_add(f.len as u32))
            })
        {
            side.initial_flight.push(Sent {
                at: now,
                seq: t.seq,
                len,
                dupacks: side.initial_dupacks,
                resend: true,
                ..Sent::default()
            });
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
        // A resend in the instant a notice about it came is the notice's,
        // whatever timer was due then (stream lab 483).
        let notice = side.told_too_big.contains(&(now, t.seq));
        if (timer || again) && !notice && retransmission && open && side.heard_una == Some(t.seq) {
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
            side.loss_dupacks = (0, 0);
        }
        // Under Linux's floor a full-sized segment is the floor's.
        let smss = smss.max(floor);
        let limited = side.loss_window.is_some()
            && !retransmission
            && len > 0
            && len <= smss
            && side.loss_dupacks.1 < side.loss_dupacks.0.min(2);
        if limited {
            side.loss_dupacks.1 += 1;
        } else if !open {
            // A zero-window probe goes by the probe timer whatever cwnd is
            // (RFC 9293 3.8.6.1): it is not counted in the loss window (DST
            // 1427000053171: one octet into a window an old ACK shut, after
            // a resend of 1460).
        } else if let Some((sent, flagged, identified)) = side.loss_window {
            side.loss_segments.push((t.seq, len));
            let total = sent + len;
            side.loss_window = Some((total, flagged || total > smss, identified));
            if !flagged && total > smss {
                let detail = format!(
                    "{total} octets of data sent after a retransmission timeout, before any new data was acknowledged: over LW = 1 SMSS (at most the peer's MSS, {smss}) (RFC 5681 3.1: \"upon a timeout ... cwnd MUST be set to no more than the loss window, LW, which equals 1 full-sized segment\")"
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
    /// before any was acknowledged: it "MUST NOT be more than" 2, 3 or 4
    /// segments by SMSS, and IW = that many SMSS octets. A stack with an
    /// initial window of its own is told apart later, by what it sent
    /// ([`FirstWindow`]). The sender's SMSS is known when its largest segment
    /// equals the peer's MSS (the most it may be). Otherwise it lies between
    /// the two, and only what no SMSS there allows is a MUST failure; what
    /// only the peer's MSS would forbid is a note. Zero-window probes are not
    /// counted.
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
            // Under Linux's floor, SMSS is the floor's.
            let floor = self.min_snd_mss(who);
            let hi = if side.peer_mss < floor && side.largest <= floor {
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
            let mut first_window = FirstWindow {
                segments: 0,
                octets: 0,
                syn_resends: side.syn_resends,
            };
            let max_segments = iw_segments(lo).max(side.initial_ptb_smss.map_or(0, iw_segments));
            let max_octets = initial_window_max(lo, hi);
            let (mut over_segments, mut over_octets, mut over_peer) = (None, None, None);
            // Only with SACK (RFC 8985 7.1; Linux `tcp_schedule_loss_probe`).
            let has_sack = [Some(side), self.sides.get(&reverse(key))]
                .iter()
                .all(|s| s.is_some_and(|s| s.syn.as_ref().is_some_and(|o| o.sack_permitted)));
            let probe = has_sack
                .then(|| tail_loss_probe(&side.initial_flight, side.handshake_rtt.least, hi))
                .flatten();
            let flight = &side.initial_flight;
            for (k, sent) in flight.iter().enumerate() {
                if probe == Some(k) || sent.resend {
                    continue;
                }
                let (count, octets) = in_network(flight, k, probe);
                let (at, dupacks) = (&sent.at, &sent.dupacks);
                let limited = (*dupacks).min(2);
                // Without what limited transmit let go (RFC 3042), which is
                // on top of any initial window (300005472051: Linux's ten
                // segments, and an eleventh on a duplicate ACK).
                first_window.segments = first_window.segments.max(count.saturating_sub(limited));
                let own = octets.saturating_sub(limited * hi);
                first_window.octets = first_window.octets.max(own);
                if over_segments.is_none() && count > max_segments + limited {
                    over_segments = Some((*at, count));
                }
                if over_octets.is_none() && octets > max_octets + limited * hi {
                    over_octets = Some((*at, octets));
                }
                let is_over_peer =
                    count > iw_segments(hi) + limited || octets > initial_window(hi) + limited * hi;
                if over_peer.is_none() && is_over_peer {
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
                && let Some(Sent { at, .. }) = side
                    .initial_flight
                    .iter()
                    .enumerate()
                    .filter(|(k, f)| !f.resend && probe != Some(*k))
                    .map(|(_, f)| f)
                    .skip(1)
                    .find(|f| f.dupacks == 0 && !f.from_first)
            {
                found.push((who, key.1, *at, first_window, "initial-window-syn-lost", format!(
                    "{} segments of new data sent before any was acknowledged, after this side retried its handshake (SYN resends: {}): over the one segment RFC 5681 3.1 allows (\"if the SYN or SYN/ACK is lost, the initial window used by a sender after a correctly transmitted SYN MUST be one segment consisting of at most SMSS bytes\")",
                    side.initial_flight.iter().filter(|f| !f.from_first && !f.resend).count(),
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

    #[allow(
        clippy::too_many_lines,
        reason = "what a SYN sent tells: a new connection, a resend, a crossing"
    )]
    fn sent_syn(&mut self, now: i64, key: Key, t: &Tcp) {
        // The SYN the other end last sent, by the ACK that answers it.
        let answers = self.sides.get(&reverse(&key)).and_then(|o| {
            let first = o.isn?.wrapping_add(1);
            Some(first..=o.snd_max.unwrap_or(first))
        });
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
        // A SYN,ACK that answers a SYN the other end did not send (a forged
        // one, or an old one again), after the SYN or the SYN,ACK on the same
        // ISN that the other end takes: it discards this one for its ACK (RFC
        // 9293 3.10.7.3 first check, 3.10.7.4), and what the first says is
        // agreed.
        let own = |ack: u32| {
            answers
                .as_ref()
                .is_some_and(|a| seq_le(*a.start(), ack) && seq_le(ack, *a.end()))
        };
        if t.has(flag::ACK)
            && side.isn == Some(t.seq)
            && side.syn_ack.is_none_or(own)
            && !own(t.ack)
        {
            side.strange_acks.push(t.ack);
            return;
        }
        let resent = side.isn == Some(t.seq)
            && side.syn.is_some()
            && side.syn_flags == t.flags & flag::ACK
            && !solicited;
        // A new ISN is a new connection on the same ends; a passive side's
        // first SYN,ACK keeps what it heard of the peer's SYN.
        // So is a first SYN with no ACK: what came before it met no
        // connection, and was answered with a reset (1410000147811).
        if side
            .isn
            .map_or_else(|| !t.has(flag::ACK), |isn| isn != t.seq)
        {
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
        } else if t.has(flag::ACK) && side.heard_end.is_none() {
            // Its first SYN met the peer's on the way out of the link: the
            // SYN,ACK names the SYN it heard (1413000000354).
            side.heard_end = Some(t.ack);
        } else if solicited
            && side.heard_end != Some(t.ack)
            && side.heard_first != Some(t.ack)
            && side.syn_ack != Some(t.ack)
        {
            // The same ISN answering another SYN it heard (a listener back
            // in LISTEN whose ISN clock had not moved, 12003894): RCV.NXT
            // is this SYN,ACK's ACK, and the ACKs before it were another
            // connection's. A SYN,ACK for the SYN that set RCV.NXT takes
            // nothing back: a FIN may have come before it left
            // (500100031135, a simultaneous open).
            side.heard_end = Some(t.ack);
            side.heard_first = Some(t.ack);
            side.ooo.clear();
            side.last_ack = None;
            // So were the options of the SYN,ACKs before it.
            side.syn = None;
            side.syn_tsval = None;
            // Its window too is this connection's: the edge another one
            // offered is not this one's (DST 1442000005193: a forged SYN's
            // connection offered 2 octets more; the peer's zero-window probe
            // at the edge this one offered was then taken as in the window).
            side.own_right_edge = None;
        }
        if t.has(flag::ACK) {
            // A SYN,ACK offers its window from its ACK (never scaled, RFC
            // 7323 2.2): text past it is owed no ACK (102442, ours>formal:
            // 1440 octets for a window of 184).
            let edge = t.ack.wrapping_add(u32::from(t.window));
            offer(side, t.ack, edge);
        }
        if t.has(flag::ACK) && side.last_ack.is_none() {
            // "Last.ACK.sent holds the ACK field from the last segment sent"
            // (RFC 7323 4.3).
            side.last_ack = Some(t.ack);
        }
        if t.has(flag::ACK) {
            side.syn_ack = Some(t.ack);
        }
        side.syn_resends += u32::from(resent);
        side.syn_resent |= resent;
        if t.has(flag::ACK) && side.syn_sends > 0 && side.syn_flags == 0 && !side.syn_crossed {
            side.syn_crossed = true;
        }
        side.syn_sends += 1;
        side.syn_flags = t.flags & flag::ACK;
        side.syn_window = t.window;
        // A SYN sent again on the same ISN may name another MSS (Linux lowers
        // it after timeouts); the other end may have taken the first, and
        // keeps it (Linux tcp_check_req keeps the request's MSS): the
        // largest of them binds (300002637006).
        let mss = match (side.syn.as_ref().and_then(|o| o.mss), t.options.mss) {
            (Some(old), Some(new)) if resent || side.isn == Some(t.seq) => Some(old.max(new)),
            (_, new) => new,
        };
        side.syn = Some(wire::TcpOptions {
            mss,
            ..t.options.clone()
        });
        if side.syn_tsval.is_none() {
            side.syn_tsval = t.options.timestamps.map(|(v, _)| v);
        }
        // The data a SYN carries is sent too, and stays sent when a later
        // SYN or SYN,ACK on the same ISN carries none.
        let end = t.seq.wrapping_add(t.len());
        side.snd_max = match side.snd_max {
            Some(max) if side.isn == Some(t.seq) && seq_lt(end, max) => Some(max),
            _ => Some(end),
        };
        side.isn = Some(t.seq);
        side.initial_open = true;
        side.initial_flight.clear();
        side.initial_dupacks = 0;
        if let Some((val, _)) = t.options.timestamps {
            side.last_tsval = Some((now, val));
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

    /// The floor of `who`'s segment size.
    fn min_snd_mss(&self, who: Direction) -> u64 {
        self.peer_min_snd_mss
            .filter(|_| who == Direction::In)
            .unwrap_or(MIN_SND_MSS)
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
            let floor = (t.payload.len() + t.options_len) as u64 <= self.min_snd_mss(who);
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
            side.wl_arrival
                .zip(side.heard_una)
                .map(|((_, _, window), una)| una.wrapping_add(window)),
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
        side.early.retain(|(_, e)| seq_lt(ack, *e));
        // The hole's first octet came ahead of its turn and was dropped:
        // nothing past it was in order either, however it came. A prompt ACK
        // that stops inside text that came early shows it, with SACK or
        // without (1400000191963: no SACK, the early table full).
        let dropped = side.early.iter().any(|(s, _)| seq_le(*s, ack));
        let sack_hole = t.options.sack.iter().any(|(l, _)| seq_lt(ack, *l));
        if sack_hole || dropped {
            side.owed_acks.retain(|o| {
                !((o.from_ooo || dropped) && seq_lt(ack, o.end) && now - o.at <= 500_000)
            });
        }
        // An ACK is RCV.NXT (RFC 9293 3.4): one below the text counted in
        // order says the receiver does not hold it in order, so text that
        // comes past it is early (DST 1438000000050: 828..836 came after
        // ACK 755 with SACK 787..827, and 755..787 was dropped; DST
        // 1439000000053, no SACK, 78..79 after ACK 18).
        side.shown_hole = side
            .heard_end
            .is_some_and(|h| seq_lt(ack, h))
            .then_some(ack);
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

    #[allow(
        clippy::too_many_lines,
        reason = "each rule on an ACK number, one after the other"
    )]
    fn ack_rules(&mut self, now: i64, who: Direction, key: Key, t: &Tcp) {
        if !t.has(flag::ACK) || t.has(flag::RST) {
            return;
        }
        let side = self.sides.entry(key).or_default();
        let back = side.last_ack.is_some_and(|last| seq_lt(t.ack, last));
        take_later_syn_ack(side, t.ack);
        side.maybe_next = false;
        take_unknown(side, now, t.ack);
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
        // RFC 7323 5.4 lets the clock tick once in 1 ms at the fastest. A value
        // that looks earlier (5.3) is a later one only if so many ticks fit
        // into the time since the last.
        let tsval_back = match (t.options.timestamps, side.last_tsval) {
            (Some((val, _)), Some((at, last))) => {
                let ticks = i64::from(val.wrapping_sub(last));
                seq_lt(val, last) && ticks > (now - at) / 1000 + 1
            }
            _ => false,
        };
        if let Some((val, _)) = t.options.timestamps {
            side.last_tsval = Some((now, val));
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

    /// A packet of `len` octets of IP that carries `t`: the longest with
    /// data, its options too.
    fn sent_packet(&mut self, key: Key, t: &Tcp, len: usize) {
        if !t.payload.is_empty() {
            let side = self.sides.entry(key).or_default();
            side.largest_packet = side.largest_packet.max(len);
        }
    }

    #[allow(
        clippy::too_many_lines,
        reason = "what a send tells: the timer's inference, the flight, the backoff"
    )]
    fn track_send(&mut self, now: i64, who: Direction, key: Key, t: &Tcp, smss: u64) {
        let has_sack = [key, reverse(&key)].iter().all(|k| {
            let syn = self.sides.get(k).and_then(|side| side.syn.as_ref());
            syn.is_some_and(|options| options.sack_permitted)
        });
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
        // Or: nothing that calls for a resend came since this side last
        // sent sequence space, a timeout's least ago (Linux TCP_RTO_MIN):
        // a pure ACK it sent between answers what it was given, not a loss
        // (300002671405).
        let since_seq = side.last_sent_seq_us.map_or(i64::MAX, |s| now - s);
        let since_dup = side.last_heard_dup_us.map_or(i64::MAX, |h| now - h);
        let unprompted = since_seq >= 200_000 && since_dup >= since_seq;
        if !t.is_empty() {
            side.last_sent_seq_us = Some(now);
        }
        self.congestion_rules(
            now,
            who,
            key,
            t,
            smss,
            (quiet && since_sent.min(since_heard) >= 50_000) || unprompted,
        );
        let side = self.sides.entry(key).or_default();
        let end = t.seq.wrapping_add(t.len());
        let over = side.skipped.take_if(|s| s.at != now);
        if let Some(skipped) = &mut side.skipped {
            skipped.fill(t.seq, end);
        }
        if let Some(max) = side.snd_max
            && seq_lt(max, t.seq)
        {
            let gaps = &mut side
                .skipped
                .get_or_insert(Skipped {
                    at: now,
                    gaps: vec![],
                })
                .gaps;
            gaps.push((max, t.seq));
            side.snd_max = Some(t.seq);
        }
        if let Some(over) = over {
            self.flag_skipped(who, &over);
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
        // Nor is a resend at the instant a duplicate ACK arrives: loss
        // recovery made it (RFC 5681 3.2, RFC 6675 5; 200001822811, 930224).
        let answered = side.snd_max.is_some_and(|m| seq_lt(t.seq, m))
            && (side.last_heard_dup_us == Some(now)
                || shut && side.last_heard_us.is_some_and(|h| now - h < 10_000));
        // The retransmission timer resends "the earliest segment that has
        // not been acknowledged" (RFC 6298 5.4): a send that leaves SND.UNA
        // as this side heard it out is no timer's. After a timeout the
        // stack sends on from where the resend ended as the window lets
        // it, at arrivals or the instant of a write (DST seeds
        // 1423000017146, 1423000016319, 1422800000770), as Linux sends the
        // rest marked lost (`tcp_xmit_retransmit_queue`).
        let earliest = side
            .heard_una
            .is_none_or(|u| seq_le(t.seq, u) && seq_lt(u, end));
        // A tail loss probe is new text or the last segment again, and "the
        // sender MUST re-arm the RTO timer" after it (RFC 8985 7.3): the time
        // before it is no gap of that timer, and a series begins with it.
        let is_last = side.snd_max.is_some_and(|m| seq_le(m, end));
        // One at a time: the next only after an ACK at the last one's end or past it
        // (7.4.2). A resend of the last segment that could be a probe starts a
        // new series, so a timer that first fires then and doesn't double once
        // (RFC 6298 5.5) is not seen for that one gap; the gaps after it are
        // judged.
        let probe_answered =
            (side.probe_end).is_none_or(|end| side.heard_una.is_some_and(|una| seq_le(end, una)));
        let waits = side.heard_una.is_some() && side.heard_una != side.snd_max;
        let since_timer = side.timer_from.map_or(since_seq, |from| now - from);
        if has_sack
            && is_last
            && waits
            && (!t.payload.is_empty() || t.has(flag::FIN))
            && probe_answered
            && probe_due(since_seq, since_timer, side.rtt.least)
        {
            side.generation += 1;
            side.probe_end = Some(end);
            side.timer_from = Some(now);
        }
        // Nor is loss recovery's resend of the hole, which RACK's timer may
        // send a while after the SACK (RFC 8985 6.2): the retransmission
        // timer runs on from before it, set by an RTO that may be older
        // than the round trip the SACK gave. So where the timer itself sends
        // first after a SACK, one gap is not judged.
        let recovers = earliest
            && side.snd_max.is_some_and(|m| seq_lt(t.seq, m))
            && std::mem::take(&mut side.hole_told);
        let answered = answered || recovers;
        // The series is SND.UNA's, wherever the segment that covers it
        // begins (300006657626: a FIN alone, then with the text before it).
        if !t.is_empty() && !keep_alive && !answered && earliest {
            let generation = side.generation;
            let first = side.heard_una.unwrap_or(t.seq);
            side.sends.entry(first).or_default().push((now, generation));
        }
        // A probe left out as an answer may as well be the timer's: the
        // series is not judged across it.
        if answered {
            side.generation += 1;
        }
        if earliest {
            side.sacked_sent_again.clear();
        } else if (side.heard_sacked.iter()).any(|(l, r)| seq_lt(t.seq, *r) && seq_lt(*l, end)) {
            side.sacked_sent_again.push((t.seq, end));
        }
        if !t.is_empty() && !keep_alive {
            let again = side.snd_max.is_some_and(|m| seq_lt(t.seq, m));
            side.rtt.sent(t.seq, end, now, again);
            if again || !waits {
                side.timer_from = Some(now);
            }
            if side.snd_max.is_none_or(|m| seq_lt(m, end)) {
                side.snd_max = Some(end);
            }
        }
    }

    /// A segment delivered, its receiver's cap of held runs not known.
    #[cfg(test)]
    fn delivered(&mut self, now: i64, ip: &wire::Ip, t: &Tcp) {
        self.delivered_within(now, ip, t, None);
    }

    /// A segment delivered to a receiver that holds at most `cap` runs of
    /// out-of-order text, when known ([`Monitor::held_runs`]).
    #[allow(
        clippy::too_many_lines,
        reason = "the receiver's view of one segment, step by step as RFC 9293 3.10.7.4 takes it"
    )]
    fn delivered_within(&mut self, now: i64, ip: &wire::Ip, t: &Tcp, cap: Option<usize>) {
        // The receiver's view: the key of the receiver's own sends.
        let key = reverse(&key_of(ip, t));
        // The sender's SYN of the connection this segment is on: of its SYNs
        // on these ends (its latest and those before it with other ISNs),
        // the one whose ISN is nearest below SEG.SEQ (DST 1435500001759,
        // gvisor>ours: a second SYN,ACK with a new ISN and no Window Scale
        // option, sent before the ACK on the first one came, left that
        // ACK's window unscaled here).
        let sender_syn = self.sides.get(&key_of(ip, t)).and_then(|s| match s.isn {
            Some(isn) if !t.has(flag::SYN) => s
                .before
                .iter()
                .cloned()
                .chain(s.syn.clone().map(|o| (isn, o)))
                .min_by_key(|(old, _)| t.seq.wrapping_sub(old.wrapping_add(1)))
                .map(|(_, o)| o),
            _ => s.syn.clone(),
        });
        let may_drop = self.may_drop.contains(&(now, t.sport, t.dport, t.seq));
        let side = self.sides.entry(key).or_default();
        side.heard_count += 1;
        side.last_heard_us = Some(now);
        if (t.payload.is_empty() && !t.has(flag::FIN)) || !t.options.sack.is_empty() {
            side.last_heard_dup_us = Some(now);
        }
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
                // A TIME-WAIT kept by RFC 1337 keeps the reset's TSval as
                // TS.Recent and echoes it (Linux tcp_timewait_state_process:
                // `if (tmp_opt.saw_tstamp) WRITE_ONCE(tcptw->tw_ts_recent,
                // tmp_opt.rcv_tsval)` after the in-window reset is not killed
                // under sysctl_tcp_rfc1337; seed 300002956563).
                if let Some((val, _)) = t.options.timestamps {
                    side.heard_tsvals.entry(val).or_insert(now);
                }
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
        // All of it below RCV.NXT: not acceptable, and its ACK is not read.
        let is_old = !t.has(flag::SYN)
            && rcv_nxt.is_some_and(|n| seq_le(t.seq.wrapping_add(t.len().max(1)), n));
        if t.has(flag::ACK) && !is_old && side.isn.is_some_and(|iss| t.ack == iss.wrapping_add(1)) {
            side.handshake_rtt.acked(t, now);
            let both = [side.rtt.least, side.handshake_rtt.least];
            side.rtt.least = both.into_iter().flatten().min();
            if !side.handshake_ended {
                side.handshake_ended = true;
                side.handshake_echo = t.options.timestamps.map(|(_, e)| e);
            }
        }
        side.agreed_bare |= t.has(flag::SYN)
            && side.heard_end.is_none()
            && side.isn.is_some()
            && t.options.timestamps.is_none();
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
        // An ACK below SND.UNA - MAX.SND.WND, once the peer gave any window,
        // be it 0: the segment is discarded (RFC 5961 5.2).
        let old_ack = t.has(flag::ACK)
            && side.wl.is_some()
            && side
                .heard_una
                .is_some_and(|una| seq_lt(t.ack, una.wrapping_sub(side.max_heard_window)));
        if stale_timestamp(side, now, t, sender_syn.as_ref()) {
            // PAWS (RFC 7323 5.3) by the TSecr this side last sent: the
            // receiver's TS.Recent may be older, so it may take the data.
            if !t.is_empty() {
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
                side.heard_first = side.heard_end;
                side.ooo.clear();
                side.heard_fin = None;
                if side.syn.is_some() && side.own_right_edge.is_none() {
                    // What this side's SYN offered counts from here: text
                    // past it is a probe (stream lab 7347).
                    let first = t.seq.wrapping_add(1);
                    offer(side, first, first.wrapping_add(u32::from(side.syn_window)));
                }
            } else if t.has(flag::ACK)
                && side.last_ack.is_none()
                && side.heard_first != Some(t.seq.wrapping_add(t.len()))
            {
                side.later_syn_ack = Some(t.clone());
            } else if let Some(heard) = side.heard_end
                && !t.payload.is_empty()
            {
                // A later SYN with text past RCV.NXT is acceptable ("RCV.NXT
                // =< SEG.SEQ+SEG.LEN-1 < RCV.NXT+RCV.WND"), and its SYN, below
                // RCV.NXT, is trimmed: "only the new parts are processed"
                // (RFC 9293 3.10.7.4). Linux answers it with a challenge ACK
                // and takes nothing (tcp_validate_incoming), so the text may
                // be taken or not (300002795600).
                let first = t.seq.wrapping_add(1);
                let data_end = first.wrapping_add(t.payload.len() as u32);
                if seq_lt(heard, data_end) {
                    side.maybe.push((first, data_end, t.has(flag::FIN)));
                }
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
                // An ACK of another incarnation's numbers (a forged SYN or
                // a replayed one made this side answer anew, 903000010404):
                // "If the segment acknowledgment is not acceptable", in
                // SYN-RECEIVED, its text is not taken (RFC 9293 3.10.7.4).
                || t.has(flag::ACK) && side.isn.is_some_and(|iss| !seq_lt(iss, t.ack))
                || old_ack;
            let past_cap = cap.is_some_and(|most| opens_run_past(side, t.seq, data_end, most));
            if too_old || past_cap {
                side.maybe_next |= rcv_nxt == Some(t.seq);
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
            side.wl_arrival = Some((t.seq, t.ack, u32::from(t.window)));
            side.max_heard_window = side.max_heard_window.max(u32::from(t.window));
            side.latest_edge = Some(edge);
            let advanced = side.heard_una.is_none_or(|u| seq_lt(u, t.ack));
            side.heard_una = Some(t.ack);
            if !may_drop {
                side.sure_una = Some(t.ack);
            }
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
            // MAX.SND.WND counts the windows of segments the receiver
            // reads: one wholly below RCV.NXT is not acceptable and is
            // dropped before its ACK is read (RFC 9293 3.10.7.4; Linux
            // `tcp_validate_incoming` before `tcp_ack`, which alone moves
            // `max_window`). DST 1432500002969 (ours>gvisor): the ACK of
            // the SYN,ACK, 29184 << 7, came after the first 1128 octets.
            // So is one that begins past every window offered, and one
            // whose ACK is too old.
            let reaches = t.seq.wrapping_add(t.len().saturating_sub(1));
            let read = !old_ack
                && rcv_nxt.is_none_or(|n| !seq_lt(reaches, n))
                && side.own_right_edge.is_none_or(|e| seq_le(t.seq, e));
            if read {
                side.max_heard_window = side.max_heard_window.max(edge.wrapping_sub(t.ack));
            }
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
            if duplicate && side.loss_window.is_some() {
                side.loss_dupacks.0 += 1;
            }
            if advanced {
                side.heard_una = Some(t.ack);
                side.timer_from = Some(now);
                side.loss_window = None;
                side.dupacks = 0;
            }
            side.rtt.acked(t, now);
            // An ACK of octets only a segment it may have dropped whole
            // acknowledged before is new to it if that one was dropped: its
            // SND.UNA moves now, and the timer restarts (RFC 6298 5.3; DST
            // seed 1420500000886). A segment whose ACK it does not read is
            // dropped too (300018247613: a FIN sent again; 300019720891:
            // past the window).
            let surely_advanced =
                read && !may_drop && side.sure_una.is_none_or(|u| seq_lt(u, t.ack));
            if surely_advanced {
                side.sure_una = Some(t.ack);
            }
            // A window that opens again (past the edge last given) ends a
            // series of zero-window probes as much as a new maximum does.
            let reopened = side.latest_edge.is_some_and(|e| seq_lt(e, edge));
            // New SACK information: what is resent next may be loss
            // recovery's (RFC 6675 5, RFC 8985), not the timer's, and a
            // timer series restarts after it (fan-out 2026-11-30,
            // 13619737: a segment SACKed past a hole, the hole resent at
            // once, the timer's resend 1 s later).
            let new_sack = side.syn.as_ref().is_some_and(|o| o.sack_permitted)
                && sender_syn.as_ref().is_some_and(|o| o.sack_permitted)
                && new_octets_sacked(side, &t.options.sack);
            // So is a report of octets that went again after the segment at
            // SND.UNA: RACK takes that one for lost (RFC 8985 6.2;
            // 300085001456, ours>smol).
            let reported = |&(from, to): &(u32, u32)| {
                let mut blocks = t.options.sack.iter();
                blocks.any(|(l, r)| seq_le(*l, from) && seq_le(to, *r))
            };
            let sacked_again = side.sacked_sent_again.iter().any(reported);
            if advanced
                || surely_advanced
                || widened
                || reopened
                || new_sack
                || sacked_again
                || third_dupack
            {
                side.generation += 1;
            }
            side.hole_told = new_sack || sacked_again || side.hole_told && !advanced;
            if side
                .isn
                .is_some_and(|isn| seq_lt(isn.wrapping_add(1), t.ack))
            {
                side.initial_open = false;
            } else if side.initial_open
                && !side.initial_flight.is_empty()
                && !advanced
                && (t.payload.is_empty() && !t.has(flag::FIN) || new_sack)
            {
                // With SACK also a segment with text: "a segment that
                // arrives carrying a SACK block that identifies previously
                // unacknowledged and un-SACKed octets between HighACK and
                // HighData" (RFC 6675 2).
                side.initial_dupacks += 1;
                // DupThresh, or the first segment is lost: loss recovery
                // (RFC 5681 3.2, RFC 6675 5) sets what may go from here, not
                // the initial window.
                if side.initial_dupacks >= 3 || tells_of_a_loss(side) {
                    side.initial_open = false;
                }
            }
            let recent = side.window_timestamp;
            refresh_recent(side, now, rcv_nxt, t);
            if una.is_none_or(|u| seq_le(u, t.ack)) {
                update_window(side, now, rcv_nxt, t, edge, sender_syn.as_ref());
            } else {
                // An old ACK no older than SND.UNA - MAX.SND.WND (RFC 5961
                // 5.2) is ignored, but the segment's timestamp was recorded
                // before it was read (RFC 7323 5.3 R3; Linux `tcp_ack`,
                // `old_ack:` "Update TS.Recent"). 1419000015752: a resend
                // with an old ACK set TS.Recent, and the reordered segment
                // after it failed PAWS.
                if una.is_some_and(|u| !seq_lt(t.ack, u.wrapping_sub(side.max_heard_window))) {
                    record_recent(side, now, rcv_nxt, t, sender_syn.as_ref());
                }
                if side.taken_una.is_none_or(|u| seq_le(u, t.ack))
                    && side.latest_edge.is_none_or(|e| seq_lt(e, edge))
                {
                    // Older than an ACK that may have been dropped: its
                    // window may count.
                    side.latest_edge = Some(edge);
                }
            }
            let end = t.seq.wrapping_add(t.len());
            let old = rcv_nxt.is_some_and(|n| seq_lt(end, n) || end == n && !t.is_empty());
            // Text at a closed window may be dropped with its ACK (RFC 9293
            // 3.10.7.4 first check: to take it is a "should").
            let closed = !t.is_empty()
                && side
                    .own_right_edge
                    .zip(rcv_nxt)
                    .is_some_and(|(edge, n)| seq_le(edge, n));
            // A segment carried in overlapping fragments may have been
            // dropped whole: its TSval is not surely TS.Recent (RFC 7323
            // 4.3; 1410600011087, where the next echo was the older TSval).
            // So may text at a closed window: "If the RCV.WND is zero, no
            // segments will be acceptable" (RFC 9293 3.10.7.4), and R2
            // rejects before R3 records (RFC 7323 5.3); Linux
            // `tcp_sequence` drops text past the window unless the receive
            // queue is empty, before `tcp_ack`. DST 1448000021549 (chaos
            // lab, ours): such text from before RCV.NXT to past it came
            // first, an older ACK-only segment with a wider edge after, and
            // the receiver took that one's window.
            if may_drop || closed {
                side.window_timestamp = recent;
            }
            if !old && !closed && side.taken_una.is_none_or(|u| seq_lt(u, t.ack)) {
                side.taken_una = Some(t.ack);
            }
        }
    }

    /// A Packet Too Big (`ICMPv6` type 2) or Fragmentation Needed (ICMP type
    /// 3 code 4) delivered to a sender whose segments are longer than the MTU
    /// it names: the sender resends at once at the lowered size, and that
    /// resend is no timer's. Linux does so
    /// (`tcp_v4_mtu_reduced` and `tcp_v6_mtu_reduced` call
    /// `tcp_simple_retransmit`, which does not back off), and RFC 1191 and
    /// RFC 8201 let the sender retransmit at the new size. A retransmission
    /// series restarts there, and the resend is not taken for a timer's
    /// (no loss window opens). A segment the link refused as too large
    /// never left: it is taken out of the open loss window, so the resend
    /// at the new size is not counted twice.
    fn path_mtu_told(&mut self, now: i64, v6: bool, kind: u8, code: u8, body: &[u8]) {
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
        if v.protocol != 6 {
            return;
        }
        let key = (
            v.src,
            u16::from_be_bytes([p[0], p[1]]),
            v.dst,
            u16::from_be_bytes([p[2], p[3]]),
        );
        if let Some(side) = self.sides.get_mut(&key) {
            // The notice may quote a short segment while longer ones are on
            // the way: what matters is whether any is over the MTU it names.
            let headers = if v6 { 40 + 20 } else { 20 + 20 };
            // With its TCP options (DST 1433000027298: 1448 octets with
            // timestamps are 1500, over a Fragmentation Needed of 1497).
            let longest = (side.largest as usize + headers).max(side.largest_packet);
            if quoted_len.max(longest) <= mtu {
                return;
            }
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
            // The quoted segment, over the MTU, was dropped (see `in_network`).
            let now_at = side.initial_flight.len();
            if side.initial_open
                && quoted_len > mtu
                && let Some(f) = side
                    .initial_flight
                    .iter_mut()
                    .find(|f| !f.resend && f.dropped.is_none() && Some(f.seq) == seq)
            {
                f.dropped = Some(now_at);
            }
            side.told_too_big.retain(|(at, _)| *at == now);
            side.told_too_big.extend(seq.map(|q| (now, q)));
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
            let closed = self
                .closed
                .iter()
                .find(|(own, remote, _)| *own == key.1 && *remote == key.3)
                .map(|c| c.2);
            for o in &side.owed_acks {
                if closed.is_some_and(|c| o.at <= c && c - o.at <= 500_000) {
                    continue;
                }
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
                    if flat(&times) {
                        out.push((*seq, times));
                    }
                }
            }
        }
        out
    }
}

/// The index in an initial flight (when, new octets, duplicate ACKs, from
/// the first octet) of a tail loss probe of new data, which no congestion
/// window bounds: RFC 8985 7.3, "the sender SHOULD transmit a previously
/// unsent data segment, if one exists and the receive window allows", at PTO = 2 SRTT, 1 s with no RTT sample (7.2); Linux sends it
/// from `tcp_send_loss_probe` with `tcp_write_xmit(..., push_one = 2)`,
/// "Force out a loss probe pkt" (`cwnd_quota = 1`), its timeout
/// (`tcp_schedule_loss_probe`) `srtt_us >> 2`, twice SRTT, plus
/// `TCP_TIMEOUT_MIN_US` (2 ms) with more than one packet out. It is the
/// flight's first segment of new data, at most `smss` octets, alone at its
/// instant, at least that long after the send before it, the handshake's
/// round trip (`rtt`) the first SRTT.
/// DST round 513, 300002910943 (smol>linux, Linux 7.3.9): ten segments of
/// 1440 by 6.47 ms, both ACKs dropped, an eleventh at 13.74 ms. More may follow
/// it: 971595 (ours>linux), a twelfth on a duplicate ACK after the probe.
fn tail_loss_probe(flight: &[Sent], rtt: Option<i64>, smss: u64) -> Option<usize> {
    (1..flight.len()).find(|&k| {
        let Sent {
            at,
            new,
            from_first,
            resend,
            ..
        } = flight[k];
        let before = flight[k - 1].at;
        let is_alone = at > before && flight.get(k + 1).is_none_or(|next| next.at > at);
        // A resend starts the retransmission timer again (RFC 6298 5.5).
        let again = flight[..k].iter().rfind(|f| f.from_first || f.resend);
        let is_due = probe_due(at - before, at - again.unwrap_or(&flight[0]).at, rtt);
        !from_first && !resend && new <= smss && is_alone && is_due
    })
}

/// The smallest round trip a sender has measured, which its SRTT is no less than.
#[derive(Clone, Debug, Default)]
pub(crate) struct RoundTrip {
    pub(crate) least: Option<i64>,
    timed: Vec<Timed>,
    /// How many SYNs and how many SYN,ACKs went.
    syns: [u32; 2],
    /// An ACK with a SYN came that it may have dropped.
    may_have_dropped: bool,
}

/// A segment from `seq` to `end` that went `at`, and a SYN's `TSval`.
#[derive(Clone, Debug)]
struct Timed {
    seq: u32,
    end: u32,
    at: i64,
    tsval: Option<u32>,
    is_syn: bool,
}

impl RoundTrip {
    /// `seq` to `end` went. What goes `again` is timed no more (Karn's rule, RFC
    /// 6298 3); the other segments in flight are.
    pub(crate) fn sent(&mut self, seq: u32, end: u32, at: i64, again: bool) {
        if again {
            let is_other = |t: &Timed| seq_le(t.end, seq) || seq_le(end, t.seq);
            self.timed.retain(is_other);
        } else {
            self.timed.push(Timed {
                seq,
                end,
                at,
                tsval: None,
                is_syn: false,
            });
        }
    }

    /// The SYN `t` went. Copies with one timestamp are timed from the first: the
    /// sender counts from what the ACK echoes (RFC 7323 4.1).
    pub(crate) fn sent_syn(&mut self, t: &Tcp, now: i64) {
        let tsval = t.options.timestamps.map(|(val, _)| val);
        self.syns[usize::from(t.has(flag::ACK))] += 1;
        if !self.timed.iter().any(|t| t.is_syn && t.tsval == tsval) {
            self.timed.push(Timed {
                seq: t.seq,
                end: t.seq.wrapping_add(1),
                at: now,
                tsval,
                is_syn: true,
            });
        }
    }

    /// What `t` acknowledges or `SACKs` is timed (Linux `tcp_ack_update_rtt`), of
    /// a SYN that went more than once the copy that it echoes alone. The other
    /// copies are timed no more, unless this host opened at once with its peer and
    /// `t` has a SYN: it may have dropped `t` and read the next ACK without one (RFC
    /// 9293 3.10.7.4).
    pub(crate) fn acked(&mut self, t: &Tcp, now: i64) {
        let echo = t.options.timestamps.map(|(_, echo)| echo);
        let [alone, with_ack] = self.syns;
        let is_known = |sent: &Timed| {
            !sent.is_syn || alone + with_ack == 1 || sent.tsval.is_some() && sent.tsval == echo
        };
        let may_drop = alone > 0 && with_ack > 0 && t.has(flag::SYN) && t.has(flag::ACK);
        if may_drop && std::mem::replace(&mut self.may_have_dropped, true) {
            return;
        }
        let acked = self.timed.extract_if(.., |sent| {
            let mut blocks = t.options.sack.iter();
            let is_acked = seq_le(sent.end, t.ack)
                || blocks.any(|(l, r)| seq_lt(*l, sent.end) && seq_le(sent.end, *r));
            is_acked && (is_known(sent) || !may_drop)
        });
        let sample = acked.filter(is_known).map(|sent| now - sent.at).min();
        self.least = [self.least, sample].into_iter().flatten().min();
    }
}

/// Whether a tail loss probe may go `waited` after the send before it, `rtt` the
/// smallest round trip it may go by: at two of them, or when the RTO would fire
/// if that is sooner (RFC 8985 7.2). Its timer runs since `since_timer`, for no
/// less than 200 ms past a round trip as Linux has it. So with a round trip over 198 ms a timer that does not
/// back off passes for one gap: a probe makes the same gaps (R, R, 2R). The sender's clock may count whole milliseconds, for the
/// wait and for the round trip: one of 200 us is none to it.
pub(crate) fn probe_due(waited: i64, since_timer: i64, rtt: Option<i64>) -> bool {
    has_waited(waited, rtt, |rtt| 2 * rtt + 2_000) || lone_probe_due(since_timer, rtt)
}

/// The same with one segment in flight, whose ACK may be a late one: Linux adds
/// 200 ms (`tcp_schedule_loss_probe`), and the RTO is no sooner.
pub(crate) fn lone_probe_due(waited: i64, rtt: Option<i64>) -> bool {
    has_waited(waited, rtt, |rtt| rtt + 200_000)
}

/// Whether `waited` is `least` of the round trip, by a clock of whole milliseconds.
fn has_waited(waited: i64, rtt: Option<i64>, least: impl Fn(i64) -> i64) -> bool {
    const CLOCK_US: i64 = 1_000;
    let least = rtt.map_or(1_000_000, |rtt| least(rtt - rtt % CLOCK_US));
    waited.saturating_add(CLOCK_US) > least
}

/// The segments and octets of an initial flight in the network when its
/// `k`th segment went (`probe`, a tail loss probe, left out): every segment
/// of new data (a resend from the first octet adds its new octets, no
/// segment), less those a Packet Too Big delivered by then said were
/// dropped, plus the resends of those, each sequence number once. RFC 1191
/// 6.4: a Packet Too Big "implies that a datagram was dropped by the router
/// that sent the ICMP message", and "a retransmission caused by a Datagram
/// Too Big message should not change the congestion window"; Linux's
/// `tcp_v4_mtu_reduced` and `tcp_v6_mtu_reduced` call
/// `tcp_simple_retransmit`, which marks each queued segment over the new
/// MSS lost (`tcp_mark_skb_lost`), and `tcp_packets_in_flight` (RFC 6675's
/// pipe) counts `packets_out - (sacked_out + lost_out) + retrans_out`, a
/// resent segment once. DST round 513, 300002910607 (smol>linux, Linux
/// 6.18): ten segments of 1448 refused by a 1268-octet link, then the
/// resends at 1228 and four segments of new data, ten in the network.
///
/// A refused segment sent again in two pieces is still one of RFC 5681's
/// 2, 3 or 4 segments, so the count is never more than the segments of new
/// data sent (300005442302: three of 1448, sent again as 1228, 220, 1228,
/// 220 and 788, then one of new data).
fn in_network(flight: &[Sent], k: usize, probe: Option<usize>) -> (u64, u64) {
    let upto = &flight[..=k];
    let (mut count, mut octets) = (0, 0);
    for (j, f) in upto.iter().enumerate() {
        if probe == Some(j) {
            continue;
        }
        if f.resend {
            if !upto[j + 1..].iter().any(|l| l.resend && l.seq == f.seq) {
                count += 1;
                octets += f.len;
            }
        } else if f.dropped.is_none_or(|d| d > k) {
            count += u64::from(!f.from_first);
            octets += f.new;
        }
    }
    let new = |(j, f): &(usize, &Sent)| !f.resend && !f.from_first && probe != Some(*j);
    let sent = upto.iter().enumerate().filter(new).count() as u64;
    (count.min(sent), octets)
}

/// Whether sends of one sequence number at `times`, one series, did not
/// back off: three or more, and a gap less than one and a half times the one
/// before it.
#[must_use]
pub fn flat(times: &[i64]) -> bool {
    let gaps: Vec<i64> = times.windows(2).map(|w| w[1] - w[0]).collect();
    // RFC 6298 2.5: "A maximum value MAY be placed on RTO provided it is at
    // least 60 seconds."
    times.len() >= 3
        && gaps
            .windows(2)
            .any(|g| g[1] * 10 < g[0] * 15 && g[1] < 59_900_000)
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
    fn a_tsval_is_backward_unless_a_clock_of_1_ms_can_have_reached_it() {
        const DAY_US: i64 = 24 * 3600 * 1_000_000;
        let backward = |after_us: i64, ticks: u32| {
            let mut monitor = Monitor::default();
            let (mut t, ip) = syn_packet();
            t.flags = flag::ACK;
            for (now, value) in [(0, 1000), (after_us, 1000_u32.wrapping_add(ticks))] {
                t.options.timestamps = Some((value, 0));
                monitor.ack_rules(now, Direction::Out, key_of(&ip, &t), &t);
            }
            monitor
                .violations
                .iter()
                .any(|v| v.rule == "tsval-backward")
        };
        let days_25 = 25 * 24 * 3600 * 1000;
        assert!(!backward(25 * DAY_US, days_25));
        assert!(backward(25 * DAY_US, days_25 + 1000));
        assert!(backward(24 * DAY_US, days_25));
        for after_us in [1000, 24 * DAY_US, 25 * DAY_US] {
            assert!(backward(after_us, u32::MAX));
        }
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
                initial_flight: vec![Sent::fresh(0, 0, largest); 3],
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
                    Sent::fresh(0, 301, 229),
                    Sent::fresh(0, 530, 42),
                    Sent::fresh(0, 571, 1460),
                    Sent::fresh(1, 2031, 960),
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
                monitor.path_mtu_told(0, false, 3, 4, &frag_needed_body(&ip, &big, 1500, mtu));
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
    #[allow(
        clippy::too_many_lines,
        reason = "the handshake, the flight, the notices and the resends of one trace"
    )]
    fn segments_a_packet_too_big_says_were_dropped_leave_the_initial_flight() {
        // As DST round 513, 300002910607 (smol>linux, Linux 6.18), on
        // RFC 5681's window: a segment of 1448 is refused with a
        // Fragmentation Needed of 1268; its resend, 1228 and 220 octets,
        // and new data go before any ACK, and three in the network are
        // within the window (`in_network`).
        let (syn, ip) = syn_packet();
        let rules = |told: bool, again: bool, fresh: u32| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            let syn_ack = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 500,
                ack: syn.seq + 1,
                flags: flag::SYN | flag::ACK,
                window: 60_000,
                options: wire::TcpOptions {
                    mss: Some(1460),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            let back = wire::Ip {
                src: ip.dst,
                dst: ip.src,
                transport: Transport::Tcp(syn_ack.clone()),
                ..ip.clone()
            };
            monitor.sent_tcp(29_000, Direction::In, &back, &syn_ack);
            monitor.delivered(30_000, &back, &syn_ack);
            let data = |offset: u32, len: usize| Tcp {
                seq: syn.seq + 1 + offset,
                ack: 501,
                flags: flag::ACK,
                payload: vec![7; len],
                ..syn.clone()
            };
            for k in 0..1 {
                let seg = data(1448 * k, 1448);
                monitor.sent_tcp(41_000, Direction::Out, &ip, &seg);
                if told {
                    let body = frag_needed_body(&ip, &seg, 1488, 1268);
                    monitor.path_mtu_told(41_000, false, 3, 4, &body);
                }
            }
            let resends = [(0, 1228), (1228, 220)];
            for (offset, len) in resends {
                monitor.sent_tcp(45_000, Direction::Out, &ip, &data(offset, len));
            }
            if again {
                monitor.sent_tcp(45_500, Direction::Out, &ip, &data(0, 1228));
            }
            for k in 0..fresh {
                monitor.sent_tcp(46_000, Direction::Out, &ip, &data(1448 + 1228 * k, 1228));
            }
            monitor.initial_window_rules();
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .filter(|r| r.starts_with("initial-window"))
                .collect::<Vec<_>>()
        };
        assert!(
            rules(true, false, 1).is_empty(),
            "{:?}",
            rules(true, false, 1)
        );
        // A second resend of the same octets is one segment in the network.
        assert!(
            rules(true, true, 1).is_empty(),
            "{:?}",
            rules(true, true, 1)
        );
        // Controls: a fourth segment of new data; the same segments lost with
        // no notice are still in flight.
        assert!(
            rules(true, false, 3).contains(&"initial-window-segments"),
            "control: {:?}",
            rules(true, false, 3)
        );
        assert!(
            rules(false, false, 3).contains(&"initial-window-segments"),
            "control: {:?}",
            rules(false, false, 3)
        );
    }

    #[test]
    fn a_resend_from_the_first_octet_split_at_one_instant_is_one_resend() {
        // Fan-out 2026-11-30, 13875141 (smol>ours, ours the peer): after its
        // SYN,ACK was lost, one 1448-octet segment (lost); the timer's
        // resend after the MTU fell is 1440 octets and 12 more at the same
        // instant, 8 resent and 4 new: one resend, not a second segment of
        // the initial window (RFC 5681 3.1).
        let (syn, ip) = syn_packet();
        let rules = |resend_at: i64, rest_after: i64, theirs_len: usize| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            // Sent three times: Linux keeps ten segments after one resend.
            monitor.sent_tcp(500_000, Direction::Out, &ip, &syn);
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
            // Data from the peer 5 ms before the timer's resend, or a
            // duplicate ACK: with the ACK the monitor cannot tell the
            // resend is the timer's.
            let theirs = Tcp {
                seq: 501,
                flags: flag::ACK,
                payload: vec![1; theirs_len],
                ..syn_ack.clone()
            };
            monitor.delivered(resend_at - 5_000, &back, &theirs);
            monitor.sent_tcp(resend_at, Direction::Out, &ip, &data(0, 1440));
            monitor.sent_tcp(resend_at + rest_after, Direction::Out, &ip, &data(1440, 12));
            monitor.initial_window_rules();
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        for theirs in [100, 0] {
            assert!(
                !rules(4_000_000, 0, theirs).contains(&"initial-window-syn-lost"),
                "{:?}",
                rules(4_000_000, 0, theirs)
            );
        }
        // After data only, nothing but the timer resends: the 12 go in its
        // loss window (300002671405).
        assert!(
            !rules(4_000_000, 100, 100).contains(&"initial-window-syn-lost"),
            "{:?}",
            rules(4_000_000, 100, 100)
        );
        // Control: a resend too soon to be the timer's, 5 ms after the
        // peer's data; the 12 sent on their own later are a second segment.
        assert!(
            rules(1_150_000, 100, 100).contains(&"initial-window-syn-lost"),
            "{:?}",
            rules(1_150_000, 100, 100)
        );
    }

    #[test]
    fn data_on_a_syn_counts_as_sent() {
        // Linux 7.3.9 with TCP_FASTOPEN_CONNECT, both sides opening: its SYN
        // carries 1400 octets, its SYN,ACK none, and its next segment goes
        // on after them (RFC 9293 3.4: a SYN may carry data; SND.NXT is past
        // all of it).
        let (syn, ip) = syn_packet();
        let skipped = |on_syn: usize| {
            let mut monitor = Monitor::default();
            let with_data = Tcp {
                payload: vec![7; on_syn],
                ..syn.clone()
            };
            monitor.sent_tcp(0, Direction::Out, &ip, &with_data);
            let syn_ack = Tcp {
                ack: 501,
                flags: flag::SYN | flag::ACK,
                ..syn.clone()
            };
            monitor.sent_tcp(1000, Direction::Out, &ip, &syn_ack);
            let next = Tcp {
                seq: syn.seq + 1 + 1400,
                ack: 501,
                flags: flag::ACK,
                ..syn.clone()
            };
            monitor.sent_tcp(2000, Direction::Out, &ip, &next);
            monitor.skipped_at_end();
            monitor.violations.iter().any(|v| v.rule == "seq-skipped")
        };
        assert!(!skipped(1400));
        // Control: one octet fewer on the SYN, and one was never sent.
        assert!(skipped(1399));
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
    fn a_floor_the_test_set_is_the_peers_smallest_full_segment() {
        // `tcp_min_snd_mss=512`: 603846 (smol>linux, a peer's MSS of 17, 333
        // octets) and 300013033957 (ours>linux, 31 and 512).
        let (syn, ip) = syn_packet();
        let sent = |who: Direction, len: usize, again: usize| {
            let mut monitor = Monitor {
                peer_min_snd_mss: Some(512),
                ..Monitor::default()
            };
            let (sender, receiver) = (key_of(&ip, &syn), reverse(&key_of(&ip, &syn)));
            let small = wire::TcpOptions {
                mss: Some(17),
                ..wire::TcpOptions::default()
            };
            let side = Side {
                syn: Some(small),
                ..Side::default()
            };
            monitor.sides.insert(receiver, side);
            let side = Side {
                syn: Some(wire::TcpOptions::default()),
                isn: Some(299),
                heard_una: Some(1000),
                latest_edge: Some(100_000),
                ..Side::default()
            };
            monitor.sides.insert(sender, side);
            let seg = |seq, len| Tcp {
                seq,
                flags: flag::ACK,
                payload: vec![7; len],
                ..syn.clone()
            };
            monitor.sent_tcp(0, who, &ip, &seg(1000, len));
            monitor.sent_tcp(0, who, &ip, &seg(1000 + len as u32, len));
            monitor.sent_tcp(1_000_000, who, &ip, &seg(1000, again));
            let broken = monitor.violations.iter().filter(|v| v.must());
            broken.map(|v| v.rule).collect::<Vec<_>>()
        };
        let (peer, ours) = (Direction::In, Direction::Out);
        assert_eq!(sent(peer, 333, 333), Vec::<&str>::new());
        assert_eq!(sent(peer, 512, 512), Vec::<&str>::new());
        // Controls: over the floor, and our own stack, which has none.
        assert!(sent(peer, 513, 512).contains(&"mss"));
        assert!(sent(peer, 333, 513).contains(&"loss-window"));
        assert!(sent(ours, 333, 333).contains(&"mss"));
        assert!(sent(ours, 333, 333).contains(&"loss-window"));
    }

    #[test]
    fn segments_of_one_instant_in_another_order_skip_nothing() {
        // 300010149608 (ours>linux): five segments at 1.004595 s, the last
        // one seen first.
        let (syn, ip) = syn_packet();
        let skipped = |starts: &[u32], late: Option<i64>| {
            let mut monitor = Monitor::default();
            let seg = |seq: u32| Tcp {
                seq,
                flags: flag::ACK,
                payload: vec![7; 1340],
                ..syn.clone()
            };
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1000));
            for start in starts {
                monitor.sent_tcp(1_004_595, Direction::Out, &ip, &seg(*start));
            }
            if let Some(at) = late {
                monitor.sent_tcp(at, Direction::Out, &ip, &seg(3680));
            }
            monitor.skipped_at_end();
            let found = monitor.violations.iter();
            found.filter(|v| v.rule == "seq-skipped").count()
        };
        assert_eq!(skipped(&[7700, 2340, 3680, 5020, 6360], None), 0);
        // Controls: one of them never leaves, or leaves later.
        assert_eq!(skipped(&[7700, 2340, 5020, 6360], None), 1);
        assert_eq!(skipped(&[7700, 2340, 5020, 6360], Some(1_004_596)), 1);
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
        monitor.sent_syn(0, server, &syn_ack);
        monitor.sent_syn(0, server, &syn_ack);
        assert_eq!(monitor.sides[&server].syn_resends, 0);
        monitor.sent_syn(0, server, &syn_ack);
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
        monitor.sent_syn(0, server, &syn_ack);
        monitor.delivered(100, &ip, &syn);
        monitor.sent_syn(0, server, &syn_ack);
        assert_eq!(monitor.sides[&server].syn_resends, 0);

        monitor.sent_syn(0, server, &syn_ack);
        assert_eq!(monitor.sides[&server].syn_resends, 1);
    }

    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "the two answers in both orders, and the segments after them"
    )]
    fn a_syn_ack_to_a_forged_syn_does_not_change_what_was_agreed() {
        // 729851, connection 0: a listener answers the peer's SYN, with
        // timestamps, and then a forged SYN, without, on one ISN.
        let (syn, ip) = syn_packet();
        let stamped = |t: Tcp, stamps: Option<(u32, u32)>| Tcp {
            options: wire::TcpOptions {
                timestamps: stamps,
                ..wire::TcpOptions::default()
            },
            ..t
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let answer = |ack: u32, stamps| {
            stamped(
                Tcp {
                    sport: syn.dport,
                    dport: syn.sport,
                    seq: 500,
                    ack,
                    flags: flag::SYN | flag::ACK,
                    ..syn.clone()
                },
                stamps,
            )
        };
        // The options of the SYN,ACKs to the peer's SYN and to the forged
        // one, which goes first, and those of one segment of each side.
        let rules = |real, forged, forged_first: bool, peer, listener| {
            let mut monitor = Monitor::default();
            let first = stamped(syn.clone(), Some((10, 0)));
            let other = Tcp {
                seq: syn.seq + 32,
                ..stamped(syn.clone(), None)
            };
            monitor.sent_tcp(0, Direction::Out, &ip, &first);
            let mut pairs = [
                (&first, answer(syn.seq + 1, real)),
                (&other, answer(syn.seq + 33, forged)),
            ];
            if forged_first {
                pairs.reverse();
            }
            for (heard, reply) in &pairs {
                monitor.delivered(100, &ip, heard);
                monitor.sent_tcp(100, Direction::In, &back, reply);
            }
            for (_, reply) in &pairs {
                monitor.delivered(200, &back, reply);
            }
            let ack = Tcp {
                seq: syn.seq + 1,
                ack: 501,
                flags: flag::ACK,
                ..syn.clone()
            };
            let ack = stamped(ack, peer);
            monitor.sent_tcp(200, Direction::Out, &ip, &ack);
            monitor.delivered(300, &ip, &ack);
            let next = Tcp {
                seq: 501,
                flags: flag::ACK,
                ..answer(syn.seq + 1, listener)
            };
            monitor.sent_tcp(300, Direction::In, &back, &next);
            monitor
                .violations
                .iter()
                .map(|v| (v.rule, v.sender))
                .collect::<Vec<_>>()
        };
        let (ours, theirs) = (Some((20, 10)), Some((11, 20)));
        for forged_first in [false, true] {
            assert_eq!(rules(ours, None, forged_first, theirs, ours), []);
            // Controls: each side leaves out what was agreed, and the peer
            // sends what was not.
            assert_eq!(
                rules(ours, None, forged_first, None, ours),
                [("ts-missing", Direction::Out)]
            );
            assert_eq!(
                rules(ours, None, forged_first, theirs, None),
                [("ts-missing", Direction::In)]
            );
            assert_eq!(
                rules(None, ours, forged_first, theirs, None),
                [("ts-not-negotiated", Direction::Out)]
            );
        }
    }

    #[test]
    fn an_ack_of_the_half_open_connection_of_a_forged_syn_is_its_own() {
        // 729851, connection 0: between its SYN,ACK to a forged SYN and the
        // peer's first ACK, the listener answers a forged reset with an ACK
        // of the forged SYN.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let rules = |ack: u32, len: usize| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            let forged = Tcp {
                seq: syn.seq + 32,
                ..syn.clone()
            };
            let reply = |ack: u32, flags: u8| Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 500,
                ack,
                flags,
                ..syn.clone()
            };
            for heard in [&syn, &forged] {
                monitor.delivered(100, &ip, heard);
                let syn_ack = reply(heard.seq + 1, flag::SYN | flag::ACK);
                monitor.sent_tcp(100, Direction::In, &back, &syn_ack);
            }
            let bare = Tcp {
                seq: 501,
                payload: vec![7; len],
                ..reply(ack, flag::ACK)
            };
            monitor.sent_tcp(200, Direction::In, &back, &bare);
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        assert_eq!(rules(syn.seq + 33, 0), Vec::<&str>::new());
        // Controls: an ACK of an octet no SYN stood before, and text sent on
        // the connection of the forged SYN.
        assert_eq!(rules(syn.seq + 34, 0), ["ack-unsent"]);
        assert_eq!(rules(syn.seq + 33, 1), ["ack-unsent"]);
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
                monitor.path_mtu_told(0, false, 3, 4, &frag_needed_body(&ip, &t, 1500, mtu));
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
            for key in [key_of(&ip, &t), key_of(&back, &back_t)] {
                monitor.sides.entry(key).or_default().syn = Some(wire::TcpOptions {
                    sack_permitted: true,
                    ..wire::TcpOptions::default()
                });
            }
            for part in 0..4 {
                let seq = t.seq + part * 1000;
                monitor.sent_tcp(0, Direction::Out, &ip, &Tcp { seq, ..t.clone() });
            }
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

    /// 300085001456 (ours>smol): after a timeout the hole goes again, and behind it
    /// octets reported before. Their new report says that the hole is lost again. One
    /// of octets that did not go since says nothing of it.
    #[test]
    fn a_report_of_octets_sent_again_starts_a_new_backoff_series() {
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 1000];
        let mut back_t = Tcp {
            sport: t.dport,
            dport: t.sport,
            seq: 500,
            ack: t.seq,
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
        back_t.options.sack = vec![(t.seq + 1000, t.seq + 2000)];
        let small = Tcp {
            seq: t.seq + 1000,
            payload: vec![7; 12],
            ..t.clone()
        };
        let sends = |small_at: i64| {
            let mut monitor = Monitor::default();
            monitor.delivered(-10, &back, &syn_ack);
            for key in [key_of(&ip, &t), key_of(&back, &back_t)] {
                monitor.sides.entry(key).or_default().syn = Some(wire::TcpOptions {
                    sack_permitted: true,
                    ..wire::TcpOptions::default()
                });
            }
            for seq in [t.seq, t.seq + 1000] {
                monitor.sent_tcp(0, Direction::Out, &ip, &Tcp { seq, ..t.clone() });
            }
            monitor.delivered(1_000, &back, &back_t);
            for at in [200_000, 600_000, 1_400_000] {
                monitor.sent_tcp(at, Direction::Out, &ip, &t);
                if at == small_at {
                    monitor.sent_tcp(at, Direction::Out, &ip, &small);
                }
            }
            monitor.delivered(1_401_000, &back, &back_t);
            monitor.sent_tcp(1_402_000, Direction::Out, &ip, &t);
            monitor.flat_backoff(ip.src)
        };
        let flat = vec![(t.seq, vec![600_000, 1_400_000, 1_402_000])];
        assert_eq!(sends(0), flat, "none went again");
        assert_eq!(sends(600_000), flat, "before the hole's last sending");
        assert_eq!(sends(1_400_000), []);
    }

    /// DST seed 1420500000886 (ours>smol, conn 16): the peer's ACK of the
    /// 58 octets came in overlapping fragments, which the stack dropped
    /// whole; the FIN went at 43 ms and was lost; the peer's next ACK of
    /// the 58 octets came at 3.0 s, and the FIN went again at 6.2 s and
    /// 12.6 s. That ACK restarted the timer: no flat series.
    #[test]
    fn an_ack_only_a_dropped_segment_gave_before_starts_a_new_backoff_series() {
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 58];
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
        let mut back = ip.clone();
        back.src = ip.dst;
        back.dst = ip.src;
        back.transport = Transport::Tcp(back_t.clone());
        let syn_ack = Tcp {
            seq: 499,
            flags: flag::SYN | flag::ACK,
            ..back_t.clone()
        };
        let fin = Tcp {
            seq: t.seq + 58,
            flags: flag::ACK | flag::FIN,
            payload: Vec::new(),
            ..t.clone()
        };
        let sends = |may_drop: bool, seq: u32| {
            let mut monitor = Monitor::default();
            monitor.delivered(-10, &back, &syn_ack);
            monitor.sent_tcp(0, Direction::Out, &ip, &t);
            let carried = Tcp {
                seq,
                ack: t.seq + 58,
                payload: vec![1; 100],
                ..back_t.clone()
            };
            if may_drop {
                monitor
                    .may_drop
                    .push((1_122, carried.sport, carried.dport, carried.seq));
            }
            monitor.delivered(1_122, &back, &carried);
            monitor.sent_tcp(43_391, Direction::Out, &ip, &fin);
            let ack = Tcp {
                seq: 600,
                ack: t.seq + 58,
                ..back_t.clone()
            };
            monitor.delivered(3_000_249, &back, &ack);
            monitor.sent_tcp(6_200_000, Direction::Out, &ip, &fin);
            monitor.sent_tcp(12_600_000, Direction::Out, &ip, &fin);
            monitor.flat_backoff(subject)
        };
        assert_eq!(
            sends(false, 500),
            vec![(358, vec![43_391, 6_200_000, 12_600_000])],
            "control: the first ACK was taken"
        );
        assert_eq!(sends(true, 500), Vec::new());
        // 300018247613: the first ACK came on a segment sent again, wholly
        // below RCV.NXT, which is dropped before its ACK is read.
        assert_eq!(sends(false, 400), Vec::new());
        // 300019720891: or on one past the window, which ends at 4596.
        assert_eq!(sends(false, 5_000), Vec::new());
    }

    /// DST seed 15002295 (ours>gvisor): zero-window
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

    /// A client that sent its SYN three times, had the SYN,ACK, and then sent
    /// `segments` (sequence offset from the first data octet, length) 1 s
    /// apart, each followed by a reset outside the window: the rules that
    /// fired.
    fn after_syn_lost(segments: &[(u32, usize)]) -> Vec<&'static str> {
        after_syn_lost_with(wire::TcpOptions::default(), segments)
    }

    fn after_syn_lost_with(
        options: wire::TcpOptions,
        segments: &[(u32, usize)],
    ) -> Vec<&'static str> {
        let (mut syn, ip) = syn_packet();
        syn.options = options;
        let mut monitor = Monitor::default();
        // Sent three times: Linux keeps ten segments after one resend.
        for (at, tsval) in [(0, 1), (500_000, 501), (1_000_000, 1001)] {
            syn.options.timestamps = syn.options.timestamps.map(|_| (tsval, 0));
            monitor.sent_tcp(at, Direction::Out, &ip, &syn);
        }
        let mut syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        syn_ack.options.timestamps = syn.options.timestamps.map(|(tsval, _)| (1, tsval));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(syn_ack.clone()),
            ..ip.clone()
        };
        monitor.sent_tcp(1_000_050, Direction::In, &back, &syn_ack);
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

    /// RFC 8985 7.3: a new segment goes as a tail loss probe whatever cwnd is,
    /// so after a lost SYN too.
    #[test]
    fn a_tail_loss_probe_after_a_lost_syn_is_no_second_segment() {
        let lost = |sack_permitted: bool, segments: &[(u32, usize)]| {
            let options = wire::TcpOptions {
                sack_permitted,
                timestamps: Some((1, 1)),
                ..wire::TcpOptions::default()
            };
            after_syn_lost_with(options, segments).contains(&"initial-window-syn-lost")
        };
        assert!(!lost(true, &[(0, 121), (121, 121)]));
        assert!(lost(false, &[(0, 121), (121, 121)]), "control: no SACK");
        assert!(
            lost(true, &[(0, 121), (121, 121), (242, 121)]),
            "control: a second with no ACK"
        );
    }

    /// 300063002222 (smol>ours): the ACK of a SYN,ACK is lost, and a keep-alive
    /// below RCV.NXT comes later. It is not acceptable and opens no connection
    /// (RFC 9293 3.10.7.4), so the round trip is that of the next SYN,ACK, and a
    /// tail loss probe is due two of them after the first segment.
    #[test]
    fn a_keep_alive_below_rcv_nxt_gives_a_handshake_no_round_trip() {
        // The keep-alive's number, the timestamp of the second of three SYN,ACKs,
        // and the one that the last ACK echoes.
        let run = |keep_alive: u32, second: u32, echo: u32| {
            let (mut syn, back) = syn_packet();
            syn.options = wire::TcpOptions {
                sack_permitted: true,
                timestamps: Some((1, 1)),
                ..wire::TcpOptions::default()
            };
            let stamped = |t: Tcp, val: u32, echo: u32| {
                let mut t = t;
                t.options.timestamps = Some((val, echo));
                t
            };
            let ours = |seq: u32, flags: u8, len: usize| Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq,
                ack: 301,
                flags,
                payload: vec![7; len],
                ..syn.clone()
            };
            let theirs = |seq: u32, len: usize| Tcp {
                seq,
                ack: 501,
                flags: flag::ACK,
                payload: vec![7; len],
                ..syn.clone()
            };
            let ip = wire::Ip {
                src: back.dst,
                dst: back.src,
                ..back.clone()
            };
            let mut monitor = Monitor::default();
            let heard = |monitor: &mut Monitor, at: i64, t: &Tcp| {
                monitor.sent_tcp(at - 50, Direction::In, &back, t);
                monitor.delivered(at, &back, t);
            };
            heard(&mut monitor, 100, &syn);
            let syn_ack = |val| stamped(ours(500, flag::SYN | flag::ACK, 0), val, 1);
            monitor.sent_tcp(150, Direction::Out, &ip, &syn_ack(11));
            monitor.sent_tcp(1_000_000, Direction::Out, &ip, &syn_ack(second));
            heard(
                &mut monitor,
                2_500_000,
                &stamped(theirs(keep_alive, 1), 2, second),
            );
            monitor.sent_tcp(3_000_000, Direction::Out, &ip, &syn_ack(13));
            heard(&mut monitor, 3_000_100, &stamped(theirs(301, 0), 3, echo));
            monitor.sent_tcp(3_000_150, Direction::Out, &ip, &ours(501, flag::ACK, 100));
            monitor.sent_tcp(3_200_150, Direction::Out, &ip, &ours(601, flag::ACK, 100));
            monitor.initial_window_rules();
            let mut rules = monitor.violations.iter().map(|v| v.rule);
            rules.any(|rule| rule == "initial-window-syn-lost")
        };
        assert!(!run(300, 12, 13));
        assert!(run(301, 12, 13), "control: new text in the window opens it");
        assert!(run(300, 12, 11), "control: the first SYN,ACK is answered");
        assert!(run(300, 13, 13), "control: the second may be");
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
        // Sent three times: Linux keeps ten segments after one resend.
        monitor.sent_tcp(500_000, Direction::Out, &ip, &syn);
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
    fn an_answer_to_a_forged_syn_leaves_the_window_scale_of_the_side_s_own_syn() {
        // 300019677711 (ours>rattle), a simultaneous open: a forged SYN
        // without Window Scale reaches the peer before ours does, and its
        // SYN,ACK for that one has no Window Scale either.
        let past_the_edge = |scale: Option<u8>, len: usize| {
            let (mut ours, ip) = syn_packet();
            ours.options.wscale = Some(8);
            let back = wire::Ip {
                src: ip.dst,
                dst: ip.src,
                ..ip.clone()
            };
            let mut theirs = Tcp {
                sport: ours.dport,
                dport: ours.sport,
                seq: 500,
                ..ours.clone()
            };
            theirs.options.wscale = scale;
            let forged = Tcp {
                seq: 40_000,
                options: wire::TcpOptions::default(),
                ..ours.clone()
            };
            let to_forged = Tcp {
                ack: 40_001,
                flags: flag::SYN | flag::ACK,
                options: wire::TcpOptions::default(),
                ..theirs.clone()
            };
            let ack = Tcp {
                seq: 501,
                ack: ours.seq + 1,
                flags: flag::ACK,
                window: 100,
                options: wire::TcpOptions::default(),
                ..theirs.clone()
            };
            let text = Tcp {
                seq: ours.seq + 1,
                ack: 501,
                flags: flag::ACK,
                options: wire::TcpOptions::default(),
                payload: vec![0; len],
                ..ours
            };
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::In, &back, &theirs);
            monitor.sent_tcp(1, Direction::Out, &ip, &ours);
            monitor.delivered(2, &back, &theirs);
            monitor.delivered(3, &ip, &forged);
            monitor.sent_tcp(3, Direction::In, &back, &to_forged);
            monitor.delivered(4, &back, &to_forged);
            monitor.delivered(5, &ip, &ours);
            monitor.sent_tcp(6, Direction::In, &back, &ack);
            monitor.delivered(7, &back, &ack);
            monitor.sent_tcp(8, Direction::Out, &ip, &text);
            monitor.violations.iter().any(|v| v.rule == "window")
        };
        assert!(!past_the_edge(Some(7), 1_000), "100 << 7 is 12,800 octets");
        assert!(past_the_edge(None, 1_000), "control: a SYN without scaling");
    }

    #[test]
    fn a_second_syn_ack_leaves_the_first_ones_window_scale() {
        // DST 1435500001759 (gvisor>ours): the SYN,ACK with Window Scale 7
        // and a window of 2944, then its ACK with 2944 (376832 octets); a
        // second SYN,ACK on a new ISN without the option was sent before
        // that ACK came. The client sends ten segments of 1428 octets.
        let (mut syn, ip) = syn_packet();
        syn.options.wscale = Some(1);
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
            window: 2944,
            ..syn.clone()
        };
        syn_ack.options.wscale = Some(7);
        let ack = Tcp {
            seq: 501,
            flags: flag::ACK,
            options: wire::TcpOptions::default(),
            ..syn_ack.clone()
        };
        let rules = |second: bool, acked: bool| {
            let mut m = Monitor::default();
            m.sent_tcp(0, Direction::Out, &ip, &syn);
            m.delivered(1, &ip, &syn);
            m.sent_tcp(10, Direction::In, &back, &syn_ack);
            m.sent_tcp(11, Direction::In, &back, &ack);
            if second {
                let mut again = syn_ack.clone();
                again.seq = 13_250;
                again.ack = syn.seq + 3;
                again.options.wscale = None;
                m.sent_tcp(12, Direction::In, &back, &again);
            }
            m.delivered(20, &back, &syn_ack);
            if acked {
                m.delivered(21, &back, &ack);
            }
            for k in 0..10 {
                let d = Tcp {
                    seq: syn.seq + 1 + 1428 * k,
                    ack: 501,
                    flags: flag::ACK,
                    payload: vec![0; 1428],
                    options: wire::TcpOptions::default(),
                    ..syn.clone()
                };
                m.sent_tcp(21, Direction::Out, &ip, &d);
            }
            m.violations.iter().map(|v| v.rule).collect::<Vec<_>>()
        };
        assert!(
            !rules(true, true).contains(&"window"),
            "{:?}",
            rules(true, true)
        );
        assert!(!rules(false, true).contains(&"window"));
        assert!(
            rules(true, false).contains(&"window"),
            "control: 2944 octets unscaled from the SYN,ACK alone"
        );
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "the steps of one shrunk run")]
    fn a_new_connections_syn_ack_sets_the_edge_it_offers() {
        // DST 1442000005193 (ours>smol): a forged SYN with 2 octets got a
        // connection whose ACK offered 211 octets past 1003; the peer's SYN
        // then got another, whose SYN,ACK offered 211 past 1001. The
        // peer's zero-window probe at 1212, past that edge, was not taken,
        // and is owed no ACK.
        let (peer_syn, peer_ip) = syn_packet();
        let ours_ip = wire::Ip {
            src: peer_ip.dst,
            dst: peer_ip.src,
            ..peer_ip.clone()
        };
        let ours = Tcp {
            sport: peer_syn.dport,
            dport: peer_syn.sport,
            seq: 5000,
            ack: 0,
            flags: flag::SYN | flag::ACK,
            window: 211,
            ..peer_syn.clone()
        };
        let peer = |seq: u32, flags: u8, len: usize, window: u16| Tcp {
            seq,
            ack: 5001,
            flags,
            window,
            payload: vec![0; len],
            ..peer_syn.clone()
        };
        let mine = |seq: u32, ack: u32, flags: u8, window: u16| Tcp {
            seq,
            ack,
            flags,
            window,
            ..ours.clone()
        };
        let mut m = Monitor::default();
        {
            let from_peer = |m: &mut Monitor, at: i64, t: &Tcp| {
                m.sent_tcp(at, Direction::In, &peer_ip, t);
                m.delivered(at + 1, &peer_ip, t);
            };
            let forged = Tcp {
                payload: vec![0; 2],
                ..peer_syn.clone()
            };
            from_peer(&mut m, 0, &forged);
            m.sent_tcp(
                10,
                Direction::Out,
                &ours_ip,
                &mine(5000, 303, flag::SYN | flag::ACK, 211),
            );
            m.sent_tcp(
                11,
                Direction::Out,
                &ours_ip,
                &mine(5001, 303, flag::ACK, 211),
            );
            from_peer(&mut m, 20, &peer_syn);
            m.sent_tcp(
                30,
                Direction::Out,
                &ours_ip,
                &mine(5000, 301, flag::SYN | flag::ACK, 211),
            );
            from_peer(&mut m, 40, &peer(301, flag::ACK, 211, 4096));
            m.sent_tcp(50, Direction::Out, &ours_ip, &mine(5001, 512, flag::ACK, 0));
            from_peer(&mut m, 1_000_000, &peer(512, flag::ACK, 1, 4096));
            m.sent_tcp(
                1_000_010,
                Direction::Out,
                &ours_ip,
                &mine(5001, 512, flag::ACK, 0),
            );
            m.sent_tcp(
                2_000_000,
                Direction::Out,
                &ours_ip,
                &mine(5001, 512, flag::ACK, 100),
            );
            from_peer(&mut m, 2_000_010, &peer(512, flag::ACK, 100, 4096));
            m.sent_tcp(
                2_050_000,
                Direction::Out,
                &ours_ip,
                &mine(5001, 612, flag::ACK, 100),
            );
        }
        let rules: Vec<_> = m.violations.iter().map(|v| v.rule).collect();
        assert!(!rules.contains(&"ack-delay"), "{rules:?}");
    }

    #[test]
    fn the_window_of_a_segment_below_rcv_nxt_is_no_max_snd_wnd() {
        // DST 1432500002969 (ours>gvisor): the peer's ACK of the SYN,ACK,
        // with a window of 29184 << 7, came after its first 1128 octets,
        // below RCV.NXT: not acceptable (RFC 9293 3.10.7.4), dropped before
        // its ACK is read, so MAX.SND.WND (RFC 5961 5.2) stayed 417 << 7.
        let (mut syn, ip) = syn_packet();
        syn.options.wscale = Some(4);
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let mut syn_ack = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 5000,
            ack: syn.seq + 1,
            flags: flag::SYN | flag::ACK,
            window: 29184,
            ..syn.clone()
        };
        syn_ack.options.wscale = Some(7);
        let max = |late: u32| {
            let mut m = Monitor::default();
            m.sent_tcp(0, Direction::Out, &ip, &syn);
            m.delivered(1, &ip, &syn);
            m.sent_tcp(10, Direction::In, &back, &syn_ack);
            m.delivered(11, &back, &syn_ack);
            let data = Tcp {
                seq: 5001,
                flags: flag::ACK,
                window: 417,
                payload: vec![0; 1128],
                options: wire::TcpOptions::default(),
                ..syn_ack.clone()
            };
            m.sent_tcp(20, Direction::In, &back, &data);
            m.delivered(21, &back, &data);
            let ack = Tcp {
                seq: late,
                payload: Vec::new(),
                window: 29184,
                ..data.clone()
            };
            m.delivered(30, &back, &ack);
            m.sides[&key_of(&ip, &syn)].max_heard_window
        };
        assert_eq!(max(5001), 417 << 7);
        assert_eq!(max(5001 + 1128), 29184 << 7, "control: at RCV.NXT");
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
    fn the_text_of_a_later_syn_may_be_taken() {
        // Filler round 510, 300002795600 (syn-with-octets, ours>linux): in
        // SYN-RECEIVED a copy of the SYN with ACK and 5 octets; its SYN is
        // trimmed and the octets taken (RFC 9293 3.10.7.4), and the ACK
        // covers them.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let rules = |ack: u32| {
            let mut monitor = Monitor::default();
            monitor.delivered(0, &ip, &syn);
            let syn_ack = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 500,
                ack: syn.seq + 1,
                flags: flag::SYN | flag::ACK,
                ..syn.clone()
            };
            monitor.sent_tcp(1, Direction::Out, &back, &syn_ack);
            let copy = Tcp {
                ack: 501,
                flags: flag::SYN | flag::ACK,
                payload: vec![7; 5],
                ..syn.clone()
            };
            monitor.delivered(10, &ip, &copy);
            let reply = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 501,
                ack,
                flags: flag::ACK,
                ..syn.clone()
            };
            monitor.sent_tcp(20, Direction::Out, &back, &reply);
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        let base = syn_packet().0.seq + 1;
        assert!(
            !rules(base + 5).contains(&"ack-unsent"),
            "{:?}",
            rules(base + 5)
        );
        assert!(
            rules(base + 6).contains(&"ack-unsent"),
            "{:?}",
            rules(base + 6)
        );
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
    fn a_syn_ack_after_the_fin_it_crossed_takes_nothing_back() {
        // 500100031135 (ours>linux): a simultaneous open; the peer's FIN
        // reached the side before the side's own SYN,ACK left its queue. The
        // SYN,ACK names the SYN heard, and the ACK after it the FIN.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let rules = |ack: u32| {
            let theirs = |seq: u32, ack: u32, flags: u8| Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq,
                ack,
                flags,
                ..syn.clone()
            };
            let fin = Tcp {
                seq: syn.seq + 1,
                ack: 501,
                flags: flag::FIN | flag::ACK,
                ..syn.clone()
            };
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::In, &back, &theirs(500, 0, flag::SYN));
            monitor.delivered(10, &ip, &syn);
            monitor.delivered(20, &ip, &fin);
            let syn_ack = theirs(500, syn.seq + 1, flag::SYN | flag::ACK);
            monitor.sent_tcp(30, Direction::In, &back, &syn_ack);
            monitor.sent_tcp(40, Direction::In, &back, &theirs(501, ack, flag::ACK));
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        let whole = rules(syn.seq + 2);
        assert!(!whole.contains(&"ack-unsent"), "{whole:?}");
        let past = rules(syn.seq + 3);
        assert!(past.contains(&"ack-unsent"), "{past:?}");
    }

    #[test]
    fn a_tsopt_after_a_crossed_syn_with_one_is_allowed() {
        // Round 12, 12014324 (smol>ours): a simultaneous open; the other
        // side's SYN carries a TSopt, its SYN,ACK (same ISN) none. RFC 7323
        // 3.2 speaks of a <SYN> and its <SYN,ACK> ("that is both <SYN> and
        // <SYN,ACK> contain TSopt"), and of no such open.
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
    fn a_fin_again_in_the_same_instant_closes_no_window() {
        // Stream lab 1018013: text out of order and the FIN came before the
        // hole was filled (by text sent earlier, which sets no window), all
        // in one poll; the FIN again with window 0 is
        // then wholly old, is dropped, and moves no window (RFC 9293
        // 3.10.7.4), though no ACK has shown how far RCV.NXT is.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let told = |seq: u32, len: usize, fin: u8, window: u16| Tcp {
            seq,
            ack: 900,
            flags: flag::ACK | fin,
            window,
            payload: vec![0; len],
            ..syn.clone()
        };
        let closed = |again: &Tcp| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    heard_una: Some(900),
                    snd_max: Some(900),
                    own_right_edge: Some(1301),
                    wl: Some((300, 900, 1500)),
                    wl_arrival: Some((300, 900, 600)),
                    ..Side::default()
                },
            );
            monitor.delivered(5, &ip, &told(302, 1, 0, 600));
            monitor.delivered(5, &ip, &told(303, 0, flag::FIN, 600));
            monitor.delivered(5, &ip, &told(301, 1, 0, 0));
            monitor.delivered(5, &ip, again);
            let data = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 900,
                ack: 304,
                flags: flag::ACK,
                window: 4096,
                payload: vec![0; 100],
                ..syn.clone()
            };
            monitor.sent_tcp(9, Direction::Out, &back, &data);
            let now = |v: &&Violation| v.rule == "window-now";
            monitor.violations.iter().filter(now).count()
        };
        assert_eq!(closed(&told(303, 0, flag::FIN, 0)), 0);
        // Control: an ACK at RCV.NXT closes it.
        assert_eq!(closed(&told(304, 0, 0, 0)), 1);
    }

    #[test]
    fn a_syn_sent_again_with_a_smaller_mss_leaves_the_first_one_binding() {
        // 300002637006 (ours>linux): Linux's SYN sent again says MSS 960;
        // ours had taken the first, of 1400.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let named = |second: u16, len: usize| {
            let first = Tcp {
                options: wire::TcpOptions {
                    mss: Some(1400),
                    ..syn.options.clone()
                },
                ..syn.clone()
            };
            let again = Tcp {
                options: wire::TcpOptions {
                    mss: Some(second),
                    ..syn.options.clone()
                },
                ..syn.clone()
            };
            let data = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 301,
                ack: syn.seq.wrapping_add(1),
                flags: flag::ACK,
                payload: vec![0; len],
                ..syn.clone()
            };
            let mut monitor = Monitor::default();
            monitor.sent_tcp(1, Direction::In, &ip, &first);
            monitor.sent_tcp(2, Direction::In, &ip, &again);
            monitor.sent_tcp(3, Direction::Out, &back, &data);
            monitor.violations.iter().any(|v| v.rule == "mss")
        };
        assert!(!named(960, 1388));
        // Control: past every SYN's MSS.
        assert!(named(960, 1450));
    }

    #[test]
    fn timestamps_are_agreed_by_the_first_syn_heard() {
        // 1100000011531 (smol>ours): the SYN,ACK had no timestamps, and the
        // same one sent again had them. The first one counts.
        let missing = |first_had: bool| {
            let (syn, ip) = syn_packet();
            let back = wire::Ip {
                src: ip.dst,
                dst: ip.src,
                ..ip.clone()
            };
            let with = |t: &Tcp, on: bool| Tcp {
                options: wire::TcpOptions {
                    timestamps: on.then_some((1, 1)),
                    ..t.options.clone()
                },
                ..t.clone()
            };
            let reply = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 300,
                ack: syn.seq.wrapping_add(1),
                flags: flag::SYN | flag::ACK,
                ..syn.clone()
            };
            let ours = Tcp {
                seq: syn.seq.wrapping_add(1),
                ack: 301,
                flags: flag::ACK,
                ..syn.clone()
            };
            let mut monitor = Monitor::default();
            monitor.sent_tcp(1, Direction::Out, &ip, &with(&syn, true));
            monitor.delivered(2, &ip, &with(&syn, true));
            monitor.sent_tcp(3, Direction::In, &back, &with(&reply, first_had));
            monitor.delivered(4, &back, &with(&reply, first_had));
            monitor.sent_tcp(5, Direction::In, &back, &with(&reply, true));
            monitor.delivered(6, &back, &with(&reply, true));
            monitor.sent_tcp(7, Direction::Out, &ip, &with(&ours, false));
            monitor.violations.iter().any(|v| v.rule == "ts-missing")
        };
        assert!(missing(true));
        assert!(!missing(false));
    }

    #[test]
    fn text_with_an_ack_older_than_the_largest_window_is_owed_no_ack() {
        // Stream lab 1113584: the peer gave a window of 4 in its SYN,ACK and
        // 0 ever after. An ACK more than 4 before SND.UNA is not acceptable,
        // and its text is dropped (RFC 5961 5.2).
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let owed = |ack: u32| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    snd_max: Some(900),
                    own_right_edge: Some(1301),
                    ..Side::default()
                },
            );
            let told = |seq, flags, ack, window, len: usize| Tcp {
                seq,
                ack,
                flags: flag::ACK | flags,
                window,
                payload: vec![0; len],
                ..syn.clone()
            };
            monitor.delivered(1, &ip, &told(300, flag::SYN, 900, 4, 0));
            monitor.sides.get_mut(&sender).unwrap().snd_max = Some(910);
            monitor.delivered(2, &ip, &told(301, 0, 910, 0, 0));
            monitor.delivered(3, &ip, &told(301, 0, ack, 0, 1));
            monitor.sides[&sender].owed_acks.len()
        };
        assert_eq!(owed(905), 0);
        // Control: 906 is in MAX.SND.WND.
        assert_eq!(owed(906), 1);
    }

    #[test]
    fn the_window_of_a_segment_with_a_too_old_ack_is_not_heard() {
        // 300033001764 (ours>smol): the peer never gave more than 146, and a
        // forged segment far below SND.UNA said 1024. It is discarded (RFC
        // 5961 5.2), so its window is no MAX.SND.WND.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let heard = |ack: u32| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    snd_max: Some(900),
                    own_right_edge: Some(1301),
                    ..Side::default()
                },
            );
            let told = |seq, flags, ack, window| Tcp {
                seq,
                ack,
                flags: flag::ACK | flags,
                window,
                payload: Vec::new(),
                ..syn.clone()
            };
            monitor.delivered(1, &ip, &told(300, flag::SYN, 900, 146));
            monitor.sides.get_mut(&sender).unwrap().snd_max = Some(2000);
            monitor.delivered(2, &ip, &told(301, 0, 2000, 146));
            monitor.delivered(3, &ip, &told(301, 0, ack, 1024));
            monitor.sides[&sender].max_heard_window
        };
        assert_eq!(heard(1853), 146);
        assert_eq!(heard(1854), 1024, "control: 146 below SND.UNA");
    }

    #[test]
    fn text_past_the_ack_that_covers_its_start_was_not_taken() {
        // Stream lab 1122055: 301..500 may have been dropped, and so may
        // 301..400; ACK 400 says which of them was taken. Text at 450 is
        // then early, and owed no ACK of its own in order.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip
        };
        let reach = |ack: u32| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    snd_max: Some(900),
                    own_right_edge: Some(1301),
                    maybe: vec![(301, 500, false), (301, 400, false)],
                    ..Side::default()
                },
            );
            let t = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 900,
                ack,
                flags: flag::ACK,
                window: 1000,
                payload: Vec::new(),
                ..syn.clone()
            };
            monitor.sent_tcp(5, Direction::Out, &back, &t);
            let reached = monitor.sides[&sender].heard_end;
            // 1200000005529 (ours>smol): the longer text came in the same
            // instant, after that ACK was made; the next ACK covers it.
            monitor.sent_tcp(6, Direction::Out, &back, &Tcp { ack: 500, ..t });
            let unsent = monitor.violations.iter().any(|v| v.rule == "ack-unsent");
            assert!(!unsent, "ACK {ack}, then 500");
            reached
        };
        assert_eq!(reach(400), Some(400));
        // Controls: the ACK covers the longer one, or a part of it.
        assert_eq!(reach(500), Some(500));
        assert_eq!(reach(450), Some(450));
    }

    #[test]
    fn a_fin_at_a_window_of_0_that_text_replaced_was_not_taken() {
        // 300204066484 (ours>lwip): the FIN at 301 came at the edge of a
        // window of 0. Then 733 octets from 301 and a FIN came, which the
        // receiver may have discarded, and it acknowledged them all.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip
        };
        let unsent = |ack: u32| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    snd_max: Some(900),
                    own_right_edge: Some(1741),
                    maybe: vec![(301, 301, true), (301, 1034, true)],
                    ..Side::default()
                },
            );
            let t = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 900,
                ack,
                flags: flag::ACK,
                window: 706,
                payload: Vec::new(),
                ..syn.clone()
            };
            monitor.sent_tcp(5, Direction::Out, &back, &t);
            monitor.violations.iter().any(|v| v.rule == "ack-unsent")
        };
        assert!(!unsent(1035), "the text and its FIN");
        assert!(!unsent(302), "the first FIN alone");
        assert!(unsent(1036), "control: past the last FIN");
    }

    #[test]
    fn text_past_an_ack_may_be_taken_by_the_next_one() {
        // 1000423 (ours>smol): a burst arrives at once, and the first ACK
        // answers a segment before the one it ends inside of. The next ACK,
        // a microsecond later, covers that one too, and its FIN.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip
        };
        let run = |acks: &[u32]| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    snd_max: Some(900),
                    own_right_edge: Some(1301),
                    maybe: vec![(301, 500, true)],
                    ..Side::default()
                },
            );
            for (at, &ack) in (5..).zip(acks) {
                let t = Tcp {
                    sport: syn.dport,
                    dport: syn.sport,
                    seq: 900,
                    ack,
                    flags: flag::ACK,
                    window: 1000,
                    payload: Vec::new(),
                    ..syn.clone()
                };
                monitor.sent_tcp(at, Direction::Out, &back, &t);
            }
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-unsent")
                .count()
        };
        assert_eq!(run(&[400, 500]), 0);
        assert_eq!(run(&[400, 500, 501]), 0);
        assert_eq!(run(&[501]), 0);
        // Control: past what the segment had.
        assert_eq!(run(&[400, 502]), 1);
        assert_eq!(run(&[502]), 1);
    }

    #[test]
    fn an_ack_in_old_text_makes_no_later_window_old() {
        // Stream lab 1049863: ACK 901 with window 100 comes in text taken
        // before, and is dropped with it; ACK 900 with window 200, at
        // RCV.NXT, is then the newest.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let past = |seq: u32, len: usize| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    heard_una: Some(900),
                    taken_una: Some(900),
                    snd_max: Some(901),
                    own_right_edge: Some(1301),
                    wl: Some((301, 900, 900)),
                    wl_arrival: Some((301, 900, 0)),
                    latest_edge: Some(900),
                    ..Side::default()
                },
            );
            let told = |seq, ack, window, len: usize| Tcp {
                seq,
                ack,
                flags: flag::ACK,
                window,
                payload: vec![0; len],
                ..syn.clone()
            };
            monitor.delivered(5, &ip, &told(seq, 901, 100, len));
            monitor.delivered(6, &ip, &told(301, 900, 200, 0));
            let data = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 901,
                ack: 301,
                flags: flag::ACK,
                window: 4096,
                payload: vec![0; 150],
                ..syn.clone()
            };
            monitor.sent_tcp(7, Direction::Out, &back, &data);
            let now = |v: &&Violation| v.rule == "window-now";
            monitor.violations.iter().filter(now).count()
        };
        assert_eq!(past(250, 10), 0);
        // Control: the same ACK at RCV.NXT is taken, and 900 is older.
        assert_eq!(past(301, 0), 1);
    }

    #[test]
    fn text_with_new_sack_blocks_is_a_duplicate_ack_in_the_initial_flight() {
        // 300002515514: the third segment with text that SACKs new octets
        // starts loss recovery (RFC 6675 2 and 5), which the initial window
        // does not bound.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let sack = wire::TcpOptions {
            sack_permitted: true,
            ..wire::TcpOptions::default()
        };
        let open = |blocks: [u32; 3]| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                key_of(&ip, &syn),
                Side {
                    syn: Some(sack.clone()),
                    ..Side::default()
                },
            );
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(sack.clone()),
                    isn: Some(899),
                    heard_end: Some(301),
                    heard_una: Some(900),
                    snd_max: Some(904),
                    peer_mss: 1,
                    initial_open: true,
                    initial_flight: vec![Sent::fresh(0, 0, 1); 4],
                    ..Side::default()
                },
            );
            for (seq, right) in (301..).zip(blocks) {
                let text = Tcp {
                    seq,
                    ack: 900,
                    flags: flag::ACK,
                    window: 600,
                    payload: vec![0; 1],
                    options: wire::TcpOptions {
                        sack: vec![(901, right)],
                        ..wire::TcpOptions::default()
                    },
                    ..syn.clone()
                };
                monitor.delivered(5, &ip, &text);
            }
            monitor.sides[&sender].initial_open
        };
        assert!(!open([902, 903, 904]));
        // Control: the same block again tells nothing new.
        assert!(open([902, 903, 903]));
        // Control: octets never sent are no SACK information.
        assert!(open([902, 903, 905]));
    }

    /// RFC 8985 6.2: by time, a report of one later segment starts loss recovery.
    #[test]
    fn a_resend_of_the_first_segment_after_a_sack_ends_the_first_flight() {
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 1000];
        let open = |seq: u32, sacked: &[(u32, u32)]| {
            let mut monitor = Monitor::default();
            let side = monitor.sides.entry(key_of(&ip, &t)).or_default();
            side.heard_una = Some(t.seq);
            side.snd_max = Some(t.seq + 2000);
            side.latest_edge = Some(t.seq + 9000);
            side.heard_sacked = sacked.to_vec();
            side.initial_open = true;
            for (at, seq) in [(0, t.seq + 2000), (1_000, seq)] {
                monitor.sent_tcp(at, Direction::Out, &ip, &Tcp { seq, ..t.clone() });
            }
            monitor.sides[&key_of(&ip, &t)].initial_open
        };
        let sacked = [(t.seq + 2000, t.seq + 3000)];
        assert!(!open(t.seq, &sacked));
        assert!(open(t.seq, &[]), "control: nothing reported");
        assert!(open(t.seq + 3000, &sacked), "control: new data");
    }

    /// RFC 6675 5 (2): one ACK can start loss recovery.
    #[test]
    fn sack_blocks_of_more_than_two_segments_tell_of_a_loss() {
        let lost = |blocks: &[(u32, u32)]| {
            let mut side = Side {
                heard_una: Some(900),
                snd_max: Some(9_000),
                peer_mss: 1_000,
                ..Side::default()
            };
            new_octets_sacked(&mut side, blocks);
            tells_of_a_loss(&side)
        };
        assert!(lost(&[(1_900, 3_901)]));
        assert!(!lost(&[(1_900, 3_900)]), "control: two segments");
        assert!(lost(&[(1_900, 1_901), (1_902, 1_903), (1_904, 1_905)]));
        assert!(
            !lost(&[(1_900, 1_901), (1_902, 1_903)]),
            "control: two runs"
        );
    }

    #[test]
    fn a_sack_block_of_octets_never_sent_hides_no_later_one() {
        // 1410000105693: a block past SND.NXT came first, and what the later
        // blocks told below its edge was not counted.
        let mut side = Side {
            heard_una: Some(900),
            snd_max: Some(910),
            ..Side::default()
        };
        assert!(!new_octets_sacked(&mut side, &[(2000, 5000), (905, 903)]));
        assert!(new_octets_sacked(&mut side, &[(905, 906)]));
        assert!(new_octets_sacked(&mut side, &[(902, 903)]));
        assert!(new_octets_sacked(&mut side, &[(902, 906)]));
        assert!(!new_octets_sacked(&mut side, &[(903, 905), (902, 906)]));
        assert_eq!(side.heard_sacked, [(902, 906)]);
    }

    #[test]
    fn text_before_rcv_nxt_sets_no_recent_timestamp() {
        // 1410000107287: five segments in one poll. The second lies before
        // RCV.NXT and is the newest: RFC 7323 5.3 rejects it (R2) before its
        // timestamp is recorded, so the FIN, a little older, is taken.
        let (syn, ip) = syn_packet();
        let agreed = wire::TcpOptions {
            timestamps: Some((1, 0)),
            ..wire::TcpOptions::default()
        };
        let part = |seq: u32, len: usize, flags: u8, val: u32| Tcp {
            seq,
            ack: 1000,
            flags: flags | flag::ACK,
            window: 500,
            payload: vec![0; len],
            options: wire::TcpOptions {
                timestamps: Some((val, 1)),
                ..wire::TcpOptions::default()
            },
            ..syn.clone()
        };
        let sender = key_of(&ip, &syn);
        let receiver = reverse(&sender);
        let mut monitor = Monitor::default();
        let side = |heard: Option<u32>| Side {
            syn: Some(agreed.clone()),
            isn: Some(899),
            heard_end: heard,
            last_ack: heard,
            heard_una: Some(1000),
            snd_max: Some(1000),
            ..Side::default()
        };
        monitor.sides.insert(sender, side(None));
        monitor.sides.insert(receiver, side(Some(301)));
        monitor.delivered(10, &ip, &part(301, 20, 0, 30));
        monitor.delivered(10, &ip, &part(297, 8, 0, 50));
        monitor.delivered(10, &ip, &part(321, 0, flag::FIN, 40));
        let side = &monitor.sides[&receiver];
        assert_eq!(side.window_timestamp.map(|w| w.0), Some(30));
        assert_eq!(side.heard_end, Some(322));
    }

    #[test]
    fn a_fin_dropped_as_old_may_have_been_taken() {
        // As above, for a side the monitor holds at a newer timestamp than
        // it may have: an ACK of the FIN shows that it took it.
        let (syn, ip) = syn_packet();
        let agreed = wire::TcpOptions {
            timestamps: Some((1, 0)),
            ..wire::TcpOptions::default()
        };
        let sender = key_of(&ip, &syn);
        let receiver = reverse(&sender);
        let mut monitor = Monitor::default();
        let side = Side {
            syn: Some(agreed.clone()),
            isn: Some(899),
            heard_end: Some(301),
            heard_una: Some(1000),
            snd_max: Some(1000),
            window_timestamp: Some((50, 5)),
            ..Side::default()
        };
        monitor.sides.insert(receiver, side);
        monitor.sides.insert(
            sender,
            Side {
                syn: Some(agreed),
                ..Side::default()
            },
        );
        let fin = Tcp {
            seq: 301,
            ack: 1000,
            flags: flag::FIN | flag::ACK,
            options: wire::TcpOptions {
                timestamps: Some((40, 1)),
                ..wire::TcpOptions::default()
            },
            ..syn
        };
        monitor.delivered(10, &ip, &fin);
        assert_eq!(monitor.sides[&receiver].maybe, [(301, 301, true)]);
    }

    #[test]
    fn text_before_the_first_ack_of_a_crossed_open_sets_the_recent_timestamp() {
        // 1410000058568: both open at once, and text comes before this
        // side's SYN,ACK goes. Its timestamp is the newest; older text after
        // it is dropped (RFC 7323 5.3) and owed no ACK.
        let (mut syn, ip) = syn_packet();
        syn.options.timestamps = Some((30, 0));
        let back = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 899,
            ..syn.clone()
        };
        let reply = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(back.clone()),
            ..ip
        };
        let mut monitor = Monitor::default();
        monitor.sent_tcp(0, Direction::In, &reply, &back);
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.delivered(10, &ip, &syn);
        let text = |len: usize, val: u32| Tcp {
            seq: 301,
            ack: 900,
            flags: flag::ACK,
            payload: vec![0; len],
            options: wire::TcpOptions {
                timestamps: Some((val, 30)),
                ..wire::TcpOptions::default()
            },
            ..syn.clone()
        };
        monitor.delivered(20, &ip, &text(3, 40));
        monitor.delivered(30, &ip, &text(7, 35));
        let side = &monitor.sides[&reverse(&key_of(&ip, &syn))];
        assert_eq!(side.heard_end, Some(304));
    }

    #[test]
    fn text_over_the_edge_of_what_came_refreshes_the_recent_timestamp() {
        // Stream lab 16701: text from before RCV.NXT that goes past it sets
        // TS.Recent (RFC 7323 4.3); later text with an older TSval is then
        // dropped (5.3) and owed no ACK.
        let (syn, ip) = syn_packet();
        let stamped = |seq: u32, len: usize, val: u32| Tcp {
            seq,
            ack: 1000,
            flags: flag::ACK,
            window: 500,
            payload: vec![0; len],
            options: wire::TcpOptions {
                timestamps: Some((val, 1)),
                ..wire::TcpOptions::default()
            },
            ..syn.clone()
        };
        let first = stamped(301, 10, 30);
        let sender = key_of(&ip, &first);
        let receiver = reverse(&sender);
        let agreed = wire::TcpOptions {
            timestamps: Some((1, 0)),
            ..wire::TcpOptions::default()
        };
        let mut monitor = Monitor::default();
        let side = |heard: Option<u32>| Side {
            syn: Some(agreed.clone()),
            isn: Some(899),
            heard_end: heard,
            last_ack: heard,
            heard_una: Some(1000),
            snd_max: Some(1000),
            ..Side::default()
        };
        monitor.sides.insert(sender, side(None));
        monitor.sides.insert(receiver, side(Some(301)));
        monitor.delivered(10, &ip, &first);
        monitor.sides.get_mut(&receiver).expect("the side").last_ack = Some(311);
        // Its ACK is older than one that came (stream lab 41879).
        let over = Tcp {
            ack: 990,
            ..stamped(305, 20, 40)
        };
        monitor.delivered(20, &ip, &over);
        monitor.delivered(30, &ip, &stamped(325, 10, 35));
        let side = &monitor.sides[&receiver];
        assert_eq!(side.owed_acks.iter().map(|o| o.end).max(), Some(325));
    }

    #[test]
    fn text_after_a_fin_taken_is_owed_no_ack() {
        // 1415500000031 (ours>lwip): lwIP's FIN at 786 was taken and
        // acknowledged (787); then lwIP sent 16 octets from 786 and another
        // FIN. In CLOSE-WAIT "Ignore the segment text" (RFC 9293 3.10.7.4).
        let owed = |fin_first: bool| {
            let mut side = Side {
                heard_end: Some(769),
                ..Side::default()
            };
            take(&mut side, 0, 769, 786, fin_first);
            side.owed_acks.clear();
            take(&mut side, 1_000, 786, 802, true);
            side.owed_acks.iter().map(|o| o.end).max()
        };
        assert_eq!(owed(true), None);
        assert_eq!(owed(false), Some(803), "control: no FIN before");
    }

    #[test]
    fn a_segment_past_the_window_sets_no_wl1() {
        // Seed 903000003513: a segment past the receive window, which the
        // receiver drops, showed a wider edge; its SEG.SEQ was then held
        // against every later update as SND.WL1. Then an empty ACK at the
        // window's right edge gives 500 octets, and the data before it,
        // late, the 100 its sender had when it went.
        let (syn, ip) = syn_packet();
        let ack = |seq: u32, window: u16, data: usize| Tcp {
            seq,
            ack: 1000,
            flags: flag::ACK,
            window,
            payload: vec![0; data],
            ..syn.clone()
        };
        let peer = key_of(&ip, &ack(0, 0, 0));
        let sender = reverse(&peer);
        let new_data = |to: u32| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(peer, Side::default());
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    heard_una: Some(1000),
                    snd_max: Some(1000),
                    ..Side::default()
                },
            );
            monitor.delivered(1_000, &ip, &ack(301, 100, 0));
            monitor.delivered(2_000, &ip, &ack(9_000, 101, 0));
            monitor.delivered(3_000, &ip, &ack(401, 500, 0));
            monitor.delivered(4_000, &ip, &ack(301, 100, 100));
            let back = wire::Ip {
                src: ip.dst,
                dst: ip.src,
                ..ip.clone()
            };
            let data = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 1000,
                ack: 401,
                flags: flag::ACK,
                window: 4096,
                payload: vec![0; (to - 1000) as usize],
                ..syn.clone()
            };
            monitor.sent_tcp(5_000, Direction::Out, &back, &data);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "window-now" || v.rule == "window")
                .count()
        };
        assert_eq!(new_data(1_500), 0);
        // Control: past the widest edge given.
        assert_eq!(new_data(1_600), 1);
    }

    #[test]
    fn an_octet_past_the_syns_window_is_owed_no_ack() {
        // Stream lab 7347: the peer fills the 174 octets the SYN offered and
        // probes one past them, before this side sent any ACK. The probe may
        // be refused (RFC 9293 3.10.7.4, table 6).
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let syn = Tcp { window: 174, ..syn };
        let answer = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 500,
            ack: syn.seq.wrapping_add(1),
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        let owed = |octets: usize| {
            let text = Tcp {
                seq: 501,
                flags: flag::ACK,
                payload: vec![0; octets],
                ..answer.clone()
            };
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.sent_tcp(10, Direction::In, &back, &answer);
            monitor.delivered(20, &back, &answer);
            monitor.delivered(30, &back, &text);
            let side = &monitor.sides[&key_of(&ip, &syn)];
            side.owed_acks.iter().map(|o| o.end).max()
        };
        assert_eq!(owed(174), Some(675));
        assert_eq!(owed(175), Some(675));
    }

    #[test]
    fn a_window_on_an_earlier_sequence_number_sets_nothing() {
        // Stream lab 1677: text out of order moved SND.WL1 (RFC 9293
        // 3.10.7.4: "If SND.WL1 < SEG.SEQ ... set SND.WND"), then the hole
        // is sent again with a zero window, which sets none.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let first = Tcp {
            seq: 301,
            ack: 1000,
            flags: flag::ACK,
            window: 500,
            payload: vec![0; 10],
            ..syn.clone()
        };
        let ahead = Tcp {
            seq: 321,
            ..first.clone()
        };
        // New data sent after 311..321 came with a zero window, text past it
        // before or not.
        let window_now = |text_past_it: bool| {
            let zero = Tcp {
                seq: 311,
                window: 0,
                ..first.clone()
            };
            let peer = key_of(&ip, &first);
            let sender = reverse(&peer);
            let data = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 1000,
                ack: 331,
                payload: vec![0; 100],
                window: 4096,
                ..first.clone()
            };
            let mut monitor = Monitor::default();
            monitor.sides.insert(peer, Side::default());
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(999),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    heard_una: Some(1000),
                    snd_max: Some(1000),
                    ..Side::default()
                },
            );
            monitor.delivered(10, &ip, &first);
            if text_past_it {
                monitor.delivered(20, &ip, &ahead);
            }
            monitor.delivered(30, &ip, &zero);
            // All of it came: the same text again, past SND.WL1, is not
            // acceptable (stream lab 155788).
            monitor.sides.get_mut(&sender).expect("the side").last_ack = Some(331);
            let again = Tcp {
                seq: 325,
                payload: vec![0; 6],
                ..zero.clone()
            };
            monitor.delivered(35, &ip, &again);
            monitor.sent_tcp(40, Direction::Out, &back, &data);
            let now = |v: &&Violation| v.rule == "window-now";
            monitor.violations.iter().filter(now).count()
        };
        assert_eq!(window_now(true), 0);
        assert_eq!(window_now(false), 1);
    }

    #[test]
    fn what_a_closed_port_heard_bounds_no_connection_it_opens_later() {
        // 1410000147811: a SYN and a forged ACK of 100000 reach the port
        // while nothing is open on it; then it opens a connection itself,
        // and only that connection's segments give it a window.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let forged = Tcp {
            seq: syn.seq.wrapping_add(1),
            ack: 100_000,
            window: 1024,
            flags: flag::ACK,
            options: wire::TcpOptions::default(),
            ..syn.clone()
        };
        let own = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 825_760_158,
            ..syn.clone()
        };
        let answer = Tcp {
            ack: 825_760_159,
            window: 65_535,
            flags: flag::SYN | flag::ACK,
            ..syn.clone()
        };
        let data = Tcp {
            seq: 825_760_159,
            ack: syn.seq.wrapping_add(1),
            flags: flag::ACK,
            payload: vec![0; 1000],
            options: wire::TcpOptions::default(),
            ..own
        };
        let mut monitor = Monitor::default();
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.delivered(10, &ip, &syn);
        monitor.delivered(20, &ip, &forged);
        monitor.sent_tcp(30, Direction::In, &back, &own);
        monitor.delivered(40, &back, &own);
        monitor.sent_tcp(40, Direction::Out, &ip, &answer);
        monitor.delivered(50, &ip, &answer);
        monitor.sent_tcp(50, Direction::In, &back, &data);
        let windows = |v: &&Violation| v.rule.starts_with("window");
        assert_eq!(monitor.violations.iter().filter(windows).count(), 0);
        // Control: text past the window the SYN,ACK gave is still named.
        let past = Tcp {
            seq: 825_760_159 + 65_535,
            ..data
        };
        monitor.sent_tcp(60, Direction::In, &back, &past);
        assert_eq!(monitor.violations.iter().filter(windows).count(), 1);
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
                monitor.path_mtu_told(0, false, 3, 4, &body);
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
                monitor.path_mtu_told(0, false, 3, 4, &body);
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
    fn a_probe_into_a_shut_window_is_not_counted_in_the_loss_window() {
        let (syn, ip) = syn_packet();
        let sender = key_of(&ip, &syn);
        let seg = |seq: u32, len: usize| Tcp {
            seq,
            ack: 501,
            flags: flag::ACK,
            payload: vec![7; len],
            ..syn.clone()
        };
        let loss_window = |shut: bool| {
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
                monitor.sent_tcp(10_000, Direction::Out, &ip, &seg(1000 + 1460 * k, 1460));
            }
            // The timer's resend of the first: the loss window is 1460.
            monitor.sent_tcp(300_000, Direction::Out, &ip, &seg(1000, 1460));
            if shut {
                let side = monitor.sides.get_mut(&sender).unwrap();
                side.latest_edge = Some(1000);
                side.wl = None;
                monitor.sent_tcp(700_000, Direction::Out, &ip, &seg(1000, 1));
            } else {
                monitor.sent_tcp(700_000, Direction::Out, &ip, &seg(5380, 1));
            }
            monitor
                .violations
                .iter()
                .filter(|v| v.rule.starts_with("loss-window"))
                .count()
        };
        assert_eq!(loss_window(true), 0);
        assert_eq!(
            loss_window(false),
            1,
            "control: one new octet in an open window"
        );
    }

    #[test]
    fn a_packet_too_big_quoting_the_short_last_segment_resends_the_long_ones() {
        // 200382 (ours>smol): 1460, 1460 and 1198 octets are lost, and a
        // Fragmentation Needed of 1400 quotes the last, a packet of 1238
        // octets. The path's MTU is 1400 all the same, and the two that do
        // not fit go again at once. Linux does not compare the quoted length
        // either: tcp_v4_mtu_reduced resends when the MTU is below the one it
        // sent with (icsk_pmtu_cookie > mtu).
        let (syn, ip) = syn_packet();
        let seg = |seq: u32, len: usize| Tcp {
            seq,
            ack: 501,
            flags: flag::ACK,
            payload: vec![7; len],
            ..syn.clone()
        };
        let loss_window = |largest: usize| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                key_of(&ip, &syn),
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(299),
                    heard_una: Some(1000),
                    latest_edge: Some(100_000),
                    ..Side::default()
                },
            );
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1000, largest));
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(2460, largest));
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(3920, 1198));
            let body = frag_needed_body(&ip, &seg(3920, 1198), 1238, 1400);
            monitor.path_mtu_told(0, false, 3, 4, &body);
            for k in 0..2 {
                let at = 1000 + 1460 * k;
                monitor.sent_tcp(105_000, Direction::Out, &ip, &seg(at, 1360));
                monitor.sent_tcp(105_000, Direction::Out, &ip, &seg(at + 1360, 100));
            }
            monitor
                .violations
                .iter()
                .filter(|v| v.rule.starts_with("loss-window"))
                .count()
        };
        assert_eq!(loss_window(1460), 0);
        // Control: every segment fits the MTU named, so the notice asks for
        // no resend, and two segments at once are over LW.
        assert_eq!(loss_window(1360), 1);
    }

    #[test]
    fn limited_transmit_after_a_timeout_is_not_over_the_loss_window() {
        // 1416000033223 (stream lab, no SACK): the timer resends the first
        // segment, and each of the next two duplicate ACKs lets one segment
        // of new data go. RFC 3042 and RFC 5681 3.2 ("On the first and
        // second duplicate ACKs received at a sender, a TCP SHOULD send a
        // segment of previously unsent data") make no exception after a
        // timeout.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let seg = |seq: u32, len: usize| Tcp {
            seq,
            ack: 501,
            flags: flag::ACK,
            payload: vec![7; len],
            ..syn.clone()
        };
        let dup = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq: 501,
            ack: 1000,
            flags: flag::ACK,
            window: 60_000,
            options: wire::TcpOptions::default(),
            payload: Vec::new(),
            ..syn.clone()
        };
        let loss_window = |dupacks: usize, new: &[(u32, usize)]| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                key_of(&ip, &syn),
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(299),
                    heard_una: Some(1000),
                    heard_end: Some(501),
                    latest_edge: Some(61_000),
                    ..Side::default()
                },
            );
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1000, 300));
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(1300, 200));
            monitor.sent_tcp(1_200_000, Direction::Out, &ip, &seg(1000, 500));
            for (k, (seq, len)) in new.iter().enumerate() {
                let at = 1_200_100 + 100 * i64::try_from(k).unwrap();
                if k < dupacks {
                    monitor.sent_tcp(at - 50, Direction::In, &back, &dup);
                    monitor.delivered(at, &back, &dup);
                }
                monitor.sent_tcp(at, Direction::Out, &ip, &seg(*seq, *len));
            }
            monitor
                .violations
                .iter()
                .filter(|v| v.rule.starts_with("loss-window"))
                .count()
        };
        let new = [(1500, 536), (2036, 100)];
        assert_eq!(loss_window(2, &new), 0);
        // Controls: with no duplicate ACK both are over LW, and a
        // duplicate ACK lets no old data go again.
        assert_eq!(loss_window(0, &new), 1);
        assert_eq!(loss_window(2, &[(1000, 536), (1300, 100)]), 1);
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
    fn data_owed_an_ack_when_the_receiver_closed_silently_is_owed_none() {
        // The octet the stack under test sends is owed an ACK by the peer,
        // who closes silently 1 ms later.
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
        // As DST 1427000064878 (ours>smol): 150 octets came 1.3 ms before
        // the user timeout closed the receiver, inside its ACK delay.
        let owed = |closed: (u16, u16, i64)| {
            let mut monitor = Monitor::default();
            monitor.closed.push(closed);
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.delivered(100, &ip, &syn);
            monitor.sent_tcp(100, Direction::In, &back, &syn_ack);
            monitor.delivered(200, &back, &syn_ack);
            monitor.sent_tcp(200, Direction::Out, &ip, &data);
            monitor.delivered(300, &ip, &data);
            monitor.owed_at_end(2_000_000);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-delay")
                .count()
        };
        assert_eq!(owed((syn.dport, syn.sport, 1_300)), 0);
        // Controls: closed when the ACK was already late, and the other end.
        assert_eq!(owed((syn.dport, syn.sport, 600_000)), 1);
        assert_eq!(owed((syn.sport, syn.dport, 1_300)), 1);
    }

    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "the handshake and the flight, in order"
    )]
    fn a_tsval_carried_in_overlapping_fragments_is_not_surely_ts_recent() {
        // 1410600011087 (ours>smol): the peer's FIN segment came as IPv4
        // fragments with an overlap, and the receiver dropped it whole (its
        // next segment echoed the older TSval 1010, not 1011). The peer's
        // ACK with TSval 1010 and a SACK block that came after it is a
        // duplicate ACK, and the new segment it let go is Limited Transmit
        // (RFC 3042), not past the initial window.
        let flight = |may_drop: bool| {
            let (syn, ip) = syn_packet();
            let opts = wire::TcpOptions {
                mss: Some(1460),
                sack_permitted: true,
                timestamps: Some((1001, 0)),
                ..wire::TcpOptions::default()
            };
            let back = wire::Ip {
                src: ip.dst,
                dst: ip.src,
                ..ip.clone()
            };
            let peer = |seq: u32, flags: u8, len: usize, tsval: u32, sack: Vec<(u32, u32)>| Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq,
                ack: if flags & flag::ACK == 0 { 0 } else { 301 },
                flags,
                window: 65_535,
                options: wire::TcpOptions {
                    mss: None,
                    sack_permitted: flags & flag::SYN != 0,
                    timestamps: Some((tsval, if flags & flag::ACK == 0 { 0 } else { 7 })),
                    sack,
                    ..wire::TcpOptions::default()
                },
                payload: vec![1; len],
                ..syn.clone()
            };
            let ours = |seq: u32, ack: u32, flags: u8, len: usize, echo: u32| Tcp {
                seq,
                ack,
                flags,
                window: 2205,
                options: wire::TcpOptions {
                    timestamps: Some((7, echo)),
                    ..if flags & flag::SYN == 0 {
                        wire::TcpOptions::default()
                    } else {
                        opts.clone()
                    }
                },
                payload: vec![2; len],
                ..syn.clone()
            };
            let peer_syn = Tcp {
                options: opts.clone(),
                ..peer(499, flag::SYN, 0, 1001, Vec::new())
            };
            let fin = peer(2205 + 500, flag::ACK | flag::FIN, 1024, 1011, Vec::new());
            let mut m = Monitor::default();
            if may_drop {
                m.may_drop.push((50, fin.sport, fin.dport, fin.seq));
            }
            m.sent_tcp(0, Direction::In, &back, &peer_syn);
            m.delivered(1, &back, &peer_syn);
            let syn_ack = ours(300, 500, flag::SYN | flag::ACK, 0, 1001);
            m.sent_tcp(2, Direction::Out, &ip, &syn_ack);
            m.delivered(3, &ip, &syn_ack);
            for (seq, len) in [(500, 757), (1257, 1448)] {
                let data = peer(seq, flag::ACK, len, 1006, Vec::new());
                m.sent_tcp(4, Direction::In, &back, &data);
                m.delivered(5, &back, &data);
            }
            // Three segments, the initial window at an SMSS of 1440 (RFC
            // 5681 3.1).
            for k in 0..3 {
                let seg = ours(301 + 1440 * k, 2705, flag::ACK, 1440, 1006);
                m.sent_tcp(10, Direction::Out, &ip, &seg);
                m.delivered(15, &ip, &seg);
            }
            let dup = peer(2705, flag::ACK, 0, 1010, vec![(1741, 3181)]);
            m.sent_tcp(20, Direction::In, &back, &dup);
            m.sent_tcp(30, Direction::In, &back, &fin);
            m.delivered(50, &back, &fin);
            m.delivered(60, &back, &dup);
            let limited = ours(301 + 4320, 2705, flag::ACK, 1448, 1010);
            m.sent_tcp(60, Direction::Out, &ip, &limited);
            m.initial_window_rules();
            m.violations.iter().map(|v| v.rule).collect::<Vec<_>>()
        };
        assert_eq!(
            flight(false),
            ["initial-window-segments", "initial-window"],
            "control: TS.Recent 1011 makes the ACK stale"
        );
        assert_eq!(flight(true), [""; 0]);
    }

    /// The probe starts the retransmission timer again (RFC 8985 7.3), so the
    /// time from the first send to the first resend is no gap of that timer.
    #[test]
    fn a_series_of_the_timer_begins_after_a_tail_loss_probe() {
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 1000];
        let subject = ip.src;
        let key = key_of(&ip, &t);
        // The sends of `t`, after one of new text at `probe`.
        let flat_of = |t: &Tcp, sack_permitted, least_rtt, probe: Option<i64>, times: &[i64]| {
            let mut monitor = Monitor::default();
            for key in [key, reverse(&key)] {
                let side = monitor.sides.entry(key).or_default();
                side.syn = Some(wire::TcpOptions {
                    sack_permitted,
                    ..wire::TcpOptions::default()
                });
                side.rtt.least = Some(least_rtt);
                side.heard_una = Some(t.seq);
            }
            monitor.sent_tcp(0, Direction::Out, &ip, t);
            if let Some(at) = probe {
                let seq = t.seq + 1000;
                monitor.sent_tcp(at, Direction::Out, &ip, &Tcp { seq, ..t.clone() });
            }
            for at in times {
                monitor.sent_tcp(*at, Direction::Out, &ip, t);
            }
            !monitor.flat_backoff(subject).is_empty()
        };
        let flat = |sack, probe, times: &[i64]| flat_of(&t, sack, 100_000, probe, times);
        // New text at 202 ms, then the timer after 300 and 600 ms.
        let timer = [502_000, 1_102_000];
        assert!(!flat(true, Some(202_000), &timer));
        // The one segment again at 202 ms, then the timer.
        assert!(!flat(true, None, &[202_000, 502_000, 1_102_000]));
        // A round trip of 50 ms measured since.
        assert!(!flat_of(
            &t,
            true,
            50_000,
            None,
            &[102_000, 204_000, 408_000]
        ));
        assert!(flat(true, None, &[102_000, 204_000, 408_000]), "control");
        // A long round trip: the timer's time comes before two of them.
        let late = [523_000, 1_046_000, 2_092_000];
        assert!(!flat_of(&t, true, 322_256, None, &late));
        let soon = [500_000, 1_000_000, 2_000_000];
        assert!(flat_of(&t, true, 322_256, None, &soon), "control");
        // A FIN alone is a last segment too.
        let fin = Tcp {
            flags: flag::ACK | flag::FIN,
            payload: vec![],
            ..t.clone()
        };
        assert!(!flat_of(
            &fin,
            true,
            100_000,
            None,
            &[202_000, 404_000, 808_000]
        ));
        assert!(flat_of(
            &fin,
            true,
            100_000,
            None,
            &[202_000, 404_000, 606_000]
        ));
        // Controls: no SACK, text too soon for a probe, and a timer that does
        // not back off after the probe.
        assert!(flat(false, Some(202_000), &timer));
        assert!(flat(true, Some(150_000), &timer));
        assert!(flat(true, Some(202_000), &[502_000, 802_000, 1_102_000]));
        assert!(flat(true, None, &[300_000, 600_000, 900_000]));
    }

    /// The smallest round trip of a segment that went once.
    #[test]
    fn a_round_trip_is_measured_from_a_segment_that_went_once() {
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 1000];
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let least = |goes_again: bool| {
            let mut monitor = Monitor::default();
            let side = monitor.sides.entry(key_of(&ip, &t)).or_default();
            side.heard_una = Some(t.seq);
            side.heard_end = Some(500);
            side.rtt.least = Some(90_000);
            monitor.sent_tcp(0, Direction::Out, &ip, &t);
            if goes_again {
                monitor.sent_tcp(20_000, Direction::Out, &ip, &t);
            }
            let ack = Tcp {
                sport: t.dport,
                dport: t.sport,
                seq: 500,
                ack: t.seq + 1000,
                payload: vec![],
                ..t.clone()
            };
            monitor.delivered(30_000, &back, &ack);
            monitor.sides[&key_of(&ip, &t)].rtt.least
        };
        assert_eq!(least(false), Some(30_000));
        assert_eq!(least(true), Some(90_000));
    }

    /// RFC 8985 7.3: a probe goes only if "there is no other previous loss
    /// probe still in flight", whatever else the peer said since.
    #[test]
    fn a_second_tail_loss_probe_waits_for_the_ack_of_the_first() {
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 1000];
        let key = key_of(&ip, &t);
        let generations = |una: u32| {
            let mut monitor = Monitor::default();
            for key in [key, reverse(&key)] {
                let side = monitor.sides.entry(key).or_default();
                side.syn = Some(wire::TcpOptions {
                    sack_permitted: true,
                    ..wire::TcpOptions::default()
                });
                side.rtt.least = Some(100_000);
                side.heard_una = Some(t.seq);
            }
            let mut send = |at: i64, k: u32, heard: Option<u32>| {
                let side = monitor.sides.entry(key).or_default();
                // A wider window moves the generation and no SND.UNA.
                side.generation += u32::from(heard.is_some());
                side.heard_una = heard.or(side.heard_una);
                let seq = t.seq + 1000 * k;
                monitor.sent_tcp(at, Direction::Out, &ip, &Tcp { seq, ..t.clone() });
                monitor.sides[&key].generation
            };
            send(0, 0, None);
            let first = send(202_000, 1, None);
            // Too soon for a probe, and still out at the next.
            send(250_000, 2, None);
            (first, send(500_000, 3, Some(t.seq + una)))
        };
        // The wider window alone is one generation, a probe one more.
        assert_eq!(generations(0), (1, 2));
        assert_eq!(generations(1000), (1, 2));
        assert_eq!(generations(2000), (1, 3));
    }

    #[test]
    fn one_new_segment_alone_a_probe_timeout_after_the_flight_is_a_tail_loss_probe() {
        // DST round 513, 300002910943 (smol>linux, Linux 7.3.9): a round
        // trip of 943 us in the handshake, ten segments of 1440 at 6.31 and
        // 6.47 ms, both ACKs dropped, an eleventh alone at 13.738 ms.
        let flight = |eleventh: i64, len: u64| {
            let mut f: Vec<Sent> = (0..10)
                .map(|k| Sent::fresh(if k < 5 { 6_310 } else { 6_472 }, 0, 1440))
                .collect();
            f.push(Sent::fresh(eleventh, 0, len));
            f
        };
        assert_eq!(
            tail_loss_probe(&flight(13_738, 1440), Some(943), 1440),
            Some(10)
        );
        // A clock of whole milliseconds reads 6.472 as 6 and has 3.886 over at 10.
        assert_eq!(
            tail_loss_probe(&flight(10_000, 1440), Some(943), 1440),
            Some(10)
        );
        assert_eq!(
            tail_loss_probe(&flight(7_400, 1440), Some(943), 1440),
            None,
            "control: sooner than 2 ms after the last, less one of its clock"
        );
        assert_eq!(
            tail_loss_probe(&flight(10_400, 1440), Some(1_943), 1440),
            Some(10),
            "a round trip of 1.943 ms is 1 to such a clock"
        );
        assert_eq!(
            tail_loss_probe(&flight(9_400, 1440), Some(1_943), 1440),
            None,
            "control: sooner than twice that and 2 ms, less one"
        );
        assert_eq!(
            tail_loss_probe(&flight(6_472, 1440), Some(943), 1440),
            None,
            "control: with the others"
        );
        let mut more = flight(13_738, 1440);
        more.push(Sent::fresh(30_000, 0, 1440));
        assert_eq!(
            tail_loss_probe(&more, Some(943), 1440),
            Some(10),
            "the first alone, and the twelfth counts"
        );
        more[11].at = 13_738;
        assert_eq!(
            tail_loss_probe(&more, Some(943), 1440),
            None,
            "control: two at once"
        );
        assert_eq!(
            tail_loss_probe(&flight(13_738, 2880), Some(943), 1440),
            None,
            "control: more than one segment"
        );
        assert_eq!(
            tail_loss_probe(&flight(13_738, 1440), None, 1440),
            None,
            "control: no round trip measured, a PTO of 1 s"
        );
    }

    /// 500001312 (smol>ours): a probe goes when the timer would, if that is
    /// sooner than two round trips after the last send (RFC 8985 7.2).
    #[test]
    fn a_tail_loss_probe_goes_no_later_than_the_timer() {
        let is_probe = |at: i64, again: bool| {
            let mut flight: Vec<Sent> = [0, 80_000, 160_000, 240_000, at]
                .map(|at| Sent::fresh(at, 0, 61))
                .into();
            flight[1].resend = again;
            tail_loss_probe(&flight, Some(100_000), 1440) == Some(4)
        };
        assert!(is_probe(305_000, false));
        assert!(!is_probe(290_000, false), "control: before the timer");
        assert!(
            !is_probe(305_000, true),
            "control: a timer that began again"
        );
    }

    /// 300099000348 (ours>smol): a host in SYN-RECEIVED may drop the SYN,ACK that
    /// answers its SYN (RFC 9293 3.10.7.4) and time the ACK of its SYN,ACK. Any
    /// other ACK of the SYN ends its timing: the next one acknowledges nothing new
    /// (RFC 7323 4.3).
    #[test]
    fn each_copy_of_a_syn_is_timed_by_its_own_echo() {
        const SYN_ACK: u8 = flag::SYN | flag::ACK;
        let syn = syn_packet().0;
        let least = |sent: [(u8, u32); 2], heard: &[(i64, u8, u32)]| {
            let mut rtt = RoundTrip::default();
            for (at, (flags, tsval)) in [1_000, 3_000].into_iter().zip(sent) {
                let mut syn = syn.clone();
                syn.flags = flags;
                syn.options.timestamps = Some((tsval, 0));
                rtt.sent_syn(&syn, at);
            }
            for (at, flags, echo) in heard {
                let mut ack = syn.clone();
                (ack.flags, ack.ack) = (*flags, syn.seq + 1);
                ack.options.timestamps = Some((9, *echo));
                rtt.acked(&ack, *at);
            }
            rtt.least
        };
        let crossed = [(flag::SYN, 1), (SYN_ACK, 3)];
        let first = (7_000, SYN_ACK, 1);
        assert_eq!(least(crossed, &[first]), Some(6_000));
        assert_eq!(least(crossed, &[first, (7_200, flag::ACK, 3)]), Some(4_200));
        assert_eq!(least(crossed, &[first, (7_200, SYN_ACK, 3)]), Some(6_000));
        let read = (7_000, flag::ACK, 1);
        assert_eq!(least(crossed, &[read, (7_200, flag::ACK, 3)]), Some(6_000));
        assert_eq!(least(crossed, &[(7_000, flag::ACK, 2)]), None, "no copy's");
        let again = [(flag::SYN, 1), (flag::SYN, 3)];
        assert_eq!(least(again, &[first, (7_200, SYN_ACK, 3)]), Some(6_000));
        let answers = [(SYN_ACK, 1), (SYN_ACK, 3)];
        assert_eq!(least(answers, &[read, (7_200, flag::ACK, 3)]), Some(6_000));
        let same = [(flag::SYN, 1), (flag::SYN, 1)];
        assert_eq!(least(same, &[first]), Some(6_000));
    }

    /// 500013969 and 300091002347 (ours>smol): a segment is resent, and only the
    /// one after it, which the peer `SACKed` after or before that, gives a round trip.
    #[test]
    fn a_sack_gives_a_round_trip() {
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.payload = vec![7; 1000];
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let least_if = |times: [i64; 2], acked: u32, sack: Vec<(u32, u32)>| {
            let mut monitor = Monitor::default();
            let side = monitor.sides.entry(key_of(&ip, &t)).or_default();
            (side.heard_una, side.snd_max) = (Some(t.seq), Some(t.seq));
            side.heard_end = Some(500);
            for k in [0, 1] {
                let seq = t.seq + 1000 * k;
                monitor.sent_tcp(0, Direction::Out, &ip, &Tcp { seq, ..t.clone() });
            }
            let mut ack = Tcp {
                sport: t.dport,
                dport: t.sport,
                seq: 500,
                ack: t.seq + acked,
                payload: vec![],
                ..t.clone()
            };
            ack.options.sack = sack;
            for at in times {
                if at == 15_000 {
                    monitor.delivered(at, &back, &ack);
                } else {
                    monitor.sent_tcp(at, Direction::Out, &ip, &t);
                }
            }
            monitor.sides[&key_of(&ip, &t)].rtt.least
        };
        let least = |sack| least_if([15_000, 16_000], 0, sack);
        let second = vec![(t.seq + 1000, t.seq + 2000)];
        assert_eq!(least_if([10_000, 15_000], 0, second), Some(15_000));
        assert_eq!(least_if([10_000, 15_000], 1000, vec![]), None, "resent");
        assert_eq!(least(vec![(t.seq + 1000, t.seq + 2000)]), Some(15_000));
        assert_eq!(
            least(vec![(t.seq + 1000, t.seq + 1500)]),
            None,
            "a part of it"
        );
        assert_eq!(least(vec![]), None);
    }

    /// 500006806 (ours>smol): the same in the backoff of the timer, which the
    /// probe starts again.
    #[test]
    fn a_probe_at_the_time_of_the_timer_begins_a_series() {
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 1000];
        let key = key_of(&ip, &t);
        let is_flat = |probe: i64| {
            let mut monitor = Monitor::default();
            for key in [key, reverse(&key)] {
                let side = monitor.sides.entry(key).or_default();
                side.syn = Some(wire::TcpOptions {
                    sack_permitted: true,
                    ..wire::TcpOptions::default()
                });
                side.rtt.least = Some(300_000);
                (side.heard_una, side.snd_max) = (Some(t.seq), Some(t.seq));
            }
            let sends = [
                (0, 0),
                (300_000, 1),
                (probe, 2),
                (1_040_000, 0),
                (2_080_000, 0),
            ];
            for (at, k) in sends {
                let seq = t.seq + 1000 * k;
                monitor.sent_tcp(at, Direction::Out, &ip, &Tcp { seq, ..t.clone() });
            }
            !monitor.flat_backoff(ip.src).is_empty()
        };
        assert!(!is_flat(520_000));
        assert!(is_flat(450_000), "control: before the timer");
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
        // 501..601 came before the hole was filled, and the prompt ACK of
        // the hole stops at 501: RCV.NXT (RFC 9293 3.4), so the receiver
        // did not hold it, which 3.10.7.4 allows ("SHOULD be held"). It is
        // owed an ACK only once sent again (1400000191963).
        assert_eq!(late(false), 0);
        assert_eq!(late(true), 0);
    }

    #[test]
    fn only_resends_of_the_earliest_unacknowledged_octet_are_the_timers() {
        // DST seed 1423000016319 (ours>ours): 1623817793, not SND.UNA, went
        // at a segment's start at 29 ms, inside a segment at the timer's
        // first resend (218 ms), at a start again at 662 and 1506 ms; the
        // timer's resends of SND.UNA, 218, 422 and 844 ms apart, double.
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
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
        let seg = |seq: u32, len: usize| Tcp {
            seq,
            payload: vec![7; len],
            ..t.clone()
        };
        let sends = |last: i64| {
            let mut monitor = Monitor::default();
            monitor.delivered(-10, &back, &syn_ack);
            monitor.delivered(-5, &back, &back_t);
            monitor.sent_tcp(0, Direction::Out, &ip, &seg(300, 100));
            monitor.sent_tcp(7_000, Direction::Out, &ip, &seg(400, 100));
            monitor.sent_tcp(218_000, Direction::Out, &ip, &seg(300, 88));
            monitor.sent_tcp(218_000, Direction::Out, &ip, &seg(388, 112));
            for at in [640_000, last] {
                monitor.sent_tcp(at, Direction::Out, &ip, &seg(300, 100));
                monitor.sent_tcp(at, Direction::Out, &ip, &seg(400, 100));
            }
            let mut flat = monitor.flat_backoff(subject);
            flat.sort_unstable();
            flat
        };
        assert_eq!(sends(1_484_000), Vec::new());
        assert_eq!(
            sends(1_062_000),
            vec![(300, vec![0, 218_000, 640_000, 1_062_000])],
            "control: a gap that does not grow"
        );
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
    fn a_resend_at_the_instant_of_a_duplicate_ack_is_not_the_timers() {
        // 930224 (smol>ours): the timer sends at 1.03 and 3.03 s, and a
        // duplicate ACK at 3.04 s is answered with the segment at once.
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        t.payload = vec![7; 767];
        let subject = ip.src;
        let dup = Tcp {
            sport: t.dport,
            dport: t.sport,
            seq: 500,
            ack: t.seq,
            payload: Vec::new(),
            ..t.clone()
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(dup.clone()),
            ..ip
        };
        let syn_ack = Tcp {
            seq: 499,
            flags: flag::SYN | flag::ACK,
            ..dup.clone()
        };
        let sends = |dup_at: i64| {
            let mut monitor = Monitor::default();
            monitor.delivered(-10, &back, &syn_ack);
            monitor.delivered(-5, &back, &dup);
            monitor.sent_tcp(0, Direction::Out, &ip, &t);
            monitor.sent_tcp(1_000_000, Direction::Out, &ip, &t);
            monitor.sent_tcp(3_000_000, Direction::Out, &ip, &t);
            monitor.delivered(dup_at, &back, &dup);
            monitor.sent_tcp(3_010_000, Direction::Out, &ip, &t);
            monitor.flat_backoff(subject).len()
        };
        assert_eq!(sends(3_010_000), 0);
        assert_eq!(sends(3_005_000), 1, "control: a send on its own");
    }

    #[test]
    fn a_resend_of_loss_recovery_is_no_send_of_the_timers() {
        // 400047000016 (ours>ours): a SACK at 0.205 s, the hole again at
        // 0.289 s, and the timer, set at 0.171 s for 1 s, at 1.171 s. The
        // RTO was 293 ms by then, and doubles from there.
        let (mut t, ip) = syn_packet();
        t.options.sack_permitted = true;
        let syn = t.clone();
        t.flags = flag::ACK;
        t.seq = syn.seq + 1;
        t.ack = 500;
        t.options = wire::TcpOptions::default();
        t.payload = vec![7; 767];
        let second = Tcp {
            seq: t.seq + 767,
            ..t.clone()
        };
        let mut ack = Tcp {
            sport: t.dport,
            dport: t.sport,
            seq: 500,
            ack: t.seq,
            payload: Vec::new(),
            ..t.clone()
        };
        let syn_ack = Tcp {
            seq: 499,
            flags: flag::SYN | flag::ACK,
            options: syn.options.clone(),
            ..ack.clone()
        };
        ack.options.sack = vec![(second.seq, second.seq + 767)];
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(ack.clone()),
            ..ip
        };
        let sends = |resends: &[i64]| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.sent_tcp(135_000, Direction::In, &back, &syn_ack);
            monitor.delivered(135_000, &back, &syn_ack);
            monitor.sent_tcp(171_000, Direction::Out, &ip, &t);
            monitor.sent_tcp(171_000, Direction::Out, &ip, &second);
            monitor.delivered(205_000, &back, &ack);
            for at in resends {
                monitor.sent_tcp(*at, Direction::Out, &ip, &t);
            }
            monitor.flat_backoff(ip.src)
        };
        assert_eq!(
            sends(&[289_000, 1_171_000, 1_757_000, 2_929_000]),
            Vec::new()
        );
        assert_eq!(
            sends(&[289_000, 1_171_000, 1_757_000, 2_343_000]),
            vec![(t.seq, vec![1_171_000, 1_757_000, 2_343_000])],
            "control: a timer that does not double"
        );
    }

    #[test]
    fn a_fin_sent_again_with_the_text_before_it_is_in_its_series() {
        // 300006657626 (ours>smol): the FIN goes alone at 3 s, with the last
        // 50 octets at 6 s, and alone again at 12 and 24 s.
        let (mut t, ip) = syn_packet();
        t.flags = flag::ACK;
        t.ack = 500;
        let subject = ip.src;
        let fin = Tcp {
            seq: 350,
            flags: flag::ACK | flag::FIN,
            ..t.clone()
        };
        let with_text = Tcp {
            seq: 300,
            payload: vec![7; 50],
            ..fin.clone()
        };
        let ack = Tcp {
            sport: t.dport,
            dport: t.sport,
            seq: 500,
            ack: 350,
            ..t
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(ack.clone()),
            ..ip
        };
        let syn_ack = Tcp {
            seq: 499,
            flags: flag::SYN | flag::ACK,
            ..ack
        };
        let flat_at = |last: i64| {
            let mut monitor = Monitor::default();
            monitor.delivered(-10, &back, &syn_ack);
            monitor.sent_tcp(1_500_000, Direction::Out, &ip, &with_text);
            monitor.sent_tcp(3_000_000, Direction::Out, &ip, &fin);
            monitor.sent_tcp(6_000_000, Direction::Out, &ip, &with_text);
            monitor.sent_tcp(12_000_000, Direction::Out, &ip, &fin);
            monitor.sent_tcp(last, Direction::Out, &ip, &fin);
            !monitor.flat_backoff(subject).is_empty()
        };
        assert!(!flat_at(24_000_000));
        assert!(flat_at(18_000_000), "control: 3, 6 and 6 s");
    }

    #[test]
    fn a_smaller_window_after_text_that_may_be_taken_is_not_sure() {
        // 1062661 (ours>ours): text without the timestamp the SYNs agreed on
        // is taken, and an ACK sent before it, with a smaller window, comes
        // after it. The text sent then fits the window of the text.
        let (mut syn, ip) = syn_packet();
        syn.options.timestamps = Some((1, 0));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let reply = |seq: u32, flags: u8, window: u16, len: usize| Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq,
            ack: syn.seq + 1,
            flags,
            window,
            payload: vec![7; len],
            ..syn.clone()
        };
        let past = |len: usize| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            let syn_ack = reply(500, flag::SYN | flag::ACK, 100, 0);
            monitor.sent_tcp(0, Direction::In, &back, &syn_ack);
            monitor.delivered(10, &back, &syn_ack);
            let mut own = Tcp {
                seq: syn.seq + 1,
                ack: 501,
                flags: flag::ACK,
                payload: Vec::new(),
                ..syn.clone()
            };
            own.window = 1000;
            monitor.sent_tcp(10, Direction::Out, &ip, &own);
            let mut text = reply(501, flag::ACK, 809, len);
            text.options.timestamps = None;
            monitor.sent_tcp(20, Direction::In, &back, &text);
            monitor.delivered(30, &back, &text);
            monitor.delivered(40, &back, &reply(501, flag::ACK, 189, 0));
            own.payload = vec![7; 809];
            own.ack = 501 + len as u32;
            monitor.sent_tcp(50, Direction::Out, &ip, &own);
            monitor.violations.iter().any(|v| v.rule == "window-now")
        };
        assert!(!past(317));
        assert!(past(0), "control: nothing moved RCV.NXT, so 189 counts");
    }

    #[test]
    fn text_past_the_window_is_owed_no_ack_until_it_comes_again() {
        // 102442 (ours>formal): the window is 184 octets, and the peer sends
        // 1440 at 250 ms. What fits is acknowledged at once; the rest comes
        // again 184 octets at a time, each acknowledged at once.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let late = |answered: bool| {
            let mut monitor = Monitor::default();
            let peer = |seq: u32, len: usize| Tcp {
                seq,
                ack: 500,
                flags: flag::ACK,
                payload: vec![7; len],
                ..syn.clone()
            };
            let ours = |ack: u32, flags: u8| Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: if flags & flag::SYN == 0 { 500 } else { 499 },
                ack,
                flags,
                window: 184,
                payload: Vec::new(),
                ..syn.clone()
            };
            let first = syn.seq + 1;
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.delivered(0, &ip, &syn);
            let a = ours(first, flag::SYN | flag::ACK);
            monitor.sent_tcp(0, Direction::In, &back, &a);
            monitor.delivered(0, &back, &a);
            let mut at = 250_000;
            let mut next = first;
            let whole = peer(next, 1440);
            monitor.sent_tcp(at, Direction::Out, &ip, &whole);
            monitor.delivered(at, &ip, &whole);
            while next < first + 1440 {
                next += 184;
                if answered || next > first + 1440 {
                    monitor.sent_tcp(at, Direction::In, &back, &ours(next, flag::ACK));
                }
                at += 100_000;
                let t = peer(next, 184);
                monitor.sent_tcp(at, Direction::Out, &ip, &t);
                monitor.delivered(at, &ip, &t);
            }
            monitor.violations.iter().any(|v| v.rule == "ack-delay")
        };
        assert!(!late(true));
        assert!(late(false), "control: no ACK for 0.8 s");
    }

    #[test]
    fn text_into_a_window_taken_back_is_owed_no_ack() {
        // 32985 (smol>linux): Linux's buffer is full and its last ACK says
        // window 0, short of the edge it offered before. The 536 octets on
        // the way are dropped, and taken when they come again.
        let owed = |window: u32| {
            let mut side = Side {
                heard_end: Some(300),
                last_ack: Some(300),
                ..Side::default()
            };
            offer(&mut side, 300, 1300);
            offer(&mut side, 300, 300 + window);
            take(&mut side, 0, 300, 836, false);
            side.owed_acks.iter().map(|o| o.end).max()
        };
        assert_eq!(owed(0), None);
        assert_eq!(owed(100), Some(400));
        assert_eq!(owed(1000), Some(836), "control: the window stays open");
    }

    #[test]
    fn the_first_ack_tells_which_syn_ack_was_taken() {
        // 607153 (smol>linux): the SYN,ACK 500 comes and is not taken; the
        // SYN goes again and gets the SYN,ACK 90000, which is acknowledged.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let rules = |ack: u32| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            for (at, seq) in [(10, 500), (1_000_010, 90_000)] {
                let syn_ack = Tcp {
                    sport: syn.dport,
                    dport: syn.sport,
                    seq,
                    ack: syn.seq + 1,
                    flags: flag::SYN | flag::ACK,
                    ..syn.clone()
                };
                monitor.sent_tcp(at, Direction::In, &back, &syn_ack);
                monitor.delivered(at, &back, &syn_ack);
                monitor.sent_tcp(1_000_000, Direction::Out, &ip, &syn);
            }
            let first = Tcp {
                seq: syn.seq + 1,
                ack,
                flags: flag::ACK,
                ..syn.clone()
            };
            monitor.sent_tcp(1_000_010, Direction::Out, &ip, &first);
            monitor.violations.iter().any(|v| v.rule == "ack-unsent")
        };
        assert!(!rules(90_001));
        assert!(!rules(501), "the first one");
        assert!(rules(90_002), "control: an octet never sent");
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

    /// DST seed 1419000015752 (ours>ours): a resend at RCV.NXT with a newer
    /// `TSval` and an old ACK (below the receiver's SND.UNA, inside
    /// MAX.SND.WND) is taken and acknowledged at once; the earlier segment
    /// past it, reordered right behind it, then fails PAWS (RFC 7323 5.3),
    /// and one ACK answers both. Its next copy, a second later, is taken at
    /// once.
    #[test]
    fn a_segment_paws_dropped_behind_a_resend_with_an_old_ack_is_not_held() {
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
        let run = |stale_tsval: u32| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.sent_tcp(50, Direction::In, &back, &peer_sa);
            monitor.delivered(100, &back, &peer_sa);
            // The receiver sends 50 octets, and the sender acknowledges them.
            let a1 = with_ts(&syn, 101, 501, flag::ACK, 50, (1001, 5000));
            monitor.sent_tcp(200, Direction::Out, &ip, &a1);
            monitor.delivered(300, &ip, &a1);
            let p1 = with_ts(&peer_base, 501, 151, flag::ACK, 0, (5010, 1001));
            monitor.sent_tcp(400, Direction::In, &back, &p1);
            monitor.delivered(500, &back, &p1);
            // 601+100 goes first; 501+100 is resent after it with a newer
            // TSval and an old ACK, and arrives first.
            let late = with_ts(&peer_base, 601, 151, flag::ACK, 100, (stale_tsval, 1001));
            let resent = with_ts(&peer_base, 501, 101, flag::ACK, 100, (5120, 1001));
            monitor.sent_tcp(1_000, Direction::In, &back, &late);
            monitor.sent_tcp(1_100, Direction::In, &back, &resent);
            monitor.delivered(5_000, &back, &resent);
            monitor.delivered(6_000, &back, &late);
            let a2 = with_ts(&syn, 151, 601, flag::ACK, 0, (1010, 5120));
            monitor.sent_tcp(8_000, Direction::Out, &ip, &a2);
            let again = with_ts(&peer_base, 601, 151, flag::ACK, 100, (6200, 1011));
            monitor.sent_tcp(1_000_000, Direction::In, &back, &again);
            monitor.delivered(1_004_000, &back, &again);
            let a4 = with_ts(&syn, 151, 701, flag::ACK, 0, (2010, 6200));
            monitor.sent_tcp(1_004_000, Direction::Out, &ip, &a4);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-delay")
                .map(|v| v.detail.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(run(5100), Vec::<String>::new(), "PAWS dropped it");
        assert_eq!(run(5120).len(), 1, "control: a TSval PAWS lets in");
    }

    #[test]
    fn a_window_on_a_segment_paws_may_drop_is_heard() {
        // DST 1448000021549 (chaos lab, ours): at a zero receive window the
        // peer's text from before RCV.NXT to past it (TSval 343093) came
        // first, its older ACK-only segment (TSval 343092, a wider edge)
        // after. The text is not acceptable at RCV.WND = 0, so its TSval
        // need not be TS.Recent: the receiver may take the older segment,
        // its ACK and its window.
        let seg =
            |base: &Tcp, seq: u32, ack_no: u32, window: u16, len: usize, ts: (u32, u32)| Tcp {
                seq,
                ack: ack_no,
                flags: flag::ACK,
                window,
                payload: vec![7; len],
                options: wire::TcpOptions {
                    timestamps: Some(ts),
                    ..wire::TcpOptions::default()
                },
                ..base.clone()
            };
        let (mut syn, ip) = syn_packet();
        syn.seq = 100;
        // The receiver never offers past what it has taken.
        syn.window = 10;
        syn.options.timestamps = Some((1000, 0));
        let peer_base = Tcp {
            sport: syn.dport,
            dport: syn.sport,
            ..syn.clone()
        };
        let mut peer_sa = seg(&peer_base, 500, 101, 40, 0, (5000, 1000));
        peer_sa.flags = flag::SYN | flag::ACK;
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            transport: Transport::Tcp(peer_sa.clone()),
            ..ip
        };
        let run = |len: usize| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::Out, &ip, &syn);
            monitor.sent_tcp(50, Direction::In, &back, &peer_sa);
            monitor.delivered(100, &back, &peer_sa);
            let a1 = seg(&syn, 101, 501, 10, 40, (1001, 5000));
            monitor.sent_tcp(200, Direction::Out, &ip, &a1);
            monitor.delivered(300, &ip, &a1);
            let p0 = seg(&peer_base, 501, 101, 40, 10, (5010, 1001));
            monitor.sent_tcp(400, Direction::In, &back, &p0);
            monitor.delivered(500, &back, &p0);
            // The sender's receive window is shut.
            let shut = seg(&syn, 141, 511, 0, 0, (1002, 5010));
            monitor.sent_tcp(600, Direction::Out, &ip, &shut);
            monitor.delivered(700, &ip, &shut);
            let old = seg(&peer_base, 511, 121, 40, 0, (5100, 1002));
            let text = seg(&peer_base, 501, 131, 5, 11, (5101, 1002));
            monitor.sent_tcp(1_000, Direction::In, &back, &old);
            monitor.sent_tcp(1_100, Direction::In, &back, &text);
            monitor.delivered(5_000, &back, &text);
            monitor.delivered(6_000, &back, &old);
            let data = seg(&syn, 141, 511, 0, len, (1003, 5010));
            monitor.sent_tcp(7_000, Direction::Out, &ip, &data);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "window")
                .map(|v| v.detail.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            run(20),
            Vec::<String>::new(),
            "within the edge 161 the old ACK gave"
        );
        assert_eq!(run(30).len(), 1, "control: past every edge offered");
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

    /// DST 1438000000050 (ours>lab): text the monitor counted in order
    /// while the receiver's ACK stood below it with a hole is early, and
    /// the receiver may drop it (RFC 9293 3.10.7.4 "SHOULD be held").
    #[test]
    #[allow(clippy::too_many_lines, reason = "one exchange, segment by segment")]
    fn text_past_a_shown_hole_is_early() {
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
        let mut monitor = Monitor::default();
        let sa = seg(&peer_base, 500, 101, flag::SYN | flag::ACK, 0, vec![]);
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.delivered(10, &ip, &syn);
        monitor.sent_tcp(20, Direction::In, &back, &sa);
        monitor.delivered(30, &back, &sa);
        let ack = |at: i64, monitor: &mut Monitor, to: u32, sack: Vec<(u32, u32)>| {
            monitor.sent_tcp(
                at,
                Direction::Out,
                &ip,
                &seg(&syn, 101, to, flag::ACK, 0, sack),
            );
        };
        ack(40, &mut monitor, 501, vec![]);
        let text = |from: u32| seg(&peer_base, from, 101, flag::ACK, 100, vec![]);
        // 601..701 comes early, then 501..601: the monitor counts to 701.
        monitor.delivered(100, &back, &text(601));
        monitor.delivered(110, &back, &text(501));
        // The receiver dropped 601..701: its ACK stops at 601.
        ack(120, &mut monitor, 601, vec![]);
        // 701..801 lines up with what the monitor counted, but comes past
        // RCV.NXT; the receiver drops it too.
        monitor.delivered(130, &back, &text(701));
        ack(135, &mut monitor, 601, vec![]);
        monitor.delivered(140, &back, &text(601));
        ack(150, &mut monitor, 701, vec![]);
        // 801..901 is held out of order and shown.
        monitor.delivered(160, &back, &text(801));
        ack(170, &mut monitor, 701, vec![(801, 901)]);
        // 701..801 comes again after the peer's timer, and all is taken.
        monitor.delivered(2_000_000, &back, &text(701));
        ack(2_000_010, &mut monitor, 901, vec![]);
        let late: Vec<_> = monitor
            .violations
            .iter()
            .filter(|v| v.rule == "ack-delay")
            .map(|v| &v.detail)
            .collect();
        assert!(late.is_empty(), "{late:?}");
    }

    /// DST 1438000000281 (ours>lab): text past the hole a receiver's ACK
    /// showed is out of order to it, though the monitor counted the text
    /// before it; it is owed no ACK of its own (RFC 9293 3.4: an ACK is
    /// RCV.NXT).
    #[test]
    #[allow(clippy::too_many_lines, reason = "one exchange, segment by segment")]
    fn text_past_a_shown_hole_is_owed_no_in_order_ack() {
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
        let mut monitor = Monitor::default();
        let sa = seg(&peer_base, 500, 101, flag::SYN | flag::ACK, 0, vec![]);
        monitor.sent_tcp(0, Direction::Out, &ip, &syn);
        monitor.delivered(10, &ip, &syn);
        monitor.sent_tcp(20, Direction::In, &back, &sa);
        monitor.delivered(30, &back, &sa);
        let ack = |at: i64, monitor: &mut Monitor, to: u32, sack: Vec<(u32, u32)>| {
            monitor.sent_tcp(
                at,
                Direction::Out,
                &ip,
                &seg(&syn, 101, to, flag::ACK, 0, sack),
            );
        };
        ack(40, &mut monitor, 501, vec![]);
        let text = |from: u32| seg(&peer_base, from, 101, flag::ACK, 100, vec![]);
        // 601..701 comes early and is dropped; then 501..601, 701..801
        // and 801..901 at once: the monitor counts to 901. The receiver
        // dropped 701..801 too and holds 801..901.
        monitor.delivered(100, &back, &text(601));
        monitor.delivered(110, &back, &text(501));
        monitor.delivered(111, &back, &text(701));
        monitor.delivered(113, &back, &text(801));
        ack(114, &mut monitor, 601, vec![(801, 901)]);
        monitor.delivered(140, &back, &text(601));
        ack(150, &mut monitor, 701, vec![(801, 901)]);
        // 901..1001 lines up with what the monitor counted, past the hole
        // at 701 the last ACK showed: the receiver holds it out of order.
        monitor.delivered(160, &back, &text(901));
        ack(170, &mut monitor, 701, vec![(801, 1001)]);
        // 701..801 comes again after the peer's timer, and all is taken.
        monitor.delivered(2_000_000, &back, &text(701));
        ack(2_000_010, &mut monitor, 1001, vec![]);
        let late: Vec<_> = monitor
            .violations
            .iter()
            .filter(|v| v.rule == "ack-delay")
            .map(|v| &v.detail)
            .collect();
        assert!(late.is_empty(), "{late:?}");
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "one exchange, segment by segment")]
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
        let run = |with_sack_hole: bool, next: bool| {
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
            // and promptly reports the hole with SACK 701..801. What came
            // next in order by the wire's count is past the hole
            // (903000020890).
            if next {
                let last = seg(&peer_base, 801, 101, flag::ACK, 100, vec![]);
                monitor.delivered(210, &back, &last);
            }
            let sack = if with_sack_hole {
                vec![(701, 801)]
            } else {
                vec![]
            };
            let a1 = seg(&syn, 101, 601, flag::ACK, 0, sack);
            monitor.sent_tcp(250, Direction::Out, &ip, &a1);
            // Peer later retransmits 601..701 after RTO and receiver ACKs 801.
            monitor.delivered(2_000_000, &back, &ooo1);
            let a2 = seg(&syn, 101, 901, flag::ACK, 0, vec![]);
            monitor.sent_tcp(2_000_050, Direction::Out, &ip, &a2);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-delay")
                .count()
        };
        for next in [false, true] {
            assert_eq!(
                run(true, next),
                0,
                "prompt SACK hole shows OOO segment was dropped"
            );
        }
        // Without SACK the prompt ACK 601 still stops where the early
        // segment began: RCV.NXT, so it was not held (RFC 9293 3.4,
        // 3.10.7.4 "SHOULD be held").
        assert_eq!(run(false, false), 0);
    }

    #[test]
    fn text_with_another_incarnations_ack_is_owed_nothing() {
        let (mut syn, ip) = syn_packet();
        syn.seq = 100;
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        // A side in SYN-RECEIVED with ISS 5000, its peer's text with `ack`.
        let late = |ack: u32| {
            let mut monitor = Monitor::default();
            let reply = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 5_000,
                ack: 101,
                flags: flag::SYN | flag::ACK,
                ..syn.clone()
            };
            let text = Tcp {
                seq: 101,
                ack,
                flags: flag::ACK,
                payload: vec![7; 100],
                ..syn.clone()
            };
            let answer = Tcp {
                seq: 5_001,
                ack: 201,
                flags: flag::ACK,
                ..reply.clone()
            };
            monitor.sent_tcp(0, Direction::In, &ip, &syn);
            monitor.delivered(10, &ip, &syn);
            monitor.sent_tcp(20, Direction::Out, &back, &reply);
            monitor.delivered(30, &ip, &text);
            monitor.sent_tcp(2_000_000, Direction::Out, &back, &answer);
            monitor
                .violations
                .iter()
                .filter(|v| v.rule == "ack-delay")
                .count()
        };
        assert_eq!(late(901), 0);
        assert_eq!(late(5_001), 1, "control: the ACK of its SYN");
    }

    #[test]
    fn an_ack_on_text_at_a_closed_window_makes_no_later_window_old() {
        // Stream lab 1411000024865: "If the RCV.WND is zero, no segments will
        // be acceptable, but special allowance should be made to accept valid
        // ACKs" (RFC 9293 3.10.7.4): a SHOULD, and Linux drops text past a
        // closed window with its ACK while its receive queue holds anything
        // (tcp_sequence, TCP_INVALID_END_SEQUENCE). The window of an ACK after
        // it, with a lower ACK number, may then be the newest.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let past = |own_right_edge: u32| {
            let mut monitor = Monitor::default();
            monitor.sides.insert(
                sender,
                Side {
                    syn: Some(wire::TcpOptions::default()),
                    isn: Some(899),
                    heard_end: Some(301),
                    last_ack: Some(301),
                    heard_una: Some(900),
                    taken_una: Some(900),
                    snd_max: Some(1000),
                    own_right_edge: Some(own_right_edge),
                    wl: Some((301, 900, 1000)),
                    wl_arrival: Some((301, 900, 100)),
                    latest_edge: Some(1000),
                    ..Side::default()
                },
            );
            let told = |seq, ack, window, len: usize| Tcp {
                seq,
                ack,
                flags: flag::ACK,
                window,
                payload: vec![0; len],
                ..syn.clone()
            };
            monitor.delivered(5, &ip, &told(290, 1000, 50, 12));
            monitor.delivered(6, &ip, &told(302, 950, 400, 0));
            let data = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 1000,
                ack: 301,
                flags: flag::ACK,
                window: 0,
                payload: vec![0; 300],
                ..syn.clone()
            };
            monitor.sent_tcp(7, Direction::Out, &back, &data);
            let now = |v: &&Violation| v.rule == "window-now";
            monitor.violations.iter().filter(now).count()
        };
        assert_eq!(past(301), 0);
        assert_eq!(
            past(1301),
            1,
            "control: with room its text and ACK are taken"
        );
    }

    #[test]
    fn the_syn_acks_own_ack_is_the_last_ack_sent() {
        // Stream lab 1411000001772: the first text after the handshake, at
        // Last.ACK.sent, sets TS.Recent (RFC 7323 4.3) though only the SYN,ACK
        // has gone; text after it with an older TSval is dropped (5.3) and
        // starts no clock.
        let (mut syn, ip) = syn_packet();
        syn.options.timestamps = Some((42, 0));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let late = |second: u32| {
            let ours = |flags: u8, seq: u32, ack: u32, ts: (u32, u32)| Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq,
                ack,
                flags,
                options: wire::TcpOptions {
                    timestamps: Some(ts),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            let text = |seq: u32, val: u32| Tcp {
                seq,
                ack: 901,
                flags: flag::ACK,
                payload: vec![0; 10],
                options: wire::TcpOptions {
                    timestamps: Some((val, 7)),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::In, &ip, &syn);
            monitor.delivered(1, &ip, &syn);
            let syn_ack = ours(flag::SYN | flag::ACK, 900, 301, (7, 42));
            monitor.sent_tcp(2, Direction::Out, &back, &syn_ack);
            monitor.delivered(10, &ip, &text(301, 142));
            monitor.delivered(20, &ip, &text(311, second));
            monitor.sent_tcp(
                20,
                Direction::Out,
                &back,
                &ours(flag::ACK, 901, 311, (8, 142)),
            );
            monitor.delivered(600_000, &ip, &text(311, 200));
            monitor.sent_tcp(
                600_000,
                Direction::Out,
                &back,
                &ours(flag::ACK, 901, 321, (9, 200)),
            );
            let delay = |v: &&Violation| v.rule == "ack-delay";
            monitor.violations.iter().filter(delay).count()
        };
        assert_eq!(late(139), 0);
        assert_eq!(late(142), 1, "control: text the window and PAWS let in");
    }

    #[test]
    fn a_syn_ack_sent_again_for_the_same_syn_keeps_what_was_heard() {
        // Stream lab 1413000003507: the peer sent its SYN four times while
        // the SYN,ACK waited in the link; the timer's SYN,ACK, after text
        // came, acknowledges the same SYN and forgets no text.
        let (syn, ip) = syn_packet();
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let beyond = |again: u32| {
            let ours = |flags: u8, seq: u32, ack: u32| Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq,
                ack,
                flags,
                ..syn.clone()
            };
            let mut monitor = Monitor::default();
            for at in 0..3 {
                monitor.sent_tcp(at, Direction::In, &ip, &syn);
                monitor.delivered(at, &ip, &syn);
            }
            monitor.sent_tcp(
                4,
                Direction::Out,
                &back,
                &ours(flag::SYN | flag::ACK, 900, 301),
            );
            let text = Tcp {
                seq: 301,
                ack: 901,
                flags: flag::ACK,
                payload: vec![0; 10],
                ..syn.clone()
            };
            monitor.delivered(5, &ip, &text);
            monitor.sent_tcp(
                6,
                Direction::Out,
                &back,
                &ours(flag::SYN | flag::ACK, 900, 301),
            );
            monitor.delivered(7, &ip, &Tcp { seq: 311, ..text });
            monitor.sent_tcp(8, Direction::Out, &back, &ours(flag::ACK, 901, again));
            let beyond = |v: &&Violation| v.rule == "ack-unsent";
            monitor.violations.iter().filter(beyond).count()
        };
        assert_eq!(beyond(321), 0);
        assert_eq!(beyond(322), 1, "control: an octet that never came");
    }

    #[test]
    fn a_syn_the_link_held_past_the_peers_does_not_unhear_it() {
        // 1413000000354: both ends open at once; our SYN waits in the link
        // for the peer's address and goes in the instant the peer's SYN
        // comes. The SYN,ACK after it shows which SYN was heard.
        let (mut syn, ip) = syn_packet();
        syn.options.timestamps = Some((42, 0));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let ours = |flags: u8, seq: u32, ack: u32, ecr: u32| Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq,
            ack,
            flags,
            options: wire::TcpOptions {
                timestamps: Some((7, ecr)),
                ..wire::TcpOptions::default()
            },
            ..syn.clone()
        };
        let rules = |echo: u32, ack: u32| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::In, &ip, &syn);
            monitor.delivered(1, &ip, &syn);
            monitor.sent_tcp(1, Direction::Out, &back, &ours(flag::SYN, 900, 0, 0));
            let syn_ack = ours(flag::SYN | flag::ACK, 900, 301, 42);
            monitor.sent_tcp(1, Direction::Out, &back, &syn_ack);
            let text = Tcp {
                seq: 301,
                ack: 901,
                flags: flag::ACK,
                payload: vec![0; 10],
                options: wire::TcpOptions {
                    timestamps: Some((43, 7)),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            monitor.delivered(2, &ip, &text);
            monitor.sent_tcp(3, Direction::Out, &back, &ours(flag::ACK, 901, ack, echo));
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .collect::<Vec<_>>()
        };
        assert_eq!(rules(43, 311), Vec::<&str>::new());
        assert_eq!(rules(99, 311), ["tsecr"], "control: a TSecr never sent");
        assert_eq!(
            rules(43, 312),
            ["ack-unsent"],
            "control: an octet never sent"
        );
    }

    /// Seed 300002956563 (Linux 5.15, rfc1337=1): Linux in TIME-WAIT took
    /// an in-window reset without dying, kept its `TSval` as `TS.Recent`, and
    /// echoed it in the ACK it sent for a SYN.
    #[test]
    fn a_kept_reset_s_tsval_may_be_echoed() {
        let (mut syn, ip) = syn_packet();
        syn.options.timestamps = Some((42, 0));
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let ours = |flags: u8, seq: u32, ack: u32, ecr: u32| Tcp {
            sport: syn.dport,
            dport: syn.sport,
            seq,
            ack,
            flags,
            options: wire::TcpOptions {
                timestamps: Some((7, ecr)),
                ..wire::TcpOptions::default()
            },
            ..syn.clone()
        };
        let rules = |reset_seq: u32, echo: u32| {
            let mut monitor = Monitor::default();
            monitor.sent_tcp(0, Direction::In, &ip, &syn);
            monitor.delivered(1, &ip, &syn);
            let syn_ack = ours(flag::SYN | flag::ACK, 900, 301, 42);
            monitor.sent_tcp(1, Direction::Out, &back, &syn_ack);
            let text = Tcp {
                seq: 301,
                ack: 901,
                flags: flag::ACK,
                payload: vec![0; 10],
                options: wire::TcpOptions {
                    timestamps: Some((43, 7)),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            monitor.delivered(2, &ip, &text);
            monitor.sent_tcp(3, Direction::Out, &back, &ours(flag::ACK, 901, 311, 43));
            let reset = Tcp {
                seq: reset_seq,
                ack: 901,
                flags: flag::RST | flag::ACK,
                payload: Vec::new(),
                options: wire::TcpOptions {
                    timestamps: Some((50, 7)),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            monitor.sent_tcp(4, Direction::In, &ip, &reset);
            monitor.delivered(4, &ip, &reset);
            monitor.sent_tcp(5, Direction::Out, &back, &ours(flag::ACK, 901, 311, echo));
            monitor
                .violations
                .iter()
                .map(|v| v.rule)
                .filter(|r| *r == "tsecr")
                .collect::<Vec<_>>()
        };
        assert_eq!(rules(311, 50), Vec::<&str>::new(), "seed 300002956563");
        assert_eq!(rules(311, 51), ["tsecr"], "control: a TSecr never sent");
        assert_eq!(
            rules(100_311, 50),
            ["tsecr"],
            "control: a reset out of the window"
        );
    }

    #[test]
    fn a_bare_fin_paws_may_drop_may_be_acknowledged() {
        // Stream lab 1411000018722: a FIN without text that came late in a
        // reordered burst, with a TSval older than some and not older than
        // TS.Recent: the receiver may have taken it.
        let (syn, ip) = syn_packet();
        let sender = reverse(&key_of(&ip, &syn));
        let agreed = wire::TcpOptions {
            timestamps: Some((1, 0)),
            ..wire::TcpOptions::default()
        };
        let back = wire::Ip {
            src: ip.dst,
            dst: ip.src,
            ..ip.clone()
        };
        let unsent = |flags: u8| {
            let mut monitor = Monitor::default();
            let side = |heard: Option<u32>| Side {
                syn: Some(agreed.clone()),
                isn: Some(899),
                heard_end: heard,
                last_ack: heard,
                heard_una: Some(900),
                snd_max: Some(900),
                window_timestamp: Some((40, 1)),
                ..Side::default()
            };
            monitor.sides.insert(reverse(&sender), side(None));
            monitor.sides.insert(sender, side(Some(301)));
            let last = Tcp {
                seq: 301,
                ack: 900,
                flags,
                options: wire::TcpOptions {
                    timestamps: Some((39, 1)),
                    ..wire::TcpOptions::default()
                },
                ..syn.clone()
            };
            monitor.delivered(5, &ip, &last);
            let ack = Tcp {
                sport: syn.dport,
                dport: syn.sport,
                seq: 900,
                ack: 302,
                flags: flag::ACK,
                ..last.clone()
            };
            monitor.sent_tcp(6, Direction::Out, &back, &ack);
            let beyond = |v: &&Violation| v.rule == "ack-unsent";
            monitor.violations.iter().filter(beyond).count()
        };
        assert_eq!(unsent(flag::ACK | flag::FIN), 0);
        assert_eq!(unsent(flag::ACK), 1, "control: nothing came but an ACK");
    }
}
