//! The seeded scenario generator.
//!
//! One seed fixes the whole run (the connections and what each application
//! does when, the link's
//! impairments, the segments and ICMP errors the network injects, and the
//! UDP datagrams), drawn with weighted choices. Not coverage-guided.

use std::fmt;

use super::frames::Checksum;
use crate::app::Mode;
use crate::link::Direction;
use crate::stack::{AckDelay, Congestion, TcpOptions, TcpSetting, TcpState};

/// `SplitMix64`: the generator's (and the link's) draws.
#[derive(Debug, Clone)]
pub struct Rng(u64);

impl Rng {
    /// A generator from `seed`.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self(seed ^ 0x6a09_e667_f3bc_c909)
    }

    /// The next 64 random bits.
    pub const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number in `lo..=hi`.
    pub const fn range(&mut self, lo: u64, hi: u64) -> u64 {
        if hi <= lo {
            lo
        } else {
            lo + self.next() % (hi - lo + 1)
        }
    }

    /// True with chance `percent` in 100.
    pub const fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }

    /// A number in `lo..=hi`, spread evenly over its orders of magnitude.
    pub fn log(&mut self, lo: u64, hi: u64) -> u64 {
        let (l, h) = ((lo.max(1) as f64).ln(), (hi.max(1) as f64).ln());
        let x = l + (h - l) * (self.next() % 1_000_000) as f64 / 1_000_000.0;
        (x.exp() as u64).clamp(lo, hi)
    }

    /// An index drawn by `weights`.
    pub fn weighted(&mut self, weights: &[u64]) -> usize {
        let total: u64 = weights.iter().sum();
        let mut pick = self.next() % total.max(1);
        for (i, w) in weights.iter().enumerate() {
            if pick < *w {
                return i;
            }
            pick -= w;
        }
        weights.len() - 1
    }

    /// One of `items`.
    pub const fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[(self.next() % items.len() as u64) as usize]
    }
}

/// How a connection opens.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Open {
    /// The stack under test connects; the peer listens.
    SubjectConnects,
    /// The stack under test listens; the peer connects.
    SubjectListens,
    /// Both connect to each other (RFC 9293 3.5, figure 7).
    Simultaneous,
    /// The stack under test connects to a port nobody listens on.
    ClosedPort,
}

/// When an application action runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum When {
    /// At this scenario time (µs).
    At(i64),
    /// This long (µs) after the stack under test's socket first enters the
    /// state.
    OnState(TcpState, i64),
}

/// What the stack under test's application does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Act {
    /// Writes this many more octets of its stream (as the buffer takes them).
    Send(u64),
    /// Stops reading for this many ms (the receive window closes).
    PauseRead(u64),
    /// Reads at most this many octets each time it runs.
    ReadChunk(usize),
    /// CLOSE (RFC 9293 3.10.4).
    Close,
    /// ABORT (RFC 9293 3.10.5).
    Abort,
    /// Changes a setting of its socket.
    Set(TcpSetting),
}

/// An action and when it runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Action {
    /// When.
    pub when: When,
    /// What.
    pub act: Act,
}

/// The peer's application on one connection (what the Linux guest's
/// `tcp listen` / `tcp connect` modes do, and [`crate::app::App`] in-process).
#[derive(Debug, Clone, Copy)]
pub struct PeerApp {
    /// Its mode.
    pub mode: Mode,
    /// Its socket.
    pub tcp: TcpOptions,
    /// Linux: the MSS it announces.
    pub mss: Option<u16>,
    /// Ends with a reset.
    pub close_rst: bool,
}

/// Which options a middlebox removes from SYNs (written over with NOPs).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Strip {
    /// RFC 7323 timestamps.
    pub timestamps: bool,
    /// RFC 7323 window scale.
    pub wscale: bool,
    /// RFC 2018 SACK-permitted.
    pub sack: bool,
}

/// One TCP connection.
#[derive(Debug, Clone)]
pub struct Conn {
    /// IPv6 or IPv4.
    pub v6: bool,
    /// How it opens.
    pub open: Open,
    /// The stack under test's port.
    pub subject_port: u16,
    /// The peer's port.
    pub peer_port: u16,
    /// When the stack under test opens (µs).
    pub open_at: i64,
    /// When the peer connects (µs; it listens from the start).
    pub peer_at: i64,
    /// The stack under test's socket.
    pub tcp: TcpOptions,
    /// The peer.
    pub peer: PeerApp,
    /// The stream seed.
    pub seed: u64,
    /// The stack under test's actions.
    pub actions: Vec<Action>,
    /// Options a middlebox strips from the SYN (without ACK) going this way.
    pub strip: Option<(Direction, Strip)>,
    /// Round 11: what a middlebox or the network does to the connection
    /// that no stack's API asks for.
    pub extra: Extra,
}

/// Where the urgent pointer of a marked segment points (RFC 9293 3.8.5,
/// RFC 6093 3: to the octet following the urgent data, as an offset from
/// the segment's sequence number).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UrgentPointer {
    /// Past the segment's last octet: the urgent data ends there.
    End,
    /// Inside the segment, this far in (taken modulo its length, at least 1).
    Inside(u16),
    /// Past the segment by this many octets: the urgent data goes on in
    /// later segments.
    Beyond(u16),
}

/// Urgent data on the segments one side sends: a middlebox sets URG and the
/// urgent pointer on every `every`-th new data segment (as a sender using
/// the urgent mechanism would).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Urgent {
    /// Every this many new data segments, from the first.
    pub every: u8,
    /// Where the pointer points.
    pub pointer: UrgentPointer,
}

/// A SYN on the connection's 4-tuple to the side in TIME-WAIT
/// (RFC 9293 3.10.7.4; RFC 1122 4.2.2.13; RFC 6191), sent by the network
/// as if from the other side reopening the connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TimeWaitSyn {
    /// Toward the side in TIME-WAIT: `In` the stack under test (it closes
    /// first), `Out` the peer (it closes first).
    pub toward: Direction,
    /// Its sequence number above the other side's last (`true`) or below.
    pub higher: bool,
    /// How far above or below.
    pub delta: u32,
    /// With a `TSopt` whose `TSval` is newer than the other side's last.
    pub timestamps: bool,
    /// How long after TIME-WAIT is entered (µs).
    pub after_us: i64,
}

/// One sender's sequence and timestamp spaces, moved to wrap past 2^32.
///
/// A middlebox next to the sender moves them (RFC 9293 3.4, RFC 7323 5.2);
/// the sender itself never sees the move.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Wrap {
    /// The ISN on the wire this many octets below 2^32.
    pub seq_before: Option<u32>,
    /// The first `TSval` on the wire this many ticks below 2^32.
    pub ts_before: Option<u32>,
}

/// The receiver of the data going `toward` reneges (RFC 2018 8).
///
/// The network drops two
/// new data segments in a row (the `nth` and the next), and the receiver's
/// SACK blocks that start where the second ends are widened over it until
/// its cumulative ACK reaches the second, which it never had.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Renege {
    /// The data's direction.
    pub toward: Direction,
    /// Which new data segment is dropped first (1 is the first).
    pub nth: u8,
}

/// SYNs the network sends to the stack under test's listener from other
/// ports of the peer's address, before the peer's own: more SYNs than the
/// backlog (one socket listens, so the backlog is one).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SynFlood {
    /// How many.
    pub count: u8,
    /// How long before the peer connects the first is sent (µs); the rest
    /// follow evenly over that time.
    pub lead_us: i64,
}

/// What round 11 adds to a connection (none by default).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Extra {
    /// The MSS option of each SYN going this way rewritten to this value
    /// (1 to 60).
    pub mss: Option<(Direction, u16)>,
    /// Urgent data on the segments each side sends (`[Out, In]`).
    pub urgent: [Option<Urgent>; 2],
    /// A SYN to the side in TIME-WAIT.
    pub time_wait_syn: Option<TimeWaitSyn>,
    /// Each sender's spaces moved to wrap (`[Out, In]`).
    pub wrap: [Option<Wrap>; 2],
    /// A SACK renege.
    pub renege: Option<Renege>,
    /// SYNs to the listener from other ports.
    pub syn_flood: Option<SynFlood>,
    /// Round 12: how the network carries the segments it delivers to the
    /// stack under test on this connection.
    pub carry: Option<Carried>,
    /// Round 13: the window field of a run of the peer's ACKs cut down.
    pub shrink: Option<Shrink>,
    /// Round 13: `TSopt` taken off the first sending of every this many
    /// segments the peer sends after its SYN (RFC 7323 3.2).
    pub ts_strip: Option<u8>,
    /// Round 13: the peer's timestamp clock steps forward.
    pub ts_jump: Option<TsJump>,
    /// Round 13: every RST the peer sends lost for this long (µs) after
    /// its first, so the stack under test is left half-open (RFC 9293
    /// 3.5.2, a peer that crashed and lost the connection).
    pub rst_hold_us: Option<i64>,
    /// Round 13: this connection's frames lost for a while, again and
    /// again (its path alone fails; the link's outages take every
    /// connection).
    pub lose: Option<Lose>,
    /// One data segment lost after the receiver's window opens
    /// ([`super::changes`]).
    pub lose_after_open: Option<LoseAfterOpen>,
    /// The peer's window held small for a while ([`super::changes`]).
    pub window_cap: Option<WindowCap>,
}

/// The `nth` new or resent data segment going `way` after the window of
/// its receiver went from zero to more, lost.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LoseAfterOpen {
    /// The data's direction.
    pub way: Direction,
    /// Which segment (1 is the first).
    pub nth: u8,
}

/// The window of the peer's segments, its SYN's too, at most this many
/// octets until `until_us` past its first.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WindowCap {
    /// The most it offers.
    pub octets: u32,
    /// How long, after the peer's first segment (µs).
    pub until_us: i64,
    /// Then at most this many octets, until this long after its first.
    pub then: Option<(u32, i64)>,
}

/// Round 13: the frames of one connection going `way` (both ways when
/// `None`) lost from `after_us` past its first frame with data, for
/// `len_us`, then passed for `gap_us`, `count` times.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Lose {
    /// Which way.
    pub way: Option<Direction>,
    /// When the first loss starts, after the connection's first frame.
    pub after_us: i64,
    /// How long each lasts.
    pub len_us: i64,
    /// How long the frames pass between two.
    pub gap_us: i64,
    /// How many.
    pub count: u8,
}

impl Lose {
    /// Whether a frame going `d`, `since_us` after the connection's first
    /// frame, is lost.
    #[must_use]
    pub fn loses(&self, d: Direction, since_us: i64) -> bool {
        let t = since_us - self.after_us;
        let period = (self.len_us + self.gap_us).max(1);
        self.way.is_none_or(|w| w == d)
            && t >= 0
            && t / period < i64::from(self.count)
            && t % period < self.len_us
    }

    /// When the last loss ends, after the connection's first frame.
    #[must_use]
    pub fn end_us(&self) -> i64 {
        self.after_us + i64::from(self.count) * (self.len_us + self.gap_us)
    }
}

/// Round 13: what a run of the peer's ACKs offers instead of its window.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ShrinkTo {
    /// A zero window.
    Zero,
    /// The window field divided by 2^n.
    Fraction(u8),
    /// The right edge pulled back to halfway between SEG.ACK and the
    /// furthest octet the stack under test sent (RFC 9293 3.8.6: a
    /// shrunk window).
    BelowSent,
}

/// Round 13: the window field of the peer's ACKs (after its SYN), from
/// the `from`-th to the `from + count - 1`-th, cut down as `to` says, for
/// 2 s at most from the first cut.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Shrink {
    /// The first ACK cut (1 is the first after the SYN).
    pub from: u16,
    /// How many.
    pub count: u16,
    /// To what.
    pub to: ShrinkTo,
}

/// Round 13: the peer's timestamp clock stepped forward.
///
/// Its `TSval`s from `after_us` past its first segment on are `by` ticks
/// later (RFC 7323 5.3, 5.5: still newer than every earlier one when `by`
/// < 2^31), and the `TSecr`s echoing them come back to the peer as it sent
/// them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TsJump {
    /// When, after the connection opens (µs).
    pub after_us: i64,
    /// How many ticks.
    pub by: u32,
}

/// Round 12: how the network carries a TCP segment to the stack under
/// test, as no peer's API asks for (RFC 8200 4 and 4.5, RFC 6946, RFC 791
/// 3.1 and 3.2, RFC 1122 3.2.1.8 and 3.3.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Carry {
    /// IPv6: a Hop-by-Hop Options header of 8 (n + 1) octets before TCP.
    HopByHop(u8),
    /// IPv6: a Destination Options header of 8 (n + 1) octets with an
    /// unknown option whose action is "skip" (RFC 8200 4.2, type 0x1e).
    DestOpts(u8),
    /// IPv6: an atomic fragment (a Fragment header, offset 0, M clear).
    Atomic,
    /// IPv6: Hop-by-Hop, then fragments of this many octets of a
    /// Destination Options header and the segment.
    Chain(u16),
    /// IPv4 or IPv6: fragments of this many octets, in reverse order when
    /// `true`.
    Fragments(u16, bool),
    /// IPv4: 4 n octets of options, NOPs and an EOL (`false`) or a Record
    /// Route option (`true`).
    V4Options(u8, bool),
    /// Round 13: fragments of this many octets and one more of 16 octets
    /// across the boundary before the last, sent before the last (so the
    /// datagram is not whole without it): the same octets (`true`) or
    /// others (IPv6 only). RFC 5722 4: an IPv6 datagram with overlapping
    /// fragments MUST be silently discarded.
    Overlap(u16, bool),
    /// Round 14: a Router Alert option (IPv4 option 148, RFC 2113; IPv6
    /// Hop-by-Hop option 5, RFC 2711), value 0: a host ignores it.
    RouterAlert,
}

/// Round 12: which segments to the stack under test are carried, and how.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Carried {
    /// How.
    pub carry: Carry,
    /// Every this many TCP segments from the peer, from the first.
    pub every: u8,
}

impl Extra {
    /// Whether nothing is added.
    #[must_use]
    pub fn is_none(&self) -> bool {
        *self == Self::default()
    }
}

/// The source port of the `k`-th SYN of connection `i`'s [`SynFlood`].
#[must_use]
pub const fn flood_port(i: usize, k: usize) -> u16 {
    60_000 + (i as u16) * 8 + k as u16
}

/// A segment the network injects into a connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Forge {
    /// RST at the receiver's `RCV.NXT` as the wire shows it.
    RstExact,
    /// RST this far inside the receive window.
    RstInWindow(u32),
    /// RST 2^30 octets below `RCV.NXT` (outside any window).
    RstBelow,
    /// RST `0x6000_0000` above `RCV.NXT` (outside any window).
    RstAbove,
    /// SYN with an in-window sequence number (RFC 5961 4).
    Syn,
    /// An ACK of data never sent (RFC 9293 3.10.7.4 fifth check).
    AckUnsent,
    /// An ACK out of range to a side that has sent an ACK of its own, so not
    /// in the handshake: of data never sent, or 2^30 octets below the last
    /// (RFC 5961 5.2).
    AckOpen {
        /// Whether it is of data never sent.
        unsent: bool,
    },
    /// An old segment, as sent this many segments earlier, again.
    Replay(u32),
    /// Round 11: a SYN on the connection's 4-tuple to the side in
    /// TIME-WAIT, its ISN above the other side's last (`true`) or below
    /// ([`TimeWaitSyn`]).
    TimeWaitSyn(bool),
    /// Round 11: a SYN to the listener from this other port of the peer's
    /// address ([`SynFlood`]).
    FloodSyn(u16),
}

/// An ICMP error the network sends about a connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Icmp {
    /// Destination unreachable with this code (IPv4 codes, mapped for
    /// IPv6: 0 net -> 0, 1 host -> 3, 2 protocol -> param problem 1,
    /// 3 port -> 4, 5 source route -> 5, 13 admin -> 1).
    Unreachable(u8),
    /// Fragmentation needed / Packet Too Big with this MTU.
    TooBig(u16),
    /// Time exceeded in transit.
    TimeExceeded,
    /// Parameter problem.
    ParameterProblem,
    /// Source quench (IPv4 only; RFC 6633: MUST be ignored).
    SourceQuench,
}

/// A network event.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Net {
    /// Every frame either way (or one way) lost for this long (µs).
    Outage(Option<Direction>, i64),
    /// The path MTU becomes this (oversized packets: DF set, dropped with
    /// a Packet Too Big; DF clear, fragmented).
    Mtu(u16),
    /// An ICMP error about connection `conn`, toward the sender `dir`
    /// names (`Out`: toward the stack under test, about what it sent).
    Icmp(usize, Direction, Icmp),
    /// A forged segment into connection `conn`, toward the stack under
    /// test (`In`) or toward the peer (`Out`).
    Forge(usize, Direction, Forge),
}

/// A timed network event.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Event {
    /// When (µs).
    pub at: i64,
    /// What.
    pub net: Net,
}

/// The link's random impairments, while the chaos lasts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Chaos {
    /// One-way delay (µs).
    pub delay_us: i64,
    /// Extra delay per frame, drawn in `0..=jitter_us` (it reorders).
    pub jitter_us: i64,
    /// Loss, per million frames.
    pub loss_ppm: u32,
    /// Duplication, per million.
    pub dup_ppm: u32,
    /// Holding back by `hold_us`, per million.
    pub hold_ppm: u32,
    /// How long a held frame waits.
    pub hold_us: i64,
    /// When the chaos ends (µs); the link is clean after it.
    pub until: i64,
}

/// How an inbound datagram is cut into fragments and delivered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fragments {
    /// Octets per fragment (a multiple of 8).
    pub size: usize,
    /// The order: 0 in order, 1 reversed, else shuffled by this seed.
    pub order: u64,
    /// This fragment sent twice.
    pub duplicate: Option<usize>,
    /// This fragment never sent.
    pub missing: Option<usize>,
    /// An extra fragment overlapping this one by half, with the same
    /// octets (`true`) or other octets.
    pub overlap: Option<(usize, bool)>,
    /// This fragment sent this long (µs) after the others.
    pub late: Option<(usize, i64)>,
    /// A non-last fragment whose length is not a multiple of 8.
    pub odd_middle: bool,
}

/// Round 14: where an inbound datagram is addressed (RFC 1122 3.2.1.3,
/// 3.2.2, 3.3.6; RFC 8200 4; RFC 4443 2.4(e)).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum To {
    /// The stack under test's own unicast address, to its link address.
    #[default]
    Own,
    /// Another unicast address on the subnet, to the stack under test's
    /// link address (a host MUST silently discard it).
    Other,
    /// IPv4 limited broadcast `255.255.255.255`, or IPv6 all-nodes
    /// `ff02::1`, to the link broadcast (multicast) address.
    Broadcast,
    /// A multicast group nobody joined (`239.1.2.3`, `ff1e::1:2`).
    Multicast,
    /// The own unicast address, to the link broadcast address (RFC 1122
    /// 3.3.6: SHOULD be silently discarded).
    LinkBroadcast,
}

/// A UDP item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Udp {
    /// A datagram the network delivers to the stack under test.
    Inbound {
        /// IPv6 or IPv4.
        v6: bool,
        /// Round 14: where it is addressed.
        to: To,
        /// Payload octets.
        size: usize,
        /// Whether a socket is bound to its port.
        open: bool,
        /// Its checksum.
        checksum: Checksum,
        /// Its fragments, if fragmented.
        fragments: Option<Fragments>,
    },
    /// A datagram the stack under test sends to the peer.
    Outbound {
        /// IPv6 or IPv4.
        v6: bool,
        /// Payload octets.
        size: usize,
        /// Whether the peer has a socket on the port.
        open: bool,
    },
}

/// A timed UDP item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UdpItem {
    /// When (µs).
    pub at: i64,
    /// What.
    pub udp: Udp,
}

/// One whole run, fixed by its seed.
#[derive(Debug, Clone)]
pub struct Scenario {
    /// The seed.
    pub seed: u64,
    /// Drawn to run against Linux too: what the guest can do, in a few
    /// seconds of real time.
    pub linux: bool,
    /// The link.
    pub chaos: Chaos,
    /// Network events.
    pub events: Vec<Event>,
    /// TCP connections.
    pub conns: Vec<Conn>,
    /// UDP datagrams.
    pub udp: Vec<UdpItem>,
    /// When the applications stop their scripts and close (µs).
    pub finish_at: i64,
    /// When the run is given up (µs).
    pub limit: i64,
    /// Both hosts' device MTU and the link's starting MTU (IP octets).
    pub mtu: u16,
    /// Round 14: the network answers the stack under test's duplicate
    /// address detection with a Neighbor Advertisement for the address
    /// (RFC 4862 5.4.5: the address is a duplicate).
    pub dad_conflict: bool,
    /// Echo Requests.
    pub pings: Vec<super::pings::Ping>,
    /// Packets aimed at a connection that are not part of it.
    pub strays: Vec<super::strays::Stray>,
    /// A closed window on a host of its own.
    pub shut_window: Option<super::shut_window::ShutWindow>,
    /// A route that goes while datagrams wait, on a host of its own.
    pub withdrawn_route: Option<super::withdrawn_route::WithdrawnRoute>,
}

const STATES: [TcpState; 10] = [
    TcpState::Listen,
    TcpState::SynSent,
    TcpState::SynReceived,
    TcpState::Established,
    TcpState::FinWait1,
    TcpState::FinWait2,
    TcpState::CloseWait,
    TcpState::Closing,
    TcpState::LastAck,
    TcpState::TimeWait,
];

fn setting(r: &mut Rng, linux: bool) -> TcpSetting {
    let ms = |r: &mut Rng, lo, hi| Some(r.log(lo, hi));
    match r.weighted(&[3, 2, 2, 2, 2, 2, 2]) {
        0 => TcpSetting::Nagle(r.chance(50)),
        1 => TcpSetting::KeepAlive(if r.chance(30) {
            None
        } else {
            ms(r, 50, if linux { 2000 } else { 20_000 })
        }),
        2 => TcpSetting::Timeout(if r.chance(30) {
            None
        } else {
            ms(r, 200, 60_000)
        }),
        3 => TcpSetting::AckDelay(match r.weighted(&[1, 1, 1]) {
            0 => AckDelay::Default,
            1 => AckDelay::Off,
            _ => AckDelay::Ms(r.range(1, 500)),
        }),
        4 => TcpSetting::HopLimit(if r.chance(30) {
            None
        } else {
            Some(r.range(1, 255) as u8)
        }),
        5 => TcpSetting::Congestion(if r.chance(50) {
            Congestion::Reno
        } else {
            Congestion::Cubic
        }),
        _ => TcpSetting::Timestamps(r.chance(50)),
    }
}

fn tcp_options(r: &mut Rng, linux: bool) -> TcpOptions {
    let buffer = |r: &mut Rng| r.log(256, 1 << 20) as usize;
    // Round 8: one receive buffer in seven is small (64 to 2048 octets)
    // in-process, where the window is the buffer.
    let small_rx = !linux && r.chance(15);
    TcpOptions {
        rx_bytes: if small_rx {
            r.log(64, 2048) as usize
        } else {
            buffer(r)
        },
        tx_bytes: buffer(r),
        timestamps: r.chance(50),
        nagle: r.chance(70),
        keep_alive_ms: r
            .chance(15)
            .then(|| r.log(50, if linux { 2000 } else { 20_000 })),
        timeout_ms: r.chance(10).then(|| r.log(500, 60_000)),
        ack_delay: match r.weighted(&[6, 2, 2]) {
            0 => AckDelay::Default,
            1 => AckDelay::Off,
            _ => AckDelay::Ms(r.range(1, 500)),
        },
        congestion: if r.chance(50) {
            Congestion::Reno
        } else {
            Congestion::Cubic
        },
        hop_limit: r.chance(20).then(|| r.range(1, 255) as u8),
    }
}

fn peer_mode(r: &mut Rng, linux: bool) -> Mode {
    let bytes = |r: &mut Rng| r.log(1, if linux { 200_000 } else { 2_000_000 });
    let hold = |r: &mut Rng| r.log(1, if linux { 1500 } else { 15_000 });
    match r.weighted(&[25, 15, 20, 15, 5, 5, 5, 4, 6]) {
        0 => Mode::Sink,
        1 => Mode::Echo,
        2 => Mode::Duplex(bytes(r)),
        3 => Mode::Source(bytes(r)),
        4 => Mode::Hold(hold(r)),
        5 => Mode::Shut,
        6 => Mode::Idle(hold(r)),
        7 => Mode::Rst,
        _ => Mode::Trickle(r.log(1, 20_000), r.log(1, 1500)),
    }
}

fn action(r: &mut Rng, open_at: i64, until: i64, linux: bool) -> Action {
    let when = if r.chance(55) {
        When::At(open_at + r.log(1, (until - open_at).max(2) as u64) as i64)
    } else {
        When::OnState(r.pick(&STATES), r.log(1, 20_000) as i64 - 1)
    };
    let act = match r.weighted(&[40, 8, 5, 6, 3, 28]) {
        0 => Act::Send(r.log(1, if linux { 300_000 } else { 3_000_000 })),
        1 => Act::PauseRead(r.log(1, if linux { 1000 } else { 10_000 })),
        2 => Act::ReadChunk(r.log(1, 65_536) as usize),
        3 => Act::Close,
        4 => Act::Abort,
        _ => Act::Set(setting(r, linux)),
    };
    Action { when, act }
}

pub(super) fn conn(r: &mut Rng, index: usize, base_port: u16, until: i64, linux: bool) -> Conn {
    let v6 = r.chance(45);
    let open = match r.weighted(&[45, 35, 10, 10]) {
        0 => Open::SubjectConnects,
        1 => Open::SubjectListens,
        2 => Open::Simultaneous,
        _ => Open::ClosedPort,
    };
    let open_at = if r.chance(40) {
        0
    } else {
        r.log(1, until.max(2) as u64) as i64
    };
    let peer_at = match open {
        // Listening first, mostly; sometimes the peer comes first.
        Open::SubjectListens => {
            if r.chance(10) {
                (open_at - r.log(1, 5000) as i64).max(0)
            } else {
                open_at + r.log(1, 20_000) as i64
            }
        }
        // Within a few one-way delays of each other.
        Open::Simultaneous => open_at + r.range(0, 3000) as i64,
        _ => 0,
    };
    let mut peer_tcp = tcp_options(r, linux);
    peer_tcp.keep_alive_ms = None;
    peer_tcp.timeout_ms = None;
    let n_actions = r.weighted(&[10, 20, 20, 15, 10, 10, 5, 5, 5]) as u64 * 2;
    let actions = (0..r.range(0, n_actions))
        .map(|_| action(r, open_at, until, linux))
        .collect();
    let strip = (open != Open::Simultaneous && r.chance(12)).then(|| {
        let dir = if r.chance(50) {
            Direction::Out
        } else {
            Direction::In
        };
        let mut s = Strip::default();
        while s == Strip::default() {
            s = Strip {
                timestamps: r.chance(50),
                wscale: r.chance(50),
                sack: r.chance(50),
            };
        }
        (dir, s)
    });
    Conn {
        v6,
        open,
        subject_port: base_port + 2 * index as u16,
        peer_port: base_port + 2 * index as u16 + 1,
        open_at,
        peer_at,
        tcp: tcp_options(r, linux),
        peer: PeerApp {
            mode: peer_mode(r, linux),
            tcp: peer_tcp,
            mss: (linux && r.chance(15)).then(|| r.pick(&[88, 536, 1000, 1220, 1400])),
            close_rst: r.chance(5),
        },
        seed: r.next() >> 16,
        actions,
        strip,
        extra: Extra::default(),
    }
}

pub(super) fn icmp(r: &mut Rng) -> Icmp {
    match r.weighted(&[25, 35, 10, 10, 10]) {
        0 => Icmp::Unreachable(r.pick(&[0, 1, 2, 3, 5, 13])),
        1 => Icmp::TooBig(r.pick(&[68, 296, 552, 576, 1000, 1279, 1280, 1400, 1492, 9000])),
        2 => Icmp::TimeExceeded,
        3 => Icmp::ParameterProblem,
        _ => Icmp::SourceQuench,
    }
}

fn forge(r: &mut Rng) -> Forge {
    match r.weighted(&[10, 15, 10, 10, 10, 10, 20]) {
        0 => Forge::RstExact,
        1 => Forge::RstInWindow(r.log(1, 60_000) as u32),
        2 => Forge::RstBelow,
        3 => Forge::RstAbove,
        4 => Forge::Syn,
        5 => Forge::AckUnsent,
        _ => Forge::Replay(r.range(1, 40) as u32),
    }
}

fn event(r: &mut Rng, conns: usize, until: i64) -> Event {
    let at = r.log(1, until.max(2) as u64) as i64;
    let dir = |r: &mut Rng| {
        if r.chance(60) {
            Direction::In
        } else {
            Direction::Out
        }
    };
    let net = match r.weighted(&[10, 20, 40, 30]) {
        0 => Net::Outage(
            match r.weighted(&[2, 1, 1]) {
                0 => None,
                1 => Some(Direction::Out),
                _ => Some(Direction::In),
            },
            r.log(1000, 3_000_000) as i64,
        ),
        1 => Net::Mtu(r.pick(&[552, 576, 1000, 1280, 1400, 1492, 1500])),
        2 if conns > 0 => Net::Icmp(r.range(0, conns as u64 - 1) as usize, dir(r), icmp(r)),
        _ if conns > 0 => Net::Forge(r.range(0, conns as u64 - 1) as usize, dir(r), forge(r)),
        _ => Net::Mtu(1500),
    };
    Event { at, net }
}

/// A fragment plan for a datagram of `size` payload octets, cut in two or
/// more pieces (none if it is too small to cut).
fn fragments(r: &mut Rng, size: usize) -> Option<Fragments> {
    let total = size + 8;
    let sizes: Vec<usize> = [8, 16, 64, 256, 512, 1000, 1232, 1448]
        .into_iter()
        .filter(|p| *p < total)
        .collect();
    if sizes.is_empty() {
        return None;
    }
    let piece = r.pick(&sizes);
    let count = total.div_ceil(piece);
    // At most one of: a fragment missing, an overlapping one (three pieces
    // or more, so it is never a whole copy), a middle one of odd length.
    let defect = match r.weighted(&[73, 10, 12, 5]) {
        2 | 3 if count < 3 => 0,
        d => d,
    };
    let index = |r: &mut Rng| r.range(0, count as u64 - 1) as usize;
    Some(Fragments {
        size: piece,
        order: match r.weighted(&[5, 2, 3]) {
            0 => 0,
            1 => 1,
            _ => r.next() | 2,
        },
        duplicate: r.chance(15).then(|| index(r)),
        missing: (defect == 1).then(|| index(r)),
        overlap: (defect == 2).then(|| (index(r), r.chance(50))),
        late: r.chance(8).then(|| {
            (
                index(r),
                r.pick(&[1_000_000, 20_000_000, 45_000_000, 130_000_000]),
            )
        }),
        odd_middle: defect == 3,
    })
}

fn udp(r: &mut Rng, until: i64, linux: bool) -> UdpItem {
    let v6 = r.chance(50);
    let max = if v6 { 65_527 - 8 } else { 65_507 };
    let size = match r.weighted(&[15, 25, 25, 25, 10]) {
        0 => r.range(0, 8) as usize,
        1 => r.log(9, 1472) as usize,
        2 => r.range(1400, 3000) as usize,
        3 => r.log(3000, max as u64) as usize,
        _ => max,
    };
    let at = r.log(1, until.max(2) as u64) as i64;
    let udp = if r.chance(65) {
        let checksum = match r.weighted(&[70, 10, 10, 10]) {
            0 => Checksum::Right,
            1 => Checksum::Bad,
            2 => Checksum::Zero,
            _ => Checksum::OnesForZero,
        };
        let mtu_room = if v6 { 1500 - 40 - 8 } else { 1500 - 20 - 8 };
        let fragmented = size > mtu_room || r.chance(45);
        let mut f = if fragmented { fragments(r, size) } else { None };
        if linux && let Some(f) = f.as_mut() {
            f.late = None;
        }
        Udp::Inbound {
            v6,
            to: To::Own,
            size,
            open: r.chance(80),
            checksum,
            fragments: f,
        }
    } else {
        Udp::Outbound {
            v6,
            size,
            open: r.chance(85),
        }
    };
    UdpItem { at, udp }
}

/// The scenario of `seed` as the round 9 generator drew it (the stress
/// profile included); `linux_every` as for [`generate`].
#[allow(clippy::too_many_lines, reason = "the whole draw in its fixed order")]
fn draw_round9(seed: u64, linux_every: u64, stress: bool) -> Scenario {
    let linux = linux_every > 0 && seed.is_multiple_of(linux_every);
    let mut r = Rng::new(seed);
    let until = if linux {
        r.log(200_000, 3_000_000) as i64
    } else {
        r.log(50_000, 20_000_000) as i64
    };
    let chaos = if r.chance(35) {
        Chaos {
            delay_us: r.log(20, 2000) as i64,
            jitter_us: 0,
            loss_ppm: 0,
            dup_ppm: 0,
            hold_ppm: 0,
            hold_us: 0,
            until,
        }
    } else {
        Chaos {
            delay_us: r.log(20, 30_000) as i64,
            jitter_us: if r.chance(40) {
                r.log(1, 10_000) as i64
            } else {
                0
            },
            loss_ppm: if r.chance(70) {
                r.log(1000, 250_000) as u32
            } else {
                0
            },
            dup_ppm: if r.chance(30) {
                r.log(1000, 100_000) as u32
            } else {
                0
            },
            hold_ppm: if r.chance(30) {
                r.log(1000, 200_000) as u32
            } else {
                0
            },
            hold_us: r.log(100, 50_000) as i64,
            until,
        }
    };
    let n_conns = [0, 1, 1, 2, 2, 3, 4, 6][r.weighted(&[6, 30, 0, 25, 0, 20, 10, 9])];
    let n_conns = if linux {
        n_conns.min(3)
    } else if r.chance(5) {
        // Round 8: sometimes many at once in-process.
        r.range(8, 16) as usize
    } else {
        n_conns
    };
    // Against Linux, 2,000 runs in a row have ports of their own: the guest
    // keeps a connection's state (TIME-WAIT, a half-open one) across runs.
    let block = if linux {
        (seed / linux_every) % 2000
    } else {
        seed.wrapping_mul(97) % 2000
    };
    let base_port = 20_000 + block as u16 * 16;
    let conns: Vec<Conn> = (0..n_conns)
        .map(|i| conn(&mut r, i, base_port, until, linux))
        .collect();
    let events = (0..r.weighted(&[40, 20, 15, 10, 8, 7]))
        .map(|_| event(&mut r, conns.len(), until))
        .collect();
    let n_udp = if n_conns == 0 {
        r.range(1, 8)
    } else if r.chance(40) {
        r.range(1, 4)
    } else {
        0
    };
    let udp = (0..n_udp).map(|_| udp(&mut r, until, linux)).collect();
    let limit = if linux {
        until + 25_000_000
    } else {
        until + 300_000_000
    };
    let mut scenario = Scenario {
        seed,
        linux,
        chaos,
        events,
        conns,
        udp,
        finish_at: until,
        limit,
        mtu: 1500,
        dad_conflict: false,
        pings: Vec::new(),
        strays: Vec::new(),
        shut_window: None,
        withdrawn_route: None,
    };
    // Round 8: in-process, three seeds in ten get a device MTU other than
    // 1500: tiny (576, 1000; IPv4 only), IPv6's minimum 1280, or jumbo 9000.
    if !linux && r.chance(30) {
        scenario.mtu = if scenario.any_v6() {
            r.pick(&[1280, 9000])
        } else {
            r.pick(&[576, 1000, 1280, 9000])
        };
        fit_inbound_udp(&mut r, &mut scenario);
    }
    if stress { stressed(scenario) } else { scenario }
}

/// Which generator draws the seeds, from the environment: the run reads it
/// once and hands it to [`generate`]. Replays need the same settings.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "one switch per environment variable"
)]
pub struct DrawSettings {
    /// `DST_ROUND9_DRAW=1`: seeds draw as the round 9 generator did,
    /// without `aimed` (reruns of round 5-9 seeds).
    pub round9: bool,
    /// `DST_ROUND10_DRAW=1`: seeds draw as the round 10 generator did,
    /// without `round11` (reruns of round 10 seeds).
    pub round10: bool,
    /// `DST_ROUND11_DRAW=1`: seeds draw as the round 11 generator did,
    /// without `round12` (reruns of round 11 seeds).
    pub round11: bool,
    /// `DST_ROUND12_DRAW=1`: seeds draw as the round 12 generator did,
    /// without `round13` (reruns of round 12 seeds).
    pub round12: bool,
    /// `DST_ROUND13_DRAW=1`: seeds draw as the round 13 generator did,
    /// without `round14` (reruns of round 13 seeds).
    pub round13: bool,
    /// `DST_ROUND14_DRAW=1`: seeds draw as the round 14 generator did,
    /// without pings (reruns of round 14 seeds).
    pub round14: bool,
    /// `DST_ROUND15_DRAW=1`: seeds draw as the round 15 generator did,
    /// whose streams need not end in time (`in_time`). The settings of the
    /// rounds before leave that out too.
    pub round15: bool,
    /// `DST_ROUND16_DRAW=1`: seeds draw as the round 16 generator did,
    /// without strays (reruns of round 16 seeds).
    pub round16: bool,
    /// `DST_ROUND17_DRAW=1`: seeds draw as the round 17 generator did,
    /// without ACKs out of range (reruns of round 17 seeds).
    pub round17: bool,
    /// `DST_ROUND20_DRAW=1`: seeds draw as the round 20 generator did,
    /// without withdrawn routes (reruns of round 20 seeds).
    pub round20: bool,
    /// `DST_ROUND21_DRAW=1`: seeds draw as the round 21 generator did,
    /// without closed windows (reruns of round 21 seeds).
    pub round21: bool,
    /// `DST_NO_V6_SMALLER_PATH=1`: a scenario with a smaller path (an MTU
    /// change or a Packet Too Big) is all IPv4 (reruns of round 9's seeds
    /// with lwIP, which sat out IPv6 with a smaller path then).
    pub no_v6_smaller_path: bool,
    /// `DST_PROFILE=stress`: every seed's scenario is `stressed`
    /// (in-process only).
    pub stress: bool,
}

impl DrawSettings {
    /// The settings the environment variables give.
    #[must_use]
    pub fn from_env() -> Self {
        let is = |name: &str, value: &str| std::env::var(name).is_ok_and(|v| v == value);
        Self {
            round9: is("DST_ROUND9_DRAW", "1"),
            round10: is("DST_ROUND10_DRAW", "1"),
            round11: is("DST_ROUND11_DRAW", "1"),
            round12: is("DST_ROUND12_DRAW", "1"),
            round13: is("DST_ROUND13_DRAW", "1"),
            round14: is("DST_ROUND14_DRAW", "1"),
            round15: is("DST_ROUND15_DRAW", "1"),
            round16: is("DST_ROUND16_DRAW", "1"),
            round17: is("DST_ROUND17_DRAW", "1"),
            round20: is("DST_ROUND20_DRAW", "1"),
            round21: is("DST_ROUND21_DRAW", "1"),
            no_v6_smaller_path: is("DST_NO_V6_SMALLER_PATH", "1"),
            stress: is("DST_PROFILE", "stress"),
        }
    }
}

/// The scenario of `seed`; `linux_every` is how often (one seed in so many)
/// a seed is drawn to run against Linux too, `draw` which generator draws it.
#[must_use]
pub fn generate(seed: u64, linux_every: u64, draw: &DrawSettings) -> Scenario {
    let drawn = draw_round9(seed, linux_every, draw.stress);
    let scenario = drawn.clone();
    let scenario = if draw.round9 {
        scenario
    } else if draw.round10 {
        aimed(scenario, draw.stress)
    } else if draw.round11 {
        round11(aimed(scenario, draw.stress))
    } else if draw.round12 {
        round12(round11(aimed(scenario, draw.stress)), draw.stress)
    } else if draw.round13 {
        round13(
            round12(round11(aimed(scenario, draw.stress)), draw.stress),
            draw.stress,
        )
    } else {
        let r12 = round12(round11(aimed(scenario, draw.stress)), draw.stress);
        let r13 = round13(r12.clone(), draw.stress);
        let r14 = round14(&r12, r13);
        if draw.round14 {
            r14
        } else if draw.round15 || draw.round16 {
            super::pings::draw(r14)
        } else {
            let r17 = super::strays::draw(super::pings::draw(r14));
            if draw.round17 {
                r17
            } else {
                let r20 = super::ack_numbers::draw(r17);
                if draw.round20 {
                    r20
                } else {
                    let r21 = super::withdrawn_route::draw(r20);
                    if draw.round21 {
                        r21
                    } else {
                        super::shut_window::draw(r21)
                    }
                }
            }
        }
    };
    let scenario = if draw.no_v6_smaller_path {
        ipv4_when_the_path_shrinks(scenario)
    } else {
        scenario
    };
    let mut scenario = one_buffer_size_per_host(&drawn, scenario);
    let share = OCTET_CAP / (2 * scenario.conns.len().max(1) as u64);
    let earlier = [
        draw.round9,
        draw.round10,
        draw.round11,
        draw.round12,
        draw.round13,
        draw.round14,
        draw.round15,
    ];
    let time = (!earlier.contains(&true)).then_some((scenario.limit - scenario.finish_at) as u64);
    for c in &mut scenario.conns {
        bound_writes(c, share, scenario.mtu, time);
    }
    scenario
}

/// Octets all the applications of a scenario may write, shared alike by
/// both ends of its connections: a run keeps every frame until it is judged.
pub const OCTET_CAP: u64 = 32 << 20;

/// Full segments one end of a connection may have to send.
///
/// A host's buffers are drawn apart from the octets its applications write:
/// 1,809,733 octets into a receive buffer of 4 take 452,434 segments, and a
/// run of such connections ends at `world::RUN_CAP`, unjudged.
pub const SEGMENT_CAP: u64 = 5000;

/// How long a receiver may keep an ACK when its program does not say (µs):
/// Linux's least (`TCP_DELACK_MIN`).
const ACK_DELAY_US: u64 = 40_000;

/// How long a sender may wait before it uses a window that opened again
/// (µs): the most RFC 9293 3.8.6.2.1 allows its override timeout.
const OVERRIDE_US: u64 = 1_000_000;

/// The most octets that go from a socket with the options `from` to one with
/// `to` in half of `time` (µs), when the receiver keeps each ACK for
/// `ack_delay` (µs) and an application writes `write` octets at a time.
///
/// An ACK is due at once only for a second full-sized segment (RFC 9293
/// 3.8.6.3), so a window under two of `mtu` octets, and a small write, take
/// an ACK delay each. A sender that can fill the receive buffer finds the
/// window closed each time, and may use it again only after its override
/// timeout. The other half is for losses.
fn in_time(
    from: &TcpOptions,
    to: &TcpOptions,
    mtu: u16,
    ack_delay: u64,
    write: Option<u64>,
    time: u64,
) -> u64 {
    let rounds = |us: u64| (time / 2).checked_div(us).unwrap_or(u64::MAX);
    let window = from.tx_bytes.min(to.rx_bytes).max(1) as u64;
    let mut most = if window < 2 * u64::from(mtu) {
        rounds(ack_delay).saturating_mul(window)
    } else {
        u64::MAX
    };
    if let Some(write) = write {
        most = most.min(rounds(ack_delay).saturating_mul(write.min(window)));
    }
    if from.tx_bytes >= to.rx_bytes {
        most = most.min(rounds(OVERRIDE_US).saturating_mul(window));
    }
    most
}

/// The longest a receiver keeps an ACK (µs) under any of `settings`.
fn longest_ack_delay(settings: impl Iterator<Item = AckDelay>) -> u64 {
    let us = settings.map(|delay| match delay {
        AckDelay::Default => ACK_DELAY_US,
        AckDelay::Off => 0,
        AckDelay::Ms(ms) => ms * 1000,
    });
    us.max().unwrap_or(0)
}

/// Cuts the octets each application of `c` writes to `share`, to
/// [`SEGMENT_CAP`] segments of the smaller of its send buffer, the other
/// end's receive buffer and an MSS of 1220, and, given the `time` of a run
/// after its scripts, to what can go [`in_time`].
fn bound_writes(c: &mut Conn, share: u64, mtu: u16, time: Option<u64>) {
    let cap = |from: &TcpOptions, to: &TcpOptions, ack_delay, write| {
        let segment = from.tx_bytes.min(to.rx_bytes).clamp(1, 1220);
        let most = time.map_or(u64::MAX, |t| in_time(from, to, mtu, ack_delay, write, t));
        (segment as u64 * SEGMENT_CAP).min(share).min(most)
    };
    let set = c.actions.iter().filter_map(|a| match a.act {
        Act::Set(TcpSetting::AckDelay(delay)) => Some(delay),
        _ => None,
    });
    let delay = longest_ack_delay(set.chain([c.tcp.ack_delay]));
    let write = match c.peer.mode {
        Mode::Trickle(_, write) => Some(write),
        _ => None,
    };
    let back = cap(&c.peer.tcp, &c.tcp, delay, write);
    let peers_delay = longest_ack_delay([c.peer.tcp.ack_delay].into_iter());
    let mut left = cap(&c.tcp, &c.peer.tcp, peers_delay, None);
    if time.is_some() && matches!(c.peer.mode, Mode::Echo) {
        // It all comes back.
        left = left.min(back);
    }
    for a in &mut c.actions {
        if let Act::Send(n) = &mut a.act {
            *n = (*n).min(left);
            left -= *n;
        }
    }
    c.peer.mode = capped(c.peer.mode, back);
}

/// The most octets all the receive buffers of a host may take, and all its
/// send buffers: a round draws up to 64 MiB for one connection, and every
/// row of its host's socket table then has as much.
pub const HOST_BUFFER_CAP: usize = 160 << 20;

/// The rows of the socket table of a host with `conns` connections and
/// buffers of up to `bytes`: with large buffers, few more than it needs.
fn rows(conns: usize, bytes: usize) -> usize {
    if bytes > 1 << 20 {
        conns + 4
    } else {
        conns.max(crate::stack::DEFAULT_TCP_SOCKETS)
    }
}

/// `s` with one receive and one send buffer size per host, as a host's
/// socket set gives every TCP socket on it the same buffers (lwIP's
/// `TCP_WND` and `TCP_SND_BUF` are per stack too). Each host takes the sizes
/// of its first connection whose buffers a round aimed at (they differ from
/// `drawn`, the scenario before the rounds), or else of its first
/// connection. Every stack runs the scenario so made, so the stacks under
/// test meet the same peer with the same buffers.
fn one_buffer_size_per_host(drawn: &Scenario, mut s: Scenario) -> Scenario {
    let sizes = |c: &Conn, peer: bool| {
        let t = if peer { &c.peer.tcp } else { &c.tcp };
        (t.rx_bytes, t.tx_bytes)
    };
    for peer in [false, true] {
        let aimed = s
            .conns
            .iter()
            .zip(&drawn.conns)
            .find(|(c, d)| sizes(c, peer) != sizes(d, peer))
            .map(|(c, _)| sizes(c, peer));
        let Some((rx, tx)) = aimed.or_else(|| s.conns.first().map(|c| sizes(c, peer))) else {
            return s;
        };
        let most = HOST_BUFFER_CAP / rows(s.conns.len(), rx.max(tx));
        for c in &mut s.conns {
            let t = if peer { &mut c.peer.tcp } else { &mut c.tcp };
            t.rx_bytes = rx.min(most);
            t.tx_bytes = tx.min(most);
        }
    }
    s
}

/// How long a round 14 held reassembly keeps the run going after its
/// datagram (µs): past RFC 1122 3.3.2's 120 s and RFC 8200 4.5's 60 s.
pub const HELD_REASSEMBLY_US: i64 = 130_000_000;

/// Round 14: draws aimed at the proof gaps rounds 1-13 left without a
/// scenario (plans/proof-gaps-20261130.md), from a draw of its own after
/// round 13's, on what round 13 left alone (`r12` is the scenario before
/// round 13: a connection round 13 changed is not drawn again). Per
/// connection with no extra: the peer's segments with a Router Alert option
/// (RFC 2113 2.2, RFC 2711 2.2: a host ignores it), or (in-process) an
/// application writing small pieces with the Nagle algorithm on (RFC 9293
/// 3.7.4, 3.8.6.2.1). Per in-process scenario: UDP datagrams to another
/// host's address, to a broadcast or multicast address, or to its own
/// address by link broadcast (RFC 1122 3.2.1.3, 3.2.2, 3.3.6; RFC 8200 4;
/// RFC 4443 2.4(e)); a fragmented datagram missing a fragment after the
/// first, with the run held past every reassembly timeout (RFC 1122 3.3.2,
/// RFC 8200 4.5: Time Exceeded); UDP datagrams larger than a path MTU that
/// fell (RFC 1191 3, RFC 8201 4); and a duplicate address found by
/// duplicate address detection (RFC 4862 5.4.5).
#[allow(
    clippy::too_many_lines,
    reason = "the round 14 draws in their fixed order"
)]
fn round14(r12: &Scenario, mut s: Scenario) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0e14_2026_1130_0014);
    let linux = s.linux;
    for i in 0..r12.conns.len().min(s.conns.len()) {
        let c = &mut s.conns[i];
        if c.open == Open::ClosedPort
            || !c.extra.is_none()
            || format!("{c:?}") != format!("{:?}", r12.conns[i])
        {
            continue;
        }
        let kind = r.range(0, 99);
        if kind < 4 {
            // A Router Alert option on the peer's segments.
            c.peer.close_rst = false;
            c.extra.carry = Some(Carried {
                carry: Carry::RouterAlert,
                every: r.pick(&[1, 2, 3]),
            });
            if !matches!(c.peer.mode, Mode::Source(_) | Mode::Duplex(_)) {
                c.peer.mode = Mode::Source(r.log(1000, if linux { 150_000 } else { 500_000 }));
            }
        } else if kind < 9 && !linux {
            // Small writes with the Nagle algorithm on.
            c.peer.close_rst = false;
            c.actions.retain(|a| {
                !matches!(
                    a.act,
                    Act::Close | Act::Abort | Act::PauseRead(_) | Act::Set(TcpSetting::Nagle(_))
                )
            });
            c.tcp.nagle = true;
            c.peer.mode = Mode::Sink;
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, 0),
                act: Act::Send(r.log(1, 50_000)),
            });
            let gap = r.log(500, 30_000) as i64;
            for k in 1..=r.range(10, 40) as i64 {
                c.actions.push(Action {
                    when: When::OnState(TcpState::Established, k * gap),
                    act: Act::Send(r.log(1, 300)),
                });
            }
        }
    }
    if linux {
        return s;
    }
    let v6_ok = s.mtu >= 1280;
    let until = s.finish_at.max(2);
    if r.chance(5) {
        // Datagrams addressed elsewhere.
        for _ in 0..r.range(1, 4) {
            let v6 = v6_ok && r.chance(45);
            let room = usize::from(s.mtu) - if v6 { 48 } else { 28 };
            s.udp.push(UdpItem {
                at: r.log(1, until as u64) as i64,
                udp: Udp::Inbound {
                    v6,
                    to: r.pick(&[To::Other, To::Broadcast, To::Multicast, To::LinkBroadcast]),
                    size: (r.log(1, 1000) as usize).min(room),
                    open: r.chance(50),
                    checksum: Checksum::Right,
                    fragments: None,
                },
            });
        }
    }
    if r.chance(3) {
        // A fragment after the first missing, the run held past the
        // reassembly timeouts.
        // Within the EMTU_R every host must reassemble (RFC 1122 3.3.2:
        // 576; RFC 8200 5: 1500): a larger datagram may be refused before
        // reassembly starts, and nothing times out.
        let v6 = v6_ok && r.chance(50);
        let size = if v6 {
            r.log(600, 1452)
        } else {
            r.log(300, 548)
        } as usize;
        let piece = if v6 {
            r.pick(&[256, 512])
        } else {
            r.pick(&[64, 128, 256])
        };
        let count = (size + 8).div_ceil(piece);
        let at = r.log(1, until as u64) as i64;
        s.udp.push(UdpItem {
            at,
            udp: Udp::Inbound {
                v6,
                to: To::Own,
                size,
                open: r.chance(60),
                checksum: Checksum::Right,
                fragments: Some(Fragments {
                    size: piece,
                    order: r.pick(&[0, 1]),
                    duplicate: None,
                    missing: Some(r.range(1, count as u64 - 1) as usize),
                    overlap: None,
                    late: None,
                    odd_middle: false,
                }),
            },
        });
        // A whole datagram after the hold keeps the run going.
        s.udp.push(UdpItem {
            at: at + HELD_REASSEMBLY_US,
            udp: Udp::Inbound {
                v6: false,
                to: To::Own,
                size: 16,
                open: true,
                checksum: Checksum::Right,
                fragments: None,
            },
        });
    }
    let path_falls = !s.events.iter().any(|e| matches!(e.net, Net::Mtu(_)));
    if path_falls && s.mtu > 576 && r.chance(2) {
        // UDP datagrams over a path MTU that fell.
        let v6 = s.mtu > 1280 && r.chance(50);
        let mtu = if v6 {
            1280
        } else if s.mtu > 1000 {
            r.pick(&[576, 1000])
        } else {
            576
        };
        let hdr = if v6 { 48 } else { 28 };
        let at = r.log(1, until as u64) as i64;
        s.events.push(Event {
            at,
            net: Net::Mtu(mtu),
        });
        let mut t = at + 1000;
        for _ in 0..3 {
            s.udp.push(UdpItem {
                at: t,
                udp: Udp::Outbound {
                    v6,
                    size: r.range(u64::from(mtu) - hdr + 1, u64::from(s.mtu) - hdr) as usize,
                    open: true,
                },
            });
            t += r.log(500_000, 3_000_000) as i64;
        }
    }
    let any_v6 = s.conns.iter().any(|c| c.v6)
        || s.udp.iter().any(|u| {
            matches!(
                u.udp,
                Udp::Inbound { v6: true, .. } | Udp::Outbound { v6: true, .. }
            )
        });
    if any_v6 && r.chance(3) {
        s.dad_conflict = true;
    }
    s
}

/// Round 13: per connection with no earlier extra, at most one of what the
/// proof gaps leave unconstrained and rounds 1-12 never drew, from a draw of
/// its own after round 12's (so the rest of the scenario is as round 12 drew
/// it): the peer's window shrunk by a middlebox (RFC 9293 3.8.6); `TSopt`
/// taken off some of the peer's segments (RFC 7323 3.2); the peer's
/// timestamp clock stepping forward (RFC 7323 5.3); a peer that crashed and
/// lost the connection, its RSTs lost for a while (RFC 9293 3.5.2); a zero
/// window held for minutes with the probes lost (RFC 9293 3.8.6.1;
/// in-process); keep-alives with their probes or answers lost (RFC 9293
/// 3.8.4); a user timeout expiring during an outage of the data (RFC 9293
/// 3.8.3); urgent data across a sequence wrap (RFC 9293 3.8.5, 3.4); tiny
/// (1-63 octets) or huge (16-64 MiB) buffers (in-process); a receiver
/// reading 1-64 octets at a time (receiver SWS avoidance, RFC 9293
/// 3.8.6.2.2; in-process); the peer's segments as overlapping fragments
/// (RFC 5722); and the path MTU falling to 68 or 296 octets (RFC 791 3.2,
/// RFC 1191; in-process, IPv4). And per in-process scenario: 4 % get a link
/// that reorders by up to 200 ms and duplicates or holds back up to half of
/// the frames, and 1 % of default ones 100-200 more connections.
#[allow(
    clippy::too_many_lines,
    reason = "the round 13 draws in their fixed order"
)]
fn round13(mut s: Scenario, stress: bool) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0d13_2026_1130_0013);
    let linux = s.linux;
    let big = if linux { 150_000 } else { 2_000_000 };
    let all_v4 = !s.conns.iter().any(|c| c.v6)
        && !s.udp.iter().any(|u| {
            matches!(
                u.udp,
                Udp::Inbound { v6: true, .. } | Udp::Outbound { v6: true, .. }
            )
        });
    let mut finish_at = s.finish_at;
    let mut mtu_low = false;
    let n = s.conns.len();
    let quiet = |c: &mut Conn| {
        c.peer.close_rst = false;
        c.actions
            .retain(|a| !matches!(a.act, Act::Close | Act::Abort | Act::PauseRead(_)));
    };
    let send_now = |c: &mut Conn, bytes: u64| {
        c.actions.push(Action {
            when: When::OnState(TcpState::Established, 0),
            act: Act::Send(bytes),
        });
    };
    for i in 0..n {
        let c = &mut s.conns[i];
        if c.open == Open::ClosedPort || !c.extra.is_none() {
            continue;
        }
        let open = opened_at(c);
        let kind = r.range(0, 99);
        if kind < 5 {
            // The peer's window shrunk by a middlebox.
            quiet(c);
            c.peer.mode = Mode::Sink;
            send_now(c, r.log(50_000, big));
            c.extra.shrink = Some(Shrink {
                from: r.range(1, 30) as u16,
                count: r.log(1, 40) as u16,
                to: match r.weighted(&[3, 3, 4]) {
                    0 => ShrinkTo::Zero,
                    1 => ShrinkTo::Fraction(r.range(1, 6) as u8),
                    _ => ShrinkTo::BelowSent,
                },
            });
        } else if kind < 10 {
            // TSopt taken off some of the peer's segments.
            quiet(c);
            c.strip = None;
            c.tcp.timestamps = true;
            c.peer.tcp.timestamps = true;
            c.actions
                .retain(|a| !matches!(a.act, Act::Set(TcpSetting::Timestamps(_))));
            c.peer.mode = if r.chance(60) {
                Mode::Source(r.log(10_000, big))
            } else {
                Mode::Duplex(r.log(10_000, big))
            };
            c.extra.ts_strip = Some(r.pick(&[2, 3, 5, 8]));
        } else if kind < 14 {
            // The peer's timestamp clock steps forward.
            quiet(c);
            c.strip = None;
            c.tcp.timestamps = true;
            c.peer.tcp.timestamps = true;
            c.actions
                .retain(|a| !matches!(a.act, Act::Set(TcpSetting::Timestamps(_))));
            c.peer.mode = Mode::Duplex(r.log(10_000, big));
            c.extra.ts_jump = Some(TsJump {
                after_us: r.log(1000, if linux { 500_000 } else { 3_000_000 }) as i64,
                // Near 2^31 too, with room for the ticks between the
                // peer's last segment before the step and its first after
                // (an outage, a zero window: up to 2^26).
                by: if r.chance(25) {
                    (1 << 31) - r.log(1 << 26, 1 << 28) as u32
                } else {
                    // At least 2^20, so no stepped TSval is one the peer
                    // sent before the step.
                    r.log(1 << 20, 1 << 30) as u32
                },
            });
        } else if kind < 18 {
            // A peer that crashed: it aborts at once, its RSTs are lost for
            // a while, and the stack under test has data to send or
            // keep-alives to make.
            c.actions
                .retain(|a| !matches!(a.act, Act::Close | Act::Abort));
            c.peer.mode = Mode::Rst;
            if r.chance(50) {
                send_now(c, r.log(1, 100_000));
            } else {
                c.actions.push(Action {
                    when: When::OnState(TcpState::Established, 0),
                    act: Act::Set(TcpSetting::KeepAlive(Some(
                        r.log(50, if linux { 500 } else { 5000 }),
                    ))),
                });
            }
            let hold = r.log(10_000, if linux { 2_000_000 } else { 60_000_000 }) as i64;
            c.extra.rst_hold_us = Some(hold);
            finish_at = finish_at.max(open + hold + 2_000_000);
        } else if kind < 23 && !linux {
            // A zero window held for minutes, the probes lost.
            quiet(c);
            c.strip = None;
            let hold_ms = r.log(60_000, 240_000);
            c.peer.mode = Mode::Hold(hold_ms);
            send_now(c, r.log(100_000, big));
            // At most 80 s lost in all, with a second at least between
            // two losses: under R2's 100 s (RFC 9293 3.8.3), so a stack
            // that gives up after R2 of nothing getting through is not
            // made to (18001487, 18001585: 6 x 21-25 s, 3 ms apart).
            c.extra.lose = Some(Lose {
                way: Some(Direction::Out),
                after_us: r.log(10_000, 2_000_000) as i64,
                len_us: r.log(500_000, 10_000_000) as i64,
                gap_us: r.log(1_000_000, 20_000_000) as i64,
                count: r.range(3, 8) as u8,
            });
            finish_at = finish_at.max(open + hold_ms as i64 * 1000 + 5_000_000);
        } else if kind < 28 {
            // Keep-alives with their probes or answers lost.
            quiet(c);
            let every = r.log(50, if linux { 300 } else { 3000 });
            c.tcp.keep_alive_ms = Some(every);
            c.peer.mode = Mode::Idle(every * r.range(4, 30));
            send_now(c, r.log(1, 2000));
            let lose = Lose {
                way: match r.weighted(&[1, 1, 1]) {
                    0 => None,
                    1 => Some(Direction::Out),
                    _ => Some(Direction::In),
                },
                after_us: r.log(1000, 500_000) as i64,
                len_us: (every * r.range(1, 12)) as i64 * 1000,
                gap_us: (every * r.range(1, 6)) as i64 * 1000,
                count: r.range(1, 4) as u8,
            };
            c.extra.lose = Some(lose);
            finish_at = finish_at.max(open + lose.end_us() + 1_000_000);
        } else if kind < 33 {
            // A user timeout that may expire during an outage of the data.
            quiet(c);
            c.peer.mode = Mode::Sink;
            let timeout = r.log(200, if linux { 1000 } else { 10_000 });
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, 0),
                act: Act::Set(TcpSetting::Timeout(Some(timeout))),
            });
            send_now(c, r.log(20_000, big));
            let len = (timeout as f64 * (0.3 + 2.7 * r.range(0, 1000) as f64 / 1000.0)) as i64;
            c.extra.lose = Some(Lose {
                way: if r.chance(60) {
                    Some(Direction::Out)
                } else {
                    None
                },
                after_us: r.log(1000, 300_000) as i64,
                len_us: len * 1000,
                gap_us: 0,
                count: 1,
            });
        } else if kind < 37 {
            // Urgent data across a sequence wrap, one way or both.
            c.strip = None;
            c.peer.close_rst = false;
            let both = r.chance(30);
            let way = r.range(0, 1) as usize;
            for k in 0..2 {
                if !both && k != way {
                    continue;
                }
                let before = r.log(1, if linux { 50_000 } else { 200_000 }) as u32;
                c.extra.wrap[k] = Some(Wrap {
                    seq_before: Some(before),
                    ts_before: None,
                });
                c.extra.urgent[k] = Some(Urgent {
                    every: r.range(1, 4) as u8,
                    pointer: match r.weighted(&[2, 2, 3]) {
                        0 => UrgentPointer::End,
                        1 => UrgentPointer::Inside(r.range(0, 1999) as u16),
                        _ => UrgentPointer::Beyond(r.range(1, 3000) as u16),
                    },
                });
                let bytes = 2 * u64::from(before) + r.log(1, 10_000);
                if k == 0 {
                    send_now(c, bytes);
                } else {
                    c.peer.mode = Mode::Duplex(bytes);
                }
            }
        } else if kind < 41 && !linux {
            // Tiny or huge buffers on the stack under test.
            c.peer.close_rst = false;
            if r.chance(60) {
                c.tcp.rx_bytes = r.range(1, 63) as usize;
                c.tcp.tx_bytes = r.range(1, 63) as usize;
                c.peer.mode = capped(Mode::Duplex(r.log(1, 20_000)), 20_000);
                send_now(c, r.log(1, 20_000));
            } else {
                c.tcp.rx_bytes = r.log(16 << 20, 64 << 20) as usize;
                c.tcp.tx_bytes = r.log(16 << 20, 64 << 20) as usize;
                c.peer.mode = Mode::Duplex(r.log(1_000_000, 8_000_000));
                send_now(c, r.log(1_000_000, 8_000_000));
            }
        } else if kind < 46 && !linux {
            // A receiver reading a few octets at a time.
            quiet(c);
            c.tcp.rx_bytes = r.log(64, 16_384) as usize;
            c.peer.mode = if r.chance(70) {
                Mode::Source(r.log(5_000, 200_000))
            } else {
                Mode::Trickle(r.log(5_000, 100_000), r.log(1, 200))
            };
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, 0),
                act: Act::ReadChunk(r.log(1, 64) as usize),
            });
            if r.chance(40) {
                c.actions.push(Action {
                    when: When::OnState(TcpState::Established, r.log(1000, 200_000) as i64),
                    act: Act::PauseRead(r.log(10, 2000)),
                });
            }
        } else if kind < 50 {
            // The peer's segments as overlapping fragments.
            c.peer.close_rst = false;
            let same = !c.v6 || r.chance(30);
            c.extra.carry = Some(Carried {
                carry: Carry::Overlap(r.pick(&[64, 128, 256, 512]), same),
                every: r.pick(&[1, 2, 3, 5]),
            });
            if !matches!(c.peer.mode, Mode::Source(_) | Mode::Duplex(_)) {
                c.peer.mode = Mode::Source(r.log(1000, big));
            }
        } else if kind < 53 && !linux && all_v4 && !mtu_low {
            // The path MTU falling to IPv4's least while data goes.
            mtu_low = true;
            quiet(c);
            c.peer.mode = Mode::Sink;
            send_now(c, r.log(5_000, 300_000));
            let at = open + r.log(1000, 500_000) as i64;
            s.events.push(Event {
                at,
                net: Net::Mtu(r.pick(&[68, 68, 296])),
            });
            if r.chance(50) {
                s.events.push(Event {
                    at: at + r.log(100_000, 10_000_000) as i64,
                    net: Net::Mtu(s.mtu),
                });
            }
        }
    }
    if !linux && r.chance(4) {
        // A link that reorders, duplicates and holds back much.
        s.chaos.delay_us = r.log(20, 5000) as i64;
        s.chaos.jitter_us = r.log(20_000, 200_000) as i64;
        s.chaos.dup_ppm = r.log(100_000, 500_000) as u32;
        s.chaos.hold_ppm = r.log(100_000, 500_000) as u32;
        s.chaos.hold_us = r.log(10_000, 300_000) as i64;
        s.chaos.loss_ppm = s.chaos.loss_ppm.min(50_000);
    }
    if !linux && !stress && r.chance(1) {
        // Hundreds of connections, one short exchange each.
        let base = s
            .conns
            .iter()
            .map(|c| c.subject_port.max(c.peer_port))
            .max()
            .map_or(30_000, |p| p + 1)
            .min(65_535 - 410);
        let start = s.conns.len();
        let at = r.log(1, s.finish_at.max(2) as u64) as i64;
        for k in 0..r.range(100, 200) as usize {
            let mut c = conn(&mut r, start + k, base, s.finish_at, false);
            c.v6 &= s.mtu >= 1280;
            c.subject_port = base + 2 * k as u16;
            c.peer_port = base + 2 * k as u16 + 1;
            c.open = if r.chance(50) {
                Open::SubjectListens
            } else {
                Open::SubjectConnects
            };
            c.open_at = at + r.log(1, 20_000) as i64;
            c.peer_at = c.open_at + r.log(1, 50_000) as i64;
            c.strip = None;
            let source = Mode::Source(r.log(1, 4000));
            c.peer.mode = r.pick(&[Mode::Sink, Mode::Echo, Mode::Shut, source]);
            c.peer.close_rst = false;
            c.actions = vec![
                Action {
                    when: When::OnState(TcpState::Established, 0),
                    act: Act::Send(r.log(1, 4000)),
                },
                Action {
                    when: When::OnState(TcpState::Established, r.log(1, 100_000) as i64),
                    act: Act::Close,
                },
            ];
            s.conns.push(c);
        }
    }
    if finish_at > s.finish_at {
        s.limit += finish_at - s.finish_at;
        s.finish_at = finish_at;
    }
    s
}

/// When connection `c` is open on both ends at the earliest (µs).
pub(super) fn opened_at(c: &Conn) -> i64 {
    c.open_at.max(c.peer_at)
}

/// Round 12: per connection without a round 11 extra, at most one of what
/// rounds 1-11 never drew, from a draw of its own after round 11's (so the
/// rest of the scenario is as round 11 drew it): a simultaneous open that
/// ends in a simultaneous close (or a CLOSE in the crossing's SYN-RECEIVED);
/// a storm of forged RSTs, SYNs and ACKs while the stack under test recovers
/// an outage of its data; the path MTU falling while it recovers; a long
/// idle time and then a burst; its segments carried with IPv6 extension
/// headers, as an atomic fragment, as IPv4 or IPv6 fragments, or with IPv4
/// options; a zero window (in-process) while the peer's data has holes
/// that SACK reports. And in-process default seeds: 3 % get 24-48 more
/// listeners on ports of their own, each taking one short connection.
#[allow(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "the round 12 draws in their fixed order"
)]
fn round12(mut s: Scenario, stress: bool) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0c12_2026_1130_0012);
    let linux = s.linux;
    let delay = s.chaos.delay_us.max(1);
    let big = if linux { 150_000 } else { 2_000_000 };
    let any_v6 = s.conns.iter().any(|c| c.v6);
    let mut finish_at = s.finish_at;
    let n = s.conns.len();
    for i in 0..n {
        let c = &mut s.conns[i];
        if c.open == Open::ClosedPort || !c.extra.is_none() {
            continue;
        }
        let kind = r.range(0, 99);
        if kind < 8 {
            // A simultaneous open ending in a simultaneous close
            // (RFC 9293 3.5 figure 7, 3.6 figure 13).
            reopen(&mut r, c, Open::Simultaneous);
            c.actions
                .retain(|a| !matches!(a.act, Act::Close | Act::Abort));
            c.peer.close_rst = false;
            if r.chance(70) {
                let idle_ms = r.log(1, if linux { 1500 } else { 2000 });
                let skew = r.range(0, 2 * delay as u64) as i64 - delay;
                c.peer.mode = Mode::Idle(idle_ms);
                c.actions.push(Action {
                    when: When::OnState(
                        TcpState::Established,
                        (idle_ms as i64 * 1000 + skew).max(0),
                    ),
                    act: Act::Close,
                });
            } else {
                // Both CLOSE in the crossing: the peer at once, the stack
                // under test in SYN-RECEIVED.
                c.peer.mode = Mode::Shut;
                c.actions.push(Action {
                    when: When::OnState(TcpState::SynReceived, r.range(0, 2 * delay as u64) as i64),
                    act: Act::Close,
                });
            }
        } else if kind < 16 || (kind < 24 && !linux) {
            // An outage of the stack under test's data, then forged
            // segments (kind < 16) or a smaller path (kind < 24) while it
            // recovers.
            let storm = kind < 16;
            c.peer.mode = Mode::Sink;
            c.peer.close_rst = false;
            c.actions
                .retain(|a| !matches!(a.act, Act::Close | Act::Abort | Act::PauseRead(_)));
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, 0),
                act: Act::Send(r.log(50_000, big)),
            });
            let start = opened_at(c) + 4 * delay + r.log(1000, 300_000) as i64;
            let outage = r.log(5_000, if linux { 300_000 } else { 1_500_000 }) as i64;
            s.events.push(Event {
                at: start,
                net: Net::Outage(Some(Direction::Out), outage),
            });
            let back = start + outage;
            if storm {
                let count = r.range(8, 40);
                let gap = r.log(50, 20_000) as i64;
                for k in 0..count as i64 {
                    let f = match r.weighted(&[35, 15, 15, 15, 10, 10]) {
                        0 => Forge::RstInWindow(r.log(1, 60_000) as u32),
                        1 => Forge::RstBelow,
                        2 => Forge::RstAbove,
                        3 => Forge::Syn,
                        4 => Forge::AckUnsent,
                        _ => Forge::Replay(r.range(1, 40) as u32),
                    };
                    s.events.push(Event {
                        at: back + k * gap,
                        net: Net::Forge(i, Direction::In, f),
                    });
                }
            } else {
                let to = if any_v6 || s.mtu < 1280 {
                    r.pick(&[1280, 1400])
                } else {
                    r.pick(&[552, 576, 1000, 1280, 1400])
                };
                let at = back + r.log(1, 3 * outage as u64) as i64;
                if usize::from(to) < usize::from(s.mtu) {
                    s.events.push(Event {
                        at,
                        net: Net::Mtu(to),
                    });
                    if r.chance(40) {
                        s.events.push(Event {
                            at: at + r.log(10_000, 5_000_000) as i64,
                            net: Net::Mtu(s.mtu),
                        });
                    }
                }
            }
        } else if kind < 32 {
            // A long idle time, then a burst (RFC 5681 4.1).
            let idle_us = if linux {
                r.log(300_000, 2_000_000)
            } else {
                r.log(1_000_000, 30_000_000)
            } as i64;
            c.peer.mode = if r.chance(70) { Mode::Sink } else { Mode::Echo };
            c.peer.close_rst = false;
            c.actions
                .retain(|a| !matches!(a.act, Act::Close | Act::Abort | Act::PauseRead(_)));
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, 0),
                act: Act::Send(r.log(1, 200_000)),
            });
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, idle_us),
                act: Act::Send(r.log(20_000, big)),
            });
            finish_at = finish_at.max(opened_at(c) + idle_us + 3_000_000);
        } else if kind < 42 {
            // The network carries the peer's segments oddly.
            let carry = if c.v6 {
                match r.weighted(&[20, 20, 15, 20, 25]) {
                    0 => Carry::HopByHop(r.range(0, 3) as u8),
                    1 => Carry::DestOpts(r.range(0, 3) as u8),
                    2 => Carry::Atomic,
                    3 => Carry::Chain(r.pick(&[80, 128, 256, 512, 1024])),
                    _ => Carry::Fragments(r.pick(&[64, 128, 256, 512, 1024]), r.chance(30)),
                }
            } else if r.chance(60) {
                Carry::Fragments(r.pick(&[8, 16, 24, 64, 128, 256, 512, 1024]), r.chance(30))
            } else {
                Carry::V4Options(r.range(1, 10) as u8, r.chance(40))
            };
            c.extra.carry = Some(Carried {
                carry,
                every: r.pick(&[1, 1, 2, 3, 5]),
            });
            c.peer.close_rst = false;
            if !matches!(c.peer.mode, Mode::Source(_) | Mode::Duplex(_) | Mode::Echo) {
                c.peer.mode = Mode::Source(r.log(1000, big));
            }
            if c.peer.mode == Mode::Echo {
                c.actions.push(Action {
                    when: When::OnState(TcpState::Established, 0),
                    act: Act::Send(r.log(1000, big / 4)),
                });
            }
        } else if kind < 48 && !linux {
            // A zero window while the peer's data has holes SACK reports.
            c.strip = None;
            c.peer.close_rst = false;
            c.peer.mode = Mode::Source(r.log(200_000, 2_000_000));
            c.actions
                .retain(|a| !matches!(a.act, Act::Close | Act::Abort | Act::PauseRead(_)));
            let after = r.log(1, 50_000) as i64;
            let pause_ms = r.log(2_000, 30_000);
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, after),
                act: Act::PauseRead(pause_ms),
            });
            let open = opened_at(c);
            // Holes: the peer's frames lost around the pause.
            for _ in 0..r.range(1, 3) {
                s.events.push(Event {
                    at: open + after + r.log(1, 500_000) as i64 - 100_000,
                    net: Net::Outage(Some(Direction::In), r.log(100, 20_000) as i64),
                });
            }
            finish_at = finish_at.max(open + after + pause_ms as i64 * 1000 + 5_000_000);
        }
    }
    // Many listeners, one short connection each.
    if !linux && !stress && r.chance(3) {
        let base = s
            .conns
            .iter()
            .map(|c| c.subject_port.max(c.peer_port))
            .max()
            .map_or(30_000, |p| p + 1)
            .min(65_535 - 100);
        let start = s.conns.len();
        let at = r.log(1, s.finish_at.max(2) as u64) as i64;
        for k in 0..r.range(24, 48) as usize {
            let mut c = conn(&mut r, start + k, base, s.finish_at, false);
            c.v6 &= s.mtu >= 1280;
            c.subject_port = base + 2 * k as u16;
            c.peer_port = base + 2 * k as u16 + 1;
            c.open = Open::SubjectListens;
            c.open_at = at;
            c.peer_at = at + r.log(1, 50_000) as i64;
            c.strip = None;
            let source = Mode::Source(r.log(1, 4000));
            c.peer.mode = r.pick(&[Mode::Sink, Mode::Echo, Mode::Shut, source]);
            c.peer.close_rst = false;
            c.actions = vec![
                Action {
                    when: When::OnState(TcpState::Established, 0),
                    act: Act::Send(r.log(1, 4000)),
                },
                Action {
                    when: When::OnState(TcpState::Established, r.log(1, 100_000) as i64),
                    act: Act::Close,
                },
            ];
            s.conns.push(c);
        }
    }
    if finish_at > s.finish_at {
        s.limit += finish_at - s.finish_at;
        s.finish_at = finish_at;
    }
    s
}

/// `c` opened as `open`, with the peer's time drawn as [`conn`] draws it.
fn reopen(r: &mut Rng, c: &mut Conn, open: Open) {
    if c.open == open {
        return;
    }
    c.open = open;
    c.peer_at = match open {
        Open::SubjectListens => c.open_at + r.log(1, 20_000) as i64,
        Open::Simultaneous => c.open_at + r.range(0, 3000) as i64,
        _ => 0,
    };
    if open == Open::Simultaneous {
        c.strip = None;
    }
}

/// The most octets either application of a tiny-MSS connection writes.
pub const TINY_MSS_OCTETS: u64 = 3000;

/// `mode` sending at most `cap` octets.
const fn capped(mode: Mode, cap: u64) -> Mode {
    match mode {
        Mode::Source(n) => Mode::Source(if n < cap { n } else { cap }),
        Mode::Duplex(n) => Mode::Duplex(if n < cap { n } else { cap }),
        Mode::Trickle(n, w) => Mode::Trickle(if n < cap { n } else { cap }, w),
        m => m,
    }
}

/// Round 11: per connection, at most one of what no stack's API asks for,
/// from a draw of its own after the round 10 pass (so the rest of the
/// scenario is as round 10 drew it): a peer advertising a tiny MSS (1 to
/// 60, with and without timestamps, on an active, passive or simultaneous
/// open); urgent data one way or both; a SYN to the side in TIME-WAIT on
/// the same 4-tuple, its ISN above or below the other side's last; each
/// sender's sequence and timestamp spaces moved to wrap past 2^32; a SACK
/// renege; and SYNs from other ports to the listener before the peer's
/// (more SYNs than the backlog of one).
#[allow(
    clippy::too_many_lines,
    reason = "the round 11 draws in their fixed order"
)]
fn round11(mut s: Scenario) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0b11_2026_1129_0011);
    let linux = s.linux;
    let until_ms = (s.finish_at / 1000).max(2) as u64;
    let big = if linux { 150_000 } else { 1_000_000 };
    for c in &mut s.conns {
        if c.open == Open::ClosedPort {
            continue;
        }
        let kind = r.range(0, 99);
        if kind < 7 {
            // A tiny MSS.
            let open = r.pick(&[
                Open::SubjectConnects,
                Open::SubjectListens,
                Open::Simultaneous,
            ]);
            reopen(&mut r, c, open);
            let toward = if r.chance(70) {
                Direction::In
            } else {
                Direction::Out
            };
            c.extra.mss = Some((toward, r.range(1, 60) as u16));
            let ts = r.chance(50);
            c.tcp.timestamps = ts;
            c.peer.tcp.timestamps = ts;
            c.peer.mss = None;
            c.strip = None;
            c.actions
                .retain(|a| !matches!(a.act, Act::Set(TcpSetting::Timestamps(_))));
            for a in &mut c.actions {
                if let Act::Send(n) = a.act {
                    a.act = Act::Send(n.min(TINY_MSS_OCTETS));
                }
            }
            c.peer.mode = capped(c.peer.mode, TINY_MSS_OCTETS);
        } else if kind < 14 {
            // Urgent data: out, in, or both.
            let ways = r.range(0, 2);
            for (k, d) in [Direction::Out, Direction::In].into_iter().enumerate() {
                if ways != 2 && ways as usize != k {
                    continue;
                }
                let pointer = match r.weighted(&[3, 2, 2]) {
                    0 => UrgentPointer::End,
                    1 => UrgentPointer::Inside(r.range(0, 1999) as u16),
                    _ => UrgentPointer::Beyond(r.range(1, 3000) as u16),
                };
                c.extra.urgent[k] = Some(Urgent {
                    every: r.range(1, 8) as u8,
                    pointer,
                });
                if d == Direction::Out {
                    c.actions.push(Action {
                        when: When::OnState(TcpState::Established, 0),
                        act: Act::Send(r.log(1000, big)),
                    });
                } else {
                    c.peer.mode = Mode::Duplex(r.log(1000, big));
                    c.peer.close_rst = false;
                }
            }
        } else if kind < 21 {
            // A SYN to the side in TIME-WAIT.
            let toward = if r.chance(70) {
                Direction::In
            } else {
                Direction::Out
            };
            c.actions
                .retain(|a| !matches!(a.act, Act::Close | Act::Abort));
            c.peer.close_rst = false;
            c.strip = None;
            if toward == Direction::In {
                c.peer.mode = Mode::Sink;
                c.actions.push(Action {
                    when: When::OnState(TcpState::Established, 0),
                    act: Act::Send(r.log(1, 20_000)),
                });
                c.actions.push(Action {
                    when: When::OnState(TcpState::Established, r.log(1, 200_000) as i64),
                    act: Act::Close,
                });
            } else {
                c.peer.mode = if r.chance(50) {
                    Mode::Shut
                } else {
                    Mode::Source(r.log(1, 20_000))
                };
                c.actions.push(Action {
                    when: When::OnState(TcpState::CloseWait, r.log(1, 50_000) as i64),
                    act: Act::Close,
                });
            }
            let timestamps = r.chance(50);
            if timestamps {
                c.tcp.timestamps = true;
                c.peer.tcp.timestamps = true;
                c.actions
                    .retain(|a| !matches!(a.act, Act::Set(TcpSetting::Timestamps(_))));
            }
            c.extra.time_wait_syn = Some(TimeWaitSyn {
                toward,
                higher: r.chance(50),
                delta: r.log(1, 1 << 24) as u32,
                timestamps,
                after_us: r.log(100, 1_000_000) as i64,
            });
        } else if kind < 28 {
            // Sequence and timestamp wrap.
            let mut any = false;
            for wrap in c.extra.wrap.iter_mut().take(2) {
                if !r.chance(75) {
                    continue;
                }
                let w = Wrap {
                    seq_before: r
                        .chance(80)
                        .then(|| r.log(1, if linux { 100_000 } else { 300_000 }) as u32),
                    ts_before: r.chance(60).then(|| r.log(1, until_ms) as u32),
                };
                if w.seq_before.is_none() && w.ts_before.is_none() {
                    continue;
                }
                any = true;
                *wrap = Some(w);
            }
            if !any {
                c.extra.wrap[0] = Some(Wrap {
                    seq_before: Some(r.log(1, 100_000) as u32),
                    ts_before: None,
                });
            }
            if c.extra.wrap.iter().flatten().any(|w| w.ts_before.is_some()) {
                c.tcp.timestamps = true;
                c.peer.tcp.timestamps = true;
                c.actions
                    .retain(|a| !matches!(a.act, Act::Set(TcpSetting::Timestamps(_))));
                c.strip = None;
            }
            if let Some(Wrap {
                seq_before: Some(n),
                ..
            }) = c.extra.wrap[0]
            {
                c.actions.push(Action {
                    when: When::OnState(TcpState::Established, 0),
                    act: Act::Send(2 * u64::from(n) + r.log(1, 10_000)),
                });
            }
            if let Some(Wrap {
                seq_before: Some(n),
                ..
            }) = c.extra.wrap[1]
            {
                c.peer.mode = Mode::Duplex(2 * u64::from(n) + r.log(1, 10_000));
                c.peer.close_rst = false;
            }
        } else if kind < 34 {
            // A SACK renege.
            let toward = if r.chance(60) {
                Direction::In
            } else {
                Direction::Out
            };
            c.strip = None;
            c.peer.close_rst = false;
            let bytes = r.log(30_000, big);
            if toward == Direction::In {
                c.peer.mode = Mode::Source(bytes);
            } else {
                c.peer.mode = Mode::Sink;
                c.actions.push(Action {
                    when: When::OnState(TcpState::Established, 0),
                    act: Act::Send(bytes),
                });
            }
            c.extra.renege = Some(Renege {
                toward,
                nth: r.range(2, 8) as u8,
            });
        } else if kind < 40 {
            // More SYNs than the backlog.
            reopen(&mut r, c, Open::SubjectListens);
            if c.peer_at <= c.open_at + 1000 {
                c.peer_at = c.open_at + r.log(1000, 20_000) as i64;
            }
            c.extra.syn_flood = Some(SynFlood {
                count: r.range(2, 6) as u8,
                lead_us: r.log(1, 20_000) as i64,
            });
        }
    }
    s
}

/// Round 10: the scenario with more of what rounds 5-9 drew least, from a
/// draw of its own after every other (so the rest of the scenario is as the
/// round 9 generator drew it), each per connection: CLOSE or ABORT on entering
/// a state drawn evenly from all ten; a simultaneous close (the peer closes
/// after an idle time and the stack under test closes within a one-way delay
/// of it); a half-close with data both ways (the stack under test writes,
/// then closes while the peer keeps sending, and reads on); keep-alives on an
/// idle connection; a long zero window (in-process: the stack under test stops
/// reading for 5 to 60 s while the peer sends, and the scripts run that long);
/// a receive buffer of 2 to 16 MiB (window scale 5 to 8; in-process, one
/// connection a seed); the peer ending with a reset. And in-process default
/// seeds: a burst of 8 to 24 short connections (a few writes, then CLOSE).
#[allow(
    clippy::too_many_lines,
    reason = "the round 10 draws in their fixed order"
)]
fn aimed(mut s: Scenario, stress: bool) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0a1e_d0a1_2026_1129);
    let linux = s.linux;
    let delay = s.chaos.delay_us.max(1) as u64;
    let mut big_rx = false;
    let mut finish_at = s.finish_at;
    // The burst first, so the per-connection draws below cover it too.
    if !linux && !stress && r.chance(6) {
        let base = s
            .conns
            .iter()
            .map(|c| c.subject_port.max(c.peer_port))
            .max()
            .map_or_else(
                || 20_000 + (s.seed.wrapping_mul(97) % 2000) as u16 * 16,
                |p| p + 1,
            );
        let start = s.conns.len();
        for k in 0..r.range(8, 24) as usize {
            let open_at = r.log(1, s.finish_at.max(2) as u64) as i64;
            let open = if r.chance(60) {
                Open::SubjectConnects
            } else {
                Open::SubjectListens
            };
            let mut c = conn(&mut r, start + k, base, s.finish_at, false);
            // The device MTU was drawn for the connections before.
            c.v6 &= s.mtu >= 1280;
            c.subject_port = base + 2 * k as u16;
            c.peer_port = base + 2 * k as u16 + 1;
            c.open = open;
            c.open_at = open_at;
            c.peer_at = if open == Open::SubjectListens {
                open_at + r.log(1, 5000) as i64
            } else {
                0
            };
            c.peer.mode = r.pick(&[Mode::Sink, Mode::Echo, Mode::Shut]);
            c.peer.close_rst = false;
            c.actions = vec![
                Action {
                    when: When::OnState(TcpState::Established, 0),
                    act: Act::Send(r.log(1, 4000)),
                },
                Action {
                    when: When::OnState(TcpState::Established, r.log(1, 50_000) as i64),
                    act: Act::Close,
                },
            ];
            s.conns.push(c);
        }
    }
    for c in &mut s.conns {
        if r.chance(25) {
            let act = if r.chance(60) { Act::Close } else { Act::Abort };
            c.actions.push(Action {
                when: When::OnState(r.pick(&STATES), r.log(1, 5000) as i64 - 1),
                act,
            });
        }
        // One of: a simultaneous close (10 %), a half-close (9 %), a long
        // zero window (7 %, in-process).
        let kind = if c.open == Open::ClosedPort {
            100
        } else {
            r.range(0, 99)
        };
        if kind < 10 {
            // Simultaneous close (RFC 9293 3.6, figure 13).
            let idle_ms = r.log(1, if linux { 1500 } else { 2000 });
            let skew = r.range(0, 2 * delay) as i64 - delay as i64;
            c.peer.mode = Mode::Idle(idle_ms);
            c.peer.close_rst = false;
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, (idle_ms as i64 * 1000 + skew).max(0)),
                act: Act::Close,
            });
        } else if kind < 19 {
            // Half-close with data both ways.
            let bytes = r.log(1000, if linux { 200_000 } else { 2_000_000 });
            c.peer.mode = Mode::Duplex(bytes);
            c.peer.close_rst = false;
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, 0),
                act: Act::Send(r.log(1, if linux { 100_000 } else { 1_000_000 })),
            });
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, r.log(1, 20_000) as i64),
                act: Act::Close,
            });
        } else if kind < 26 && !linux {
            // A long zero window: the peer sends, the stack under test
            // stops reading; the scripts run past the pause.
            let pause_ms = r.log(5_000, 60_000);
            let after = r.log(1, 20_000) as i64;
            c.peer.mode = Mode::Source(r.log(100_000, 2_000_000));
            c.peer.close_rst = false;
            c.actions.push(Action {
                when: When::OnState(TcpState::Established, after),
                act: Act::PauseRead(pause_ms),
            });
            let open = c.open_at.max(c.peer_at);
            finish_at = finish_at.max(open + after + pause_ms as i64 * 1000 + 5_000_000);
        }
        if r.chance(20) {
            // Keep-alives on a connection the peer leaves idle.
            c.tcp.keep_alive_ms = Some(r.log(50, if linux { 2000 } else { 20_000 }));
            if c.open != Open::ClosedPort && r.chance(50) && !matches!(c.peer.mode, Mode::Idle(_)) {
                c.peer.mode = Mode::Hold(r.log(1000, if linux { 1500 } else { 15_000 }));
            }
        }
        if !linux && !big_rx && r.chance(5) {
            big_rx = true;
            c.tcp.rx_bytes = r.log(2 << 20, 16 << 20) as usize;
            if r.chance(50) {
                c.peer.tcp.rx_bytes = r.log(2 << 20, 16 << 20) as usize;
            }
        }
        if r.chance(5) {
            c.peer.close_rst = true;
        }
    }
    if finish_at > s.finish_at {
        s.limit += finish_at - s.finish_at;
        s.finish_at = finish_at;
    }
    s
}

/// `s` with every connection and datagram on IPv4 when it has a smaller
/// path; otherwise unchanged.
fn ipv4_when_the_path_shrinks(mut s: Scenario) -> Scenario {
    let smaller_path = s
        .events
        .iter()
        .any(|e| matches!(e.net, Net::Mtu(_) | Net::Icmp(_, _, Icmp::TooBig(_))));
    if smaller_path {
        for c in &mut s.conns {
            c.v6 = false;
        }
        for item in &mut s.udp {
            match &mut item.udp {
                Udp::Inbound { v6, .. } | Udp::Outbound { v6, .. } => *v6 = false,
            }
        }
        for ping in &mut s.pings {
            ping.v6 = false;
        }
    }
    s
}

/// The scenario of a seed, pushed toward what the default draw makes
/// rare: 4 to 12 connections, a lossy, duplicating and reordering link,
/// small buffers, short keep-alives, options stripped from SYNs (SACK,
/// timestamps, window scale), small path MTUs, many forged segments and
/// ICMP errors, and CLOSE or ABORT on entering any state.
#[allow(clippy::too_many_lines, reason = "the whole draw in its fixed order")]
fn stressed(mut s: Scenario) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x5157_e55e_d00d);
    let until = s.finish_at;
    s.linux = false;
    s.chaos = Chaos {
        delay_us: r.log(20, 30_000) as i64,
        jitter_us: if r.chance(50) {
            r.log(1, 20_000) as i64
        } else {
            0
        },
        loss_ppm: if r.chance(80) {
            r.log(10_000, 300_000) as u32
        } else {
            0
        },
        dup_ppm: if r.chance(40) {
            r.log(10_000, 200_000) as u32
        } else {
            0
        },
        hold_ppm: if r.chance(50) {
            r.log(10_000, 300_000) as u32
        } else {
            0
        },
        hold_us: r.log(100, 100_000) as i64,
        // Clean after the scripts end plus up to 30 s, so a run can end.
        until: until + r.log(1, 30_000_000) as i64,
    };
    // Round 8: one stressed seed in seven has 13 to 24 connections.
    let n = if r.chance(15) {
        r.range(13, 24)
    } else {
        r.range(4, 12)
    } as usize;
    let base = 20_000 + (s.seed.wrapping_mul(97) % 1000) as u16 * 32;
    let mut conns: Vec<Conn> = (0..n)
        .map(|i| conn(&mut r, i, base, until, false))
        .collect();
    for (i, c) in conns.iter_mut().enumerate() {
        c.subject_port = base + 2 * i as u16;
        c.peer_port = base + 2 * i as u16 + 1;
        for t in [&mut c.tcp, &mut c.peer.tcp] {
            if r.chance(50) {
                t.rx_bytes = r.log(64, 4096) as usize;
            }
            if r.chance(50) {
                t.tx_bytes = r.log(64, 4096) as usize;
            }
        }
        if r.chance(40) {
            c.tcp.keep_alive_ms = Some(r.log(20, 2000));
        }
        if c.open != Open::Simultaneous && r.chance(40) {
            let mut st = Strip::default();
            while st == Strip::default() {
                st = Strip {
                    timestamps: r.chance(50),
                    wscale: r.chance(50),
                    sack: r.chance(50),
                };
            }
            let dir = if r.chance(50) {
                Direction::Out
            } else {
                Direction::In
            };
            c.strip = Some((dir, st));
        }
        for _ in 0..r.range(0, 4) {
            let act = match r.weighted(&[3, 2, 3, 2]) {
                0 => Act::Close,
                1 => Act::Abort,
                2 => Act::Send(r.log(1, 200_000)),
                _ => Act::Set(setting(&mut r, false)),
            };
            c.actions.push(Action {
                when: When::OnState(r.pick(&STATES), r.log(1, 5000) as i64 - 1),
                act,
            });
        }
    }
    s.events
        .retain(|e| !matches!(e.net, Net::Icmp(c, ..) | Net::Forge(c, ..) if c >= n));
    for _ in 0..r.range(3, 15) {
        let e = event(&mut r, n, until);
        s.events.push(e);
    }
    if r.chance(30) {
        let at = r.log(1, until.max(2) as u64) as i64;
        let net = if r.chance(50) {
            Net::Mtu(r.pick(&[576, 1000, 1280]))
        } else {
            Net::Icmp(
                r.range(0, n as u64 - 1) as usize,
                Direction::Out,
                Icmp::TooBig(r.pick(&[68, 296, 576])),
            )
        };
        s.events.push(Event { at, net });
    }
    s.events.sort_by_key(|e| e.at);
    s.conns = conns;
    s.mtu = if s.any_v6() {
        r.pick(&[1280, 1500, 1500, 9000])
    } else {
        r.pick(&[576, 1000, 1280, 1500, 1500, 9000])
    };
    fit_inbound_udp(&mut r, &mut s);
    s
}

/// Makes every inbound UDP datagram of `s` arrive in packets that fit the
/// device MTU, as a link of that MTU carries them: one longer than the MTU
/// goes in fragments, and fragments of a size the MTU cannot carry shrink to
/// the largest size of [`fragments`]'s list that fits. The items were drawn
/// for 1500 before the stress profile drew the MTU; the draws here come after
/// every other, so the rest of the scenario is as before.
fn fit_inbound_udp(r: &mut Rng, s: &mut Scenario) {
    let mtu = usize::from(s.mtu);
    for item in &mut s.udp {
        let Udp::Inbound {
            v6,
            size,
            fragments: f,
            ..
        } = &mut item.udp
        else {
            continue;
        };
        // IP header, plus the IPv6 Fragment header on a fragment.
        let (whole, piece) = if *v6 { (40, 48) } else { (20, 20) };
        if f.is_none() && whole + 8 + *size > mtu {
            *f = fragments(r, *size);
        }
        if let Some(f) = f.as_mut()
            && piece + f.size > mtu
        {
            f.size = [8, 16, 64, 256, 512, 1000, 1232, 1448]
                .into_iter()
                .filter(|p| piece + p <= mtu)
                .max()
                .unwrap_or(8);
        }
    }
}

impl Scenario {
    /// Whether a connection or a datagram is IPv6, which a link under 1280
    /// octets does not carry (RFC 8200 section 5).
    pub(super) fn any_v6(&self) -> bool {
        self.conns.iter().any(|c| c.v6)
            || self.pings.iter().any(|p| p.v6)
            || self.udp.iter().any(|u| match u.udp {
                Udp::Inbound { v6, .. } | Udp::Outbound { v6, .. } => v6,
            })
    }

    /// What else the stack under test runs, each on a host of its own.
    fn runs_alone(&self) -> impl Iterator<Item = String> {
        let shut = self.shut_window.iter().map(|w| format!("{w:?}"));
        let route = self.withdrawn_route.iter().map(|w| format!("{w:?}"));
        shut.chain(route)
    }

    /// The most TCP sockets a host opens: one per connection, and no fewer
    /// than the other scenarios' hosts have room for.
    #[must_use]
    pub fn tcp_sockets(&self, peer: bool) -> usize {
        let tcp = self.tcp(peer);
        rows(self.conns.len(), tcp.rx_bytes.max(tcp.tx_bytes))
    }

    /// What the TCP sockets of the stack under test, or of the peer, share:
    /// the buffer sizes, one per host ([`generate`]), and the other settings
    /// when every connection has the same, or else their defaults.
    #[must_use]
    pub fn tcp(&self, peer: bool) -> TcpOptions {
        let mut each = self
            .conns
            .iter()
            .map(|c| if peer { c.peer.tcp } else { c.tcp });
        let first = each.next().unwrap_or_default();
        if each.all(|t| t == first) {
            return first;
        }
        TcpOptions {
            rx_bytes: first.rx_bytes,
            tx_bytes: first.tx_bytes,
            ..TcpOptions::default()
        }
    }
}

impl fmt::Display for Scenario {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let c = &self.chaos;
        writeln!(
            f,
            "seed {}{}: link delay {} us, jitter {} us, loss {} ppm, dup {} ppm, hold {} ppm by {} us, until {} us; scripts end at {} us, limit {} us, MTU {}",
            self.seed,
            if self.linux { " (drawn for Linux)" } else { "" },
            c.delay_us,
            c.jitter_us,
            c.loss_ppm,
            c.dup_ppm,
            c.hold_ppm,
            c.hold_us,
            c.until,
            self.finish_at,
            self.limit,
            self.mtu
        )?;
        for (i, k) in self.conns.iter().enumerate() {
            writeln!(
                f,
                "  conn {i}: {} {:?} subject:{} peer:{} open at {} us (peer at {} us), stream seed {}",
                if k.v6 { "IPv6" } else { "IPv4" },
                k.open,
                k.subject_port,
                k.peer_port,
                k.open_at,
                k.peer_at,
                k.seed
            )?;
            writeln!(f, "    subject socket {:?}", k.tcp)?;
            writeln!(
                f,
                "    peer {:?} socket {:?}{}{}",
                k.peer.mode,
                k.peer.tcp,
                k.peer.mss.map(|m| format!(" mss {m}")).unwrap_or_default(),
                if k.peer.close_rst { " close=rst" } else { "" }
            )?;
            if let Some((d, s)) = k.strip {
                writeln!(f, "    SYNs going {d:?} lose options {s:?}")?;
            }
            if !k.extra.is_none() {
                writeln!(f, "    round 11: {:?}", k.extra)?;
            }
            for a in &k.actions {
                writeln!(f, "    {:?}: {:?}", a.when, a.act)?;
            }
        }
        for e in &self.events {
            writeln!(f, "  at {} us: {:?}", e.at, e.net)?;
        }
        if self.dad_conflict {
            writeln!(
                f,
                "  round 14: duplicate address detection answered (the address is a duplicate)"
            )?;
        }
        for u in &self.udp {
            writeln!(f, "  at {} us: UDP {:?}", u.at, u.udp)?;
        }
        for x in &self.strays {
            writeln!(
                f,
                "  at {} us: toward {:?} at conn {}: {:?}",
                x.at, x.toward, x.conn, x.kind
            )?;
        }
        self.runs_alone()
            .try_for_each(|run| writeln!(f, "  on a host of its own: {run}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The largest IP packet an inbound UDP item puts on the link.
    fn largest_packet(u: &Udp) -> Option<usize> {
        let Udp::Inbound {
            v6,
            size,
            fragments,
            ..
        } = u
        else {
            return None;
        };
        Some(match fragments {
            None => (if *v6 { 40 } else { 20 }) + 8 + size,
            Some(f) => (if *v6 { 48 } else { 20 }) + f.size.min(size + 8),
        })
    }

    #[test]
    fn stressed_inbound_udp_fits_the_device_mtu() {
        // Seeds of DST round 6 whose datagrams were longer than the device
        // MTU (6100892: 1,421 octets on 1,280; 6103380: 982 on 1,000), and
        // a range around them.
        let mut checked = 0;
        for seed in [6_100_892, 6_103_380]
            .into_iter()
            .chain(6_100_001..6_101_001)
        {
            let s = stressed(generate(seed, 300, &DrawSettings::from_env()));
            assert!(
                s.mtu >= 1280 || !s.any_v6(),
                "seed {seed}: IPv6 on MTU {}",
                s.mtu
            );
            for u in &s.udp {
                if let Some(len) = largest_packet(&u.udp) {
                    assert!(
                        len <= usize::from(s.mtu),
                        "seed {seed}: {len}-octet packet on MTU {}: {:?}",
                        s.mtu,
                        u.udp
                    );
                    checked += 1;
                }
            }
        }
        assert!(checked > 0);
    }

    #[test]
    fn a_smaller_path_on_ipv4_only_leaves_no_ipv6_connection() {
        let mut changed = 0;
        for seed in 8_000_001..8_003_001 {
            let s = generate(seed, 300, &DrawSettings::from_env());
            let smaller_path = s
                .events
                .iter()
                .any(|e| matches!(e.net, Net::Mtu(_) | Net::Icmp(_, _, Icmp::TooBig(_))));
            let v6 = s.conns.iter().any(|c| c.v6);
            let s = ipv4_when_the_path_shrinks(s);
            if smaller_path && v6 {
                changed += 1;
                assert!(s.conns.iter().all(|c| !c.v6), "seed {seed}");
            }
        }
        assert!(changed > 0);
    }

    #[test]
    fn no_application_writes_more_than_its_segment_cap() {
        // 25: a receive buffer of 4 octets on every socket of the host, and
        // a peer that wrote 1,809,733.
        for seed in 1..2000 {
            for c in generate(seed, 300, &DrawSettings::default()).conns {
                let to_peer = c.tcp.tx_bytes.min(c.peer.tcp.rx_bytes).min(1220) as u64;
                let to_us = c.peer.tcp.tx_bytes.min(c.tcp.rx_bytes).min(1220) as u64;
                let writes: u64 = c
                    .actions
                    .iter()
                    .map(|a| if let Act::Send(n) = a.act { n } else { 0 })
                    .sum();
                assert!(writes <= to_peer * SEGMENT_CAP, "seed {seed}");
                if let Mode::Source(n) | Mode::Duplex(n) | Mode::Trickle(n, _) = c.peer.mode {
                    assert!(n <= to_us * SEGMENT_CAP, "seed {seed}");
                }
            }
        }
    }

    #[test]
    fn a_stream_that_waits_for_every_ack_ends_in_time() {
        // 300018699151: 1,490,000 octets from a send buffer of 298, to a
        // receiver that keeps each ACK for 151 ms.
        let seed = 300_018_699_151;
        let of = |draw: &DrawSettings| generate(seed, 0, draw).conns[1].clone();
        let before = of(&DrawSettings {
            round14: true,
            ..DrawSettings::default()
        });
        assert_eq!(before.peer.mode, Mode::Duplex(1_490_000));
        assert_eq!(before.peer.tcp.tx_bytes, 298);
        let Mode::Duplex(now) = of(&DrawSettings::default()).peer.mode else {
            panic!("another mode");
        };
        assert_eq!(now, 150_000 / 151 * 298);
        // A round 15 seed draws as before.
        for seed in 1..500 {
            let of = |round14, round15| {
                let draw = DrawSettings {
                    round14,
                    round15,
                    ..DrawSettings::default()
                };
                let mut s = generate(seed, 300, &draw);
                s.pings.clear();
                format!("{s:?}")
            };
            assert_eq!(of(true, false), of(false, true), "seed {seed}");
        }
    }

    #[test]
    fn each_host_has_one_buffer_size() {
        // Seeds of many connections, buffers aimed at (round 13's tiny,
        // huge and few-octet reads, round 10's big receive buffers) and not.
        let mut aimed = 0;
        for seed in 11_000_001..11_002_001 {
            let s = generate(seed, 300, &DrawSettings::from_env());
            let drawn = draw_round9(seed, 300, DrawSettings::from_env().stress);
            for peer in [false, true] {
                let sizes = |c: &Conn| {
                    let t = if peer { &c.peer.tcp } else { &c.tcp };
                    (t.rx_bytes, t.tx_bytes)
                };
                let mut all = s.conns.iter().map(sizes);
                let first = all.next();
                assert!(all.all(|x| Some(x) == first), "seed {seed}");
                aimed += usize::from(
                    s.conns.len() > 1
                        && first.is_some_and(|f| drawn.conns.iter().map(sizes).all(|d| d != f)),
                );
            }
        }
        // A size a round aimed at, on a host of several connections, is
        // the host's.
        assert!(aimed > 0);
    }

    /// What round 10 aims at, counted over `scenarios`: [close by state,
    /// abort by state] (index of [`STATES`]), simultaneous closes,
    /// half-closes, long zero windows, keep-alives, big receive buffers,
    /// seeds with 8 or more connections, peers ending with a reset.
    fn aimed_counts(scenarios: &[Scenario]) -> ([[usize; 10]; 2], [usize; 7]) {
        let mut by_state = [[0; 10]; 2];
        let mut n = [0; 7];
        for s in scenarios {
            n[5] += usize::from(s.conns.len() >= 8);
            for c in &s.conns {
                for a in &c.actions {
                    if let When::OnState(st, _) = a.when {
                        let i = STATES.iter().position(|x| *x == st).unwrap();
                        match a.act {
                            Act::Close => by_state[0][i] += 1,
                            Act::Abort => by_state[1][i] += 1,
                            _ => {}
                        }
                    }
                }
                let close_on_established = c.actions.iter().find_map(|a| match a {
                    Action {
                        when: When::OnState(TcpState::Established, d),
                        act: Act::Close,
                    } => Some(*d),
                    _ => None,
                });
                let delay = s.chaos.delay_us.max(1);
                match (c.peer.mode, close_on_established) {
                    (Mode::Idle(ms), Some(d)) if (d - ms as i64 * 1000).abs() <= delay => {
                        n[0] += 1;
                    }
                    (Mode::Duplex(_), Some(_))
                        if c.actions.iter().any(|a| matches!(a.act, Act::Send(_))) =>
                    {
                        n[1] += 1;
                    }
                    _ => {}
                }
                n[2] += c
                    .actions
                    .iter()
                    .filter(|a| matches!(a.act, Act::PauseRead(ms) if ms >= 5_000))
                    .count();
                n[3] += usize::from(c.tcp.keep_alive_ms.is_some());
                n[4] += usize::from(c.tcp.rx_bytes >= 2 << 20);
                n[6] += usize::from(c.peer.close_rst);
            }
        }
        (by_state, n)
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "each round 10 draw and its bounds")]
    fn round_10_draws_raise_what_rounds_5_to_9_drew_least() {
        // Default-profile seeds, each as round 9 drew it and with the
        // round 10 pass.
        let seeds = 10_000_001..10_003_001;
        let mut by_state_total = [[0; 10]; 2];
        let mut after_n = [0; 7];
        let mut r9_n = [0; 7];
        let mut r9_by_state = [[0; 10]; 2];
        for seed in seeds {
            let r9 = draw_round9(seed, 300, DrawSettings::from_env().stress);
            let s = aimed(r9.clone(), DrawSettings::from_env().stress);
            let (b, n) = aimed_counts(std::slice::from_ref(&s));
            let (b9, n9) = aimed_counts(std::slice::from_ref(&r9));
            for k in 0..2 {
                for i in 0..10 {
                    by_state_total[k][i] += b[k][i];
                    r9_by_state[k][i] += b9[k][i];
                }
            }
            for i in 0..7 {
                after_n[i] += n[i];
                r9_n[i] += n9[i];
            }
            // Ports: one pair per connection, all distinct and valid.
            let mut ports: Vec<u16> = s
                .conns
                .iter()
                .flat_map(|c| [c.subject_port, c.peer_port])
                .collect();
            let len = ports.len();
            ports.sort_unstable();
            ports.dedup();
            assert_eq!(ports.len(), len, "seed {seed}: a port used twice");
            if s.conns.iter().any(|c| c.v6) {
                assert!(s.mtu >= 1280, "seed {seed}: IPv6 on MTU {}", s.mtu);
            }
            if s.linux {
                // What the guest does in a few seconds: no long pause, no
                // big buffer, keep-alives of at most 2 s, at most 3 conns.
                assert!(s.conns.len() <= 3, "seed {seed}");
                assert!(
                    s.limit - s.finish_at == r9.limit - r9.finish_at,
                    "seed {seed}"
                );
                for c in &s.conns {
                    assert!(c.tcp.keep_alive_ms.is_none_or(|k| k <= 2000), "seed {seed}");
                    assert!(c.tcp.rx_bytes < 2 << 20, "seed {seed}");
                    assert!(
                        !c.actions
                            .iter()
                            .any(|a| matches!(a.act, Act::PauseRead(ms) if ms > 1000)),
                        "seed {seed}"
                    );
                }
            }
            // A long pause the round 10 pass adds ends before the scripts do.
            for (i, c) in s.conns.iter().enumerate() {
                let drawn = r9.conns.get(i).map_or(0, |c| c.actions.len());
                for a in &c.actions[drawn..] {
                    if let (When::OnState(_, d), Act::PauseRead(ms)) = (a.when, a.act)
                        && ms >= 5_000
                    {
                        assert!(
                            c.open_at + d + ms as i64 * 1000 < s.finish_at,
                            "seed {seed}"
                        );
                    }
                }
            }
            assert!(
                s.conns.iter().filter(|c| c.tcp.rx_bytes >= 2 << 20).count() <= 1,
                "seed {seed}"
            );
        }
        // Every state gets a CLOSE and an ABORT on entering it, at least
        // twice as often as round 9 drew them.
        for k in 0..2 {
            for i in 0..10 {
                assert!(
                    by_state_total[k][i] >= 2 * r9_by_state[k][i].max(1),
                    "{} in {:?}: {} (round 9 {})",
                    ["close", "abort"][k],
                    STATES[i],
                    by_state_total[k][i],
                    r9_by_state[k][i]
                );
            }
        }
        // Simultaneous close, half-close, long zero window, keep-alive, big
        // buffers, many connections, peer reset: each at least 1.5 times
        // round 9's count, and present.
        for i in 0..7 {
            assert!(
                2 * after_n[i] >= 3 * r9_n[i].max(1),
                "aimed count {i}: {} (round 9 {})",
                after_n[i],
                r9_n[i]
            );
        }
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "each round 11 draw and its bounds")]
    fn round_11_draws_cover_each_new_behavior_and_keep_round_10_seeds() {
        // Counts: tiny MSS [In, Out, with TS, without, active, passive,
        // simultaneous], urgent [Out, In, both], TIME-WAIT SYN [In, Out,
        // higher, lower, TSopt], wrap [seq Out, seq In, ts Out, ts In],
        // renege [In, Out], SYN flood.
        let mut mss = [0; 7];
        let mut urgent = [0; 3];
        let mut tw = [0; 5];
        let mut wrap = [0; 4];
        let mut renege = [0; 2];
        let mut flood = 0;
        for seed in 10_000_001..10_003_001 {
            let r10 = aimed(
                draw_round9(seed, 300, DrawSettings::from_env().stress),
                DrawSettings::from_env().stress,
            );
            let s = round11(r10.clone());
            assert_eq!(format!("{:?}", r10.events), format!("{:?}", s.events));
            assert_eq!(r10.conns.len(), s.conns.len());
            let mut ports: Vec<u16> = Vec::new();
            for (i, (a, c)) in r10.conns.iter().zip(&s.conns).enumerate() {
                assert!(a.extra.is_none(), "round 10 draws no round 11 extra");
                ports.extend([c.subject_port, c.peer_port]);
                let e = c.extra;
                if e.is_none() {
                    assert_eq!(format!("{a:?}"), format!("{c:?}"), "seed {seed} conn {i}");
                    continue;
                }
                let set = [
                    e.mss.is_some(),
                    e.urgent.iter().any(Option::is_some),
                    e.time_wait_syn.is_some(),
                    e.wrap.iter().any(Option::is_some),
                    e.renege.is_some(),
                    e.syn_flood.is_some(),
                ];
                assert_eq!(
                    set.iter().filter(|x| **x).count(),
                    1,
                    "one extra a connection"
                );
                assert_ne!(c.open, Open::ClosedPort);
                if let Some((d, v)) = e.mss {
                    assert!((1..=60).contains(&v));
                    mss[usize::from(d == Direction::Out)] += 1;
                    assert_eq!(c.tcp.timestamps, c.peer.tcp.timestamps);
                    mss[if c.tcp.timestamps { 2 } else { 3 }] += 1;
                    mss[match c.open {
                        Open::SubjectConnects => 4,
                        Open::SubjectListens => 5,
                        _ => 6,
                    }] += 1;
                    assert!(c.strip.is_none());
                    for a in &c.actions {
                        if let Act::Send(n) = a.act {
                            assert!(n <= TINY_MSS_OCTETS);
                        }
                    }
                    if let Mode::Source(n) | Mode::Duplex(n) | Mode::Trickle(n, _) = c.peer.mode {
                        assert!(n <= TINY_MSS_OCTETS);
                    }
                }
                match e.urgent {
                    [Some(_), Some(_)] => urgent[2] += 1,
                    [Some(_), None] => urgent[0] += 1,
                    [None, Some(_)] => urgent[1] += 1,
                    [None, None] => {}
                }
                if let Some(t) = e.time_wait_syn {
                    tw[usize::from(t.toward == Direction::Out)] += 1;
                    tw[if t.higher { 2 } else { 3 }] += 1;
                    tw[4] += usize::from(t.timestamps);
                    assert!(t.delta >= 1);
                    assert!(
                        !c.actions.iter().any(|a| a.act == Act::Abort),
                        "nothing aborts before TIME-WAIT"
                    );
                    if t.timestamps {
                        assert!(c.tcp.timestamps && c.peer.tcp.timestamps);
                    }
                }
                for (k, w) in e.wrap.iter().enumerate() {
                    if let Some(w) = w {
                        wrap[k] += usize::from(w.seq_before.is_some());
                        wrap[2 + k] += usize::from(w.ts_before.is_some());
                        if w.ts_before.is_some() {
                            assert!(c.tcp.timestamps && c.peer.tcp.timestamps && c.strip.is_none());
                        }
                    }
                }
                if let Some(r) = e.renege {
                    renege[usize::from(r.toward == Direction::Out)] += 1;
                    assert!((2..=8).contains(&r.nth));
                    assert!(c.strip.is_none());
                }
                if let Some(f) = e.syn_flood {
                    flood += 1;
                    assert_eq!(c.open, Open::SubjectListens);
                    assert!(c.peer_at > c.open_at);
                    assert!((2..=6).contains(&f.count));
                    for k in 0..usize::from(f.count) {
                        ports.push(flood_port(i, k));
                    }
                }
            }
            let n = ports.len();
            ports.sort_unstable();
            ports.dedup();
            assert_eq!(ports.len(), n, "seed {seed}: ports distinct");
        }
        eprintln!(
            "mss {mss:?} urgent {urgent:?} tw {tw:?} wrap {wrap:?} renege {renege:?} flood {flood}"
        );
        for n in mss
            .iter()
            .chain(&urgent)
            .chain(&tw)
            .chain(&wrap)
            .chain(&renege)
        {
            assert!(
                *n >= 30,
                "every new draw at least 30 times in 3,000 seeds: {n}"
            );
        }
        assert!(flood >= 30);
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "each round 12 draw and its bounds")]
    fn round_12_draws_cover_each_new_behavior_and_keep_round_11_seeds() {
        // Counts: open-and-close [idle, in the crossing], storm, MTU in
        // recovery, idle then burst, carry [hbh, destopts, atomic, chain,
        // fragments v6, fragments v4, v4 options], zero window with holes,
        // many listeners.
        let mut open_close = [0; 2];
        let (mut storm, mut mtu, mut idle, mut holes, mut many) = (0, 0, 0, 0, 0);
        let mut carry = [0; 7];
        for seed in 12_000_001..12_003_001 {
            let r11 = round11(aimed(
                draw_round9(seed, 300, DrawSettings::from_env().stress),
                DrawSettings::from_env().stress,
            ));
            let s = round12(r11.clone(), DrawSettings::from_env().stress);
            assert!(s.events.len() >= r11.events.len());
            assert_eq!(
                format!("{:?}", r11.events),
                format!("{:?}", &s.events[..r11.events.len()]),
                "seed {seed}: round 11's events kept"
            );
            let added = &s.events[r11.events.len()..];
            let mut ports: Vec<u16> = Vec::new();
            for (i, a) in r11.conns.iter().enumerate() {
                let c = &s.conns[i];
                ports.extend([c.subject_port, c.peer_port]);
                if !a.extra.is_none() || a.open == Open::ClosedPort {
                    assert_eq!(format!("{a:?}"), format!("{c:?}"), "seed {seed} conn {i}");
                    continue;
                }
                let forged = added
                    .iter()
                    .filter(|e| matches!(e.net, Net::Forge(k, Direction::In, _) if k == i))
                    .count();
                if let Some(how) = c.extra.carry {
                    assert!([1, 2, 3, 5].contains(&how.every));
                    let k = match how.carry {
                        Carry::HopByHop(_) => 0,
                        Carry::DestOpts(_) => 1,
                        Carry::Atomic => 2,
                        Carry::Chain(_) => 3,
                        Carry::Fragments(..) if c.v6 => 4,
                        Carry::Fragments(..) => 5,
                        Carry::V4Options(n, _) => {
                            assert!((1..=10).contains(&n));
                            6
                        }
                        Carry::Overlap(..) => unreachable!("a round 13 carry"),
                        Carry::RouterAlert => unreachable!("a round 14 carry"),
                    };
                    assert_eq!(k <= 4, c.v6, "seed {seed} conn {i}: {how:?} on v6 {}", c.v6);
                    carry[k] += 1;
                } else if forged > 0 {
                    assert!((8..=40).contains(&forged), "seed {seed}: {forged}");
                    assert!(
                        !added
                            .iter()
                            .any(|e| matches!(e.net, Net::Forge(_, _, Forge::RstExact)))
                    );
                    storm += 1;
                } else if c.open == Open::Simultaneous
                    && a.open != Open::Simultaneous
                    && matches!(c.peer.mode, Mode::Idle(_) | Mode::Shut)
                {
                    open_close[usize::from(c.peer.mode == Mode::Shut)] += 1;
                } else if c
                    .actions
                    .iter()
                    .any(|x| matches!(x.act, Act::PauseRead(_)) && !a.actions.contains(x))
                {
                    assert!(!s.linux);
                    holes += 1;
                } else if c.actions.iter().any(|x| {
                    matches!(x.when, When::OnState(TcpState::Established, t) if t >= 300_000)
                        && matches!(x.act, Act::Send(_))
                        && !a.actions.contains(x)
                }) {
                    idle += 1;
                    assert!(s.finish_at >= r11.finish_at);
                } else if format!("{a:?}") != format!("{c:?}") {
                    // The MTU draw: the data sent and an outage of it.
                    assert!(!s.linux, "seed {seed} conn {i}");
                    mtu += 1;
                }
            }
            if s.conns.len() > r11.conns.len() {
                let more = s.conns.len() - r11.conns.len();
                assert!((24..=48).contains(&more), "seed {seed}: {more}");
                assert!(!s.linux);
                many += 1;
                for c in &s.conns[r11.conns.len()..] {
                    assert_eq!(c.open, Open::SubjectListens);
                    ports.extend([c.subject_port, c.peer_port]);
                }
            }
            let n = ports.len();
            ports.sort_unstable();
            ports.dedup();
            assert_eq!(ports.len(), n, "seed {seed}: ports distinct");
            if s.conns.iter().any(|c| c.v6) && !r11.conns.iter().any(|c| c.v6) {
                assert!(s.mtu >= 1280);
            }
        }
        eprintln!(
            "open-close {open_close:?} storm {storm} mtu {mtu} idle {idle} carry {carry:?} holes {holes} many {many}"
        );
        for n in open_close
            .iter()
            .chain(&carry)
            .chain(&[storm, mtu, idle, holes, many])
        {
            assert!(
                *n >= 30,
                "every new draw at least 30 times in 3,000 seeds: {n}"
            );
        }
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "each round 13 draw and its bounds")]
    fn round_13_draws_cover_each_new_behavior_and_keep_round_12_seeds() {
        // Counts, in round13's order: shrink, TSopt stripped, clock step,
        // half-open, zero window for minutes, keep-alive with loss, user
        // timeout, urgent across a wrap, tiny buffers, huge buffers,
        // receiver reading a few octets, overlapping fragments (v4, v6),
        // path MTU 68 or 296; then per scenario: a reordering link,
        // hundreds of connections.
        let mut n = [0usize; 16];
        for seed in 13_500_001..13_503_001 {
            let r12 = round12(
                round11(aimed(
                    draw_round9(seed, 300, DrawSettings::from_env().stress),
                    DrawSettings::from_env().stress,
                )),
                DrawSettings::from_env().stress,
            );
            let s = round13(r12.clone(), DrawSettings::from_env().stress);
            assert_eq!(
                format!("{:?}", r12.events),
                format!("{:?}", &s.events[..r12.events.len()]),
                "seed {seed}: round 12's events kept"
            );
            let added = &s.events[r12.events.len()..];
            for (i, a) in r12.conns.iter().enumerate() {
                let c = &s.conns[i];
                if !a.extra.is_none() || a.open == Open::ClosedPort {
                    assert_eq!(format!("{a:?}"), format!("{c:?}"), "seed {seed} conn {i}");
                    continue;
                }
                let new_action = |f: &dyn Fn(&Action) -> bool| {
                    c.actions.iter().any(|x| f(x) && !a.actions.contains(x))
                };
                if let Some(sh) = c.extra.shrink {
                    assert!((1..=30).contains(&sh.from) && (1..=40).contains(&sh.count));
                    n[0] += 1;
                } else if let Some(every) = c.extra.ts_strip {
                    assert!(
                        c.tcp.timestamps && c.peer.tcp.timestamps && [2, 3, 5, 8].contains(&every)
                    );
                    n[1] += 1;
                } else if let Some(j) = c.extra.ts_jump {
                    assert!(j.by > 0 && j.by < 1 << 31, "seed {seed}: {j:?}");
                    assert!(c.tcp.timestamps && c.peer.tcp.timestamps);
                    n[2] += 1;
                } else if let Some(hold) = c.extra.rst_hold_us {
                    assert_eq!(c.peer.mode, Mode::Rst);
                    assert!(s.finish_at >= opened_at(c) + hold);
                    n[3] += 1;
                } else if matches!(c.peer.mode, Mode::Hold(ms) if ms >= 60_000) {
                    assert!(!s.linux);
                    let lose = c.extra.lose.expect("the probes lost");
                    assert!(lose.way == Some(Direction::Out) && lose.count >= 3);
                    assert!(
                        i64::from(lose.count) * lose.len_us <= 80_000_000
                            && lose.gap_us >= 1_000_000
                    );
                    n[4] += 1;
                } else if c.extra.lose.is_some() && matches!(c.peer.mode, Mode::Idle(_)) {
                    assert!(c.tcp.keep_alive_ms.is_some());
                    n[5] += 1;
                } else if new_action(&|x| matches!(x.act, Act::Set(TcpSetting::Timeout(Some(_))))) {
                    assert_eq!(c.extra.lose.map(|l| l.count), Some(1));
                    n[6] += 1;
                } else if c.extra.urgent.iter().flatten().count() > 0 {
                    for k in 0..2 {
                        assert_eq!(c.extra.urgent[k].is_some(), c.extra.wrap[k].is_some());
                    }
                    n[7] += 1;
                } else if c.tcp.rx_bytes < 64 && c.tcp.rx_bytes != a.tcp.rx_bytes {
                    assert!(!s.linux && c.tcp.tx_bytes < 64);
                    n[8] += 1;
                } else if c.tcp.rx_bytes >= 16 << 20 && c.tcp.rx_bytes != a.tcp.rx_bytes {
                    assert!(!s.linux);
                    n[9] += 1;
                } else if new_action(&|x| matches!(x.act, Act::ReadChunk(k) if k <= 64)) {
                    assert!(!s.linux);
                    n[10] += 1;
                } else if let Some(Carried {
                    carry: Carry::Overlap(_, same),
                    ..
                }) = c.extra.carry
                {
                    assert!(
                        c.v6 || same,
                        "seed {seed}: IPv4 overlaps carry the same octets"
                    );
                    n[11 + usize::from(c.v6)] += 1;
                } else if format!("{a:?}") != format!("{c:?}") {
                    assert!(!s.linux, "seed {seed} conn {i}");
                    assert!(
                        added.iter().any(|e| matches!(e.net, Net::Mtu(68 | 296))),
                        "seed {seed} conn {i}"
                    );
                    assert!(!s.conns.iter().any(|c| c.v6));
                    n[13] += 1;
                }
            }
            if s.chaos != r12.chaos {
                assert!(!s.linux && s.chaos.jitter_us >= 20_000 && s.chaos.dup_ppm >= 100_000);
                n[14] += 1;
            }
            if s.conns.len() > r12.conns.len() {
                let more = s.conns.len() - r12.conns.len();
                assert!((100..=200).contains(&more), "seed {seed}: {more}");
                assert!(!s.linux);
                let mut ports: Vec<u16> = s
                    .conns
                    .iter()
                    .flat_map(|c| [c.subject_port, c.peer_port])
                    .collect();
                let all = ports.len();
                ports.sort_unstable();
                ports.dedup();
                assert_eq!(ports.len(), all, "seed {seed}: ports distinct");
                n[15] += 1;
            }
        }
        eprintln!("round 13 draws {n:?}");
        for (k, count) in n.iter().enumerate() {
            let least = if k >= 13 { 10 } else { 30 };
            assert!(*count >= least, "draw {k}: {count} in 3,000 seeds");
        }
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "one block per round 14 draw")]
    fn round_14_draws_cover_each_new_behavior_and_keep_round_13_seeds() {
        // Counts, in round14's order: Router Alert (IPv4, IPv6), small
        // writes with Nagle on; then per scenario: datagrams addressed
        // elsewhere, a held reassembly, UDP over a fallen path MTU, a
        // duplicate address.
        let mut n = [0usize; 7];
        for seed in 14_500_001..14_503_001 {
            let r12 = round12(
                round11(aimed(
                    draw_round9(seed, 300, DrawSettings::from_env().stress),
                    DrawSettings::from_env().stress,
                )),
                DrawSettings::from_env().stress,
            );
            let r13 = round13(r12.clone(), DrawSettings::from_env().stress);
            let s = round14(&r12, r13.clone());
            assert_eq!(
                format!("{:?}", r13.events),
                format!("{:?}", &s.events[..r13.events.len()]),
                "seed {seed}: round 13's events kept"
            );
            assert_eq!(
                format!("{:?}", r13.udp),
                format!("{:?}", &s.udp[..r13.udp.len()]),
                "seed {seed}: round 13's UDP kept"
            );
            assert_eq!(s.conns.len(), r13.conns.len());
            for (i, c) in s.conns.iter().enumerate() {
                let a = &r13.conns[i];
                if format!("{a:?}") == format!("{c:?}") {
                    continue;
                }
                assert!(
                    i < r12.conns.len() && format!("{a:?}") == format!("{:?}", r12.conns[i]),
                    "seed {seed} conn {i}: round 13 left it alone"
                );
                if let Some(Carried {
                    carry: Carry::RouterAlert,
                    every,
                }) = c.extra.carry
                {
                    assert!([1, 2, 3].contains(&every));
                    n[usize::from(c.v6)] += 1;
                } else {
                    assert!(!s.linux && c.tcp.nagle && c.peer.mode == Mode::Sink);
                    let small = c
                        .actions
                        .iter()
                        .filter(|x| matches!(x.act, Act::Send(k) if k <= 300))
                        .count();
                    assert!(small >= 10, "seed {seed} conn {i}");
                    n[2] += 1;
                }
            }
            let added = &s.udp[r13.udp.len()..];
            if added
                .iter()
                .any(|u| matches!(u.udp, Udp::Inbound { to, .. } if to != To::Own))
            {
                assert!(!s.linux);
                n[3] += 1;
            }
            if let Some(k) = added.iter().position(|u| {
                matches!(u.udp, Udp::Inbound { fragments: Some(f), .. } if f.missing.is_some_and(|m| m >= 1))
            }) {
                let hold = added.get(k + 1).expect("the datagram that holds the run");
                assert_eq!(hold.at, added[k].at + HELD_REASSEMBLY_US);
                n[4] += 1;
            }
            if s.events.len() > r13.events.len() {
                assert!(matches!(s.events.last().map(|e| e.net), Some(Net::Mtu(_))));
                assert_eq!(
                    added
                        .iter()
                        .filter(|u| matches!(u.udp, Udp::Outbound { .. }))
                        .count(),
                    3
                );
                n[5] += 1;
            }
            if s.dad_conflict {
                assert!(!s.linux);
                n[6] += 1;
            }
        }
        eprintln!("round 14 draws {n:?}");
        for (k, count) in n.iter().enumerate() {
            let least = if k >= 3 { 10 } else { 30 };
            assert!(*count >= least, "draw {k}: {count} in 3,000 seeds");
        }
    }

    #[test]
    fn default_draws_cover_mtus_many_connections_and_small_buffers() {
        // Round 8's knobs, in-process seeds of the default profile: device
        // MTUs other than 1500 (inbound UDP fitted to them), many
        // connections, small receive buffers; none of it on Linux seeds.
        let (mut mtus, mut many, mut small) = (std::collections::BTreeSet::new(), 0, 0);
        for seed in 8_000_001..8_003_001 {
            let s = generate(seed, 300, &DrawSettings::from_env());
            if s.linux {
                assert_eq!(s.mtu, 1500, "seed {seed}");
                assert!(s.conns.len() <= 3, "seed {seed}");
                continue;
            }
            mtus.insert(s.mtu);
            many += usize::from(s.conns.len() >= 8);
            small += s.conns.iter().filter(|c| c.tcp.rx_bytes < 256).count();
            if s.conns.iter().any(|c| c.v6) {
                assert!(s.mtu >= 1280, "seed {seed}: IPv6 on MTU {}", s.mtu);
            }
            for u in &s.udp {
                if let Some(len) = largest_packet(&u.udp) {
                    assert!(len <= usize::from(s.mtu), "seed {seed}: {len} on {}", s.mtu);
                }
            }
        }
        assert_eq!(
            mtus.into_iter().collect::<Vec<_>>(),
            vec![576, 1000, 1280, 1500, 9000]
        );
        assert!(many > 0 && small > 0, "many {many}, small {small}");
    }
}
