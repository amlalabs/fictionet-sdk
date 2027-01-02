//! One connection's variables (RFC 9293 section 3.3.1, the TCB), its
//! buffers and its timers.

use fictionet_core::rtt::{Tcp as Estimator, TcpConfig};
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_proto_tcp::segment::{self, Network};

use crate::assemble::{Run, Runs};
#[cfg(feature = "cubic")]
use crate::congestion::Cubic;
use crate::congestion::{Algorithm, Congestion};
use crate::flight::Flight;
use crate::memory::RowMemory;
use crate::ring::Ring;
use crate::seq::{CYCLE, FAR, max64, min64, sub0};
use crate::user::CallError;

/// The connection states of RFC 9293 section 3.3.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// No connection.
    Closed,
    /// Waiting for a connection request.
    Listen,
    /// A connection request sent.
    SynSent,
    /// A connection request received and answered.
    SynReceived,
    /// Open.
    Established,
    /// Closed by this end, the FIN not yet acknowledged.
    FinWait1,
    /// Closed by this end and acknowledged.
    FinWait2,
    /// Closed by the peer.
    CloseWait,
    /// Closed by both ends at once.
    Closing,
    /// Closed by the peer, then by this end.
    LastAck,
    /// Waiting out old segments.
    TimeWait,
}

/// How a connection was opened (RFC 9293 section 3.10.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opened {
    /// By an active OPEN.
    Active,
    /// By a passive OPEN: a reset in SYN-RECEIVED returns it to LISTEN
    /// (section 3.10.7.4, second check).
    Passive,
}

/// Whether the connection's ISS is still to be chosen (RFC 9293 section
/// 3.4.1): a dialling end's when its first SYN is built, a listener's when
/// it takes the peer's SYN (section 3.10.7.2), so the ISN is the clock's at
/// that time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Isn {
    /// Still to be chosen.
    Due,
    /// Chosen.
    Seated,
}

/// Where this end's FIN stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fin {
    /// No CLOSE yet.
    None,
    /// CLOSE called: the FIN goes after the queued text (section 3.10.4).
    Queued,
    /// The FIN went at this position (SND.NXT before it).
    Sent(u64),
}

/// Whether a timestamp option was agreed (RFC 7323 section 3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stamps {
    /// Not agreed: no segment carries one.
    Off,
    /// Agreed: every segment carries one.
    On,
}

/// The current active SYN's Timestamps offer after a future setting changed.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SynTimestampOffer {
    /// The current handshake still uses the row's future setting.
    Current,
    /// The transmitted SYN did not offer Timestamps.
    Off,
    /// The transmitted SYN offered Timestamps.
    On,
}

/// The first SYN,ACK crossing this end's SYN in a simultaneous open.
///
/// RFC 9293 section 3.5, figure 7. Only the first one counts, and only for
/// ECN (RFC 3168 section 6.1.1): the peer's initial SYN decides Window
/// Scale and Timestamps, as Linux's `tcp_parse_options` does
/// (rfc/tcp/DEVIATIONS.md).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Crossing {
    /// None awaited: no simultaneous open, or its first crossed SYN,ACK
    /// has come.
    Settled,
    /// The first crossed SYN,ACK is still to come.
    Awaited,
    /// The segment being taken is the first crossed SYN,ACK: its ECN
    /// setting is taken before its arrival ends (`crossing_syn_ack`).
    Arrived,
}

/// Whether the SYN,ACK answering a crossing SYN is still to go.
///
/// The first SYN,ACK after a SYN taken in SYN-SENT goes whatever R2 says
/// (RFC 9293 section 3.10.7.3; R2 counts transmissions of the same segment,
/// section 3.8.3 (c)), as Linux's `tcp_send_synack` does. The R2 limit is
/// applied at the next timer expiry.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirstSynAck {
    /// No SYN,ACK owed for a crossing SYN, or it has gone.
    Gone,
    /// A crossing SYN was taken in SYN-SENT after our SYN went; no SYN,ACK
    /// has gone since.
    Owed,
}

/// Whether small segments wait while data is unacknowledged (RFC 9293
/// section 3.7.4, Nagle).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nagle {
    /// They wait.
    On,
    /// They go at once.
    Off,
}

/// The two ends of a connection: the IP addresses as the pseudo-header of
/// a segment this end sends reads them (local source, remote destination),
/// and the ports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ends {
    /// The addresses, local first.
    pub(crate) network: Network,
    /// The local port.
    pub(crate) local_port: u16,
    /// The remote port.
    pub(crate) remote_port: u16,
}

/// The local address a row in LISTEN takes connections for (RFC 9293
/// section 3.9.1.1, OPEN's "local IP address", MUST-43).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    /// Every local address.
    Any,
    /// This IPv4 address alone.
    V4(u32),
    /// This IPv6 address alone.
    V6(u128),
}

/// Equality on `Option<u8>` without `Option::eq`, so Aeneas translates with
/// zero axioms.
#[must_use]
pub const fn opt_u8_eq(a: Option<u8>, b: Option<u8>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

/// The reset an ABORT owes (RFC 9293 section 3.10.5,
/// `<SEQ=SND.NXT><CTL=RST>`), held by the row until the host sends it, so
/// a row opened again before then still sends it.
#[derive(Clone, Copy, Debug)]
pub enum Reset {
    /// None owed.
    None,
    /// Owed to the connection with these ends, at this sequence number.
    Owed {
        /// The aborted connection's ends.
        ends: Ends,
        /// Its SND.NXT.
        seq: u32,
        /// Per-connection Diffserv / TOS octet (RFC 9293 MUST-48).
        tos: u8,
        /// Per-connection IP TTL / Hop Limit (RFC 9293 MUST-49).
        hop_limit: Option<u8>,
        /// Whether the reset carries an RFC 7323 Timestamps option.
        ts_present: bool,
        /// `TSval` carried when `ts_present` is true.
        ts_val: u32,
        /// `TSecr` carried when `ts_present` is true.
        ts_ecr: u32,
    },
}

impl PartialEq for Reset {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::None, Self::None) => true,
            (
                Self::Owed {
                    ends: e1,
                    seq: s1,
                    tos: t1,
                    hop_limit: h1,
                    ts_present: p1,
                    ts_val: v1,
                    ts_ecr: r1,
                },
                Self::Owed {
                    ends: e2,
                    seq: s2,
                    tos: t2,
                    hop_limit: h2,
                    ts_present: p2,
                    ts_val: v2,
                    ts_ecr: r2,
                },
            ) => {
                (*e1 == *e2)
                    & (*s1 == *s2)
                    & (*t1 == *t2)
                    & opt_u8_eq(*h1, *h2)
                    & (*p1 == *p2)
                    & (*v1 == *v2)
                    & (*r1 == *r2)
            }
            _ => false,
        }
    }
}

impl Eq for Reset {}

/// Whether a keep-alive is owed now (section 3.8.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeepAlive {
    /// None owed.
    No,
    /// One owed.
    Owed,
}

/// Whether the persist timer ran out in a closed window and its probe is
/// still to go (section 3.8.6.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Probe {
    /// None owed.
    No,
    /// One owed. An owed acknowledgment goes before it.
    Owed,
    /// One owed, and an acknowledgment went before it: it goes next.
    Next,
}

/// Whether an acknowledgment arrived since the last zero-window probe went
/// (section 3.8.6.1, MUST-37).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answered {
    /// None arrived.
    No,
    /// One arrived.
    Yes,
}

/// Whether a partial ACK (RFC 6582 section 3.2 step 3) arrived in the
/// current fast-recovery episode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartialAck {
    /// None yet.
    NotYet,
    /// At least one.
    Seen,
}

/// Whether a segment sent before is owed again now, ahead of new text
/// (RFC 5681 section 3.2, RFC 6582 section 3.2, RFC 6675 section 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resend {
    /// No.
    No,
    /// The first unacknowledged segment: fast retransmit (RFC 5681 section
    /// 3.2, step 3), or a partial acknowledgment without SACK (RFC 6582
    /// section 3.2, step 3).
    First,
    /// The segments the SACK scoreboard shows lost, while the pipe has
    /// room (RFC 6675 section 5, step C).
    Lost,
}

/// Whether a row keeps its idle timer: keep-alives or the user timeout are
/// on (`alive.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Idle {
    /// Neither is on.
    Off,
    /// One or both are on.
    On,
}

/// The connection's deadlines, each a time or `FAR`, and the earliest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timers {
    /// The retransmission timer (RFC 6298 section 5).
    pub(crate) retransmit: u64,
    /// The persist timer (RFC 9293 section 3.8.6.1).
    pub(crate) persist: u64,
    /// The TIME-WAIT timer or an orphan's FIN-WAIT-2 deadline.
    pub(crate) time_wait: u64,
    /// A delayed acknowledgment is due (section 3.8.6.3).
    pub(crate) ack: u64,
    /// The next keep-alive is due (section 3.8.4) or the user timeout
    /// expires (section 3.9.1.1), whichever is first (`alive.rs`).
    pub(crate) idle: u64,
    /// The earliest of the five.
    pub(crate) wake: u64,
}

impl Timers {
    /// No timer running.
    pub(crate) const NONE: Self = Self {
        retransmit: FAR,
        persist: FAR,
        time_wait: FAR,
        ack: FAR,
        idle: FAR,
        wake: FAR,
    };

    /// The earliest deadline, worked out again.
    pub(crate) const fn settle(&mut self) {
        let first = min64(self.retransmit, self.persist);
        let second = min64(self.time_wait, self.ack);
        self.wake = min64(min64(first, second), self.idle);
    }

    /// The earliest deadline of a connection whose segment the layer below put
    /// off at `now`. A persist timer that is over has done its work: what
    /// waited for it waits for that layer, and the retransmission timer runs
    /// for it.
    pub(crate) const fn after_put_off(&self, now: u64) -> u64 {
        if self.persist > now {
            return self.wake;
        }
        let others = min64(self.time_wait, self.ack);
        min64(min64(self.retransmit, others), self.idle)
    }
}

/// Whether SACK was negotiated in the handshake (RFC 2018 section 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sack {
    /// Not agreed.
    Off,
    /// Agreed: SACK blocks may be sent and acted upon.
    On,
}

/// Whether ECN was negotiated in the handshake (RFC 3168 section 6.1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ecn {
    /// Not agreed.
    Off,
    /// Agreed: ECT(0), ECE and CWR are active.
    On,
}

/// A pending connection-close report for the application (RFC 9293 section
/// 3.6 MUST-12, section 3.10.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CloseReport {
    /// None pending.
    None,
    /// Closed normally via FIN handshake or TIME-WAIT completion.
    Normal,
    /// Aborted via peer RST or R2 timeout.
    Aborted,
    /// Refused: a peer RST in SYN-RECEIVED reached from SYN-SENT (RFC 9293
    /// §3.10.7.4).
    Refused,
    /// Aborted via user timeout (RFC 9293 §3.10.8).
    UserTimeout,
    /// Queued SENDs answered with "error: closing" on CLOSE in SYN-SENT.
    Closing,
}

/// A pending soft ICMP error report for the application (RFC 9293 section
/// 3.9.1.8 MUST-47).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IcmpReport {
    /// Whether an ICMP report is pending.
    pub(crate) active: bool,
    /// Whether it came in `ICMPv6`.
    pub(crate) ipv6: bool,
    /// ICMP Type field.
    pub(crate) kind: u8,
    /// ICMP Code field.
    pub(crate) code: u8,
}

impl IcmpReport {
    /// No pending ICMP report.
    pub(crate) const NONE: Self = Self {
        active: false,
        ipv6: false,
        kind: 0,
        code: 0,
    };
}

/// What TCP tells the application asynchronously via `pull` (RFC 9293
/// sections 3.6, 3.8.3, 3.8.5, 3.9.1.8, 3.10.4, 3.10.8; `TcpProtoSpec.Report`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Report {
    /// Normal close (FIN handshake or TIME-WAIT completion; MUST-12).
    ClosedNormally,
    /// Aborted (peer RST or R2 timeout; MUST-12).
    Aborted,
    /// "connection refused": a peer RST in SYN-RECEIVED reached from
    /// SYN-SENT (RFC 9293 §3.10.7.4).
    Refused,
    /// Aborted due to user timeout (RFC 9293 §3.10.8).
    UserTimeout,
    /// "error: closing" for queued SENDs on CLOSE in SYN-SENT (§3.10.4).
    Closing,
    /// Soft ICMP error arrived (MUST-47).
    Icmp {
        /// `ICMPv6` when true, IPv4 ICMP when false.
        ipv6: bool,
        /// ICMP Type.
        kind: u8,
        /// ICMP Code.
        code: u8,
    },
    /// Excessive retransmissions reached R1 (MUST-20, MUST-47).
    ExcessiveRetransmission,
    /// Urgent pointer arrived or advanced (MUST-32, MUST-33).
    Urgent {
        /// Octets of urgent data remaining to be read.
        remaining: u64,
    },
    /// A reset returned a passively opened connection to LISTEN (RFC 9293
    /// section 3.10.7.4) after SEND had queued octets for it (section
    /// 3.10.2): they went with that connection, unsent. The listener stays
    /// open.
    Abandoned {
        /// Octets dropped so, over every such connection since the last
        /// report of this kind.
        octets: u64,
    },
}

/// The sending side: SND.UNA, SND.NXT, the highest position sent, the send
/// window and its update variables (section 3.10.7.4). SYN and FIN each
/// take a position.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Sending {
    /// ISS, lifted.
    pub(crate) iss: u64,
    /// SND.UNA, lifted.
    pub(crate) una: u64,
    /// SND.NXT, lifted.
    pub(crate) next: u64,
    /// The highest position sent: SND.NXT goes back to SND.UNA on a
    /// retransmission timeout, and comes up again to here.
    pub(crate) max: u64,
    /// The octets from SND.UNA to the right edge of the last window taken
    /// (scaled): SND.WND, less what an older segment acknowledged since.
    pub(crate) window: u64,
    /// SND.WL1, lifted on the receiving side.
    pub(crate) wl1: u64,
    /// SND.WL2, lifted on the sending side.
    pub(crate) wl2: u64,
    /// The largest window the peer offered (RFC 5961 section 5.2).
    pub(crate) max_window: u64,
    /// SND.WND as last taken, in octets (scaled): an offset from SND.UNA,
    /// which an older segment that acknowledges data moves with it
    /// (section 3.10.7.4).
    pub(crate) taken: u64,
    /// The highest right edge the peer has offered since our SYN went,
    /// lifted. No octet goes at or past it (RFC 7323 section 2.4).
    pub(crate) edge: u64,
    /// This end's FIN.
    pub(crate) fin: Fin,
}

/// Cold sending-side state (RFC 9293 urgent pointer, RFC 2018 / 6675 SACK
/// scoreboard), kept at the tail of `Conn` off the bulk cache lines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SendCold {
    /// SND.UP, lifted (RFC 9293 section 3.8.5, 3.10.2).
    pub(crate) urgent: u64,
    /// Whether urgent data is outstanding (`SND.UP` active).
    pub(crate) urgent_active: bool,
    /// One past `HighRxt`, "the highest sequence number which has been
    /// retransmitted during the current loss recovery phase" (RFC 6675
    /// section 2).
    pub(crate) rxt: u64,
    /// The octets the pipe leaves for lost segments to go again: ssthresh
    /// less the pipe at the last ACK, less what went again since (RFC 6675
    /// section 5, steps C and C.4).
    pub(crate) room: u64,
    /// Start of the window following the previous loss episode (RFC 5681
    /// section 4.3, `PrevLossWindow.start`).
    pub(crate) prev_loss_start: u64,
    /// End of the window following the previous loss episode (`0` when no
    /// prior loss window is active; RFC 5681 section 4.3).
    pub(crate) prev_loss_end: u64,
    /// `FlightSize` recorded when the current fast-recovery episode started.
    pub(crate) loss_flight: u64,
    /// Octets retransmitted during SACK recovery since the last ACK updated
    /// `congestion.cwnd` (RFC 6675 section 5 step C.4 pipe growth kept separate
    /// from `congestion.cwnd` so ECN does not see a spurious cwnd drop).
    pub(crate) sack_resent: u64,
    /// Per-RTT segment budget for the current fast-recovery episode
    /// (`e.segments / 2`, RFC 5681 section 4.3).
    pub(crate) ep_seg_budget: u64,
    /// Occupying segments transmitted in the current fast-recovery RTT round.
    pub(crate) ep_seg_sent: u64,
    /// Octets released by Limited Transmit before fast recovery.
    pub(crate) limited_sent: u64,
    /// New segments still allowed by the first two duplicate ACKs.
    pub(crate) limited_credit: u8,
    /// RFC 6675 section 2/5 `DupAcks` (capped at 3): incoming ACKs carrying
    /// new SACK octets above SND.UNA since the last advancing ACK or timeout,
    /// while outside fast recovery.
    pub(crate) sack_dups: u8,
    /// Segments of new text sent while SND.UNA = ISS + 1, before any ACK of
    /// new data: the initial window's segment count (RFC 5681 section 3.1).
    pub(crate) iw_sent: u64,
    /// Start of the last occupying segment sent in fast recovery. An ACK
    /// that acknowledges it, cumulatively or by a SACK block, is one RTT
    /// after every segment of the round: `ep_seg_sent` resets for the next.
    pub(crate) ep_last_seq: u64,
    /// An ACK that covers the round's last segment ends the round only at or
    /// after this time: the latest, over every round segment sent so far, of
    /// its send time plus the minimum RTT observed when it went (an ACK sooner
    /// than that answers an earlier transmission, not this round). A running
    /// maximum, never cleared: an earlier round's value is already passed or
    /// only makes a later round last longer.
    pub(crate) ep_min_until: u64,
    /// With SACK, the round ends at the first ACK at or after this time: the
    /// latest, over every round segment sent so far, of its send time plus
    /// the smoothed RTT as it stood then. A later, smaller sample does not
    /// shorten the round. A running maximum, never cleared.
    pub(crate) ep_round_until: u64,
    /// The timer's contiguous retransmissions. They start past SND.UNA when
    /// only the octet there went into a closed window, which counts as a
    /// probe, and the rest when the window opened.
    pub(crate) timer_resent: Run,
    /// Whether this fast-recovery episode has had a partial ACK: without
    /// SACK, new text then waits so the budget goes to the repairs.
    pub(crate) ep_partial: PartialAck,
    /// Lowest raw path MSS (IP MTU minus IP+TCP fixed headers, before TCP
    /// options) learned via ICMP Fragmentation Needed / Packet Too Big, or
    /// `FAR` if none has been recorded (RFC 1191 / RFC 7323 §4.2, H5).
    pub(crate) path_mss: u64,
    /// Largest data segment sent since the flight last became empty.
    /// This bounds the size of every outstanding segment after PMTU changes.
    pub(crate) largest_flight_segment: u64,
    /// Millisecond timestamp of `ts_bytes` accounting for RFC 7323 §5.4
    /// `< 2^31` bytes/ms Timestamp wrap bound (`TsClockOk`).
    pub(crate) ts_bytes_at: u64,
    /// Payload octets transmitted at `ts_bytes_at` while `Stamps::On`
    /// (capped strictly below `2^31` per millisecond).
    pub(crate) ts_bytes: u32,
    /// Per-connection timestamp clock offset (RFC 7323 section 7.1).
    pub(crate) ts_offset: u32,
    /// The first active SYN's offer, if the future setting has changed.
    pub(crate) active_ts_offer: SynTimestampOffer,
    /// The first SYN,ACK crossing this end's SYN.
    pub(crate) crossing: Crossing,
    /// Whether the SYN,ACK answering a crossing SYN is still to go.
    pub(crate) first_syn_ack: FirstSynAck,
}

impl SendCold {
    /// Empty cold send state.
    pub(crate) const EMPTY: Self = Self {
        urgent: CYCLE,
        urgent_active: false,
        rxt: 0,
        room: 0,
        prev_loss_start: 0,
        prev_loss_end: 0,
        loss_flight: 0,
        sack_resent: 0,
        ep_seg_budget: 0,
        ep_seg_sent: 0,
        limited_sent: 0,
        limited_credit: 0,
        sack_dups: 0,
        iw_sent: 0,
        ep_last_seq: 0,
        ep_min_until: 0,
        ep_round_until: 0,
        timer_resent: Run::EMPTY,
        ep_partial: PartialAck::NotYet,
        path_mss: FAR,
        largest_flight_segment: 0,
        ts_bytes_at: 0,
        ts_bytes: 0,
        ts_offset: 0,
        active_ts_offer: SynTimestampOffer::Current,
        crossing: Crossing::Settled,
        first_syn_ack: FirstSynAck::Gone,
    };
}

/// The receiving side: IRS, RCV.NXT, the last window edge and urgent state.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Receiving {
    /// RCV.NXT, lifted.
    pub(crate) next: u64,
    /// RCV.NXT + RCV.WND as last offered: the window never shrinks
    /// (section 3.8.6.2.2).
    pub(crate) edge: u64,
    /// IRS, lifted.
    pub(crate) irs: u64,
    /// RCV.UP, lifted (section 3.8.5).
    pub(crate) urgent: u64,
    /// Segments of text taken since the last acknowledgment sent (RFC 9293
    /// section 3.8.6.3: an ACK for at least every second one).
    pub(crate) unacknowledged: u8,
    /// The peer's FIN came: RCV.NXT is past it.
    pub(crate) fin: bool,
}

/// Cold receiving-side state (urgent signaling and SACK trigger block index),
/// kept at the tail of `Conn` off the bulk cache lines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecvCold {
    /// The lifted position up to which the application has consumed data.
    pub(crate) consumed: u64,
    /// Whether the application has been signaled for the current urgent span.
    pub(crate) urgent_signaled: bool,
    /// Index in `early` of the most recently inserted/merged run, for RFC
    /// 2018 section 4 first-SACK-block ordering.
    pub(crate) early_last: usize,
    /// Host time (ms) when `ts_recent` was last recorded (RFC 7323 section 5.5).
    pub(crate) ts_recent_at: u64,
    /// Lifted start positions of the most recently reported first SACK blocks,
    /// newest first (RFC 2018 section 4).
    pub(crate) sack_recent: [u64; 4],
    /// Number of valid entries in `sack_recent` (`0..=4`).
    pub(crate) sack_recent_len: usize,
    /// Lifted position of a FIN that came ahead of RCV.NXT right after
    /// held text, taken when the held text joins up to it (RFC 9293
    /// section 3.10.7.4, SHLD-31); `FAR` when none.
    pub(crate) early_fin: u64,
    /// Time of the last unpaced invalid ACK or challenge attempt.
    pub(crate) invalid_ack_at: u64,
}

impl RecvCold {
    /// Empty cold receive state.
    pub(crate) const EMPTY: Self = Self {
        consumed: CYCLE,
        urgent_signaled: false,
        early_last: 0,
        ts_recent_at: 0,
        sack_recent: [0; 4],
        sack_recent_len: 0,
        early_fin: FAR,
        invalid_ack_at: FAR,
    };
}

/// Whether window scaling was agreed (RFC 7323 section 2.2): both sides
/// sent the Window Scale option in their SYNs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scaling {
    /// Not agreed: both shifts are zero.
    Off,
    /// Agreed.
    On,
}

/// What this end agreed with the peer in the handshake.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Agreed {
    /// Eff.snd.MSS (RFC 9293 section 3.7.1).
    pub(crate) send_mss: u64,
    /// The MSS this end offers.
    pub(crate) receive_mss: u64,
    /// The shift applied to the peer's window field (RFC 7323 section 2.3).
    pub(crate) send_shift: u8,
    /// The shift this end applies to its own window field.
    pub(crate) receive_shift: u8,
    /// Timestamps.
    pub(crate) stamps: Stamps,
    /// Window scaling.
    pub(crate) scaling: Scaling,
    /// Selective Acknowledgment (RFC 2018).
    pub(crate) sack: Sack,
    /// Explicit Congestion Notification (RFC 3168).
    pub(crate) ecn: Ecn,
}

/// Whether the first occupying segment is still waiting for the link.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirstHandoff {
    /// No first-segment handoff is pending below TCP.
    None,
    /// The first segment has a retry timer but still awaits its first send.
    Deferred,
}

/// R1/R2 retransmission thresholds and negative advice state (RFC 9293
/// section 3.8.3, MUST-20..23).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetransLimits {
    /// R2 retransmission threshold for SYN in milliseconds; at least 180,000
    /// ms (MUST-23).
    pub(crate) r2_syn_ms: u64,
    /// Wire stall origin for the current SND.UNA.
    /// With nothing outstanding and the peer's window closed: since when both
    /// hold, from which the first zero-window probe waits (RFC 9293 section
    /// 3.8.6.1).
    pub(crate) una_since: u64,
    /// Retry stall origin for R1, R2 and the user timeout. It can start at a lower-layer deferral.
    /// Text put off so that then no longer fits the window waits for its
    /// override timeout from here (section 3.8.6.2.1).
    pub(crate) retry_since: u64,
    /// Time of the first unanswered probe, or transmission of SND.UNA, since
    /// the last processed ACK while `send.window == 0`, or `FAR` if none (RFC
    /// 9293 section 3.8.6.1 MUST-37, `probeTransmissions`). R2 and the user
    /// timeout run from it then.
    pub(crate) probe_since: u64,
    /// Retransmission timeouts of the current SND.UNA or unanswered
    /// zero-window probe. R1 is reached at [`R1_RETRANSMISSIONS`]
    /// (MUST-20, SHLD-10).
    pub(crate) retransmissions: u8,
    /// The first occupying segment of this stall still awaits its first send.
    pub(crate) first_handoff: FirstHandoff,
    /// Whether R1 negative advice was already raised for the current SND.UNA.
    pub(crate) r1_advised: bool,
    /// Whether text or a FIN went again as a probe of the closed window
    /// (`probesAnswered`).
    pub(crate) probe_seen: bool,
    /// How long the next probe of the closed window waits after the last one
    /// (RFC 9293 section 3.8.6.1), 0 when none went since the window closed.
    pub(crate) probe_ms: u64,
    /// The probe the persist timer owes.
    pub(crate) probe_owed: Probe,
    /// Negative advice owed to IP (RFC 9293 section 3.8.3 (b)).
    pub(crate) negative_advice_owed: bool,
}

impl RetransLimits {
    /// Default RFC 9293 section 3.8.3 limits.
    pub(crate) const DEFAULT: Self = Self {
        r2_syn_ms: MIN_R2_SYN_MS,
        una_since: 0,
        retry_since: 0,
        probe_since: FAR,
        retransmissions: 0,
        first_handoff: FirstHandoff::None,
        r1_advised: false,
        probe_seen: false,
        probe_ms: 0,
        probe_owed: Probe::No,
        negative_advice_owed: false,
    };
}

/// Non-Timestamp RTT measurement state for Karn's algorithm (RFC 6298
/// section 3, RFC 9293 MUST-18).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KarnRtt {
    /// End sequence position of the segment being timed without Timestamps.
    pub(crate) seq: u64,
    /// Timestamp when the Karn-timed segment was first sent.
    pub(crate) sent_at: u64,
    /// Whether an unambiguous non-Timestamp RTT measurement is in flight.
    pub(crate) active: bool,
    /// SND.MAX at the last RTT measurement: a segment that ends above it was
    /// sent after it.
    pub(crate) measured: u64,
}

impl KarnRtt {
    /// No active non-Timestamp measurement.
    pub(crate) const OFF: Self = Self {
        seq: CYCLE,
        sent_at: 0,
        active: false,
        measured: 0,
    };
}

/// Whether asynchronous `ERROR_REPORT` upcalls are enabled (SHLD-20).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReportSwitch {
    /// Disabled by the application.
    Off,
    /// Enabled (default).
    On,
}

/// Pending upward asynchronous reports for one row (RFC 9293 sections 3.6,
/// 3.8.3, 3.8.5, 3.9.1.8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reports {
    /// Pending close report (MUST-12, section 3.10.4).
    pub(crate) close: CloseReport,
    /// Pending urgent report (MUST-32).
    pub(crate) urgent: bool,
    /// Urgent octets remaining when `urgent` was queued (MUST-33).
    pub(crate) urgent_remaining: u64,
    /// Pending soft ICMP error report (MUST-47).
    pub(crate) icmp: IcmpReport,
    /// Pending excessive-retransmission (R1) report (MUST-47, SHLD-9).
    pub(crate) r1: bool,
    /// Octets SEND queued in passively opened SYN-RECEIVED connections that
    /// a reset returned to LISTEN (RFC 9293 sections 3.10.2, 3.10.7.4),
    /// summed until the user takes the report (`Report::Abandoned`).
    pub(crate) abandoned: u64,
    /// Summary flag: whether any report is pending on this row.
    pub(crate) pending: bool,
}

impl Reports {
    /// No pending reports.
    pub(crate) const EMPTY: Self = Self {
        close: CloseReport::None,
        urgent: false,
        urgent_remaining: 0,
        icmp: IcmpReport::NONE,
        r1: false,
        abandoned: 0,
        pending: false,
    };
}

/// Default RFC 5961 section 7 challenge-ACK rate-limit window interval (1 s).
pub const DEFAULT_CHALLENGE_INTERVAL_MS: u64 = 1_000;

/// RFC 5961 section 7 challenge-ACK window state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChallengeLimit {
    /// Start of the current rate-limit window.
    pub(crate) window_ms: u64,
    /// Number of challenge ACKs sent in the current window.
    pub(crate) count: u32,
}

impl ChallengeLimit {
    /// No challenge ACK sent yet. How many may go, and in which time, are
    /// settings of the connection.
    pub(crate) const DEFAULT: Self = Self {
        window_ms: 0,
        count: 0,
    };
}

/// RFC 3168 ECN per-connection runtime state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EcnState {
    /// Whether this connection offers and accepts ECN.
    pub(crate) enabled: Ecn,
    /// ECN-Echo owed on outgoing ACKs (set on CE arrival, cleared on CWR).
    pub(crate) ece_owed: bool,
    /// CWR owed on the next new non-probe data segment (section 6.1.2).
    pub(crate) cwr_owed: bool,
    /// `SND.MAX` at the last congestion reduction (once per window of data).
    pub(crate) reduced_until: u64,
    /// Hold new data until RTO expires after ECE at `cwnd <= SMSS` (`EceTimerOk`).
    pub(crate) timer_hold: bool,
    /// While `timer_hold` is set, when it ends: one RTO after its ECN-Echo. Else no meaning.
    pub(crate) hold_end: u64,
}

impl EcnState {
    /// ECN disabled and clear.
    pub(crate) const OFF: Self = Self {
        enabled: Ecn::Off,
        ece_owed: false,
        cwr_owed: false,
        reduced_until: 0,
        timer_hold: false,
        hold_end: 0,
    };
}

/// A SYN handed from a TIME-WAIT record (RFC 9293 3.6.1 MAY-2, RFC 6191).
///
/// The row in LISTEN that took it, now in SYN-RECEIVED, chooses its ISS
/// above the TIME-WAIT connection's SND.MAX (MAY-2 condition (1)).
#[derive(Clone, Copy)]
pub struct ReopenState {
    /// Whether the current SYN-RECEIVED took a SYN handed from TIME-WAIT.
    pub(crate) from_tw: bool,
    /// `send.max` of the TIME-WAIT connection it was handed from (`ReopenIsnOk`).
    pub(crate) prev_max: u64,
}

impl ReopenState {
    /// No SYN handed from TIME-WAIT.
    pub(crate) const NONE: Self = Self {
        from_tw: false,
        prev_max: CYCLE,
    };
}

/// The configuration set by the application over the lifetime of a row.
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    /// Whether Nagle's algorithm is enabled.
    pub(crate) nagle: Nagle,
    /// The data retransmission threshold in milliseconds.
    pub(crate) r2_ms: u64,
    /// The user timeout in milliseconds, or `FAR` for none.
    pub(crate) user_timeout_ms: u64,
    /// The keep-alive interval in milliseconds, or `FAR` for off.
    pub(crate) keep_alive_ms: u64,
    /// The interval between unanswered keep-alives in milliseconds.
    pub(crate) keep_alive_intvl_ms: u64,
    /// How many unanswered keep-alives end the connection when no user
    /// timeout is set.
    pub(crate) keep_alive_probes: u8,
    /// How long an orphan waits for the peer's FIN in FIN-WAIT-2, in
    /// milliseconds. New text does not restart the deadline.
    pub(crate) fin_timeout_ms: u64,
    /// Whether asynchronous error reports are enabled.
    pub(crate) reports: ReportSwitch,
    /// Per-connection Diffserv / TOS octet.
    pub(crate) tos: u8,
    /// The octet of the listener that took this connection: `tos` as it was
    /// when the connection was synchronized. What the program sets later is
    /// for the connection alone.
    pub(crate) listener_tos: u8,
    /// Per-connection IP TTL / Hop Limit.
    pub(crate) hop_limit: Option<u8>,
    /// Whether to offer RFC 7323 Timestamps on the next handshake.
    pub(crate) offer_timestamps: bool,
    /// Whether to offer RFC 3168 ECN on the next handshake.
    pub(crate) offer_ecn: Ecn,
    /// The delayed ACK interval in milliseconds.
    pub(crate) ack_delay_ms: u64,
    /// The congestion control algorithm.
    pub(crate) algorithm: Algorithm,
    /// Maximum RFC 5961 challenge ACKs per interval.
    pub(crate) challenge_limit: u32,
    /// The RFC 5961 challenge ACK interval in milliseconds.
    pub(crate) challenge_interval_ms: u64,
}

impl Settings {
    /// Default settings for a new application connection.
    pub(crate) const DEFAULT: Self = Self {
        nagle: Nagle::On,
        r2_ms: DEFAULT_R2_MS,
        user_timeout_ms: FAR,
        keep_alive_ms: FAR,
        keep_alive_intvl_ms: TCP_KEEPALIVE_INTVL_MS,
        keep_alive_probes: TCP_KEEPALIVE_PROBES,
        fin_timeout_ms: TCP_FIN_TIMEOUT_MS,
        reports: ReportSwitch::On,
        tos: 0,
        listener_tos: 0,
        hop_limit: None,
        offer_timestamps: false,
        offer_ecn: Ecn::Off,
        ack_delay_ms: 0,
        algorithm: Algorithm::Reno,
        challenge_limit: DEFAULT_CHALLENGE_LIMIT,
        challenge_interval_ms: DEFAULT_CHALLENGE_INTERVAL_MS,
    };
}

/// TCP protocol state for one use of a row's sequence space.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Incarnation {
    /// The state.
    pub(crate) state: State,
    /// An acknowledgment is owed now.
    pub(crate) ack_owed: bool,
    /// Whether keep-alives or the user timeout are on.
    pub(crate) idle: Idle,
    /// What is owed again now: nothing, the first unacknowledged segment, or
    /// the segments that the SACK scoreboard shows lost.
    pub(crate) resend: Resend,
    /// A keep-alive is owed now.
    pub(crate) keep_alive_owed: KeepAlive,
    /// TS.Recent (RFC 7323 section 4.3).
    pub(crate) ts_recent: u32,
    /// The `COLD_*` bits: one test on the hot line for all the work that few
    /// segments have. It is zero with Reno, without Timestamps and ECN, while
    /// segments arrive in order and none is lost. With Timestamps `COLD_TX`
    /// stays set, with CUBIC or ECN `COLD_RX`.
    pub(crate) cold_mask: u8,
    /// Whether an incoming segment with ACK set has arrived in this incarnation
    /// (RFC 5681 section 2 duplicate-ACK check). Sits in cache-line-0 padding.
    pub(crate) has_rx_ack_window: bool,
    /// Raw 16-bit advertised window of the last incoming segment with ACK set
    /// (RFC 5681 section 2, `Endpoint.isDuplicateAck`). Sits in cache-line-0 padding.
    pub(crate) last_rx_ack_window: u16,
    /// Last.ACK.sent (RFC 7323 section 4.3), lifted.
    pub(crate) last_ack_sent: u64,
    /// When this end last sent text, for the restart after idle.
    pub(crate) last_send: u64,
    /// The ends; the local port alone in LISTEN.
    pub(crate) ends: Ends,
    /// Precomputed constant pseudo-header + ports sum for RFC 1624
    /// incremental checksums on established segments (both TX and RX).
    pub(crate) tx_base_sum: u64,
    /// Cached `segment::max_segment_len(&ends.network)`.
    pub(crate) tx_max_len: usize,
    /// The agreed options.
    pub(crate) agreed: Agreed,
    /// The timers.
    pub(crate) timers: Timers,
    /// The sending side.
    pub(crate) send: Sending,
    /// The receiving side.
    pub(crate) recv: Receiving,
    /// RFC 5681's state.
    pub(crate) congestion: Congestion,
    /// The IPv6 next hop whose address resolution the segment the link put
    /// off waits for; zero for none.
    pub(crate) wait_v6: u128,
    /// RTT (RFC 6298).
    pub(crate) rtt: Estimator,
    /// Smallest RTT sample taken in the current incarnation.
    pub(crate) min_rtt_sample: Option<u64>,
    /// Its settings.
    pub(crate) rtt_config: TcpConfig,
    /// How it was opened.
    pub(crate) opened: Opened,
    /// Whether its ISS is still to be chosen.
    pub(crate) isn: Isn,
    /// Keep-alives sent since a segment last arrived.
    pub(crate) probes_unanswered: u8,
    /// An acknowledgment arrived since text or a FIN last went again as a
    /// probe of the closed window (section 3.8.6.1, MUST-37).
    pub(crate) probe_answered: Answered,
    /// Whether the closing deadline equals `FAR` exactly.
    pub(crate) tw_at_far: bool,
    /// When a segment last arrived for the row.
    pub(crate) last_heard: u64,
    /// The last segment or the time the user timeout was enabled, whichever
    /// came later, for timing out an idle connection with unanswered probes.
    pub(crate) idle_timeout_from: u64,
    /// The later of `last_heard` and when the last keep-alive went: the
    /// next keep-alive is due an interval after it.
    pub(crate) keep_alive_from: u64,
    /// When the last keep-alive no segment has answered went, `FAR` when
    /// there is none: kept through SETTING calls, so a keep-alive goes at
    /// least an RTO after an unanswered one (RFC 9293 section 3.8.4).
    pub(crate) last_keep_alive: u64,
    /// When the next keep-alive is due.
    pub(crate) keep_alive_at: u64,
    /// When the user timeout expires.
    pub(crate) user_timeout_at: u64,
    /// Why the connection ended, when it was not by the FIN handshake or by
    /// the user's CLOSE or ABORT: what a RECEIVE in CLOSED answers after the
    /// last octet (`Conn::receive_end`).
    pub(crate) ended: Option<CallError>,
    /// The last soft ICMP error about the connection, for the application
    /// (RFC 1122 section 4.2.3.9).
    pub(crate) soft_error: Option<IcmpMessage>,
    /// R1/R2 retransmission thresholds and negative advice (RFC 9293 §3.8.3).
    pub(crate) retrans: RetransLimits,
    /// Non-Timestamp Karn RTT state (RFC 6298 §3).
    pub(crate) karn: KarnRtt,
    /// RFC 5961 §7 challenge-ACK rate limit.
    pub(crate) challenge: ChallengeLimit,
    /// RFC 3168 ECN runtime state.
    pub(crate) ecn: EcnState,
    /// Cold send-side urgent and SACK state.
    pub(crate) send_cold: SendCold,
    /// Cold receive-side urgent and SACK state.
    pub(crate) recv_cold: RecvCold,
    /// Congestion control algorithm selection and RFC 9438 CUBIC state.
    pub(crate) cc: Cc,
    /// Clock in microseconds at which the initial send sequence was selected.
    pub(crate) isn_chosen_at: u64,
    /// SND.MAX at the last retransmission timeout with data outstanding in
    /// this sequence space (the ISS before any): the check of the Lean
    /// `RowRecovery.recover_cover` reads it.
    #[cfg(test)]
    pub(crate) rto_max: u64,
}

/// Congestion values after ACK processing, just before entering SACK recovery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecoveryExit {
    /// The congestion window before entering recovery.
    pub(crate) cwnd: u64,
    /// The slow-start threshold before entering recovery.
    pub(crate) ssthresh: u64,
    /// The sender maximum segment size before entering recovery.
    pub(crate) mss: u64,
}

/// One connection, or a row of the host holding none or waiting for one.
#[repr(C)]
pub struct Conn<B, E> {
    /// Protocol state of the current incarnation.
    pub(crate) incarnation: Incarnation,
    /// Congestion before entering SACK recovery on the last accepted ACK,
    /// when that ACK advanced SND.UNA. Includes any growth or deflation
    /// already applied by the ACK.
    pub(crate) recovery_exit: Option<RecoveryExit>,
    /// Settings for this application connection.
    pub(crate) settings: Settings,
    /// Retransmission timer configuration for the next connection.
    pub(crate) next_rtt_config: TcpConfig,
    /// The application released this connection for background closing.
    pub(crate) orphaned: bool,
    /// The row may owe a segment: set by every call that can make one owed
    /// (an arrival, a timer, a user call), cleared when a pull finds none
    /// owed. A row with it clear is passed over without planning.
    pub(crate) owes: bool,
    /// Something happened the socket layer reads (data, state).
    pub(crate) changed: bool,
    /// The connection's clock, in milliseconds: the latest time it was
    /// stepped at.
    pub(crate) now: u64,
    /// The local address the passive OPEN takes connections for.
    pub(crate) bound: Bound,
    /// The port registered by the passive OPEN. A child keeps its
    /// listener registration as its incarnation advances.
    pub(crate) listener_port: Option<u16>,
    /// The reset an ABORT owes.
    pub(crate) reset: Reset,
    /// How many OPENs the row has carried out: with the row's place, the
    /// local connection name an OPEN returns (`TcpName`; RFC 9293 section
    /// 3.9.1.1). Every OPEN makes a new connection record (MUST-41), so a
    /// name from before it names no connection.
    pub(crate) generation: u64,
    /// Pending upward asynchronous reports (RFC 9293 MUST-12/32/47).
    pub(crate) reports: Reports,
    /// RFC 6191 TIME-WAIT reuse state.
    pub(crate) reopen: ReopenState,
    /// Ranges selectively acknowledged by the peer (RFC 2018 / RFC 6675),
    /// cleared on retransmission timeout (RFC 2018 section 5.1).
    pub(crate) sacked: Runs<E>,
    pub(crate) flight: Flight<E>,
    /// Application text waiting to be sent.
    pub(crate) send_buffer: Ring<B>,
    /// Received application text and storage for early text.
    pub(crate) recv_buffer: Ring<B>,
    /// Runs of early text held in the receive buffer.
    pub(crate) early: Runs<E>,
}

impl<B: Clone, E: Clone> Clone for Conn<B, E> {
    fn clone(&self) -> Self {
        Self {
            incarnation: self.incarnation,
            recovery_exit: self.recovery_exit,
            settings: self.settings,
            next_rtt_config: self.next_rtt_config,
            orphaned: self.orphaned,
            owes: self.owes,
            changed: self.changed,
            now: self.now,
            bound: self.bound,
            listener_port: self.listener_port,
            reset: self.reset,
            generation: self.generation,
            reports: self.reports,
            reopen: self.reopen,
            sacked: self.sacked.clone(),
            flight: self.flight.clone(),
            send_buffer: self.send_buffer.clone(),
            recv_buffer: self.recv_buffer.clone(),
            early: self.early.clone(),
        }
    }
}

/// Bit in `Incarnation::cold_mask`: sending has more to look at than text and
/// window. A TOS, a hop limit, ECN or Timestamps are in use, urgent data waits,
/// the peer's window is zero, SACK blocks are to be sent or have arrived, or a
/// loss is being repaired (`refresh_cold_mask`).
pub const COLD_TX: u8 = 0x01;
/// Bit in `Incarnation::cold_mask`: an arriving segment has more to do than to
/// move the window. ECN or a congestion control other than Reno is in use,
/// urgent data is under way, SACK blocks have arrived, a loss is being
/// repaired, the SYN came from a TIME-WAIT record, or R1 was reported
/// (`refresh_cold_mask`).
pub const COLD_RX: u8 = 0x02;
/// Bit in `Incarnation::cold_mask`: the layer below put off this row's last prepared
/// segment at `Tcp::deferred_at` (`Layer::deferred`).
pub const COLD_DEFERRED: u8 = 0x04;
/// Bit in `Incarnation::cold_mask`: the initial window (RFC 5681 section 3.1),
/// SND.UNA = ISS + 1, so the cold planner and `sent_cold` count its
/// segments. Set and cleared only where SND.UNA leaves ISS or ISS + 1
/// (`syn_acked`, `left_handshake_edge`); `refresh_cold_mask` keeps it.
pub const COLD_IW: u8 = 0x08;

/// Bit in `Incarnation::cold_mask`: Limited Transmit has credit, or octets to
/// exclude from the loss flight.
pub const COLD_LIMITED: u8 = 0x10;

/// Per-connection congestion control state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cc {
    /// RFC 9438 CUBIC state (used when `algorithm == Algorithm::Cubic`).
    #[cfg(feature = "cubic")]
    pub(crate) cubic: Cubic,
}

impl Cc {
    /// Default congestion control state (RFC 5681 Reno).
    pub(crate) const DEFAULT: Self = Self {
        #[cfg(feature = "cubic")]
        cubic: Cubic::INITIAL,
    };
}

/// R1 as a count of retransmission timeouts for the same data (RFC 9293 section
/// 3.8.3, SHLD-10: "The value of R1 SHOULD correspond to at least 3
/// retransmissions, at the current RTO").
pub const R1_RETRANSMISSIONS: u8 = 3;
/// Default R2 retransmission threshold for data in milliseconds (RFC 9293
/// section 3.8.3, SHLD-11 >= 100 s): three minutes as a
/// [`full_limit`](crate::full_limit).
pub const DEFAULT_R2_MS: u64 = 180_001;
/// Minimum R2 retransmission threshold for SYN in milliseconds (RFC 9293
/// section 3.8.3, MUST-23 >= 3 minutes): three minutes as a
/// [`full_limit`](crate::full_limit).
pub const MIN_R2_SYN_MS: u64 = 180_001;
/// Default RFC 5961 section 7 challenge-ACK rate limit per second.
pub const DEFAULT_CHALLENGE_LIMIT: u32 = 100;
/// Minimum time between replies to empty unacceptable segments or challenge
/// attempts, matching Linux's default `tcp_invalid_ratelimit`.
pub const INVALID_RATELIMIT_MS: u64 = 500;
/// Linux's default `tcp_fin_timeout`, in milliseconds: how long FIN-WAIT-2
/// waits for the peer (`TCP_FIN_TIMEOUT`, `include/net/tcp.h`).
pub const TCP_FIN_TIMEOUT_MS: u64 = 60_000;
/// Linux's `TCP_FIN_TIMEOUT_MAX`, in milliseconds: the longest FIN-WAIT-2
/// timeout a setting can ask for (`include/net/tcp.h`, 120 s).
pub const TCP_FIN_TIMEOUT_MAX_MS: u64 = 120_000;
/// Linux's default `tcp_keepalive_intvl`, in milliseconds
/// (`TCP_KEEPALIVE_INTVL`, `include/net/tcp.h`).
pub const TCP_KEEPALIVE_INTVL_MS: u64 = 75_000;
/// Linux's default `tcp_keepalive_probes` (`TCP_KEEPALIVE_PROBES`,
/// `include/net/tcp.h`).
pub const TCP_KEEPALIVE_PROBES: u8 = 9;

/// The advertised MSS on a standalone IPv4 row without a configured MTU.
pub const MSS_V4: u64 = 1460;
/// The advertised MSS on a standalone IPv6 row without a configured MTU.
pub const MSS_V6: u64 = 1220;

/// The advertised MSS from an IP packet's device MTU, less the fixed IP
/// and TCP headers, capped at the protocol's maximum segment length.
#[must_use]
pub const fn device_mss(network: &Network, mtu: u32) -> u64 {
    let (ip_header, default) = match network {
        Network::V4 { .. } => (20, MSS_V4),
        Network::V6 { .. } => (40, MSS_V6),
    };
    if mtu == 0 {
        return default;
    }
    let segment = (mtu as u64).saturating_sub(ip_header);
    let cap = min64(segment, segment::max_segment_len(network) as u64);
    cap.saturating_sub(segment::FIXED_LEN as u64)
}
/// The default send MSS without an MSS option (RFC 9293 section 3.7.1).
pub const DEFAULT_MSS_V4: u64 = 536;
/// The same on IPv6 (RFC 8200 section 8.3).
pub const DEFAULT_MSS_V6: u64 = 1220;
/// The smallest send MSS, before TCP options, a peer can set.
///
/// A peer's MSS option below it is taken as this. Linux's `tcp_min_snd_mss`
/// default leaves room for all TCP options and eight bytes of data.
/// RFC 9293 section 3.7.1 has no floor; `rfc/tcp/DEVIATIONS.md`
/// lists it. A path never comes this low: IPv4 paths stop at 552
/// (`icmp::MIN_PMTU_V4`).
pub const MIN_SEND_MSS: u64 = 48;

/// A send MSS before TCP options, from a peer's MSS option, raised to
/// [`MIN_SEND_MSS`].
#[must_use]
pub const fn floored_send_mss(mss: u64) -> u64 {
    max64(mss, MIN_SEND_MSS)
}
/// The maximum segment lifetime, in milliseconds: "In this specification
/// the MSL is taken to be 2 minutes" (RFC 9293 section 3.4.1).
pub const MSL_MS: u64 = 120_000;

/// The ends of a closed row: none.
const NO_ENDS: Ends = Ends {
    network: Network::V4 {
        source: 0,
        destination: 0,
    },
    local_port: 0,
    remote_port: 0,
};

impl Sending {
    const EMPTY: Self = Self {
        iss: CYCLE,
        una: CYCLE,
        next: CYCLE,
        max: CYCLE,
        window: 0,
        wl1: CYCLE,
        wl2: CYCLE,
        max_window: 0,
        taken: 0,
        edge: CYCLE,
        fin: Fin::None,
    };

    pub(crate) const fn data_end(&self) -> u64 {
        if matches!(self.fin, Fin::Sent(_)) {
            self.max.saturating_sub(1)
        } else {
            self.max
        }
    }

    /// The position of a FIN that was sent, or [`FAR`].
    pub(crate) const fn fin_at(&self) -> u64 {
        match self.fin {
            Fin::Sent(at) => at,
            _ => FAR,
        }
    }
}

impl Receiving {
    const EMPTY: Self = Self {
        irs: CYCLE,
        next: CYCLE,
        edge: CYCLE,
        urgent: CYCLE,
        fin: false,
        unacknowledged: 0,
    };
}

impl Incarnation {
    pub(crate) const EMPTY: Self = Self {
        state: State::Closed,
        ack_owed: false,
        idle: Idle::Off,
        resend: Resend::No,
        keep_alive_owed: KeepAlive::No,
        ts_recent: 0,
        cold_mask: 0,
        has_rx_ack_window: false,
        last_rx_ack_window: 0,
        last_ack_sent: CYCLE,
        last_send: 0,
        ends: NO_ENDS,
        tx_base_sum: 0,
        tx_max_len: 0,
        agreed: Agreed {
            send_mss: DEFAULT_MSS_V4,
            receive_mss: MSS_V4,
            send_shift: 0,
            receive_shift: 0,
            stamps: Stamps::Off,
            scaling: Scaling::Off,
            sack: Sack::Off,
            ecn: Ecn::Off,
        },
        timers: Timers::NONE,
        send: Sending::EMPTY,
        recv: Receiving::EMPTY,
        congestion: Congestion::new(DEFAULT_MSS_V4),
        rtt: Estimator::new(&TcpConfig::DEFAULT),
        min_rtt_sample: None,
        rtt_config: TcpConfig::DEFAULT,
        opened: Opened::Active,
        isn: Isn::Seated,
        probes_unanswered: 0,
        probe_answered: Answered::No,
        tw_at_far: false,
        last_heard: 0,
        idle_timeout_from: 0,
        keep_alive_from: 0,
        last_keep_alive: FAR,
        keep_alive_at: FAR,
        user_timeout_at: FAR,
        ended: None,
        soft_error: None,
        wait_v6: 0,
        retrans: RetransLimits::DEFAULT,
        karn: KarnRtt::OFF,
        challenge: ChallengeLimit::DEFAULT,
        ecn: EcnState::OFF,
        send_cold: SendCold::EMPTY,
        recv_cold: RecvCold::EMPTY,
        cc: Cc::DEFAULT,
        isn_chosen_at: 0,
        #[cfg(test)]
        rto_max: 0,
    };
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// Whether this row still belongs to the named connection.
    pub(crate) const fn matches_name(&self, generation: u64) -> bool {
        !self.orphaned && self.generation == generation
    }

    /// A closed row on the buffers `rx` and `tx` and the run tables
    /// `early` (the early text held) and `sacked` (the scoreboard). Use
    /// [`Self::closed_with_flight`] to track packets for selective PMTU repair.
    #[must_use]
    pub fn closed(rx: B, tx: B, early: E, sacked: E) -> Self {
        Self::with_flight_arena(rx, tx, early, sacked, None)
    }

    /// A closed row with caller-provided storage for sent packet boundaries.
    /// [`crate::flight_runs_for`] sizes the storage for its send buffer.
    /// An empty flight table disables selective PMTU retransmissions.
    #[must_use]
    pub fn closed_with_flight(rx: B, tx: B, early: E, sacked: E, flights: E) -> Self {
        Self::with_flight_arena(rx, tx, early, sacked, Some(flights))
    }

    fn with_flight_arena(rx: B, tx: B, early: E, sacked: E, flights: Option<E>) -> Self {
        Self {
            incarnation: Incarnation::EMPTY,
            recovery_exit: None,
            settings: Settings::DEFAULT,
            next_rtt_config: TcpConfig::DEFAULT,
            orphaned: false,
            owes: false,
            changed: false,
            now: 0,
            bound: Bound::Any,
            listener_port: None,
            reset: Reset::None,
            generation: 0,
            reports: Reports::EMPTY,
            reopen: ReopenState::NONE,
            send_buffer: Ring::new(tx),
            recv_buffer: Ring::new(rx),
            early: Runs::new(early),
            sacked: Runs::new(sacked),
            flight: Flight::new(flights),
        }
    }

    /// Whether the row needs its memory no more though it is not CLOSED: its
    /// connection was released and is in TIME-WAIT. It has nothing to send, and
    /// of the octets left unread only the number counts.
    pub(crate) const fn rests(&self) -> bool {
        self.orphaned & matches!(self.incarnation.state, State::TimeWait)
    }

    /// Gives a cleared row, or one that `rests`, `memory` in place of its own.
    /// The connection of a row that `rests` keeps the sizes and the lengths it
    /// had: the window it offers comes from them.
    pub(crate) fn set_memory(&mut self, memory: RowMemory<B, E>) {
        self.recv_buffer.storage = memory.receive;
        self.send_buffer.storage = memory.send;
        if !self.rests() {
            self.recv_buffer.reset();
            self.send_buffer.reset();
        }
        self.early = Runs::new(memory.early);
        self.sacked = Runs::new(memory.scoreboard);
        self.flight = Flight::new(Some(memory.flights));
    }

    /// Reinitializes the row while retaining its backing allocations.
    #[cold]
    #[inline(never)]
    pub(crate) fn reset_closed_in_place(&mut self) {
        self.incarnation = Incarnation::EMPTY;
        self.recovery_exit = None;
        self.settings = Settings::DEFAULT;
        self.next_rtt_config = TcpConfig::DEFAULT;
        self.orphaned = false;
        self.owes = false;
        self.changed = false;
        self.now = 0;
        self.bound = Bound::Any;
        self.listener_port = None;
        self.reset = Reset::None;
        self.generation = 0;
        self.reports = Reports::EMPTY;
        self.reopen = ReopenState::NONE;
        self.send_buffer.reset();
        self.recv_buffer.reset();
        self.early.clear();
        self.sacked.clear();
        self.flight.clear();
    }

    /// Whether `setting` makes this row take its timestamp offset (RFC 7323
    /// section 5.4): it turns the Timestamps offer on for a connection with
    /// both ends. A row works the offset out only when it may use
    /// Timestamps.
    pub(crate) const fn takes_ts_offset(
        &self,
        setting: fictionet_interface_streams::tcp::TcpSetting,
    ) -> bool {
        matches!(
            setting,
            fictionet_interface_streams::tcp::TcpSetting::Timestamps(true)
        ) & !matches!(self.incarnation.state, State::Listen | State::Closed)
    }

    /// Applies one per-connection [`TcpSetting`](fictionet_interface_streams::tcp::TcpSetting).
    #[cold]
    #[inline(never)]
    pub(crate) const fn apply_setting(
        &mut self,
        setting: fictionet_interface_streams::tcp::TcpSetting,
    ) {
        use fictionet_interface_streams::tcp::{TcpHopLimit, TcpSetting};
        match setting {
            TcpSetting::Nagle(on) => self.set_nagle(on),
            TcpSetting::R2Ms(ms) => self.set_r2(ms),
            // RFC 9293 section 3.8.3 mandates user-configurable R2 (MUST-21),
            // not R1: R1 stays R1_RETRANSMISSIONS across Call::Set.
            TcpSetting::R1Ms(_) => {}
            TcpSetting::UserTimeoutMs(ms) => self.set_user_timeout(ms),
            TcpSetting::KeepAliveMs(ms) => self.set_keep_alive(ms),
            TcpSetting::KeepAliveIntvlMs(ms) => self.set_keep_alive_intvl(ms),
            TcpSetting::KeepAliveProbes(n) => self.set_keep_alive_probes(n),
            TcpSetting::FinTimeoutMs(ms) => self.set_fin_timeout(ms),
            TcpSetting::Reports(on) => self.set_reports(on),
            TcpSetting::Tos(tos) => self.set_tos(tos),
            TcpSetting::HopLimit(hl) => match hl {
                TcpHopLimit::Default => {
                    let _ = self.set_hop_limit(None);
                }
                TcpHopLimit::Set(v) => {
                    let _ = self.set_hop_limit(Some(v));
                }
            },
            TcpSetting::Timestamps(on) => self.set_timestamps(on),
            TcpSetting::Ecn(on) => self.set_ecn(on),
            TcpSetting::AckDelayMs(ms) => {
                self.settings.ack_delay_ms = if ms > 200 { 200 } else { ms };
            }
            #[cfg(feature = "cubic")]
            TcpSetting::Cubic(on) => {
                self.set_congestion_control(if on {
                    Algorithm::Cubic
                } else {
                    Algorithm::Reno
                });
            }
            #[cfg(not(feature = "cubic"))]
            TcpSetting::Cubic(_) => {}
            TcpSetting::ChallengeAckLimit(limit) => self.set_challenge_ack_limit(limit),
            TcpSetting::ChallengeAckIntervalMs(ms) => self.set_challenge_ack_interval(ms),
        }
    }

    /// Limited Transmit sends on the first two duplicate ACKs only (RFC
    /// 3042): a later one ends the credit. The octets it sent stay out of
    /// the flight size until recovery starts or an ACK advances (RFC 5681
    /// section 3.2 step 2).
    pub(crate) const fn end_limited_credit(&mut self) {
        self.incarnation.send_cold.limited_credit = 0;
    }

    pub(crate) const fn clear_limited_transmit(&mut self) {
        if (self.incarnation.cold_mask & COLD_LIMITED) != 0 {
            self.incarnation.send_cold.limited_credit = 0;
            self.incarnation.send_cold.limited_sent = 0;
            self.incarnation.cold_mask &= !COLD_LIMITED;
        }
    }

    /// Recomputes the hot-line `cold_mask` summary bits from all cold fields.
    #[allow(
        clippy::redundant_pattern_matching,
        reason = "pattern match avoids Option::is_some in Aeneas translation"
    )]
    pub(crate) const fn refresh_cold_mask(&mut self) {
        let in_fast = matches!(
            self.incarnation.congestion.recovery,
            crate::congestion::Recovery::Fast
        );
        let in_timeout = matches!(
            self.incarnation.congestion.recovery,
            crate::congestion::Recovery::Timeout
        );
        let tx = (self.settings.tos != 0)
            | matches!(self.settings.hop_limit, Some(_))
            | matches!(self.incarnation.ecn.enabled, Ecn::On)
            | matches!(self.incarnation.agreed.ecn, Ecn::On)
            | self.incarnation.ecn.timer_hold
            | self.incarnation.ecn.ece_owed
            | self.incarnation.ecn.cwr_owed
            | self.incarnation.send_cold.urgent_active
            | (self.incarnation.send_cold.prev_loss_end != 0)
            | in_fast
            | in_timeout
            | (!matches!(
                self.incarnation.state,
                State::Closed | State::Listen | State::SynSent
            ) & (self.incarnation.send.window == 0))
            | (self.early.len > 0)
            | (self.sacked.len > 0)
            | matches!(self.incarnation.agreed.stamps, Stamps::On);
        let rx = self.incarnation.send_cold.urgent_active
            | (self.incarnation.send_cold.prev_loss_end != 0)
            | in_fast
            | (self.sacked.len > 0)
            | (self.incarnation.send_cold.sack_dups > 0)
            | self.reopen.from_tw
            | self.incarnation.retrans.r1_advised
            | self.incarnation.ecn.timer_hold
            | matches!(self.incarnation.agreed.ecn, Ecn::On)
            | !matches!(self.settings.algorithm, Algorithm::Reno)
            | self.incarnation.recv_cold.urgent_signaled;
        self.incarnation.cold_mask = (tx as u8)
            | ((rx as u8) << 1)
            | (self.incarnation.cold_mask & (COLD_DEFERRED | COLD_IW | COLD_LIMITED));
    }

    /// Enables or disables offering RFC 7323 Timestamps in the next
    /// handshake. An offer already sent in a SYN and an agreement already
    /// made by accepting a SYN are kept for the current handshake: after
    /// this end's SYN has gone, in SYN-SENT and in the SYN-RECEIVED of a
    /// simultaneous open until the crossed SYN,ACK settles the options,
    /// agreement reads the offer that SYN carried (RFC 7323 section 3.2).
    pub(crate) const fn set_timestamps(&mut self, enabled: bool) {
        if self.syn_offer_unsettled()
            && matches!(
                self.incarnation.send_cold.active_ts_offer,
                SynTimestampOffer::Current
            )
        {
            self.incarnation.send_cold.active_ts_offer = if self.settings.offer_timestamps {
                SynTimestampOffer::On
            } else {
                SynTimestampOffer::Off
            };
        }
        self.settings.offer_timestamps = enabled;
    }

    /// Whether this end's SYN has gone and the options it offered are not
    /// settled yet: SYN-SENT after the SYN went, and the SYN-RECEIVED of a
    /// simultaneous open until the crossed SYN,ACK is taken.
    const fn syn_offer_unsettled(&self) -> bool {
        match self.incarnation.state {
            State::SynSent => self.incarnation.send.iss < self.incarnation.send.max,
            State::SynReceived => !matches!(self.incarnation.send_cold.crossing, Crossing::Settled),
            _ => false,
        }
    }

    /// The offer bound to the current handshake, if its initial SYN was sent.
    pub(crate) const fn syn_timestamp_offer(&self) -> bool {
        match self.incarnation.send_cold.active_ts_offer {
            SynTimestampOffer::Current => self.settings.offer_timestamps,
            SynTimestampOffer::Off => false,
            SynTimestampOffer::On => true,
        }
    }

    /// Sets the R2 retransmission threshold in milliseconds (`FAR` for
    /// infinity; RFC 9293 section 3.8.3, MUST-21). A resend that the old
    /// threshold stopped is owed again.
    pub(crate) const fn set_r2(&mut self, ms: u64) {
        let stopped = !self.check_retrans_r1_r2(self.now);
        self.settings.r2_ms = ms;
        if stopped && self.check_retrans_r1_r2(self.now) {
            self.owes = true;
        }
    }

    /// Sets the per-connection Diffserv / TOS octet (RFC 9293 section
    /// 3.9.1.9, MUST-48), masking the low two ECN bits (RFC 3168). Another
    /// octet can give the row another next hop, so what the layer below
    /// deferred may go.
    pub(crate) const fn set_tos(&mut self, tos: u8) {
        self.settings.tos = tos & 0xfc;
        if matches!(
            self.incarnation.state,
            State::Closed | State::Listen | State::SynSent | State::SynReceived
        ) {
            self.settings.listener_tos = tos & 0xfc;
        }
        self.refresh_cold_mask();
        self.unblocked();
    }

    /// The layer below may now take what it deferred of this row.
    pub(crate) const fn unblocked(&mut self) {
        if (self.incarnation.cold_mask & COLD_DEFERRED) != 0 {
            self.put_off(false);
            self.owes = true;
        }
    }

    /// Sets the per-connection IP TTL / Hop Limit (RFC 9293 section 3.9.2,
    /// MUST-49); ignores zero (RFC 1122 section 3.2.1.7).
    pub(crate) const fn set_hop_limit(&mut self, hop_limit: Option<u8>) -> bool {
        if let Some(v) = hop_limit
            && v == 0
        {
            return false;
        }
        self.settings.hop_limit = hop_limit;
        self.refresh_cold_mask();
        true
    }

    /// Enables or disables asynchronous `ERROR_REPORT` notifications (SHLD-20).
    pub(crate) const fn set_reports(&mut self, enabled: bool) {
        if enabled & matches!(self.settings.reports, ReportSwitch::Off) {
            self.incarnation.retrans.r1_advised = false;
        }
        self.settings.reports = if enabled {
            ReportSwitch::On
        } else {
            ReportSwitch::Off
        };
    }

    /// Sets the RFC 5961 section 7 challenge-ACK rate limit per window.
    pub(crate) const fn set_challenge_ack_limit(&mut self, limit: u32) {
        self.settings.challenge_limit = limit;
        if self.incarnation.challenge.count > limit {
            self.incarnation.challenge.count = limit;
        }
    }

    /// Sets the RFC 5961 section 7 challenge-ACK rate-limit window interval
    /// in milliseconds (minimum 1 ms).
    pub(crate) const fn set_challenge_ack_interval(&mut self, interval_ms: u64) {
        self.settings.challenge_interval_ms = if interval_ms == 0 { 1 } else { interval_ms };
    }

    /// The sender's current 32-bit timestamp clock value (RFC 7323 §§4.1, 7.1):
    /// host clock in ms plus the per-connection offset, modulo 2^32.
    #[inline]
    #[must_use]
    pub(crate) const fn tx_tsval(&self) -> u32 {
        crate::seq::wire(self.now).wrapping_add(self.incarnation.send_cold.ts_offset)
    }

    /// The `TSval` sent in a reset when this row uses Timestamps.
    pub(crate) const fn reset_tsval(&self) -> u32 {
        if matches!(self.incarnation.agreed.stamps, Stamps::On) {
            self.tx_tsval()
        } else {
            0
        }
    }

    /// Configures ECN negotiation for future handshakes. A SYN already
    /// sent keeps its original offer (RFC 3168 §6.1.1).
    pub(crate) const fn set_ecn(&mut self, enabled: bool) {
        self.settings.offer_ecn = if enabled { Ecn::On } else { Ecn::Off };
        if matches!(self.incarnation.state, State::Closed | State::Listen)
            || (matches!(self.incarnation.state, State::SynSent)
                && self.incarnation.send.max == self.incarnation.send.iss)
        {
            self.incarnation.ecn.enabled = self.settings.offer_ecn;
            self.refresh_cold_mask();
        }
    }

    /// Selects the congestion control algorithm (RFC 5681 Reno or RFC 9438 CUBIC).
    /// Changing algorithms clears the CUBIC history.
    #[cfg(any(test, feature = "cubic", fictionet_model))]
    pub(crate) const fn set_congestion_control(&mut self, algorithm: Algorithm) {
        #[cfg(feature = "cubic")]
        if !matches!(
            (self.settings.algorithm, algorithm),
            (Algorithm::Reno, Algorithm::Reno) | (Algorithm::Cubic, Algorithm::Cubic)
        ) {
            self.incarnation.cc.cubic = Cubic::INITIAL;
        }
        self.settings.algorithm = algorithm;
        self.refresh_cold_mask();
    }

    /// Urgent octets remaining to be read by the application (RFC 9293
    /// section 3.8.5, MUST-33).
    #[cfg(fictionet_model)]
    #[must_use]
    pub const fn urgent_remaining(&self) -> u64 {
        sub0(
            self.incarnation.recv.urgent,
            self.incarnation.recv_cold.consumed,
        )
    }

    /// The IP TOS octet for an outgoing segment: the connection's Diffserv
    /// bits, plus ECT(0) (`0x02`) on non-retransmitted data segments when ECN
    /// was agreed (RFC 3168 section 6.1.4).
    #[cold]
    #[inline(never)]
    #[must_use]
    pub(crate) const fn tx_tos(&self, seq: u64, text: u64, flags: u8) -> u8 {
        let ecn = self.incarnation.agreed.ecn;
        if !matches!(ecn, Ecn::On) {
            return self.settings.tos & 0xfc;
        }
        let syn_or_rst = (flags & (crate::arrive::SYN | crate::arrive::RST)) != 0;
        let fresh_data = (text > 0)
            & !syn_or_rst
            & (seq >= self.incarnation.send.max)
            & (self.incarnation.send.window > 0);
        if fresh_data {
            (self.settings.tos & 0xfc) | 0x02
        } else {
            self.settings.tos & 0xfc
        }
    }

    /// Recomputes `reports.pending` from the pending report fields.
    pub(crate) const fn refresh_has_report(&mut self) {
        let cl = self.reports.close;
        let close_pending = !matches!(cl, CloseReport::None);
        self.reports.pending = close_pending
            | self.reports.urgent
            | self.reports.icmp.active
            | self.reports.r1
            | (self.reports.abandoned > 0);
    }

    /// Takes the next pending upward report from this row, if any.
    pub(crate) const fn take_report(&mut self) -> Option<Report> {
        if !self.reports.pending {
            return None;
        }
        let cl = self.reports.close;
        // A single timeout can reach R1 and R2 together. Report the
        // delivery problem before the abort already queued behind it.
        if self.reports.r1 && matches!(cl, CloseReport::Aborted) {
            self.reports.r1 = false;
            return Some(Report::ExcessiveRetransmission);
        }
        if !matches!(cl, CloseReport::None) {
            self.reports.close = CloseReport::None;
            self.refresh_has_report();
            return match cl {
                CloseReport::Normal => Some(Report::ClosedNormally),
                CloseReport::Aborted => Some(Report::Aborted),
                CloseReport::Refused => Some(Report::Refused),
                CloseReport::UserTimeout => Some(Report::UserTimeout),
                CloseReport::Closing => Some(Report::Closing),
                CloseReport::None => None,
            };
        }
        if self.reports.urgent {
            self.reports.urgent = false;
            let remaining = self.reports.urgent_remaining;
            self.refresh_has_report();
            return Some(Report::Urgent { remaining });
        }
        if self.reports.icmp.active {
            let r = self.reports.icmp;
            self.reports.icmp = IcmpReport::NONE;
            self.refresh_has_report();
            return Some(Report::Icmp {
                ipv6: r.ipv6,
                kind: r.kind,
                code: r.code,
            });
        }
        if self.reports.r1 {
            self.reports.r1 = false;
            self.refresh_has_report();
            return Some(Report::ExcessiveRetransmission);
        }
        if self.reports.abandoned > 0 {
            let octets = self.reports.abandoned;
            self.reports.abandoned = 0;
            self.refresh_has_report();
            return Some(Report::Abandoned { octets });
        }
        self.reports.pending = false;
        None
    }

    /// Records a challenge ACK if within the RFC 5961 section 7 rate limit.
    pub(crate) const fn owe_challenge_ack(&mut self) {
        if self.invalid_ack_paced(0) {
            return;
        }
        if (self.incarnation.challenge.count == 0)
            | (sub0(self.now, self.incarnation.challenge.window_ms)
                >= self.settings.challenge_interval_ms)
        {
            self.incarnation.challenge.window_ms = self.now;
            self.incarnation.challenge.count = 0;
        }
        if self.incarnation.challenge.count < self.settings.challenge_limit {
            self.incarnation.challenge.count += 1;
            self.incarnation.ack_owed = true;
        }
    }

    /// Whether to suppress a reply to an unacceptable segment. Only empty
    /// segments are paced. A challenge ACK uses the same clock with length zero.
    /// Record an unpaced attempt before the caller checks its own count limit.
    pub(crate) const fn invalid_ack_paced(&mut self, length: u64) -> bool {
        if length > 0 {
            return false;
        }
        let at = self.incarnation.recv_cold.invalid_ack_at;
        if at <= self.now && self.now - at < INVALID_RATELIMIT_MS {
            return true;
        }
        self.incarnation.recv_cold.invalid_ack_at = self.now;
        false
    }

    /// RCV.WND: the window last offered, less what came since.
    #[must_use]
    pub(crate) const fn receive_window(&self) -> u64 {
        sub0(self.incarnation.recv.edge, self.incarnation.recv.next)
    }

    /// The octets held but not yet sent once (SND.NXT up to the end of the
    /// buffer).
    #[must_use]
    pub(crate) const fn unsent(&self) -> u64 {
        let sent = sub0(self.incarnation.send.next, self.incarnation.send.una);
        sub0(self.send_buffer.len as u64, sent)
    }

    /// Sets the retransmission timer configuration for the next connection.
    #[cfg(test)]
    pub(crate) const fn set_rtt_config(&mut self, config: TcpConfig) {
        self.next_rtt_config = config;
    }

    /// The retransmission timeout in milliseconds.
    #[must_use]
    pub(crate) const fn rto_ms(&self) -> u64 {
        let rto = self.incarnation.rtt.rto();
        if rto > FAR as u128 { FAR } else { rto as u64 }
    }

    /// The window this end offers now, before scaling: the free room of
    /// the receive buffer.
    #[must_use]
    pub(crate) const fn room(&self) -> u64 {
        self.recv_buffer.room() as u64
    }

    /// The least the right edge of the offered window moves by (RFC 9293
    /// section 3.8.6.2.2): min(Fr * RCV.BUFF, Eff.snd.MSS), with Fr = 1/2
    /// and this end's own Eff.snd.MSS ("the receiver must use its own
    /// Eff.snd.MSS").
    #[must_use]
    pub(crate) const fn update_step(&self) -> u64 {
        min64(
            self.recv_buffer.capacity().div_ceil(2) as u64,
            self.incarnation.agreed.send_mss,
        )
    }

    /// Cold check near the lifted sequence ceiling (`seq::LIMIT`) so opening
    /// the receive window keeps the right edge below `LIMIT - 1`: the room,
    /// or else the largest window that stays below, `LIMIT - 2 - RCV.NXT`
    /// (less than the room there, and at least the kept window since the
    /// right edge is below `LIMIT - 1`). The window offered grows with the
    /// room, so a window update a read owes is still one after a later read.
    #[cold]
    #[inline(never)]
    const fn window_offered_near_limit(&self, room: u64) -> u64 {
        if self.incarnation.recv.next.saturating_add(min64(
            room,
            65535u64 << self.incarnation.agreed.receive_shift,
        )) < crate::seq::LIMIT - 1
        {
            room
        } else {
            crate::seq::LIMIT - 2 - self.incarnation.recv.next
        }
    }

    /// RCV.WND as the next segment offers it, before scaling (RFC 9293
    /// section 3.8.6.2.2, the receiver's SWS avoidance): the window that
    /// keeps RCV.NXT + RCV.WND where it was, "until the reduction
    /// satisfies: RCV.BUFF - RCV.USER - RCV.WND >= min( Fr * RCV.BUFF,
    /// Eff.snd.MSS )"; then RCV.BUFF - RCV.USER, the free room.
    #[must_use]
    pub(crate) const fn window_offered(&self) -> u64 {
        let kept = self.receive_window();
        let room = self.room();
        if room == kept {
            return kept;
        }
        if room >= kept + self.update_step() {
            if self.incarnation.recv.next >= crate::seq::LIMIT - (1u64 << 31) {
                return self.window_offered_near_limit(room);
            }
            room
        } else {
            kept
        }
    }

    /// Sets the retransmission deadline.
    pub(crate) const fn set_retransmit(&mut self, at: u64) {
        self.incarnation.timers.retransmit = at;
        self.incarnation.timers.settle();
    }

    /// Sets the delayed-ACK deadline.
    pub(crate) const fn set_ack(&mut self, at: u64) {
        self.incarnation.timers.ack = at;
        self.incarnation.timers.settle();
    }

    /// Sets the 2 MSL deadline and stops the others (section 3.10.7.4,
    /// eighth check: "turn off the other timers").
    pub(crate) const fn enter_time_wait(&mut self, now: u64) {
        self.incarnation.state = State::TimeWait;
        self.incarnation.timers = Timers::NONE;
        self.incarnation.keep_alive_at = FAR;
        self.incarnation.user_timeout_at = FAR;
        self.incarnation.timers.time_wait = now.saturating_add(2 * MSL_MS);
        self.incarnation.tw_at_far = now == FAR - 2 * MSL_MS;
        self.incarnation.timers.settle();
        self.changed = true;
    }

    /// The TIME-WAIT record ends: at its 2 MSL timeout (section 3.10.8,
    /// "delete the TCB, enter the CLOSED state") or when a SYN that may
    /// reopen it is handed to a record in LISTEN (`Tcp::take`). The user is
    /// told the connection closed normally (MUST-12).
    #[cold]
    #[inline(never)]
    pub(crate) const fn end_time_wait(&mut self) {
        self.reports.close = CloseReport::Normal;
        self.reports.pending = true;
        self.close_row();
    }

    /// Whether a `TIME-WAIT` row has reached its 2 MSL expiry at `now`,
    /// including the exact `twAnchor + 2 * MSL_MS == FAR` (`u64::MAX`) corner.
    #[must_use]
    pub(crate) const fn time_wait_due(&self, now: u64) -> bool {
        if !matches!(self.incarnation.state, State::TimeWait) {
            return false;
        }
        crate::seq::reached(self.incarnation.timers.time_wait, now)
            || ((now == FAR) & self.incarnation.tw_at_far)
    }
}
