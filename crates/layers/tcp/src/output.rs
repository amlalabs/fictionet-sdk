//! What a connection sends, and its timers.
//!
//! A pull writes at most one segment: the SYN or SYN,ACK while the
//! handshake is not done, else the text the windows allow (RFC 9293
//! section 3.8.6.2.1, RFC 5681 section 3.1, Nagle in section 3.7.4), the
//! FIN after the last of it, or an owed acknowledgment alone. The text is
//! copied from the send buffer behind the header and summed into the
//! checksum in the same pass.

use fictionet_codec::checksum::Internet;
use fictionet_core::rtt::Tcp as Estimator;
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, SackBlock, Summary, Timestamps};

use crate::arrive::{ACK, CWR, ECE, FIN, PSH, SYN, URG};
use crate::assemble::{Run, Runs};
use crate::congestion::{self, Algorithm, Repair, Resend};
use crate::conn::{
    Answered, COLD_DEFERRED, COLD_IW, COLD_LIMITED, COLD_RX, COLD_TX, CloseReport, Conn, Ecn, Fin,
    FirstHandoff, FirstSynAck, Nagle, PartialAck, Sack, Scaling, SendCold, Stamps, State,
};
use crate::flight::{Flight, RESENT};
use crate::seq::{FAR, max64, min64, reached, sub0, wire};

/// The longest the sender's SWS override timeout runs, in milliseconds (RFC
/// 9293 section 3.8.6.2.1: "in the range 0.1 - 1.0 seconds"): the floor of
/// Linux's probe timer (`TCP_RTO_MIN`), which ends the same wait there.
pub const SWS_OVERRIDE_MS: u64 = 200;

/// The window scale this end offers: the receive buffer's capacity over
/// 65535, rounded up to a power of two (RFC 7323 section 2.2).
#[must_use]
pub const fn shift_for(capacity: usize) -> u8 {
    let mut shift = 0u8;
    while (shift < 14) & ((65535usize << shift) < capacity) {
        shift += 1;
    }
    shift
}

fn next_path_retry_hole<E: AsRef<[Run]> + AsMut<[Run]>>(
    flights: &Flight<E>,
    sacked: &Runs<E>,
    una: u64,
    edge: u64,
    mss: u64,
) -> Option<(u64, u64)> {
    let mut cursor = flights.retry_at();
    let mut scanning = true;
    let mut found = None;
    while scanning {
        if let Some(packet) = flights.oversized(cursor, una, mss) {
            let (start, end) = sacked.first_hole(packet.start, min64(packet.end, edge));
            if start < end {
                found = Some((start, end));
                scanning = false;
            } else {
                scanning = packet.end < edge;
                cursor = packet.end;
            }
        } else {
            scanning = false;
        }
    }
    found
}

/// A planned segment with its header sized: what `write` writes.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Built {
    /// The segment.
    pub(crate) plan: Plan,
    /// Its header's length.
    pub(crate) header: usize,
    /// The window field written into the header and recorded in `sent`.
    pub(crate) window: u16,
}

impl Built {
    /// No segment: what a host keeps before it builds one.
    pub(crate) const NONE: Self = Self {
        plan: Plan {
            seq: 0,
            text: 0,
            flags: 0,
        },
        header: 0,
        window: 0,
    };

    /// The whole segment's length.
    #[must_use]
    pub(crate) const fn length(&self) -> usize {
        self.header + self.plan.text as usize
    }
}

/// What a pull finds a connection owes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Planned {
    /// This segment.
    Segment(Plan),
    /// Nothing now, with text or the FIN held back: by the peer's window, the
    /// congestion window, the sender's SWS avoidance, the wait for the timer
    /// after an ECN-Echo, text that goes again first, or the octets that one
    /// millisecond may carry with Timestamps.
    Held,
    /// Nothing.
    Nothing,
}

/// A segment, or nothing.
const fn segment_or_nothing(plan: Option<Plan>) -> Planned {
    match plan {
        Some(p) => Planned::Segment(p),
        None => Planned::Nothing,
    }
}

/// The segment a pull writes: its control bits, sequence number and how
/// much text.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The first position it covers.
    pub(crate) seq: u64,
    /// The octets of text.
    pub(crate) text: u64,
    /// The control bits.
    pub(crate) flags: u8,
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// The octets that may go now, before the initial window's segment
    /// count, with `unsent` and effective `mss` already computed.
    #[inline]
    const fn sendable_unsent(&self, unsent: u64, mss: u64) -> u64 {
        let s = &self.incarnation.send;
        if (s.next == s.una) & (unsent <= s.window) {
            return min64(min64(self.incarnation.congestion.cwnd, unsent), mss);
        }
        // New text goes by SND.WND, which stays as it was when an older segment
        // acknowledges data (section 3.10.7.4).
        let open = if s.next == s.max { s.taken } else { s.window };
        let window = min64(open, self.incarnation.congestion.cwnd);
        let usable = sub0(s.una + window, s.next);
        let both = min64(unsent, usable);
        let bracket = matches!(self.settings.nagle, Nagle::Off) | (s.next == s.una);
        let left = sub0(s.edge, s.next);
        // With data in flight, Nagle needs a full segment after the right-edge cap.
        let full = (both >= mss) & (bracket | (left >= mss));
        let all = bracket & (unsent <= usable);
        let half = bracket & (2 * both >= s.max_window);
        if full | all | half | (s.next < s.max) {
            // "The initial transmission MUST be within the window announced
            // by the most recent <ACK>" (RFC 7323 section 2.4).
            min64(min64(both, mss), left)
        } else {
            0
        }
    }

    /// Effective per-segment data cap (RFC 9293 section 3.7.1 MUST-16): equals
    /// `agreed.send_mss` on the steady-state fast path (`cold_mask & COLD_TX == 0`),
    /// and subtracts any SACK option bytes that will be attached to a data
    /// segment so `header_len + text <= IP payload max`.
    #[inline]
    const fn data_mss(&self) -> u64 {
        if (self.incarnation.cold_mask & COLD_TX) == 0 {
            return self.incarnation.agreed.send_mss;
        }
        self.data_mss_cold()
    }

    /// Number of SACK blocks to include on an established ACK segment
    /// (`has_text = true` for data segments, `false` for pure ACKs).
    /// Caps SACK blocks to fit within `agreed.send_mss` (leaving at least 1
    /// data octet when `has_text` is true) so neither data segments nor pure
    /// SACK ACKs overflow a reduced path MTU payload budget.
    #[cold]
    #[inline(never)]
    const fn sack_blocks_cap(&self, has_text: bool) -> usize {
        if !matches!(self.incarnation.agreed.sack, Sack::On) | (self.early.len == 0) {
            return 0;
        }
        let stamps_on = matches!(self.incarnation.agreed.stamps, Stamps::On);
        let max_blocks = if stamps_on { 3usize } else { 4usize };
        let raw = if self.early.len < max_blocks {
            self.early.len
        } else {
            max_blocks
        };
        let mss = self.incarnation.agreed.send_mss;
        if has_text & (mss == 0) {
            return 0;
        }
        let avail = if has_text { mss - 1 } else { mss };
        let fit: u64 = if stamps_on {
            avail / 8
        } else if avail >= 12 {
            (avail - 4) / 8
        } else {
            0
        };
        if (raw as u64) < fit {
            raw
        } else {
            fit as usize
        }
    }

    /// Cold path of [`data_mss`](Self::data_mss) when `COLD_TX` is set. SACK
    /// blocks take eight octets each, and four before them for the option's
    /// kind, its length and two octets of padding. With Timestamps those four
    /// cost nothing more: `send_mss` already leaves twelve octets for an option
    /// of ten, and the two left over hold the kind and the length.
    #[cold]
    #[inline(never)]
    const fn data_mss_cold(&self) -> u64 {
        let blocks = self.sack_blocks_cap(true) as u64;
        if blocks == 0 {
            return self.incarnation.agreed.send_mss;
        }
        let extra = if matches!(self.incarnation.agreed.stamps, Stamps::On) {
            8 * blocks
        } else {
            4 + 8 * blocks
        };
        sub0(self.incarnation.agreed.send_mss, extra)
    }

    /// The octets one segment from SND.NXT takes while `COLD_TX` is set: it
    /// ends where text begins that the peer reported since the timeout ("the
    /// data sender will skip that segment during any later retransmission",
    /// RFC 2018 section 5).
    fn next_mss(&self) -> u64 {
        let mss = self.data_mss_cold();
        let s = &self.incarnation.send;
        let (_, end) = self.sacked.first_hole(s.next, s.max);
        if end < s.max {
            min64(mss, sub0(end, s.next))
        } else {
            mss
        }
    }

    /// SND.NXT, pulled back by a timeout, moves past the text there that the
    /// peer has reported since (RFC 2018 section 5).
    pub(crate) fn skip_sacked(&mut self) {
        let s = &self.incarnation.send;
        let (next, _) = self.sacked.first_hole(s.next, s.max);
        self.incarnation.send.next = next;
    }

    /// As much of the `unsent` octets as the send window, cwnd and one
    /// segment take from SND.NXT.
    #[inline]
    const fn fits(&self, unsent: u64, mss: u64) -> u64 {
        let s = &self.incarnation.send;
        let window = min64(s.window, self.incarnation.congestion.cwnd);
        let room = sub0(s.una + window, s.next);
        min64(min64(room, unsent), mss)
    }

    /// Whether the peer's window has a place for the FIN at `at`: "The range
    /// of new sequence numbers that may be emitted by a TCP implementation
    /// lies between SND.NXT and SND.UNA + SND.WND - 1" (RFC 9293 section 4),
    /// and the FIN takes a sequence number (section 3.4). At SND.UNA it has
    /// one in a zero window too: the peer then closed its window after the
    /// FIN went, and the retransmission timer sends it again.
    #[inline]
    const fn fin_fits(&self, at: u64) -> bool {
        let s = &self.incarnation.send;
        (at < s.una.saturating_add(s.window)) | (at == s.una)
    }

    /// Whether the FIN goes on a segment at SND.NXT carrying `text`
    /// octets: CLOSE was called, the text is the last, and the window has a
    /// place for the FIN after it. A first FIN waits for a window that is
    /// not closed.
    #[inline]
    const fn fin_goes(&self, text: u64, unsent: u64) -> bool {
        let s = &self.incarnation.send;
        let at = s.next.saturating_add(text);
        let goes = match s.fin {
            Fin::None => return false,
            Fin::Queued => {
                // Before our SYN is acknowledged the window of the peer's
                // SYN is all there is.
                (at < s.una.saturating_add(s.taken)) & ((at < s.edge) | (s.una == s.iss))
            }
            Fin::Sent(sent) => (s.next <= sent) & self.fin_fits(at),
        };
        goes & (text == unsent)
    }

    /// Whether this end's FIN is still to go: queued by CLOSE, or sent and
    /// then SND.NXT pulled back to it or below.
    #[inline]
    pub(crate) const fn fin_unsent(&self) -> bool {
        match self.incarnation.send.fin {
            Fin::None => false,
            Fin::Queued => true,
            Fin::Sent(at) => self.incarnation.send.next <= at,
        }
    }

    /// Whether something is still to go from SND.NXT on: text, or the FIN.
    #[inline]
    const fn waits(&self) -> bool {
        (self.unsent() > 0) || self.fin_unsent()
    }

    /// Whether this end probes the peer's window: it is closed, text or the
    /// FIN waits for it, and nothing is outstanding whose retransmission
    /// would ask the peer (RFC 9293 section 3.8.6.1).
    #[inline]
    pub(crate) const fn probing(&self) -> bool {
        let s = &self.incarnation.send;
        (s.window == 0) & (s.max == s.una) & (s.una > s.iss) && self.waits()
    }

    /// When the next probe of the closed window is due: the first one when the
    /// window has been closed for the retransmission timeout (RFC 9293 section
    /// 3.8.6.1, SHLD-29), whatever the persist timer runs for until then, and
    /// from then on when that timer runs out.
    const fn probe_at(&self) -> u64 {
        if self.incarnation.retrans.probe_ms == 0 {
            self.incarnation
                .retrans
                .una_since
                .saturating_add(self.rto_ms())
        } else {
            self.incarnation.timers.persist
        }
    }

    /// What a pull sends now, if anything.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "keeps the plan fused in the row's segment builder"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn plan(&self) -> Planned {
        match self.incarnation.state {
            State::Closed | State::Listen | State::TimeWait => segment_or_nothing(self.plan_ack()),
            State::SynSent => segment_or_nothing(self.plan_syn(SYN)),
            State::SynReceived => self.plan_syn_received(),
            _ => self.plan_open(),
        }
    }

    /// Cold-path planner for `SYN-RECEIVED`: emits the `SYN,ACK` while unsent,
    /// or sends the queued FIN when no data is pending (RFC 9293 §3.10.4) and
    /// the window of the peer's SYN has a place for it after our SYN, else any
    /// owed ACK.
    const fn plan_syn_received(&self) -> Planned {
        if self.incarnation.send.next == self.incarnation.send.iss {
            return segment_or_nothing(self.plan_syn(SYN | ACK));
        }
        if matches!(self.incarnation.send.fin, Fin::Queued)
            && (self.send_buffer.len == 0)
            && self.fin_fits(self.incarnation.send.next)
        {
            return Planned::Segment(Plan {
                flags: FIN | ACK,
                seq: self.incarnation.send.next,
                text: 0,
            });
        }
        segment_or_nothing(self.plan_ack())
    }

    /// The SYN or SYN,ACK while it is not yet sent or is due again.
    const fn plan_syn(&self, flags: u8) -> Option<Plan> {
        if self.incarnation.send.next == self.incarnation.send.iss {
            return Some(Plan {
                flags,
                seq: self.incarnation.send.iss,
                text: 0,
            });
        }
        self.plan_ack()
    }

    /// SEG.SEQ of a segment that takes no sequence number, an acknowledgment
    /// alone or an abort's reset: SND.NXT (`send.max`), also after a timeout
    /// pulled `send.next` below it. While the peer's window is closed it is
    /// SND.UNA, whatever is outstanding past it: the one position the peer
    /// can accept (RFC 9293 section 3.4, "SEG.SEQ = RCV.NXT" for a segment
    /// and a window of length 0).
    pub(crate) const fn empty_seq(&self) -> u64 {
        let s = &self.incarnation.send;
        if (s.window == 0) & (s.una > s.iss) {
            s.una
        } else {
            s.max
        }
    }

    /// An owed acknowledgment alone (RFC 9293 §3.10.7.4), at
    /// [`empty_seq`](Self::empty_seq).
    pub(crate) const fn plan_ack(&self) -> Option<Plan> {
        if self.incarnation.ack_owed
            & !matches!(
                self.incarnation.state,
                State::Closed | State::Listen | State::SynSent
            )
        {
            return Some(Plan {
                flags: ACK,
                seq: self.empty_seq(),
                text: 0,
            });
        }
        None
    }

    /// Text, the FIN, or an owed acknowledgment, in a synchronized state;
    /// the SYN,ACK first in FIN-WAIT-1 entered from SYN-RECEIVED while it
    /// is not yet sent or is due again (section 3.10.4), and a fast
    /// retransmit before new text. When the persist timer has run out with
    /// text held, as much as fits goes anyway (section 3.8.6.2.1, the
    /// override timeout), and into a zero window the probe (section
    /// 3.8.6.1).
    #[allow(
        clippy::inline_always,
        reason = "keeps the plan fused in the row's segment builder"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn plan_open(&self) -> Planned {
        if self.incarnation.send.next == self.incarnation.send.iss {
            return segment_or_nothing(self.plan_syn(SYN | ACK));
        }
        if !matches!(self.incarnation.resend, Resend::No) {
            return self.plan_owed();
        }
        if self.flight.has_retry()
            && let Some(plan) = self.plan_path_retry()
        {
            if self.stamp_held(&plan) {
                return match self.plan_ack() {
                    Some(ack) => Planned::Segment(ack),
                    None => Planned::Held,
                };
            }
            return Planned::Segment(plan);
        }
        self.plan_no_resend()
    }

    /// The next portion of an oversized outstanding packet. Keep the
    /// ordinary send cursor and skip octets the peer has already received.
    /// After a timeout the cursor is back: what lies above it goes again in
    /// its turn, at the new size, and only what lies below it is sent here.
    #[cold]
    fn plan_path_retry(&self) -> Option<Plan> {
        let una = self.incarnation.send.una;
        if self.incarnation.ecn.timer_hold
            || matches!(
                self.incarnation.congestion.recovery,
                congestion::Recovery::Fast
            )
        {
            return None;
        }
        let allowed = min64(
            self.incarnation.send.window,
            self.incarnation.congestion.cwnd,
        );
        let edge = min64(una.saturating_add(allowed), self.incarnation.send.next);
        let edge = if matches!(
            self.incarnation.congestion.recovery,
            congestion::Recovery::Timeout
        ) {
            min64(
                edge,
                max64(una, self.incarnation.send_cold.timer_resent.end),
            )
        } else {
            edge
        };
        let mss = self.incarnation.agreed.send_mss;
        let fin = match self.incarnation.send.fin {
            Fin::Sent(at)
                if self.flight.retries_fin()
                    && self.flight.retry_at() <= at
                    && una <= at
                    && at < edge =>
            {
                let (start, end) = self.sacked.first_hole(at, at + 1);
                if start < end { Some(at) } else { None }
            }
            _ => None,
        };
        if let Some((start, end)) = next_path_retry_hole(&self.flight, &self.sacked, una, edge, mss)
        {
            if una <= self.incarnation.congestion.recover && start != una {
                return None;
            }
            let held = sub0(self.send_buffer.len as u64, sub0(start, una));
            let text = min64(min64(end - start, held), self.data_mss());
            if text == 0 {
                return None;
            }
            let mut plan = self.plan_again(start, text);
            if fin.is_none() {
                plan.flags &= !FIN;
            }
            return Some(plan);
        }
        let Some(at) = fin else {
            return None;
        };
        if una <= self.incarnation.congestion.recover && at != una {
            return None;
        }
        Some(Plan {
            seq: at,
            text: 0,
            flags: ACK | FIN,
        })
    }

    /// Remaining per-millisecond payload byte budget under RFC 7323 §5.4
    /// (`< 2^31` octets per millisecond when Timestamps are agreed, so
    /// `TsClockOk` holds unconditionally even at a stationary clock).
    const fn ts_byte_room(&self) -> u64 {
        if !matches!(self.incarnation.agreed.stamps, Stamps::On) {
            return FAR;
        }
        let used = if self.now > self.incarnation.send_cold.ts_bytes_at {
            0u64
        } else {
            self.incarnation.send_cold.ts_bytes as u64
        };
        sub0(0x7fff_ffff, used)
    }

    /// A segment owed again, ahead of new text; when the scoreboard has
    /// none to give now, what a pull sends otherwise. A segment held by the
    /// per-millisecond timestamp budget (RFC 7323 section 5.4) waits for the
    /// next millisecond; an acknowledgment owed meanwhile goes now, alone
    /// (RFC 9293 section 3.8.6.3), and the segment stays owed.
    #[cold]
    #[inline(never)]
    fn plan_owed(&self) -> Planned {
        match self.plan_resend() {
            Some(p) => {
                if self.stamp_held(&p) {
                    match self.plan_ack() {
                        Some(a) => Planned::Segment(a),
                        None => Planned::Held,
                    }
                } else {
                    Planned::Segment(p)
                }
            }
            None => self.plan_no_resend(),
        }
    }

    /// Whether the segment `p`, owed again, waits for the next millisecond's
    /// timestamp byte budget (RFC 7323 section 5.4).
    const fn stamp_held(&self, p: &Plan) -> bool {
        (p.text > 0) & (p.text > self.ts_byte_room())
    }

    /// Whether this pure ACK leaves a resend pending: it goes ahead of text
    /// that the timestamp budget holds or R2 stops. The first fast
    /// retransmission remains owed until a send uses sequence space.
    /// The prepare clock can advance after planning a timestamp fallback.
    #[cold]
    #[inline(never)]
    fn resend_waits(&self, plan: &Plan) -> bool {
        if plan.flags != ACK
            || plan.seq != self.empty_seq()
            || !self.incarnation.ack_owed
            || matches!(
                self.incarnation.state,
                State::Closed
                    | State::Listen
                    | State::SynSent
                    | State::SynReceived
                    | State::TimeWait
            )
        {
            return false;
        }
        if matches!(
            self.incarnation.congestion.recovery,
            congestion::Recovery::Fast
        ) && matches!(self.incarnation.resend, Resend::First)
        {
            return true;
        }
        matches!(self.plan_resend(), Some(resend) if resend.text > 0)
    }

    /// What goes when nothing is sent again: new text, the FIN, a probe, a
    /// keep-alive or an owed acknowledgment.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "the body of plan_open: fast-path unsent and cold_mask guards stay inline"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn plan_no_resend(&self) -> Planned {
        let unsent = self.unsent();
        #[allow(
            clippy::collapsible_if,
            reason = "nested if keeps unsent == 0 short-circuit ahead of fin and keep-alive checks"
        )]
        if unsent == 0 {
            if matches!(self.incarnation.send.fin, Fin::None)
                & !matches!(
                    self.incarnation.keep_alive_owed,
                    crate::conn::KeepAlive::Owed
                )
            {
                return segment_or_nothing(self.plan_ack());
            }
        }
        #[allow(
            clippy::collapsible_if,
            reason = "nested if keeps single cold_mask test on fast path with tail-call outline"
        )]
        if (self.incarnation.cold_mask & (COLD_TX | COLD_IW | COLD_LIMITED)) != 0 {
            return self.plan_new_cold(unsent);
        }
        let text = if unsent > 0 {
            self.sendable_unsent(unsent, self.incarnation.agreed.send_mss)
        } else {
            0
        };
        self.plan_new_text(unsent, text)
    }

    /// The rest of [`plan_no_resend`](Self::plan_no_resend) once `text` octets of the
    /// `unsent` may go, with no `COLD_TX` work.
    #[allow(clippy::inline_always, reason = "the hot body of plan_no_resend")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    const fn plan_new_text(&self, unsent: u64, text: u64) -> Planned {
        let fin = self.fin_goes(text, unsent);
        if (text > 0) | fin {
            let mut flags = ACK;
            if (text > 0) & (text >= unsent) {
                flags |= PSH;
            }
            if fin {
                flags |= FIN;
            }
            return Planned::Segment(Plan {
                flags,
                seq: self.incarnation.send.next,
                text,
            });
        }
        if reached(self.incarnation.timers.persist, self.now)
            & (self.incarnation.send.max == self.incarnation.send.una)
        {
            let fits = self.fits(unsent, self.incarnation.agreed.send_mss);
            if fits > 0 {
                return Planned::Segment(Plan {
                    flags: ACK | PSH,
                    seq: self.incarnation.send.next,
                    text: fits,
                });
            }
        }
        let owed = self.incarnation.keep_alive_owed;
        // An owed acknowledgment goes first, at SND.NXT: the peer drops a
        // keep-alive's ACK field and window unprocessed (section 3.10.7.4,
        // first check). The keep-alive stays owed and goes next.
        if matches!(owed, crate::conn::KeepAlive::Owed)
            & (self.incarnation.send.max == self.incarnation.send.una)
            & !self.incarnation.ack_owed
        {
            // A keep-alive (section 3.8.4): SEG.SEQ = SND.NXT-1, no data.
            return Planned::Segment(Plan {
                flags: ACK,
                seq: self.incarnation.send.next - 1,
                text: 0,
            });
        }
        match self.plan_ack() {
            Some(p) => Planned::Segment(p),
            None => {
                if (unsent > 0) || self.fin_unsent() {
                    Planned::Held
                } else {
                    Planned::Nothing
                }
            }
        }
    }

    /// As [`sendable_unsent`](Self::sendable_unsent), held to what went
    /// before once the initial window's segments of new text have gone:
    /// "IW = 4 * SMSS bytes and MUST NOT be more than 4 segments", 3 above
    /// an SMSS of 1095 octets, 2 above 2190 (RFC 5681 section 3.1), counted
    /// while SND.UNA = ISS + 1 outside fast recovery. After a lost SYN or
    /// SYN,ACK cwnd starts at one SMSS and the initial window "MUST be one
    /// segment" (the same section); a cwnd of one SMSS from a retransmission
    /// timeout is the loss window instead, and keeps the count. During fast
    /// recovery the recovery congestion window and round budget govern new
    /// text.
    #[inline]
    const fn sendable_counted(&self, unsent: u64, mss: u64) -> u64 {
        let text = self.sendable_unsent(unsent, mss);
        if self.initial_segments_sent() {
            return min64(
                text,
                sub0(self.incarnation.send.max, self.incarnation.send.next),
            );
        }
        text
    }

    /// Whether the initial window's segments of new text have all gone (see
    /// [`sendable_counted`](Self::sendable_counted)).
    const fn initial_segments_sent(&self) -> bool {
        let syn_lost = (self.incarnation.congestion.cwnd <= self.incarnation.congestion.mss)
            & !matches!(
                self.incarnation.congestion.recovery,
                congestion::Recovery::Timeout
            );
        let segments = if syn_lost {
            1
        } else {
            congestion::initial_window_segments(self.incarnation.congestion.mss)
        };
        (self.incarnation.send.una == self.incarnation.send.iss + 1)
            & !matches!(
                self.incarnation.congestion.recovery,
                congestion::Recovery::Fast
            )
            & (self.incarnation.send_cold.iw_sent >= segments)
    }

    /// In fast recovery, whether new text waits: the round's budget is spent
    /// (RFC 5681 section 4.3), or, without SACK, a partial ACK of this episode
    /// (RFC 6582 section 3.2 step 3) showed the repair goes on, and the rest
    /// of the round's budget is kept for the repairs still owed.
    const fn ep_holds_new(&self) -> bool {
        let spent =
            self.incarnation.send_cold.ep_seg_sent >= self.incarnation.send_cold.ep_seg_budget;
        spent | self.ep_repairing()
    }

    /// Without SACK, whether a partial ACK of this episode (RFC 6582 section
    /// 3.2 step 3) showed the repair goes on, or the first unacknowledged
    /// segment is still owed (the fast retransmit a closed window holds
    /// back): the rest of the round's budget is kept for the repairs still
    /// owed.
    const fn ep_repairing(&self) -> bool {
        matches!(self.incarnation.congestion.repair, Repair::Partial)
            & (matches!(self.incarnation.send_cold.ep_partial, PartialAck::Seen)
                | matches!(self.incarnation.resend, Resend::First))
    }

    /// Whether SND.NXT has passed reported text since the timer's last
    /// segment. The loss window went with that segment, and the text past the
    /// gap waits for its ACK (RFC 5681 section 3.1), as in Linux, which sends
    /// one packet after a timeout.
    const fn awaits_resent(&self) -> bool {
        let s = &self.incarnation.send;
        let resent = self.incarnation.send_cold.timer_resent.end;
        matches!(
            self.incarnation.congestion.recovery,
            congestion::Recovery::Timeout
        ) & (s.next < s.max)
            & (s.next > max64(s.una.saturating_add(1), resent))
    }

    /// The rest of [`plan_no_resend`](Self::plan_no_resend) when `COLD_TX`,
    /// `COLD_IW` or `COLD_LIMITED` is set: what was sent before the timeout
    /// goes first, then a segment of Limited Transmit, and new text within the
    /// initial window's count or as ECN, SACK blocks and urgent data allow.
    #[cold]
    #[inline(never)]
    fn plan_new_cold(&self, unsent: u64) -> Planned {
        if self.awaits_resent() {
            return match self.plan_ack() {
                Some(p) => Planned::Segment(p),
                None => Planned::Held,
            };
        }
        if let Some(plan) = self.plan_limited_transmit(unsent) {
            return Planned::Segment(plan);
        }
        if (self.incarnation.cold_mask & COLD_IW) != 0 {
            return self.plan_new_initial(unsent);
        }
        self.plan_new_tx(unsent, false)
    }

    /// With SACK, Limited Transmit needs "(cwnd - pipe) >= 1 SMSS", with
    /// `HighRxt` at `HighACK` (RFC 6675 section 5, steps 3.1 to 3.3).
    fn limited_transmit_room(&self) -> bool {
        if matches!(self.incarnation.agreed.sack, Sack::Off) {
            return true;
        }
        let una = self.incarnation.send.una;
        let mss = self.incarnation.congestion.mss;
        let edge = self.sacked.lost_edge(mss);
        let pipe = self.sacked.pipe(una, self.incarnation.send.max, edge, una);
        sub0(self.incarnation.congestion.cwnd, pipe) >= mss
    }

    /// One fresh segment beyond cwnd, or beyond the initial window's count
    /// of segments, for an eligible duplicate ACK (RFC 3042 section 2), with
    /// SACK only while the pipe leaves room for it.
    fn plan_limited_transmit(&self, unsent: u64) -> Option<Plan> {
        if self.incarnation.send_cold.limited_credit == 0 {
            return None;
        }
        let send = &self.incarnation.send;
        let flight = sub0(send.max, send.una);
        let cwnd = self.incarnation.congestion.cwnd;
        if self.incarnation.ecn.timer_hold
            | (send.next != send.max)
            | ((flight < cwnd) & !self.initial_segments_sent())
            | !self.limited_transmit_room()
        {
            return None;
        }
        let mss = self.incarnation.congestion.mss;
        let data_mss = self.data_mss_cold();
        let limit = min64(send.window, cwnd.saturating_add(2 * mss));
        let usable = sub0(limit, flight);
        let queued = min64(unsent, usable);
        // Limited transmit raises the congestion allowance, while fresh
        // data still follows the ordinary short-segment rule.
        let short_allowed = (matches!(self.settings.nagle, Nagle::Off) | (flight == 0))
            & ((unsent <= usable) | (queued.saturating_add(queued) >= send.max_window));
        let text = min64(min64(unsent, data_mss), self.ts_byte_room());
        if (text == 0) | (text > usable) | ((queued < data_mss) & !short_allowed) {
            return None;
        }
        Some(Plan {
            flags: if text >= unsent { ACK | PSH } else { ACK },
            seq: send.next,
            text,
        })
    }

    /// [`plan_no_resend`](Self::plan_no_resend) while `COLD_IW` is set: as the hot
    /// planner, or the `COLD_TX` one when that bit is set too, with the
    /// initial window's segment count.
    #[allow(clippy::inline_always, reason = "one call, from plan_new_cold")]
    #[inline(always)]
    fn plan_new_initial(&self, unsent: u64) -> Planned {
        if (self.incarnation.cold_mask & COLD_TX) != 0 {
            return self.plan_new_tx(unsent, true);
        }
        let text = if unsent > 0 {
            self.sendable_counted(unsent, self.incarnation.agreed.send_mss)
        } else {
            0
        };
        self.plan_new_text(unsent, text)
    }

    /// The `COLD_TX` planner; `counted` applies the initial window's segment
    /// count.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "one body for plan_new_cold and plan_new_initial"
    )]
    #[inline(always)]
    fn plan_new_tx(&self, unsent: u64, counted: bool) -> Planned {
        if self.incarnation.ecn.timer_hold {
            return self.plan_ecn_hold(unsent);
        }
        let mss = self.next_mss();
        let ts_room = self.ts_byte_room();
        let in_fast = matches!(
            self.incarnation.congestion.recovery,
            congestion::Recovery::Fast
        );
        let ep_capped = in_fast & self.ep_holds_new();
        // A FIN without text may use one remaining segment in the round,
        // except while partial ACKs are being repaired without SACK: the
        // round's budget is kept for the repair still owed (RFC 5681 section
        // 4.3, RFC 6582 section 3.2 step 3), as for text.
        let empty_fin_credit = (unsent == 0)
            & !self.ep_repairing()
            & (self.incarnation.send_cold.ep_seg_sent < self.incarnation.send_cold.ep_seg_budget);
        if !ep_capped | empty_fin_credit {
            let text = if (unsent > 0) & (ts_room > 0) {
                let sendable = if counted {
                    self.sendable_counted(unsent, mss)
                } else {
                    self.sendable_unsent(unsent, mss)
                };
                let raw = min64(sendable, ts_room);
                if in_fast & matches!(self.incarnation.congestion.repair, Repair::Sack) {
                    let pipe_cwnd = sub0(
                        self.incarnation.congestion.cwnd,
                        self.incarnation.send_cold.sack_resent,
                    );
                    let pipe_win = min64(self.incarnation.send.window, pipe_cwnd);
                    let pipe_room = sub0(
                        self.incarnation.send.una.saturating_add(pipe_win),
                        self.incarnation.send.next,
                    );
                    // RFC 6675 section 5, steps C and C.5: new data goes
                    // only while "cwnd - pipe >= 1 SMSS".
                    let cwnd_room = sub0(
                        self.incarnation.send.una.saturating_add(pipe_cwnd),
                        self.incarnation.send.next,
                    );
                    if cwnd_room < self.incarnation.congestion.mss {
                        0
                    } else {
                        min64(raw, pipe_room)
                    }
                } else {
                    raw
                }
            } else {
                0
            };
            let fin = self.fin_goes(text, unsent);
            if (text > 0) | fin {
                let mut flags = ACK;
                if (text > 0) & (text >= unsent) {
                    flags |= PSH;
                }
                if fin {
                    flags |= FIN;
                }
                return Planned::Segment(Plan {
                    flags,
                    seq: self.incarnation.send.next,
                    text,
                });
            }
        }
        if !ep_capped
            & reached(self.incarnation.timers.persist, self.now)
            & (self.incarnation.send.max == self.incarnation.send.una)
        {
            let fits = min64(self.fits(unsent, mss), ts_room);
            if fits > 0 {
                return Planned::Segment(Plan {
                    flags: ACK | PSH,
                    seq: self.incarnation.send.next,
                    text: fits,
                });
            }
        }
        if let Some(plan) = self.plan_ask() {
            return Planned::Segment(plan);
        }
        match self.plan_ack() {
            Some(p) => Planned::Segment(p),
            None => {
                if (unsent > 0) || self.fin_unsent() {
                    Planned::Held
                } else {
                    Planned::Nothing
                }
            }
        }
    }

    /// The empty segment before SND.UNA that asks the peer for an ACK: the
    /// probe of a closed window (section 3.8.6.1), or a keep-alive (section
    /// 3.8.4). An owed acknowledgment goes first, from SND.UNA on: the peer
    /// drops this segment's ACK field and window unprocessed (section
    /// 3.10.7.4, first check). Only one goes before a probe: the peer could
    /// ask for the next one each time the row has its turn.
    const fn plan_ask(&self) -> Option<Plan> {
        let s = &self.incarnation.send;
        let probe = self.incarnation.retrans.probe_owed;
        let goes = if self.probing() {
            matches!(probe, crate::conn::Probe::Next)
                | ((matches!(probe, crate::conn::Probe::Owed) | reached(self.probe_at(), self.now))
                    & !self.incarnation.ack_owed)
        } else {
            matches!(
                self.incarnation.keep_alive_owed,
                crate::conn::KeepAlive::Owed
            ) & (s.max == s.una)
                & !self.incarnation.ack_owed
        };
        if goes {
            return Some(Plan {
                flags: ACK,
                seq: s.next - 1,
                text: 0,
            });
        }
        None
    }

    /// Plans output while `ecn.timer_hold` suppresses new data until RTO
    /// expires (RFC 3168 section 6.1.2, `EceTimerOk`), outlined off the fast
    /// path. Retransmissions in `[SND.UNA, SND.MAX)` and pure FINs carry zero
    /// new data octets and are never held, nor is an empty segment: an
    /// acknowledgment, a keep-alive or a probe.
    #[cold]
    #[inline(never)]
    fn plan_ecn_hold(&self, unsent: u64) -> Planned {
        let mss = self.next_mss();
        let ts_room = self.ts_byte_room();
        let fin_sent = matches!(self.incarnation.send.fin, Fin::Sent(_));
        let retransmit_room = sub0(self.incarnation.send.max, self.incarnation.send.next);
        if (retransmit_room > 0) & (unsent > 0) & (mss > 0) & (ts_room > 0) {
            let text = min64(
                min64(self.sendable_unsent(unsent, mss), retransmit_room),
                ts_room,
            );
            if text > 0 {
                let fin = fin_sent & self.fin_goes(text, unsent);
                let mut flags = ACK | PSH;
                if fin {
                    flags |= FIN;
                }
                return Planned::Segment(Plan {
                    flags,
                    seq: self.incarnation.send.next,
                    text,
                });
            }
        }
        if fin_sent & self.fin_goes(0, unsent) {
            return Planned::Segment(Plan {
                flags: ACK | FIN,
                seq: self.incarnation.send.next,
                text: 0,
            });
        }
        if let Some(plan) = self.plan_ask() {
            return Planned::Segment(plan);
        }
        match self.plan_ack() {
            Some(p) => Planned::Segment(p),
            None => {
                if (unsent > 0) || self.fin_unsent() {
                    Planned::Held
                } else {
                    Planned::Nothing
                }
            }
        }
    }

    /// The segment owed again, if the scoreboard has one to give now.
    #[cold]
    #[inline(never)]
    fn plan_resend(&self) -> Option<Plan> {
        if matches!(self.incarnation.resend, Resend::Lost) {
            self.plan_lost()
        } else {
            self.plan_first()
        }
    }

    /// A fast retransmit, or a partial acknowledgment's (RFC 5681 section
    /// 3.2, step 3; RFC 6582 section 3.2, step 3): the first unacknowledged
    /// segment, at most one SMSS; with a scoreboard, from the first
    /// position past `HighRxt` that is not `SACKed`. It stays in the send
    /// window, ending by SND.UNA + SND.WND (RFC 9293 section 3.8.6.2.1:
    /// the sender sends no data past the right edge of the window). With
    /// no octet and no FIN to send again, none: what a pull sends is then
    /// what [`plan_no_resend`](Self::plan_no_resend) plans.
    fn plan_first(&self) -> Option<Plan> {
        let s = &self.incarnation.send;
        if (s.window == 0)
            & (s.next == s.una)
            & (s.una < s.max)
            & !matches!(
                self.incarnation.congestion.recovery,
                congestion::Recovery::Fast
            )
            & (self.unsent() > 0)
            & (self.data_mss() > 0)
        {
            return Some(Plan {
                flags: ACK | PSH,
                seq: s.una,
                text: 1,
            });
        }
        let from = max64(s.una, min64(self.incarnation.send_cold.rxt, s.max));
        let (h_start, h_end) = self.sacked.first_hole(from, s.max);
        let (start, avail) = if (self.sacked.len > 0) & (h_start < h_end) {
            let held = sub0(self.send_buffer.len as u64, sub0(h_start, s.una));
            (h_start, min64(h_end - h_start, held))
        } else {
            (
                s.una,
                min64(sub0(s.max, s.una), self.send_buffer.len as u64),
            )
        };
        let room = sub0(s.una.saturating_add(s.window), start);
        let p = self.plan_again(start, min64(min64(avail, self.data_mss()), room));
        // A start the scoreboard moved past SND.UNA stays within cwnd, as in
        // `plan_lost` (RFC 5681 section 2).
        if ((p.text == 0) & ((p.flags & FIN) == 0))
            | ((start > s.una)
                & (start.saturating_add(p.text)
                    > s.una.saturating_add(self.incarnation.congestion.cwnd)))
        {
            return None;
        }
        Some(p)
    }

    /// A lost segment (RFC 6675 section 4, `NextSeg` rule 1): from the
    /// first position past `HighRxt` that is not `SACKed` and is lost, at
    /// most one SMSS, when it lies in cwnd (RFC 5681 section 2: no data
    /// "with a sequence number higher than the sum of the highest
    /// acknowledged sequence number and the minimum of cwnd and rwnd"),
    /// and in the send window, ending by SND.UNA + SND.WND.
    fn plan_lost(&self) -> Option<Plan> {
        let s = &self.incarnation.send;
        let from = max64(s.una, self.incarnation.send_cold.rxt);
        let edge = self.sacked.lost_edge(self.incarnation.congestion.mss);
        let (h_start, h_end) = self.sacked.first_hole(from, edge);
        if h_start >= h_end {
            return None;
        }
        let held = sub0(self.send_buffer.len as u64, sub0(h_start, s.una));
        let room = sub0(s.una.saturating_add(s.window), h_start);
        let text = min64(min64(min64(h_end - h_start, held), self.data_mss()), room);
        if (text == 0)
            | (h_start.saturating_add(text)
                > s.una.saturating_add(self.incarnation.congestion.cwnd))
        {
            return None;
        }
        Some(self.plan_again(h_start, text))
    }

    /// The segment of `text` octets from `start`, sent before; the FIN
    /// with it when it is the last outstanding and the window has a place
    /// for it.
    const fn plan_again(&self, start: u64, text: u64) -> Plan {
        let fin = match self.incarnation.send.fin {
            Fin::Sent(at) => (start + text == at) & self.fin_fits(at),
            _ => false,
        };
        let mut flags = ACK;
        let text_end = max64(
            self.incarnation.send.una,
            self.incarnation.send.iss.saturating_add(1),
        )
        .saturating_add(self.send_buffer.len as u64);
        if (text > 0) & (start + text >= text_end) {
            flags |= PSH;
        }
        if fin {
            flags |= FIN;
        }
        Plan {
            flags,
            seq: start,
            text,
        }
    }

    /// A segment went at `start` with `text` octets while one was owed
    /// again, SND.MAX at `prev_max` before it. When it was sent before,
    /// `HighRxt` follows it (RFC 6675 section 5, step C.2), and with SACK
    /// cwnd falls by its octets, which are in the pipe now (step C.4). The
    /// first unacknowledged segment is owed once; lost segments while the
    /// pipe has a segment of room (step C.5).
    #[allow(
        clippy::inline_always,
        reason = "stores only, inside the branch sent already takes: a call there costs every segment sent"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    const fn resent(&mut self, start: u64, text: u64, prev_max: u64) {
        if (start >= prev_max) | (text == 0) {
            self.incarnation.resend = Resend::No;
            return;
        }
        self.incarnation.send_cold.rxt = start + text;
        if matches!(self.incarnation.congestion.repair, Repair::Sack) {
            self.incarnation.send_cold.sack_resent =
                self.incarnation.send_cold.sack_resent.saturating_add(text);
        }
        if matches!(self.incarnation.resend, Resend::First) {
            self.incarnation.resend = Resend::No;
            return;
        }
        self.incarnation.send_cold.room = sub0(self.incarnation.send_cold.room, text);
        if (self.incarnation.send_cold.room < self.incarnation.congestion.mss)
            | (self.incarnation.send_cold.ep_seg_sent.saturating_add(1)
                >= self.incarnation.send_cold.ep_seg_budget)
        {
            self.incarnation.resend = Resend::No;
        }
    }

    /// Populates up to `max_blocks` SACK blocks from `recv.early`, placing the
    /// block containing the triggering segment (`early_last`) first and filling
    /// the remaining blocks in most-recently-reported order (RFC 2018 section 4).
    fn fill_sack(&self, options: &mut Summary, max_blocks: usize) {
        if max_blocks == 0 {
            return;
        }
        let rows = self.early.rows.as_ref();
        let len = self.early.len;
        let first = if self.incarnation.recv_cold.early_last < len {
            self.incarnation.recv_cold.early_last
        } else {
            0
        };
        let mut used = [len; 4];
        let mut out = if first < len {
            options.sack[0] = SackBlock {
                left: wire(rows[first].start),
                right: wire(rows[first].end),
            };
            used[0] = first;
            1usize
        } else {
            0usize
        };
        // Fill remaining slots from the most recently reported first-SACK
        // block starts (`recv_cold.sack_recent`, newest first).
        let mut r = 0usize;
        let rlen = self.incarnation.recv_cold.sack_recent_len;
        while (r < rlen) & (r < 4) & (out < max_blocks) {
            let pos = self.incarnation.recv_cold.sack_recent[r];
            let j = find_run_covering(rows, len, pos);
            if (j < len) & !used_contains(&used, out, j) & (out < 4) {
                let run = rows[j];
                options.sack[out] = SackBlock {
                    left: wire(run.start),
                    right: wire(run.end),
                };
                used[out] = j;
                out += 1;
            }
            r += 1;
        }
        // Fill any remaining slots with held runs not yet listed.
        let mut i = 0usize;
        while (i < len) & (out < max_blocks) {
            if !used_contains(&used, out, i) & (out < 4) {
                options.sack[out] = SackBlock {
                    left: wire(rows[i].start),
                    right: wire(rows[i].end),
                };
                used[out] = i;
                out += 1;
            }
            i += 1;
        }
        options.sack_len = out as u8;
    }

    /// The options of a segment with control bits `flags`: on a SYN, the
    /// MSS, the window scale, timestamps and SACK-Permitted this end offers
    /// (on a SYN,ACK only those the peer's SYN offered); else timestamps
    /// when agreed and SACK blocks when agreed and early runs are held.
    #[inline]
    fn options(&self, flags: u8, has_text: bool) -> Summary {
        let mut options = Summary::absent();
        let stamps_on = matches!(self.incarnation.agreed.stamps, Stamps::On);
        let syn = flags & SYN != 0;
        let active_syn = syn & (flags & ACK == 0);
        if stamps_on | (active_syn & self.syn_timestamp_offer()) {
            options.timestamps = Some(Timestamps {
                value: self.tx_tsval(),
                echo: if active_syn {
                    0
                } else {
                    self.incarnation.ts_recent
                },
            });
        }
        if syn {
            options.mss = Some(self.incarnation.agreed.receive_mss as u16);
            // On a SYN,ACK only when the peer's SYN carried the option
            // (RFC 7323 section 2.2), which agrees scaling.
            let scaled = matches!(self.incarnation.agreed.scaling, Scaling::On);
            if active_syn | scaled {
                options.window_scale = Some(self.incarnation.agreed.receive_shift);
            }
            let sack_on = matches!(self.incarnation.agreed.sack, Sack::On);
            options.sack_permitted = if active_syn | sack_on {
                Permitted::Yes
            } else {
                Permitted::No
            };
            return options;
        }
        if (flags & ACK != 0) & (self.early.len > 0) {
            let cap = self.sack_blocks_cap(has_text);
            if cap > 0 {
                self.fill_sack(&mut options, cap);
            }
        }
        options
    }

    /// The unscaled window on a SYN, or the scaled window on a later
    /// segment. Keep the last advertised edge when the next encodable
    /// window fits (RFC 7323 sections 2.2 and 2.4).
    #[inline]
    const fn window_field(&self, flags: u8) -> u16 {
        if flags & SYN != 0 {
            return min64(self.window_offered(), 65535) as u16;
        }
        let row = &self.incarnation;
        let shift = row.agreed.receive_shift;
        let field = min64(self.window_offered() >> shift, 65535);
        if shift == 0 {
            return field as u16;
        }

        // The receive edge retains earlier promises. The last ACK may
        // have rounded it down from its own acknowledgment number.
        let previous =
            row.last_ack_sent + ((sub0(row.recv.edge, row.last_ack_sent) >> shift) << shift);
        let kept = sub0(previous, row.recv.next);
        let unit = 1u64 << shift;
        let rounded = kept.saturating_add(unit - 1) >> shift;
        if rounded > field && rounded <= 65535 {
            let window = rounded << shift;
            if window <= self.room() && row.recv.next.saturating_add(window) < crate::seq::LIMIT - 1
            {
                return rounded as u16;
            }
        }
        field as u16
    }

    /// Whether the segment needs the full header builder: a SYN's options,
    /// SACK blocks, ECN flags or the URG pointer. All others, with or without
    /// Timestamps, take the fast 20/32-byte established header writer. With
    /// `COLD_TX` clear the row holds none of the three.
    #[inline]
    const fn needs_full_header(&self, plan: &Plan) -> bool {
        ((plan.flags & SYN) != 0)
            | ((self.incarnation.cold_mask & COLD_TX) != 0
                && ((self.early.len > 0)
                    | matches!(self.incarnation.agreed.ecn, Ecn::On)
                    | self.incarnation.send_cold.urgent_active))
    }

    /// The header of the planned segment with window field `window`,
    /// including ECN flags (RFC 3168) and the URG pointer (RFC 9293
    /// sections 3.8.5 and 3.10.2).
    #[allow(clippy::inline_always, reason = "one body with the header it fills")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn outgoing(&self, plan: &Plan, window: u16) -> Outgoing {
        let ack = if plan.flags & ACK != 0 {
            wire(self.incarnation.recv.next)
        } else {
            0
        };
        let mut flags = plan.flags;
        let syn = flags & SYN != 0;
        let ecn_on = matches!(self.incarnation.agreed.ecn, Ecn::On);
        let ecn_enabled = matches!(self.incarnation.ecn.enabled, Ecn::On);
        if syn {
            if (flags & ACK == 0) & ecn_enabled {
                flags |= ECE | CWR;
            } else if (flags & ACK != 0) & ecn_on {
                flags |= ECE;
            }
        } else if ecn_on {
            if self.incarnation.ecn.ece_owed & (flags & ACK != 0) {
                flags |= ECE;
            }
            if self.incarnation.ecn.cwr_owed
                & (plan.text > 0)
                & (plan.seq.saturating_add(plan.text) > self.incarnation.send.max)
                & (self.incarnation.send.window > 0)
            {
                flags |= CWR;
            }
        }
        let urgent = if self.incarnation.send_cold.urgent_active
            & !syn
            & (plan.seq >= self.incarnation.send.una)
            & (self.incarnation.send_cold.urgent > plan.seq)
        {
            flags |= URG;
            min64(self.incarnation.send_cold.urgent - plan.seq, 65535) as u16
        } else {
            0u16
        };
        Outgoing {
            source_port: self.incarnation.ends.local_port,
            destination_port: self.incarnation.ends.remote_port,
            sequence: wire(plan.seq),
            acknowledgment: ack,
            flags,
            window,
            urgent,
            options: self.options(plan.flags, plan.text > 0),
        }
    }

    /// The planned segment's header, sized once: its window field and
    /// length. `None` when its options do not fit forty octets.
    #[inline]
    #[must_use]
    pub(crate) fn build(&self, plan: &Plan) -> Option<Built> {
        let window = self.window_field(plan.flags);
        let text = plan.text as usize;
        if !self.needs_full_header(plan) {
            let header = if matches!(self.incarnation.agreed.stamps, Stamps::On) {
                32
            } else {
                20
            };
            if text <= 65515 - header {
                return Some(Built {
                    plan: *plan,
                    header,
                    window,
                });
            }
        }
        match self.full_header_len(plan, window, text) {
            Some(header) => Some(Built {
                plan: *plan,
                header,
                window,
            }),
            None => None,
        }
    }

    /// Sizes a full-option header (SYN, SACK, ECN, or URG), out of line.
    #[cold]
    #[inline(never)]
    fn full_header_len(&self, plan: &Plan, window: u16, text: usize) -> Option<usize> {
        let outgoing = self.outgoing(plan, window);
        segment::header_len(&self.incarnation.ends.network, &outgoing, 0, text)
    }

    /// Writes the built segment into `out`, as long as its header and
    /// text: the header, then the text from its place in the send buffer,
    /// copied and summed into the checksum in one pass. Answers whether
    /// it was written.
    #[inline]
    pub(crate) fn write(&self, built: &Built, out: &mut [u8]) -> bool {
        let header = built.header;
        let text = built.plan.text as usize;
        if out.len() != header + text {
            return false;
        }
        let mut sum = if self.needs_full_header(&built.plan) {
            let Some(s) = self.begin_syn(built, &mut out[..header], text) else {
                return false;
            };
            s
        } else {
            let ack = if built.plan.flags & ACK != 0 {
                wire(self.incarnation.recv.next)
            } else {
                0
            };
            let timestamps = if matches!(self.incarnation.agreed.stamps, Stamps::On) {
                Some((self.tx_tsval(), self.incarnation.ts_recent))
            } else {
                None
            };
            let Some(s) = segment::begin_established(
                self.incarnation.tx_base_sum,
                self.incarnation.tx_max_len,
                self.incarnation.ends.local_port,
                self.incarnation.ends.remote_port,
                wire(built.plan.seq),
                ack,
                built.plan.flags,
                built.window,
                timestamps,
                &mut out[..header],
                text,
            ) else {
                return false;
            };
            s
        };
        if text > 0 {
            let offset = sub0(built.plan.seq, self.incarnation.send.una) as usize;
            self.copy_text(&mut sum, offset, &mut out[header..]);
        }
        segment::seal(&mut out[..header], &sum);
        true
    }

    /// Writes a SYN or SYN,ACK header (handshake options), out of line.
    #[cold]
    fn begin_syn(&self, built: &Built, header: &mut [u8], text: usize) -> Option<Internet> {
        let outgoing = self.outgoing(&built.plan, built.window);
        segment::begin(&self.incarnation.ends.network, &outgoing, &[], header, text)
    }

    /// Copies the text at `offset` past SND.UNA into `out`, as long, adding
    /// it to `sum`.
    #[inline]
    fn copy_text(&self, sum: &mut Internet, offset: usize, out: &mut [u8]) {
        let (first, second) = self.send_buffer.run_at(offset, out.len());
        let split = first.len();
        let _ = sum.copy(first, &mut out[..split]);
        if !second.is_empty() {
            let _ = sum.copy(second, &mut out[split..]);
        }
    }

    /// RFC 5681 section 4.1 restart after idle (RFC 9438 section 5.8), at
    /// `now`, before a segment with text is built: when no text went for
    /// longer than the RTO, cwnd is set to no more than the initial window
    /// "before beginning transmission". Whether cwnd fell, so the segment
    /// is planned again under it. Text the layer below put off is not asked
    /// again: its transmission began when that layer was given it, as one in
    /// Linux begins with the write. The restart answers no ECN-Echo, so it
    /// owes no CWR (RFC 3168 section 6.1.2).
    #[cold]
    #[inline(never)]
    #[must_use]
    pub(crate) const fn restart_after_idle(&mut self, now: u64) -> bool {
        if matches!(
            self.incarnation.retrans.first_handoff,
            FirstHandoff::Deferred
        ) {
            return false;
        }
        let congestion = self.incarnation.congestion;
        let prev_cwnd = congestion.cwnd;
        if prev_cwnd <= congestion::initial_window(congestion.mss) {
            // No window reduction. CUBIC keeps its stage and accounts for
            // any application-limited time on the next ACK that grows it.
            return false;
        }
        let idle = sub0(now, self.incarnation.last_send);
        let rto = self.rto_ms();
        let algo = self.settings.algorithm;
        match algo {
            Algorithm::Reno => {
                self.incarnation.congestion =
                    congestion::idle_restart(self.incarnation.congestion, idle, rto);
            }
            #[cfg(feature = "cubic")]
            Algorithm::Cubic => {
                let (c, cb) = congestion::cubic_idle_restart(
                    self.incarnation.congestion,
                    self.incarnation.cc.cubic,
                    idle,
                    rto,
                );
                self.incarnation.congestion = c;
                self.incarnation.cc.cubic = cb;
            }
        }
        self.incarnation.congestion.cwnd < prev_cwnd
    }

    /// What few segments leave to record once they went, out of line: the
    /// credit of Limited Transmit, the segments of the initial window, a probe
    /// of a closed window, the CWR that was owed, what goes again after a
    /// timeout or in fast recovery, the range of the last loss, and the octets
    /// sent in this millisecond with Timestamps.
    #[cold]
    #[inline(never)]
    const fn sent_cold(&mut self, plan: &Plan, prev_max: u64, end: u64, now: u64) {
        let counted =
            (self.incarnation.send_cold.limited_credit > 0) && self.initial_segments_sent();
        let row = &mut self.incarnation;
        if (row.send_cold.limited_credit > 0)
            & (plan.text > 0)
            & (plan.seq == prev_max)
            & ((sub0(prev_max, row.send.una) >= row.congestion.cwnd) | counted)
        {
            row.send_cold.limited_credit -= 1;
            row.send_cold.limited_sent = row.send_cold.limited_sent.saturating_add(plan.text);
        }
        if (row.cold_mask & COLD_IW) != 0 {
            if (plan.text > 0) & (end > prev_max) {
                row.send_cold.iw_sent = row.send_cold.iw_sent.saturating_add(1);
            }
            // With `COLD_TX` clear none of the work below applies.
            if (row.cold_mask & COLD_TX) == 0 {
                return;
            }
        }
        if self.incarnation.send.window == 0 {
            self.sent_zwp(plan, end, now);
        }
        let row = &mut self.incarnation;
        if row.ecn.cwr_owed
            & matches!(row.agreed.ecn, Ecn::On)
            & (plan.flags & SYN == 0)
            & (plan.text > 0)
            & (plan.seq.saturating_add(plan.text) > prev_max)
            & (row.send.window > 0)
        {
            row.ecn.cwr_owed = false;
            self.refresh_cold_mask();
        }
        let row = &mut self.incarnation;
        if matches!(row.congestion.recovery, congestion::Recovery::Timeout)
            & (plan.seq < prev_max)
            & (end > plan.seq)
            // Before our SYN is acknowledged there is no zero-window regime: every
            // resend counts.
            & ((row.send.window > 0)
                | ((plan.flags & SYN) != 0)
                | (row.send.una == row.send.iss))
        {
            row.send_cold.timer_resent = timer_resent(
                row.send_cold.timer_resent,
                row.send.una,
                plan.seq,
                min64(end, prev_max),
            );
        }
        if matches!(row.congestion.recovery, congestion::Recovery::Fast) & (end > plan.seq) {
            row.send_cold = round_sent(row.send_cold, &row.rtt, row.min_rtt_sample, plan.seq, now);
        }
        if (row.send_cold.prev_loss_end != 0)
            & !matches!(row.congestion.recovery, congestion::Recovery::Fast)
            & (row.send.una == row.send_cold.prev_loss_start)
            & (row.send.max > row.send_cold.prev_loss_end)
        {
            row.send_cold.prev_loss_end = row.send.max;
        }
        if matches!(row.agreed.stamps, Stamps::On) & (plan.text > 0) {
            let delta = plan.text as u32;
            if now > row.send_cold.ts_bytes_at {
                row.send_cold.ts_bytes_at = now;
                row.send_cold.ts_bytes = delta;
            } else {
                row.send_cold.ts_bytes = row.send_cold.ts_bytes.saturating_add(delta);
            }
        }
    }

    /// The segment that just went into a closed window sent text or the FIN
    /// again (RFC 9293 section 3.8.6.1, MUST-37): tracks `probe_since` (first
    /// unanswered transmission covering SND.UNA after the last zero-window
    /// ACK) and `probe_answered`/`probe_seen` unconditionally regardless of
    /// `idle_on()`. Text and a FIN alone are alike: only an ACK after the
    /// resend answers it, whatever answered an earlier one. After empty
    /// probes ([`sent_probe`](Self::sent_probe)) it starts its own wait.
    #[cold]
    #[inline(never)]
    const fn sent_zwp(&mut self, plan: &Plan, end: u64, now: u64) {
        if (plan.flags & SYN) != 0 {
            return;
        }
        if (end > plan.seq)
            & (plan.seq <= self.incarnation.send.una)
            & (end > self.incarnation.send.una)
            & ((self.incarnation.retrans.probe_since == FAR)
                | (self.incarnation.retrans.probe_ms != 0))
        {
            self.incarnation.retrans.probe_since = now;
        }
        // Text or a FIN at SND.UNA asks as a probe does, whatever its length.
        if (plan.seq == self.incarnation.send.una) & ((plan.text > 0) | ((plan.flags & FIN) != 0)) {
            self.incarnation.probe_answered = Answered::No;
            self.incarnation.retrans.probe_seen = true;
        }
    }

    /// The probe of a closed window went at `now` (RFC 9293 section 3.8.6.1):
    /// the next one waits one RTO, and from then on twice as long as the last
    /// (SHLD-30), up to the RTO's ceiling.
    #[cold]
    #[inline(never)]
    const fn sent_probe(&mut self, now: u64) {
        let rto = self.rto_ms();
        let row = &mut self.incarnation;
        if row.retrans.probe_ms == 0 {
            row.retrans.probe_ms = rto;
            // Text the link put off waits for the window now, and its retry
            // timer ends. Under the ECN hold the timer is the hold's.
            row.retrans.first_handoff = FirstHandoff::None;
            if !row.ecn.timer_hold {
                row.timers.retransmit = FAR;
            }
        } else {
            let doubled = row.retrans.probe_ms.saturating_add(row.retrans.probe_ms);
            row.retrans.probe_ms = match row.rtt_config.parameters().3 {
                Some(ceiling) => min64(doubled, ceiling),
                None => doubled,
            };
        }
        // The count runs on from the time a probe was first put off.
        if row.retrans.probe_since == FAR {
            row.retrans.probe_since = now;
            row.retrans.retransmissions = 0;
            row.retrans.r1_advised = false;
        }
        row.retrans.probe_owed = crate::conn::Probe::No;
        row.timers.persist = now.saturating_add(row.retrans.probe_ms);
    }

    /// Updates Karn's own-clock RTT tracking on an occupying segment.
    #[inline]
    const fn sent_karn(&mut self, seq: u64, end: u64, prev_max: u64, now: u64) {
        if seq < prev_max {
            self.incarnation.karn.active = false;
        } else if !self.incarnation.karn.active {
            self.incarnation.karn.seq = end;
            self.incarnation.karn.sent_at = now;
            self.incarnation.karn.active = true;
        }
    }

    /// IP refused a segment of this row after `sent` took it as gone. After
    /// a retransmission timeout the rest of the flight goes again from
    /// SND.UNA at the next expiry (RFC 6298 section 5.4 retransmits "the
    /// earliest segment that has not been acknowledged"), not past the
    /// refused range. So the timer's retransmissions stay one run
    /// (`timer_resent`), which RFC 5681 section 3.1 is read by. A refused
    /// segment that occupied no sequence space (an acknowledgment alone) sent
    /// nothing of the flight, so SND.NXT stays where it was.
    #[cold]
    #[inline(never)]
    pub(crate) const fn refused_after_sent(&mut self, plan: &Plan) {
        let occupied = (plan.text > 0) | (plan.flags & (SYN | FIN) != 0);
        if occupied
            & matches!(
                self.incarnation.congestion.recovery,
                congestion::Recovery::Timeout
            )
        {
            if self.incarnation.send.next == self.incarnation.send.una
                && self.incarnation.send.next != self.incarnation.send.max
                && self.incarnation.timers.persist != FAR
            {
                // A persist deadline at SND.UNA no longer applies
                // once the send cursor moves above it.
                self.incarnation.timers.persist = FAR;
                self.incarnation.timers.settle();
            }
            self.incarnation.send.next = self.incarnation.send.max;
        }
    }

    /// The state after the built segment went at `now`: the window it
    /// offered is the one offered from now on.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "once for every segment sent: keeps post-send state update inlined with lazy rto and dirty timer tracking"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn sent(&mut self, built: &Built, now: u64) {
        self.incarnation.wait_v6 = 0;
        let plan = &built.plan;
        let prev_max = self.incarnation.send.max;
        let data_end = plan.seq + plan.text;
        let mut repairs_fin = false;
        if plan.seq < prev_max && (plan.text > 0 || (plan.flags & FIN) != 0) {
            if self.flight.has_retry()
                && plan.seq < self.incarnation.send.next
                && self.incarnation.send.window > 0
                && matches!(self.incarnation.resend, Resend::No)
                && !matches!(
                    self.incarnation.congestion.recovery,
                    congestion::Recovery::Fast
                )
            {
                repairs_fin = self.flight.retries_fin();
                if plan.text > 0 {
                    self.flight.repaired(
                        self.incarnation.send.una,
                        plan.seq,
                        data_end,
                        self.incarnation.agreed.send_mss,
                    );
                }
            } else if plan.text > 0 {
                self.flight.retransmitted(
                    plan.seq,
                    min64(data_end, prev_max),
                    self.incarnation.send.una,
                );
            }
        }
        if !matches!(self.incarnation.resend, Resend::No)
            && ((plan.text > 0) || !self.resend_waits(plan))
        {
            self.resent(plan.seq, plan.text, prev_max);
        }
        let syn_fin = plan.flags & (SYN | FIN);
        let idle = self.idle_on();
        let mut timer_changed = idle;
        if idle {
            self.idle_sent(plan, now);
        }
        let end = if syn_fin == 0 {
            data_end
        } else {
            let fin = u64::from(syn_fin & FIN != 0);
            let syn = u64::from(syn_fin & SYN != 0);
            if fin != 0 {
                self.flight.record_fin(
                    plan.text + built.header as u64,
                    repairs_fin,
                    plan.seq < prev_max,
                );
                self.incarnation.send.fin = Fin::Sent(data_end);
                self.after_fin_sent();
            }
            data_end + syn + fin
        };
        let occupies = end != plan.seq;
        // Karn's marker runs with or without Timestamps (own-clock RTT is
        // preferred for data sent once), so a resend clears it either way,
        // including a SYN,ACK resent after a crossing SYN agreed Timestamps.
        if occupies {
            self.sent_karn(plan.seq, end, prev_max, now);
        }
        // An empty ACK's position is not the retransmission cursor's. Only a segment using sequence space advances that cursor.
        if occupies & (end > self.incarnation.send.next) {
            self.incarnation.send.next = end;
        }
        if end > self.incarnation.send.max {
            self.incarnation.send.max = end;
            let fresh = max64(plan.seq, prev_max);
            if data_end > fresh {
                let una = self.incarnation.send.una;
                let once = if plan.seq < prev_max { RESENT } else { now };
                self.flight.record(fresh, data_end, una, once);
            }
        }
        if occupies & (self.incarnation.send.next < self.incarnation.send.max) {
            self.skip_sacked();
        }
        if plan.flags & ACK != 0 {
            self.incarnation.last_ack_sent = self.incarnation.recv.next;
            self.incarnation.ack_owed = false;
            self.incarnation.recv.unacknowledged = 0;
            if self.incarnation.timers.ack != FAR {
                self.incarnation.timers.ack = FAR;
                timer_changed = true;
            }
            if syn_fin & SYN != 0 {
                // A crossing SYN can use the original SYN sequence for its first SYN,ACK.
                if plan.seq < prev_max && !self.first_syn_ack_owed() {
                    self.incarnation.congestion.cwnd = min64(
                        self.incarnation.congestion.cwnd,
                        self.incarnation.congestion.mss,
                    );
                    self.incarnation.ecn.reduced_until = max64(
                        self.incarnation.ecn.reduced_until,
                        self.incarnation.send.data_end(),
                    );
                }
                self.incarnation.send_cold.first_syn_ack = FirstSynAck::Gone;
                self.offered_syn(built.window);
            } else {
                self.offered(built.window);
            }
        }
        let rearm = occupies
            & ((self.incarnation.timers.retransmit == FAR)
                | (prev_max == self.incarnation.send.una));
        let head_retransmit =
            occupies & (plan.seq == self.incarnation.send.una) & (plan.seq < prev_max);
        if (plan.text > 0) | rearm | head_retransmit {
            let rto = self.rto_ms();
            if plan.text > 0 {
                self.incarnation.send_cold.largest_flight_segment =
                    max64(self.incarnation.send_cold.largest_flight_segment, plan.text);
                if (self.incarnation.cold_mask & (COLD_TX | COLD_IW | COLD_LIMITED)) != 0 {
                    self.sent_cold(plan, prev_max, end, now);
                }
                self.incarnation.last_send = now;
            }
            if rearm {
                // A lower-layer handoff starts retry accounting. Wire accounting
                // starts when the first occupying segment is sent.
                let first_deferred = matches!(
                    self.incarnation.retrans.first_handoff,
                    FirstHandoff::Deferred
                );
                // A FAR deadline with data outstanding outside the ECN hold is
                // the saturated one (`now + RTO` past `FAR`): the timer runs and
                // the stall goes on. Only a stopped timer starts a new stall,
                // and under the ECN hold only a send with nothing outstanding.
                let stopped = self.incarnation.timers.retransmit == FAR;
                let idle_before = prev_max == self.incarnation.send.una;
                if idle_before && end > prev_max {
                    self.incarnation.retrans.una_since = now;
                }
                if first_deferred {
                    if end > prev_max {
                        self.incarnation.retrans.first_handoff = FirstHandoff::None;
                    }
                } else if (stopped | self.incarnation.ecn.timer_hold) & idle_before {
                    self.incarnation.retrans.retry_since = now;
                    self.incarnation.retrans.r1_advised = false;
                    self.incarnation.retrans.retransmissions = 0;
                }
                let at = if first_deferred && self.incarnation.ecn.timer_hold {
                    self.incarnation.timers.retransmit
                } else {
                    now.saturating_add(rto)
                };
                // Under the ECN hold a FAR deadline is the saturated one: kept.
                if ((self.incarnation.timers.retransmit == FAR) & !self.incarnation.ecn.timer_hold)
                    | (at > self.incarnation.timers.retransmit)
                {
                    self.incarnation.timers.retransmit = at;
                    timer_changed = true;
                }
            } else if head_retransmit {
                // A retransmission of the oldest octet starts a new RTO interval.
                let at = now.saturating_add(rto);
                if at > self.incarnation.timers.retransmit {
                    self.incarnation.timers.retransmit = at;
                    timer_changed = true;
                }
            }
        }
        if (syn_fin != 0) && (plan.text == 0) && ((self.incarnation.cold_mask & COLD_TX) != 0) {
            self.sent_cold(plan, prev_max, end, now);
        }
        let unsent = self.unsent();
        let waits = (unsent > 0) || self.fin_unsent();
        if !waits | (self.incarnation.send.max != self.incarnation.send.una) {
            self.end_probes();
            if self.incarnation.timers.persist != FAR {
                self.incarnation.timers.persist = FAR;
                timer_changed = true;
            }
        } else if (self.incarnation.send.window == 0) & (plan.seq < self.incarnation.send.una) {
            self.sent_probe(now);
            timer_changed = true;
        } else {
            if matches!(
                self.incarnation.retrans.probe_owed,
                crate::conn::Probe::Owed
            ) {
                self.incarnation.retrans.probe_owed = crate::conn::Probe::Next;
            }
            if self.incarnation.timers.persist == FAR {
                self.incarnation.timers.persist = now.saturating_add(self.persist_ms());
                timer_changed = true;
            }
        }
        if idle {
            self.arm_idle();
        }
        if timer_changed {
            self.incarnation.timers.settle();
        }
        let more_text = unsent > 0
            && ((unsent >= self.incarnation.agreed.send_mss)
                | matches!(self.settings.nagle, Nagle::Off)
                | (self.incarnation.send.next == self.incarnation.send.una)
                | reached(self.incarnation.timers.persist, self.now));
        if !more_text
            && !self.incarnation.ack_owed
                & !self.flight.has_retry()
                & matches!(self.incarnation.resend, Resend::No)
                & !matches!(
                    self.incarnation.keep_alive_owed,
                    crate::conn::KeepAlive::Owed
                )
                & matches!(self.reset, crate::conn::Reset::None)
                & (self.incarnation.send.next != self.incarnation.send.iss)
            && !self.fin_unsent()
        {
            self.owes = false;
        }
    }

    /// The state a FIN's going moves to (section 3.10.4).
    const fn after_fin_sent(&mut self) {
        match self.incarnation.state {
            State::Established => self.incarnation.state = State::FinWait1,
            State::SynReceived => {
                self.incarnation.state = State::FinWait1;
                self.reopen.from_tw = false;
            }
            State::CloseWait => self.incarnation.state = State::LastAck,
            _ => {}
        }
    }

    /// The persist timer runs while text or the FIN waits with nothing
    /// unacknowledged (SND.MAX = SND.UNA): on a zero window (section
    /// 3.8.6.1), or held back by the sender's SWS avoidance (section
    /// 3.8.6.2.1, the override timeout).
    #[inline]
    const fn arm_persist(&mut self, now: u64) {
        if (self.incarnation.send.max != self.incarnation.send.una) || !self.waits() {
            self.incarnation.timers.persist = FAR;
            return;
        }
        let due = reached(self.incarnation.timers.persist, now);
        if self.incarnation.ecn.timer_hold & due {
            // What waits is already due. Wake at hold expiry so it can go then.
            self.incarnation.timers.persist = self.incarnation.timers.retransmit;
        } else if (self.incarnation.timers.persist == FAR) | due {
            self.incarnation.timers.persist = now.saturating_add(self.persist_ms());
        }
    }

    /// Text or the FIN waits with nothing unacknowledged after an arrival, also
    /// one that changed nothing: the persist timer runs from here, not from
    /// the next pull, so a late pull does not put it off. A window that opened
    /// again brings a zero window's deadline forward to the override timeout.
    /// A call starts no wait, since the time of the last poll may be older than
    /// the call: its text waits from the next pull or arrival. Text the layer
    /// below put off waits for that layer, not for this timer.
    #[inline]
    pub(crate) const fn start_wait(&mut self) {
        if matches!(self.incarnation.retrans.first_handoff, FirstHandoff::None) {
            self.wait_from(self.now);
        }
    }

    /// Text waits with nothing in flight, and the persist timer does not run
    /// for it.
    #[inline]
    pub(crate) const fn text_untimed(&self) -> bool {
        (self.incarnation.send.max == self.incarnation.send.una)
            & (self.incarnation.timers.persist == FAR)
            & (self.send_buffer.len > 0)
    }

    /// A pull finds what has waited for the window since before it: behind a
    /// closed window since it closed ("when a zero window has existed for the
    /// retransmission timeout period", section 3.8.6.1), and text that no
    /// longer fits the window since the layer below first put it off (section
    /// 3.8.6.2.1).
    #[inline]
    pub(crate) const fn resume_wait(&mut self) {
        let closed = self.incarnation.send.window == 0;
        if matches!(
            self.incarnation.retrans.first_handoff,
            FirstHandoff::Deferred
        ) {
            let unsent = self.unsent();
            let text = self.sendable_unsent(unsent, self.data_mss());
            if (text == 0) && !self.fin_goes(0, unsent) {
                self.wait_from(if closed {
                    self.incarnation.retrans.una_since
                } else {
                    self.incarnation.retrans.retry_since
                });
            }
        } else if closed {
            self.wait_from(self.incarnation.retrans.una_since);
        }
    }

    /// Text or the FIN that waits with nothing unacknowledged does so from
    /// `since`: the persist timer runs out no later than its time after
    /// `since`. A probe that is owed waits for no timer, and once one has gone
    /// the next one keeps its own time ([`sent_probe`](Self::sent_probe)).
    #[inline]
    const fn wait_from(&mut self, since: u64) {
        if (self.incarnation.send.max == self.incarnation.send.una)
            && (self.incarnation.retrans.probe_ms == 0)
            && matches!(self.incarnation.retrans.probe_owed, crate::conn::Probe::No)
            && (self.incarnation.send.una > self.incarnation.send.iss)
            && self.waits()
        {
            let at = since.saturating_add(self.persist_ms());
            if at < self.incarnation.timers.persist {
                self.incarnation.timers.persist = at;
                self.incarnation.timers.settle();
            }
        }
    }

    /// How long the persist timer runs: the RTO on a zero window (section
    /// 3.8.6.1), and with a nonzero one, text held back by the sender's SWS
    /// avoidance, the override timeout (section 3.8.6.2.1: "The override
    /// timeout should be in the range 0.1 - 1.0 seconds").
    #[inline]
    const fn persist_ms(&self) -> u64 {
        let rto = self.rto_ms();
        if (self.incarnation.send.window != 0) & (rto > SWS_OVERRIDE_MS) {
            SWS_OVERRIDE_MS
        } else {
            rto
        }
    }

    /// A pull found text held at `now` and nothing to send: the persist
    /// timer starts. The per-millisecond timestamp byte cap can schedule a
    /// retry at `now + 1` in the same deadline slot; the probe of a closed
    /// window keeps its own time ([`probe_at`](Self::probe_at)).
    pub(crate) const fn hold(&mut self, now: u64) {
        self.arm_persist(now);
        if matches!(self.incarnation.agreed.stamps, Stamps::On)
            & ((self.ts_byte_room() == 0)
                | (self.ts_byte_room() < self.incarnation.agreed.send_mss))
        {
            let next_ms = now.saturating_add(1);
            if next_ms < self.incarnation.timers.persist {
                self.incarnation.timers.persist = next_ms;
            }
        }
        self.incarnation.timers.settle();
    }

    /// Nothing is in flight, and a first segment or a probe of the closed
    /// window that is put off now starts its timer or its count.
    ///
    /// The retransmission timer starts, but not while a probe is unanswered or
    /// the next one is not yet due: the probes' timer runs then. With the
    /// timer of text put off before the window closed still running, the first
    /// probe put off starts its count only.
    const fn first_untimed(&self) -> bool {
        if self.incarnation.send.max != self.incarnation.send.una
            || matches!(
                self.incarnation.state,
                State::Closed | State::Listen | State::TimeWait
            )
        {
            return false;
        }
        let retrans = &self.incarnation.retrans;
        let uncounted = retrans.probe_since == FAR;
        match retrans.first_handoff {
            FirstHandoff::None => {
                let owed = !matches!(retrans.probe_owed, crate::conn::Probe::No);
                (self.incarnation.timers.retransmit == FAR)
                    & ((retrans.probe_ms == 0) | (owed & uncounted))
            }
            FirstHandoff::Deferred => self.shut() & uncounted,
        }
    }

    /// A SYN, text or a FIN waits to go for the first time, and no timer runs
    /// for it yet ([`first_untimed`](Self::first_untimed)).
    pub(crate) const fn first_waits(&self) -> bool {
        self.first_untimed()
            && ((self.incarnation.send.una == self.incarnation.send.iss) || self.waits())
    }

    /// The link put off a first segment, or a probe of the closed window: its
    /// timer or its count starts ([`first_untimed`](Self::first_untimed)). A
    /// callback can arrive after this offer was acknowledged or cancelled.
    pub(crate) const fn arm_deferred_first(&mut self, plan: &Plan, now: u64) {
        if !self.first_untimed() {
            return;
        }
        let waits = if plan.seq == self.incarnation.send.una {
            (plan.text != 0) | ((plan.flags & (SYN | FIN)) != 0)
        } else {
            self.probing()
        };
        if !waits {
            return;
        }
        match self.incarnation.retrans.first_handoff {
            FirstHandoff::None => self.start_put_off(now),
            FirstHandoff::Deferred => self.count_put_off(now),
        }
    }

    /// The peer has acknowledged our SYN and its window is closed.
    const fn shut(&self) -> bool {
        (self.incarnation.send.una != self.incarnation.send.iss)
            & (self.incarnation.send.window == 0)
    }

    /// Starts the retransmission timer for what the link put off at `now`.
    const fn start_put_off(&mut self, now: u64) {
        // What the probes waited for waits for the link now.
        self.incarnation.retrans.probe_ms = 0;
        self.incarnation.retrans.first_handoff = FirstHandoff::Deferred;
        self.incarnation.retrans.retry_since = now;
        // Text offered before the persist timer ran out needs no timer of its
        // own to go again.
        if !reached(self.incarnation.timers.persist, now) {
            self.incarnation.timers.persist = FAR;
        }
        if !self.incarnation.ecn.timer_hold {
            self.incarnation.timers.retransmit = now.saturating_add(self.rto_ms());
        }
        self.count_put_off(now);
    }

    /// Starts the count to R1 and R2 of what the link put off at `now`, and
    /// with the window closed also that of its probes and the user timeout
    /// (RFC 9293 sections 3.8.3 and 3.10.8). The retransmission timer alone
    /// runs for a probe that was put off.
    const fn count_put_off(&mut self, now: u64) {
        self.incarnation.retrans.r1_advised = false;
        self.incarnation.retrans.retransmissions = 0;
        if self.shut() {
            self.incarnation.retrans.probe_since = now;
            self.incarnation.timers.persist = FAR;
        }
        self.incarnation.timers.settle();
        if self.idle_on() {
            self.arm_idle();
        }
    }

    /// The timers due at `now` (RFC 6298 section 5, RFC 9293 sections
    /// 3.8.6.1, 3.8.6.3 and 3.10.8).
    #[inline]
    pub(crate) fn tick(&mut self, now: u64) {
        if now > self.now {
            self.now = now;
        }
        let tw_due = self.time_wait_due(now);
        let closing_at_far = (now == FAR) & self.incarnation.tw_at_far;
        if !(reached(self.incarnation.timers.wake, now) | tw_due | closing_at_far) {
            return;
        }
        self.owes = true;
        if tw_due {
            self.end_time_wait();
            return;
        }
        if self.orphaned
            & matches!(self.incarnation.state, State::FinWait2)
            & (reached(self.incarnation.timers.time_wait, now) | closing_at_far)
        {
            self.flush_and_close();
            return;
        }
        if self.idle_due(now) {
            return;
        }
        if reached(self.incarnation.timers.retransmit, now) {
            if (self.incarnation.send.max == self.incarnation.send.una)
                & self.incarnation.ecn.timer_hold
            {
                self.incarnation.ecn.timer_hold = false;
                let deferred = matches!(
                    self.incarnation.retrans.first_handoff,
                    FirstHandoff::Deferred
                );
                self.incarnation.timers.retransmit = if deferred {
                    self.incarnation
                        .retrans
                        .retry_since
                        .saturating_add(self.rto_ms())
                } else {
                    FAR
                };
                let retry_due = reached(self.incarnation.timers.retransmit, now);
                if !deferred | retry_due {
                    self.incarnation.ecn.reduced_until = self.incarnation.send.data_end();
                }
                self.refresh_cold_mask();
                if retry_due {
                    self.retransmit_timeout(now);
                }
            } else {
                self.retransmit_timeout(now);
            }
        }
        if reached(self.incarnation.timers.ack, now) {
            self.incarnation.ack_owed = true;
            self.incarnation.timers.ack = FAR;
        }
        if reached(self.incarnation.timers.persist, now) {
            if self.probing() {
                self.incarnation.timers.persist = self.probe_at();
                if reached(self.incarnation.timers.persist, now) && self.probe_timeout(now) {
                    return;
                }
            } else if !self.waits()
                | (self.incarnation.send.max != self.incarnation.send.una)
                | matches!(self.incarnation.state, State::SynSent | State::SynReceived)
            {
                self.incarnation.timers.persist = FAR;
            }
        }
        self.incarnation.timers.settle();
    }

    /// The persist timer ran out with the peer's window closed (RFC 9293
    /// section 3.8.6.1): a probe is owed. With one unanswered the timeout counts
    /// to R1 and R2; answers whether R2 closed the row. A delayed ACK still waiting
    /// is owed now, as before a keep-alive
    /// ([`owe_keep_alive`](Self::owe_keep_alive)).
    #[cold]
    #[inline(never)]
    const fn probe_timeout(&mut self, now: u64) -> bool {
        // The retransmission timer counts what the link put off.
        if matches!(self.incarnation.retrans.first_handoff, FirstHandoff::None)
            && self.timeout_counted(now, false)
        {
            return true;
        }
        if self.incarnation.timers.ack != FAR {
            self.incarnation.ack_owed = true;
            self.incarnation.timers.ack = FAR;
        }
        if matches!(self.incarnation.retrans.probe_owed, crate::conn::Probe::No) {
            self.incarnation.retrans.probe_owed = crate::conn::Probe::Owed;
        }
        self.incarnation.timers.persist = now.saturating_add(self.rto_ms());
        false
    }

    /// Counts a timeout at `now` to R1 and R2 (RFC 9293 section 3.8.3), or
    /// none while the peer answers in a closed window (section 3.8.6.1,
    /// MUST-37). `syn`: our SYN is not acknowledged. Answers whether R2
    /// ended the connection.
    #[cold]
    #[inline(never)]
    const fn timeout_counted(&mut self, now: u64, syn: bool) -> bool {
        let zwp = !syn & (self.incarnation.send.window == 0);
        let since = if zwp {
            self.incarnation.retrans.probe_since
        } else {
            self.incarnation.retrans.retry_since
        };
        let has_since = since < FAR;
        let elapsed = sub0(now, since);
        let r2 = if syn {
            self.incarnation.retrans.r2_syn_ms
        } else {
            self.settings.r2_ms
        };
        let zwp_answered = zwp & self.resend_answered();
        if has_since & !zwp_answered {
            self.incarnation.retrans.retransmissions =
                self.incarnation.retrans.retransmissions.saturating_add(1);
        }
        let r1_reached =
            self.incarnation.retrans.retransmissions >= crate::conn::R1_RETRANSMISSIONS;
        if has_since & r1_reached & !zwp_answered {
            self.incarnation.retrans.negative_advice_owed = true;
            if !self.incarnation.retrans.r1_advised {
                self.incarnation.retrans.r1_advised = true;
                // `r1_advised` is a cold receive flag: mark it here, since
                // the R2 branches below return before `refresh_cold_mask`.
                self.incarnation.cold_mask |= COLD_RX;
                let enabled = self.settings.reports;
                if matches!(enabled, crate::conn::ReportSwitch::On) {
                    self.reports.r1 = true;
                    self.reports.pending = true;
                }
            }
        }
        // R2 is greater than R1 (RFC 9293 section 3.8.3 (c)): the close comes
        // at a timeout after the one that reached R1, so the negative advice
        // owed at R1 always precedes it, however short the R2 time.
        let r2_count = self.incarnation.retrans.retransmissions > crate::conn::R1_RETRANSMISSIONS;
        if has_since & r2_count & (r2 < FAR) & (elapsed >= r2) & !zwp_answered {
            if matches!(self.incarnation.state, State::SynReceived) & self.returns_to_listen() {
                self.passive_back_to_listen();
                return true;
            }
            self.delete_timed_out(CloseReport::Aborted);
            return true;
        }
        false
    }

    /// The retransmission timer expired (RFC 6298 5.4 to 5.7, RFC 5681
    /// section 3.1, RFC 9293 section 3.8.3 R1/R2, RFC 2018 section 5.1,
    /// RFC 3168 section 6.1.2, RFC 9438 section 4.8): checks R1/R2
    /// thresholds, clears `SACKed` ranges and Karn RTT, releases any ECN
    /// timer hold, backs off the RTO, and lowers cwnd to 1 SMSS.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::too_many_lines,
        reason = "single cold RTO handler keeping R1/R2, ECN, SACK, CC, and backoff together"
    )]
    fn retransmit_timeout(&mut self, now: u64) {
        self.flight.cancel_retry();
        self.clear_limited_transmit();
        let syn = self.incarnation.send.una == self.incarnation.send.iss;
        if self.timeout_counted(now, syn) {
            return;
        }
        let zwp = !syn & (self.incarnation.send.window == 0);
        if self.incarnation.send.max == self.incarnation.send.una {
            self.backoff_waiting_first(now, syn);
            return;
        }
        self.sacked.clear();
        self.incarnation.karn.active = false;
        self.incarnation.ecn.timer_hold = false;
        self.incarnation.send_cold.rxt = self.incarnation.send.una;
        self.incarnation.send_cold.sack_resent = 0;
        self.incarnation.send_cold.sack_dups = 0;
        self.incarnation.send_cold.ep_seg_budget = 0;
        self.incarnation.send_cold.ep_seg_sent = 0;
        if matches!(
            self.incarnation.congestion.recovery,
            congestion::Recovery::Fast
        ) {
            self.incarnation.send_cold.prev_loss_start =
                self.incarnation.congestion.recover.saturating_add(1);
            let span = max64(self.incarnation.send_cold.loss_flight, 1);
            self.incarnation.send_cold.prev_loss_end =
                self.incarnation.send.max.saturating_add(span);
        }
        #[cfg(test)]
        {
            self.incarnation.rto_max = self.incarnation.send.max;
        }
        // A timeout that cuts is a reduction: an ECN-Echo for the window
        // sent before it asks no second one (RFC 3168 section 6.1.2).
        self.incarnation.ecn.reduced_until = self.incarnation.send.max;
        if matches!(self.incarnation.agreed.ecn, Ecn::On) {
            self.incarnation.ecn.cwr_owed = true;
        }
        let flight = congestion::flight(self.incarnation.send.una, self.incarnation.send.max);
        let resent = self.incarnation.send_cold.timer_resent;
        let una_resent =
            (resent.start <= self.incarnation.send.una) & (self.incarnation.send.una < resent.end);
        let algo = self.settings.algorithm;
        match algo {
            Algorithm::Reno => {
                self.incarnation.congestion = congestion::timeout(
                    self.incarnation.congestion,
                    flight,
                    self.incarnation.send.max,
                    una_resent,
                );
            }
            #[cfg(feature = "cubic")]
            Algorithm::Cubic => {
                let (c, cb) = congestion::cubic_timeout(
                    self.incarnation.congestion,
                    self.incarnation.cc.cubic,
                    flight,
                    self.incarnation.send.max,
                    una_resent,
                );
                self.incarnation.congestion = c;
                self.incarnation.cc.cubic = cb;
            }
        }
        if zwp {
            // Ordinary text outstanding in a closed window: the loss cut
            // above (RFC 5681 section 3.1), but no timer-resend
            // accounting while the window stays closed.
            self.incarnation.congestion.recovery = congestion::Recovery::None;
        }
        self.refresh_cold_mask();
        self.incarnation.rtt =
            Estimator::expire(&self.incarnation.rtt_config, self.incarnation.rtt, syn);
        self.incarnation.send.next = if syn {
            self.incarnation.send.iss
        } else {
            self.incarnation.send.una
        };
        self.incarnation.resend = if zwp & (self.unsent() > 0) {
            // The oldest octet goes again from the retransmission timer.
            Resend::First
        } else {
            Resend::No
        };
        self.incarnation.timers.persist = FAR;
        self.incarnation.timers.retransmit = now.saturating_add(self.rto_ms());
        if self.half_open_passive() & self.idle_on() {
            // The SYN,ACK is resent next: after that the user timeout can
            // end a listener's half-open connection. A segment put off
            // before this expiry was not that resend.
            self.put_off(false);
        }
    }
    /// Backs off the RTO for a first segment still waiting for the link.
    #[cold]
    #[inline(never)]
    fn backoff_waiting_first(&mut self, now: u64, syn: bool) {
        // Count the SYN's sequence position even if the link has yet to send it.
        // Otherwise the timeout covers the window already transmitted.
        self.incarnation.ecn.reduced_until =
            if syn && self.incarnation.send.max == self.incarnation.send.iss {
                self.incarnation.send.iss.saturating_add(1)
            } else {
                self.incarnation.send.max
            };
        // A held expiry is a retransmission timeout (RFC 6582 section 3.2
        // step 4): `recover` covers the held first segment at SND.UNA, so no
        // fast retransmit or SACK recovery starts before SND.UNA moves past it.
        self.incarnation.congestion.recover = self.incarnation.send.una;
        self.incarnation.send_cold.sack_dups = 0;
        self.incarnation.rtt =
            Estimator::expire(&self.incarnation.rtt_config, self.incarnation.rtt, syn);
        self.incarnation.timers.retransmit = now.saturating_add(self.rto_ms());
        // An owed keep-alive is timed again against the backed-off RTO, so
        // unanswered keep-alives stay one current RTO apart; one still due
        // stays owed, and no idle deadline is left already reached.
        self.incarnation.keep_alive_owed = crate::conn::KeepAlive::No;
        if self.idle_on() {
            if self.half_open_passive() {
                // As for a SYN,ACK that went: the user timeout waits for the
                // resend that is due now.
                self.incarnation.cold_mask &= !COLD_DEFERRED;
            }
            self.arm_idle();
            if reached(self.incarnation.keep_alive_at, now) {
                self.owe_keep_alive(now);
                self.arm_idle();
            }
        }
    }
}

/// Whether `idx` is already in `used[..out]` (`out <= 4`).
const fn used_contains(used: &[usize; 4], out: usize, idx: usize) -> bool {
    ((out > 0) & (used[0] == idx))
        | ((out > 1) & (used[1] == idx))
        | ((out > 2) & (used[2] == idx))
        | ((out > 3) & (used[3] == idx))
}

/// The index `< len` of the run of `rows` covering `pos`, or `len` when
/// none covers it. The runs are in order and apart, so the first run
/// ending past `pos` is found by halving.
const fn find_run_covering(rows: &[Run], len: usize, pos: u64) -> usize {
    let mut lo = 0usize;
    let mut hi = len;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if rows[mid].end > pos {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if (lo < len) && (rows[lo].start <= pos) {
        lo
    } else {
        len
    }
}

/// The timer's run once `start..end` went again too: joined to it, or a new
/// run when all of the old one is acknowledged.
const fn timer_resent(run: Run, una: u64, start: u64, end: u64) -> Run {
    if run.end <= una {
        Run { start, end }
    } else {
        Run {
            start: min64(run.start, start),
            end: max64(run.end, end),
        }
    }
}

/// A fast-recovery round send starting at `start` at `now` (RFC 5681
/// section 4.3): counted against the round's budget, and the round ends no
/// sooner than the minimum RTT (`ep_min_until`, 0 before any sample) and,
/// with SACK and no ACK of its last segment, the smoothed RTT
/// (`ep_round_until`; before any sample the RTO, or the minimum RTT when
/// larger; at least 1 ms) as they stand now, after it.
#[cold]
#[inline(never)]
const fn round_sent(
    cold: SendCold,
    rtt: &Estimator,
    min_rtt_sample: Option<u64>,
    start: u64,
    now: u64,
) -> SendCold {
    let min_rtt = match min_rtt_sample {
        Some(r) => r,
        None => 0,
    };
    let round_rtt = if let Some(r) = rtt.smoothed_rtt() {
        r
    } else {
        let rto = rtt.rto();
        max64(if rto > FAR as u128 { FAR } else { rto as u64 }, min_rtt)
    };
    let mut out = cold;
    out.ep_seg_sent = out.ep_seg_sent.saturating_add(1);
    out.ep_last_seq = start;
    out.ep_min_until = max64(out.ep_min_until, now.saturating_add(min_rtt));
    out.ep_round_until = max64(out.ep_round_until, now.saturating_add(max64(round_rtt, 1)));
    out
}

#[cfg(test)]
mod tests {
    use super::{Built, Conn, Plan};
    use crate::arrive::{ACK, PSH};
    use crate::assemble::Run;
    use crate::congestion::Recovery;
    use crate::conn::{Resend, Stamps, State};
    use crate::seq::CYCLE;

    #[test]
    fn pure_ack_keeps_first_fast_retransmission_owed() {
        let mut row: Conn<[u8; 0], [Run; 0]> = Conn::closed([], [], [], []);
        row.incarnation.state = State::Established;
        row.incarnation.congestion.recovery = Recovery::Fast;
        row.incarnation.resend = Resend::First;
        row.incarnation.agreed.stamps = Stamps::Off;
        row.incarnation.ack_owed = true;

        let ack = Plan {
            seq: row.incarnation.send.max,
            text: 0,
            flags: ACK,
        };
        assert!(row.resend_waits(&ack));
    }

    #[test]
    fn fast_retransmit_updates_flight_size_for_later_path_reduction() {
        let mut row: Conn<[u8; 4096], [Run; 8]> = Conn::closed_with_flight(
            [0; 4096],
            [0; 4096],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
        );
        let base = CYCLE + 100;
        row.incarnation.state = State::Established;
        row.incarnation.send.iss = base - 1;
        row.incarnation.send.una = base;
        row.incarnation.send.next = base + 2400;
        row.incarnation.send.max = base + 2400;
        row.incarnation.send.window = 4000;
        row.incarnation.agreed.send_mss = 1460;
        row.incarnation.congestion.recovery = Recovery::Fast;
        row.incarnation.resend = Resend::First;
        row.flight.record(base, base + 1200, base, 0);
        row.flight.record(base + 1200, base + 2400, base, 0);

        let fast_resend = Built {
            plan: Plan {
                seq: base,
                text: 800,
                flags: ACK | PSH,
            },
            window: 4000,
            header: 20,
        };
        row.sent(&fast_resend, 10);
        row.flight.begin_retry(base, base + 2400, 900, false);
        assert_eq!(
            row.flight.oversized(base, base, 900),
            Some(Run {
                start: base + 1200,
                end: base + 2400,
            })
        );
    }

    #[test]
    fn crossing_retransmit_replaces_only_already_sent_portion() {
        let mut row: Conn<[u8; 4096], [Run; 8]> = Conn::closed_with_flight(
            [0; 4096],
            [0; 4096],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
        );
        let base = CYCLE + 100;
        row.incarnation.state = State::Established;
        row.incarnation.send.iss = base - 1;
        row.incarnation.send.una = base;
        row.incarnation.send.next = base;
        row.incarnation.send.max = base + 1000;
        row.incarnation.send.window = 4000;
        row.incarnation.agreed.send_mss = 1460;
        row.incarnation.congestion.recovery = Recovery::Timeout;
        row.flight.record(base, base + 1000, base, 0);

        let crossing = Built {
            plan: Plan {
                seq: base,
                text: 1400,
                flags: ACK | PSH,
            },
            window: 4000,
            header: 20,
        };
        row.sent(&crossing, 20);
        row.flight.begin_retry(base, base + 1400, 900, false);
        assert_eq!(
            row.flight.oversized(base, base, 900),
            Some(Run {
                start: base,
                end: base + 1000,
            })
        );
    }

    #[test]
    fn window_growth_with_an_armed_path_retry_owes_output() {
        let mut row: Conn<[u8; 4096], [Run; 8]> = Conn::closed_with_flight(
            [0; 4096],
            [0; 4096],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
        );
        let base = CYCLE + 100;
        row.incarnation.state = State::Established;
        row.incarnation.send.iss = base - 1;
        row.incarnation.send.una = base;
        row.incarnation.send.next = base + 1200;
        row.incarnation.send.max = base + 1200;
        row.incarnation.send.window = 0;
        row.incarnation.send.wl1 = base;
        row.incarnation.send.wl2 = base;
        row.flight.record(base, base + 1200, base, 0);
        row.flight.begin_retry(base, base + 1200, 900, false);
        assert!(row.flight.has_retry());
        row.owes = false;

        row.update_window_scaled(base + 1, base, 4000);
        assert_eq!(row.incarnation.send.window, 4000);
        assert!(row.owes);
    }

    #[test]
    fn a_partial_ack_during_a_path_retry_owes_output() {
        let mut row: Conn<[u8; 4096], [Run; 8]> = Conn::closed_with_flight(
            [0; 4096],
            [0; 4096],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
        );
        let base = CYCLE + 100;
        row.incarnation.state = State::Established;
        row.incarnation.send.iss = base - 1;
        row.incarnation.send.una = base;
        row.incarnation.send.next = base + 2400;
        row.incarnation.send.max = base + 2400;
        row.flight.record(base, base + 1200, base, 0);
        row.flight.record(base + 1200, base + 2400, base, 0);
        row.flight.begin_retry(base, base + 2400, 900, false);
        assert!(row.flight.has_retry());
        row.owes = false;

        row.advance_una(base + 1200, None);
        assert_eq!(row.incarnation.send.una, base + 1200);
        assert!(row.owes);
    }

    #[test]
    fn closing_or_listening_again_clears_the_flight_table() {
        for listen in [false, true] {
            let mut row: Conn<[u8; 4096], [Run; 8]> = Conn::closed_with_flight(
                [0; 4096],
                [0; 4096],
                [Run::EMPTY; 8],
                [Run::EMPTY; 8],
                [Run::EMPTY; 8],
            );
            let base = CYCLE + 100;
            row.incarnation.state = State::Established;
            row.incarnation.send.iss = base - 1;
            row.incarnation.send.una = base;
            row.incarnation.send.next = base + 1200;
            row.incarnation.send.max = base + 1200;
            row.flight.record(base, base + 1200, base, 0);
            row.flight.begin_retry(base, base + 1200, 900, false);
            assert!(row.flight.has_retry());
            assert!(row.flight.oversized(base, base, 900).is_some());

            if listen {
                row.listen_again();
            } else {
                row.close_row();
            }
            assert!(!row.flight.has_retry());
            assert_eq!(row.flight.oversized(base, base, 900), None);
        }
    }
}
