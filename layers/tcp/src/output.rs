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
use crate::congestion::{self, Algorithm, Resend};
use crate::conn::{Answered, CloseReport, Conn, Ecn, Fin, Nagle, Sack, Scaling, Stamps, State};
use crate::seq::{FAR, LIMIT, min64, reached, sub0, wire};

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

/// A planned segment with its header built: what `write` writes.
#[derive(Clone, Copy, Debug)]
pub struct Built {
    /// The segment.
    pub plan: Plan,
    /// Its header's fields and options.
    pub outgoing: Outgoing,
    /// Its header's length.
    pub header: usize,
}

impl Built {
    /// No segment: what a host keeps before it builds one.
    pub const NONE: Self = Self {
        plan: Plan {
            flags: 0,
            seq: 0,
            text: 0,
        },
        outgoing: Outgoing {
            source_port: 0,
            destination_port: 0,
            sequence: 0,
            acknowledgment: 0,
            flags: 0,
            window: 0,
            urgent: 0,
            options: Summary::absent(),
        },
        header: 0,
    };

    /// The whole segment's length.
    #[must_use]
    pub const fn length(&self) -> usize {
        self.header + self.plan.text as usize
    }
}

/// What a pull finds a connection owes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Planned {
    /// This segment.
    Segment(Plan),
    /// Nothing now, with text held back (a zero window, or the sender's SWS
    /// avoidance): the persist timer runs.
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The control bits.
    pub flags: u8,
    /// The first position it covers.
    pub seq: u64,
    /// The octets of text.
    pub text: u64,
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Conn<B> {
    /// The text a segment may carry now from SND.NXT, by the sender's SWS
    /// avoidance (RFC 9293 section 3.8.6.2.1) with Nagle's bracket
    /// (section 3.7.4): with U the usable window SND.UNA + SND.WND -
    /// SND.NXT and D the octets queued and not yet sent, text goes when
    /// min(D,U) >= Eff.snd.MSS; or, with Nagle off or nothing
    /// unacknowledged (SND.NXT = SND.UNA), when all of D fits U (every
    /// SEND is pushed) or min(D,U) is at least half the largest window
    /// the peer offered (Fs = 1/2). Then as much as the window, cwnd and
    /// one segment take.
    #[must_use]
    pub const fn sendable(&self) -> u64 {
        let s = &self.send;
        let unsent = self.unsent();
        let usable = sub0(s.una + s.window, s.next);
        let both = min64(unsent, usable);
        let bracket = matches!(self.nagle, Nagle::Off) | (s.next == s.una);
        let full = both >= self.agreed.send_mss;
        let all = bracket & (unsent <= usable);
        let half = bracket & (2 * both >= s.max_window);
        if full | all | half {
            self.fits(unsent)
        } else {
            0
        }
    }

    /// As much of the `unsent` octets as the send window, cwnd and one
    /// segment take from SND.NXT.
    const fn fits(&self, unsent: u64) -> u64 {
        let s = &self.send;
        let window = min64(s.window, self.congestion.cwnd);
        let room = sub0(s.una + window, s.next);
        min64(min64(room, unsent), self.agreed.send_mss)
    }

    /// Whether the FIN goes on a segment at SND.NXT carrying `text`
    /// octets: CLOSE was called, the text is the last, and the window has
    /// room for it.
    const fn fin_goes(&self, text: u64) -> bool {
        let queued = match self.send.fin {
            Fin::Queued => true,
            Fin::Sent(at) => self.send.next <= at,
            Fin::None => false,
        };
        queued & (text == self.unsent())
    }

    /// What a pull sends now, if anything.
    #[must_use]
    pub const fn plan(&self) -> Planned {
        match self.state {
            State::Closed | State::Listen | State::TimeWait => segment_or_nothing(self.plan_ack()),
            State::SynSent => segment_or_nothing(self.plan_syn(SYN)),
            State::SynReceived => segment_or_nothing(self.plan_syn(SYN | ACK)),
            _ => self.plan_open(),
        }
    }

    /// The SYN or SYN,ACK while it is not yet sent or is due again.
    const fn plan_syn(&self, flags: u8) -> Option<Plan> {
        if self.send.next == self.send.iss {
            return Some(Plan {
                flags,
                seq: self.send.iss,
                text: 0,
            });
        }
        self.plan_ack()
    }

    /// An owed acknowledgment alone.
    const fn plan_ack(&self) -> Option<Plan> {
        if self.ack_owed & !matches!(self.state, State::Closed | State::Listen | State::SynSent) {
            return Some(Plan {
                flags: ACK,
                seq: self.send.max,
                text: 0,
            });
        }
        None
    }

    /// Text, the FIN, or an owed acknowledgment, in a synchronized state;
    /// the SYN,ACK first in FIN-WAIT-1 entered from SYN-RECEIVED while it
    /// is not yet sent or is due again (section 3.10.4), and a fast
    /// retransmit before new text. When the persist timer has run out with
    /// text held, the text goes anyway: as much as fits, or one octet into
    /// a zero window (sections 3.8.6.1 and 3.8.6.2.1, the override
    /// timeout).
    const fn plan_open(&self) -> Planned {
        if self.send.next == self.send.iss {
            return segment_or_nothing(self.plan_syn(SYN | ACK));
        }
        if matches!(self.resend, Resend::First) {
            return Planned::Segment(self.plan_resend());
        }
        let unsent = self.unsent();
        let text = if (unsent > 0) & !self.ecn.timer_hold {
            self.sendable()
        } else {
            0
        };
        let fin = if self.ecn.timer_hold {
            false
        } else {
            self.fin_goes(text)
        };
        if (text > 0) | fin {
            let mut flags = ACK;
            if text > 0 {
                flags |= PSH;
            }
            if fin {
                flags |= FIN;
            }
            return Planned::Segment(Plan {
                flags,
                seq: self.send.next,
                text,
            });
        }
        if reached(self.timers.persist, self.now) & (unsent > 0) {
            let fits = self.fits(unsent);
            return Planned::Segment(Plan {
                flags: ACK | PSH,
                seq: self.send.next,
                text: if fits > 0 { fits } else { 1 },
            });
        }
        let owed = self.keep_alive_owed;
        if matches!(owed, crate::conn::KeepAlive::Owed) & (self.send.max == self.send.una) {
            // A keep-alive (section 3.8.4): SEG.SEQ = SND.NXT-1, no data.
            return Planned::Segment(Plan {
                flags: ACK,
                seq: self.send.next - 1,
                text: 0,
            });
        }
        match self.plan_ack() {
            Some(p) => Planned::Segment(p),
            None => {
                if unsent > 0 {
                    Planned::Held
                } else {
                    Planned::Nothing
                }
            }
        }
    }

    /// Fast retransmit (RFC 5681 section 3.2, step 3; RFC 6675 selective
    /// retransmission when SACK was agreed and SACK blocks are held):
    /// retransmits the first unsacked hole (or from SND.UNA without SACK),
    /// at most one SMSS; the FIN with it when it is the last outstanding.
    const fn plan_resend(&self) -> Plan {
        let s = &self.send;
        let sack_on = matches!(self.agreed.sack, Sack::On);
        let (start, avail) = if sack_on & (s.sacked.len > 0) {
            let (h_start, h_end) = s.sacked.first_hole(s.una, s.max);
            if h_start < h_end {
                let off = sub0(h_start, s.una);
                let buf_rem = sub0(s.buffer.len as u64, off);
                (h_start, min64(h_end - h_start, buf_rem))
            } else {
                (s.una, min64(sub0(s.max, s.una), s.buffer.len as u64))
            }
        } else {
            (s.una, min64(sub0(s.max, s.una), s.buffer.len as u64))
        };
        let text = min64(avail, self.agreed.send_mss);
        let fin = match s.fin {
            Fin::Sent(at) => start + text == at,
            _ => false,
        };
        let mut flags = ACK;
        if text > 0 {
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

    /// Populates up to 3 (with Timestamps) or 4 (without Timestamps) SACK
    /// blocks from `recv.early`, placing the block containing the triggering
    /// segment (`early_last`) first (RFC 2018 section 4).
    const fn fill_sack(&self, options: &mut Summary, stamps_on: bool) {
        let max_blocks = if stamps_on { 3usize } else { 4usize };
        let len = self.recv.early.len;
        let first = if self.recv.early_last < len {
            self.recv.early_last
        } else {
            0
        };
        let mut out = if first < len {
            options.sack[0] = SackBlock {
                left: wire(self.recv.early.starts[first]),
                right: wire(self.recv.early.ends[first]),
            };
            1usize
        } else {
            0usize
        };
        let mut i = 0usize;
        while (i < len) & (out < max_blocks) {
            if i != first {
                options.sack[out] = SackBlock {
                    left: wire(self.recv.early.starts[i]),
                    right: wire(self.recv.early.ends[i]),
                };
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
    const fn options(&self, flags: u8) -> Summary {
        let mut options = Summary::absent();
        let stamps_on = matches!(self.agreed.stamps, Stamps::On);
        let syn = flags & SYN != 0;
        let active_syn = syn & (flags & ACK == 0);
        if stamps_on | active_syn {
            options.timestamps = Some(Timestamps {
                value: wire(self.now),
                echo: if active_syn { 0 } else { self.ts_recent },
            });
        }
        if syn {
            options.mss = Some(self.agreed.receive_mss as u16);
            // On a SYN,ACK only when the peer's SYN carried the option
            // (RFC 7323 section 2.2), which agrees scaling.
            let scaled = matches!(self.agreed.scaling, Scaling::On);
            if active_syn | scaled {
                options.window_scale = Some(self.agreed.receive_shift);
            }
            let sack_on = matches!(self.agreed.sack, Sack::On);
            options.sack_permitted = if active_syn | sack_on {
                Permitted::Yes
            } else {
                Permitted::No
            };
            return options;
        }
        let sack_on = matches!(self.agreed.sack, Sack::On);
        if sack_on & (flags & ACK != 0) & (self.recv.early.len > 0) {
            self.fill_sack(&mut options, stamps_on);
        }
        options
    }

    /// The window field of a segment with control bits `flags`: the room
    /// on a SYN, unscaled (RFC 7323 section 2.2); else `window_offered`,
    /// scaled.
    fn window_field(&self, flags: u8) -> u16 {
        if flags & SYN != 0 {
            return min64(self.room(), 65535) as u16;
        }
        min64(self.window_offered() >> self.agreed.receive_shift, 65535) as u16
    }

    /// The header of the planned segment, including ECN flags (RFC 3168)
    /// and the URG pointer (RFC 9293 section 3.8.5, 3.10.2).
    fn outgoing(&self, plan: &Plan) -> Outgoing {
        let ack = if plan.flags & ACK != 0 {
            wire(self.recv.next)
        } else {
            0
        };
        let mut flags = plan.flags;
        let syn = flags & SYN != 0;
        let ecn_on = matches!(self.agreed.ecn, Ecn::On);
        let ecn_enabled = matches!(self.ecn.enabled, Ecn::On);
        if syn {
            if (flags & ACK == 0) & ecn_enabled {
                flags |= ECE | CWR;
            } else if (flags & ACK != 0) & ecn_on {
                flags |= ECE;
            }
        } else if ecn_on {
            if self.ecn.ece_owed & (flags & ACK != 0) {
                flags |= ECE;
            }
            if self.ecn.cwr_owed
                & (plan.text > 0)
                & (plan.seq >= self.send.max)
                & (self.send.window > 0)
            {
                flags |= CWR;
            }
        }
        let urgent = if self.send.urgent_active
            & !syn
            & (plan.seq >= self.send.una)
            & (self.send.urgent > plan.seq)
        {
            flags |= URG;
            min64(self.send.urgent - plan.seq, 65535) as u16
        } else {
            0u16
        };
        Outgoing {
            source_port: self.ends.local_port,
            destination_port: self.ends.remote_port,
            sequence: wire(plan.seq),
            acknowledgment: ack,
            flags,
            window: self.window_field(plan.flags),
            urgent,
            options: self.options(plan.flags),
        }
    }

    /// The planned segment's header, built once: its fields and options,
    /// and its length. `None` when its options do not fit forty octets.
    #[must_use]
    pub fn build(&self, plan: &Plan) -> Option<Built> {
        let outgoing = self.outgoing(plan);
        let text = plan.text as usize;
        match segment::header_len(&self.ends.network, &outgoing, 0, text) {
            Some(header) => Some(Built {
                plan: *plan,
                outgoing,
                header,
            }),
            None => None,
        }
    }

    /// Writes the built segment into `out`, as long as its header and
    /// text: the header, then the text from its place in the send buffer,
    /// copied and summed into the checksum in one pass. Answers whether
    /// it was written.
    pub fn write(&self, built: &Built, out: &mut [u8]) -> bool {
        let header = built.header;
        let text = built.plan.text as usize;
        if out.len() != header + text {
            return false;
        }
        let Some(mut sum) = segment::begin(
            &self.ends.network,
            &built.outgoing,
            &[],
            &mut out[..header],
            text,
        ) else {
            return false;
        };
        let offset = sub0(built.plan.seq, self.send.una) as usize;
        self.copy_text(&mut sum, offset, &mut out[header..]);
        segment::seal(&mut out[..header], &sum);
        true
    }

    /// Copies the text at `offset` past SND.UNA into `out`, as long, adding
    /// it to `sum`.
    fn copy_text(&self, sum: &mut Internet, offset: usize, out: &mut [u8]) {
        let (first, second) = self.send.buffer.run_at(offset, out.len());
        let split = first.len();
        let _ = sum.copy(first, &mut out[..split]);
        if !second.is_empty() {
            let _ = sum.copy(second, &mut out[split..]);
        }
    }

    /// Applies idle-restart congestion adjustment when `plan.text > 0` after
    /// an idle period exceeding RTO (RFC 5681 section 4.1, RFC 9438 section 5.8).
    const fn sent_text_idle(&mut self, now: u64) {
        if sub0(now, self.last_send) > self.rto_ms() {
            let idle = now - self.last_send;
            let rto = self.rto_ms();
            let algo = self.algorithm;
            match algo {
                Algorithm::Reno => {
                    self.congestion = congestion::idle_restart(self.congestion, idle, rto);
                }
                Algorithm::Cubic => {
                    let (c, cb) =
                        congestion::cubic_idle_restart(self.congestion, self.cubic, idle, rto);
                    self.congestion = c;
                    self.cubic = cb;
                }
            }
        }
        self.last_send = now;
        self.timers.persist = FAR;
    }

    /// Updates Karn non-Timestamp RTT tracking on an occupying segment.
    const fn sent_karn(&mut self, seq: u64, end: u64, prev_max: u64, now: u64) {
        if seq < prev_max {
            self.karn.active = false;
        } else if !self.karn.active & matches!(self.agreed.stamps, Stamps::Off) {
            self.karn.seq = end;
            self.karn.sent_at = now;
            self.karn.active = true;
        }
    }

    /// The state after the built segment went at `now`: the window it
    /// offered is the one offered from now on.
    #[allow(
        clippy::inline_always,
        reason = "once for every segment sent: a second caller (a segment IP refused) must not take it out of the path"
    )]
    #[inline(always)]
    pub fn sent(&mut self, built: &Built, now: u64) {
        let plan = &built.plan;
        let prev_max = self.send.max;
        if matches!(self.resend, Resend::First) {
            self.resend = Resend::No;
        }
        if (built.outgoing.flags & CWR != 0) & (plan.flags & SYN == 0) {
            self.ecn.cwr_owed = false;
        }
        let fin = u64::from(plan.flags & FIN != 0);
        let syn = u64::from(plan.flags & SYN != 0);
        let occupies = (plan.text + syn + fin) > 0;
        if occupies & (prev_max == self.send.una) {
            self.retrans.una_since = now;
            self.retrans.r1_advised = false;
        }
        if self.idle_on() {
            self.idle_sent(plan, now);
        }
        if plan.flags & FIN != 0 {
            self.send.fin = Fin::Sent(plan.seq + plan.text);
            self.after_fin_sent();
        }
        let end = plan.seq + plan.text + syn + fin;
        if occupies {
            self.sent_karn(plan.seq, end, prev_max, now);
        }
        if end > self.send.next {
            self.send.next = end;
        }
        if end > self.send.max {
            self.send.max = end;
        }
        if plan.flags & ACK != 0 {
            self.last_ack_sent = self.recv.next;
            self.ack_owed = false;
            self.recv.unacknowledged = 0;
            self.timers.ack = FAR;
            if syn > 0 {
                self.offer_window();
            } else {
                self.offered(built.outgoing.window);
            }
        }
        if plan.text > 0 {
            self.sent_text_idle(now);
        }
        if occupies & (self.timers.retransmit == FAR) {
            self.timers.retransmit = now.saturating_add(self.rto_ms());
        }
        self.arm_persist(now);
        if self.idle_on() {
            self.arm_idle();
        }
        self.timers.settle();
        if self.send.next >= LIMIT {
            self.close_row();
        }
    }

    /// The state a FIN's going moves to (section 3.10.4).
    const fn after_fin_sent(&mut self) {
        match self.state {
            State::Established | State::SynReceived => self.state = State::FinWait1,
            State::CloseWait => self.state = State::LastAck,
            _ => {}
        }
    }

    /// The persist timer runs while text waits with nothing unacknowledged
    /// (SND.NXT = SND.UNA): on a zero window (section 3.8.6.1), or held
    /// back by the sender's SWS avoidance (section 3.8.6.2.1, the override
    /// timeout).
    const fn arm_persist(&mut self, now: u64) {
        let held = (self.unsent() > 0) & (self.send.next == self.send.una);
        if !held {
            self.timers.persist = FAR;
            return;
        }
        if self.timers.persist == FAR {
            self.timers.persist = now.saturating_add(self.rto_ms());
        }
    }

    /// A pull found text held at `now` and nothing to send: the persist
    /// timer starts.
    pub const fn hold(&mut self, now: u64) {
        self.arm_persist(now);
        self.timers.settle();
    }

    /// The timers due at `now` (RFC 6298 section 5, RFC 9293 sections
    /// 3.8.6.1, 3.8.6.3 and 3.10.8).
    #[inline]
    pub fn tick(&mut self, now: u64) {
        if now > self.now {
            self.now = now;
        }
        if !reached(self.timers.wake, now) {
            return;
        }
        self.owes = true;
        if reached(self.timers.time_wait, now) {
            self.reports.close = CloseReport::Normal;
            self.reports.pending = true;
            self.close_row();
            return;
        }
        if self.idle_due(now) {
            return;
        }
        if reached(self.timers.retransmit, now) {
            self.retransmit_timeout(now);
        }
        if reached(self.timers.ack, now) {
            self.ack_owed = true;
            self.timers.ack = FAR;
        }
        self.timers.settle();
    }

    /// The retransmission timer expired (RFC 6298 5.4 to 5.7, RFC 5681
    /// section 3.1, RFC 9293 section 3.8.3 R1/R2, RFC 2018 section 5.1,
    /// RFC 3168 section 6.1.2, RFC 9438 section 4.8): checks R1/R2
    /// thresholds, clears `SACKed` ranges and Karn RTT, releases any ECN
    /// timer hold, backs off the RTO, and lowers cwnd to 1 SMSS.
    #[cold]
    #[inline(never)]
    fn retransmit_timeout(&mut self, now: u64) {
        let syn = matches!(self.state, State::SynSent | State::SynReceived);
        let elapsed = sub0(now, self.retrans.una_since);
        let r2 = if syn {
            self.retrans.r2_syn_ms
        } else {
            self.retrans.r2_ms
        };
        let answered = self.probe_answered;
        let zwp_answered = (self.send.window == 0) & matches!(answered, Answered::Yes) & !syn;
        if (r2 < FAR) & (elapsed >= r2) & !zwp_answered {
            self.reports.close = CloseReport::Aborted;
            self.reports.pending = true;
            self.send.buffer.clear();
            self.recv.buffer.clear();
            self.recv.early.clear();
            self.send.sacked.clear();
            self.close_row();
            return;
        }
        if !self.retrans.r1_advised & (elapsed >= self.retrans.r1_ms) {
            self.retrans.r1_advised = true;
            self.retrans.negative_advice_owed = true;
            let enabled = self.reports.enabled;
            if matches!(enabled, crate::conn::ReportSwitch::On) {
                self.reports.r1 = true;
                self.reports.pending = true;
            }
        }
        self.send.sacked.clear();
        self.karn.active = false;
        self.ecn.timer_hold = false;
        if matches!(self.agreed.ecn, Ecn::On) {
            self.ecn.cwr_owed = true;
            self.ecn.reduced_until = self.send.max;
        }
        let flight = congestion::flight(self.send.una, self.send.max);
        let algo = self.algorithm;
        match algo {
            Algorithm::Reno => {
                self.congestion = congestion::timeout(self.congestion, flight);
            }
            Algorithm::Cubic => {
                let (c, cb) = congestion::cubic_timeout(self.congestion, self.cubic, flight);
                self.congestion = c;
                self.cubic = cb;
            }
        }
        self.rtt = Estimator::expire(&self.rtt_config, self.rtt, syn);
        self.send.next = if syn { self.send.iss } else { self.send.una };
        self.resend = Resend::No;
        if self.send.window == 0 {
            // Nothing fits a zero window: the octet at SND.UNA goes again as
            // a zero-window probe (section 3.8.6.1), at the backed-off RTO.
            self.timers.persist = now;
        }
        self.timers.retransmit = now.saturating_add(self.rto_ms());
    }
}
