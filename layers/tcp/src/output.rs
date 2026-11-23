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
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, Summary, Timestamps};

use crate::arrive::{ACK, FIN, PSH, SYN};
use crate::congestion::{self, Resend};
use crate::conn::{Conn, Fin, Nagle, Scaling, Stamps, State};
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

/// A planned segment with its header sized: what `write` writes.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Built {
    /// The segment.
    pub plan: Plan,
    /// Its header's length.
    pub header: usize,
    /// The window field written into the header and recorded in `sent`.
    pub window: u16,
}

impl Built {
    /// No segment: what a host keeps before it builds one.
    pub const NONE: Self = Self {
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
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The first position it covers.
    pub seq: u64,
    /// The octets of text.
    pub text: u64,
    /// The control bits.
    pub flags: u8,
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
        self.sendable_unsent(self.unsent())
    }

    /// As [`sendable`](Self::sendable), with `unsent` already computed.
    #[inline]
    const fn sendable_unsent(&self, unsent: u64) -> u64 {
        let s = &self.send;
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
    #[inline]
    const fn fits(&self, unsent: u64) -> u64 {
        let s = &self.send;
        let window = min64(s.window, self.congestion.cwnd);
        let room = sub0(s.una + window, s.next);
        min64(min64(room, unsent), self.agreed.send_mss)
    }

    /// Whether the FIN goes on a segment at SND.NXT carrying `text`
    /// octets: CLOSE was called, the text is the last, and the window has
    /// room for it.
    #[inline]
    const fn fin_goes(&self, text: u64, unsent: u64) -> bool {
        let queued = match self.send.fin {
            Fin::None => return false,
            Fin::Queued => true,
            Fin::Sent(at) => self.send.next <= at,
        };
        queued & (text == unsent)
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
        let text = if unsent > 0 {
            self.sendable_unsent(unsent)
        } else {
            0
        };
        let fin = self.fin_goes(text, unsent);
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

    /// Fast retransmit (RFC 5681 section 3.2, step 3): the first
    /// unacknowledged segment alone, from SND.UNA, at most one SMSS; the
    /// FIN with it when it is the last outstanding.
    #[cold]
    #[inline(never)]
    const fn plan_resend(&self) -> Plan {
        let s = &self.send;
        let text = min64(
            min64(sub0(s.max, s.una), s.buffer.len as u64),
            self.agreed.send_mss,
        );
        let fin = match s.fin {
            Fin::Sent(at) => s.una + text == at,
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
            seq: s.una,
            text,
        }
    }

    /// The options of a segment with control bits `flags`: on a SYN, the
    /// MSS, the window scale and timestamps this end offers (on a SYN,ACK
    /// only those the peer's SYN offered); else timestamps when agreed.
    #[inline]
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
            options.sack_permitted = Permitted::No;
        }
        options
    }

    /// The window field of a segment with control bits `flags`: the room
    /// on a SYN, unscaled (RFC 7323 section 2.2); else `window_offered`,
    /// scaled.
    #[inline]
    fn window_field(&self, flags: u8) -> u16 {
        if flags & SYN != 0 {
            return min64(self.room(), 65535) as u16;
        }
        min64(self.window_offered() >> self.agreed.receive_shift, 65535) as u16
    }

    /// The header of the planned segment with window field `window`.
    #[inline]
    const fn outgoing(&self, plan: &Plan, window: u16) -> Outgoing {
        let ack = if plan.flags & ACK != 0 {
            wire(self.recv.next)
        } else {
            0
        };
        Outgoing {
            source_port: self.ends.local_port,
            destination_port: self.ends.remote_port,
            sequence: wire(plan.seq),
            acknowledgment: ack,
            flags: plan.flags,
            window,
            urgent: 0,
            options: self.options(plan.flags),
        }
    }

    /// The planned segment's header, sized once: its window field and
    /// length. `None` when its options do not fit forty octets.
    #[inline]
    #[must_use]
    pub fn build(&self, plan: &Plan) -> Option<Built> {
        let window = self.window_field(plan.flags);
        let text = plan.text as usize;
        if plan.flags & SYN == 0 {
            let header = if matches!(self.agreed.stamps, Stamps::On) {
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
        let outgoing = self.outgoing(plan, window);
        match segment::header_len(&self.ends.network, &outgoing, 0, text) {
            Some(header) => Some(Built {
                plan: *plan,
                header,
                window,
            }),
            None => None,
        }
    }

    /// Writes the built segment into `out`, as long as its header and
    /// text: the header, then the text from its place in the send buffer,
    /// copied and summed into the checksum in one pass. Answers whether
    /// it was written.
    #[inline]
    pub fn write(&self, built: &Built, out: &mut [u8]) -> bool {
        let header = built.header;
        let text = built.plan.text as usize;
        if out.len() != header + text {
            return false;
        }
        let mut sum = if built.plan.flags & SYN == 0 {
            let ack = if built.plan.flags & ACK != 0 {
                wire(self.recv.next)
            } else {
                0
            };
            let timestamps = if matches!(self.agreed.stamps, Stamps::On) {
                Some((wire(self.now), self.ts_recent))
            } else {
                None
            };
            let Some(s) = segment::begin_established(
                self.tx_base_sum,
                self.tx_max_len,
                self.ends.local_port,
                self.ends.remote_port,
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
        } else {
            let Some(s) = self.begin_syn(built, &mut out[..header], text) else {
                return false;
            };
            s
        };
        if text > 0 {
            let offset = sub0(built.plan.seq, self.send.una) as usize;
            self.copy_text(&mut sum, offset, &mut out[header..]);
        }
        segment::seal(&mut out[..header], &sum);
        true
    }

    /// Writes a SYN or SYN,ACK header (handshake options), out of line.
    #[cold]
    #[inline(never)]
    fn begin_syn(&self, built: &Built, header: &mut [u8], text: usize) -> Option<Internet> {
        let outgoing = self.outgoing(&built.plan, built.window);
        segment::begin(&self.ends.network, &outgoing, &[], header, text)
    }

    /// Copies the text at `offset` past SND.UNA into `out`, as long, adding
    /// it to `sum`.
    #[inline]
    fn copy_text(&self, sum: &mut Internet, offset: usize, out: &mut [u8]) {
        let (first, second) = self.send.buffer.run_at(offset, out.len());
        let split = first.len();
        let _ = sum.copy(first, &mut out[..split]);
        if !second.is_empty() {
            let _ = sum.copy(second, &mut out[split..]);
        }
    }

    /// The state after the built segment went at `now`: the window it
    /// offered is the one offered from now on.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "once for every segment sent: keeps post-send state update inlined with lazy rto and dirty timer tracking"
    )]
    #[inline(always)]
    pub fn sent(&mut self, built: &Built, now: u64) {
        let plan = &built.plan;
        if matches!(self.resend, Resend::First) & (plan.seq == self.send.una) {
            self.resend = Resend::No;
        }
        let fin = u64::from(plan.flags & FIN != 0);
        let syn = u64::from(plan.flags & SYN != 0);
        let idle = self.idle_on();
        let mut timer_changed = idle;
        if idle {
            self.idle_sent(plan, now);
        }
        if plan.flags & FIN != 0 {
            self.send.fin = Fin::Sent(plan.seq + plan.text);
            self.after_fin_sent();
        }
        let end = plan.seq + plan.text + syn + fin;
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
            if self.timers.ack != FAR {
                self.timers.ack = FAR;
                timer_changed = true;
            }
            if syn > 0 {
                self.offer_window();
            } else {
                self.offered(built.window);
            }
        }
        let occupies = (plan.text + syn + fin) > 0;
        if (plan.text > 0) | (occupies & (self.timers.retransmit == FAR)) {
            let rto = self.rto_ms();
            if plan.text > 0 {
                if sub0(now, self.last_send) > rto {
                    self.congestion =
                        congestion::idle_restart(self.congestion, now - self.last_send, rto);
                }
                self.last_send = now;
                if self.timers.persist != FAR {
                    self.timers.persist = FAR;
                    timer_changed = true;
                }
            }
            if occupies & (self.timers.retransmit == FAR) {
                self.timers.retransmit = now.saturating_add(rto);
                timer_changed = true;
            }
        }
        let persist_before = self.timers.persist;
        self.arm_persist(now);
        if self.timers.persist != persist_before {
            timer_changed = true;
        }
        if idle {
            self.arm_idle();
        }
        if timer_changed {
            self.timers.settle();
        }
        let unsent = self.unsent();
        let more_text = (unsent > 0)
            & ((unsent >= self.agreed.send_mss)
                | matches!(self.nagle, Nagle::Off)
                | (self.send.next == self.send.una)
                | reached(self.timers.persist, self.now));
        if !self.ack_owed
            & !more_text
            & matches!(self.send.fin, Fin::None)
            & matches!(self.resend, Resend::No)
            & !matches!(self.keep_alive_owed, crate::conn::KeepAlive::Owed)
            & matches!(self.reset, crate::conn::Reset::None)
            & (self.send.next != self.send.iss)
        {
            self.owes = false;
        }
        if self.send.next >= LIMIT {
            self.close_row();
        }
    }

    /// The state a FIN's going moves to (section 3.10.4).
    #[cold]
    #[inline(never)]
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
    #[inline]
    const fn arm_persist(&mut self, now: u64) {
        if self.send.next != self.send.una {
            self.timers.persist = FAR;
            return;
        }
        if self.unsent() == 0 {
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
    /// section 3.1): the first unacknowledged segment goes again, the RTO
    /// backs off, and cwnd falls to the loss window.
    #[cold]
    #[inline(never)]
    fn retransmit_timeout(&mut self, now: u64) {
        let syn = matches!(self.state, State::SynSent | State::SynReceived);
        let flight = congestion::flight(self.send.una, self.send.max);
        self.congestion = congestion::timeout(self.congestion, flight);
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
