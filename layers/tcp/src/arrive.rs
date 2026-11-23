//! SEGMENT ARRIVES (RFC 9293 section 3.10.7), for a segment the host
//! matched to this row: its fields decoded once where they lie, and the
//! rules run on them and the row's own fields.

use fictionet_core::rtt::{Tcp as Estimator, TcpSample};
use fictionet_proto_tcp::segment::Decoded;

use crate::congestion::{self, Resend};
use crate::conn::{
    Conn, DEFAULT_MSS_V4, DEFAULT_MSS_V6, Fin, MSS_V4, MSS_V6, Opened, Scaling, Stamps, State,
};
use crate::seq::{CYCLE, FAR, LIMIT, in_window, lift_seq, lt32, max64, min64, sub0, wire};

/// FIN.
pub const FIN: u8 = 0x01;
/// SYN.
pub const SYN: u8 = 0x02;
/// RST.
pub const RST: u8 = 0x04;
/// PSH.
pub const PSH: u8 = 0x08;
/// ACK.
pub const ACK: u8 = 0x10;
/// URG.
pub const URG: u8 = 0x20;

/// The octets the Timestamps option takes in a segment's header, padded
/// (RFC 7323 section 3.2).
pub const TIMESTAMPS_LEN: u64 = 12;

/// A reset the host sends in answer to a segment (section 3.10.7.1 and the
/// ACK checks of 3.10.7.2 to 3.10.7.4): its sequence number and, when it
/// carries one, its acknowledgment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply {
    /// No reset.
    None,
    /// `<SEQ=SEG.ACK><CTL=RST>`.
    Reset(u32),
    /// `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`.
    ResetAck(u32),
}

/// The fields of an arriving segment the rules read.
#[derive(Clone, Copy, Debug)]
pub struct Seg {
    /// SEG.SEQ.
    pub seq: u32,
    /// SEG.ACK.
    pub ack: u32,
    /// The control bits.
    pub flags: u8,
    /// SEG.WND, unscaled.
    pub window: u16,
    /// SEG.UP.
    pub urgent: u16,
    /// The text's offset in the segment's octets.
    pub at: usize,
    /// The text's length.
    pub text: usize,
    /// `TSval` and `TSecr`, when the segment carries the option.
    pub stamps: Option<(u32, u32)>,
}

/// Whether the control bit `bit` is set in `flags`.
#[must_use]
pub const fn has(flags: u8, bit: u8) -> bool {
    flags & bit != 0
}

/// SEG.LEN (section 3.4): the text, and one each for SYN and FIN.
#[inline]
#[must_use]
pub const fn segment_length(seg: &Seg) -> u64 {
    let syn = if has(seg.flags, SYN) { 1 } else { 0 };
    let fin = if has(seg.flags, FIN) { 1 } else { 0 };
    seg.text as u64 + syn + fin
}

/// The fields of a decoded segment whose octets are `len` long.
#[must_use]
pub const fn seg_of(decoded: &Decoded, len: usize) -> Seg {
    let f = decoded.fields;
    let at = 4 * (f.data_offset as usize);
    let stamps = match decoded.options.timestamps {
        Some(t) => Some((t.value, t.echo)),
        None => None,
    };
    Seg {
        seq: f.sequence,
        ack: f.acknowledgment,
        flags: f.flags,
        window: f.window,
        urgent: f.urgent,
        at,
        text: len - at,
        stamps,
    }
}

/// Section 3.10.7.4, Table 6: the acceptability test, on RCV.NXT `next`
/// and RCV.WND `window`.
#[allow(
    clippy::inline_always,
    reason = "a few instructions on every segment; keeps Seg in registers inside Tcp::take"
)]
#[inline(always)]
#[must_use]
pub const fn acceptable(next: u64, window: u64, sequence: u32, length: u64) -> bool {
    let position = lift_seq(next, sequence);
    if length == 0 {
        if window == 0 {
            return position == next;
        }
        return in_window(next, window, position);
    }
    if window == 0 {
        return false;
    }
    in_window(next, window, position) | in_window(next, window, position + length - 1)
}

/// The reply to a segment in CLOSED (section 3.10.7.1), or to an
/// unacceptable ACK in LISTEN, SYN-SENT and SYN-RECEIVED: none to a reset;
/// with an ACK, a reset at SEG.ACK; else a reset and ACK of the segment.
#[must_use]
pub const fn reset_for(seg: Seg) -> Reply {
    if has(seg.flags, RST) {
        return Reply::None;
    }
    if has(seg.flags, ACK) {
        return Reply::Reset(seg.ack);
    }
    Reply::ResetAck(wire(seg.seq as u64 + segment_length(&seg)))
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Conn<B> {
    /// The options of a SYN or SYN,ACK, taken on (RFC 9293
    /// section 3.7.1, RFC 7323 sections 2.2 and 3.2): Eff.snd.MSS from the
    /// peer's MSS option or the default, window scaling when both sides
    /// sent the option, timestamps when both did.
    #[cold]
    #[inline(never)]
    pub const fn agree(
        &mut self,
        mss: Option<u16>,
        window_scale: Option<u8>,
        stamps: Option<(u32, u32)>,
        offered_shift: u8,
    ) {
        let v6 = matches!(
            self.ends.network,
            fictionet_proto_tcp::segment::Network::V6 { .. }
        );
        let (default, ours) = if v6 {
            (DEFAULT_MSS_V6, MSS_V6)
        } else {
            (DEFAULT_MSS_V4, MSS_V4)
        };
        let peer = match mss {
            Some(m) => m as u64,
            None => default,
        };
        self.agreed.receive_mss = ours;
        if let Some(shift) = window_scale {
            self.agreed.send_shift = if shift > 14 { 14 } else { shift };
            self.agreed.receive_shift = offered_shift;
            self.agreed.scaling = Scaling::On;
        } else {
            self.agreed.send_shift = 0;
            self.agreed.receive_shift = 0;
            self.agreed.scaling = Scaling::Off;
        }
        // RFC 9293 section 3.7.1: Eff.snd.MSS = min(SendMSS + 20, MMS_S)
        // - TCPhdrsize - IPoptionsize, with MMS_S the link's (this end's
        // own MSS plus 20) and TCPhdrsize the twenty octets and the twelve
        // of the Timestamps option every segment carries once agreed.
        let options = if let Some((value, _)) = stamps {
            self.agreed.stamps = Stamps::On;
            self.ts_recent = value;
            TIMESTAMPS_LEN
        } else {
            self.agreed.stamps = Stamps::Off;
            0
        };
        self.agreed.send_mss = sub0(min64(peer, ours), options);
        self.congestion = congestion::Congestion::new(self.agreed.send_mss);
    }

    /// SEGMENT ARRIVES in SYN-SENT (section 3.10.7.3).
    #[cold]
    #[inline(never)]
    pub fn arrive_syn_sent(
        &mut self,
        mss: Option<u16>,
        window_scale: Option<u8>,
        seg: Seg,
        shift: u8,
    ) -> Reply {
        self.owes = true;
        let acceptable_ack = if has(seg.flags, ACK) {
            let ack = lift_seq(self.send.una, seg.ack);
            if (ack <= self.send.iss) | (ack > self.send.max) {
                return reset_for(seg);
            }
            (self.send.una < ack) & (ack <= self.send.max)
        } else {
            false
        };
        if has(seg.flags, RST) {
            if acceptable_ack {
                self.reset();
            }
            return Reply::None;
        }
        if !has(seg.flags, SYN) {
            return Reply::None;
        }
        self.recv.irs = CYCLE + u64::from(seg.seq);
        self.recv.next = self.recv.irs + 1;
        self.recv.urgent = self.recv.next;
        self.last_ack_sent = self.recv.next;
        self.agree(mss, window_scale, seg.stamps, shift);
        self.send.window = u64::from(seg.window) << self.agreed.send_shift;
        self.send.max_window = self.send.window;
        self.send.wl1 = self.recv.irs;
        if acceptable_ack {
            let ack = lift_seq(self.send.una, seg.ack);
            self.send.una = ack;
            if self.send.next < ack {
                self.send.next = ack;
            }
            self.send.wl2 = ack;
            // The SYN,ACK's window field is not scaled (RFC 7323 2.2).
            self.send.window = u64::from(seg.window);
            self.send.max_window = self.send.window;
            self.syn_acked(&seg);
            self.state = State::Established;
            self.changed = true;
            self.ack_owed = true;
            self.offer_window();
            return Reply::None;
        }
        self.state = State::SynReceived;
        self.send.next = self.send.iss;
        self.send.window = u64::from(seg.window);
        self.ack_owed = true;
        Reply::None
    }

    /// The SYN was acknowledged: its RTT sample (RFC 6298 section 2, from
    /// the echoed timestamp when one came) and the retransmission timer
    /// stopped while nothing else is outstanding.
    #[cold]
    #[inline(never)]
    fn syn_acked(&mut self, seg: &Seg) {
        self.sample_from(seg);
        self.rtt = Estimator::begin_data(self.rtt);
        if self.send.una >= self.send.max {
            self.set_retransmit(FAR);
        } else {
            let at = self.now.saturating_add(self.rto_ms());
            self.set_retransmit(at);
        }
        if self.idle_on() {
            self.arm_idle();
        }
    }

    /// The RTT sample of a segment's echoed timestamp, when Timestamps were
    /// agreed: without them the option is ignored (RFC 7323 section 3.2).
    #[inline]
    fn sample_from_stamps(&mut self, stamps: Option<(u32, u32)>) {
        let on = matches!(self.agreed.stamps, Stamps::On);
        if let Some((_, echo)) = stamps
            && on
        {
            self.sample(echo);
        }
    }

    /// The RTT sample of a segment's echoed timestamp, when Timestamps were
    /// agreed: without them the option is ignored (RFC 7323 section 3.2).
    #[inline]
    fn sample_from(&mut self, seg: &Seg) {
        self.sample_from_stamps(seg.stamps);
    }

    /// An RTT sample from the echoed timestamp `echo` (RFC 7323 section
    /// 4.1): the segment it echoes was sent at that time on this end's
    /// clock.
    #[inline]
    fn sample(&mut self, echo: u32) {
        let now = self.now & 0xffff_ffff;
        let sent = u64::from(echo);
        if sent > now {
            return;
        }
        let observation = TcpSample {
            sent_at: sent,
            acknowledged_at: now,
            retransmitted: false,
            timestamp_disambiguated: true,
        };
        Estimator::observe(&self.rtt_config, &mut self.rtt, &observation);
    }

    /// A reset taken (section 3.10.7.4, second check): back to LISTEN from
    /// a passive SYN-RECEIVED, else CLOSED.
    /// Else "All segment queues should be flushed" and the TCB deleted: the
    /// buffers are emptied.
    #[cold]
    #[inline(never)]
    pub const fn reset(&mut self) {
        let back =
            matches!(self.state, State::SynReceived) & matches!(self.opened, Opened::Passive);
        if back {
            self.listen_again();
        } else {
            self.close_row();
            self.send.buffer.clear();
            self.recv.buffer.clear();
            self.recv.early.clear();
        }
        self.changed = true;
    }

    /// The row back in LISTEN on its port, its buffers empty.
    #[cold]
    #[inline(never)]
    pub const fn listen_again(&mut self) {
        self.state = State::Listen;
        self.send.buffer.clear();
        self.recv.buffer.clear();
        self.recv.early.clear();
        self.send.fin = Fin::None;
        self.recv.fin = false;
        self.timers = crate::conn::Timers::NONE;
        self.ack_owed = false;
    }

    /// The row CLOSED: the TCB deleted (section 3.10.7.4).
    #[cold]
    #[inline(never)]
    pub const fn close_row(&mut self) {
        self.state = State::Closed;
        self.timers = crate::conn::Timers::NONE;
        self.ack_owed = false;
        self.send.fin = Fin::None;
        self.changed = true;
    }

    /// The window this end offers from now on: `window_offered`, scaled,
    /// and never shrinking (section 3.8.6.2.2).
    pub fn offer_window(&mut self) {
        let shift = self.agreed.receive_shift;
        let field = min64(self.window_offered() >> shift, 65535);
        let edge = self.recv.next + (field << shift);
        self.recv.edge = max64(self.recv.edge, edge);
    }

    /// The window field `field` went on a segment other than a SYN: the
    /// window it offers, scaled, is offered from now on, never shrinking.
    pub fn offered(&mut self, field: u16) {
        let edge = self.recv.next + (u64::from(field) << self.agreed.receive_shift);
        self.recv.edge = max64(self.recv.edge, edge);
    }

    /// PAWS (RFC 7323 section 5.3): a segment whose `TSval` is older than
    /// TS.Recent is not acceptable. A reset is exempt.
    #[inline]
    pub(crate) const fn paws_rejects_fields(&self, flags: u8, stamps: Option<(u32, u32)>) -> bool {
        if has(flags, RST) {
            return false;
        }
        if !matches!(self.agreed.stamps, Stamps::On) {
            return false;
        }
        match stamps {
            Some((value, _)) => lt32(value, self.ts_recent),
            None => false,
        }
    }

    /// PAWS (RFC 7323 section 5.3): a segment whose `TSval` is older than
    /// TS.Recent is not acceptable. A reset is exempt.
    const fn paws_rejects(&self, seg: &Seg) -> bool {
        self.paws_rejects_fields(seg.flags, seg.stamps)
    }

    /// SEGMENT ARRIVES in the synchronized states and SYN-RECEIVED (section
    /// 3.10.7.4): the eight checks in order. `bytes` are the segment's
    /// octets.
    ///
    /// Established, in-order ACK/data segments with no SYN/RST/FIN/URG,
    /// no early segments, no queued FIN, no idle timers and clean PAWS take
    /// the Van Jacobson header-predicted path; every other segment takes
    /// `arrive_open_general` with identical RFC 9293/7323/5961 semantics.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "inlining header prediction into Tcp::take keeps Seg in registers and avoids stack STLF"
    )]
    #[inline(always)]
    pub fn arrive_open(&mut self, seg: Seg, bytes: &[u8]) -> Reply {
        let predicted = matches!(self.state, State::Established)
            & ((seg.flags & (SYN | RST | FIN | URG | ACK)) == ACK)
            & (seg.seq == wire(self.recv.next))
            & (self.recv.early.len == 0)
            & matches!(self.send.fin, Fin::None)
            & matches!(self.idle, crate::conn::Idle::Off)
            & !self.paws_rejects_fields(seg.flags, seg.stamps);
        if predicted {
            if seg.text > 0 {
                let text = seg.text as u64;
                if (seg.ack == wire(self.send.una))
                    & (self.send.una <= self.send.max)
                    & (text <= self.receive_window())
                    & (text <= self.room())
                {
                    let offered = u64::from(seg.window) << self.agreed.send_shift;
                    if offered > self.send.max_window {
                        self.send.max_window = offered;
                    }
                    self.update_window(self.recv.next, self.send.una, seg.window);
                    if let Some((value, _)) = seg.stamps
                        && self.recv.next <= self.last_ack_sent
                    {
                        self.ts_recent = value;
                    }
                    let taken = self.recv.buffer.write(&bytes[seg.at..seg.at + seg.text]);
                    self.recv.next += taken as u64;
                    self.changed = true;
                    self.text_taken();
                    if self.recv.next >= LIMIT {
                        self.reset();
                    }
                    if self.ack_owed
                        | (self.unsent() > 0)
                        | !matches!(self.resend, Resend::No)
                        | matches!(self.keep_alive_owed, crate::conn::KeepAlive::Owed)
                        | (self.send.next == self.send.iss)
                    {
                        self.owes = true;
                    }
                    return Reply::None;
                }
            } else {
                let ack = lift_seq(self.send.una, seg.ack);
                if (self.send.una < ack) & (ack <= self.send.max) {
                    let offered = u64::from(seg.window) << self.agreed.send_shift;
                    if offered > self.send.max_window {
                        self.send.max_window = offered;
                    }
                    self.advance_una(ack, seg.stamps);
                    self.update_window(self.recv.next, ack, seg.window);
                    if let Some((value, _)) = seg.stamps
                        && self.recv.next <= self.last_ack_sent
                    {
                        self.ts_recent = value;
                    }
                    if self.recv.next >= LIMIT {
                        self.reset();
                    }
                    if self.ack_owed
                        | (self.unsent() > 0)
                        | !matches!(self.resend, Resend::No)
                        | matches!(self.keep_alive_owed, crate::conn::KeepAlive::Owed)
                        | (self.send.next == self.send.iss)
                    {
                        self.owes = true;
                    }
                    return Reply::None;
                }
            }
        }
        self.arrive_open_general(seg, bytes)
    }

    /// General RFC 9293 section 3.10.7.4 arrival path for every segment
    /// outside the header-predicted cases.
    #[cold]
    #[inline(never)]
    fn arrive_open_general(&mut self, seg: Seg, bytes: &[u8]) -> Reply {
        let seg = &seg;
        let length = segment_length(seg);
        let paws = self.paws_rejects(seg);
        if paws | !acceptable(self.recv.next, self.receive_window(), seg.seq, length) {
            if !has(seg.flags, RST) {
                self.ack_owed = true;
                self.owes = true;
                if !paws {
                    self.time_wait_again(seg.flags, seg.seq, seg.text);
                }
            }
            return Reply::None;
        }
        if has(seg.flags, RST) {
            self.arrive_reset(seg.seq);
            if self.ack_owed {
                self.owes = true;
            }
            return Reply::None;
        }
        if has(seg.flags, SYN) {
            if matches!(self.state, State::SynReceived) & matches!(self.opened, Opened::Passive) {
                self.listen_again();
                return Reply::None;
            }
            // RFC 5961 section 4.2: a challenge ACK.
            self.ack_owed = true;
            self.owes = true;
            return Reply::None;
        }
        if !has(seg.flags, ACK) {
            return Reply::None;
        }
        let reply = self.arrive_ack(seg);
        if !matches!(reply, Step::Go) {
            if self.ack_owed {
                self.owes = true;
            }
            return match reply {
                Step::Reset(r) => r,
                _ => Reply::None,
            };
        }
        self.note_timestamp(seg);
        self.arrive_text(seg, bytes);
        if self.ack_owed
            | (self.unsent() > 0)
            | !matches!(self.send.fin, Fin::None)
            | !matches!(self.resend, Resend::No)
            | matches!(self.keep_alive_owed, crate::conn::KeepAlive::Owed)
            | (self.send.next == self.send.iss)
        {
            self.owes = true;
        }
        Reply::None
    }

    /// A retransmission of the peer's FIN in TIME-WAIT, answered with an ACK
    /// as an old segment, restarts the 2 MSL timer (RFC 9293 section
    /// 3.10.7.4, TIME-WAIT STATE: "Acknowledge it, and restart the 2 MSL
    /// timeout"; `TcpProtoSpec.restartsTimeWait`).
    #[cold]
    #[inline(never)]
    const fn time_wait_again(&mut self, flags: u8, sequence: u32, text: usize) {
        let again = matches!(self.state, State::TimeWait)
            & has(flags, FIN)
            & !has(flags, SYN)
            & self.recv.fin;
        if !again {
            return;
        }
        let fin_at = lift_seq(self.recv.next, sequence) + text as u64;
        if fin_at + 1 == self.recv.next {
            let now = self.now;
            self.enter_time_wait(now);
        }
    }

    /// The second check, a reset (RFC 5961 section 3.2): taken when SEG.SEQ
    /// is exactly RCV.NXT, else answered with a challenge ACK.
    #[cold]
    #[inline(never)]
    const fn arrive_reset(&mut self, sequence: u32) {
        let position = lift_seq(self.recv.next, sequence);
        if position == self.recv.next {
            self.reset();
        } else {
            self.ack_owed = true;
        }
    }

    /// RFC 7323 section 4.3: TS.Recent takes the segment's `TSval` when the
    /// segment covers Last.ACK.sent.
    const fn note_timestamp(&mut self, seg: &Seg) {
        if let Some((value, _)) = seg.stamps {
            let position = lift_seq(self.recv.next, seg.seq);
            if position <= self.last_ack_sent {
                self.ts_recent = value;
            }
        }
    }
}

/// What the ACK check decided.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Go on to the text and FIN.
    Go,
    /// Drop the segment (an ACK may be owed).
    Drop,
    /// Drop it and send this reset.
    Reset(Reply),
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Conn<B> {
    /// The fifth check, the ACK field (section 3.10.7.4, RFC 5961 section
    /// 5.2), by state.
    #[allow(
        clippy::inline_always,
        reason = "inlining into arrive_open keeps Seg in registers and eliminates stack STLF"
    )]
    #[inline(always)]
    pub fn arrive_ack(&mut self, seg: &Seg) -> Step {
        let ack = lift_seq(self.send.una, seg.ack);
        if matches!(self.state, State::SynReceived) {
            if (self.send.una < ack) & (ack <= self.send.max) {
                // A CLOSE queued in SYN-RECEIVED is processed now (RFC 9293
                // section 3.10.4): FIN-WAIT-1.
                self.state = if matches!(self.send.fin, Fin::None) {
                    State::Established
                } else {
                    State::FinWait1
                };
                self.changed = true;
                self.send.window = u64::from(seg.window) << self.agreed.send_shift;
                self.send.max_window = self.send.window;
                self.send.wl1 = lift_seq(self.recv.next, seg.seq);
                self.send.wl2 = ack;
            } else {
                return Step::Reset(Reply::Reset(seg.ack));
            }
        }
        // RFC 5961 section 5.2: SEG.ACK below SND.UNA - MAX.SND.WND or
        // past SND.NXT is answered with an ACK and dropped. SND.NXT is the
        // highest position sent (`send.max`): a retransmission timeout moves
        // `send.next` back to resend, not the RFC's SND.NXT.
        let low = sub0(self.send.una, self.send.max_window);
        if (ack < low) | (ack > self.send.max) {
            self.ack_owed = true;
            return Step::Drop;
        }
        // MAX.SND.WND: "the largest window that the local sender has ever
        // received from its peer" (RFC 5961 section 5.2), from every ACK
        // processed, newer than the last window update or not.
        let offered = u64::from(seg.window) << self.agreed.send_shift;
        if offered > self.send.max_window {
            self.send.max_window = offered;
        }
        if matches!(self.state, State::TimeWait) {
            return Step::Go;
        }
        let una = self.send.una;
        if (una < ack) & (ack <= self.send.max) {
            self.advance_una(ack, seg.stamps);
        } else if (ack == una) & (seg.text == 0) & (self.send.max > una) {
            self.duplicate(seg.window);
        }
        if (una <= ack) & (ack <= self.send.max) {
            self.update_window(lift_seq(self.recv.next, seg.seq), ack, seg.window);
        }
        if self.idle_on() {
            self.idle_acked();
        }
        self.after_ack()
    }

    /// The states' own steps after an ACK (section 3.10.7.4, fifth check):
    /// FIN-WAIT-1 to FIN-WAIT-2 once the FIN is acknowledged, CLOSING to
    /// TIME-WAIT, LAST-ACK to CLOSED.
    #[allow(
        clippy::inline_always,
        reason = "tiny established-state check inside arrive_ack"
    )]
    #[inline(always)]
    const fn after_ack(&mut self) -> Step {
        let fin_acked = match self.send.fin {
            Fin::Sent(at) => self.send.una > at,
            _ => false,
        };
        if !fin_acked {
            return Step::Go;
        }
        match self.state {
            State::FinWait1 => {
                self.state = State::FinWait2;
                self.changed = true;
                Step::Go
            }
            State::Closing => {
                let now = self.now;
                self.enter_time_wait(now);
                Step::Drop
            }
            State::LastAck => {
                self.close_row();
                Step::Drop
            }
            _ => Step::Go,
        }
    }

    /// An ACK that moves SND.UNA to `ack`: the acknowledged text leaves the
    /// send buffer, an RTT sample, cwnd grows (RFC 5681), and the
    /// retransmission timer restarts or stops (RFC 6298 5.2, 5.3).
    #[allow(
        clippy::inline_always,
        reason = "inlining into arrive_ack keeps Seg in registers and avoids stack STLF"
    )]
    #[inline(always)]
    pub(crate) fn advance_una(&mut self, ack: u64, stamps: Option<(u32, u32)>) {
        let una = self.send.una;
        let fin_at = match self.send.fin {
            Fin::Sent(at) => at,
            _ => FAR,
        };
        // The SYN takes the position at ISS, and the FIN the one after the
        // text: neither is in the send buffer.
        let text_start = max64(una, self.send.iss + 1);
        let text_end = min64(ack, fin_at);
        let acked = sub0(text_end, text_start);
        self.send.buffer.consume(acked as usize);
        if self.send.buffer.len == 0 {
            self.send.buffer.start = 0;
        }
        self.send.una = ack;
        if self.send.next < ack {
            self.send.next = ack;
        }
        self.sample_from_stamps(stamps);
        let next = self.send.max;
        self.congestion = congestion::new_ack(self.congestion, acked, una, next);
        if ack >= self.send.max {
            self.set_retransmit(FAR);
        } else {
            let at = self.now.saturating_add(self.rto_ms());
            self.set_retransmit(at);
            if self.idle_on() {
                self.outstanding_since = self.now;
            }
        }
        self.changed = true;
    }

    /// A duplicate ACK (RFC 5681 section 3.2): the third sends the first
    /// unacknowledged segment again.
    #[cold]
    #[inline(never)]
    const fn duplicate(&mut self, window: u16) {
        let advertised = (window as u64) << self.agreed.send_shift;
        if advertised != self.send.window {
            return;
        }
        let flight = congestion::flight(self.send.una, self.send.max);
        let (c, resend) = congestion::duplicate_ack(self.congestion, flight);
        self.congestion = c;
        if matches!(resend, Resend::First) {
            self.resend = Resend::First;
        }
    }

    /// The send window's update (section 3.10.7.4): when the segment is
    /// newer than the last update.
    pub(crate) const fn update_window(&mut self, position: u64, ack: u64, field: u16) {
        let s = &mut self.send;
        let newer = (s.wl1 < position) | ((s.wl1 == position) & (s.wl2 <= ack));
        if newer {
            let window = (field as u64) << self.agreed.send_shift;
            s.window = window;
            s.wl1 = position;
            s.wl2 = ack;
        }
    }

    /// The seventh and eighth checks: the text, taken in order at RCV.NXT
    /// into the receive buffer, and the FIN (section 3.10.7.4).
    #[allow(
        clippy::inline_always,
        reason = "inlining into arrive_open keeps Seg in registers and eliminates stack STLF"
    )]
    #[inline(always)]
    fn arrive_text(&mut self, seg: &Seg, bytes: &[u8]) {
        let takes_text = matches!(
            self.state,
            State::Established | State::FinWait1 | State::FinWait2
        );
        let position = lift_seq(self.recv.next, seg.seq);
        if has(seg.flags, URG) & takes_text {
            let up = lift_seq(self.recv.next, seg.seq.wrapping_add(u32::from(seg.urgent)));
            self.recv.urgent = max64(self.recv.urgent, up);
        }
        let whole = if takes_text & (seg.text > 0) {
            self.take_text(seg, bytes, position)
        } else {
            true
        };
        if has(seg.flags, FIN) & whole {
            self.arrive_fin();
        }
        if self.recv.next >= LIMIT {
            self.reset();
        }
    }

    /// The text of an acceptable segment at `position`: the part from
    /// RCV.NXT on that fits the window and the buffer is appended. Answers
    /// whether all of it was, so a FIN after it is in order.
    #[allow(
        clippy::inline_always,
        reason = "inlining into arrive_text keeps Seg in registers and avoids stack STLF"
    )]
    #[inline(always)]
    fn take_text(&mut self, seg: &Seg, bytes: &[u8], position: u64) -> bool {
        if position > self.recv.next {
            self.hold_early(seg.at, seg.text, bytes, position);
            return false;
        }
        let skip = (self.recv.next - position) as usize;
        if skip >= seg.text {
            self.ack_owed = true;
            return skip == seg.text;
        }
        let window = self.receive_window();
        let offered = seg.text - skip;
        let count = min64(min64(offered as u64, window), self.room()) as usize;
        let from = seg.at + skip;
        let taken = self.recv.buffer.write(&bytes[from..from + count]);
        self.recv.next += taken as u64;
        self.join_early();
        self.changed = true;
        self.text_taken();
        taken == offered
    }

    /// Text that came ahead of RCV.NXT: written at its place in the
    /// buffer's room, as much as the window and room hold, and recorded;
    /// answered at once with an ACK (RFC 5681 section 4.2: "an immediate
    /// duplicate ACK").
    #[cold]
    #[inline(never)]
    fn hold_early(&mut self, at: usize, text: usize, bytes: &[u8], position: u64) {
        self.ack_owed = true;
        let offset = position - self.recv.next;
        let window = self.receive_window();
        let room = self.room();
        let limit = min64(window, room);
        if offset >= limit {
            return;
        }
        let count = min64(text as u64, limit - offset);
        if self.recv.early.add(position, position + count) {
            let count = count as usize;
            self.recv
                .buffer
                .write_at(offset as usize, &bytes[at..at + count]);
        }
    }

    /// RCV.NXT moved: early text it now reaches joins the held text.
    #[inline]
    fn join_early(&mut self) {
        if self.recv.early.len == 0 {
            return;
        }
        self.join_early_held();
    }

    #[cold]
    #[inline(never)]
    fn join_early_held(&mut self) {
        let next = self.recv.next;
        let end = self.recv.early.reached(next);
        if end > next {
            self.recv.buffer.extend((end - next) as usize);
            self.recv.next = end;
        }
    }

    /// Text was taken in order: an ACK is owed now with no delay set or
    /// for the second segment since the last one, else after the delay
    /// (RFC 9293 section 3.8.6.3).
    #[inline]
    pub(crate) const fn text_taken(&mut self) {
        self.recv.unacknowledged = self.recv.unacknowledged.saturating_add(1);
        if (self.ack_delay_ms == 0) | (self.recv.unacknowledged >= 2) {
            self.ack_owed = true;
            return;
        }
        if self.timers.ack == FAR {
            let at = self.now.saturating_add(self.ack_delay_ms);
            self.set_ack(at);
        }
    }

    /// The eighth check, a FIN in order (section 3.10.7.4).
    #[cold]
    #[inline(never)]
    const fn arrive_fin(&mut self) {
        if self.recv.fin {
            if matches!(self.state, State::TimeWait) {
                let now = self.now;
                self.enter_time_wait(now);
            }
            self.ack_owed = true;
            return;
        }
        self.recv.fin = true;
        self.recv.next += 1;
        self.ack_owed = true;
        self.changed = true;
        match self.state {
            State::SynReceived | State::Established => self.state = State::CloseWait,
            State::FinWait1 => {
                let acked = match self.send.fin {
                    Fin::Sent(at) => self.send.una > at,
                    _ => false,
                };
                if acked {
                    let now = self.now;
                    self.enter_time_wait(now);
                } else {
                    self.state = State::Closing;
                }
            }
            State::FinWait2 => {
                let now = self.now;
                self.enter_time_wait(now);
            }
            _ => {}
        }
    }
}
