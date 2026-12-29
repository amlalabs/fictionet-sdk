//! SEGMENT ARRIVES (RFC 9293 section 3.10.7), for a segment the host
//! matched to this row: its fields decoded once where they lie, and the
//! rules run on them and the row's own fields.

use fictionet_core::rtt::{Tcp as Estimator, TcpSample};
use fictionet_proto_tcp::segment::{Decoded, Permitted, SackBlock};

use crate::assemble::Run;
use crate::congestion::{self, Algorithm, Recovery, Repair, Resend};
use crate::conn::{
    COLD_IW, COLD_LIMITED, COLD_RX, CloseReport, Conn, Crossing, DEFAULT_MSS_V4, DEFAULT_MSS_V6,
    Ecn, EcnState, Fin, FirstSynAck, Opened, PartialAck, Sack, Scaling, Stamps, State,
    floored_send_mss,
};
use crate::flight::RESENT;
use crate::seq::{CYCLE, FAR, LIMIT, in_window, le32, lift_seq, lt32, max64, min64, sub0, wire};
use crate::user::CallError;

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
/// ECE (ECN-Echo, RFC 3168 section 6.1).
pub const ECE: u8 = 0x40;
/// CWR (Congestion Window Reduced, RFC 3168 section 6.1).
pub const CWR: u8 = 0x80;

/// The octets the Timestamps option takes in a segment's header, padded
/// (RFC 7323 section 3.2).
pub const TIMESTAMPS_LEN: u64 = 12;

/// RFC 7323 section 5.5: TS.Recent idle invalidation threshold (24 days in ms).
pub const TS_IDLE_LIMIT_MS: u64 = 24 * 24 * 60 * 60 * 1000;

/// A reset the host sends in answer to a segment (section 3.10.7.1 and the
/// ACK checks of 3.10.7.2 to 3.10.7.4): its sequence number and, when it
/// carries one, its acknowledgment. A passive SYN retry past R1 answers
/// with `Advise` instead: no reset, and negative advice owed to the layer
/// above (section 3.8.3 (b)).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply {
    /// No reset.
    None,
    /// No reset; the SYN,ACK the arrival sends again is past R1, so the
    /// host owes negative advice before it.
    Advise,
    /// `<SEQ=SEG.ACK><CTL=RST>`.
    Reset(u32),
    /// `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`.
    ResetAck(u32),
}

/// The fields of an arriving segment the rules read.
#[derive(Clone, Copy, Debug)]
pub struct Seg {
    /// SEG.SEQ.
    pub(crate) seq: u32,
    /// SEG.ACK.
    pub(crate) ack: u32,
    /// The control bits.
    pub(crate) flags: u8,
    /// SEG.WND, unscaled.
    pub(crate) window: u16,
    /// SEG.UP.
    pub(crate) urgent: u16,
    /// The text's offset in the segment's octets.
    pub(crate) at: usize,
    /// The text's length.
    pub(crate) text: usize,
    /// `TSval` and `TSecr`, when the segment carries the option.
    pub(crate) stamps: Option<(u32, u32)>,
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

/// The acceptability test on RCV.NXT `next` and RCV.WND `window`.
/// A zero-length segment may start at either window edge. A nonempty
/// segment can be trimmed if it overlaps the receive window.
#[allow(
    clippy::inline_always,
    reason = "a few instructions on every segment; keeps Seg in registers inside Tcp::take"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
#[must_use]
pub const fn acceptable(next: u64, window: u64, sequence: u32, length: u64) -> bool {
    let position = lift_seq(next, sequence);
    if length == 0 {
        return (position >= next) & (position.saturating_sub(next) <= window);
    }
    (position.saturating_sub(next) < window) & (next.saturating_sub(position) < length)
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

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// The local MSS for the current handshake.
    #[must_use]
    pub(crate) const fn receive_mss(&self) -> u64 {
        self.incarnation.agreed.receive_mss
    }

    /// Eff.snd.MSS a SYN or SYN,ACK with the MSS option `mss` (raised to
    /// `MIN_SEND_MSS`, `floored_send_mss`; the default `SendMSS` without
    /// one, MUST-15) sets (RFC 9293 section 3.7.1):
    /// `min(SendMSS + 20, MMS_S) - TCPhdrsize - IPoptionsize`, with `MMS_S`
    /// the link's (this end's own MSS plus 20) and `TCPhdrsize` the twenty
    /// octets and the twelve of the Timestamps option, which every segment
    /// carries when this end offers Timestamps and the segment carries them
    /// (`stamps`, RFC 7323 section 3.2).
    #[must_use]
    pub(crate) const fn send_mss_for(&self, mss: Option<u16>, stamps: bool) -> u64 {
        let v6 = matches!(
            self.incarnation.ends.network,
            fictionet_proto_tcp::segment::Network::V6 { .. }
        );
        let peer = match mss {
            Some(m) => floored_send_mss(m as u64),
            None => {
                if v6 {
                    DEFAULT_MSS_V6
                } else {
                    DEFAULT_MSS_V4
                }
            }
        };
        let options = if self.syn_timestamp_offer() & stamps {
            TIMESTAMPS_LEN
        } else {
            0
        };
        sub0(
            min64(
                min64(peer, self.receive_mss()),
                self.incarnation.send_cold.path_mss,
            ),
            options,
        )
    }

    /// The options of a SYN or SYN,ACK, taken on (RFC 9293
    /// section 3.7.1, RFC 7323 sections 2.2 and 3.2): Eff.snd.MSS from the
    /// peer's MSS option or the default, window scaling when both sides
    /// sent the option, timestamps when both did. After a lost SYN the
    /// initial window is one SMSS (RFC 5681 section 3.1).
    pub(crate) const fn agree(
        &mut self,
        mss: Option<u16>,
        window_scale: Option<u8>,
        stamps: Option<(u32, u32)>,
        sack_permitted: Permitted,
        offered_shift: u8,
    ) {
        self.incarnation.agreed.receive_mss = self.receive_mss();
        if let Some(shift) = window_scale {
            self.incarnation.agreed.send_shift = if shift > 14 { 14 } else { shift };
            self.incarnation.agreed.receive_shift = offered_shift;
            self.incarnation.agreed.scaling = Scaling::On;
        } else {
            self.incarnation.agreed.send_shift = 0;
            self.incarnation.agreed.receive_shift = 0;
            self.incarnation.agreed.scaling = Scaling::Off;
        }
        if self.syn_timestamp_offer() {
            if let Some((value, _)) = stamps {
                self.incarnation.agreed.stamps = Stamps::On;
                self.incarnation.ts_recent = value;
                self.incarnation.recv_cold.ts_recent_at = self.now;
            } else {
                self.incarnation.agreed.stamps = Stamps::Off;
            }
        } else {
            self.incarnation.agreed.stamps = Stamps::Off;
        }
        self.incarnation.agreed.sack = if matches!(sack_permitted, Permitted::Yes) {
            Sack::On
        } else {
            Sack::Off
        };
        self.incarnation.agreed.send_mss = self.send_mss_for(mss, stamps.is_some());
        let repair = if matches!(sack_permitted, Permitted::Yes) {
            Repair::Sack
        } else {
            Repair::Partial
        };
        // RFC 5681 section 3.1: "if the SYN or SYN/ACK is lost, the initial
        // window used by a sender after a correctly transmitted SYN MUST be
        // one segment consisting of at most SMSS bytes." In SYN-SENT only a
        // retransmission timeout of the SYN leaves the recovery at Timeout.
        let syn_resent = matches!(self.incarnation.state, State::SynSent)
            & matches!(self.incarnation.congestion.recovery, Recovery::Timeout);
        self.incarnation.congestion = congestion::Congestion::opened(
            self.incarnation.agreed.send_mss,
            self.incarnation.send.iss,
            repair,
        );
        if syn_resent {
            self.incarnation.congestion.cwnd = self.incarnation.agreed.send_mss;
        }
        self.refresh_cold_mask();
    }

    /// SEGMENT ARRIVES in SYN-SENT (section 3.10.7.3). A SYN or SYN,ACK
    /// leaving an effective send MSS of 0 (section 3.7.1) leaves no room for
    /// text and is answered with a reset: a SYN,ACK with an acceptable ACK
    /// ends the connection, reported; a SYN without ACK acknowledges nothing
    /// of ours and leaves the connection in SYN-SENT as it was.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_lines)]
    pub(crate) fn arrive_syn_sent(
        &mut self,
        mss: Option<u16>,
        window_scale: Option<u8>,
        sack_permitted: Permitted,
        seg: Seg,
        bytes: &[u8],
        shift: u8,
    ) -> Reply {
        self.owes = true;
        let acceptable_ack = if has(seg.flags, ACK) {
            let ack = lift_seq(self.incarnation.send.una, seg.ack);
            if (ack <= self.incarnation.send.iss) | (ack > self.incarnation.send.max) {
                return reset_for(seg);
            }
            if self.echoes_unsent(seg.stamps) {
                // RFC 7323 section 4.1: TSecr echoes a TSval this end sent, and
                // from SYN-SENT only the first SYN's up to now were sent. Linux
                // (tcp_rcv_synsent_state_process, PAWSActiveRejected) answers
                // such a segment with a reset and stays in SYN-SENT.
                return reset_for(seg);
            }
            (self.incarnation.send.una < ack) & (ack <= self.incarnation.send.max)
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
        if self.send_mss_for(mss, seg.stamps.is_some()) == 0 {
            if acceptable_ack {
                self.reset();
            }
            return reset_for(seg);
        }
        self.heard(self.now);
        self.incarnation.recv.irs = CYCLE + u64::from(seg.seq);
        self.incarnation.recv.next = self.incarnation.recv.irs + 1;
        self.incarnation.recv.edge = self.incarnation.recv.next;
        self.incarnation.recv.urgent = self.incarnation.recv.next;
        self.incarnation.recv_cold.consumed = self.incarnation.recv.next;
        self.incarnation.last_ack_sent = self.incarnation.recv.next;
        let syn_resent = matches!(self.incarnation.congestion.recovery, Recovery::Timeout);
        self.agree(mss, window_scale, seg.stamps, sack_permitted, shift);
        if syn_resent & !acceptable_ack {
            // A crossing SYN acknowledges nothing: a retransmission timeout of
            // our SYN stays in force, so the SYN,ACK resends the SYN for it.
            // The ACK of our SYN ends it, as any ACK of new data does.
            self.incarnation.congestion.recovery = Recovery::Timeout;
        }
        let ecn_enabled = matches!(self.incarnation.ecn.enabled, Ecn::On);
        let syn_ack_ecn = has(seg.flags, ECE) & !has(seg.flags, CWR) & acceptable_ack;
        let sim_syn_ecn = has(seg.flags, ECE) & has(seg.flags, CWR) & !acceptable_ack;
        if ecn_enabled & (syn_ack_ecn | sim_syn_ecn) {
            self.incarnation.agreed.ecn = Ecn::On;
        }
        self.refresh_cold_mask();
        // RFC 7323 §2.2: SYN and SYN,ACK window fields are never scaled.
        self.incarnation.send.window = u64::from(seg.window);
        self.incarnation.send.taken = self.incarnation.send.window;
        self.incarnation.send.max_window = self.incarnation.send.window;
        self.incarnation.send.wl1 = self.incarnation.recv.irs;
        if acceptable_ack {
            self.incarnation.has_rx_ack_window = true;
            self.incarnation.last_rx_ack_window = seg.window;
            let ack = lift_seq(self.incarnation.send.una, seg.ack);
            self.incarnation.send.una = ack;
            self.incarnation.send.edge = ack.saturating_add(self.incarnation.send.window);
            if self.incarnation.send.next < ack {
                self.incarnation.send.next = ack;
            }
            self.incarnation.send.wl2 = ack;
            self.incarnation.state = State::Established;
            self.syn_acked(&seg);
            self.changed = true;
            self.incarnation.ack_owed = true;
            self.offer_window();
            if has(seg.flags, URG) | (seg.text > 0) | has(seg.flags, FIN) {
                self.arrive_text(&seg, bytes);
            }
            return Reply::None;
        }
        self.mark_crossed_syn();
        self.incarnation.state = State::SynReceived;
        self.refresh_cold_mask();
        self.incarnation.send.next = self.incarnation.send.iss;
        self.incarnation.send.wl2 = CYCLE + u64::from(seg.ack);
        self.incarnation.ack_owed = true;
        Reply::None
    }

    /// Keeps the window already offered by our SYN and awaits its SYN,ACK.
    fn mark_crossed_syn(&mut self) {
        if self.incarnation.send.iss < self.incarnation.send.max {
            // Our first SYN already offered an unscaled window. The peer's
            // SYN tells us where that window starts.
            self.offer_syn_window();
            self.incarnation.send.edge = self
                .incarnation
                .send
                .una
                .saturating_add(self.incarnation.send.window);
            self.incarnation.send_cold.crossing = Crossing::Awaited;
            self.incarnation.send_cold.first_syn_ack = FirstSynAck::Owed;
            return;
        }
        self.incarnation.send_cold.crossing = Crossing::Settled;
    }

    /// Whether, in SYN-SENT, `stamps` carries a nonzero `TSecr` outside the
    /// `TSval`s this end sent: from the first SYN's (sent when SND.UNA's
    /// first transmission went) to now. Only when the SYN offered
    /// Timestamps; a `TSecr` of 0 is not checked, as Linux does not.
    pub(crate) const fn echoes_unsent(&self, stamps: Option<(u32, u32)>) -> bool {
        if !self.syn_timestamp_offer() {
            return false;
        }
        let Some((_, echo)) = stamps else {
            return false;
        };
        if echo == 0 {
            return false;
        }
        let first = wire(self.incarnation.retrans.una_since)
            .wrapping_add(self.incarnation.send_cold.ts_offset);
        echo.wrapping_sub(first) > self.tx_tsval().wrapping_sub(first)
    }

    /// The SYN was acknowledged: its RTT sample (RFC 6298 section 2, from
    /// the echoed timestamp when agreed or Karn's non-timestamp measurement)
    /// and the retransmission timer stopped while nothing else is outstanding.
    fn syn_acked(&mut self, seg: &Seg) {
        self.incarnation.rtt = Estimator::begin_data(self.incarnation.rtt);
        self.sample_from_ack(
            seg.stamps,
            self.incarnation.send.iss,
            self.incarnation.send.una,
        );
        self.incarnation.retrans.r1_advised = false;
        self.incarnation.retrans.retransmissions = 0;
        self.incarnation.retrans.probe_since = FAR;
        self.incarnation.retrans.una_since = self.now;
        // SND.UNA = ISS + 1: the initial window (RFC 5681 section 3.1).
        self.incarnation.cold_mask |= COLD_IW;
        self.refresh_cold_mask();
        if self.incarnation.send.una >= self.incarnation.send.max {
            self.set_retransmit(FAR);
        } else {
            self.incarnation.retrans.retry_since = self.now;
            let at = self.now.saturating_add(self.rto_ms());
            self.set_retransmit(at);
        }
        if self.idle_on() {
            self.arm_idle();
        }
    }

    /// The RTT sample of an advancing ACK up to `ack`: this end's own clock
    /// when it acknowledges the segment Karn's measurement times, sent once
    /// (RFC 6298 section 3, MUST-18), or, after a retransmission, another
    /// segment sent once since the last measurement; else, when Timestamps
    /// were agreed, the echoed timestamp (RFC 7323 section 4.1). `una` is
    /// SND.UNA before this ACK. An ACK of data also counts
    /// for `HyStart++`: its round ends first when the ACK passes it (RFC
    /// 9406 section 4.2), so the sample counts in the round the ACK starts.
    /// The ACK of the SYN alone acknowledges no data, and `HyStart++` starts
    /// after it, as Linux's does in `tcp_init_transfer`.
    #[inline]
    fn sample_from_ack(&mut self, stamps: Option<(u32, u32)>, una: u64, ack: u64) {
        let data = ack > self.incarnation.send.iss + 1;
        if data {
            let next = self.incarnation.send.max;
            congestion::hystart_round(&mut self.incarnation.congestion, ack, next);
        }
        let mut rtt = self.sample_own_clock(una, ack);
        if (rtt == congestion::NO_RTT) & matches!(self.incarnation.agreed.stamps, Stamps::On)
            && let Some((_, echo)) = stamps
        {
            rtt = self.sample(echo);
        }
        if data & (rtt != congestion::NO_RTT) {
            congestion::hystart_sample(&mut self.incarnation.congestion, rtt);
        }
    }

    /// The RTT sample this end's own clock gives of an ACK from `una` to
    /// `ack`, or [`congestion::NO_RTT`].
    #[inline]
    fn sample_own_clock(&mut self, una: u64, ack: u64) -> u64 {
        if self.incarnation.karn.active & (ack >= self.incarnation.karn.seq) {
            return self.sample_karn();
        }
        if ack <= self.incarnation.karn.measured {
            return congestion::NO_RTT;
        }
        let fin_at = self.incarnation.send.fin_at();
        let sent_at = self.flight.sent_once(una, ack, fin_at);
        if sent_at == RESENT {
            return congestion::NO_RTT;
        }
        self.sample_sent(sent_at)
    }

    /// A non-Timestamp RTT sample via Karn's algorithm (RFC 6298 section 3,
    /// RFC 9293 MUST-18): taken only when the timed segment was never
    /// retransmitted (`karn.active`). Answers the sample in milliseconds,
    /// or [`congestion::NO_RTT`] when none was taken.
    #[inline]
    fn sample_karn(&mut self) -> u64 {
        self.incarnation.karn.active = false;
        self.sample_sent(self.incarnation.karn.sent_at)
    }

    /// The RTT sample of a segment that went once, at `sent_at`.
    fn sample_sent(&mut self, sent_at: u64) -> u64 {
        if self.now < sent_at {
            return congestion::NO_RTT;
        }
        let observation = TcpSample {
            sent_at,
            acknowledged_at: self.now,
            retransmitted: false,
            timestamp_disambiguated: false,
        };
        self.observe_rtt(&observation)
    }

    /// An RTT sample from the echoed timestamp `echo` (RFC 7323 section
    /// 4.1): the segment it echoes was sent at that time on this end's
    /// clock. Uses 32-bit wrapping subtraction so samples succeed across
    /// 2^32 ms clock wraps. Answers the sample in milliseconds, or
    /// [`congestion::NO_RTT`] when none was taken.
    fn sample(&mut self, echo: u32) -> u64 {
        let r = self.tx_tsval().wrapping_sub(echo);
        if r >= 0x8000_0000 {
            return congestion::NO_RTT;
        }
        let observation = TcpSample {
            sent_at: 0,
            acknowledged_at: u64::from(r),
            retransmitted: false,
            timestamp_disambiguated: true,
        };
        self.observe_rtt(&observation)
    }

    /// Takes `observation` into the RTT estimator; answers its sample in
    /// milliseconds.
    #[inline]
    fn observe_rtt(&mut self, observation: &TcpSample) -> u64 {
        let elapsed = observation.acknowledged_at - observation.sent_at;
        self.incarnation.karn.measured = self.incarnation.send.max;
        self.incarnation.min_rtt_sample = Some(match self.incarnation.min_rtt_sample {
            Some(previous) => min64(previous, elapsed),
            None => elapsed,
        });
        Estimator::observe(
            &self.incarnation.rtt_config,
            &mut self.incarnation.rtt,
            observation,
        );
        elapsed
    }

    /// A reset taken (section 3.10.7.4, second check): back to LISTEN from a passive SYN-RECEIVED the user has not closed
    /// (`returns_to_listen`; the octets SEND queued there added to
    /// `reports.abandoned`), else CLOSED with flushed buffers, the octets
    /// received in order kept for RECEIVE (`receive_refusal`), and
    /// `CloseReport::Refused` from any other SYN-RECEIVED ("the connection
    /// was refused; signal the user "connection refused""), and in TIME-WAIT,
    /// where both FINs are acknowledged, `CloseReport::Normal` as at the 2 MSL
    /// timeout, or `CloseReport::Aborted` (MUST-12).
    #[cold]
    #[inline(never)]
    pub(crate) const fn reset(&mut self) {
        let back = matches!(self.incarnation.state, State::SynReceived) & self.returns_to_listen();
        if back {
            self.passive_back_to_listen();
        } else {
            self.reports.close = match self.incarnation.state {
                State::SynReceived => CloseReport::Refused,
                State::TimeWait => CloseReport::Normal,
                _ => CloseReport::Aborted,
            };
            self.reports.pending = true;
            // Refused while our SYN was not acknowledged.
            self.incarnation.ended =
                Some(if self.incarnation.send.una > self.incarnation.send.iss {
                    CallError::ConnectionReset
                } else {
                    CallError::ConnectionRefused
                });
            self.close_row();
            self.send_buffer.clear();
            self.early.clear();
            self.sacked.clear();
        }
        self.refresh_cold_mask();
        self.changed = true;
    }

    /// Whether `seg` is a SYN that may reopen this TIME-WAIT row (RFC 9293
    /// 3.6.1 MAY-2, RFC 6191) for a new connection whose <SYN,ACK> carries
    /// Timestamps when `offers` and the SYN does: the host hands it to a
    /// record in LISTEN on the port and the TIME-WAIT record ends
    /// (`Tcp::take`). A listener drops a SYN from a mapped peer, so the
    /// existing connection must handle it.
    #[must_use]
    pub(crate) const fn may_hand_off_time_wait(&self, seg: &Seg, offers: bool) -> bool {
        !crate::mapped_peer(&self.incarnation.ends)
            && matches!(self.time_wait_syn_freshness(seg, offers), Some(true))
    }

    /// Classifies a bare SYN on a reusable TIME-WAIT row under RFC 6191, for
    /// a new incarnation that offers Timestamps when `offers` ("TCP
    /// Timestamps would be enabled for the new incarnation"). When the row
    /// cannot be reused, the usual arrival checks still apply.
    const fn time_wait_syn_freshness(&self, seg: &Seg, offers: bool) -> Option<bool> {
        if self.orphaned | !matches!(self.incarnation.state, State::TimeWait) {
            return None;
        }
        if self.incarnation.ack_owed | (self.incarnation.timers.ack != FAR) {
            return None;
        }
        // An eligible TIME-WAIT incarnation has no live queue entries, so
        // the tentative handshake can reuse the backing allocations.
        if (self.recv_buffer.len != 0)
            | (self.send_buffer.len != 0)
            | (self.early.len != 0)
            | (self.sacked.len != 0)
        {
            return None;
        }
        if self.incarnation.send.max >= LIMIT - (1u64 << 33) {
            return None;
        }
        if !has(seg.flags, SYN) | has(seg.flags, ACK) | has(seg.flags, RST) | has(seg.flags, FIN) {
            return None;
        }
        let seq_gt = lt32(wire(self.incarnation.recv.next).wrapping_sub(1), seg.seq);
        if offers && let Some((tsval, _)) = seg.stamps {
            return Some(
                !matches!(self.incarnation.agreed.stamps, Stamps::On)
                    | lt32(self.incarnation.ts_recent, tsval)
                    | ((tsval == self.incarnation.ts_recent) & seq_gt),
            );
        }
        Some(seq_gt)
    }

    /// SEGMENT ARRIVES with decoded options and IP CE flag: drops an old
    /// duplicate SYN in TIME-WAIT (RFC 6191, for a new incarnation that
    /// would offer Timestamps when `tw_offers`), handles RFC 2018 SACK
    /// block ingestion, and RFC 3168 ECN CE marking, delegating core RFC
    /// 9293 section 3.10.7.4 processing to `arrive_open`.
    #[allow(
        clippy::inline_always,
        reason = "one frame less on the general arrival path"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn arrive_open_with(
        &mut self,
        decoded: &Decoded,
        seg: Seg,
        bytes: &[u8],
        ce: bool,
        tw_offers: bool,
    ) -> Reply {
        // A SYN that may reopen TIME-WAIT reaches the row only when no
        // record in LISTEN takes it (`Tcp::take`). The old connection's
        // Timestamp requirement still applies (RFC 7323 section 3.2).
        let discard = match self.time_wait_syn_freshness(&seg, tw_offers) {
            None => false,
            Some(fresh) => {
                !fresh
                    || (matches!(self.incarnation.agreed.stamps, Stamps::On)
                        && seg.stamps.is_none())
            }
        };
        if discard {
            return Reply::None;
        }
        let crossing = self.crossing_awaited();
        let has_ack = has(seg.flags, ACK);
        let ce_ecn = ce & matches!(self.incarnation.agreed.ecn, Ecn::On);
        let reply = if (matches!(self.incarnation.agreed.sack, Sack::On)
            & (decoded.options.sack_len > 0)
            & has_ack)
            | ce_ecn
        {
            self.arrive_open_general_with(
                seg,
                bytes,
                &decoded.options.sack,
                decoded.options.sack_len,
                ce,
            )
        } else if matches!(self.incarnation.state, State::Established) {
            self.arrive_open(seg, bytes)
        } else {
            self.arrive_open_general(seg, bytes)
        };
        if crossing {
            self.crossing_syn_ack(&seg);
        }
        reply
    }

    /// Records the SACK blocks of an ACK of `new_una` in `sacked` (RFC 2018 /
    /// RFC 6675), and moves SND.NXT past the text they report there. The runs
    /// the ACK passes leave first, so their places are free for its blocks. A
    /// block that starts at or below the new SND.UNA records nothing, as in
    /// Linux (`tcp_is_sackblock_valid`).
    #[cold]
    #[inline(never)]
    fn ingest_sack_blocks(
        &mut self,
        sack: &[SackBlock; 4],
        sack_len: u8,
        inspect_new: bool,
        new_una: u64,
    ) -> bool {
        let count = sack_len as usize;
        let limit = if count <= 4 { count } else { 4 };
        let last = self.incarnation.send_cold.ep_last_seq;
        let una = max64(self.incarnation.send.una, new_una);
        self.sacked.prune_below(una);
        let mut covered = false;
        let mut i = 0;
        let mut learned = false;
        while i < limit {
            let block = sack[i];
            let left = lift_seq(self.incarnation.send.una, block.left);
            let right = lift_seq(self.incarnation.send.una, block.right);
            if (left > una) & (left < right) & (right <= self.incarnation.send.max) {
                // New SACK information needs a hole at or past `dropped`:
                // below it the scoreboard may have had no place for a block
                // the peer already reported (RFC 6675 section 2).
                if inspect_new & !learned {
                    let hole = self
                        .sacked
                        .first_hole(max64(left, self.sacked.dropped), right);
                    if hole.0 < hole.1 {
                        learned = true;
                    }
                }
                let _ = self.sacked.add(left, right);
                // A block holds the whole run a segment arrived in.
                covered |= (left <= last) & (last < right);
            }
            i += 1;
        }
        if matches!(self.incarnation.congestion.recovery, Recovery::Fast) {
            self.ep_round_check(covered);
        }
        self.skip_sacked();
        self.refresh_cold_mask();
        learned
    }

    /// RFC 5681 section 4.3: "the number of segments transmitted in each
    /// RTT MUST be no more than half the number of outstanding segments when
    /// the loss was detected". The episode's round of `ep_seg_budget`
    /// segments ends one RTT after the last segment it sent: at an ACK that
    /// acknowledges, cumulatively or by a SACK block (`covered`), that
    /// segment, whatever holes remain below it. An ACK of an earlier segment
    /// of the round, even one sent in the same millisecond, can come sooner
    /// than one RTT after the later ones. The minimum RTT observed at each
    /// send (`ep_min_until`) also keeps an ACK that comes sooner, such as one
    /// of a resend's original transmission, from ending the round. With SACK,
    /// when those segments were lost, the ACKs of earlier ones still arrive,
    /// and the round ends at the first at or after a finite `ep_round_until`:
    /// each segment's send time plus the smoothed RTT as it stood when it went.
    /// A saturated deadline can still end the round through ACK coverage.
    /// Without SACK the
    /// repairs follow partial ACKs, each of which acknowledges the repair
    /// before it, the round's last segment.
    #[cold]
    #[inline(never)]
    const fn ep_round_check(&mut self, covered: bool) {
        let cold = &self.incarnation.send_cold;
        let acked = covered & (self.now >= cold.ep_min_until);
        let timed = matches!(self.incarnation.congestion.repair, Repair::Sack)
            & (cold.ep_round_until < FAR)
            & (self.now >= cold.ep_round_until);
        if acked | timed {
            self.incarnation.send_cold.ep_seg_sent = 0;
        }
    }

    /// [`ep_round_check`](Self::ep_round_check) for an ACK that moves SND.UNA
    /// to `ack`: it acknowledges the round's last segment when it passes its
    /// start.
    #[cold]
    #[inline(never)]
    const fn ep_round_ack(&mut self, ack: u64) {
        self.ep_round_check(ack > self.incarnation.send_cold.ep_last_seq);
    }

    /// In fast recovery with SACK, the scoreboard's answer to an ACK (RFC
    /// 6675 section 5, steps B and C). cwnd is held to what the scoreboard
    /// shows ([`congestion::sack_window`]). Then the lost segments are owed
    /// again when `NextSeg` rule 1 finds one (not `SACKed`, past `HighRxt`,
    /// lost) and the pipe leaves a segment of room under ssthresh, the
    /// cwnd of RFC 6675 in loss recovery ("cwnd - pipe >= 1 SMSS", step C;
    /// "ssthresh = cwnd = (`FlightSize` / 2)", step 4.2). A fast retransmit
    /// still owed stays owed.
    #[cold]
    #[inline(never)]
    pub(crate) fn sack_recovery(&mut self) {
        let una = self.incarnation.send.una;
        let max = self.incarnation.send.max;
        let rxt = self.incarnation.send_cold.rxt;
        let mss = self.incarnation.congestion.mss;
        let ssthresh = self.incarnation.congestion.ssthresh;
        let edge = self.sacked.lost_edge(mss);
        let pipe = self.sacked.pipe(una, max, edge, rxt);
        let flight = congestion::flight(una, max);
        self.incarnation.congestion =
            congestion::sack_window(self.incarnation.congestion, flight, pipe);
        self.incarnation.send_cold.sack_resent = 0;
        if matches!(self.incarnation.resend, Resend::First) {
            return;
        }
        self.incarnation.resend = Resend::No;
        if self.incarnation.send_cold.ep_seg_sent >= self.incarnation.send_cold.ep_seg_budget {
            return;
        }
        if ssthresh < pipe + mss {
            return;
        }
        let hole = self.sacked.first_hole(max64(una, rxt), edge);
        if hole.0 >= hole.1 {
            return;
        }
        self.incarnation.send_cold.room = ssthresh - pipe;
        self.incarnation.resend = Resend::Lost;
    }

    /// A new loss in the next window cuts the congestion window again.
    #[cold]
    #[inline(never)]
    const fn cap_successive_loss(&mut self, una: u64, prev_cwnd: u64, prev_ssthresh: u64) {
        if (self.incarnation.send_cold.prev_loss_end == 0)
            | (una < self.incarnation.send_cold.prev_loss_start)
            | (una >= self.incarnation.send_cold.prev_loss_end)
        {
            return;
        }
        let mss = self.incarnation.congestion.mss;
        let threshold = max64(sub0(prev_ssthresh, 1), 2 * mss);
        let cwnd = match self.settings.algorithm {
            Algorithm::Reno => max64(prev_cwnd / 2, mss),
            #[cfg(feature = "cubic")]
            Algorithm::Cubic => {
                if prev_cwnd > mss {
                    prev_cwnd - 1
                } else {
                    prev_cwnd
                }
            }
        };
        self.incarnation.congestion.ssthresh =
            min64(self.incarnation.congestion.ssthresh, threshold);
        self.incarnation.congestion.cwnd = min64(self.incarnation.congestion.ssthresh, cwnd);
    }

    /// SACK enters loss recovery when three ACKs carrying new SACK octets have
    /// arrived or the scoreboard marks SND.UNA lost (RFC 6675 section 5, steps
    /// 1 and 2, guarded by section 5.1 against re-entry below `recover`).
    #[cold]
    #[inline(never)]
    fn enter_sack_recovery(&mut self, ece_block: bool, advancing_ack: bool, new_sack: bool) {
        let una = self.incarnation.send.una;
        let next = self.incarnation.send.max;
        let old = self.incarnation.congestion;
        if matches!(old.recovery, Recovery::None)
            & (una > self.incarnation.send.iss)
            & (una < next)
            & new_sack
        {
            if self.incarnation.send_cold.sack_dups < 3 {
                self.incarnation.send_cold.sack_dups += 1;
            }
            self.refresh_cold_mask();
        }
        if !matches!(old.recovery, Recovery::None)
            || sub0(una, 1) < old.recover
            || una >= next
            || ((self.incarnation.send_cold.sack_dups < 3)
                & (self.sacked.lost_edge(old.mss) <= una))
        {
            return;
        }
        // Record the ACK's growth or deflation before changing congestion
        // for the new loss episode.
        if advancing_ack {
            self.recovery_exit = Some(crate::RecoveryExit {
                cwnd: old.cwnd,
                ssthresh: old.ssthresh,
                mss: old.mss,
            });
        }
        let flight = congestion::flight(una, next);
        let data_flight = sub0(flight, self.incarnation.send_cold.limited_sent);
        #[cfg(feature = "cubic")]
        let reduced = una < self.incarnation.ecn.reduced_until;
        let algo = self.settings.algorithm;
        match algo {
            Algorithm::Reno => {
                self.incarnation.congestion.ssthresh =
                    congestion::loss_threshold(data_flight, old.mss);
            }
            #[cfg(feature = "cubic")]
            Algorithm::Cubic => {
                let (c, cb) =
                    congestion::cubic_on_loss(old, self.incarnation.cc.cubic, data_flight);
                self.incarnation.congestion = c;
                self.incarnation.cc.cubic =
                    congestion::cut_once(self.incarnation.cc.cubic, cb, old.cwnd, reduced);
            }
        }
        // Under ECN-Echo ssthresh stays at most its value before (RFC 3168
        // section 6.1.2); cwnd is set from the final ssthresh and only
        // lowered after, so it ends at most ssthresh (RFC 6675 section 5).
        if ece_block {
            self.incarnation.congestion.ssthresh =
                min64(self.incarnation.congestion.ssthresh, old.ssthresh);
        }
        self.incarnation.congestion.cwnd = self.incarnation.congestion.ssthresh;
        self.cap_successive_loss(una, old.cwnd, old.ssthresh);
        if ece_block {
            self.incarnation.congestion.cwnd = min64(self.incarnation.congestion.cwnd, old.cwnd);
        }
        self.clear_limited_transmit();
        self.incarnation.congestion.recovery = Recovery::Fast;
        self.incarnation.congestion.recover = sub0(next, 1);
        self.incarnation.send_cold.loss_flight = flight;
        self.incarnation.send_cold.sack_resent = 0;
        self.incarnation.send_cold.sack_dups = 0;
        self.init_recovery_budget(flight, una, next);
        self.incarnation.send_cold.rxt = una;
        self.incarnation.resend = Resend::First;
        if matches!(self.incarnation.agreed.ecn, Ecn::On) {
            self.incarnation.ecn.cwr_owed = true;
            self.incarnation.ecn.reduced_until = next;
        }
        self.refresh_cold_mask();
    }

    /// Whether a SYN-RECEIVED row that a reset, a SYN, the R2 timeout or a
    /// hard ICMP error ends goes back to LISTEN (RFC 9293 section 3.10.7.4:
    /// "If this connection was initiated with a passive OPEN ..., then
    /// return this connection to LISTEN state"): opened passively, and the
    /// user has not called CLOSE (section 3.10.4, SYN-RECEIVED: the FIN is
    /// queued). After CLOSE the user has let the socket go, and no one is
    /// left to take a connection on the port, so the row is ended as an
    /// actively opened one.
    #[must_use]
    pub const fn returns_to_listen(&self) -> bool {
        matches!(self.incarnation.opened, Opened::Passive)
            & matches!(self.incarnation.send.fin, Fin::None)
    }

    /// A passive SYN-RECEIVED row back in LISTEN (section 3.10.7.4). SENDs
    /// queued in SYN-RECEIVED (section 3.10.2) go with this connection;
    /// the user is told (`Report::Abandoned`). With none queued, "The user
    /// need not be informed".
    #[cold]
    #[inline(never)]
    pub const fn passive_back_to_listen(&mut self) {
        let queued = self.send_buffer.len as u64;
        self.listen_again();
        if queued > 0 {
            self.reports.abandoned = self.reports.abandoned.saturating_add(queued);
            self.reports.pending = true;
        }
    }

    /// The row back in LISTEN on its port, its buffers empty.
    pub(crate) const fn listen_again(&mut self) {
        self.flight.clear();
        self.recovery_exit = None;
        self.incarnation.state = State::Listen;
        self.incarnation.ended = None;
        self.incarnation.wait_v6 = 0;
        self.incarnation.retrans.first_handoff = crate::conn::FirstHandoff::None;
        self.send_buffer.clear();
        self.recv_buffer.clear();
        self.early.clear();
        self.incarnation.send.fin = Fin::None;
        self.incarnation.recv.fin = false;
        self.incarnation.timers = crate::conn::Timers::NONE;
        self.incarnation.keep_alive_at = FAR;
        self.incarnation.user_timeout_at = FAR;
        self.incarnation.keep_alive_owed = crate::conn::KeepAlive::No;
        self.reopen.from_tw = false;
        self.reopen.prev_max = CYCLE;
        self.incarnation.tw_at_far = false;
        self.incarnation.challenge.count = 0;
        self.incarnation.ack_owed = false;
        self.incarnation.cold_mask &= !crate::conn::COLD_DEFERRED;
    }

    /// The row CLOSED: the TCB deleted (section 3.10.7.4).
    pub(crate) const fn close_row(&mut self) {
        self.flight.clear();
        self.incarnation.state = State::Closed;
        self.incarnation.retrans.first_handoff = crate::conn::FirstHandoff::None;
        self.incarnation.timers = crate::conn::Timers::NONE;
        self.incarnation.keep_alive_at = FAR;
        self.incarnation.user_timeout_at = FAR;
        self.incarnation.keep_alive_owed = crate::conn::KeepAlive::No;
        self.reopen.from_tw = false;
        self.reopen.prev_max = CYCLE;
        self.incarnation.tw_at_far = false;
        self.incarnation.ack_owed = false;
        self.incarnation.send.fin = Fin::None;
        self.incarnation.wait_v6 = 0;
        self.incarnation.cold_mask &= !(crate::conn::COLD_DEFERRED | COLD_IW);
        self.owes = !matches!(self.reset, crate::conn::Reset::None);
        self.changed = true;
    }

    /// The window this end offers from now on: `window_offered`, scaled,
    /// and never shrinking (section 3.8.6.2.2).
    pub(crate) fn offer_window(&mut self) {
        let shift = self.incarnation.agreed.receive_shift;
        let field = min64(self.window_offered() >> shift, 65535);
        let edge = self.incarnation.recv.next + (field << shift);
        self.incarnation.recv.edge = max64(self.incarnation.recv.edge, edge);
    }

    /// The window a SYN,ACK offers, unscaled (RFC 7323 section 2.2), offered
    /// from RCV.NXT: no scaling is in force before that SYN,ACK has gone.
    pub(crate) fn offer_syn_window(&mut self) {
        self.incarnation.recv.edge = self.incarnation.recv.next + min64(self.room(), 65535);
    }

    /// The window field `field` went on a SYN: the window it offers,
    /// unscaled (RFC 7323 section 2.2), is offered from now on, never
    /// shrinking.
    pub(crate) fn offered_syn(&mut self, field: u16) {
        let edge = self.incarnation.recv.next + u64::from(field);
        self.incarnation.recv.edge = max64(self.incarnation.recv.edge, edge);
    }

    /// The window field `field` went on a segment other than a SYN: the
    /// window it offers, scaled, is offered from now on, never shrinking.
    pub(crate) fn offered(&mut self, field: u16) {
        let edge = self.incarnation.recv.next
            + (u64::from(field) << self.incarnation.agreed.receive_shift);
        self.incarnation.recv.edge = max64(self.incarnation.recv.edge, edge);
    }

    /// PAWS (RFC 7323 section 5.3): a segment whose `TSval` is older than
    /// TS.Recent is not acceptable. A reset is exempt.
    #[inline]
    pub(crate) const fn paws_rejects_fields(&self, flags: u8, stamps: Option<(u32, u32)>) -> bool {
        if has(flags, RST) {
            return false;
        }
        if !matches!(self.incarnation.agreed.stamps, Stamps::On) {
            return false;
        }
        match stamps {
            Some((value, _)) => {
                lt32(value, self.incarnation.ts_recent)
                    && (sub0(self.now, self.incarnation.recv_cold.ts_recent_at) <= TS_IDLE_LIMIT_MS)
            }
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
    /// no early segments, no queued FIN, no idle timers, no keep-alive
    /// outstanding from before keep-alives were turned off (the general
    /// path's `heard` answers it) and clean PAWS take
    /// the Van Jacobson header-predicted path; every other segment takes
    /// `arrive_open_general` with identical RFC 9293/7323/5961 semantics.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "inlining header prediction into Tcp::take keeps Seg in registers and avoids stack STLF"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn arrive_open(&mut self, seg: Seg, bytes: &[u8]) -> Reply {
        let predicted = matches!(self.incarnation.state, State::Established)
            & ((seg.flags & (SYN | RST | FIN | URG | ECE | CWR | ACK)) == ACK)
            & (seg.seq == wire(self.incarnation.recv.next))
            & (self.early.len == 0)
            & matches!(self.incarnation.send.fin, Fin::None)
            & matches!(self.incarnation.idle, crate::conn::Idle::Off)
            & (self.incarnation.last_keep_alive == FAR)
            & (self.incarnation.send.window > 0)
            & (seg.window > 0)
            & (seg.stamps.is_some() | !matches!(self.incarnation.agreed.stamps, Stamps::On))
            & !self.paws_rejects_fields(seg.flags, seg.stamps);
        if predicted {
            if seg.text > 0 {
                let text = seg.text as u64;
                if (seg.ack == wire(self.incarnation.send.una))
                    & (self.incarnation.send.una <= self.incarnation.send.max)
                    & (text <= self.receive_window())
                    & (text <= self.room())
                {
                    self.recovery_exit = None;
                    self.incarnation.has_rx_ack_window = true;
                    self.incarnation.last_rx_ack_window = seg.window;
                    let offered = u64::from(seg.window) << self.incarnation.agreed.send_shift;
                    if offered > self.incarnation.send.max_window {
                        self.incarnation.send.max_window = offered;
                    }
                    self.update_window(
                        self.incarnation.recv.next,
                        self.incarnation.send.una,
                        seg.window,
                    );
                    if matches!(self.incarnation.agreed.stamps, Stamps::On)
                        && let Some((value, _)) = seg.stamps
                        && self.incarnation.recv.next <= self.incarnation.last_ack_sent
                        && (le32(self.incarnation.ts_recent, value)
                            || sub0(self.now, self.incarnation.recv_cold.ts_recent_at)
                                > TS_IDLE_LIMIT_MS)
                    {
                        self.incarnation.ts_recent = value;
                        self.incarnation.recv_cold.ts_recent_at = self.now;
                    }
                    let taken = self.recv_buffer.write(&bytes[seg.at..seg.at + seg.text]);
                    self.incarnation.recv.next += taken as u64;
                    self.changed = true;
                    self.text_taken();
                    if self.incarnation.recv.next >= LIMIT {
                        self.reset();
                        return Reply::None;
                    }
                    if self.incarnation.ack_owed
                        | (self.unsent() > 0)
                        | !matches!(self.incarnation.resend, Resend::No)
                        | matches!(
                            self.incarnation.keep_alive_owed,
                            crate::conn::KeepAlive::Owed
                        )
                        | (self.incarnation.send.next == self.incarnation.send.iss)
                    {
                        self.owes = true;
                    }
                    return Reply::None;
                }
            } else {
                let ack = lift_seq(self.incarnation.send.una, seg.ack);
                if (self.incarnation.send.una < ack) & (ack <= self.incarnation.send.max) {
                    self.incarnation.has_rx_ack_window = true;
                    self.incarnation.last_rx_ack_window = seg.window;
                    let offered = u64::from(seg.window) << self.incarnation.agreed.send_shift;
                    if offered > self.incarnation.send.max_window {
                        self.incarnation.send.max_window = offered;
                    }
                    let una = self.incarnation.send.una;
                    self.advance_una(ack, seg.stamps);
                    self.take_window(self.incarnation.recv.next, una, ack, offered);
                    if matches!(self.incarnation.agreed.stamps, Stamps::On)
                        && let Some((value, _)) = seg.stamps
                        && self.incarnation.recv.next <= self.incarnation.last_ack_sent
                        && (le32(self.incarnation.ts_recent, value)
                            || sub0(self.now, self.incarnation.recv_cold.ts_recent_at)
                                > TS_IDLE_LIMIT_MS)
                    {
                        self.incarnation.ts_recent = value;
                        self.incarnation.recv_cold.ts_recent_at = self.now;
                    }
                    if self.incarnation.recv.next >= LIMIT {
                        self.reset();
                        return Reply::None;
                    }
                    if self.incarnation.ack_owed
                        | (self.unsent() > 0)
                        | !matches!(self.incarnation.resend, Resend::No)
                        | matches!(
                            self.incarnation.keep_alive_owed,
                            crate::conn::KeepAlive::Owed
                        )
                        | (self.incarnation.send.next == self.incarnation.send.iss)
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
    /// outside the header-predicted cases (with no incoming SACK blocks).
    fn arrive_open_general(&mut self, seg: Seg, bytes: &[u8]) -> Reply {
        let empty = [SackBlock { left: 0, right: 0 }; 4];
        self.arrive_open_general_with(seg, bytes, &empty, 0, false)
    }

    /// Handles a SYN that reached the fourth check on an open connection
    /// (RFC 9293 §3.10.7.4): a passive SYN-RECEIVED row the user has not
    /// closed returns to LISTEN. Otherwise the RFC 5961 §4.2 and §7
    /// challenge ACK is rate limited. The segment goes no further.
    #[cold]
    #[inline(never)]
    #[allow(clippy::missing_const_for_fn)]
    fn arrive_open_syn(&mut self, seg: &Seg) {
        if matches!(self.incarnation.state, State::SynReceived) & self.returns_to_listen() {
            self.passive_back_to_listen();
            return;
        }
        // Active (simultaneous-open) SYN-RECEIVED or synchronized states:
        // RFC 5961 sections 4.2 and 7 rate-limited challenge ACK. A crossed
        // SYN,ACK answered with an ACK counts toward the options: the
        // challenge ACK, or an ACK already owed when the limit withholds it.
        self.owe_challenge_ack();
        if self.incarnation.ack_owed {
            if has(seg.flags, ACK) {
                self.crossing_syn_ack_arrived(seg);
            }
            self.owes = true;
        }
    }

    /// Marks `seg` as the first SYN,ACK crossing this end's SYN when it is
    /// one: in SYN-RECEIVED of a simultaneous open with that SYN,ACK still
    /// awaited, SEG.SEQ the peer's ISN and SEG.ACK acknowledging our SYN.
    /// Called where the segment is answered with an ACK, inside the receive
    /// window or not.
    #[cold]
    #[inline(never)]
    const fn crossing_syn_ack_arrived(&mut self, seg: &Seg) {
        if !matches!(self.incarnation.state, State::SynReceived)
            || !matches!(self.incarnation.send_cold.crossing, Crossing::Awaited)
            || seg.seq != wire(self.incarnation.recv.irs)
        {
            return;
        }
        let ack = lift_seq(self.incarnation.send.iss, seg.ack);
        if ack <= self.incarnation.send.iss || ack > self.incarnation.send.max {
            return;
        }
        self.incarnation.send_cold.crossing = Crossing::Arrived;
    }

    /// Whether the row awaits the first SYN,ACK crossing its SYN: only
    /// such a row's segment can be marked `Crossing::Arrived`.
    #[must_use]
    pub(crate) const fn crossing_awaited(&self) -> bool {
        matches!(self.incarnation.state, State::SynReceived)
            & matches!(self.incarnation.send_cold.crossing, Crossing::Awaited)
    }

    /// Apply the first crossed SYN,ACK's ECN options after its arrival
    /// marks the crossing `Arrived`. The peer's initial SYN decides Window
    /// Scale and Timestamps: neither is taken from the crossed SYN,ACK
    /// (Linux `tcp_parse_options` reads Window Scale only from a SYN taken
    /// before the connection is synchronized; rfc/tcp/DEVIATIONS.md).
    #[cold]
    #[inline(never)]
    const fn crossing_syn_ack(&mut self, seg: &Seg) {
        if !matches!(self.incarnation.send_cold.crossing, Crossing::Arrived) {
            return;
        }
        self.incarnation.send_cold.crossing = Crossing::Settled;
        if has(seg.flags, SYN) {
            self.syn_ack_ecn(seg);
        }
        self.refresh_cold_mask();
    }

    /// The ECN setting of a SYN,ACK taken after the peer's initial SYN: one
    /// without ECE set and CWR clear turns ECN off (RFC 3168 section 6.1.1).
    const fn syn_ack_ecn(&mut self, seg: &Seg) {
        if !(has(seg.flags, ECE) & !has(seg.flags, CWR)) {
            self.ecn_off();
        }
    }

    /// The connection goes on without ECN.
    const fn ecn_off(&mut self) {
        self.incarnation.agreed.ecn = Ecn::Off;
        self.incarnation.ecn.ece_owed = false;
    }

    /// Handles a repeated passive SYN at IRS while the SYN,ACK timer runs:
    /// the arrival's reply when it does (`Reply::Advise` when the SYN,ACK
    /// goes again past R1), `None` when the segment is not such a SYN. Octets
    /// on it are dropped, and the peer sends them again (Linux
    /// `tcp_check_req`, "Check for pure retransmitted SYN"). One without both
    /// ECE and CWR turns ECN off, answered or not (RFC 3168 section 6.1.1.1:
    /// "neither Host A nor Host B may set the ECT bit on data packets").
    const fn retry_passive_syn(
        &mut self,
        seg: &Seg,
        lifted_seq: u64,
        paws: bool,
        unsent: bool,
    ) -> Option<Reply> {
        if !paws
            && (seg.flags & (SYN | ACK)) == SYN
            && lifted_seq == self.incarnation.recv.irs
            && matches!(self.incarnation.state, State::SynReceived)
            && self.returns_to_listen()
        {
            if !(has(seg.flags, ECE) & has(seg.flags, CWR)) {
                self.ecn_off();
                self.refresh_cold_mask();
            }
            if !unsent && !self.invalid_ack_paced(0) {
                self.incarnation.send.next = self.incarnation.send.iss;
                self.owes = true;
                if self.idle_on() {
                    // This answer is a resend too: the user timeout does not
                    // end the connection before it goes.
                    self.arm_idle();
                }
                // The SYN,ACK goes again: another transmission of the same
                // segment, so past R1 negative advice is owed before it, as
                // at a retransmission timeout (RFC 9293 section 3.8.3 (b)).
                if self.incarnation.retrans.retransmissions >= crate::conn::R1_RETRANSMISSIONS {
                    self.incarnation.retrans.negative_advice_owed = true;
                    return Some(Reply::Advise);
                }
            }
            return Some(Reply::None);
        }
        None
    }

    /// General RFC 9293 section 3.10.7.4 arrival path with optional incoming
    /// SACK blocks (ingested inside `arrive_ack_with` only after RFC 5961,
    /// RFC 7323 PAWS, acceptability, and ACK range checks succeed) and IP CE
    /// flag (RFC 3168 section 6.1.5: honored only on acceptable, PAWS-valid
    /// non-RST segments).
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_lines)]
    fn arrive_open_general_with(
        &mut self,
        seg: Seg,
        bytes: &[u8],
        sack: &[SackBlock; 4],
        sack_len: u8,
        ce: bool,
    ) -> Reply {
        let seg = &seg;
        if has(seg.flags, RST) {
            self.arrive_reset(seg.seq);
            return Reply::None;
        }
        // SYN-RECEIVED before this end's SYN,ACK has gone (RFC 9293 section
        // 3.10.7.2 sends it in the step that chooses the ISS): no SYN of
        // ours exists yet, so Timestamps are not in force and the ACK is
        // judged against SND.UNA = SND.NXT = 0.
        let unsent = self.syn_ack_unsent();
        let length = segment_length(seg);
        let paws = self.paws_rejects(seg) & !unsent;
        let window = self.receive_window();
        let is_acc = acceptable(self.incarnation.recv.next, window, seg.seq, length);
        let lifted_seq = lift_seq(self.incarnation.recv.next, seg.seq);
        // RFC 9293 §3.10.7.4 first check: "If the RCV.WND is zero, no segments
        // will be acceptable, but special allowance should be made to accept
        // valid ACKs, URGs, and RSTs." Accept non-SYN ACKs at RCV.NXT or
        // RCV.NXT + 1 (covering a peer whose 1-byte ZWP advanced SND.NXT) and
        // URGs at RCV.NXT; text and FIN remain unaccepted at window == 0.
        let zw_allow = (window == 0)
            & !has(seg.flags, SYN)
            & (((lifted_seq == self.incarnation.recv.next)
                & (has(seg.flags, ACK) | has(seg.flags, URG)))
                | ((lifted_seq == self.incarnation.recv.next.saturating_add(1))
                    & has(seg.flags, ACK)));
        if let Some(reply) = self.retry_passive_syn(seg, lifted_seq, paws, unsent) {
            return reply;
        }
        if paws | (!is_acc & !zw_allow) {
            // A SYN on a synchronized connection gets the challenge ACK
            // (RFC 5961 section 4.2), paced as the ACKs of the other
            // unacceptable segments (section 7; Linux `syn_challenge`, whose
            // `tcp_send_challenge_ack` goes through `__tcp_oow_rate_limited`).
            let synchronized = matches!(
                self.incarnation.state,
                State::Established
                    | State::FinWait1
                    | State::FinWait2
                    | State::CloseWait
                    | State::Closing
                    | State::LastAck
            );
            let paced_length = if has(seg.flags, SYN) & synchronized {
                0
            } else {
                length
            };
            if !self.invalid_ack_paced(paced_length) {
                self.incarnation.ack_owed = true;
                self.owes = true;
            }
            if !paws {
                if (seg.flags & (SYN | ACK)) == (SYN | ACK) {
                    self.crossing_syn_ack_arrived(seg);
                }
                self.time_wait_again(seg.flags, seg.seq, seg.text);
            }
            return Reply::None;
        }
        // A SYN below RCV.NXT lies outside the window (RFC 9293 section
        // 3.10.7.4: "trimming off any portions that lie outside the window
        // (including SYN and FIN)"): it does not send a passive open back to
        // LISTEN, and the ACK and the octets after it count. Linux does not
        // open on such a segment (rfc/tcp/DEVIATIONS.md).
        let old_syn = (lifted_seq < self.incarnation.recv.next)
            & matches!(self.incarnation.state, State::SynReceived)
            & self.returns_to_listen();
        if has(seg.flags, SYN) & !old_syn {
            self.arrive_open_syn(seg);
            return Reply::None;
        }
        if !has(seg.flags, ACK) {
            return Reply::None;
        }
        if unsent {
            return self.ack_before_syn_ack(seg.ack);
        }
        let reply = self.arrive_ack_with(seg, sack, sack_len);
        if !matches!(reply, Step::Go) {
            if self.incarnation.ack_owed {
                self.owes = true;
            }
            return match reply {
                Step::Reset(r) => r,
                _ => Reply::None,
            };
        }
        self.heard(self.now);
        if is_acc && matches!(self.incarnation.agreed.stamps, Stamps::On) {
            self.note_timestamp(seg);
        }
        if matches!(self.incarnation.agreed.ecn, Ecn::On) & has(seg.flags, CWR) {
            self.incarnation.ecn.ece_owed = false;
        }
        if ce & is_acc & matches!(self.incarnation.agreed.ecn, Ecn::On) {
            self.incarnation.ecn.ece_owed = true;
            self.refresh_cold_mask();
        }
        // Past the checks above a SYN is that of an old SYN,ACK.
        if has(seg.flags, SYN) {
            self.syn_ack_ecn(seg);
            self.refresh_cold_mask();
        }
        self.arrive_text(seg, bytes);
        // The reply to a segment the zero-window allowance let through, paced
        // as the other unacceptable segments: the ACKs of a peer whose probe
        // was refused lie one past the window, and two full windows would
        // answer each other's for ever.
        if !is_acc
            && !matches!(self.incarnation.state, State::Closed)
            && !self.invalid_ack_paced(length)
        {
            self.incarnation.ack_owed = true;
        }
        if !matches!(self.incarnation.state, State::Closed)
            && (self.incarnation.ack_owed
                | (self.unsent() > 0)
                | !matches!(self.incarnation.send.fin, Fin::None)
                | !matches!(self.incarnation.resend, Resend::No)
                | matches!(
                    self.incarnation.keep_alive_owed,
                    crate::conn::KeepAlive::Owed
                )
                | (self.incarnation.send.next == self.incarnation.send.iss))
        {
            self.owes = true;
        }
        Reply::None
    }

    /// The fifth check in SYN-RECEIVED before this end's SYN,ACK has gone,
    /// as if no SYN of ours existed (SND.UNA = SND.NXT = 0, MAX.SND.WND =
    /// 0): SEG.ACK = 0 is the one acknowledgment not past SND.NXT, and not
    /// above SND.UNA, so it is answered with <SEQ=SEG.ACK><CTL=RST>; any
    /// other is past SND.NXT, answered with an ACK and dropped (RFC 9293
    /// section 3.10.7.4, RFC 5961 section 5.2).
    #[cold]
    #[inline(never)]
    const fn ack_before_syn_ack(&mut self, ack: u32) -> Reply {
        if ack == 0 {
            return Reply::Reset(0);
        }
        self.incarnation.ack_owed = true;
        self.owes = true;
        Reply::None
    }

    /// A retransmission of the peer's FIN in TIME-WAIT, answered with an ACK
    /// as an old segment, restarts the 2 MSL timer (RFC 9293 section
    /// 3.10.7.4, TIME-WAIT STATE: "Acknowledge it, and restart the 2 MSL
    /// timeout"; `TcpProtoSpec.restartsTimeWait`).
    #[cold]
    #[inline(never)]
    const fn time_wait_again(&mut self, flags: u8, sequence: u32, text: usize) {
        let again = matches!(self.incarnation.state, State::TimeWait)
            & has(flags, FIN)
            & !has(flags, SYN)
            & self.incarnation.recv.fin;
        if !again {
            return;
        }
        let fin_at = lift_seq(self.incarnation.recv.next, sequence) + text as u64;
        if fin_at + 1 == self.incarnation.recv.next {
            let now = self.now;
            self.enter_time_wait(now);
        }
    }

    /// The second check, a reset (RFC 5961 sections 3.2 and 7): taken when
    /// SEG.SEQ is exactly RCV.NXT (even at zero window, RFC 9293 §3.4 MUST-66),
    /// answered with a rate-limited challenge ACK when strictly in
    /// `(RCV.NXT, RCV.NXT + RCV.WND)`, and silently dropped otherwise.
    #[cold]
    #[inline(never)]
    const fn arrive_reset(&mut self, sequence: u32) {
        let position = lift_seq(self.incarnation.recv.next, sequence);
        if position == self.incarnation.recv.next {
            self.reset();
        } else if in_window(self.incarnation.recv.next, self.receive_window(), position) {
            self.owe_challenge_ack();
            if self.incarnation.ack_owed {
                self.owes = true;
            }
        }
    }

    /// RFC 7323 section 4.3: TS.Recent takes the segment's `TSval` when the
    /// segment covers Last.ACK.sent and `SEG.TSval >= TS.Recent` (or TS.Recent
    /// has expired past the 24-day idle limit).
    const fn note_timestamp(&mut self, seg: &Seg) {
        if let Some((value, _)) = seg.stamps {
            let position = lift_seq(self.incarnation.recv.next, seg.seq);
            if position <= self.incarnation.last_ack_sent
                && (le32(self.incarnation.ts_recent, value)
                    || sub0(self.now, self.incarnation.recv_cold.ts_recent_at) > TS_IDLE_LIMIT_MS)
            {
                self.incarnation.ts_recent = value;
                self.incarnation.recv_cold.ts_recent_at = self.now;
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

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// The fifth check, the ACK field (section 3.10.7.4, RFC 5961 section
    /// 5.2), with optional SACK blocks ingested only once the ACK passes
    /// RFC 5961 and SYN-RECEIVED validation.
    #[allow(
        clippy::inline_always,
        reason = "inlining into arrive_open_general_with keeps Seg in registers"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive_ack_with(&mut self, seg: &Seg, sack: &[SackBlock; 4], sack_len: u8) -> Step {
        let ack = lift_seq(self.incarnation.send.una, seg.ack);
        // RFC 9293 section 3.10.7.4 fifth check / RFC 5961 section 5.2:
        // SEG.ACK below SND.UNA - MAX.SND.WND or past SND.NXT is answered
        // with an ACK and dropped, before per-state processing (including
        // SYN-RECEIVED). Outside SYN-RECEIVED the ACK also has to cover our
        // SYN (Linux `tcp_ack`, `min(max_window, bytes_acked)`), and that
        // even when a CLOSE in SYN-RECEIVED left the SYN unacknowledged:
        // the peer's end of this connection has had it, so an ACK of less
        // is of another connection. In SYN-RECEIVED such an ACK is answered
        // with a reset below.
        let syn_received = matches!(self.incarnation.state, State::SynReceived);
        let una = self.incarnation.send.una;
        let window_low = sub0(una, self.incarnation.send.max_window);
        let low = if syn_received {
            window_low
        } else {
            max64(window_low, self.incarnation.send.iss + 1)
        };
        if (ack < low) | (ack > self.incarnation.send.max) {
            let has_len = (seg.text > 0) | has(seg.flags, SYN) | has(seg.flags, FIN);
            if has_len || !self.invalid_ack_paced(0) {
                self.incarnation.ack_owed = true;
            }
            return Step::Drop;
        }
        if syn_received & (ack <= self.incarnation.send.una) {
            return Step::Reset(Reply::Reset(seg.ack));
        }
        // The ACK of our SYN, in SYN-RECEIVED or in the state a CLOSE in
        // SYN-RECEIVED left (FIN-WAIT-1, then CLOSING, CLOSE-WAIT or LAST-ACK).
        if (syn_received | (self.incarnation.send.una == self.incarnation.send.iss))
            & (self.incarnation.send.una < ack)
        {
            self.ack_of_syn(seg.seq, self.offered_by(seg), ack);
        }
        self.accept_ack(seg, sack, sack_len, ack)
    }

    /// The rest of the fifth check, for an ACK that passed RFC 5961 section
    /// 5.2 and the SYN-RECEIVED check: MAX.SND.WND, SACK blocks, ECN-Echo,
    /// SND.UNA, the send window, and the states' own steps.
    #[allow(
        clippy::inline_always,
        reason = "inlined into arrive_ack_with, as arrive_ack_with is into its callers"
    )]
    #[inline(always)]
    fn accept_ack(&mut self, seg: &Seg, sack: &[SackBlock; 4], sack_len: u8, ack: u64) -> Step {
        self.recovery_exit = None;
        // MAX.SND.WND: "the largest window that the local sender has ever
        // received from its peer" (RFC 5961 section 5.2), from every ACK
        // processed, newer than the last window update or not.
        let offered = self.offered_by(seg);
        if offered > self.incarnation.send.max_window {
            self.incarnation.send.max_window = offered;
        }
        if matches!(self.incarnation.state, State::TimeWait) {
            self.incarnation.has_rx_ack_window = true;
            self.incarnation.last_rx_ack_window = seg.window;
            return Step::Go;
        }
        let has_sack = (sack_len > 0) & matches!(self.incarnation.agreed.sack, Sack::On);
        let new_sack = if has_sack {
            let inspect_new = (self.incarnation.send.una <= ack)
                & (ack <= self.incarnation.send.max)
                & (!matches!(self.incarnation.congestion.recovery, Recovery::Fast)
                    | (ack > self.incarnation.congestion.recover));
            self.ingest_sack_blocks(sack, sack_len, inspect_new, ack)
        } else {
            false
        };
        let ece_block = matches!(self.incarnation.agreed.ecn, Ecn::On) & has(seg.flags, ECE);
        let ecn = self.incarnation.ecn;
        if ece_block {
            self.handle_ece();
        }
        let una = self.incarnation.send.una;
        if (una < ack) & (ack <= self.incarnation.send.max) {
            self.advance_una_inner(ack, seg.stamps, ece_block);
            if ece_block
                & (self.incarnation.ecn.reduced_until != ecn.reduced_until)
                & self.incarnation.ecn.timer_hold
            {
                // The hold this ECN-Echo starts runs for the current RTO (RFC
                // 6298 section 5.3): the sample of the same ACK may have ended
                // a back-off (section 5). An earlier hold is not cut short.
                self.hold_for_rto(ecn);
                self.set_retransmit(self.incarnation.ecn.hold_end);
            }
        } else if (ack == una)
            & (has_sack | ((seg.text == 0) & !has(seg.flags, FIN)))
            & (self.incarnation.send.max > una)
            & (una > self.incarnation.send.iss)
        {
            // RFC 5681 section 2: a duplicate ACK needs outstanding data;
            // with our SYN unacknowledged (SND.UNA = ISS) only the SYN and
            // our FIN are outstanding, and they are not data. Text or a FIN
            // without SACK blocks says nothing about our data.
            self.duplicate(seg, ece_block, new_sack);
        }
        if has_sack && (una <= ack) && (ack <= self.incarnation.send.max) {
            self.enter_sack_recovery(ece_block, una < ack, new_sack);
        }
        self.incarnation.has_rx_ack_window = true;
        self.incarnation.last_rx_ack_window = seg.window;
        let prev_window = self.incarnation.send.window;
        if (una <= ack) & (ack <= self.incarnation.send.max) {
            let position = lift_seq(self.incarnation.recv.next, seg.seq);
            self.take_window(position, una, ack, offered);
        }
        if self.incarnation.send.window == 0 {
            self.resend_into_closed();
        }
        if (prev_window == 0) | (self.incarnation.send.window == 0) {
            self.zwp_acked();
        }
        if self.idle_on() {
            self.arm_idle();
        }
        self.after_ack()
    }

    /// The retransmission timer expired, and the window closed before the
    /// segment at SND.UNA went again: its first octet goes again, as after an
    /// expiry in a closed window ("For any state if the retransmission timeout
    /// expires on a segment in the retransmission queue, send the segment at
    /// the front of the retransmission queue again", RFC 9293 section 3.10.8).
    const fn resend_into_closed(&mut self) {
        if (self.incarnation.retrans.retransmissions > 0)
            & (self.incarnation.send.next == self.incarnation.send.una)
            & (self.incarnation.send.una < self.incarnation.send.max)
            & (self.unsent() > 0)
        {
            self.incarnation.resend = Resend::First;
        }
    }

    /// The send window `seg` offers. RFC 7323 section 2.2: "The window field in
    /// a segment where the SYN bit is set (i.e., a <SYN> or <SYN,ACK>) MUST NOT
    /// be scaled."
    const fn offered_by(&self, seg: &Seg) -> u64 {
        if has(seg.flags, SYN) {
            seg.window as u64
        } else {
            (seg.window as u64) << self.incarnation.agreed.send_shift
        }
    }

    /// The ACK that acknowledges our SYN (RFC 9293 section 3.10.7.4,
    /// SYN-RECEIVED): in SYN-RECEIVED the row moves to ESTABLISHED, or to
    /// FIN-WAIT-1 when a CLOSE queued a FIN (section 3.10.4). In every state
    /// the window this segment offers is taken, whatever SND.WL1 and SND.WL2
    /// hold: SND.WND <- `offered`, SND.WL1 <- SEG.SEQ, SND.WL2 <- SEG.ACK.
    pub(crate) const fn ack_of_syn(&mut self, seg_seq: u32, offered: u64, ack: u64) {
        if matches!(self.incarnation.state, State::SynReceived) {
            self.incarnation.state = if matches!(self.incarnation.send.fin, Fin::None) {
                State::Established
            } else {
                State::FinWait1
            };
            self.changed = true;
        }
        // A lost SYN,ACK cut ssthresh, but no data has been lost: it goes back
        // to its initial value (RFC 5681 section 3.1), as Linux's
        // `tcp_init_metrics` does. cwnd stays at one segment.
        self.incarnation.congestion.ssthresh = congestion::LARGEST_WINDOW;
        self.incarnation.send.window = offered;
        self.incarnation.send.taken = offered;
        let edge = ack.saturating_add(offered);
        if edge > self.incarnation.send.edge {
            self.incarnation.send.edge = edge;
        }
        if self.incarnation.send.window > self.incarnation.send.max_window {
            self.incarnation.send.max_window = self.incarnation.send.window;
        }
        self.incarnation.send.wl1 = lift_seq(self.incarnation.recv.next, seg_seq);
        self.incarnation.send.wl2 = ack;
        // The cold mask covers a zero send window.
        self.refresh_cold_mask();
    }

    /// The states' own steps after an ACK (section 3.10.7.4, fifth check):
    /// FIN-WAIT-1 to FIN-WAIT-2 once the FIN is acknowledged, CLOSING to
    /// TIME-WAIT, LAST-ACK to CLOSED.
    #[allow(
        clippy::inline_always,
        reason = "tiny established-state check inside arrive_ack_with"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) const fn after_ack(&mut self) -> Step {
        let fin_acked = match self.incarnation.send.fin {
            Fin::Sent(at) => self.incarnation.send.una > at,
            _ => false,
        };
        if !fin_acked {
            return Step::Go;
        }
        match self.incarnation.state {
            State::FinWait1 => {
                self.incarnation.state = State::FinWait2;
                self.arm_fin_wait_2();
                if self.idle_on() {
                    self.arm_idle();
                }
                self.changed = true;
                Step::Go
            }
            State::Closing => {
                let now = self.now;
                self.enter_time_wait(now);
                Step::Go
            }
            State::LastAck => {
                self.reports.close = CloseReport::Normal;
                self.reports.pending = true;
                self.close_row();
                Step::Drop
            }
            _ => Step::Go,
        }
    }

    /// The hold that an ECN-Echo starts ends one RTO after now, or with the
    /// hold of `before`, the ECN state ahead of it, if that ends later (RFC
    /// 3168 section 6.1.2). Returns the time one RTO after now.
    const fn hold_for_rto(&mut self, before: EcnState) -> u64 {
        let at = self.now.saturating_add(self.rto_ms());
        self.incarnation.ecn.hold_end = if before.timer_hold {
            max64(before.hold_end, at)
        } else {
            at
        };
        at
    }

    /// RFC 3168 sections 5 and 6.1.2: handles an incoming ECN-Echo ACK.
    /// Reduces `cwnd` and `ssthresh` at most once per window of data; when
    /// `cwnd <= SMSS`, resets the retransmit timer and holds new data until
    /// it expires (`EceTimerOk`). Does nothing while our SYN is
    /// unacknowledged (SND.UNA = ISS): no packet we sent before then was
    /// ECN-Capable (RFC 3168 section 6.1.1), so ECN-Echo reports nothing
    /// about our data.
    #[cold]
    #[inline(never)]
    const fn handle_ece(&mut self) {
        let data_end = self.incarnation.send.data_end();
        let syn_unacked = self.incarnation.send.una == self.incarnation.send.iss;
        if syn_unacked
            | (self.incarnation.send.una < self.incarnation.ecn.reduced_until)
            | (data_end <= self.incarnation.ecn.reduced_until)
        {
            return;
        }
        self.incarnation.ecn.cwr_owed = true;
        self.incarnation.ecn.reduced_until = data_end;
        let flight = congestion::flight(self.incarnation.send.una, self.incarnation.send.max);
        let prev_cwnd = self.incarnation.congestion.cwnd;
        let prev_ssthresh = self.incarnation.congestion.ssthresh;
        let algo = self.settings.algorithm;
        if self.incarnation.congestion.cwnd <= self.incarnation.congestion.mss {
            // Under an earlier hold a FAR deadline is the saturated one, not
            // a stopped timer: it is kept.
            let before = self.incarnation.ecn;
            self.incarnation.ecn.timer_hold = true;
            let at = self.hold_for_rto(before);
            if ((self.incarnation.timers.retransmit == FAR) & !before.timer_hold)
                | (at > self.incarnation.timers.retransmit)
            {
                self.set_retransmit(at);
            }
            match algo {
                Algorithm::Reno => {
                    let threshold =
                        congestion::loss_threshold(flight, self.incarnation.congestion.mss);
                    self.incarnation.congestion.ssthresh = min64(
                        min64(prev_ssthresh, threshold),
                        self.incarnation.congestion.cwnd,
                    );
                }
                #[cfg(feature = "cubic")]
                Algorithm::Cubic => {
                    let (c, _) = congestion::cubic_on_ece(
                        self.incarnation.congestion,
                        self.incarnation.cc.cubic,
                        flight,
                    );
                    self.incarnation.congestion.ssthresh = min64(prev_ssthresh, c.ssthresh);
                }
            }
            self.incarnation.congestion.round_end = self.incarnation.send.max;
            self.refresh_cold_mask();
            return;
        }
        match algo {
            Algorithm::Reno => {
                let new_cwnd = max64(prev_cwnd / 2, self.incarnation.congestion.mss);
                let threshold = congestion::loss_threshold(flight, self.incarnation.congestion.mss);
                self.incarnation.congestion.cwnd = new_cwnd;
                self.incarnation.congestion.ssthresh =
                    min64(min64(prev_ssthresh, threshold), new_cwnd);
                self.incarnation.congestion.round_end = self.incarnation.send.max;
            }
            #[cfg(feature = "cubic")]
            Algorithm::Cubic => {
                let (mut c, cb) = congestion::cubic_on_ece(
                    self.incarnation.congestion,
                    self.incarnation.cc.cubic,
                    flight,
                );
                c.cwnd = min64(prev_cwnd, c.cwnd);
                c.ssthresh = min64(prev_ssthresh, c.ssthresh);
                self.incarnation.congestion = c;
                self.incarnation.cc.cubic = cb;
            }
        }
        self.refresh_cold_mask();
    }

    /// Cold advancing-ACK housekeeping (urgent clear, SACK prune, TIME-WAIT
    /// reopen clear, R1 clear, Karn RTT, CUBIC growth), outlined off the
    /// default Reno + Timestamps bulk fast path.
    #[cold]
    #[inline(never)]
    fn advance_una_cold(
        &mut self,
        una: u64,
        ack: u64,
        acked: u64,
        stamps: Option<(u32, u32)>,
        ece_block: bool,
    ) {
        self.clear_limited_transmit();
        if self.incarnation.send_cold.urgent_active & (ack >= self.incarnation.send_cold.urgent) {
            self.incarnation.send_cold.urgent_active = false;
        }
        self.sacked.prune_below(ack);
        self.incarnation.send_cold.sack_dups = 0;
        self.reopen.from_tw = false;
        self.incarnation.retrans.r1_advised = false;
        self.incarnation.retrans.retransmissions = 0;
        self.sample_from_ack(stamps, una, ack);
        let was_fast = matches!(self.incarnation.congestion.recovery, Recovery::Fast);
        let prev_recover = self.incarnation.congestion.recover;
        if was_fast {
            self.ep_round_ack(ack);
        }
        if ece_block {
            let congestion = &mut self.incarnation.congestion;
            congestion.duplicate_acks = 0;
            if was_fast {
                if ack > prev_recover {
                    // ECE keeps cwnd from growing to ssthresh (RFC 6582
                    // section 3.2 step 3); RFC 3168 section 6.1.2 bounds it
                    // below by one SMSS, and ssthresh does not rise.
                    congestion.recovery = Recovery::None;
                    let capped = min64(max64(congestion.cwnd, congestion.mss), congestion.ssthresh);
                    congestion.cwnd = capped;
                    congestion.ssthresh = capped;
                    congestion.round_end = self.incarnation.send.max;
                    #[cfg(feature = "cubic")]
                    {
                        self.incarnation.cc.cubic.epoch_active = false;
                    }
                    self.incarnation.resend = Resend::No;
                } else {
                    // A partial ACK still deflates cwnd (RFC 6582 section
                    // 3.2 step 3); ECE only keeps it from growing.
                    let c = congestion::recovery_ack(*congestion, acked, ack);
                    congestion.cwnd = min64(congestion.cwnd, c.cwnd);
                    self.recovery_acked();
                }
            } else {
                congestion.recovery = Recovery::None;
                #[cfg(feature = "cubic")]
                self.note_cubic_limited_ack(acked);
            }
        } else {
            let next = self.incarnation.send.max;
            let algo = self.settings.algorithm;
            match algo {
                Algorithm::Reno => {
                    self.incarnation.congestion =
                        congestion::new_ack(self.incarnation.congestion, acked, una, ack, next);
                }
                #[cfg(feature = "cubic")]
                Algorithm::Cubic => self.advance_una_cubic(ack, acked, next),
            }
            if was_fast {
                self.recovery_acked();
            }
        }
        if was_fast & (ack > prev_recover) {
            self.finish_fast_recovery(ack);
        } else if !was_fast
            & (self.incarnation.send_cold.prev_loss_end != 0)
            & ((ack >= self.incarnation.send_cold.prev_loss_end)
                | (ack >= self.incarnation.send.max))
        {
            self.incarnation.send_cold.prev_loss_end = 0;
        }
        self.refresh_cold_mask();
    }

    /// An echo suppresses growth, but the application-limited part of
    /// the CUBIC stage still begins at this ACK.
    #[cfg(feature = "cubic")]
    const fn note_cubic_limited_ack(&mut self, acked: u64) {
        if matches!(self.settings.algorithm, Algorithm::Cubic) && acked > 0 && self.unsent() == 0 {
            let send = &self.incarnation.send;
            let flight = congestion::flight(send.una, send.max);
            if flight < self.incarnation.congestion.cwnd {
                let cubic = &mut self.incarnation.cc.cubic;
                cubic.limited_since = min64(cubic.limited_since, self.now);
            }
        }
    }

    /// RFC 9438 CUBIC new-ACK congestion window growth, outlined off the
    /// default Reno fast path.
    #[cfg(feature = "cubic")]
    #[cold]
    #[inline(never)]
    const fn advance_una_cubic(&mut self, ack: u64, acked: u64, next: u64) {
        let rtt_ms = match self.incarnation.rtt.smoothed_rtt() {
            Some(r) => r,
            None => self.rto_ms(),
        };
        let flight = congestion::flight(ack, next);
        let app_limited = (self.unsent() == 0) & (flight < self.incarnation.congestion.cwnd);
        let (c, cb) = congestion::cubic_new_ack(
            self.incarnation.congestion,
            self.incarnation.cc.cubic,
            acked,
            ack,
            rtt_ms,
            self.now,
            app_limited,
        );
        self.incarnation.congestion = c;
        self.incarnation.cc.cubic = cb;
    }

    /// An ACK that moves SND.UNA to `ack`: the acknowledged text leaves the
    /// send buffer, an RTT sample, cwnd grows (RFC 5681 or RFC 9438 CUBIC),
    /// `SACKed` ranges are pruned, and the retransmission timer restarts or
    /// stops (RFC 6298 5.2, 5.3).
    #[allow(
        clippy::inline_always,
        reason = "inlining into arrive_ack_with and speculative RX keeps Seg in registers and avoids stack STLF"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn advance_una(&mut self, ack: u64, stamps: Option<(u32, u32)>) {
        self.recovery_exit = None;
        self.advance_una_inner(ack, stamps, false);
    }

    /// SND.UNA moved from `una`, at ISS or ISS + 1, to `ack`: past the SYN,
    /// data's RTT measurement begins; past ISS + 1, the initial window ends
    /// (RFC 5681 section 3.1). `COLD_IW` is set while SND.UNA = ISS + 1.
    const fn left_handshake_edge(&mut self, una: u64, ack: u64) {
        if (una == self.incarnation.send.iss) && (ack > self.incarnation.send.iss) {
            self.incarnation.rtt = Estimator::begin_data(self.incarnation.rtt);
        }
        let initial = ack == self.incarnation.send.iss + 1;
        self.incarnation.cold_mask =
            (self.incarnation.cold_mask & !COLD_IW) | ((initial as u8) << 3);
    }

    /// Inner implementation of `advance_una` with optional ECN ECE growth hold.
    #[allow(
        clippy::inline_always,
        reason = "inlining into arrive_ack_with keeps Seg in registers and avoids stack STLF"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn advance_una_inner(&mut self, ack: u64, stamps: Option<(u32, u32)>, ece_block: bool) {
        let una = self.incarnation.send.una;
        let fin_at = self.incarnation.send.fin_at();
        // The SYN takes the position at ISS, and the FIN the one after the
        // text: neither is in the send buffer.
        let text_start = max64(una, self.incarnation.send.iss + 1);
        let text_end = min64(ack, fin_at);
        let acked = sub0(text_end, text_start);
        if (acked as usize) >= self.send_buffer.len {
            self.send_buffer.clear();
        } else {
            self.send_buffer.consume(acked as usize);
        }
        self.incarnation.send.una = ack;
        self.incarnation.retrans.una_since = self.now;
        if self.incarnation.send.next < ack {
            self.incarnation.send.next = ack;
        }
        if una <= self.incarnation.send.iss + 1 {
            self.left_handshake_edge(una, ack);
        }
        if ((self.incarnation.cold_mask & (COLD_RX | COLD_LIMITED)) != 0) | ece_block {
            self.advance_una_cold(una, ack, acked, stamps, ece_block);
        } else {
            self.sample_from_ack(stamps, una, ack);
            if matches!(self.incarnation.congestion.recovery, Recovery::Fast) {
                self.recovery_ack(acked, ack);
            } else {
                let next = self.incarnation.send.max;
                self.incarnation.congestion =
                    congestion::open_ack(self.incarnation.congestion, acked, una, next);
            }
        }
        // After the sample, which reads the packets this ACK covers.
        if self.flight.acknowledge(ack) {
            self.owes = true;
        }
        if ack >= self.incarnation.send.max {
            self.incarnation.send_cold.largest_flight_segment = 0;
            // Nothing is outstanding: the retransmit timer is off (RFC 6298
            // section 5.2), and no resend is due.
            self.incarnation.resend = Resend::No;
            self.incarnation.retrans.probe_since = FAR;
            // Only the hold of an ECN-Echo is left, until the end the echo set.
            let at = if ((self.incarnation.cold_mask & COLD_RX) == 0)
                || !self.incarnation.ecn.timer_hold
            {
                FAR
            } else {
                self.incarnation.ecn.hold_end
            };
            self.set_retransmit(at);
        } else {
            self.incarnation.retrans.retry_since = self.now;
            self.incarnation.retrans.r1_advised = false;
            self.incarnation.retrans.retransmissions = 0;
            let at = self.now.saturating_add(self.rto_ms());
            // The timer runs for the RTO from this ACK (RFC 6298 section 5.3), but
            // not to a time before the end of an ECN-Echo's hold.
            let due = if ((self.incarnation.cold_mask & COLD_RX) == 0)
                || !self.incarnation.ecn.timer_hold
            {
                at
            } else {
                max64(self.incarnation.ecn.hold_end, at)
            };
            self.set_retransmit(due);
        }
        self.changed = true;
    }

    const fn finish_fast_recovery(&mut self, ack: u64) {
        let max = self.incarnation.send.max;
        self.incarnation.congestion.round_end = max;
        let cold = &mut self.incarnation.send_cold;
        cold.sack_resent = 0;
        cold.sack_dups = 0;
        cold.ep_seg_budget = 0;
        cold.ep_seg_sent = 0;
        cold.prev_loss_start = ack;
        cold.prev_loss_end = if ack < max {
            max64(ack.saturating_add(max64(cold.loss_flight, 1)), max)
        } else {
            0
        };
    }

    /// An ACK of new data in fast recovery, up to `ack`, acknowledging
    /// `acked` octets (RFC 6582 section 3.2 step 3), outlined off the
    /// default Reno fast path.
    #[cold]
    #[inline(never)]
    fn recovery_ack(&mut self, acked: u64, ack: u64) {
        let prev_recover = self.incarnation.congestion.recover;
        self.ep_round_ack(ack);
        self.incarnation.congestion =
            congestion::recovery_ack(self.incarnation.congestion, acked, ack);
        self.recovery_acked();
        if ack > prev_recover {
            self.finish_fast_recovery(ack);
            self.refresh_cold_mask();
        }
    }

    /// Whether the SYN,ACK answering a crossing SYN is still to go.
    #[must_use]
    pub(crate) const fn first_syn_ack_owed(&self) -> bool {
        matches!(self.incarnation.send_cold.first_syn_ack, FirstSynAck::Owed)
    }

    /// Whether a planned retransmission with `flags` may go at `now`: the
    /// first SYN,ACK after a crossing SYN goes whatever R2 says (RFC 9293
    /// section 3.10.7.3; R2 counts transmissions of the same segment,
    /// section 3.8.3 (c)), and R2 closes the row at the next timer expiry.
    /// Any other passes [`check_retrans_r1_r2`](Self::check_retrans_r1_r2).
    pub(crate) const fn retransmission_allowed(&self, flags: u8, now: u64) -> bool {
        if self.first_syn_ack_owed() & has(flags, SYN) {
            return true;
        }
        self.check_retrans_r1_r2(now)
    }

    /// Suppresses a planned retransmission once R2 has been reached: its
    /// time has passed and more timeouts than R1 have occurred (RFC 9293
    /// section 3.8.3 (c), "a threshold R2 greater than R1"). It stays owed:
    /// it goes when R2 is not reached any more.
    #[cold]
    #[inline(never)]
    pub(crate) const fn check_retrans_r1_r2(&self, now: u64) -> bool {
        if self.incarnation.retrans.retransmissions <= crate::conn::R1_RETRANSMISSIONS {
            return true;
        }
        let syn = self.incarnation.send.una == self.incarnation.send.iss;
        let zwp = !syn & (self.incarnation.send.window == 0);
        if zwp & self.resend_answered() {
            return true;
        }
        let since = if zwp {
            self.incarnation.retrans.probe_since
        } else {
            self.incarnation.retrans.retry_since
        };
        // The probe clock at `FAR` means no clock. The retransmission clock
        // is only ever set to a time, so `FAR` there is a stall that began at
        // clock `u64::MAX`.
        if zwp & (since == FAR) {
            return true;
        }
        let elapsed = sub0(now, since);
        let r2 = if syn {
            self.incarnation.retrans.r2_syn_ms
        } else {
            self.settings.r2_ms
        };
        (r2 == FAR) | (elapsed < r2)
    }

    /// After an ACK of new data: a full acknowledgment ended fast recovery,
    /// and nothing is owed again. A partial one, without SACK (RFC 6582
    /// section 3.2 step 3): "retransmit the first unacknowledged segment".
    /// With SACK the scoreboard answers
    /// ([`sack_recovery`](Self::sack_recovery)). The Karn marker stays:
    /// owing the hole again makes nothing ambiguous until it is resent,
    /// which clears the marker (`sent_karn`, RFC 6298 section 3).
    #[cold]
    #[inline(never)]
    fn recovery_acked(&mut self) {
        if !matches!(self.incarnation.congestion.recovery, Recovery::Fast) {
            self.incarnation.resend = Resend::No;
            return;
        }
        if matches!(self.incarnation.congestion.repair, Repair::Sack) {
            self.sack_recovery();
            return;
        }
        self.incarnation.send_cold.ep_partial = PartialAck::Seen;
        // One retransmission per partial ACK, as RFC 6582 section 3.2 step 3
        // says, whatever the RFC 5681 section 4.3 round budget has counted.
        let una = self.incarnation.send.una;
        let rxt = self.incarnation.send_cold.rxt;
        if una >= rxt {
            self.incarnation.resend = Resend::First;
        } else {
            self.incarnation.resend = Resend::No;
        }
    }

    /// Initializes the RFC 5681 §4.3 per-episode segment budget when entering
    /// fast recovery. The largest send in the flight gives a lower bound on
    /// how many segments still cover the outstanding octets.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::manual_checked_ops,
        reason = "Aeneas-friendly non-zero guard before integer division"
    )]
    const fn init_recovery_budget(&mut self, flight: u64, una: u64, next: u64) {
        let mss = self.incarnation.send_cold.largest_flight_segment;
        let fin_len = match self.incarnation.send.fin {
            Fin::Sent(at) if (at >= una) & (at < next) => 1u64,
            _ => 0u64,
        };
        let syn_len = ((una == self.incarnation.send.iss) & (next > una)) as u64;
        let data_flight = sub0(flight, syn_len + fin_len);
        let est_segs = if mss > 0 {
            data_flight.saturating_add(mss - 1) / mss
        } else {
            0
        };
        self.incarnation.send_cold.ep_seg_budget = max64(est_segs / 2, 1);
        self.incarnation.send_cold.ep_seg_sent = 0;
        self.incarnation.send_cold.ep_partial = PartialAck::NotYet;
    }

    /// An ACK of SND.UNA with data outstanding. A duplicate ACK (RFC 5681
    /// section 3.2 / RFC 9438 section 4.6) counts: the third triggers fast
    /// retransmit and fast recovery.
    #[allow(
        clippy::too_many_lines,
        reason = "handles Reno/CUBIC dup-ACK, ECN clamp, RFC 5681 §4.3 successive-loss and budget init"
    )]
    #[cold]
    #[inline(never)]
    fn duplicate(&mut self, seg: &Seg, ece_block: bool, new_sack: bool) {
        let fast = matches!(self.incarnation.congestion.recovery, Recovery::Fast);
        if fast {
            self.ep_round_check(false);
        }
        if (seg.text > 0)
            | has(seg.flags, FIN)
            | !self.incarnation.has_rx_ack_window
            | (self.incarnation.last_rx_ack_window != seg.window)
        {
            // Not a duplicate as RFC 5681 section 2 counts them (it carries
            // data or a FIN, or the window moved), but in SACK loss recovery
            // every ACK is answered from the scoreboard (RFC 6675 section 5,
            // steps B and C).
            if fast & matches!(self.incarnation.congestion.repair, Repair::Sack) {
                self.sack_recovery();
            }
            return;
        }
        let una = self.incarnation.send.una;
        let next = self.incarnation.send.max;
        let flight = congestion::flight(una, next);
        let prev_cwnd = self.incarnation.congestion.cwnd;
        let prev_ssthresh = self.incarnation.congestion.ssthresh;
        let was_fast = matches!(self.incarnation.congestion.recovery, Recovery::Fast);
        #[cfg(feature = "cubic")]
        let reduced = una < self.incarnation.ecn.reduced_until;
        let algo = self.settings.algorithm;
        let loss_flight = if !was_fast & (self.incarnation.congestion.duplicate_acks == 2) {
            sub0(flight, self.incarnation.send_cold.limited_sent)
        } else {
            flight
        };
        let resend = match algo {
            Algorithm::Reno => {
                let (c, r) =
                    congestion::duplicate_ack(self.incarnation.congestion, loss_flight, una, next);
                self.incarnation.congestion = c;
                r
            }
            #[cfg(feature = "cubic")]
            Algorithm::Cubic => {
                let (c, cb, r) = congestion::cubic_duplicate_ack(
                    self.incarnation.congestion,
                    self.incarnation.cc.cubic,
                    loss_flight,
                    una,
                    next,
                );
                self.incarnation.congestion = c;
                self.incarnation.cc.cubic =
                    congestion::cut_once(self.incarnation.cc.cubic, cb, prev_cwnd, reduced);
                r
            }
        };
        if ece_block {
            self.incarnation.congestion.cwnd = min64(self.incarnation.congestion.cwnd, prev_cwnd);
            self.incarnation.congestion.ssthresh =
                min64(self.incarnation.congestion.ssthresh, prev_ssthresh);
        }
        // A third duplicate that does not start fast retransmit keeps
        // limited_sent: it is cleared on entering recovery below.
        if self.incarnation.congestion.duplicate_acks >= 3 {
            self.end_limited_credit();
        } else if !was_fast
            & !ece_block
            & (self.incarnation.congestion.duplicate_acks > 0)
            & ((matches!(self.incarnation.agreed.sack, Sack::Off)) | new_sack)
            & (self.incarnation.send_cold.limited_credit < 2)
            & (self.unsent() > 0)
        {
            self.incarnation.send_cold.limited_credit += 1;
            self.incarnation.cold_mask |= COLD_LIMITED;
        } else if !(matches!(self.incarnation.agreed.sack, Sack::Off) | new_sack) {
            // Under SACK a duplicate ACK without new SACK information neither
            // gives nor keeps Limited Transmit credit (RFC 6675 section 2,
            // RFC 5681 section 3.2 step 1).
            self.incarnation.send_cold.limited_credit = 0;
        }
        if matches!(resend, Resend::First) {
            self.clear_limited_transmit();
            self.incarnation.send_cold.loss_flight = flight;
            self.incarnation.send_cold.sack_resent = 0;
            self.incarnation.send_cold.sack_dups = 0;
            if !was_fast {
                self.init_recovery_budget(flight, una, next);
            }
            if !was_fast {
                self.cap_successive_loss(una, prev_cwnd, prev_ssthresh);
            }
            // RFC 5681 section 3.2 step 4: entering fast recovery, cwnd is
            // ssthresh plus 3*SMSS. Under ECE the lower ssthresh kept above
            // caps cwnd too.
            if ece_block {
                self.incarnation.congestion.cwnd = min64(
                    self.incarnation.congestion.cwnd,
                    self.incarnation
                        .congestion
                        .ssthresh
                        .saturating_add(3 * self.incarnation.congestion.mss),
                );
            }
            self.incarnation.resend = Resend::First;
            self.incarnation.send_cold.rxt = una;
            self.incarnation.karn.active = false;
            if matches!(self.incarnation.agreed.ecn, Ecn::On) {
                self.incarnation.ecn.cwr_owed = true;
                self.incarnation.ecn.reduced_until = self.incarnation.send.max;
            }
            self.refresh_cold_mask();
        }
        if matches!(self.incarnation.congestion.recovery, Recovery::Fast)
            & matches!(self.incarnation.congestion.repair, Repair::Sack)
        {
            self.sack_recovery();
        }
    }

    /// The scaled `window` of an ACK that moved SND.UNA from `una` to
    /// `ack` (or left it, `una == ack`), from a segment at `position`:
    /// taken when the segment is newer than the last update, as
    /// [`record_window`](Self::record_window). Else SND.WND, an offset from
    /// SND.UNA (section 3.10.7.4), stays as it was taken, and `window`
    /// shrinks by the octets acknowledged, so its right edge stays the one
    /// the peer offered with it (section 3.8.6). Then what waits does so
    /// from here ([`start_wait`](Self::start_wait)): the predicted paths
    /// (`Tcp::take_predicted`, `Tcp::take_predicted_state_ack`) end without
    /// `arrive_row_with_mtu`, which starts the wait of every other segment.
    #[inline]
    pub(crate) const fn take_window(&mut self, position: u64, una: u64, ack: u64, window: u64) {
        let before = self.incarnation.send.window;
        self.record_window(position, ack, window);
        if (self.incarnation.send.wl1 != position) | (self.incarnation.send.wl2 != ack) {
            self.incarnation.send.window = sub0(before, ack - una);
            if self.incarnation.send.window == 0 {
                self.zwp_acked();
            }
        }
        if ((before != 0) | (ack != una))
            & (self.incarnation.send.window == 0)
            & (self.incarnation.send.max == self.incarnation.send.una)
        {
            // The first probe waits from here (section 3.8.6.1), not from the
            // override timeout of the window that was open, nor from a retry
            // set while the text now acknowledged was in flight.
            self.incarnation.retrans.una_since = self.now;
            self.incarnation.timers.persist = FAR;
            self.incarnation.timers.settle();
        }
        self.start_wait();
    }

    /// The window of a segment that acknowledges nothing new, unscaled:
    /// [`update_window_scaled`](Self::update_window_scaled).
    pub(crate) const fn update_window(&mut self, position: u64, ack: u64, field: u16) {
        let window = (field as u64) << self.incarnation.agreed.send_shift;
        self.update_window_scaled(position, ack, window);
    }

    /// The scaled `window` of a segment that acknowledges nothing new. What
    /// waits does so from here, for `Tcp::take_predicted`, as in
    /// [`take_window`](Self::take_window).
    #[inline]
    pub(crate) const fn update_window_scaled(&mut self, position: u64, ack: u64, window: u64) {
        self.record_window(position, ack, window);
        self.start_wait();
    }

    /// The send window's update (section 3.10.7.4): when the segment is
    /// newer than the last update. The highest edge offered counts an older
    /// segment too.
    #[inline]
    const fn record_window(&mut self, position: u64, ack: u64, window: u64) {
        let s = &mut self.incarnation.send;
        let d = wire(position).wrapping_sub(wire(s.wl1));
        let newer = if d == 0 {
            le32(wire(s.wl2), wire(ack))
        } else {
            le32(0, d)
        };
        let edge = ack.saturating_add(window);
        if edge > s.edge {
            s.edge = edge;
        }
        if newer {
            if window > s.window && self.flight.has_retry() {
                self.owes = true;
            }
            s.window = window;
            s.taken = window;
            s.wl1 = position;
            s.wl2 = ack;
        }
    }

    /// Records an incoming URG pointer relative to `base` and queues an
    /// asynchronous `Report::Urgent` when urgent data is ahead of consumed
    /// data and either not yet signaled or advanced (RFC 9293 section 3.8.5,
    /// MUST-32, MUST-33; section 3.10.7.4 Sixth Check).
    #[cold]
    #[inline(never)]
    const fn note_urgent(&mut self, seg: &Seg, base: u64) {
        let held = (self.recv_buffer.len as u64) + (self.incarnation.recv.fin as u64);
        self.incarnation.recv_cold.consumed = sub0(self.incarnation.recv.next, held);
        let up = lift_seq(base, seg.seq.wrapping_add(seg.urgent as u32));
        let prev = self.incarnation.recv.urgent;
        if up > self.incarnation.recv.urgent {
            self.incarnation.recv.urgent = up;
        }
        if up > self.incarnation.recv_cold.consumed {
            let notify = (!self.incarnation.recv_cold.urgent_signaled) | (up > prev);
            if notify {
                self.incarnation.recv_cold.urgent_signaled = true;
                self.reports.urgent = true;
                self.reports.urgent_remaining =
                    self.incarnation.recv.urgent - self.incarnation.recv_cold.consumed;
                self.reports.pending = true;
                self.refresh_cold_mask();
            }
        }
    }

    /// The seventh and eighth checks: the text, taken in order at RCV.NXT
    /// into the receive buffer, and the FIN (section 3.10.7.4).
    #[allow(
        clippy::inline_always,
        reason = "inlining into arrive_open keeps Seg in registers and eliminates stack STLF"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive_text(&mut self, seg: &Seg, bytes: &[u8]) {
        let takes_text = matches!(
            self.incarnation.state,
            State::Established | State::FinWait1 | State::FinWait2
        );
        let position = lift_seq(self.incarnation.recv.next, seg.seq);
        let text_pos = position + u64::from(has(seg.flags, SYN));
        if has(seg.flags, URG) & takes_text & !self.incarnation.recv.fin {
            self.note_urgent(seg, self.incarnation.recv.next);
        }
        let whole = if takes_text & (seg.text > 0) {
            self.receive_window() > 0 && self.take_text(seg, bytes, text_pos)
        } else if takes_text {
            if text_pos == self.incarnation.recv.next {
                true
            } else {
                if has(seg.flags, FIN) & (text_pos > self.incarnation.recv.next) {
                    self.incarnation.ack_owed = true;
                }
                false
            }
        } else {
            true
        };
        if has(seg.flags, FIN) & whole {
            if self.incarnation.recv.fin | (self.incarnation.recv.next < self.incarnation.recv.edge)
            {
                self.arrive_fin();
            } else {
                self.incarnation.ack_owed = true;
            }
        } else if has(seg.flags, FIN) & takes_text {
            self.hold_fin(text_pos + seg.text as u64);
        }
        if self.incarnation.recv.next >= LIMIT {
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
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn take_text(&mut self, seg: &Seg, bytes: &[u8], position: u64) -> bool {
        if position > self.incarnation.recv.next {
            self.hold_early(seg.at, seg.text, bytes, position);
            return false;
        }
        let skip = (self.incarnation.recv.next - position) as usize;
        if skip >= seg.text {
            self.incarnation.ack_owed = true;
            return skip == seg.text;
        }
        let window = self.receive_window();
        let offered = seg.text - skip;
        let count = min64(min64(offered as u64, window), self.room()) as usize;
        let from = seg.at + skip;
        let taken = if self.early.len == 0 {
            let n = self.recv_buffer.write(&bytes[from..from + count]);
            self.incarnation.recv.next += n as u64;
            n
        } else {
            let count = min64(count as u64, self.fin_room()) as usize;
            self.write_uncovered(self.incarnation.recv.next, &bytes[from..from + count]);
            self.recv_buffer.extend(count);
            self.incarnation.recv.next += count as u64;
            let fin_here = has(seg.flags, FIN)
                & (count == offered)
                & (self.incarnation.recv.next < self.incarnation.recv.edge);
            if !fin_here {
                self.join_early_held();
            }
            count
        };
        self.changed = true;
        self.text_taken();
        taken == offered
    }

    /// Writes only the octets of `data` at `[start_pos, start_pos + data.len())`
    /// that are not already covered by an existing run in `self.early`
    /// (RFC 9293 section 3.10: preserve the first octet taken at each sequence
    /// number).
    #[cold]
    #[inline(never)]
    fn write_uncovered(&mut self, start_pos: u64, data: &[u8]) {
        let base = self.incarnation.recv.next;
        let end_pos = start_pos + data.len() as u64;
        let mut cur = start_pos;
        let mut i = 0;
        let len = self.early.len;
        while (i < len) & (cur < end_pos) {
            let run = self.early.rows.as_ref()[i];
            if run.end <= cur {
                i += 1;
            } else if run.start >= end_pos {
                break;
            } else {
                if cur < run.start {
                    let off = (cur - base) as usize;
                    let d_from = (cur - start_pos) as usize;
                    let d_to = (run.start - start_pos) as usize;
                    self.recv_buffer.write_at(off, &data[d_from..d_to]);
                }
                if run.end > cur {
                    cur = run.end;
                }
                i += 1;
            }
        }
        if cur < end_pos {
            let off = (cur - base) as usize;
            let d_from = (cur - start_pos) as usize;
            self.recv_buffer.write_at(off, &data[d_from..]);
        }
    }

    /// Records `start` as the most recently reported first-SACK block start
    /// (RFC 2018 section 4), deduplicating any entry already inside `[start, end)`.
    const fn record_sack_recent(&mut self, start: u64, end: u64) {
        let mut next = [0u64; 4];
        next[0] = start;
        let mut out = 1usize;
        let mut i = 0usize;
        let len = self.incarnation.recv_cold.sack_recent_len;
        while (i < len) & (i < 4) & (out < 4) {
            let old = self.incarnation.recv_cold.sack_recent[i];
            if !((start <= old) & (old < end)) {
                next[out] = old;
                out += 1;
            }
            i += 1;
        }
        self.incarnation.recv_cold.sack_recent = next;
        self.incarnation.recv_cold.sack_recent_len = out;
    }

    /// Text that came ahead of RCV.NXT: written at its place in the
    /// buffer's room, as much as the window and room hold, and recorded;
    /// answered at once with an ACK (RFC 5681 section 4.2: "an immediate
    /// duplicate ACK"). The run holding it becomes the first SACK block
    /// (RFC 2018 section 4). With every place of the run table taken, a
    /// segment that would open one more run is not held: it is never
    /// selectively acknowledged and the sender sends it again, and nothing
    /// held is dropped for it (RFC 2018 section 8: reneging is
    /// discouraged), as smoltcp drops a segment its assembler has no room
    /// for (`TooManyHolesError`).
    #[cold]
    #[inline(never)]
    fn hold_early(&mut self, at: usize, text: usize, bytes: &[u8], position: u64) {
        self.incarnation.ack_owed = true;
        let offset = position - self.incarnation.recv.next;
        let window = self.receive_window();
        let room = self.room();
        let limit = min64(min64(window, room), self.fin_room());
        if offset >= limit {
            return;
        }
        let count = min64(text as u64, limit - offset);
        let count_usize = count as usize;
        if self.early.len == 0 {
            if let Some(idx) = self.early.add_at(position, position + count) {
                self.incarnation.recv_cold.early_last = idx;
                let run = self.early.rows.as_ref()[idx];
                self.record_sack_recent(run.start, run.end);
                self.recv_buffer
                    .write_at(offset as usize, &bytes[at..at + count_usize]);
                self.refresh_cold_mask();
            }
        } else if self.early.fits(position, position + count) {
            self.write_uncovered(position, &bytes[at..at + count_usize]);
            if let Some(idx) = self.early.add_at(position, position + count) {
                self.incarnation.recv_cold.early_last = idx;
                let run = self.early.rows.as_ref()[idx];
                self.record_sack_recent(run.start, run.end);
                self.refresh_cold_mask();
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn join_early_held(&mut self) {
        self.incarnation.ack_owed = true;
        let next = self.incarnation.recv.next;
        let end = self.early.reached(next);
        if end > next {
            self.recv_buffer.extend((end - next) as usize);
            self.incarnation.recv.next = end;
            self.refresh_cold_mask();
        }
        // RCV.NXT at a FIN kept ahead of it: the FIN is taken, whether the
        // held text or the text just taken reached it.
        if (end == self.incarnation.recv_cold.early_fin) & (end < self.incarnation.recv.edge) {
            self.arrive_fin();
        }
    }

    /// The octets from RCV.NXT up to a FIN kept ahead of it, or `FAR` when
    /// none is kept: text after the FIN cannot extend the stream (RFC 9293
    /// section 3.10.7.4), so held and joined text stop at it.
    #[inline]
    const fn fin_room(&self) -> u64 {
        if self.incarnation.recv_cold.early_fin >= self.incarnation.recv.next {
            self.incarnation.recv_cold.early_fin - self.incarnation.recv.next
        } else {
            FAR
        }
    }

    /// A FIN at `at`, ahead of RCV.NXT and inside the window: kept at the
    /// first held run that reaches it, so it is taken once that text joins
    /// RCV.NXT (RFC 9293 section 3.10.7.4, SHLD-31: "segments with higher
    /// beginning sequence numbers SHOULD be held for later processing").
    /// Octets past the peer's FIN cannot be stream data (RFC 9293 sections
    /// 3.4 and 3.10.7.4), so that run is cut at the FIN and the held runs
    /// after it are dropped; a run that starts at or after the FIN is
    /// dropped with them, and then no run reaches the FIN and it is not
    /// kept. The earliest retained FIN ends the stream. A FIN at or past the
    /// right window edge is outside the window.
    #[cold]
    #[inline(never)]
    fn hold_fin(&mut self, at: u64) {
        let next = self.incarnation.recv.next;
        let kept = self.incarnation.recv_cold.early_fin;
        if (at <= next) | (at >= self.incarnation.recv.edge) | ((next <= kept) & (kept <= at)) {
            return;
        }
        let mut i = 0;
        while i < self.early.len {
            let run = self.early.rows.as_ref()[i];
            if run.end >= at {
                if run.start < at {
                    self.early.rows.as_mut()[i].end = at;
                    self.incarnation.recv_cold.early_fin = at;
                    self.early.len = i + 1;
                } else {
                    self.incarnation.recv_cold.early_fin = FAR;
                    self.early.len = i;
                    self.refresh_cold_mask();
                }
                return;
            }
            i += 1;
        }
    }

    /// Text was taken in order: an ACK is owed now with no delay set or
    /// for the second segment since the last one, else after the delay
    /// (RFC 9293 section 3.8.6.3).
    #[inline]
    pub(crate) const fn text_taken(&mut self) {
        self.incarnation.recv.unacknowledged =
            self.incarnation.recv.unacknowledged.saturating_add(1);
        if (self.settings.ack_delay_ms == 0) | (self.incarnation.recv.unacknowledged >= 2) {
            self.incarnation.ack_owed = true;
            return;
        }
        self.text_taken_delayed();
    }

    #[cold]
    const fn text_taken_delayed(&mut self) {
        if self.now >= FAR - 1 {
            self.incarnation.ack_owed = true;
            return;
        }
        if self.incarnation.timers.ack == FAR {
            let at = crate::seq::arm(self.now, self.settings.ack_delay_ms);
            self.set_ack(at);
        }
    }

    /// The eighth check, a FIN in order (section 3.10.7.4).
    const fn arrive_fin(&mut self) {
        if self.incarnation.recv.fin {
            if matches!(self.incarnation.state, State::TimeWait) {
                let now = self.now;
                self.enter_time_wait(now);
            }
            self.incarnation.ack_owed = true;
            return;
        }
        self.incarnation.recv.fin = true;
        self.incarnation.recv.next += 1;
        self.early.clear();
        self.refresh_cold_mask();
        self.incarnation.ack_owed = true;
        self.changed = true;
        match self.incarnation.state {
            State::SynReceived | State::Established => {
                self.incarnation.state = State::CloseWait;
                if self.idle_on() {
                    self.arm_idle();
                }
            }
            State::FinWait1 => {
                let acked = match self.incarnation.send.fin {
                    Fin::Sent(at) => self.incarnation.send.una > at,
                    _ => false,
                };
                if acked {
                    let now = self.now;
                    self.enter_time_wait(now);
                } else {
                    self.incarnation.state = State::Closing;
                    if self.idle_on() {
                        self.arm_idle();
                    }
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

#[cfg(test)]
mod clock_tests {
    use crate::assemble::Run;
    use crate::congestion::Repair;
    use crate::conn::{Answered, Conn, R1_RETRANSMISSIONS, Resend};
    use crate::seq::FAR;

    /// A data row past R1 whose stall clock reads `since`, with R2 at 0 ms
    /// and the peer's window `window`.
    fn past_r1(since: u64, window: u64) -> Conn<[u8; 0], [Run; 0]> {
        let mut row = Conn::closed([], [], [], []);
        row.incarnation.send.iss = 0;
        row.incarnation.send.una = 1;
        row.incarnation.send.window = window;
        row.incarnation.retrans.retransmissions = R1_RETRANSMISSIONS + 1;
        row.incarnation.retrans.retry_since = since;
        row.incarnation.retrans.probe_since = since;
        row.incarnation.probe_answered = Answered::No;
        row.incarnation.resend = Resend::First;
        row.settings.r2_ms = 0;
        row
    }

    /// The retransmission stall clock is a time even at `FAR` (a stall that
    /// began at clock `u64::MAX`): R2 of 0 ms is reached at once (RFC 9293
    /// section 3.8.3 (c)).
    #[test]
    fn retry_clock_at_far_is_a_time() {
        let row = past_r1(FAR, 1000);
        assert!(!row.check_retrans_r1_r2(FAR));
    }

    /// The zero-window probe clock at `FAR` means no clock: nothing is
    /// suppressed.
    #[test]
    fn probe_clock_at_far_is_no_clock() {
        let row = past_r1(FAR, 0);
        assert!(row.check_retrans_r1_r2(FAR));
    }
    #[test]
    fn saturated_round_waits_for_ack_coverage() {
        let mut row: Conn<[u8; 0], [Run; 0]> = Conn::closed([], [], [], []);
        row.incarnation.congestion.repair = Repair::Sack;
        row.incarnation.send_cold.ep_seg_sent = 1;
        row.incarnation.send_cold.ep_round_until = FAR;
        row.now = FAR;

        row.ep_round_check(false);
        assert_eq!(row.incarnation.send_cold.ep_seg_sent, 1);

        row.ep_round_check(true);
        assert_eq!(row.incarnation.send_cold.ep_seg_sent, 0);
    }
}

#[cfg(test)]
mod hot_resend_tests {
    use crate::assemble::Run;
    use crate::congestion::Recovery;
    use crate::conn::{COLD_LIMITED, COLD_RX, Conn, Resend, State};
    use crate::seq::CYCLE;

    /// A row with `sent` octets in flight of 4000 queued, whose peer has
    /// closed its window, after the retransmission timeout at `now`.
    fn timed_out_in_closed_window(sent: u64, now: u64) -> (Conn<[u8; 4096], [Run; 8]>, u64) {
        let mut row = Conn::closed_with_flight(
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
        row.incarnation.send.next = base + sent;
        row.incarnation.send.max = base + sent;
        row.incarnation.send.window = 0;
        row.incarnation.agreed.send_mss = 600;
        assert_eq!(row.send_buffer.write(&[7; 4000]), 4000);
        row.flight.record(base, base + sent, base, 0);
        row.set_retransmit(now);
        row.tick(now);
        (row, base)
    }

    /// The retransmission timeout in a closed window with text unsent owes
    /// the first segment again outside fast recovery (output.rs
    /// `retransmit_timeout`). A partial ACK then takes the hot path of
    /// `advance_una_inner` and keeps that resend owed; only an ACK reaching
    /// SND.MAX clears it.
    #[test]
    fn hot_partial_ack_keeps_owed_resend() {
        let mut kept = 0u32;
        let mut cleared = 0u32;
        for sent in (600..=3600).step_by(600) {
            for acked in (1..=sent).step_by(37).chain([sent - 1, sent]) {
                let (mut row, base) = timed_out_in_closed_window(sent, 1000);
                assert_eq!(row.incarnation.resend, Resend::First);
                assert!(!matches!(
                    row.incarnation.congestion.recovery,
                    Recovery::Fast
                ));
                assert_eq!(row.incarnation.cold_mask & (COLD_RX | COLD_LIMITED), 0);
                let max = row.incarnation.send.max;
                row.advance_una(base + acked, None);
                if base + acked < max {
                    assert_eq!(row.incarnation.resend, Resend::First);
                    kept += 1;
                } else {
                    assert_eq!(row.incarnation.resend, Resend::No);
                    cleared += 1;
                }
            }
        }
        std::eprintln!(
            "hot partial ACK kept the owed resend {kept} times, full ACK cleared it {cleared} times"
        );
        assert!(kept > 0);
        assert!(cleared > 0);
    }
}
