//! The spec's transitions (`TcpSpec.stepCore`, `finalize`, `finishEffects`,
//! `decorate`, `enqueue`), one Rust function for each spec function and in
//! the same order of evaluation. A spec function's result `(Tcb, List
//! Effect)` is the engine changed in place plus the effects pushed, in
//! order, onto the step's effect list.

use fictionet_core::Address;
use fictionet_core::Piece;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::pool::{Packet, Packets};
use fictionet_core::rtt::{Tcp as Estimator, TcpSample};

use fictionet_interface_datagrams as datagrams;
use fictionet_interface_streams as streams;
use fictionet_proto_tcp::segment;

use crate::Hold;
use crate::control::{
    ACK_DUE, APPLICATION, CYCLE, HALF, KEEP, LARGEST_WINDOW, OVERRIDE, PROBE, RECEIVE_BASE,
    RETRANSMIT, TIME_WAIT, Tcb, at_or_after, chosen_threshold, congestion_timeout, duplicate_ack,
    effective_mss, holds_sequence, idle_restart, in_window, initial_window, later, lift_seq,
    lift_signed, max64, min64, new_ack, older_timestamp, pick, reached, readable, retry_below,
    sub0, synchronized, wire, writable,
};
use crate::memory::Memory;
use crate::receive::Window;
use crate::send::{Owed, Owing, SendBuffer, Sent, Text};
use crate::types::{
    CallError, Changes, Endpoint, IcmpError, MAX_SACK, Options, Payload, Report, Route, SackBlock,
    Segment, State, Threshold, Timestamps, flags, piece_of,
};
use crate::wire::{Reading, segment_of};
use crate::{
    Call, Command, Datagram, Event, IcmpMessage, IpUp, Reply, TcpConnection, TransportError, Upward,
};
use fictionet_proto_tcp::segment::Decoded;

/// A segment as the event under way made it, before `decorate`
/// (`TcpSpec.Effect.segment`): only what `decorate` keeps. `decorate`
/// writes the acknowledgment and window of a segment with ACK and without
/// RST, the SACK blocks, the ECE, CWR and URG flags and the urgent
/// pointer; an event leaves those out.
pub struct Raw<B> {
    pub seq: u32,
    /// The acknowledgment of a reset with ACK; otherwise `decorate`'s.
    pub ack: u32,
    pub flags: u8,
    /// The window of a segment without ACK, or of a reset; otherwise
    /// `decorate`'s.
    pub window: u16,
    pub mss: Option<u16>,
    pub window_scale: Option<u8>,
    /// A reset's echo of the timestamps it answers.
    pub timestamps: Option<Timestamps>,
    pub payload: Payload<B>,
}

/// One effect toward IP of the event under way (`TcpSpec.Effect`), in
/// the order the event made it. Notices go to the application's queue as
/// they are made: nothing reorders them.
pub enum Effect<B> {
    Segment(Raw<B>),
    NegativeAdvice,
}

/// The most effects toward IP one transition makes, besides released
/// deferred segments.
pub const FX: usize = 25;

/// A decorated segment's header (`TcpSpec.decorate`): everything of the
/// segment but its payload.
#[derive(Clone, Copy)]
pub struct Header {
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    pub urgent: u16,
    pub options: Options,
}

/// `holdAcks`'s three cases for an effect while a batch continues.
const HOLD_KEEP: u8 = 0;
const HOLD_BARE: u8 = 1;
const HOLD_DEFER: u8 = 2;

/// RFC 9293 section 3.8.6.3 (`TcpSpec.AckNeed`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AckNeed {
    None,
    Delayable,
    Immediate,
}

/// `TcpSpec.AckNeed.join`.
pub fn join(a: AckNeed, b: AckNeed) -> AckNeed {
    match a {
        AckNeed::Immediate => AckNeed::Immediate,
        AckNeed::Delayable => match b {
            AckNeed::Immediate => AckNeed::Immediate,
            _ => AckNeed::Delayable,
        },
        AckNeed::None => b,
    }
}

/// What IP knows of an arriving segment, as the connection takes it: its
/// envelope valid (`valid_envelope`), more arrivals held for the
/// connection, and the CE codepoint (`StackBoundary.Arrival`).
#[derive(Clone, Copy)]
pub struct Facts {
    pub envelope: bool,
    pub more: bool,
    pub ce: bool,
}

/// What `finalize` and `enqueue` read of the state before a transition.
#[derive(Clone, Copy)]
pub struct Before {
    pub state: State,
    pub snd_una: u64,
    pub snd_next: u64,
    pub snd_window: u64,
    pub user_deadline: Option<u64>,
    pub probe_at: Option<u64>,
    pub cwnd: u64,
    pub head: Option<Sent>,
    pub timestamps_active: bool,
    pub ts_recent: Option<(u32, u64)>,
    /// The phase was SYN-RECEIVED (`syn_awaited`).
    pub syn_awaited: bool,
}

/// What `finalize` reads of the head of the retransmission queue
/// (`TcpSpec.resent` and the R1 counts).
#[derive(Clone, Copy)]
pub struct HeadCounts {
    /// The event sent the head entry again.
    pub resent: bool,
    /// Retransmissions of the head entry after the event.
    pub count: u64,
    /// Retransmissions of the head entry before the event.
    pub old_count: u64,
}

fn has(flags: u8, bit: u8) -> bool {
    flags & bit != 0
}

/// The text length past which `text_length` stops counting exactly.
pub const LONG: u64 = 1 << 33;

/// The length of a segment's text, for position arithmetic. A text of
/// `LONG` octets or more counts as `LONG` plus its length modulo 2^32: a
/// lifted position is within 2^31 of RCV.NXT and the honored window is
/// below 2^32, so every window test answers for it as for its true
/// length, SEG.SEQ + SEG.LEN keeps its wire value, and no sum with a
/// position overflows.
pub fn text_length<B: AsRef<[u8]>>(p: &Segment<B>) -> u64 {
    payload_length(&p.payload)
}

/// `text_length` of a segment with `payload`.
pub fn payload_length<B: AsRef<[u8]>>(payload: &Payload<B>) -> u64 {
    let n = payload.wide_len();
    if n < LONG as u128 {
        n as u64
    } else {
        LONG + ((n & 0xffff_ffff) as u64)
    }
}

/// RFC 9293 section 3.4 (`TcpSpec.segmentLength`), with the text counted
/// by `text_length`.
pub fn segment_length<B: AsRef<[u8]>>(p: &Segment<B>) -> u64 {
    flags_length(p.flags, payload_length(&p.payload))
}

/// `segment_length` of a segment with `flags` and a text of `text`
/// octets (`text_length`).
fn flags_length(bits: u8, text: u64) -> u64 {
    let syn = if has(bits, flags::SYN) { 1 } else { 0 };
    let fin = if has(bits, flags::FIN) { 1 } else { 0 };
    text + syn + fin
}

/// RFC 9293 section 3.1 (`TcpSpec.message`): a segment as an event makes
/// it (`Raw`). `ack` sets ACK.
pub fn message<B: AsRef<[u8]>>(
    seq: u32,
    ack: Option<u32>,
    controls: u8,
    window: u64,
    payload: Payload<B>,
) -> Raw<B> {
    let mut bits = controls;
    let ack_field = match ack {
        Some(a) => {
            bits |= flags::ACK;
            a
        }
        None => 0,
    };
    Raw {
        seq,
        ack: ack_field,
        flags: bits,
        window: (window & 0xffff) as u16,
        mss: None,
        window_scale: None,
        timestamps: None,
        payload,
    }
}

impl<B> Raw<B> {
    /// The segment with no decoration (no SACK blocks, no urgent pointer),
    /// from `source_port` to `destination_port`.
    pub fn segment(self, source_port: u16, destination_port: u16) -> Segment<B> {
        let mut options = Options::absent();
        options.mss = self.mss;
        options.window_scale = self.window_scale;
        options.timestamps = self.timestamps;
        Segment {
            source_port,
            destination_port,
            seq: self.seq,
            ack: self.ack,
            flags: self.flags,
            window: self.window,
            urgent: 0,
            options,
            payload: self.payload,
        }
    }
}

/// RFC 9293 sections 3.5.2 and 3.10.7.1 (`TcpSpec.resetReply`).
pub fn reset_reply<B: AsRef<[u8]>>(p: &Segment<B>) -> Option<Segment<B>> {
    match reset_raw(p) {
        Some(r) => Some(r.segment(p.destination_port, p.source_port)),
        None => None,
    }
}

/// `reset_reply` as an event makes it.
pub fn reset_raw<B: AsRef<[u8]>>(p: &Segment<B>) -> Option<Raw<B>> {
    if has(p.flags, flags::RST) {
        return None;
    }
    let stamps = match p.options.timestamps {
        Some(ts) => Some(Timestamps {
            value: 0,
            echo: ts.value,
        }),
        None => None,
    };
    let mut reply = if has(p.flags, flags::ACK) {
        message(p.ack, None, flags::RST, 0, Payload::empty())
    } else {
        let ack = wire(p.seq as u64 + segment_length(p));
        message(0, Some(ack), flags::RST, 0, Payload::empty())
    };
    reply.timestamps = stamps;
    Some(reply)
}

/// RFC 9293 section 3.10.7.4 (`TcpSpec.bareAck`).
pub fn bare_ack<B: AsRef<[u8]>>(p: &Segment<B>) -> bool {
    bare(p.flags, &p.payload)
}

/// `bare_ack` of a segment with `flags` and `payload`.
fn bare<B: AsRef<[u8]>>(bits: u8, payload: &Payload<B>) -> bool {
    has(bits, flags::ACK)
        & !has(bits, flags::RST)
        & !has(bits, flags::SYN)
        & !has(bits, flags::FIN)
        & payload.is_empty()
}

/// RFC 9293 section 3.9.2.2: an ICMP or ICMPv6 message as `rfc/tcp`'s
/// `IcmpError` reads it: its version, the family of the message's source
/// (RFC 792; RFC 4443 2.1), and its Type and Code.
pub fn icmp_reading(source: &Address, message: &IcmpMessage) -> IcmpError {
    IcmpError {
        ipv6: !source.is_v4(),
        kind: message.kind,
        code: message.code,
    }
}

/// The largest datagram a receiver permits (RFC 1191 section 3.1, RFC 8200
/// section 5): the IP and TCP headers (40 octets for IPv4, 60 for IPv6)
/// plus the MSS its SYN offered, or, when it offered none, the family's
/// default MSS (536 or 1220, RFC 9293 section 3.7.1): 576 or 1280.
pub const fn receiver_limit(ipv6: bool, mss: Option<u16>) -> u32 {
    match mss {
        Some(mss) => {
            let header: u32 = if ipv6 { 60 } else { 40 };
            header + mss as u32
        }
        None => {
            if ipv6 {
                1280
            } else {
                576
            }
        }
    }
}

/// Whether an owed segment's text has octets.
fn text_of<P: AsRef<[u8]>>(text: &Text<P>) -> bool {
    match text {
        Text::Empty => false,
        Text::Sent { len, .. } => *len > 0,
        Text::Owned(piece) => !piece.is_empty(),
    }
}

/// RFC 9293 section 3.9.2.3 (`TcpSpec.validEnvelope`) of an arrival whose
/// segment has the control bits `bits`, with IP's verdicts on its addresses
/// (`wire::verdicts`): a broadcast or multicast destination, a valid
/// source.
pub const fn valid_envelope(bits: u8, broadcast: bool, source_valid: bool) -> bool {
    let syn = bits & flags::SYN != 0;
    !(syn & broadcast) & !(syn & !source_valid)
}

/// RFC 9293 section 3.2: MSS has meaning only on a SYN (`Segment.mss`).
fn syn_mss<B>(p: &Segment<B>) -> Option<u16> {
    if has(p.flags, flags::SYN) {
        p.options.mss
    } else {
        None
    }
}

/// RFC 7323 section 2.2 (`Segment.windowScale`).
fn syn_scale<B>(p: &Segment<B>) -> Option<u8> {
    if has(p.flags, flags::SYN) {
        p.options.window_scale
    } else {
        None
    }
}

impl<M: Memory> TcpConnection<M> {
    // ---- Effects of the transition under way.

    #[inline(always)]
    pub(crate) fn push_fx(&mut self, fx: Effect<M::Packet>) {
        if self.fx_len < FX {
            self.fx[self.fx_len] = Some(fx);
            self.fx_len += 1;
        }
    }

    #[inline(always)]
    fn emit(&mut self, segment: Raw<M::Packet>) {
        self.push_fx(Effect::Segment(segment));
    }

    /// A notice goes to the application's queue at once: `finishEffects`
    /// queues the notices in the order they were made, and nothing comes
    /// between.
    #[inline(always)]
    fn tell(&mut self, event: Event<M>) {
        self.logged = true;
        self.told = true;
        let _ = self.user.push(event);
    }

    fn report(&mut self, report: Report) {
        self.tell(streams::Event::Stream {
            slot: (),
            notice: streams::Notice::Report(report),
        });
    }

    fn refuse(&mut self, error: CallError) {
        self.tell(streams::Event::Stream {
            slot: (),
            notice: streams::Notice::Refused(error),
        });
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.acknowledgment`): an ACK at
    /// SND.NXT. `decorate` gives it RCV.NXT and the window.
    fn emit_acknowledgment(&mut self) {
        let seq = wire(self.tcb.snd_next);
        self.emit(message(seq, Some(0), 0, 0, Payload::empty()));
    }

    // ---- Lifted positions.

    fn rcv_lift(&self, seq: u32) -> u64 {
        lift_seq(self.tcb.rcv_next, seq)
    }

    /// RFC 9293 section 3.4: the IP option octets of the current route
    /// (`Tcb.ipOptionBytes`).
    pub(crate) fn ip_option_bytes(&self) -> u64 {
        crate::types::route_octets(&self.tcb.source_route) as u64
    }

    // ---- SACK reporting (RFC 2018 section 4).

    /// How many SACK blocks a segment can carry (`TcpSpec.reportBlocks`'s
    /// `count`).
    fn report_budget(&self, with_data: bool) -> u64 {
        let t = &self.tcb;
        let headers = if t.ipv6 { 60 } else { 40 };
        let stamps = if t.timestamps_active { 12 } else { 0 };
        let header_budget = sub0(
            sub0(sub0(t.path_mtu, headers), self.ip_option_bytes()),
            stamps,
        );
        let budget = if with_data {
            min64(header_budget, sub0(t.congestion.mss, 1))
        } else {
            header_budget
        };
        min64(sub0(budget, 4) / 8, if t.timestamps_active { 3 } else { 4 })
    }

    /// The right end of the positions the receive window can hold.
    fn held_limit(&self) -> u64 {
        self.window.next() - self.window.ready() + self.window.size()
    }

    /// How many blocks `reportBlocks` gives: every block it lists is one of
    /// the held runs, so it is as many runs as fit. The window keeps the
    /// count of runs.
    fn report_count(&self, with_data: bool) -> u64 {
        // With no held run the count is zero whatever the budget, so the
        // budget is worked out only when something is held.
        let runs = self.window.runs();
        if !self.tcb.sack_peer | (runs == 0) {
            return 0;
        }
        min64(self.report_budget(with_data), runs)
    }

    /// RFC 2018 sections 4 and 8 (`TcpSpec.reportBlocks`): the triggering
    /// block, then the blocks reported last time, then the rest in order,
    /// each once.
    fn report_blocks(&self, with_data: bool) -> ([(u64, u64); 4], usize) {
        let mut out = [(0u64, 0u64); 4];
        let mut len = 0usize;
        if !self.tcb.sack_peer {
            return (out, 0);
        }
        if self.window.held() == 0 {
            return (out, 0);
        }
        // Every block is a held run and the list holds each once, so the
        // list is full at the budget or at the number of runs, whichever
        // is less: the walk stops there instead of scanning the rest of
        // the window for runs that are not there.
        let count = self.report_count(with_data) as usize;
        let floor = self.window.next();
        let limit = self.held_limit();
        if let Some(position) = self.tcb.sack_trigger {
            if let Some(block) = self.window.run_at(position, floor, limit) {
                len = add_block(&mut out, len, count, block);
            }
        }
        len = add_history(&self.window, &self.tcb, floor, limit, count, &mut out, len);
        let mut at = floor;
        while len < count {
            match self.window.run_from(at, limit) {
                Some(block) => {
                    len = add_block(&mut out, len, count, block);
                    at = block.1;
                }
                None => return (out, len),
            }
        }
        (out, len)
    }

    /// RFC 9293 section 3.7.1 (`TcpSpec.payloadLimit`).
    pub(crate) fn payload_limit(&self) -> u64 {
        let blocks = self.report_count(true);
        let room = if blocks == 0 { 0 } else { 4 + 8 * blocks };
        sub0(self.tcb.congestion.mss, room)
    }

    // ---- Rendering queue entries.

    /// RFC 9293 sections 3.8 and 3.10.7.4 (`TcpSpec.render`). A segment
    /// with ACK gets its acknowledgment, window and urgent pointer from
    /// `decorate`; one without (a SYN in SYN-SENT) keeps the window here.
    /// RFC 9293 section 3.8.5: a SYN sent again after urgent data was
    /// written carries the urgent pointer too (`TcpProtoSpec.SendRules`),
    /// which `decorate` writes for every segment but a reset.
    fn render(&mut self, s: &Sent) -> Raw<M::Packet> {
        let t = &self.tcb;
        let synchronizing = t.state == State::SynSent;
        let ack = if synchronizing { None } else { Some(0) };
        let window = if synchronizing {
            if s.syn {
                min64(65535, t.rcv_window)
            } else {
                t.advertised()
            }
        } else {
            0
        };
        let mut mss = None;
        let mut window_scale = None;
        if s.syn {
            mss = Some(t.local_mss as u16);
            let offer = t.scale_enabled & (synchronizing | t.scaling);
            if offer {
                window_scale = Some(t.offered_scale);
            }
        }
        let mut bits = 0u8;
        if s.syn {
            bits |= flags::SYN;
        }
        if s.fin {
            bits |= flags::FIN;
        }
        if s.psh {
            bits |= flags::PSH;
        }
        let seq = wire(s.start);
        // The text stays in the send buffer; the segment names it.
        let payload = if s.len == 0 {
            Payload::empty()
        } else {
            let start = s.text_start();
            self.pinned = match self.pinned {
                Some(low) => Some(min64(low, start)),
                None => Some(start),
            };
            Payload::Sent { start, len: s.len }
        };
        let mut raw = message(seq, ack, bits, window, payload);
        raw.mss = mss;
        raw.window_scale = window_scale;
        raw
    }

    // ---- Sent segments' text in the send buffer.

    /// Every sent segment's text that names the send buffer, owed to IP,
    /// deferred or among the effects under way, gets its own copy of its
    /// octets, and nothing is pinned. Run before octets a text may name
    /// leave the buffer or its positions move. A segment owed to IP has its
    /// packet already (`queue_segment`), so its octets are written there; a
    /// deferred segment or an effect takes one of the pool, and one the
    /// pool has none for is dropped, as a segment lost on the way.
    pub(crate) fn own_sent(&mut self) {
        let mut i = 0;
        while i < self.ip.len() {
            if let Some(Owed::Segment(owing)) = self.ip.get_mut(i) {
                write_text(&self.send_buffer, &mut owing.text);
            }
            i += 1;
        }
        let room = self.header_room();
        let mut k = 0;
        while k < self.deferred_len {
            let kept = match &mut self.deferred.as_mut()[k] {
                Some(p) => {
                    crate::send::own(&self.send_buffer, &mut self.packets, &mut p.payload, room)
                }
                None => true,
            };
            if !kept {
                let _ = self.deferred.as_mut()[k].take();
            }
            k += 1;
        }
        let mut j = 0;
        while j < self.fx_len {
            let kept = match &mut self.fx[j] {
                Some(Effect::Segment(p)) => {
                    crate::send::own(&self.send_buffer, &mut self.packets, &mut p.payload, room)
                }
                _ => true,
            };
            if !kept {
                let _ = self.fx[j].take();
            }
            j += 1;
        }
        self.pinned = None;
    }

    /// `own_sent` when a payload may name a position below `position`,
    /// before the octets below it leave the buffer.
    fn own_below(&mut self, position: u64) {
        if let Some(low) = self.pinned {
            if low < position {
                self.own_sent();
            }
        }
    }

    /// `own_sent` when anything is pinned, before the buffer's positions
    /// move or it goes back.
    fn own_pinned(&mut self) {
        if self.pinned.is_some() {
            self.own_sent();
        }
    }

    // ---- Whole-connection changes.

    /// RFC 9293 sections 3.5.3, 3.10.5 and 3.10.8 (`TcpSpec.flush`).
    pub(crate) fn flush(&mut self, state: State) {
        let t = &mut self.tcb;
        t.state = state;
        t.source_wait = false;
        t.close_queued = false;
        t.peer_syns = 0;
        t.fin_seq = None;
        t.peer_fin = false;
        t.end_sent = false;
        t.snd_up = None;
        t.rcv_up = None;
        t.held_fin = None;
        t.user_deadline = None;
        t.set_deadline(APPLICATION, None);
        t.set_deadline(RETRANSMIT, None);
        t.set_deadline(TIME_WAIT, None);
        t.set_deadline(PROBE, None);
        t.set_deadline(OVERRIDE, None);
        t.set_deadline(ACK_DUE, None);
        t.set_deadline(KEEP, None);
        t.unacked_bytes = 0;
        t.unacked_segments = 0;
        t.timing = None;
        t.batch_pending = false;
        t.keep_probes = 0;
        t.scaling = false;
        t.send_scale = 0;
        t.receive_scale = 0;
        t.timestamps_active = false;
        t.ts_recent = None;
        t.sack_history_len = 0;
        t.sack_peer = false;
        t.sack_reported = false;
        t.sack_cover = None;
        t.echo_ce = false;
        t.cwr_pending = false;
        t.ecn_active = false;
        t.ecn_blocked_until = None;
        self.unsent = 0;
        self.own_pinned();
        self.send_buffer.reset(0);
        self.sent.clear();
        self.peer.clear();
        // The window restarts at RCV.NXT, which counts a FIN the window's
        // own cursor does not (peer_fin is cleared above).
        let next = self.tcb.rcv_next;
        self.window.reset(next);
        self.retained_syn = None;
        self.holding = Hold::Nothing;
        self.clear_deferred();
    }

    fn clear_deferred(&mut self) {
        let mut i = 0;
        while i < self.deferred.as_ref().len() {
            let _ = self.deferred.as_mut()[i].take();
            i += 1;
        }
        self.deferred_len = 0;
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.returnToListen`). The
    /// connection that went back ended (`TcpProtoSpec.ended`), and the
    /// return route it saved was for its segments (MUST-53): the next one
    /// starts with none. A passive connection has no route of the user's.
    fn return_to_listen(&mut self) {
        let t = &mut self.tcb;
        t.state = State::Listen;
        t.source_route = None;
        t.peer_syns = 0;
        t.held_fin = None;
        t.keep_probes = 0;
        t.fin_seq = None;
        t.rcv_up = None;
        t.user_deadline = None;
        t.set_deadline(KEEP, None);
        t.set_deadline(RETRANSMIT, None);
        t.set_deadline(TIME_WAIT, None);
        t.set_deadline(PROBE, None);
        t.set_deadline(OVERRIDE, None);
        t.set_deadline(ACK_DUE, None);
        t.unacked_bytes = 0;
        t.unacked_segments = 0;
        t.timing = None;
        t.scaling = false;
        t.send_scale = 0;
        t.receive_scale = 0;
        t.timestamps_active = false;
        t.ts_recent = None;
        t.sack_history_len = 0;
        t.sack_peer = false;
        t.sack_reported = false;
        t.sack_cover = None;
        t.echo_ce = false;
        t.cwr_pending = false;
        t.ecn_active = false;
        t.ecn_blocked_until = None;
        self.sent.clear();
        self.peer.clear();
        self.window.clear_held();
        self.retained_syn = None;
        self.holding = Hold::Nothing;
        self.clear_deferred();
    }

    /// RFC 9293 sections 3.6 and 3.10.8 (`TcpSpec.enterTimeWait`). The
    /// other timers stop, the application's timeout included: in TIME-WAIT
    /// only the time-wait timer deletes the connection
    /// (`TcpProtoSpec.CloseOk`).
    fn enter_time_wait(&mut self) {
        let t = &mut self.tcb;
        t.state = State::TimeWait;
        let until = later(t.now, 240000);
        t.set_deadline(TIME_WAIT, Some(until));
        t.set_deadline(RETRANSMIT, None);
        t.set_deadline(APPLICATION, None);
        t.user_deadline = None;
        t.set_deadline(PROBE, None);
        t.set_deadline(OVERRIDE, None);
        t.set_deadline(ACK_DUE, None);
    }

    /// RFC 9293 sections 3.10.1 and 3.10.7.2 (`TcpSpec.startSyn`).
    pub(crate) fn start_syn(&mut self, iss: u64, passive: bool) {
        let now = self.tcb.now;
        syn_state(&mut self.tcb, passive);
        syn_sequence(&mut self.tcb, iss, now);
        if !passive {
            self.window.reset(RECEIVE_BASE);
            self.tcb.peer_syns = 0;
        }
        self.peer.clear();
        self.own_pinned();
        self.send_buffer.rebase(iss + 1);
        let s = Sent {
            start: iss,
            syn: true,
            first_sent_at: now,
            sent_at: now,
            rto: self.tcb.rto(),
            ..Sent::EMPTY
        };
        self.sent.clear();
        let _ = self.sent.push_back(s);
        let segment = self.render(&s);
        self.emit(segment);
    }

    /// RFC 9293 sections 3.2 and 3.7.1, RFC 7323 section 2.3
    /// (`TcpSpec.negotiate`).
    fn negotiate(&mut self, p: &Segment<M::Packet>) {
        let ip_options = self.ip_option_bytes();
        let t = &mut self.tcb;
        let stamps = t.timestamps_enabled & p.options.timestamps.is_some();
        let mss = effective_mss(
            syn_mss(p),
            t.ipv6,
            t.path_mtu,
            ip_options,
            if stamps { 12 } else { 0 },
        );
        let offered = syn_scale(p);
        let scaling = t.scale_enabled & offered.is_some();
        let receive_scale = if scaling {
            if t.offered_scale < 14 {
                t.offered_scale
            } else {
                14
            }
        } else {
            0
        };
        let iw = pick(self.choice.initial_window, 1, initial_window(mss));
        t.scaling = scaling;
        t.receive_scale = receive_scale;
        t.peer_mss = syn_mss(p);
        t.timestamps_active = stamps;
        t.ts_recent = match p.options.timestamps {
            Some(ts) => Some((ts.value, t.now)),
            None => None,
        };
        t.last_peer_timestamp = match p.options.timestamps {
            Some(ts) => Some(ts.value),
            None => None,
        };
        let ece = has(p.flags, flags::ECE);
        let cwr = has(p.flags, flags::CWR);
        let echoed = if has(p.flags, flags::ACK) { !cwr } else { cwr };
        t.ecn_active = t.ecn_enabled & ece & echoed;
        t.sack_peer = t.sack_enabled & p.options.sack_permitted;
        t.send_scale = if scaling {
            let shift = match offered {
                Some(s) => s,
                None => 0,
            };
            if shift < 14 { shift } else { 14 }
        } else {
            0
        };
        t.rcv_window = min64(t.receive_capacity, 65535u64 << receive_scale);
        t.congestion.mss = mss;
        t.congestion.cwnd = iw;
        t.congestion.initial = iw;
    }

    /// The fields a received SYN sets (`receiveSegment`'s LISTEN and
    /// SYN-SENT cases), then it is kept as `retainedSyn`.
    fn take_syn(&mut self, p: &Segment<M::Packet>) {
        self.negotiate(p);
        let t = &mut self.tcb;
        t.rcv_next = RECEIVE_BASE + p.seq as u64 + 1;
        t.snd_window = p.window as u64;
        t.max_window = p.window as u64;
        t.snd_wl1 = RECEIVE_BASE + p.seq as u64;
        let next = t.rcv_next;
        self.window.reset(next);
        // The segment is the event's own: it moves into `retained_syn`
        // once the event is done with it (`below_core`).
        self.retained_syn = None;
        self.holding = Hold::Syn;
    }

    // ---- Receiving text (RFC 9293 section 3.10.7.4, steps six to eight).

    /// The positions `retainText` may keep from `p`: the position of its
    /// first octet, then `[low, high)` (in the honored window and before a
    /// held FIN), and how many new octets fit the reassembly capacity.
    fn text_bounds(&self, p: &Segment<M::Packet>) -> (u64, u64, u64, u64) {
        let t = &self.tcb;
        let syn = if has(p.flags, flags::SYN) { 1 } else { 0 };
        let first = self.rcv_lift(p.seq) + syn;
        let length = text_length(p);
        let mut high = min64(first + length, t.rcv_next + t.honored_window());
        if let Some(fin) = t.held_fin {
            high = min64(high, fin);
        }
        let low = max64(first, t.rcv_next);
        let capacity = sub0(t.receive_capacity, self.window.ready());
        let budget = sub0(capacity, self.window.held());
        (first, low, high, budget)
    }

    /// `retainText` then `drain` when nothing is held and the text reaches
    /// the next position: every octet kept is taken at once. Returns how
    /// many.
    fn append_text(
        &mut self,
        p: &Segment<M::Packet>,
        first: u64,
        low: u64,
        high: u64,
        budget: u64,
    ) -> u64 {
        if low >= high {
            return 0;
        }
        // `high` is at most the end of the text, so the `count` octets lie
        // in the payload from `low - first` on.
        let count = min64(high - low, budget);
        let skip = low - first;
        self.window.append(p.payload.bytes(), skip as usize, count);
        count
    }

    /// `TcpSpec.retainText`, over the bounds `text_bounds` gave.
    fn retain_text(
        &mut self,
        p: &Segment<M::Packet>,
        first: u64,
        low: u64,
        high: u64,
        budget: u64,
    ) {
        if low >= high {
            return;
        }
        if budget == 0 {
            return;
        }
        // `high` is at most the end of the text, so every octet from `low`
        // to `high` is in the payload.
        self.window
            .retain(p.payload.bytes(), first, low, high, budget);
    }

    /// `TcpSpec.receiveText`.
    fn receive_text(&mut self, p: &Segment<M::Packet>) -> AckNeed {
        if !readable(self.tcb.state) | p.payload.is_empty() {
            return AckNeed::None;
        }
        if self.tcb.honored_window() == 0 {
            return AckNeed::Immediate;
        }
        let old_next = self.tcb.rcv_next;
        let had_held = self.window.held() > 0;
        // `first` is the position of the first octet (the spec's `start`).
        let (first, low, high, budget) = self.text_bounds(p);
        let drained = if !had_held & (low == old_next) {
            // Nothing held: what is kept from the next position on is
            // contiguous and below any held FIN, so `drain` takes all of it.
            self.append_text(p, first, low, high, budget)
        } else {
            self.retain_text(p, first, low, high, budget);
            let held = self.window.held();
            let fin_at = match self.tcb.held_fin {
                Some(f) => f,
                None => old_next + held,
            };
            let fuel = min64(held, sub0(fin_at, old_next));
            self.window.drain(fuel)
        };
        let t = &mut self.tcb;
        t.rcv_next = old_next + drained;
        t.rcv_window = sub0(t.rcv_window, drained);
        t.unacked_bytes += drained;
        // RFC 9293 section 3.8.6.3 asks only whether two full-sized segments
        // arrived since the last ACK, so the count stops at 2.
        if (t.local_mss as u128 <= p.payload.wide_len()) & (t.unacked_segments < 2) {
            t.unacked_segments += 1;
        }
        t.sack_trigger = if drained == 0 { Some(first) } else { None };
        let rest = self.window.held() > 0;
        if (first != old_next) | had_held | rest {
            return AckNeed::Immediate;
        }
        let t = &self.tcb;
        if (2 * t.local_mss <= t.unacked_bytes) | (2 <= t.unacked_segments) {
            AckNeed::Immediate
        } else {
            AckNeed::Delayable
        }
    }

    /// `TcpSpec.takeFin` with `settleFin`.
    fn take_fin(&mut self) {
        let t = &mut self.tcb;
        t.peer_fin = true;
        t.held_fin = None;
        t.rcv_next += 1;
        t.rcv_window = sub0(t.rcv_window, 1);
        t.state = match t.state {
            State::Established => State::CloseWait,
            State::FinWaitOne => State::Closing,
            State::FinWaitTwo => State::TimeWait,
            other => other,
        };
        if self.tcb.state == State::TimeWait {
            self.enter_time_wait();
        }
    }

    /// `TcpSpec.receiveFin`.
    #[cold]
    #[inline(never)]
    fn receive_fin(&mut self, p: &Segment<M::Packet>) -> AckNeed {
        let syn = if has(p.flags, flags::SYN) { 1 } else { 0 };
        let fin = has(p.flags, flags::FIN);
        let t = &self.tcb;
        let position = self.rcv_lift(p.seq) + syn + text_length(p);
        let honored = t.honored_window();
        let open = readable(t.state) & !t.peer_fin;
        let fresh = fin & open & in_window(t.rcv_next, honored, position);
        let fin_at = if fresh {
            Some(match t.held_fin {
                Some(held) => min64(position, held),
                None => position,
            })
        } else {
            t.held_fin
        };
        let at_next = match fin_at {
            Some(f) => f == t.rcv_next,
            None => false,
        };
        if open & at_next & (honored > 0) {
            let quiet = (self.window.ready() == 0) & !t.end_sent;
            self.take_fin();
            if quiet {
                self.tcb.end_sent = true;
                self.report(Report::ConnectionClosing);
            }
            return AckNeed::Immediate;
        }
        if fresh {
            self.tcb.held_fin = fin_at;
            return AckNeed::Immediate;
        }
        if fin & (t.state == State::TimeWait) {
            self.enter_time_wait();
            return AckNeed::Immediate;
        }
        if fin & synchronized(t.state) {
            return AckNeed::Immediate;
        }
        AckNeed::None
    }

    /// `TcpSpec.receiveUrgent`.
    #[cold]
    #[inline(never)]
    fn receive_urgent(&mut self, p: &Segment<M::Packet>) {
        if !has(p.flags, flags::URG) {
            return;
        }
        if !readable(self.tcb.state) {
            return;
        }
        let pointer = self.rcv_lift(p.seq) + p.urgent as u64;
        let consumed = self.tcb.rcv_next - self.window.ready();
        let below = match self.tcb.rcv_up {
            Some(old) => old < pointer,
            None => true,
        };
        if below & (consumed < pointer) {
            self.tcb.rcv_up = Some(pointer);
            if self.tcb.report_errors {
                self.report(Report::Urgent(pointer - consumed));
            }
        } else {
            self.tcb.rcv_up = Some(match self.tcb.rcv_up {
                Some(old) => max64(pointer, old),
                None => pointer,
            });
        }
    }

    /// `TcpSpec.receiveData`: urgent pointer, then text, then FIN. Only a
    /// segment with FIN cuts the window at its FIN first. Without URG the
    /// urgent pointer step changes nothing, and with no FIN arriving or
    /// held neither does the FIN step, so those are left out.
    fn receive_data(&mut self, p: &Segment<M::Packet>) -> AckNeed {
        let fin = has(p.flags, flags::FIN);
        if fin {
            self.urgent_then_cut(p);
        } else if has(p.flags, flags::URG) {
            self.receive_urgent(p);
        }
        let text = self.receive_text(p);
        if fin | self.tcb.held_fin.is_some() {
            let ends = self.receive_fin(p);
            join(text, ends)
        } else {
            text
        }
    }

    /// `TcpSpec.receiveData` before the text, for a segment with FIN: the
    /// urgent pointer, then the FIN's cut of the held text when the FIN
    /// is in the window.
    #[cold]
    #[inline(never)]
    fn urgent_then_cut(&mut self, p: &Segment<M::Packet>) {
        let honored = self.tcb.honored_window();
        let held_fin = self.tcb.held_fin;
        let next = self.tcb.rcv_next;
        let syn = if has(p.flags, flags::SYN) { 1 } else { 0 };
        let fin_at = self.rcv_lift(p.seq) + syn + text_length(p);
        self.receive_urgent(p);
        if readable(self.tcb.state) & in_window(next, honored, fin_at) {
            self.tcb.held_fin = Some(match held_fin {
                Some(f) => min64(fin_at, f),
                None => fin_at,
            });
            self.window.drop_from(fin_at);
        }
    }

    /// RFC 9293 section 3.8.6.3 (`TcpSpec.acknowledge`).
    fn acknowledge(&mut self, need: AckNeed) {
        match need {
            AckNeed::None => {}
            AckNeed::Immediate => self.emit_acknowledgment(),
            AckNeed::Delayable => match self.choice.ack_delay {
                Some(d) => {
                    if self.tcb.deadline(ACK_DUE).is_none() {
                        let at = later(self.tcb.now, d);
                        self.tcb.set_deadline(ACK_DUE, Some(at));
                    }
                }
                None => self.emit_acknowledgment(),
            },
        }
    }

    /// RFC 5961 section 7 (`TcpSpec.challenge`).
    fn challenge(&mut self) {
        let t = &mut self.tcb;
        // start + interval <= now, without the sum: total for every word.
        let fresh =
            (t.challenge_start <= t.now) & (t.challenge_interval <= sub0(t.now, t.challenge_start));
        let start = if fresh { t.now } else { t.challenge_start };
        let count = if fresh { 0 } else { t.challenge_count };
        t.challenge_start = start;
        if count < t.challenge_limit {
            t.challenge_count = count + 1;
            self.emit_acknowledgment();
        } else {
            t.challenge_count = count;
        }
    }

    // ---- Timestamps (RFC 7323).

    /// `TcpSpec.missingTimestamp`.
    fn missing_timestamp(&self, p: &Segment<M::Packet>) -> bool {
        self.tcb.timestamps_active & !has(p.flags, flags::RST) & p.options.timestamps.is_none()
    }

    /// `TcpSpec.pawsReject`.
    fn paws_reject(&self, p: &Segment<M::Packet>) -> bool {
        let t = &self.tcb;
        if !(t.timestamps_active & !has(p.flags, flags::RST) & t.recent_valid()) {
            return false;
        }
        match (p.options.timestamps, t.ts_recent) {
            (Some(ts), Some((recent, _))) => older_timestamp(ts.value, recent),
            _ => false,
        }
    }

    /// `TcpSpec.updateRecent`.
    fn update_recent(&mut self, p: &Segment<M::Packet>) {
        let ts = match p.options.timestamps {
            Some(ts) => ts,
            None => return,
        };
        let position = self.rcv_lift(p.seq);
        let t = &mut self.tcb;
        let live = t.timestamps_active & !has(p.flags, flags::RST);
        if !live {
            return;
        }
        let newer = if !t.recent_valid() {
            true
        } else {
            match t.ts_recent {
                Some((recent, _)) => (ts.value == recent) | older_timestamp(recent, ts.value),
                None => false,
            }
        };
        if (position <= t.last_ack_sent) & newer {
            t.ts_recent = Some((ts.value, t.now));
        }
        t.last_peer_timestamp = Some(ts.value);
    }

    // ---- RTT samples (RFC 6298 section 3).

    fn sample_rtt(&mut self, sample: u64) {
        let t = &mut self.tcb;
        let observation = TcpSample {
            sent_at: 0,
            acknowledged_at: sample,
            retransmitted: false,
            timestamp_disambiguated: false,
        };
        Estimator::observe(&t.rtt_config, &mut t.rtt, &observation);
    }

    /// `TcpSpec.takeSample`.
    fn take_sample(&mut self, ack: u64) {
        let timing = match self.tcb.timing {
            Some(m) => Some(m),
            None => match self.sent.sampled(ack) {
                Some(s) => Some(crate::control::Timed {
                    start: s.start,
                    stop: s.end(),
                    sent_at: s.sent_at,
                }),
                None => None,
            },
        };
        if let Some(m) = timing {
            if m.stop <= ack {
                let sample = sub0(self.tcb.now, m.sent_at);
                self.sample_rtt(sample);
                self.tcb.timing = None;
            }
        }
    }

    /// `TcpSpec.takeTimestampSample`.
    fn take_timestamp_sample(&mut self, p: &Segment<M::Packet>, ack: u64) {
        if ack <= self.tcb.snd_una {
            return;
        }
        if !self.tcb.timestamps_active {
            self.take_sample(ack);
            return;
        }
        match p.options.timestamps {
            None => self.take_sample(ack),
            Some(ts) => {
                if self.sent.echoed(ts.echo, self.tcb.now, ack) {
                    let now = self.tcb.timestamp() as u64;
                    let sample = (now + CYCLE - ts.echo as u64) & 0xffff_ffff;
                    self.sample_rtt(sample);
                    self.tcb.timing = None;
                } else {
                    self.take_sample(ack);
                }
            }
        }
    }

    // ---- Acknowledgments (RFC 9293 section 3.10.7.4, step five).

    /// `TcpSpec.offeredWindow`.
    fn offered_window(&self, p: &Segment<M::Packet>) -> u64 {
        let shift = if has(p.flags, flags::SYN) {
            0
        } else if self.tcb.send_scale < 14 {
            self.tcb.send_scale
        } else {
            14
        };
        (p.window as u64) << shift
    }

    /// `TcpSpec.isDuplicateAck`.
    fn is_duplicate_ack(&self, p: &Segment<M::Packet>, ack: u64) -> bool {
        let t = &self.tcb;
        let quiet = p.payload.is_empty() & !has(p.flags, flags::SYN) & !has(p.flags, flags::FIN);
        quiet
            & (t.snd_una < t.snd_next)
            & (ack == t.snd_una)
            & (self.offered_window(p) == t.snd_window)
            & self.sent.any_text()
    }

    /// `TcpSpec.ackedText`.
    fn acked_text(&self, ack: u64) -> u64 {
        let t = &self.tcb;
        let top = match t.fin_seq {
            Some(f) => min64(ack, f),
            None => ack,
        };
        sub0(top, max64(t.snd_una, t.iss + 1))
    }

    /// `TcpSpec.ackAdvance`. `duplicate` is `is_duplicate_ack(p, ack)`,
    /// which the caller has read in this state.
    fn ack_advance(&mut self, p: &Segment<M::Packet>, ack: u64, duplicate: bool) {
        let una = self.tcb.snd_una;
        let next = self.tcb.snd_next;
        let advanced = (una < ack) & (ack <= next);
        // The SACK blocks go on the scoreboard first: nothing below reads
        // it before `take_ack`.
        let fresh = if self.tcb.sack_enabled {
            self.add_sack_blocks(p, una, next)
        } else {
            false
        };
        // RFC 5681 section 3.2 step 1: a sender using SACK sends new data on
        // a duplicate ACK only with new SACK information
        // (`TcpProtoSpec.CwndBoundOk`). A peer that has sent a SACK option
        // on this connection, this segment's included (`note_sack`), uses
        // SACK; so does one that agreed to it. New information is a block
        // within no block the peer sent before (`sack_new`) that covers
        // octets of the flight not yet covered (`fresh`).
        if advanced {
            let c = new_ack(
                self.tcb.congestion,
                &self.choice,
                self.tcb.byte_counting,
                self.acked_text(ack),
                una,
                next,
            );
            self.take_ack(p, una, ack);
            self.tcb.congestion = c;
        } else if duplicate {
            let new_information = self.tcb.sack_new & fresh;
            let allow_limited = new_information | (!self.tcb.sack_reported & !self.tcb.sack_peer);
            self.tcb.congestion = duplicate_ack(
                self.tcb.congestion,
                &self.choice,
                sub0(next, una),
                allow_limited,
            );
        }
    }

    /// RFC 2018 and RFC 5681 section 3.2 step 1, for every arriving
    /// segment: whether its SACK blocks hold new information against every
    /// block the peer sent before (`TcpProtoSpec.newSackInfo`), then those
    /// blocks are added to `sack_cover`. Once the peer uses SACK, limited
    /// transmit is allowed only by the latest segment that arrived, so the
    /// allowance an earlier duplicate ACK granted ends here.
    fn note_sack(&mut self, p: &Segment<M::Packet>) {
        let mut cover = self.tcb.sack_cover;
        let mut new_information = false;
        let mut i = 0usize;
        while (i < p.options.sack_len as usize) & (i < MAX_SACK) {
            let b = p.options.sack[i];
            let length = ((b.right as u64) + CYCLE - (b.left as u64)) & 0xffff_ffff;
            if !sack_within(cover, b.left, length) {
                new_information = true;
            }
            i += 1;
        }
        let mut j = 0usize;
        while (j < p.options.sack_len as usize) & (j < MAX_SACK) {
            let b = p.options.sack[j];
            let length = ((b.right as u64) + CYCLE - (b.left as u64)) & 0xffff_ffff;
            cover = sack_extend(cover, b.left, length);
            j += 1;
        }
        let t = &mut self.tcb;
        t.sack_cover = cover;
        t.sack_new = new_information;
        t.sack_reported |= p.options.sack_len != 0;
        if t.sack_reported {
            t.congestion.limited_allowance = 0;
        }
    }

    /// RFC 2018: the SACK blocks of `p` inside the flight [una, next) go
    /// on the scoreboard, after all of them are read against it. Answers
    /// whether one covers octets not yet covered.
    fn add_sack_blocks(&mut self, p: &Segment<M::Packet>, una: u64, next: u64) -> bool {
        let mut blocks = [(0u64, 0u64); 4];
        let mut count = 0usize;
        let mut fresh = false;
        let mut i = 0usize;
        while i < p.options.sack_len as usize {
            if i < 4 {
                let b = p.options.sack[i];
                let left = lift_seq(una, b.left);
                let right = lift_seq(una, b.right);
                if (una <= left) & (left < right) & (right <= next) {
                    if !self.peer.covers(left, right) {
                        fresh = true;
                    }
                    blocks[count] = (left, right);
                    count += 1;
                }
            }
            i += 1;
        }
        let mut j = 0usize;
        while j < count {
            self.peer.add(blocks[j].0, blocks[j].1);
            j += 1;
        }
        fresh
    }

    /// An acknowledgment that advances SND.UNA from `una` to `ack`: its
    /// timestamp sample, and the queues and urgent pointer it releases.
    fn take_ack(&mut self, p: &Segment<M::Packet>, una: u64, ack: u64) {
        self.take_timestamp_sample(p, ack);
        self.tcb.snd_una = ack;
        self.peer.remove(una, ack);
        self.sent.acknowledge(ack);
        self.own_below(ack);
        self.send_buffer.release(ack);
        self.tcb.snd_up = match self.tcb.snd_up {
            Some(up) => {
                if ack < up {
                    Some(up)
                } else {
                    None
                }
            }
            None => None,
        };
    }

    /// RFC 3168 section 6.1.2 (`TcpSpec.reactEcn`), with `before` the state
    /// before `ackAdvance`.
    fn react_ecn(&mut self, p: &Segment<M::Packet>, before: &AckBefore) {
        if !before.ecn_active | !has(p.flags, flags::ECE) {
            return;
        }
        let mut c = self.tcb.congestion;
        c.cwnd = min64(before.cwnd, c.cwnd);
        let small = c.cwnd <= c.mss;
        if before.snd_una < before.congestion_end {
            self.tcb.congestion = c;
        } else {
            // An ECN-Echo only lowers cwnd and ssthresh
            // (`TcpProtoSpec.CongestionStepOk`): the halved values are
            // taken only where they are lower.
            let threshold = max64(2 * c.mss, sub0(before.snd_next, before.snd_una) / 2);
            let mut reduced = c;
            reduced.cwnd = min64(c.cwnd, max64(c.mss, c.cwnd / 2));
            reduced.ssthresh = min64(c.ssthresh, threshold);
            self.tcb.congestion = reduced;
            self.tcb.congestion_end = before.snd_next;
            self.tcb.cwr_pending = true;
        }
        if small {
            self.ecn_wait(before);
        }
    }

    /// RFC 3168 section 6.1.2: "the sending TCP MUST reset the retransmit
    /// timer on receiving the ECN-Echo packet when the congestion window is
    /// one", and sends a new packet only when that timer expires. Every ECE
    /// ACK at a one-segment window comes here, one in a window already
    /// reduced included.
    fn ecn_wait(&mut self, before: &AckBefore) {
        let at = later(before.now, before.rto);
        self.tcb.ecn_blocked_until = Some(at);
        self.tcb.set_deadline(RETRANSMIT, Some(at));
    }

    /// `TcpSpec.ackWindow`.
    fn ack_window(&mut self, p: &Segment<M::Packet>, ack: u64, before: &AckBefore) {
        let seq = lift_seq(before.rcv_next, p.seq);
        let fresh = if before.snd_wl1 < seq {
            true
        } else {
            (before.snd_wl1 == seq) & (before.snd_wl2 <= ack)
        };
        if (before.snd_una <= ack) & (ack <= before.snd_next) & fresh {
            let offered = self.offered_window(p);
            self.tcb.snd_window = offered;
            self.tcb.max_window = max64(before.max_window, offered);
            self.tcb.snd_wl1 = seq;
            self.tcb.snd_wl2 = ack;
        }
    }

    /// `TcpSpec.ackFin`.
    fn ack_fin(&mut self, ack: u64, before: &AckBefore) {
        let covered = match before.fin_seq {
            Some(f) => f < ack,
            None => false,
        };
        if !covered {
            return;
        }
        match before.state {
            State::FinWaitOne => self.tcb.state = State::FinWaitTwo,
            State::Closing => self.enter_time_wait(),
            State::LastAck => self.flush(State::Closed),
            _ => {}
        }
    }

    fn ack_before(&self) -> AckBefore {
        let t = &self.tcb;
        AckBefore {
            state: t.state,
            snd_una: t.snd_una,
            snd_next: t.snd_next,
            snd_wl1: t.snd_wl1,
            snd_wl2: t.snd_wl2,
            rcv_next: t.rcv_next,
            max_window: t.max_window,
            fin_seq: t.fin_seq,
            ecn_active: t.ecn_active,
            congestion_end: t.congestion_end,
            cwnd: t.congestion.cwnd,
            fast_recovery: t.congestion.fast_recovery,
            limited_allowance: t.congestion.limited_allowance,
            now: t.now,
            rto: t.rto(),
        }
    }

    /// RFC 9293 section 3.10.7.4, step five, and RFC 5681 section 3.2
    /// (`TcpSpec.receiveAck`).
    fn receive_ack(&mut self, p: &Segment<M::Packet>, ack: u64) {
        let before = self.ack_before();
        let duplicate = self.is_duplicate_ack(p, ack);
        self.ack_advance(p, ack, duplicate);
        self.react_ecn(p, &before);
        let advanced = self.tcb.congestion;
        self.ack_window(p, ack, &before);
        self.ack_fin(ack, &before);
        if self.tcb.state == State::Closed {
            self.report(Report::ClosedNormally);
        }
        if duplicate & (advanced.duplicate_acks == 3) & !before.fast_recovery {
            self.retransmit_head();
        }
        let limited = before.limited_allowance < advanced.limited_allowance;
        let more = duplicate & ((3 <= advanced.duplicate_acks) | limited);
        if more | before.fast_recovery {
            let room = sub0(self.tcb.usable_right(), self.tcb.snd_next);
            let count = min64(room, min64(self.unsent, self.payload_limit()));
            self.dispatch(count);
        }
    }

    /// RFC 6298 rule 5.7 and RFC 5681 section 3.1
    /// (`TcpSpec.finishHandshake`).
    /// "if the SYN or SYN/ACK is lost, the initial window ... MUST be one
    /// segment": this side sent its SYN more than once, or the peer's SYN
    /// arrived more than once (`TcpProtoSpec.synLost`).
    fn finish_handshake(&mut self) {
        let lost = self.tcb.syn_retransmitted | (2 <= self.tcb.peer_syns);
        if self.tcb.syn_retransmitted {
            let t = &mut self.tcb;
            let old = core::mem::replace(&mut t.rtt, Estimator::new(&t.rtt_config));
            t.rtt = Estimator::begin_data(old);
            // Rule 5.7 applies once, when data transmission begins.
            t.syn_retransmitted = false;
        }
        if lost {
            let t = &mut self.tcb;
            t.congestion.cwnd = pick(self.choice.one_segment, 1, t.congestion.mss);
        }
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.synAwaited`): the peer's SYN is
    /// processed and ours is not yet acknowledged, which is rfc/tcp's phase
    /// SYN-RECEIVED (`TcpProtoSpec.phase`) also after a CLOSE has moved the
    /// state on to FIN-WAIT-1 or CLOSING.
    pub(crate) fn syn_awaited(&self) -> bool {
        let t = &self.tcb;
        match t.state {
            State::SynReceived => true,
            State::FinWaitOne | State::Closing => t.snd_una == t.iss,
            _ => false,
        }
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.completeAck`). Returns the
    /// spec's R2 refresh flag.
    fn complete_ack(&mut self, p: &Segment<M::Packet>, ack: u64) -> bool {
        let completes = self.syn_awaited() & (self.tcb.snd_una < ack);
        let was_syn_received = self.tcb.state == State::SynReceived;
        let una = self.tcb.snd_una;
        let next = self.tcb.snd_next;
        let max_window = self.tcb.max_window;
        let seq = self.rcv_lift(p.seq);
        // ackStart
        if was_syn_received {
            self.tcb.state = if self.tcb.close_queued {
                State::FinWaitOne
            } else {
                State::Established
            };
        }
        if completes {
            self.finish_handshake();
        }
        if was_syn_received {
            let offered = self.offered_window(p);
            self.tcb.snd_window = offered;
            self.tcb.max_window = max64(max_window, offered);
            self.tcb.snd_wl1 = seq;
            self.tcb.snd_wl2 = ack;
        }
        self.receive_ack(p, ack);
        let t = &self.tcb;
        let beyond = (t.snd_una + t.snd_window < t.snd_next) | (t.snd_window == 0);
        let refresh = (una <= ack) & (ack <= next) & beyond;
        let retained = if completes {
            match self.retained_syn.take() {
                Some(syn) => self.receive_data(&syn),
                None => AckNeed::None,
            }
        } else {
            AckNeed::None
        };
        let current = self.receive_data(p);
        self.acknowledge(join(retained, current));
        refresh
    }

    /// RFC 9293 section 3.10.7.4, step five (`TcpSpec.receiveAccepted`).
    fn receive_accepted(&mut self, p: &Segment<M::Packet>) -> bool {
        if !has(p.flags, flags::ACK) {
            return false;
        }
        let syn_received = self.syn_awaited();
        let t = &self.tcb;
        let action = ack_action(
            t.ack_mitigation,
            syn_received,
            wire(t.snd_una),
            wire(t.snd_next),
            t.max_window,
            p.ack,
        );
        match action {
            AckAction::ReplyAck => {
                self.emit_acknowledgment();
                false
            }
            AckAction::ReplyRst => {
                if let Some(reply) = reset_raw(p) {
                    self.emit(reply);
                }
                false
            }
            AckAction::Process => {
                let ack = lift_seq(self.tcb.snd_una, p.ack);
                self.complete_ack(p, ack)
            }
        }
    }

    /// RFC 9293 section 3.10.7.4, table six (`TcpSpec.acceptable`).
    fn acceptable(&self, p: &Segment<M::Packet>) -> bool {
        let t = &self.tcb;
        let position = self.rcv_lift(p.seq);
        let window = t.honored_window();
        let length = segment_length(p);
        if length == 0 {
            if window == 0 {
                position == t.rcv_next
            } else {
                in_window(t.rcv_next, window, position)
            }
        } else {
            (window > 0)
                & (in_window(t.rcv_next, window, position)
                    | in_window(t.rcv_next, window, position + length - 1))
        }
    }

    /// RFC 9293 sections 3.5.3 and 3.10.7.4 (`TcpSpec.receiveReset`).
    /// The SYN-RECEIVED rule applies in the phase SYN-RECEIVED
    /// (`syn_awaited`), whatever the state (`TcpProtoSpec.SyncedActionOk`).
    fn receive_reset(&mut self) {
        let state = if self.syn_awaited() {
            State::SynReceived
        } else {
            self.tcb.state
        };
        let passive = self.tcb.passive;
        match state {
            State::SynReceived => {
                if passive {
                    self.return_to_listen();
                } else {
                    self.flush(State::Closed);
                    self.report(Report::Aborted);
                }
            }
            // RFC 9293 section 3.6 (MUST-12): the application is told
            // whether the connection closed normally or was aborted; a reset
            // by the peer is an abort in TIME-WAIT too
            // (`TcpProtoSpec.CloseReportOk`).
            State::Closing | State::LastAck | State::TimeWait => {
                self.flush(State::Closed);
                self.report(Report::Aborted);
            }
            _ => {
                self.flush(State::Closed);
                self.report(Report::Aborted);
            }
        }
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.receiveSynchronized`).
    fn receive_synchronized(&mut self, p: &mut Segment<M::Packet>, ce: bool) -> bool {
        if self.missing_timestamp(p) {
            return false;
        }
        if self.paws_reject(p) {
            self.emit_acknowledgment();
            return false;
        }
        let t = &self.tcb;
        let position = self.rcv_lift(p.seq);
        let rst = has(p.flags, flags::RST);
        let syn = has(p.flags, flags::SYN);
        let fin = has(p.flags, flags::FIN);
        if rst {
            if position == t.rcv_next {
                self.receive_reset();
            } else if in_window(t.rcv_next, t.rcv_window, position) {
                self.challenge();
            }
            return false;
        }
        let passive_syn_received = self.syn_awaited() & t.passive;
        if syn & !passive_syn_received {
            self.crossing_syn_ack(p);
            self.challenge();
            return false;
        }
        if (t.state == State::TimeWait) & fin & (position + segment_length(p) == t.rcv_next) {
            // RFC 7323 section 5.3 R3 records TS.Recent only from a
            // segment in the window (`TcpProtoSpec.pawsRecords`).
            if self.acceptable(p) {
                self.update_recent(p);
            }
            self.enter_time_wait();
            self.emit_acknowledgment();
            return false;
        }
        let acceptable = self.acceptable(p);
        // RFC 9293 section 3.10.7.4: with RCV.WND = 0, a segment without
        // SYN that begins at RCV.NXT has its ACK and URG processed.
        let allowance = (t.rcv_window == 0)
            & (position == t.rcv_next)
            & !syn
            & (has(p.flags, flags::ACK) | has(p.flags, flags::URG));
        if !acceptable & !allowance {
            self.emit_acknowledgment();
            return false;
        }
        if syn & in_window(t.rcv_next, t.honored_window(), position) {
            self.return_to_listen();
            return false;
        }
        let ecn = t.ecn_active & !syn;
        let echo = t.echo_ce;
        // R3 needs the segment in the window (`TcpProtoSpec.pawsRecords`):
        // one the RCV.WND = 0 allowance lets through records nothing.
        if acceptable {
            self.update_recent(p);
        }
        if ecn {
            let marked = ce & !p.payload.is_empty() & acceptable;
            self.tcb.echo_ce = marked | (echo & !has(p.flags, flags::CWR));
        }
        if syn {
            // trimSyn: the SYN before the window is trimmed off, in place:
            // the segment is the event's own, and nothing reads it after.
            p.flags &= !flags::SYN;
            p.urgent = sub0(p.urgent as u64, 1) as u16;
            p.seq = wire(position + 1);
            self.receive_accepted(p)
        } else {
            self.receive_accepted(p)
        }
    }

    /// RFC 7323 sections 2.2 and 3.2 with crossing SYNs (`TcpProtoSpec.AgreedOk`,
    /// `crossingSynAck`): in a simultaneous open, the peer's <SYN,ACK>
    /// that repeats its ISN and acknowledges our SYN, before our SYN is
    /// otherwise acknowledged, is one of its handshake SYNs even though it
    /// is answered with an ACK. Window scaling is on once both sides offered
    /// it in some handshake SYN, and timestamps once both sent TSopt, so an
    /// option the peer's first SYN left out and this one carries turns it on
    /// (our initial SYN offered both whenever they are enabled here). PAWS
    /// and the missing-TSopt check ran before this.
    fn crossing_syn_ack(&mut self, p: &Segment<M::Packet>) {
        let crossing = self.syn_awaited() & !self.tcb.passive & has(p.flags, flags::ACK);
        if !crossing {
            return;
        }
        let repeats = match &self.retained_syn {
            Some(syn) => syn.seq == p.seq,
            None => false,
        };
        if !repeats | (p.ack != wire(self.tcb.iss + 1)) {
            return;
        }
        let t = &mut self.tcb;
        if !t.scaling & t.scale_enabled {
            if let Some(shift) = p.options.window_scale {
                t.scaling = true;
                t.send_scale = if shift < 14 { shift } else { 14 };
                t.receive_scale = if t.offered_scale < 14 {
                    t.offered_scale
                } else {
                    14
                };
            }
        }
        if !t.timestamps_active & t.timestamps_enabled {
            if let Some(ts) = p.options.timestamps {
                t.timestamps_active = true;
                t.ts_recent = Some((ts.value, t.now));
                t.last_peer_timestamp = Some(ts.value);
                let mtu = t.path_mtu;
                self.update_path(mtu);
            }
        }
    }

    /// RFC 9293 section 3.10.5 (`TcpSpec.abort`).
    fn abort(&mut self) {
        match self.tcb.state {
            State::Closed => self.refuse(CallError::ConnectionDoesNotExist),
            State::Listen | State::SynSent => {
                self.flush(State::Closed);
                self.report(Report::Aborted);
            }
            State::Closing | State::LastAck | State::TimeWait => {
                self.flush(State::Closed);
                self.report(Report::ClosedNormally);
            }
            _ => {
                let rst = message(
                    wire(self.tcb.snd_next),
                    None,
                    flags::RST,
                    0,
                    Payload::empty(),
                );
                self.flush(State::Closed);
                self.emit(rst);
                self.report(Report::Aborted);
            }
        }
    }

    /// A spent connection (`spent`) has used up the words that hold its
    /// state, so this implementation's resource management reclaims it:
    /// rfc/tcp's `Entry.reclaimed`, an abort cause `AbortCloseOk` accepts.
    /// RFC 9293 section 5: "system resource management concerns allow
    /// connection resources to be reclaimed"; RFC 6429 section 1: resource
    /// management "may request that connections be aborted ... The TCP
    /// implementation needs to, of course, comply by aborting such
    /// connections". It is carried out as an ABORT (`AbortCallOk`): RFC
    /// 9293 section 3.10.5, ABORT, in SYN-RECEIVED,
    /// ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT:
    ///
    /// > Send a reset segment:
    /// >
    /// > <SEQ=SND.NXT><CTL=RST>
    /// >
    /// > All queued SENDs and RECEIVEs should be given "connection reset"
    /// > notification; all segments queued for transmission (except for the
    /// > RST formed above) or retransmission should be flushed.  Delete the
    /// > TCB, enter CLOSED state, and return.
    ///
    /// In LISTEN, SYN-SENT, CLOSING, LAST-ACK and TIME-WAIT ABORT deletes
    /// the TCB with no reset (rfc/tcp's `abortMayRst`). The application is
    /// told of the reset and gets its buffers back (`finish_event`). A
    /// closed connection has no connection to reset or report; its words
    /// alone are spent. Then `renew` starts a fresh TCB.
    fn abort_spent(&mut self) {
        let state = self.tcb.state;
        let reset = match state {
            State::SynReceived
            | State::Established
            | State::FinWaitOne
            | State::FinWaitTwo
            | State::CloseWait => true,
            _ => false,
        };
        // The flush keeps SND.NXT.
        self.flush(State::Closed);
        if reset {
            let rst = message(
                wire(self.tcb.snd_next),
                None,
                flags::RST,
                0,
                Payload::empty(),
            );
            self.emit(rst);
        }
        if state != State::Closed {
            self.report(Report::Aborted);
        }
    }

    /// After `abort_spent`'s reset and notices are queued (with the
    /// connection's own address, route and settings): a fresh closed TCB
    /// with the clock kept (`fresh_tcb`), so no word passes its limit, and
    /// the connection takes every input as a closed connection does.
    fn renew(&mut self) {
        self.tcb = crate::fresh_tcb(&self.tcb);
        self.window.reset(RECEIVE_BASE);
        self.previous_time_wait = None;
    }

    /// RFC 9293 sections 3.10.7.1 to 3.10.7.4 (`TcpSpec.receiveSegment`).
    /// The ISS is drawn only where it is used: a SYN in LISTEN, or a SYN
    /// that may reopen a connection in TIME-WAIT.
    ///
    /// A SYN in TIME-WAIT that does not reopen it: RFC 9293 section
    /// 3.10.7.4, "When the improved algorithm is implemented, the logic
    /// above is not applicable for incoming SYN segments with Timestamp
    /// Options, received on a connection in the TIME-WAIT state", so one
    /// with a Timestamps option follows RFC 6191 section 2, "Otherwise,
    /// silently drop the incoming SYN segment"; one without goes through
    /// the synchronized-state checks like any other segment (a challenge
    /// ACK, RFC 5961 section 4.2; `TcpProtoSpec.ActionOk`).
    fn receive_segment(&mut self, p: &mut Segment<M::Packet>, ce: bool) -> bool {
        if self.time_wait_syn(p) {
            return self.receive_time_wait_syn(p, ce);
        }
        self.receive_in_state(p, ce)
    }

    /// `receive_segment` for a SYN in TIME-WAIT (`time_wait_syn`).
    fn receive_time_wait_syn(&mut self, p: &mut Segment<M::Packet>, ce: bool) -> bool {
        let iss = self.draw_iss();
        if self.can_reopen(p, iss) {
            self.flush(State::Listen);
            self.take_syn(p);
            self.start_syn(iss, true);
            return false;
        }
        if p.options.timestamps.is_some() {
            return false;
        }
        self.receive_synchronized(p, ce)
    }

    /// `receive_segment` by state, TIME-WAIT reuse aside.
    fn receive_in_state(&mut self, p: &mut Segment<M::Packet>, ce: bool) -> bool {
        match self.tcb.state {
            State::Closed => {
                if let Some(reply) = reset_raw(p) {
                    self.emit(reply);
                }
                false
            }
            State::Listen => {
                if has(p.flags, flags::RST) {
                    return false;
                }
                if has(p.flags, flags::ACK) {
                    if let Some(reply) = reset_raw(p) {
                        self.emit(reply);
                    }
                    return false;
                }
                if has(p.flags, flags::SYN) {
                    let iss = self.draw_iss();
                    self.take_syn(p);
                    self.start_syn(iss, true);
                }
                false
            }
            State::SynSent => self.receive_syn_sent(p),
            _ => self.receive_synchronized(p, ce),
        }
    }

    /// A segment with SYN and neither RST nor ACK, in TIME-WAIT: one that
    /// may reopen the connection (RFC 9293 section 3.6, MAY-2).
    fn time_wait_syn(&self, p: &Segment<M::Packet>) -> bool {
        let f = p.flags;
        if self.tcb.state != State::TimeWait {
            return false;
        }
        has(f, flags::SYN) & !has(f, flags::RST) & !has(f, flags::ACK)
    }

    /// RFC 9293 section 3.6 (MAY-2) and RFC 6191 section 2
    /// (`TcpSpec.canReopen`): a SYN in TIME-WAIT reopens the connection when
    /// it is new from the peer (a later timestamp, or with timestamps off a
    /// sequence number past the old connection's) and the new ISS is larger
    /// than the largest sequence number the old connection used, SND.NXT -
    /// 1, in the modular order (MAY-2 condition (1),
    /// `TcpProtoSpec.ReopenIsnOk`): half a cycle away is not larger.
    fn can_reopen(&self, p: &Segment<M::Packet>, iss: u64) -> bool {
        let t = &self.tcb;
        if !self.peer_is_new(p) {
            return false;
        }
        lt32(wire(t.snd_next - 1), wire(iss))
    }

    /// `canReopen`'s `peerNew`: the SYN is new from the peer.
    fn peer_is_new(&self, p: &Segment<M::Packet>) -> bool {
        let t = &self.tcb;
        let newer_seq = t.rcv_next - 1 < lift_seq(t.rcv_next, p.seq);
        let new_ts = t.timestamps_enabled & p.options.timestamps.is_some();
        if t.timestamps_active & new_ts {
            return match (t.last_peer_timestamp, p.options.timestamps) {
                (Some(old), Some(ts)) => {
                    older_timestamp(old, ts.value) | ((old == ts.value) & newer_seq)
                }
                _ => false,
            };
        }
        if !t.timestamps_active & new_ts {
            return true;
        }
        newer_seq
    }

    /// RFC 9293 section 3.6 (`TcpSpec.enqueue`): a reused connection that
    /// goes back from SYN-RECEIVED to LISTEN was an old duplicate SYN, so
    /// the TIME-WAIT connection it replaced comes back as if the SYN had not
    /// arrived (`TcpProtoSpec.ReopenOk` (2)): its time-wait timer still runs
    /// from its last start (MUST-13). Outside the phase SYN-RECEIVED
    /// (`syn_awaited`) nothing is kept.
    /// In TIME-WAIT nothing was queued to send and nothing was outstanding.
    fn keep_time_wait(&mut self, before: &Before) {
        if before.syn_awaited & (self.tcb.state == State::Listen) {
            if let Some(old) = self.previous_time_wait {
                let now = self.tcb.now;
                self.tcb = old.tcb;
                self.tcb.now = now;
                self.unsent = 0;
                self.sent.clear();
                self.peer.clear();
                self.own_pinned();
                self.send_buffer.reset(old.tcb.snd_next);
                self.window.resume(old.start, old.ready);
                self.retained_syn = None;
                self.holding = Hold::Nothing;
                self.clear_deferred();
            }
        }
        if !self.syn_awaited() {
            self.previous_time_wait = None;
        }
    }

    /// `receiveSegment` in SYN-SENT.
    fn receive_syn_sent(&mut self, p: &Segment<M::Packet>) -> bool {
        let t = &self.tcb;
        let has_ack = has(p.flags, flags::ACK);
        let ack = lift_seq(t.snd_una, p.ack);
        if has_ack & ((ack <= t.iss) | (t.snd_next < ack)) {
            if let Some(reply) = reset_raw(p) {
                self.emit(reply);
            }
            return false;
        }
        if has(p.flags, flags::RST) {
            // RFC 9293 sections 3.5.3 and 3.10.7.3, RFC 5961 section 3.2: a
            // reset whose ACK acknowledges the SYN; RCV.NXT is not yet known.
            if has_ack {
                self.flush(State::Closed);
                self.report(Report::Aborted);
            }
            return false;
        }
        if !has(p.flags, flags::SYN) {
            return false;
        }
        if has_ack & !(t.snd_una < ack) {
            return false;
        }
        self.take_syn(p);
        if !has_ack {
            self.tcb.state = State::SynReceived;
            self.tcb.passive = false;
            self.retransmit_head();
            return false;
        }
        // The handshake completes here, so the SYN is not retained.
        self.holding = Hold::Nothing;
        self.take_timestamp_sample(p, ack);
        self.tcb.state = if self.tcb.close_queued {
            State::FinWaitOne
        } else {
            State::Established
        };
        self.tcb.snd_una = ack;
        self.tcb.snd_wl2 = ack;
        self.sent.acknowledge(ack);
        self.finish_handshake();
        let _ = self.receive_data(p);
        self.emit_acknowledgment();
        false
    }

    // ---- Sending (RFC 9293 sections 3.8.6.2.1 and 3.10.4).

    /// RFC 9293 sections 3.7.4 and 3.8.6.2.1 (`TcpSpec.mayDispatch`).
    pub(crate) fn may_dispatch(&self, count: u64) -> bool {
        let t = &self.tcb;
        let limit = self.payload_limit();
        if (count == 0) | (count > self.unsent) | (count > limit) {
            return false;
        }
        if !self.sent_spare() {
            return false;
        }
        if let Some(d) = t.ecn_blocked_until {
            if d > t.now {
                return false;
            }
        }
        if self.tick_holds(count) {
            return false;
        }
        let right = t.usable_right();
        if t.snd_next + count > right {
            return false;
        }
        let full = (limit <= self.unsent) & (t.snd_next + limit <= right);
        if full & (count != limit) {
            return false;
        }
        if count == limit {
            return true;
        }
        let nagle_ok = !t.nagle | (t.snd_next == t.snd_una);
        let all = count == self.unsent;
        let (num, den) = t.send_fraction;
        let fraction = (count as u128) * (den as u128) >= (num as u128) * (t.max_window as u128);
        if nagle_ok & (all | fraction) {
            return true;
        }
        match t.deadline(OVERRIDE) {
            Some(at) => reached(at, t.now),
            None => false,
        }
    }

    /// RFC 7323 section 5.4: `count` more octets at the timestamp clock's
    /// current tick would take the sequence space one tick covers past the
    /// window cap, so they wait for the next tick.
    pub(crate) fn tick_holds(&self, count: u64) -> bool {
        let t = &self.tcb;
        if !(t.timestamps_active & (t.timestamp() == t.ts_last_sent)) {
            return false;
        }
        let cap = max64(1, t.window_cap());
        (t.snd_next + count) as i128 - t.ts_clock_start > cap as i128
    }

    /// Whether the retransmission queue has a place for one more entry
    /// (`t.outstanding.length < t.sentCapacity`).
    pub(crate) fn sent_spare(&self) -> bool {
        self.sent.len() < self.sent.capacity()
    }

    /// RFC 9293 section 3.10.4 (`TcpSpec.finReady`).
    pub(crate) fn fin_ready(&self) -> bool {
        let t = &self.tcb;
        self.fin_queued() & (t.snd_next < t.snd_una + t.snd_window)
    }

    /// `fin_ready` but for the send window: the FIN is all that is left to
    /// send.
    fn fin_queued(&self) -> bool {
        let t = &self.tcb;
        // With no close queued nothing else is read.
        if !t.close_queued {
            return false;
        }
        let state_ok = match t.state {
            State::Established
            | State::CloseWait
            | State::SynReceived
            | State::FinWaitOne
            | State::LastAck
            | State::Closing => true,
            _ => false,
        };
        t.close_queued & (self.unsent == 0) & t.fin_seq.is_none() & state_ok & self.sent_spare()
    }

    /// RFC 9293 sections 3.6 and 3.10.4 (`TcpSpec.sendFin`).
    pub(crate) fn send_fin(&mut self) {
        if !self.fin_ready() {
            return;
        }
        self.put_fin();
    }

    /// The FIN at SND.NXT, queued for retransmission and sent.
    fn put_fin(&mut self) {
        let now = self.tcb.now;
        let start = self.tcb.snd_next;
        let s = Sent {
            start,
            fin: true,
            first_sent_at: now,
            sent_at: now,
            rto: self.tcb.rto(),
            ..Sent::EMPTY
        };
        let t = &mut self.tcb;
        t.fin_seq = Some(start);
        t.snd_next = start + 1;
        t.last_sent_at = now;
        t.state = match t.state {
            State::CloseWait | State::LastAck => State::LastAck,
            State::Closing => State::Closing,
            _ => State::FinWaitOne,
        };
        let _ = self.sent.push_back(s);
        let segment = self.render(&s);
        self.emit(segment);
    }

    /// RFC 9293 sections 3.8.6.2.1 and 3.9.1.2, RFC 5681 sections 3.1, 3.2
    /// and 4.1 (`TcpSpec.dispatch`).
    pub(crate) fn dispatch(&mut self, count: u64) {
        let saved = self.tcb.congestion;
        let idle = sub0(self.tcb.now, self.tcb.last_sent_at);
        let rto = self.tcb.rto();
        self.tcb.congestion = idle_restart(saved, &self.choice, idle, rto);
        if !(self.tcb.sending() & self.may_dispatch(count)) {
            self.tcb.congestion = saved;
            self.send_fin();
            return;
        }
        self.send_text(count);
    }

    /// The rest of `dispatch` once `may_dispatch` allowed `count` octets
    /// with the congestion state after the idle restart in force: they go
    /// out as one segment, then the FIN if it is ready.
    pub(crate) fn send_text(&mut self, count: u64) {
        let now = self.tcb.now;
        let start = self.tcb.snd_next;
        let s = Sent {
            start,
            len: count,
            psh: count == self.unsent,
            first_sent_at: now,
            sent_at: now,
            rto: self.tcb.rto(),
            ..Sent::EMPTY
        };
        let t = &mut self.tcb;
        let beyond = sub0(count, sub0(t.snd_una + t.congestion.cwnd, start));
        t.snd_next = start + count;
        t.last_sent_at = now;
        t.congestion.limited_sent += beyond;
        if t.timing.is_none() {
            t.timing = Some(crate::control::Timed {
                start,
                stop: start + count,
                sent_at: now,
            });
        }
        self.unsent -= count;
        let _ = self.sent.push_back(s);
        let segment = self.render(&s);
        self.emit(segment);
        self.send_fin();
    }

    /// RFC 9293 section 3.8.6 and RFC 7323 section 2.4
    /// (`TcpSpec.retransmitHead`).
    fn retransmit_head(&mut self) {
        let s = match self.sent.front() {
            Some(s) => s,
            None => return,
        };
        let t = &self.tcb;
        let right = t.snd_una + t.snd_window;
        let room = sub0(right, s.start);
        let ordinary = (s.transmissions == 1) | (sub0(s.end(), right) < (1u64 << t.send_scale));
        // RFC 5681 section 2 (`TcpProtoSpec.CwndBoundOk`): no octet at or
        // past SND.UNA + min(cwnd, rwnd), retransmissions included.
        let allowed = sub0(t.snd_una + min64(t.snd_window, t.congestion.cwnd), s.start);
        let budget = if s.syn {
            s.length()
        } else if t.snd_window == 0 {
            1
        } else if ordinary {
            min64(allowed, self.payload_limit())
        } else {
            min64(allowed, min64(room, self.payload_limit()))
        };
        let mut part = s;
        part.len = min64(budget, s.len);
        part.fin = s.fin & (s.length() <= budget);
        part.psh = s.psh & (s.len <= budget);
        if part.length() == 0 {
            return;
        }
        let now = self.tcb.now;
        // A part shorter than its entry splits it when the queue has a
        // place for the tail; otherwise the entry stays whole.
        let short = part.length() < s.length();
        let spare = self.sent_spare();
        let mut resent = part;
        if short & !spare {
            resent = s;
        }
        let _ = self.sent.pop_front();
        if short & spare {
            let tail = s.after(s.start + part.length());
            let _ = self.sent.push_front(tail);
            // The old stamp's record is keyed by the entry's end, which the
            // tail keeps; the prefix is stamped when it is emitted.
            resent.ts = None;
        }
        resent.transmissions = s.transmissions + 1;
        resent.sent_at = now;
        resent.rto = self.tcb.rto();
        let _ = self.sent.push_front(resent);
        let part_end = part.end();
        self.tcb.timing = match self.tcb.timing {
            Some(m) => {
                if (part_end <= m.start) | (m.stop <= part.start) {
                    Some(m)
                } else {
                    None
                }
            }
            None => None,
        };
        self.tcb.last_sent_at = now;
        let segment = self.render(&part);
        self.emit(segment);
    }

    /// RFC 9293 section 3.8.6.1 (`TcpSpec.zeroWindowProbe`).
    fn zero_window_probe(&mut self) {
        let now = self.tcb.now;
        if (self.unsent == 0) | (self.payload_limit() == 0) | !self.sent_spare() {
            let t = &mut self.tcb;
            // Twice the interval, stopped at `FAR` like the RTO it starts
            // from (`Tcb::rto`), so the doubling never overflows; the
            // connection is spent long before (`Tcb::spent`).
            let interval = later(t.probe_interval, t.probe_interval);
            t.set_deadline(PROBE, Some(later(now, interval)));
            t.probe_interval = interval;
            // A segment at SND.NXT - 1 with no text is a keep-alive
            // (`TcpProtoSpec.keepAliveForm`), allowed only with keep-alives
            // on and the connection idle (`KeepAliveOk`); a probe carries an
            // octet of the stream (`isProbe`). With no text to send, the
            // FIN that waits for the window goes as the probe: no rule
            // keeps a FIN inside the window, and the peer answers it with
            // an ACK that carries its window.
            if self.fin_queued() {
                self.put_fin();
            }
            return;
        }
        let start = self.tcb.snd_next;
        let s = Sent {
            start,
            len: 1,
            psh: self.unsent <= 1,
            first_sent_at: now,
            sent_at: now,
            rto: self.tcb.rto(),
            probe: true,
            ..Sent::EMPTY
        };
        self.tcb.snd_next = start + 1;
        self.unsent -= 1;
        self.tcb.last_sent_at = now;
        self.tcb.set_deadline(PROBE, None);
        let _ = self.sent.push_back(s);
        let segment = self.render(&s);
        self.emit(segment);
    }

    /// RFC 9293 section 3.8.6.1 (`TcpSpec.persisting`). An open send
    /// window decides it alone, so the rest is read only with the window
    /// closed.
    pub(crate) fn persisting(&self) -> bool {
        let t = &self.tcb;
        if t.snd_window != 0 {
            return false;
        }
        let waiting = (self.unsent > 0) | (t.close_queued & t.fin_seq.is_none());
        t.sending() & (t.snd_una == t.snd_next) & waiting
    }

    /// RFC 9293 section 3.8.4 (`TcpSpec.keepAliveEligible`). With
    /// keep-alives off nothing else is read.
    pub(crate) fn keep_alive_eligible(&self) -> bool {
        let t = &self.tcb;
        if !t.keep_alive {
            return false;
        }
        let state_ok = match t.state {
            State::Established | State::CloseWait | State::FinWaitTwo => true,
            _ => false,
        };
        (self.unsent == 0) & (t.snd_una == t.snd_next) & state_ok
    }

    /// RFC 9293 section 3.8.4 (`TcpSpec.sendKeepAlive`).
    fn send_keep_alive(&mut self) {
        if self.tcb.keep_limit <= self.tcb.keep_probes {
            self.flush(State::Closed);
            self.report(Report::Aborted);
            return;
        }
        let t = &mut self.tcb;
        t.keep_probes += 1;
        let at = later(t.now, t.keep_interval);
        t.set_deadline(KEEP, Some(at));
        // `decorate` gives it RCV.NXT and the window.
        let probe = message(
            wire(t.snd_next.wrapping_sub(1)),
            Some(0),
            0,
            0,
            Payload::empty(),
        );
        self.emit(probe);
    }

    /// RFC 9293 section 3.8.3 (`TcpSpec.failureReady`).
    pub(crate) fn failure_ready(&self) -> bool {
        match self.sent.front() {
            Some(s) => self.tcb.r1 < sub0(s.transmissions, 1),
            None => false,
        }
    }

    /// RFC 9293 section 3.10.8: the connection is in TIME-WAIT and its
    /// timer has run out.
    pub(crate) fn time_wait_over(&self) -> bool {
        (self.tcb.state == State::TimeWait) & self.due(TIME_WAIT)
    }

    /// RFC 9293 section 3.10.8, TIME-WAIT TIMEOUT: "delete the TCB, enter
    /// the CLOSED state, and return"; the close was normal.
    pub(crate) fn end_time_wait(&mut self) {
        self.flush(State::Closed);
        self.report(Report::ClosedNormally);
    }

    fn due(&self, row: usize) -> bool {
        match self.tcb.deadline(row) {
            Some(at) => reached(at, self.tcb.now),
            None => false,
        }
    }

    /// RFC 9293 sections 3.8.3 and 3.10.8, RFC 6298 section 5
    /// (`TcpSpec.poll`).
    pub(crate) fn poll(&mut self) {
        let user_due = match self.tcb.user_deadline {
            Some(at) => reached(at, self.tcb.now),
            None => false,
        };
        if self.due(APPLICATION) {
            self.flush(State::Closed);
            self.report(Report::Aborted);
        } else if self.failure_ready()
            & (user_due
                | (self.r2_count_reached()
                    & self.due(RETRANSMIT)
                    & (self.tcb.snd_una < self.tcb.snd_next)))
        {
            // RFC 9293 section 3.8.3 (c): "When the number of transmissions
            // of the same segment reaches a threshold R2 greater than R1,
            // close the connection": R2 in time has passed, or R2 in
            // transmissions was reached and the timer expired again.
            self.flush(State::Closed);
            self.report(Report::Aborted);
        } else if self.time_wait_over() {
            self.end_time_wait();
        } else if self.due(RETRANSMIT) & (self.tcb.snd_una < self.tcb.snd_next) {
            self.timeout();
        } else if self.due(ACK_DUE) {
            self.emit_acknowledgment();
        } else if self.persisting() & self.due(PROBE) {
            self.zero_window_probe();
        } else if self.due(OVERRIDE) {
            let idle = sub0(self.tcb.now, self.tcb.last_sent_at);
            let rto = self.tcb.rto();
            self.tcb.congestion = idle_restart(self.tcb.congestion, &self.choice, idle, rto);
            let room = sub0(self.tcb.usable_right(), self.tcb.snd_next);
            let count = min64(room, min64(self.unsent, self.payload_limit()));
            self.dispatch(count);
            self.tcb.set_deadline(OVERRIDE, None);
        } else if self.keep_alive_eligible() & self.due(KEEP) {
            self.send_keep_alive();
        }
    }

    /// The retransmission timeout of `poll`.
    fn timeout(&mut self) {
        let head = self.sent.front();
        let (repeated, syn) = match head {
            Some(s) => (s.timeout_sent, s.syn),
            None => (false, false),
        };
        let flight = sub0(self.tcb.snd_next, self.tcb.snd_una);
        let old = self.tcb.congestion;
        {
            let t = &mut self.tcb;
            let rtt = core::mem::replace(&mut t.rtt, Estimator::new(&t.rtt_config));
            t.rtt = Estimator::expire(&t.rtt_config, rtt, syn);
        }
        let at = later(self.tcb.now, self.tcb.rto());
        self.tcb.set_deadline(RETRANSMIT, Some(at));
        self.tcb.syn_retransmitted |= syn;
        let mut c = congestion_timeout(old, &self.choice, flight);
        c.ssthresh = if repeated {
            old.ssthresh
        } else {
            chosen_threshold(&self.choice, flight, old.mss)
        };
        self.tcb.congestion = c;
        self.peer.clear();
        self.retransmit_head();
        if let Some(mut first) = self.sent.front() {
            first.timeout_sent = true;
            self.sent.set(0, first);
        }
    }

    // ---- Delivery (RFC 9293 sections 3.8.6.2.2 and 3.10.3).

    /// RFC 9293 section 3.8.6.2.2 (`TcpSpec.receiveWindow`), with `ready`
    /// octets unread.
    fn receive_window(&self, ready: u64) -> u64 {
        let t = &self.tcb;
        let free = min64(
            sub0(sub0(t.receive_capacity, ready), self.window.held()),
            t.window_cap(),
        );
        let (num, den) = t.receive_fraction;
        let den = den as u128;
        let share = (num as u128) * (t.receive_capacity as u128);
        let limit = (self.payload_limit() as u128) * den;
        let step = if share < limit { share } else { limit };
        let step = if step < den { den } else { step };
        if (free as u128) * den >= (t.rcv_window as u128) * den + step {
            free
        } else {
            t.rcv_window
        }
    }

    /// RFC 9293 sections 3.8.6.2.2, 3.8.5 and 3.9.1.3 (`TcpSpec.consume`):
    /// the taker read the first `count` ready octets where they lie
    /// (`TcpConnection::readable`) and took them. They leave the receive
    /// buffer, RCV.USER shrinks by as many, and the receiver SWS rule
    /// decides whether the right edge moves. The taker is told when urgent
    /// data lies beyond what it took. RFC 5681 section 4.2: "A TCP receiver
    /// MUST NOT generate more than one ACK for every incoming segment,
    /// other than to update the offered window as the receiving
    /// application consumes new data": the ACK goes out only when the
    /// window field it carries grows. A count past the ready octets takes
    /// them all.
    pub(crate) fn consume(&mut self, count: u64) {
        let ready = self.window.ready();
        let taken = min64(count, ready);
        if taken == 0 {
            return;
        }
        self.window.skip(taken);
        let rest = ready - taken;
        let window = self.receive_window(rest);
        let old_advertised = self.tcb.advertised();
        let fin = if self.tcb.peer_fin { 1 } else { 0 };
        let passed = self.tcb.rcv_next - fin - rest;
        let before = self.tcb.rcv_next - fin - ready;
        self.tcb.delivered += taken;
        self.tcb.rcv_window = window;
        if let Some(up) = self.tcb.rcv_up {
            if self.tcb.report_errors {
                if passed < up {
                    self.report(Report::Urgent(up - passed));
                } else if before < up {
                    self.report(Report::Urgent(0));
                }
            }
        }
        if self.tcb.advertised() > old_advertised {
            self.emit_acknowledgment();
        }
    }

    /// RFC 9293 section 3.10.3 (`TcpSpec.deliver`): once the peer's FIN is
    /// taken and the taker has consumed every octet before it, the end of
    /// the stream is told, once.
    pub(crate) fn deliver(&mut self) {
        if self.tcb.peer_fin & (self.window.ready() == 0) & !self.tcb.end_sent {
            self.tcb.end_sent = true;
            self.report(Report::ConnectionClosing);
        }
    }

    // ---- IP services (RFC 9293 sections 3.7 and 3.9.2).

    /// RFC 9293 section 3.9.2.2 (`TcpSpec.receiveIcmp`).
    fn receive_icmp(&mut self, e: IcmpError) {
        let soft = if e.ipv6 {
            ((e.kind == 1) & ((e.code == 0) | (e.code == 3)))
                | ((e.kind == 3) & (e.code <= 1))
                | ((e.kind == 4) & (e.code <= 2))
        } else {
            ((e.kind == 3) & ((e.code == 0) | (e.code == 1) | (e.code == 5)))
                | ((e.kind == 11) & (e.code <= 1))
                | (e.kind == 12)
        };
        let too_big = if e.ipv6 {
            e.kind == 2
        } else {
            (e.kind == 3) & (e.code == 4)
        };
        // RFC 9293 section 3.9.2.2 lists hard errors for ICMP (v4) only:
        // Destination Unreachable codes 2 to 4, code 4 here being the path
        // MTU report above. rfc/tcp's AbortCloseOk aborts for a hard error
        // only, so an ICMPv6 Destination Unreachable that is not a soft
        // error (codes 1 and 4, which aborted before) is reported and
        // aborts nothing.
        let hard = !e.ipv6 & (e.kind == 3) & ((e.code == 2) | (e.code == 3));
        let reported = e.ipv6 & (e.kind == 1) & ((e.code == 1) | (e.code == 4));
        if (self.tcb.state == State::Closed) | (!e.ipv6 & (e.kind == 4)) {
            return;
        }
        let report = self.tcb.report_errors;
        if too_big {
            // RFC 1191 section 6.1: "the ICMP layer should process received
            // Datagram Too Big messages"; the new path size comes from IP
            // (`PathMtuReduced`).
            if report {
                self.report(Report::Icmp(e));
            }
        } else if soft | reported {
            if report {
                self.report(Report::Icmp(e));
            }
        } else if hard {
            self.flush(State::Closed);
            if report {
                self.report(Report::Icmp(e));
            }
            self.report(Report::Aborted);
        }
    }

    /// RFC 9293 section 3.7.1 (`TcpSpec.updatePath`).
    fn update_path(&mut self, mtu: u64) {
        let ip_options = self.ip_option_bytes();
        let t = &mut self.tcb;
        let stamps = if t.timestamps_active { 12 } else { 0 };
        let mss = effective_mss(t.peer_mss, t.ipv6, mtu, ip_options, stamps);
        t.path_mtu = mtu;
        let old = t.congestion.mss;
        if mss < old {
            // RFC 5681 section 3.1: reduced "by the ratio of the old segment
            // size to the new", at least one octet, and never raised
            // (`TcpProtoSpec.CongestionStepOk`), also from zero.
            let scaled = (t.congestion.cwnd as u128) * (mss as u128) / (max64(1, old) as u128);
            t.congestion.cwnd = min64(t.congestion.cwnd, max64(1, scaled as u64));
        }
        t.congestion.mss = mss;
    }

    /// Whether `mtu` is a path size the IP family allows.
    fn mtu_valid(&self, mtu: u64) -> bool {
        if self.tcb.ipv6 {
            (1280 <= mtu) & (mtu <= 65575)
        } else {
            (68 <= mtu) & (mtu <= 65535)
        }
    }

    /// `stepCore`'s `.probePath`: RFC 9293 section 3.7.2 and RFC 4821: one
    /// larger nonfragmenting test packet at SND.NXT, of the size IP asked
    /// for. Sending it confirms nothing; IP confirms a larger path size
    /// (`PathMtuConfirmed`).
    fn probe_path(&mut self, mtu: u64) {
        if !self.mtu_valid(mtu) {
            return;
        }
        let path = self.tcb.path_mtu;
        let mss = self.tcb.congestion.mss;
        let cwnd = self.tcb.congestion.cwnd;
        self.update_path(mtu);
        let limit = self.payload_limit();
        self.dispatch(limit);
        self.tcb.path_mtu = path;
        self.tcb.congestion.mss = mss;
        self.tcb.congestion.cwnd = min64(cwnd, self.tcb.congestion.cwnd);
    }

    // ---- Reception batches (RFC 9293 section 3.10.7.4).

    /// What `holdAcks` does with effect `i` while a batch continues: keep
    /// it, drop it as a bare ACK, or defer it to the end of the batch.
    fn held_class(&self, i: usize) -> u8 {
        match &self.fx[i] {
            Some(Effect::Segment(s)) => {
                if !has(s.flags, flags::ACK) | has(s.flags, flags::RST) {
                    HOLD_KEEP
                } else if bare(s.flags, &s.payload) {
                    HOLD_BARE
                } else {
                    HOLD_DEFER
                }
            }
            _ => HOLD_KEEP,
        }
    }

    /// The end of a batch: each deferred segment is cut to the state now
    /// (`cut_released`). Every deferred segment has ACK and no RST, so
    /// `decorate` gives it the acknowledgment and window when it is
    /// queued.
    #[inline(never)]
    fn release_deferred(&mut self) {
        let t = &self.tcb;
        let una = t.snd_una;
        let right = t.snd_una + t.snd_window;
        let next = t.snd_next;
        let mut i = 0usize;
        while i < self.deferred_len {
            // An emptied place is cleared with `take`: assigning `None` over
            // the segment does not translate.
            let emptied = match &mut self.deferred.as_mut()[i] {
                Some(s) => !cut_released(s, una, right, next),
                None => false,
            };
            if emptied {
                let _ = self.deferred.as_mut()[i].take();
            }
            i += 1;
        }
    }

    /// `TcpSpec.holdAcks`.
    fn hold_acks(&mut self, more: bool) {
        if more {
            self.tcb.batch_pending = true;
            let mut bare = false;
            let mut kept = 0usize;
            let mut i = 0usize;
            while i < self.fx_len {
                let class = self.held_class(i);
                let item = self.fx[i].take();
                if class == HOLD_KEEP {
                    self.fx[kept] = item;
                    kept += 1;
                } else if class == HOLD_BARE {
                    bare = true;
                } else if self.deferred_len < self.deferred.as_ref().len() {
                    match item {
                        Some(Effect::Segment(s)) => {
                            self.deferred.as_mut()[self.deferred_len] = Some(s);
                            self.deferred_len += 1;
                        }
                        _ => {}
                    }
                }
                i += 1;
            }
            self.fx_len = kept;
            if bare {
                let now = self.tcb.now;
                self.tcb.set_deadline(ACK_DUE, Some(now));
            }
        } else {
            if self.deferred_len > 0 {
                self.release_deferred();
            }
            self.releasing = self.deferred_len;
            self.tcb.batch_pending = false;
        }
    }

    // ---- One event (`TcpSpec.stepCore`).

    /// The event's ISS at `2^32 + ISS`: RFC 9293 section 3.4.1 and RFC 6528
    /// section 3, ISN = M + `F()`, M the clock in four-microsecond steps
    /// (`TcpSpec.IssSource.at`: 250 per millisecond), `F()` the keyed hash
    /// of the socket pair the connection's settings carry.
    pub(crate) fn draw_iss(&mut self) -> u64 {
        let now = self.tcb.now;
        let clock = now.wrapping_mul(250) as u32;
        CYCLE + clock.wrapping_add(self.tcb.iss_offset) as u64
    }

    /// RFC 9293 sections 3.4.2 and 3.4.3 (`TcpSpec.quietBlocked`).
    fn quiet(&self) -> bool {
        match self.tcb.quiet_until {
            Some(d) => self.tcb.now < d,
            None => false,
        }
    }

    /// `stepCore` for the application's commands (the many-streams
    /// interface's `Command`): OPEN, active and passive, a call on the
    /// stream, and STATUS. Returns the R2 refresh flag.
    pub(crate) fn command_core(&mut self, command: Command<M>) -> bool {
        match command {
            streams::Command::Open {
                endpoint,
                receive,
                send,
            } => self.open(endpoint, receive, send),
            streams::Command::Listen {
                endpoint,
                receive,
                send,
            } => self.listen(endpoint, receive, send),
            streams::Command::Stream { call, .. } => self.call(call),
            streams::Command::Status { .. } => {
                self.status();
                false
            }
            streams::Command::Set { settings, .. } => self.set(settings),
        }
    }

    /// A call on the connection's stream (RFC 9293 sections 3.9.1.2 to
    /// 3.9.1.4 and 3.9.1.6). A SEND's timeout and settings go first, so
    /// they hold for its octets, whether or not the SEND is refused.
    fn call(&mut self, call: Call<M>) -> bool {
        match call {
            streams::Call::Send { mut data, params } => {
                self.time_out(params.timeout_ms);
                data.normalize_bounds();
                self.write(&data, params.urgent, params.push);
                false
            }
            streams::Call::Receive { count } => {
                self.consume(count);
                false
            }
            streams::Call::Close => {
                self.close();
                false
            }
            streams::Call::Abort => {
                self.abort();
                false
            }
        }
    }

    /// The connection's settings call (the many-streams interface's
    /// `Set`): `changes`, its timeout among them. Whether the timers are to
    /// be recomputed.
    fn set(&mut self, changes: Changes) -> bool {
        let refresh = self.change(changes);
        self.time_out(changes.timeout_ms);
        refresh
    }

    /// Active OPEN (section 3.9.1.1): OPEN's settings first, so they hold
    /// for the SYN, then the buffers and the OPEN, then its timeout, which
    /// starts with it.
    fn open(&mut self, endpoint: Endpoint, receive: M::Buffer, send: M::Buffer) -> bool {
        let options = endpoint.options;
        let mut refresh = self.change(options.changes);
        if self.take_buffers(receive, send) {
            refresh |= self.active_open(&endpoint);
        }
        self.time_out(options.changes.timeout_ms);
        refresh
    }

    /// Passive OPEN, as `open`.
    fn listen(&mut self, endpoint: Endpoint, receive: M::Buffer, send: M::Buffer) -> bool {
        let options = endpoint.options;
        let mut refresh = self.change(options.changes);
        if self.take_buffers(receive, send) {
            refresh |= self.passive_open(&endpoint);
        }
        self.time_out(options.changes.timeout_ms);
        refresh
    }

    /// The settings of `changes` but the timeout (`Changes`): the
    /// Differentiated Services field (MUST-48), the Nagle algorithm
    /// (MUST-17), R2 (MUST-21), keep-alives (MUST-24, MUST-27),
    /// ERROR_REPORTs (SHLD-20), the TTL (section 3.9.2, MUST-49) and R2 for
    /// a SYN (section 3.8.3, MUST-21 and MUST-23). Whether the timers are to
    /// be recomputed: R2 changes the retransmission deadline.
    fn change(&mut self, changes: Changes) -> bool {
        if let Some(ttl) = changes.ttl {
            self.tcb.ttl = ttl;
        }
        if let Some(value) = changes.diffserv {
            self.tcb.diffserv = value.value();
        }
        if let Some(on) = changes.nagle {
            self.tcb.nagle = on;
        }
        let mut refresh = false;
        if let Some(r2) = changes.r2 {
            self.tcb.r2 = r2;
            refresh = true;
        }
        if let Some(keep) = changes.keep_alive {
            self.set_keep_alive(keep.on, keep.idle_ms);
        }
        if let Some(on) = changes.reports {
            self.tcb.report_errors = on;
            self.tcb.report_delivery = on;
        }
        if let Some(r2) = changes.r2_syn {
            refresh |= self.set_r2_syn(r2);
        }
        refresh
    }

    /// OPEN's or SEND's timeout, when it names one; `Some(None)` takes the
    /// timeout away.
    fn time_out(&mut self, timeout_ms: Option<Option<u64>>) {
        if let Some(duration) = timeout_ms {
            self.set_user_timeout(duration);
        }
    }

    // ---- The buffers an open brings.

    /// Takes the receive and send buffers an open, a listen or a request
    /// brings, and says whether the command goes on. A connection that
    /// holds buffers already keeps its own and gives these straight back,
    /// and the command goes on. Otherwise the connection uses as much of
    /// each as it can track (`Window::fits`; a send buffer up to two octets
    /// short of 64 per scoreboard word, and below `2^40`), its capacities
    /// become those sizes, and the receive window opens to the receive
    /// capacity as `TcpSpec.initial` opens it. Buffers it can use none of
    /// go back, the command is refused with `Resources`, and it goes no
    /// further.
    fn take_buffers(&mut self, incoming: M::Buffer, outgoing: M::Buffer) -> bool {
        if self.has_buffers() {
            self.tell(streams::Event::Refused {
                receive: incoming,
                send: outgoing,
            });
            return true;
        }
        let receive_size = self.window.fits(incoming.as_ref().len());
        let board = self.peer.capacity() as u64;
        let tracked = if board > 0 { board * 64 - 2 } else { 0 };
        let send_size = min64(
            min64(outgoing.as_ref().len() as u64, tracked),
            (1 << 40) - 1,
        );
        if (receive_size == 0) | (send_size == 0) {
            self.tell(streams::Event::Refused {
                receive: incoming,
                send: outgoing,
            });
            self.refuse(CallError::InsufficientResources);
            return false;
        }
        let next = self.tcb.rcv_next;
        let _ = self.window.attach(incoming, next);
        let _ = self.send_buffer.attach(outgoing, send_size as usize, 0);
        self.peer.resize((send_size + 2).div_ceil(64) as usize);
        let t = &mut self.tcb;
        t.receive_capacity = receive_size;
        t.send_capacity = send_size;
        t.rcv_window = min64(receive_size, 65535);
        true
    }

    /// RFC 9293 section 3.10.5: once the connection is closed, the buffers
    /// its open brought go back to whoever handed them over.
    fn release_closed(&mut self) {
        if (self.tcb.state == State::Closed) & self.has_buffers() {
            self.own_pinned();
            let incoming = self.window.detach();
            let outgoing = self.send_buffer.detach();
            self.peer.resize(0);
            self.tcb.receive_capacity = 0;
            self.tcb.send_capacity = 0;
            if let (Some(receive), Some(send)) = (incoming, outgoing) {
                self.tell(streams::Event::Closed {
                    slot: (),
                    receive,
                    send,
                });
            }
        }
    }

    // ---- Opening (RFC 9293 section 3.10.1).

    /// OPEN with the active flag (section 3.10.1): the endpoint's local
    /// address (MUST-43) and port, its remote socket, which an active OPEN
    /// must name ("If active and the remote socket is unspecified, return
    /// 'error: remote socket unspecified'"), and its source route
    /// (MUST-51), which takes precedence over one received (MUST-52).
    fn active_open(&mut self, endpoint: &Endpoint) -> bool {
        if self.quiet() {
            return false;
        }
        let Some(remote) = endpoint.remote else {
            self.refuse(CallError::RemoteSocketUnspecified);
            return false;
        };
        if remote.address.is_group() | endpoint.remote_broadcast {
            // RFC 9293 section 3.9.1.1 (MUST-46): "MUST reject as an error a
            // local OPEN call for an invalid remote IP address (e.g., a
            // broadcast or multicast address)"; the call is not serviced
            // (`TcpProtoSpec.RefusedOk`). A directed broadcast needs IP's
            // masks: the OPEN brings IP's verdict.
            self.refuse(CallError::InvalidRemote);
        } else if (self.tcb.state == State::Closed) | (self.tcb.state == State::Listen) {
            if let Some(address) = endpoint.address {
                self.tcb.local_address = Some(address);
            }
            self.tcb.local_port = endpoint.port;
            self.tcb.remote_address = Some(remote.address);
            self.tcb.remote_port = remote.port;
            self.open_route(endpoint.route);
            if self.tcb.local_address.is_none() {
                // RFC 9293 section 3.9.1.1 (MUST-44): "the TCP
                // implementation MUST ask the IP layer to select a local IP
                // address before sending the (first) SYN". The connection
                // is in SYN-SENT; the SYN goes when IP's selection comes
                // (`Reply::SrcAddr`).
                syn_state(&mut self.tcb, false);
                self.tcb.source_wait = true;
            } else if self.sizes_wait {
                // RFC 1122 section 3.4: the SYN goes when IP's sizes for the
                // pair come (`GET_MAXSIZES`, `sized`), which set the MSS it
                // offers.
                syn_state(&mut self.tcb, false);
            } else {
                let iss = self.draw_iss();
                self.start_syn(iss, false);
            }
        } else {
            self.refuse(CallError::ConnectionAlreadyExists);
        }
        false
    }

    /// RFC 9293 section 3.9.2.1: "An application MUST be able to specify a
    /// source route when it actively opens a TCP connection (MUST-51), and
    /// this MUST take precedence over a source route received in a datagram
    /// (MUST-52)." From CLOSED the connection is new and has only the
    /// OPEN's route; from LISTEN an OPEN without one keeps the return
    /// route the connection saved (MUST-53).
    fn open_route(&mut self, route: Option<Route>) {
        let t = &mut self.tcb;
        match route {
            Some(r) => {
                t.source_route = Some(r);
                t.route_from_user = true;
            }
            None => {
                if t.state == State::Closed {
                    t.source_route = None;
                    t.route_from_user = false;
                }
            }
        }
    }

    /// OPEN with the passive flag. RFC 9293 section 3.10.1: in LISTEN, "If
    /// the remote socket was not specified, then return 'error: remote
    /// socket unspecified'", and a passive OPEN specifies none; in SYN-SENT
    /// to TIME-WAIT, "Return 'error: connection already exists'".
    fn passive_open(&mut self, endpoint: &Endpoint) -> bool {
        match self.tcb.state {
            State::Closed => {
                self.tcb.state = State::Listen;
                self.tcb.passive = true;
                self.tcb.peer_syns = 0;
                // A new connection: no route of an earlier one's
                // (MUST-53).
                self.tcb.source_route = None;
                self.tcb.route_from_user = false;
                if let Some(address) = endpoint.address {
                    self.tcb.local_address = Some(address);
                }
                self.tcb.local_port = endpoint.port;
            }
            State::Listen => self.refuse(CallError::RemoteSocketUnspecified),
            _ => self.refuse(CallError::ConnectionAlreadyExists),
        }
        false
    }

    // ---- Settings (RFC 9293 sections 3.7.4, 3.8.3, 3.8.4 and 3.9.1).

    /// RFC 9293 section 3.8.3: R2 for a SYN, as the application sets it
    /// (MUST-21). "R2 for a SYN segment MUST be set large enough to provide
    /// retransmission of the segment for at least 3 minutes (MUST-23)", so
    /// a threshold reached sooner under the current RTO and its backoffs is
    /// raised to three minutes. "The application can close the connection
    /// (i.e., give up on the open attempt) sooner, of course."
    fn set_r2_syn(&mut self, r2: Option<Threshold>) -> bool {
        let floor = 180000;
        self.tcb.r2_syn = match r2 {
            Some(Threshold::Elapsed(ms)) => Some(Threshold::Elapsed(max64(ms, floor))),
            Some(Threshold::Count(n)) => {
                if self.retries_below(n, floor) {
                    Some(Threshold::Elapsed(floor))
                } else {
                    Some(Threshold::Count(n))
                }
            }
            None => None,
        };
        true
    }

    /// RFC 9293 section 3.8.3 (`TcpSpec.retryDuration`): whether `count`
    /// retransmissions under the current RTO and its backoffs take less
    /// than `bound`.
    fn retries_below(&self, count: u64, bound: u64) -> bool {
        retry_below(self.tcb.rtt.rto(), self.tcb.ceiling, count, bound)
    }

    /// RFC 9293 section 3.9.1.1: "If data is not successfully delivered to
    /// the destination within the timeout period, the TCP endpoint will
    /// abort the connection." `None` takes the timeout away. In TIME-WAIT
    /// only the time-wait timer runs (`enter_time_wait`), so the timeout is
    /// taken and not started.
    fn set_user_timeout(&mut self, duration: Option<u64>) {
        let at = match duration {
            Some(d) => {
                if self.tcb.state == State::TimeWait {
                    None
                } else {
                    Some(later(self.tcb.now, d))
                }
            }
            None => None,
        };
        self.tcb.set_deadline(APPLICATION, at);
    }

    /// RFC 9293 section 3.8.4: keep-alives on or off (MUST-24) and their
    /// interval (MUST-27).
    fn set_keep_alive(&mut self, on: bool, idle: u64) {
        let t = &mut self.tcb;
        t.keep_alive = on;
        t.keep_idle = idle;
        t.set_deadline(KEEP, None);
        t.keep_probes = 0;
    }

    // ---- Reports and recovery (RFC 9293 sections 3.10.6, 3.8.5 and 3.4.3).

    /// RFC 9293 section 3.10.6: STATUS returns the connection's
    /// information (`Status`, section 3.9.1.5, with the urgent octets still
    /// to be read, MUST-33); in CLOSED, "error: connection does not exist".
    fn status(&mut self) {
        let state = self.tcb.state;
        if state == State::Closed {
            self.refuse(CallError::ConnectionDoesNotExist);
        } else {
            let info = self.status_info();
            self.tell(streams::Event::Status { slot: (), info });
        }
    }

    /// RFC 9293 section 3.4.3: the host lost its memory of the sequence
    /// numbers it used: the connection goes, and no segment is sent for one
    /// MSL.
    pub(crate) fn memory_lost(&mut self) {
        let now = self.tcb.now;
        self.flush(State::Closed);
        self.tcb.quiet_until = Some(later(now, 120000));
        self.report(Report::Aborted);
    }

    /// `stepCore`'s SEND (RFC 9293 sections 3.9.1.2 and 3.10.2). Every
    /// segment that ends the queued text carries PSH (`TcpSpec.PushOk`),
    /// which is what a set PUSH flag asks; an unset one asks nothing more,
    /// so `push` changes nothing here. A SEND of no octets sends nothing,
    /// so it has no urgent pointer to set either.
    fn write(&mut self, data: &Octets<M::Packet>, urgent: bool, push: bool) {
        let _ = push;
        let state = self.tcb.state;
        if state == State::Listen {
            self.refuse(CallError::RemoteSocketUnspecified);
            return;
        }
        if !(writable(state) & !self.tcb.close_queued) {
            let error = if state == State::Closed {
                CallError::ConnectionDoesNotExist
            } else {
                CallError::ConnectionClosing
            };
            self.refuse(error);
            return;
        }
        let length = data.len() as u64;
        // A SEND of no octets is carried out with nothing to queue, URGENT
        // or not: RFC 9293 section 3.10.2 has no error for it
        // (`TcpProtoSpec.RefusedOk`).
        if length == 0 {
            return;
        }
        // RFC 9293 section 3.9.1.2: refused unless `unsent + flight + length`
        // fits the send buffer. Compared as `length` against the room left,
        // so a write of any length cannot overflow the sum.
        let flight = sub0(self.tcb.snd_next, self.tcb.snd_una);
        if length > sub0(self.tcb.send_capacity, self.unsent + flight) {
            self.refuse(CallError::InsufficientResources);
            return;
        }
        // The send buffer retains at most `unsent + flight` octets of its
        // `send_capacity`, so the copy is taken.
        if self.send_buffer.push(data.bytes()) {
            if urgent {
                self.tcb.snd_up = Some(self.tcb.snd_next + self.unsent + length);
            }
            self.unsent += length;
        } else {
            self.refuse(CallError::InsufficientResources);
        }
    }

    /// `stepCore`'s `.close`.
    fn close(&mut self) {
        match self.tcb.state {
            State::Closed => self.refuse(CallError::ConnectionDoesNotExist),
            // RFC 9293 section 3.10.4: the CLOSE is carried out (the TCB is
            // deleted, `TcpProtoSpec.CloseCallOk`); "error: closing" is for
            // RECEIVEs or SENDs still queued, so the call itself is not
            // refused (`TcpProtoSpec.RefusedOk`). In SYN-SENT, "Delete the
            // TCB and return 'error: closing' responses to any queued
            // SENDs"; a RECEIVE reads in place, so none is outstanding.
            State::Listen | State::SynSent => {
                let queued = self.unsent > 0;
                self.flush(State::Closed);
                if queued {
                    self.report(Report::Closing);
                }
                self.report(Report::ClosedNormally);
            }
            State::SynReceived => {
                self.tcb.close_queued = true;
                self.send_fin();
            }
            State::Established => {
                self.tcb.close_queued = true;
                self.tcb.state = State::FinWaitOne;
                self.send_fin();
            }
            State::CloseWait => {
                if self.tcb.close_queued {
                    self.refuse(CallError::ConnectionClosing);
                } else {
                    self.tcb.close_queued = true;
                    self.send_fin();
                }
            }
            State::FinWaitOne | State::FinWaitTwo => {
                if !self.choice.close_ok {
                    self.refuse(CallError::ConnectionClosing);
                }
            }
            _ => self.refuse(CallError::ConnectionClosing),
        }
    }

    /// `stepCore` for what IP gives (the datagrams interface's `Up`):
    /// a segment, an ICMP error, a path's MTU, a probe IP asks for, or the
    /// answer to a call of IP's, as the connection reads it (`reading`): a
    /// segment's header is read from its octets in place; one that carries
    /// nothing for the connection (an illegal option length, RFC 9293
    /// section 3.1, MUST-7) is taken as `Upward::None`. Returns the R2
    /// refresh flag.
    pub(crate) fn below_core(&mut self, below: IpUp<M>, reading: &Reading) -> bool {
        match below {
            datagrams::Up::Upward(upward) => self.upward(upward, reading),
            datagrams::Up::PathMtu { notice, .. } => {
                // RFC 1191 section 6.2, RFC 8201 section 5.2: the path's new
                // estimate, which includes the IP header.
                let mtu = notice.mtu as u64;
                if self.mtu_valid(mtu) {
                    self.update_path(mtu);
                }
                false
            }
            datagrams::Up::ProbeDue { notice, .. } => {
                self.probe_path(notice.mtu as u64);
                false
            }
            datagrams::Up::Answer { reply, .. } => {
                self.answered(reply);
                false
            }
            datagrams::Up::Done { .. } | datagrams::Up::RefusedSetting { .. } => false,
        }
    }

    /// A segment or an ICMP error.
    fn upward(
        &mut self,
        upward: Upward<Datagram<M>, TransportError<M>>,
        reading: &Reading,
    ) -> bool {
        match upward {
            Upward::Transport { d, .. } => match reading {
                Reading::Segment(decoded) => self.arrived(d, decoded),
                _ => false,
            },
            Upward::Error { e, .. } => {
                self.receive_icmp(icmp_reading(&e.error.control.source, &e.error.message));
                false
            }
            Upward::None => false,
        }
    }

    /// A segment: the local address it was addressed to is the
    /// connection's once none is known (MUST-45), and its sockets are the
    /// connection's while it has no other (`met`).
    /// Its header is the decoding `decoded` of its octets, its text the
    /// octets after the header, read in place (`segment_of`).
    fn arrived(&mut self, d: Datagram<M>, decoded: &Decoded) -> bool {
        let (broadcast, source_valid) = crate::wire::verdicts::<M>(&d);
        let envelope = valid_envelope(decoded.fields.flags, broadcast, source_valid);
        let facts = Facts {
            envelope,
            more: false,
            ce: crate::wire::ce::<M>(&d),
        };
        let source = d.source();
        let destination = d.destination();
        let mut segment = segment_of(d.packet, d.start, d.end, decoded);
        segment.payload.normalize_bounds();
        self.addressed(destination);
        self.met(&source, &segment);
        // IP hands up the options in place (`Datagram::options`); the return
        // route of a completed source route is not read from them.
        let refresh = self.segment(&mut segment, facts, &None);
        let holding = self.holding;
        if matches!(holding, Hold::Syn) {
            self.holding = Hold::Nothing;
            self.retained_syn = Some(segment);
        }
        refresh
    }

    /// RFC 9293 section 3.10.7.2: a connection in LISTEN fills in its
    /// remote socket from the segment it takes, and one in CLOSED answers a
    /// segment to its sender: either takes the segment's sockets, and so
    /// does a connection that knows no remote yet.
    fn met<B>(&mut self, source: &Address, segment: &Segment<B>) {
        let state = self.tcb.state;
        let open = matches!(state, State::Closed | State::Listen);
        if open | self.tcb.remote_address.is_none() {
            self.tcb.remote_address = Some(*source);
            self.tcb.local_port = segment.destination_port;
            self.tcb.remote_port = segment.source_port;
        }
    }

    /// The answer to a call of IP's (RFC 1122 section 3.4). `GET_SRCADDR`'s
    /// local address is the connection's (MUST-44); `GET_MAXSIZES`'s
    /// `MMS_R`, the largest transport message the interface receives,
    /// sets the MSS the connection offers (RFC 9293 section 3.7.1: "the
    /// effective MTU minus the fixed IP and TCP headers"; section 3.7.3,
    /// SHLD-6: IP answers with the smallest effective MTU when it varies).
    fn answered(&mut self, reply: Reply<Address>) {
        match reply {
            Reply::SrcAddr { local_address } => {
                if let Some(address) = local_address {
                    self.source_selected(address);
                }
            }
            Reply::MaxSizes { receive, .. } => self.receive_size(receive as u64),
            Reply::Advise { .. } => {}
        }
    }

    /// IP selected the local address `address` (MUST-44).
    fn source_selected(&mut self, address: Address) {
        // MUST-45: once a segment has been sent or received, the
        // connection keeps its local address.
        self.addressed(address);
        if self.tcb.source_wait {
            self.tcb.source_wait = false;
            let iss = self.draw_iss();
            self.start_syn(iss, false);
        }
    }

    /// RFC 9293 section 3.9.1.1 (MUST-45): the local address the peer's
    /// segments come to is the connection's, once none is known.
    fn addressed(&mut self, address: Address) {
        if self.tcb.local_address.is_none() {
            self.tcb.local_address = Some(address);
        }
    }

    /// RFC 9293 section 3.7.1: the MSS offered is "the effective MTU minus
    /// the fixed IP and TCP headers", `MMS_R` (`receive`, the effective MTU
    /// less the IP header, RFC 1122 section 3.3.2) less the TCP header. It
    /// stays within the configured `MMS_R` less the TCP header and the
    /// option's 16 bits, as `Config` keeps it.
    fn receive_size(&mut self, receive: u64) {
        let mss = min64(min64(sub0(receive, 20), sub0(self.tcb.mms_r, 20)), 65535);
        if mss > 0 {
            self.tcb.local_mss = mss;
        }
    }

    /// `stepCore`'s `.segment`, counting the peer's SYNs (`peer_syns`):
    /// every arriving segment with SYN, whatever is done with it, as
    /// `TcpProtoSpec.synLost` counts every one received. A SYN that reopens
    /// a TIME-WAIT connection is the first of the new incarnation.
    fn segment(&mut self, p: &mut Segment<M::Packet>, facts: Facts, route: &Option<Route>) -> bool {
        let syn = has(p.flags, flags::SYN);
        self.note_sack(p);
        let refresh = self.take_segment(p, facts, route);
        if syn & (self.tcb.state != State::Closed) & (self.tcb.peer_syns < 2) {
            self.tcb.peer_syns += 1;
        }
        refresh
    }

    fn take_segment(
        &mut self,
        p: &mut Segment<M::Packet>,
        facts: Facts,
        route: &Option<Route>,
    ) -> bool {
        let more = facts.more;
        if self.quiet() {
            return false;
        }
        if !facts.envelope {
            self.hold_acks(more);
            return false;
        }
        // RFC 9293 section 3.9.2.1: "TCP implementations MUST save the
        // return route and use it for all segments sent on this connection
        // (MUST-53). If a different source route arrives in a later
        // segment, the later definition SHOULD override the earlier one
        // (SHLD-24)"; a segment without one leaves the saved route
        // (`TcpProtoSpec.IpFieldsOk`). The user's route takes precedence
        // (MUST-52).
        let t = &mut self.tcb;
        if !t.route_from_user & route.is_some() {
            t.source_route = *route;
        }
        let mtu = self.tcb.path_mtu;
        self.update_path(mtu);
        let ce = facts.ce;
        let refresh = self.receive_segment(p, ce);
        let now = self.tcb.now;
        self.tcb.last_received = now;
        self.tcb.keep_probes = 0;
        self.tcb.set_deadline(KEEP, None);
        self.hold_acks(more);
        refresh
    }

    /// `stepCore`'s `.finishBatch`.
    pub(crate) fn finish_batch(&mut self) {
        self.hold_acks(false);
    }

    // ---- After the event (`TcpSpec.finalize`, `finishEffects`, `enqueue`).

    pub(crate) fn before(&self) -> Before {
        let t = &self.tcb;
        Before {
            state: t.state,
            snd_una: t.snd_una,
            snd_next: t.snd_next,
            snd_window: t.snd_window,
            user_deadline: t.user_deadline,
            probe_at: t.deadline(PROBE),
            cwnd: t.congestion.cwnd,
            head: self.sent.front(),
            timestamps_active: t.timestamps_active,
            ts_recent: t.ts_recent,
            syn_awaited: self.syn_awaited(),
        }
    }

    /// RFC 3168 section 6.1 (`TcpSpec.newData`), for a segment with
    /// `flags` at `seq`, with text when `text` holds.
    fn new_data(&self, before: &Before, bits: u8, seq: u32, text: bool) -> bool {
        !has(bits, flags::SYN)
            & !has(bits, flags::RST)
            & text
            & (before.snd_window > 0)
            & at_or_after(before.snd_next, seq)
            & !self.sent.probe_at(seq)
    }

    /// `new_data` when `on` holds, else `false` without reading the
    /// retransmission queue.
    fn new_data_when(&self, on: bool, before: &Before, bits: u8, seq: u32, text: bool) -> bool {
        if !on {
            return false;
        }
        self.new_data(before, bits, seq, text)
    }

    /// RFC 7323, RFC 2018 and RFC 3168 (`TcpSpec.decorate`) of `r`, with
    /// the timestamp state of `finishEffects`'s `wireState`: a reset sent
    /// from a state that holds no sequence has the state before the event.
    fn decorated(&self, before: &Before, r: &Raw<M::Packet>) -> Header {
        let rst = has(r.flags, flags::RST);
        let (stamps, recent) = if rst & !holds_sequence(self.tcb.state) {
            (before.timestamps_active, before.ts_recent)
        } else {
            (self.tcb.timestamps_active, self.tcb.ts_recent)
        };
        let text = !r.payload.is_empty();
        let mut options = Options::absent();
        options.mss = r.mss;
        options.window_scale = r.window_scale;
        options.timestamps = r.timestamps;
        let mut h = Header {
            seq: r.seq,
            ack: r.ack,
            flags: r.flags,
            window: r.window,
            urgent: 0,
            options,
        };
        self.decorate_ack(stamps, recent, &mut h);
        self.decorate_sack(text, &mut h);
        self.decorate_flags(before, text, &mut h);
        h
    }

    /// The acknowledgment, the window and the timestamps of `decorate`.
    fn decorate_ack(&self, stamps: bool, recent: Option<(u32, u64)>, p: &mut Header) {
        let t = &self.tcb;
        let syn = has(p.flags, flags::SYN);
        let rst = has(p.flags, flags::RST);
        let ack = has(p.flags, flags::ACK);
        if ack & !rst {
            p.ack = wire(t.rcv_next);
            p.window = if syn {
                min64(65535, t.rcv_window) as u16
            } else {
                t.advertised() as u16
            };
        }
        let ts = stamps | (syn & !ack & t.timestamps_enabled);
        if !(rst & p.options.timestamps.is_some()) & ts {
            let echo = if ack {
                match recent {
                    Some((value, _)) => value,
                    None => 0,
                }
            } else {
                0
            };
            p.options.timestamps = Some(Timestamps {
                value: t.timestamp(),
                echo,
            });
        }
    }

    /// RFC 2018: SACK-permitted on a SYN, or the SACK blocks of `decorate`
    /// (`text`: the segment carries text).
    fn decorate_sack(&self, text: bool, p: &mut Header) {
        let syn = has(p.flags, flags::SYN);
        let rst = has(p.flags, flags::RST);
        let ack = has(p.flags, flags::ACK);
        if syn & self.tcb.sack_enabled {
            p.options.sack_permitted = true;
        } else if !rst & ack {
            let (blocks, len) = self.report_blocks(text);
            if len > 0 {
                let mut i = 0usize;
                while i < len {
                    p.options.sack[i] = SackBlock {
                        left: wire(blocks[i].0),
                        right: wire(blocks[i].1),
                    };
                    i += 1;
                }
                p.options.sack_len = len as u8;
            }
        }
    }

    /// RFC 3168 and RFC 9293 section 3.8.5: the ECE, CWR and URG flags and
    /// the urgent pointer of `decorate`.
    fn decorate_flags(&self, before: &Before, text: bool, p: &mut Header) {
        let syn = has(p.flags, flags::SYN);
        let rst = has(p.flags, flags::RST);
        let ack = has(p.flags, flags::ACK);
        // No borrow of the TCB is kept across the branches: Aeneas would
        // copy every TCB field through each join.
        let ece = self.tcb.ece_bit(syn, rst, ack);
        let cwr = if syn {
            !ack & self.tcb.ecn_enabled
        } else {
            // `new_data` reads the retransmission queue: read only when ECN
            // is active.
            let on = self.tcb.ecn_active & self.tcb.cwr_pending;
            self.new_data_when(on, before, p.flags, p.seq, text)
        };
        // RFC 9293 section 3.8.5 (`TcpProtoSpec.SendRules`): every segment
        // but a reset that starts before SND.UP carries URG and the
        // pointer, a SYN sent again after urgent data was written included.
        let up = if rst { None } else { self.tcb.urgent_at(p.seq) };
        p.flags &= !(flags::ECE | flags::CWR | flags::URG);
        if ece {
            p.flags |= flags::ECE;
        }
        if cwr {
            p.flags |= flags::CWR;
        }
        match up {
            Some(u) => {
                p.flags |= flags::URG;
                p.urgent = u as u16;
            }
            None => p.urgent = 0,
        }
    }

    /// One segment of `finishEffects`'s fold: decorate it, record what it
    /// announces, and queue it. Answers whether it carried the current
    /// acknowledgment.
    fn finish_raw(&mut self, before: &Before, r: Raw<M::Packet>) -> bool {
        let h = self.decorated(before, &r);
        self.record_segment(&h, payload_length(&r.payload));
        let acked = has(h.flags, flags::ACK) & !has(h.flags, flags::RST);
        self.queue_segment(before, &h, r.payload);
        acked
    }

    /// The second half of one `finishEffects` step: what the decorated
    /// segment `p`, with `text` octets of text, announces is recorded (RFC
    /// 7323 sections 2.4, 4.3 and 5.4, RFC 2018 section 4, RFC 3168 section
    /// 6.1.2). Each part reads only fields no earlier part writes, as
    /// `TcpSpec.recordSegment` reads the TCB before the segment.
    fn record_segment(&mut self, p: &Header, text: u64) {
        let rst = has(p.flags, flags::RST);
        let syn = has(p.flags, flags::SYN);
        let ack = has(p.flags, flags::ACK);
        if !rst & ack {
            record_ack(&mut self.tcb, p.ack, p.window, syn);
        }
        if !rst {
            self.stamp_entry(p, text);
        }
        record_clock(&mut self.tcb, p.seq, p.options.timestamps.is_some());
        if !rst & !syn & ack {
            record_sacks(&mut self.tcb, &p.options);
        }
        self.tcb.cwr_pending &= !has(p.flags, flags::CWR);
    }

    /// RFC 7323 section 4: a segment with sequence space stamps the queue
    /// entry holding its end with its timestamp, or clears the entry's
    /// stamp when it carried none (`TcpSpec.entryEnd`).
    fn stamp_entry(&mut self, p: &Header, text: u64) {
        let length = flags_length(p.flags, text);
        if length > 0 {
            let end = lift_seq(self.tcb.snd_next, p.seq) + length;
            if self.tcb.snd_una < end {
                if let Some(j) = self.sent.find_holding(end) {
                    let ts = match p.options.timestamps {
                        Some(ts) => Some((ts.value, self.tcb.now)),
                        None => None,
                    };
                    self.sent.stamp(j, ts);
                }
            }
        }
    }

    /// `TcpSpec.enqueue` for one segment, with the settings now in force:
    /// what is owed to IP, from which the SEND (`StackBoundary.IpSend`) is
    /// built when IP pulls it: the header as `decorate` made it; the text,
    /// with one packet of the pool taken for it now, so the SEND that is
    /// owed can always be given; the connection's local and remote sockets;
    /// its Differentiated Services field and ECN codepoint as the TOS (RFC
    /// 2474 section 3, RFC 3168 section 5: ECT(0) is 10 in the low two
    /// bits), its TTL, and the receiver's limit. It is written once, where
    /// it sits. A segment with text for which the pool has no packet is not
    /// owed: to TCP it is a segment lost on the way.
    fn queue_segment(&mut self, before: &Before, h: &Header, payload: Payload<M::Packet>) {
        // No borrow of the TCB is kept across the branches: Aeneas would
        // copy every TCB field through each join.
        // RFC 9293 section 3.9.1.1 (MUST-44, MUST-45): no segment leaves
        // before the connection has its local address. An active OPEN with
        // none waits for IP's selection (`source_wait`); every other
        // connection has one before it sends: the OPEN named it, or the
        // segment it answers was addressed to it. The remote address is the
        // OPEN's, or the sender's of the segment it answers.
        let Some(source) = self.tcb.local_address else {
            return;
        };
        let Some(destination) = self.tcb.remote_address else {
            return;
        };
        // A segment sent is an event of the RFC log (`end`).
        self.logged = true;
        let text = !payload.is_empty();
        // `new_data` reads the retransmission queue: read only when ECN is
        // active.
        let ect = self.new_data_when(self.tcb.ecn_active, before, h.flags, h.seq, text);
        let ecn: u8 = if ect { 2 } else { 0 };
        let tos = (self.tcb.diffserv << 2) | ecn;
        let ttl = self.tcb.ttl;
        let limit = receiver_limit(self.tcb.ipv6, self.tcb.peer_mss);
        let rcv_buff = self.tcb.receive_capacity as u32;
        let rcv_user = self.window.ready() as u32;
        if self.replaces_queued_ack(h, text) {
            // The bare ACK it replaces has no text: its packet stays.
            let newest = self.ip.len() - 1;
            let source_port = self.tcb.local_port;
            let destination_port = self.tcb.remote_port;
            if let Some(Owed::Segment(queued)) = self.ip.get_mut(newest) {
                queued.header = *h;
                queued.source = source;
                queued.destination = destination;
                queued.source_port = source_port;
                queued.destination_port = destination_port;
                queued.tos = tos;
                queued.rcv_buff = rcv_buff;
                queued.rcv_user = rcv_user;
                queued.ttl = ttl;
                queued.receiver_limit = limit;
            }
            return;
        }
        let Some(text) = self.owed_text(payload) else {
            return;
        };
        let owing = Owing {
            header: *h,
            text,
            source,
            destination,
            source_port: self.tcb.local_port,
            destination_port: self.tcb.remote_port,
            tos,
            ttl,
            receiver_limit: limit,
            rcv_buff,
            rcv_user,
        };
        match self.ip.back() {
            Some(slot) => {
                *slot = Some(Owed::Segment(owing));
                self.ip.commit();
            }
            None => {}
        }
    }

    /// The text of a segment that becomes owed, in one packet of the pool
    /// with room in front of it for the segment's headers (`header_room`):
    /// positions of the send buffer, or `None` when the pool has no packet
    /// for them; for a segment with no text, the packet's empty range after
    /// the room, or none when the pool has no packet; a range the segment
    /// owns, which has the room in front of it too (`SendBuffer::span`).
    fn owed_text(&mut self, payload: Payload<M::Packet>) -> Option<Text<M::Packet>> {
        match payload {
            Payload::Empty => {
                let room = self.header_room();
                match self.packets.take(room) {
                    Some(packet) => Some(Text::Owned(piece_of(packet, room, room))),
                    None => Some(Text::Empty),
                }
            }
            Payload::Sent { start, len } => {
                let room = self.header_room();
                match self.packets.take(room + len as usize) {
                    Some(packet) => Some(Text::Sent {
                        start,
                        len,
                        room,
                        packet,
                    }),
                    None => None,
                }
            }
            Payload::Range(piece) => Some(Text::Owned(piece)),
        }
    }

    /// The octets in front of a segment's text on its path: the longest TCP
    /// header (RFC 9293 section 3.1: sixty octets), so the header is
    /// written in place whatever its options, and the IP header, 20 octets
    /// and the route's options for IPv4 (RFC 791 section 3.1), 40 for IPv6
    /// (RFC 8200 section 3).
    pub(crate) fn header_room(&self) -> usize {
        let ip = if self.tcb.ipv6 {
            40
        } else {
            20 + crate::types::route_octets(&self.tcb.source_route) as usize
        };
        ip + segment::HEADER_MAX
    }

    /// RFC 9293 section 3.10.7.4 (MUST-58): "the processing of received
    /// segments MUST be implemented to aggregate ACK segments whenever
    /// possible". A bare ACK replaces the newest request for IP, not yet
    /// taken, when that is a bare ACK with the same sequence and
    /// acknowledgment numbers: the replacement carries the newer window
    /// and timestamps, and acknowledges everything the replaced one did.
    /// Only with no text held above a gap and no SACK block on either, so
    /// RFC 5681 section 4.2's immediate duplicate ACK for text above a gap
    /// is never one of the two (`TcpSpec.replacesQueuedAck`). `text`: `p`
    /// carries text.
    fn replaces_queued_ack(&self, p: &Header, text: bool) -> bool {
        let alone =
            (p.flags == flags::ACK) & !text & (p.options.sack_len == 0) & (self.window.held() == 0);
        if !alone {
            return false;
        }
        let len = self.ip.len();
        if len == 0 {
            return false;
        }
        match self.ip.get(len - 1) {
            Some(Owed::Segment(owing)) => {
                let q = &owing.header;
                (q.flags == flags::ACK)
                    & !text_of(&owing.text)
                    & (q.options.sack_len == 0)
                    & (q.seq == p.seq)
                    & (q.ack == p.ack)
            }
            _ => false,
        }
    }

    /// Whether effect `i` is a segment with an ACK and text, SYN or FIN.
    fn carries_more(&self, i: usize) -> bool {
        match &self.fx[i] {
            Some(Effect::Segment(s)) => {
                has(s.flags, flags::ACK) & !has(s.flags, flags::RST) & !bare(s.flags, &s.payload)
            }
            _ => false,
        }
    }

    /// `finishEffects` and `enqueue`: every effect of the transition, in
    /// order, decorated and queued. Returns whether a segment carried the
    /// current acknowledgment.
    fn finish_effects(&mut self, before: &Before) -> bool {
        // A segment that carries an ACK with text, SYN or FIN makes every
        // bare ACK of the batch redundant.
        let mut piggyback = self.releasing > 0;
        let mut i = 0usize;
        while i < self.fx_len {
            piggyback |= self.carries_more(i);
            i += 1;
        }
        let mut acked = false;
        let mut k = 0usize;
        while k < self.releasing {
            let item = self.deferred.as_mut()[k].take();
            if let Some(r) = item {
                acked |= self.finish_raw(before, r);
            }
            k += 1;
        }
        if self.releasing > 0 {
            self.deferred_len = 0;
            self.releasing = 0;
        }
        let mut j = 0usize;
        while j < self.fx_len {
            let item = self.fx[j].take();
            match item {
                Some(Effect::Segment(r)) => {
                    if !(piggyback & bare(r.flags, &r.payload)) {
                        acked |= self.finish_raw(before, r);
                    }
                }
                Some(Effect::NegativeAdvice) => {
                    self.logged = true;
                    self.queue_advice();
                }
                None => {}
            }
            j += 1;
        }
        self.fx_len = 0;
        acked
    }

    /// RFC 9293 section 3.8.3 (b) and RFC 1122 section 3.4: negative
    /// advice, `ADVISE_DELIVPROB` with the connection's addresses and TOS.
    fn queue_advice(&mut self) {
        let Some(local_address) = self.tcb.local_address else {
            return;
        };
        let Some(remote) = self.tcb.remote_address else {
            return;
        };
        let advice = datagrams::Query::Advise {
            positive: false,
            local_address,
            remote,
            tos: self.tcb.diffserv << 2,
        };
        let _ = self.ip.push(Owed::Query(advice));
    }

    /// RFC 9293 section 3.8.3 (`TcpSpec.r2For`): the R2 that applies to
    /// the earliest entry, the SYN's or the data's.
    fn r2_threshold(&self) -> Option<Threshold> {
        match self.sent.front() {
            Some(s) => {
                if s.syn {
                    self.tcb.r2_syn
                } else {
                    self.tcb.r2
                }
            }
            None => self.tcb.r2,
        }
    }

    /// R2 measured in time: the milliseconds after the first transmission
    /// of the earliest entry at which it is reached. R2 counted in
    /// transmissions has no deadline (`r2_count_reached`).
    fn r2_for(&self) -> Option<u64> {
        match self.r2_threshold() {
            Some(Threshold::Elapsed(ms)) => Some(ms),
            _ => None,
        }
    }

    /// RFC 9293 section 3.8.3 (c): R2 counted in transmissions is reached:
    /// the earliest entry has been sent that many times.
    pub(crate) fn r2_count_reached(&self) -> bool {
        match (self.r2_threshold(), self.sent.front()) {
            (Some(Threshold::Count(n)), Some(s)) => n <= s.transmissions,
            _ => false,
        }
    }

    /// RFC 6298 section 5 and RFC 9293 sections 3.8.3, 3.8.4 and 3.8.6
    /// (`TcpSpec.finalize`), then `enqueue`. An event that leaves the
    /// connection spent is followed by its abort (`abort_spent`), so no
    /// word passes its limit.
    pub(crate) fn finalize(&mut self, before: &Before, refresh: bool) {
        self.finish_event(before, refresh);
        self.abort_if_spent();
    }

    /// The end of every event: a connection the event left spent aborts
    /// itself (`abort_spent`), its reset and notices queued like any
    /// event's, and starts a fresh TCB (`renew`).
    pub(crate) fn abort_if_spent(&mut self) {
        if self.spent() {
            let before = self.before();
            self.abort_spent();
            self.finish_event(&before, false);
            self.renew();
        }
    }

    fn finish_event(&mut self, before: &Before, refresh: bool) {
        self.release_closed();
        let resent = self.advise(before);
        let acked = self.finish_effects(before);
        self.timers(before, refresh, resent, acked);
        self.keep_time_wait(before);
    }

    /// RFC 6298 section 5 and RFC 9293 section 3.8.3 (`TcpSpec.resent`):
    /// whether the event sent the head entry again, and how many times the
    /// head has been retransmitted, now and before the event.
    fn head_counts(&self, before: &Before) -> HeadCounts {
        let head = self.sent.front();
        let count = match head {
            Some(s) => sub0(s.transmissions, 1),
            None => 0,
        };
        let old_count = match before.head {
            Some(s) => sub0(s.transmissions, 1),
            None => 0,
        };
        let resent = match (before.head, head) {
            (Some(s), Some(s2)) => (s.start == s2.start) & (s.transmissions < s2.transmissions),
            _ => false,
        };
        HeadCounts {
            resent,
            count,
            old_count,
        }
    }

    /// The first part of `finalize`: RFC 9293 section 3.8.3's R1 advice
    /// after a retransmission of the head entry, and RFC 3168 section 6.1.2's
    /// CWR after a window reduction. Returns whether the head was resent.
    fn advise(&mut self, before: &Before) -> bool {
        let h = self.head_counts(before);
        let advice = h.resent & (self.tcb.r1 <= h.count);
        if advice {
            self.push_fx(Effect::NegativeAdvice);
            if (h.old_count < self.tcb.r1) & self.tcb.report_delivery {
                self.report(Report::ExcessiveRetransmission);
            }
        }
        let reduced = self.tcb.ecn_active & (self.tcb.congestion.cwnd < before.cwnd);
        if reduced {
            self.tcb.cwr_pending = true;
            self.tcb.congestion_end = max64(self.tcb.snd_next, self.tcb.congestion_end);
        }
        h.resent
    }

    /// The timer bookkeeping of `finalize`: each row is computed by its own
    /// function from the connection after the event, then stored.
    fn timers(&mut self, before: &Before, refresh: bool, resent: bool, acked: bool) {
        let running = self.tcb.live();
        let advanced = !holds_sequence(before.state) | (before.snd_una < self.tcb.snd_una);
        let retransmit = if !running {
            None
        } else {
            Some(self.retransmit_at(advanced | resent))
        };
        self.tcb.set_deadline(RETRANSMIT, retransmit);
        self.tcb.user_deadline = if !running {
            None
        } else {
            self.user_deadline_at(before, refresh, advanced, retransmit)
        };
        self.other_timers(before, acked);
    }

    /// The persist, keep-alive, override and delayed-ACK rows of `timers`
    /// (RFC 9293 sections 3.8.6.1, 3.8.4, 3.8.6.2.1 and 3.8.6.3).
    fn other_timers(&mut self, before: &Before, acked: bool) {
        let rto = self.tcb.rto();
        let probe = self.persist_deadline(rto);
        let interval = self.persist_interval(before, rto);
        self.tcb.set_deadline(PROBE, probe);
        self.tcb.probe_interval = interval;
        let keep = self.keep_deadline();
        self.tcb.set_deadline(KEEP, keep);
        let override_at = self.override_deadline(before);
        self.tcb.set_deadline(OVERRIDE, override_at);
        if acked {
            self.tcb.set_deadline(ACK_DUE, None);
            self.tcb.unacked_bytes = 0;
            self.tcb.unacked_segments = 0;
        }
    }

    /// RFC 6298 section 5: the retransmission deadline of a live
    /// connection, restarted when `restart`, never before the head entry's
    /// last transmission plus the RTO.
    fn retransmit_at(&self, restart: bool) -> u64 {
        let now = self.tcb.now;
        let rto = self.tcb.rto();
        let current = self.tcb.deadline(RETRANSMIT);
        let recommended = if restart | current.is_none() {
            later(now, rto)
        } else {
            match current {
                Some(at) => at,
                None => later(now, rto),
            }
        };
        let floor = match self.sent.front() {
            Some(s) => later(s.sent_at, max64(s.rto, rto)),
            None => later(now, rto),
        };
        max64(floor, recommended)
    }

    /// RFC 9293 section 3.8.3: the R2 deadline of a live connection.
    fn user_deadline_at(
        &self,
        before: &Before,
        refresh: bool,
        advanced: bool,
        retransmit: Option<u64>,
    ) -> Option<u64> {
        let now = self.tcb.now;
        let r2 = self.r2_for();
        if refresh {
            match r2 {
                Some(d) => {
                    let base = match retransmit {
                        Some(at) => max64(now, at),
                        None => now,
                    };
                    Some(later(base, d))
                }
                None => None,
            }
        } else if advanced | before.user_deadline.is_none() {
            match r2 {
                Some(d) => {
                    let first = match self.sent.front() {
                        Some(s) => s.first_sent_at,
                        None => now,
                    };
                    Some(later(first, d))
                }
                None => None,
            }
        } else {
            before.user_deadline
        }
    }

    /// RFC 9293 section 3.8.6.1: the persist deadline, kept while the
    /// timer runs, else one RTO from now; none when not persisting.
    fn persist_deadline(&self, rto: u64) -> Option<u64> {
        if self.persisting() {
            match self.tcb.deadline(PROBE) {
                Some(at) => Some(at),
                None => Some(later(self.tcb.now, rto)),
            }
        } else {
            None
        }
    }

    /// RFC 9293 section 3.8.6.1: the persist interval, restarted at the RTO
    /// when the persist timer was not running before the event.
    fn persist_interval(&self, before: &Before, rto: u64) -> u64 {
        if before.probe_at.is_none() {
            rto
        } else {
            self.tcb.probe_interval
        }
    }

    /// RFC 9293 section 3.8.4: the keep-alive deadline, kept while it runs,
    /// else the idle interval after the last segment received.
    fn keep_deadline(&self) -> Option<u64> {
        if self.keep_alive_eligible() {
            match self.tcb.deadline(KEEP) {
                Some(at) => Some(at),
                None => Some(later(self.tcb.last_received, self.tcb.keep_idle)),
            }
        } else {
            None
        }
    }

    /// RFC 9293 section 3.8.6.2.1: the override deadline, armed while text
    /// waits and the window is open, restarted when SND.NXT moved. With no
    /// text waiting nothing else is read.
    fn override_deadline(&self, before: &Before) -> Option<u64> {
        if self.unsent == 0 {
            return None;
        }
        let stalled = !self.tcb.sending()
            | (self.payload_limit() == 0)
            | (self.tcb.usable_right() <= self.tcb.snd_next);
        if stalled {
            None
        } else {
            let current = self.tcb.deadline(OVERRIDE);
            if current.is_none() | (before.snd_next < self.tcb.snd_next) {
                Some(later(self.tcb.now, self.tcb.override_timeout))
            } else {
                current
            }
        }
    }
}

/// What `receiveAck` reads of the state before `ackAdvance`.
pub struct AckBefore {
    pub state: State,
    pub snd_una: u64,
    pub snd_next: u64,
    pub snd_wl1: u64,
    pub snd_wl2: u64,
    pub rcv_next: u64,
    pub max_window: u64,
    pub fin_seq: Option<u64>,
    pub ecn_active: bool,
    pub congestion_end: u64,
    pub cwnd: u64,
    pub fast_recovery: bool,
    pub limited_allowance: u64,
    pub now: u64,
    pub rto: u64,
}

/// `TcpProtoSpec.RxAction`, as far as `ackAction` gives it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AckAction {
    ReplyAck,
    ReplyRst,
    Process,
}

/// `TcpProtoSpec.lt32`.
pub fn lt32(s: u32, t: u32) -> bool {
    let d = ((t as u64) + CYCLE - (s as u64)) & 0xffff_ffff;
    (0 < d) & (d < HALF)
}

/// `TcpProtoSpec.le32`.
pub fn le32(s: u32, t: u32) -> bool {
    (s == t) | lt32(s, t)
}

/// RFC 9293 section 3.10.7.4 and RFC 5961 section 5.2
/// (`TcpProtoSpec.ackAction`).
pub fn ack_action(
    mitigation: bool,
    syn_received: bool,
    una: u32,
    nxt: u32,
    max_window: u64,
    ack: u32,
) -> AckAction {
    if mitigation {
        let low = ((una as u64) + CYCLE - (max_window & 0xffff_ffff)) & 0xffff_ffff;
        if !(le32(low as u32, ack) & le32(ack, nxt)) {
            return AckAction::ReplyAck;
        }
    }
    if syn_received {
        if lt32(una, ack) & le32(ack, nxt) {
            return AckAction::Process;
        }
        return AckAction::ReplyRst;
    }
    if lt32(nxt, ack) {
        return AckAction::ReplyAck;
    }
    AckAction::Process
}

/// `TcpProtoSpec.SackBlock.within`: the block from wire position `left`,
/// `length` octets long, lies within `cover`, which holds every block with
/// a length of `CYCLE`; nothing lies within no cover.
pub fn sack_within(cover: Option<(u32, u64)>, left: u32, length: u64) -> bool {
    match cover {
        None => false,
        Some((start, size)) => {
            if size >= CYCLE {
                return true;
            }
            let offset = ((left as u64) + CYCLE - (start as u64)) & 0xffff_ffff;
            offset + length <= size
        }
    }
}

/// The smaller of the two modular blocks, from `cover`'s left edge or from
/// the block's, that hold both `cover` and the block from `left`, `length`
/// octets long; one of half a cycle or more becomes one that holds every
/// block.
pub fn sack_extend(cover: Option<(u32, u64)>, left: u32, length: u64) -> Option<(u32, u64)> {
    let (start, size) = match cover {
        None => (left, length),
        Some((start, size)) => {
            let after = ((left as u64) + CYCLE - (start as u64)) & 0xffff_ffff;
            let from_cover = max64(size, after + length);
            let before = ((start as u64) + CYCLE - (left as u64)) & 0xffff_ffff;
            let from_block = max64(length, before + size);
            if from_cover <= from_block {
                (start, from_cover)
            } else {
                (left, from_block)
            }
        }
    };
    if size >= HALF {
        Some((start, CYCLE))
    } else {
        Some((start, size))
    }
}

/// rfc/tcp `DataWindowOk` and `SendSequenceOk` (RFC 9293 sections
/// 3.8.6.2.1 and 3.10.7.4): a segment deferred during a batch of arrivals
/// goes out when the batch ends, cut to the state then. Its text keeps only
/// the octets not yet acknowledged (from SND.UNA, `una`) that the peer's
/// window takes (below `right`, SND.UNA + SND.WND); its FIN stays only when
/// every octet before it stays and the FIN is not yet acknowledged. A
/// segment left with neither is dropped (answers false): the batch's
/// acknowledgment is then owed to the ACK timer the batch armed. A SYN
/// segment is released as it is. Positions are lifted from SND.NXT, `next`.
fn cut_released<B: AsRef<[u8]>>(s: &mut Raw<B>, una: u64, right: u64, next: u64) -> bool {
    if has(s.flags, flags::SYN) {
        return true;
    }
    let first = lift_seq(next, s.seq);
    let len = s.payload.len() as u64;
    let end = first + len;
    let low = max64(first, una);
    let high = min64(end, right);
    let kept = if low < high { high - low } else { 0 };
    let fin = has(s.flags, flags::FIN) & (high == end) & (una <= end);
    if (kept == 0) & !fin {
        return false;
    }
    if (low != first) | (kept != len) {
        cut_payload(&mut s.payload, low - first, kept);
        s.seq = wire(low);
    }
    if !fin {
        s.flags &= !flags::FIN;
    }
    true
}

/// The `kept` octets of `payload` from `skip` on.
fn cut_payload<B: AsRef<[u8]>>(payload: &mut Payload<B>, skip: u64, kept: u64) {
    match payload {
        Payload::Sent { start, len } => {
            *start += skip;
            *len = kept;
        }
        Payload::Range(range) => {
            fictionet_core::Source::<u8>::skip(range, skip as usize);
            range.truncate(kept as usize);
        }
        Payload::Empty => {}
    }
    if kept == 0 {
        *payload = Payload::Empty;
    }
}

/// The octets `text` names in the send buffer `buffer`, written into its
/// packet after the room for the headers: it owns them from then on.
fn write_text<P: Packet, R: AsRef<[u8]> + AsMut<[u8]>>(buffer: &SendBuffer<R>, text: &mut Text<P>) {
    let taken = core::mem::replace(text, Text::Empty);
    *text = match taken {
        Text::Sent {
            start,
            len,
            room,
            packet,
        } => Text::Owned(written(buffer, start, len, room, packet)),
        other => other,
    };
}

/// The range of `packet` from `room` on, the `len` octets at `start` of the
/// send buffer `buffer` written there.
pub fn written<P: Packet, R: AsRef<[u8]> + AsMut<[u8]>>(
    buffer: &SendBuffer<R>,
    start: u64,
    len: u64,
    room: usize,
    mut packet: P,
) -> Piece<P> {
    let end = room + len as usize;
    let octets = packet.as_mut();
    if end <= octets.len() {
        buffer.fill(start, len, &mut octets[room..end]);
    }
    piece_of(packet, room, end)
}

/// Adds `block` to the first `len` of `out` unless it is there or `out`
/// holds `count`. Returns the new length.
fn add_block(out: &mut [(u64, u64); 4], len: usize, count: usize, block: (u64, u64)) -> usize {
    if len >= count {
        return len;
    }
    if len >= 4 {
        return len;
    }
    let mut i = 0;
    while i < len {
        if (out[i].0 == block.0) & (out[i].1 == block.1) {
            return len;
        }
        i += 1;
    }
    out[len] = block;
    len + 1
}

/// RFC 2018 section 4 (`reportBlocks`'s `recent`): for each block reported
/// last time, in order, the held run that contains it is added to the
/// first `len` of `out`. Returns the new length.
fn add_history<R: AsRef<[u8]> + AsMut<[u8]>, V: AsRef<[u64]> + AsMut<[u64]>>(
    window: &Window<R, V>,
    t: &Tcb,
    floor: u64,
    limit: u64,
    count: usize,
    out: &mut [(u64, u64); 4],
    len: usize,
) -> usize {
    let mut len = len;
    let mut i = 0;
    while i < t.sack_history_len {
        match history_block(window, t.sack_history[i], floor, limit) {
            Some(block) => len = add_block(out, len, count, block),
            None => {}
        }
        i += 1;
    }
    len
}

/// The held run that contains the block `(left, right)` reported last time
/// and reaches its right end (`reportBlocks`'s `recent`).
fn history_block<R: AsRef<[u8]> + AsMut<[u8]>, V: AsRef<[u64]> + AsMut<[u64]>>(
    window: &Window<R, V>,
    old: (u64, u64),
    floor: u64,
    limit: u64,
) -> Option<(u64, u64)> {
    let (left, right) = old;
    match window.run_at(left, floor, limit) {
        Some(block) => {
            if right <= block.1 {
                Some(block)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The first half of `start_syn`: the state, the receive window, and what
/// an active open forgets of an earlier peer.
fn syn_state(t: &mut Tcb, passive: bool) {
    t.state = if passive {
        State::SynReceived
    } else {
        State::SynSent
    };
    t.passive = passive;
    if !passive {
        let shift = if t.scale_enabled {
            if t.offered_scale < 14 {
                t.offered_scale
            } else {
                14
            }
        } else {
            0
        };
        t.rcv_window = min64(t.receive_capacity, 65535u64 << shift);
    }
    if passive {
        t.last_ack_sent = t.rcv_next;
        t.max_rcv_right = t.rcv_next;
    } else {
        t.receive_scale = 0;
        t.send_scale = 0;
        t.ts_recent = None;
        t.last_ack_sent = RECEIVE_BASE;
        t.max_rcv_right = RECEIVE_BASE;
        t.snd_wl2 = 0;
        t.snd_wl1 = RECEIVE_BASE;
        t.peer_mss = None;
        t.snd_window = 0;
        t.max_window = 0;
        t.rcv_next = RECEIVE_BASE;
    }
    t.scaling &= passive;
    t.timestamps_active &= passive;
    t.ecn_active &= passive;
    t.echo_ce = false;
    t.cwr_pending = false;
    t.sack_peer &= passive;
    t.sack_reported = false;
    t.sack_cover = None;
    t.sack_history_len = 0;
    t.sack_trigger = None;
}

/// RFC 7323 sections 2.4 and 4.3: an ACK sent sets Last.ACK.sent and
/// raises the largest right edge announced.
fn record_ack(t: &mut Tcb, ack: u32, window: u16, syn: bool) {
    let at = lift_seq(t.rcv_next, ack);
    t.last_ack_sent = at;
    let shift = if syn { 0 } else { t.receive_scale };
    let right = at + ((window as u64) << shift);
    t.max_rcv_right = max64(t.max_rcv_right, right);
}

/// RFC 7323 section 5.4: a timestamp sent on a new clock tick restarts the
/// clock's sequence coordinate at the segment's sequence number.
fn record_clock(t: &mut Tcb, seq: u32, stamped: bool) {
    if stamped {
        let stamp = t.timestamp();
        if stamp != t.ts_last_sent {
            t.ts_clock_start = lift_signed(t.snd_next, seq);
        }
        t.ts_last_sent = stamp;
    }
}

/// RFC 2018 section 4: the SACK blocks of an ACK sent, kept for repetition.
fn record_sacks(t: &mut Tcb, o: &Options) {
    let mut i = 0usize;
    let count = o.sack_len as usize;
    while (i < count) & (i < 4) {
        let b = o.sack[i];
        t.sack_history[i] = (lift_seq(t.rcv_next, b.left), lift_seq(t.rcv_next, b.right));
        i += 1;
    }
    t.sack_history_len = if count < 4 { count } else { 4 };
}

/// The second half of `start_syn`: the send sequence from `iss`, the SYN's
/// timing, a fresh estimator and fresh congestion state.
fn syn_sequence(t: &mut Tcb, iss: u64, now: u64) {
    t.congestion_end = iss;
    t.snd_up = match t.snd_up {
        Some(up) => Some(sub0(up, t.snd_next) + iss + 1),
        None => None,
    };
    t.iss = iss;
    t.snd_una = iss;
    t.snd_next = iss + 1;
    t.last_sent_at = now;
    t.timing = Some(crate::control::Timed {
        start: iss,
        stop: iss + 1,
        sent_at: now,
    });
    t.syn_retransmitted = false;
    let fresh = Estimator::new(&t.rtt_config);
    t.rtt = fresh;
    t.congestion.ssthresh = LARGEST_WINDOW;
    t.congestion.duplicate_acks = 0;
    t.congestion.fast_recovery = false;
    t.congestion.timeout_recovery = false;
    t.congestion.limited_sent = 0;
    t.congestion.limited_allowance = 0;
    t.congestion.bytes_acked = 0;
    t.congestion.round_end = iss;
}
