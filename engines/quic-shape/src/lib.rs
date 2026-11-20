#![no_std]
// Explicit matches instead of `?`, `if let`, `Option::map` and `matches!`,
// nested ifs instead of `&&`, and explicit checks instead of
// `saturating_sub` are the shapes Aeneas translates without axioms or
// copied continuations.
#![allow(
    clippy::question_mark,
    clippy::collapsible_if,
    clippy::collapsible_else_if,
    clippy::needless_range_loop,
    clippy::too_many_arguments,
    clippy::manual_range_contains,
    clippy::single_match,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::implicit_saturating_sub,
    clippy::needless_match
)]
//! Storage and hot-path experiment for a QUIC connection. This is not a
//! QUIC engine: the decisions belong to the connection, stream and endpoint
//! specs (`QuicConnSpec`, `QuicStreamsSpec`). The types below are the state
//! such an engine keeps, and the paths it runs for every packet, written so
//! that Aeneas translates them: receive a 1-RTT packet, process an ACK
//! frame, and send a packet carrying STREAM data.
//!
//! Packet protection enters through one contract, `Aead`, which seals and
//! opens a payload in place and computes the header protection mask. The
//! `testing` module has a stand-in that is not cryptography.
//!
//! Every table has a fixed size. Peer input that would grow one is refused
//! at the protocol's own refusal point: ACK ranges past `ACK_RANGES` are
//! forgotten below a receive floor (RFC 9000 sections 12.3 and 13.2.3),
//! peer connection IDs past the advertised active_connection_id_limit are
//! CONNECTION_ID_LIMIT_ERROR (section 5.1.1), peer streams past the
//! advertised stream limits are STREAM_LIMIT_ERROR (section 4.6), and stream
//! bytes past the advertised flow control limits are FLOW_CONTROL_ERROR
//! (section 4.1). Sent-packet tracking is local: a send is refused while
//! the sent ring is full and its oldest record is still outstanding.

extern crate alloc;

use alloc::boxed::Box;

use fictionet_core::rtt::quic::{
    Ack as RttAck, Choice as RttChoice, Config as RttConfig, Confirmation, Keys as KeyWait,
    Packet as RttPacket, PeerValidation, Quic as Rtt, decode_ack_delay,
};
use fictionet_core::rtt::{TimerOutcome, quic::Space as RttSpace};
use fictionet_core::{Table, Time, TimerTable, serial};

mod recovery;
pub mod stream;

use stream::control::{Config as StreamConfig, Control, Parameters as StreamParameters, Receive};
use stream::{Direction, Openings, PeerAdmission};

pub use recovery::{RepairSent, StreamRecovery, StreamRecoverySink, StreamVerdict};
/// The send buffer limits `Config` names.
pub use stream::control::SendLimits;

/// RFC 9001 section 5.3: the tag of AES-GCM and ChaCha20-Poly1305.
pub const TAG: usize = 16;
/// RFC 9001 section 5.3: the AEAD nonce.
pub const NONCE: usize = 12;
/// RFC 9001 section 5.4.2: the header protection sample.
pub const SAMPLE: usize = 16;
/// RFC 9001 section 5.4.1: the mask octets header protection uses.
pub const MASK: usize = 5;
/// RFC 9000 section 17.2: the longest connection ID.
pub const CID: usize = 20;
/// RFC 9000 section 10.3: a stateless reset token.
pub const RESET_TOKEN: usize = 16;
/// Packets one space tracks between sending and acknowledgment or loss.
pub const SENT_SLOTS: usize = 128;
/// Status entries tested together by the recovery walks.
const RECOVERY_GROUP: usize = 8;
/// ACK ranges one space remembers about received packets.
pub const ACK_RANGES: usize = 32;
/// Rows of the stream table.
pub const STREAMS: usize = 16;
/// Rows of the peer connection ID table: the largest
/// active_connection_id_limit this endpoint advertises.
pub const CIDS: usize = 8;
/// RFC 9000 section 5.1.2: retirements owed, at most twice the limit.
pub const RETIRE_QUEUE: usize = 16;
/// The rows of the timer table.
pub const TIMER_ROWS: usize = 3;
/// Timer row: loss detection or PTO (RFC 9002 section 6).
pub const LOSS_TIMER: usize = 0;
/// Timer row: an owed acknowledgment (RFC 9000 section 13.2.1).
pub const ACK_TIMER: usize = 1;
/// Timer row: the idle timeout (RFC 9000 section 10.1), and in Draining
/// the end of the drain period (section 10.2.2).
pub const IDLE_TIMER: usize = 2;
/// RFC 9000 section 12.3: packet numbers stay below 2^62.
pub const PN_LIMIT: u64 = 4611686018427387904;
/// The largest STREAM frame header: type and three 8-octet varints.
pub const STREAM_OVERHEAD: usize = 25;
/// A sent packet that carries no stream data.
pub const NO_STREAM: u64 = u64::MAX;

/// `QuicConnSpec.State`, in the same order.
pub enum State {
    Handshaking,
    Active,
    Confirmed,
    Closing,
    Draining,
    Closed,
}

/// RFC 9000 section 2.1: the role fixes stream ID bit 0. It is core's role,
/// which RFC 9002's recovery reads too.
pub use fictionet_core::rtt::quic::Role;

/// An AEAD and header protection cipher keyed for one direction. The
/// contract, for the packet layout `header || payload || tag` held in
/// `packet`, with `header` octets of header: `seal` encrypts the `payload`
/// octets in place, authenticating the header as additional data, and
/// writes the `TAG` octets after them; `open` checks that tag and, only
/// when it holds, decrypts the payload in place. Neither touches other
/// octets. `seal` returns false when the cipher fails (RFC 9001 section
/// 5.3); the packet octets are then unspecified. `mask` is the RFC 9001
/// section 5.4 mask of a sample.
pub trait Aead {
    fn seal(&self, nonce: &[u8; NONCE], packet: &mut [u8], header: usize, payload: usize) -> bool;
    fn open(&self, nonce: &[u8; NONCE], packet: &mut [u8], header: usize, payload: usize) -> bool;
    fn mask(&self, sample: &[u8; SAMPLE]) -> [u8; MASK];
}

/// RFC 9001 sections 5 and 6.6: one direction's keys, the packets they
/// protected, and the confidentiality limit at which they stop.
pub struct Keys<A> {
    pub aead: A,
    pub iv: [u8; NONCE],
    pub packets: u64,
    pub limit: u64,
}

/// RFC 9001 section 5.3: the nonce is the IV with the packet number,
/// left-padded to the IV length, XORed into its end (core's `xor_nonce`).
pub fn nonce(iv: &[u8; NONCE], number: u64) -> [u8; NONCE] {
    let mut out = [0; NONCE];
    fictionet_core::crypto::xor_nonce(iv, number, &mut out);
    out
}

/// RFC 9001 section 5.4.2: the sample starts four octets after the start
/// of the Packet Number field. The caller has checked
/// `pn_offset + 4 + SAMPLE <= packet.len()`.
pub fn header_sample(packet: &[u8], pn_offset: usize) -> [u8; SAMPLE] {
    let mut sample = [0u8; SAMPLE];
    let mut i = 0;
    while i < SAMPLE {
        sample[i] = packet[pn_offset + 4 + i];
        i += 1;
    }
    sample
}

/// What removing header protection from a short header reveals.
pub struct Unprotected {
    pub octets: usize,
    pub truncated: u64,
    pub key_phase: bool,
    pub reserved: u8,
}

/// RFC 9001 section 5.4.1: unmask the low five bits of the first octet,
/// read the packet number length from them, and unmask that many packet
/// number octets. The caller has checked the sample is complete.
pub fn remove_header_protection<A: Aead>(
    aead: &A,
    packet: &mut [u8],
    pn_offset: usize,
) -> Unprotected {
    let sample = header_sample(packet, pn_offset);
    let mask = aead.mask(&sample);
    packet[0] ^= mask[0] & 0x1f;
    let first = packet[0];
    let octets = (first & 0x03) as usize + 1;
    let mut truncated = 0u64;
    let mut i = 0;
    while i < octets {
        packet[pn_offset + i] ^= mask[1 + i];
        truncated = (truncated << 8) | packet[pn_offset + i] as u64;
        i += 1;
    }
    Unprotected {
        octets,
        truncated,
        key_phase: first & 0x04 != 0,
        reserved: first & 0x18,
    }
}

/// RFC 9001 section 5.4.1: mask the low five bits of the first octet and
/// the `octets` packet number octets, after the payload is sealed.
pub fn apply_header_protection<A: Aead>(
    aead: &A,
    packet: &mut [u8],
    pn_offset: usize,
    octets: usize,
) {
    let sample = header_sample(packet, pn_offset);
    let mask = aead.mask(&sample);
    packet[0] ^= mask[0] & 0x1f;
    let mut i = 0;
    while i < octets {
        packet[pn_offset + i] ^= mask[1 + i];
        i += 1;
    }
}

/// RFC 9000 section 16: the variable-length integer at `at`, with the
/// position after it.
pub fn read_varint(buf: &[u8], at: usize) -> Option<(u64, usize)> {
    if at >= buf.len() {
        return None;
    }
    let first = buf[at];
    let length = 1usize << (first >> 6);
    if length > buf.len() - at {
        return None;
    }
    let mut value = (first & 0x3f) as u64;
    let mut i = 1;
    while i < length {
        value = (value << 8) | buf[at + i] as u64;
        i += 1;
    }
    Some((value, at + length))
}

/// RFC 9000 section 16: the shortest encoding of `value`, which is below 2^62.
pub fn varint_len(value: u64) -> usize {
    if value < 64 {
        1
    } else if value < 16384 {
        2
    } else if value < 1073741824 {
        4
    } else {
        8
    }
}

/// Writes the shortest encoding of `value` (below 2^62) at `at` and
/// returns the position after it. The caller has checked the room.
pub fn write_varint(buf: &mut [u8], at: usize, value: u64) -> usize {
    let length = varint_len(value);
    let tag: u8 = if length == 1 {
        0
    } else if length == 2 {
        0x40
    } else if length == 4 {
        0x80
    } else {
        0xc0
    };
    let mut i = 0;
    while i < length {
        let shift = 8 * (length - 1 - i);
        buf[at + i] = (value >> shift) as u8;
        i += 1;
    }
    buf[at] |= tag;
    at + length
}

/// RFC 9000 section 17.1 and Appendix A.3, through core's shared decoder
/// (`SerialArithmetic.Quic.decode`): `largest` is the largest packet number
/// successfully processed in the space.
pub fn decode_number(largest: Option<u64>, octets: usize, truncated: u64) -> Option<u64> {
    serial::quic_decode(largest, octets as u64, truncated)
}

/// RFC 9000 section 17.1 and Appendix A.2: the fewest octets that
/// represent more than twice the distance from the largest acknowledged
/// packet number, or the whole number before any acknowledgment. Zero when
/// four octets do not suffice.
pub fn packet_number_octets(acked: bool, largest_acked: u64, number: u64) -> usize {
    let mut octets = 1usize;
    while octets <= 4 {
        let window = 1u64 << (8 * octets);
        if fits_window(acked, largest_acked, number, window) {
            return octets;
        }
        octets += 1;
    }
    0
}

fn fits_window(acked: bool, largest_acked: u64, number: u64, window: u64) -> bool {
    if acked {
        if largest_acked < number {
            return 2 * (number - largest_acked) < window;
        }
        return false;
    }
    number < window
}

/// What processing a packet's frames found.
#[derive(Clone, Copy)]
pub struct Summary {
    pub eliciting: bool,
    pub stream_bytes: u64,
    /// Sent packets newly acknowledged.
    pub acked: u64,
    /// Whether the last ACK frame newly acknowledged an ack-eliciting packet
    /// (RFC 9002 section 5.1). The frame walk clears it before each ACK frame,
    /// so it is exact per frame and needs no counter.
    pub newly_eliciting: bool,
    /// The packet number most recently acknowledged for the first time,
    /// meaningful once `acked` is nonzero.
    pub newly: u64,
    /// Sent packets declared lost.
    pub lost: u64,
    /// Sent-packet rows the ACK and loss walks looked at (RFC 9000 section
    /// 21.9: the cost of processing, relative to progress).
    pub visited: u64,
    /// ACK ranges read.
    pub ranges: u64,
}

impl Summary {
    pub fn new() -> Self {
        Self {
            eliciting: false,
            stream_bytes: 0,
            acked: 0,
            newly_eliciting: false,
            newly: 0,
            lost: 0,
            visited: 0,
            ranges: 0,
        }
    }
}

impl Default for Summary {
    fn default() -> Self {
        Self::new()
    }
}

/// The STREAM range and FIN carried by one packet, before packet overhead.
struct SentStream {
    row: u64,
    offset: u64,
    length_bytes: u64,
    fin: bool,
}

struct ShortPacket {
    number: u64,
    pn_offset: usize,
    pn_bytes: usize,
    header_bytes: usize,
    stream_budget_bytes: usize,
}

/// What one well-formed ACK frame decoded to, after its ranges were marked.
struct AckRead {
    /// The position after the frame.
    end: usize,
    /// The Largest Acknowledged field.
    largest: u64,
    /// The ACK Delay field, before scaling.
    delay: u64,
    /// The send time of the largest acknowledged packet when this frame
    /// acknowledged it for the first time (RFC 9002 section 5.1).
    fresh_largest: Option<u64>,
}

/// The facts an ACK frame's recovery update reads (RFC 9002 sections 5.3
/// and 6.2.1, Appendix A.7): the clock, and the peer's ACK delay encoding.
pub struct AckContext {
    pub now_ms: u64,
    /// The peer's ack_delay_exponent (RFC 9000 section 18.2).
    pub ack_delay_exponent: u8,
    /// The peer's max_ack_delay in milliseconds.
    pub peer_max_ack_delay: u64,
    /// Whether the handshake is confirmed (RFC 9001 section 4.1.2).
    pub confirmation: Confirmation,
    pub role: Role,
    /// Whether a client knows the server validated its address (RFC 9002
    /// Appendix A.8, PeerCompletedAddressValidation).
    pub peer_validation: PeerValidation,
}

/// RFC 9002 sections 5 and 6.2: the RTT estimates with the PTO backoff
/// (core's `Quic`), and when the PTO timer was last set. A packet's frame
/// walk updates a copy, kept only if every frame is accepted.
#[derive(Clone, Copy)]
pub struct Recovery {
    pub rtt: Rtt,
    /// The `timerSet` of the connection spec: when the loss detection timer
    /// was last set by a send, an ACK that newly acknowledged a packet, or a
    /// loss.
    pub timer_set: u64,
}

/// RFC 9002 sections 6.1.1 and 6.1.2: nine eighths of the larger of the
/// latest and smoothed RTT, at least one millisecond (`LossDelay`). The
/// eighth is rounded up, so the delay in whole milliseconds is never below
/// nine eighths of the RTT.
pub fn rtt_loss_delay(rtt: &Rtt) -> u64 {
    let smoothed = rtt.smoothed_rtt();
    let larger = match rtt.latest_rtt() {
        Some(latest) => {
            if latest > smoothed {
                latest
            } else {
                smoothed
            }
        }
        None => smoothed,
    };
    let delay = larger.saturating_add(larger.div_ceil(8));
    if delay == 0 { 1 } else { delay }
}

/// RFC 9002 sections 5.1 to 5.3 and 6.2.1, Appendix A.7 (OnAckReceived),
/// the connection spec's `AckRecovery`: after an ACK frame whose ranges are
/// marked, take an RTT sample if the frame newly acknowledged its largest
/// packet and an ack-eliciting one, and if it newly acknowledged anything,
/// set the timer again and reset the backoff unless the client is unsure
/// that the server validated its address. `before` is the walk's summary
/// before the frame.
fn ack_recovery(
    recovery: &mut Recovery,
    space: &PacketSpace,
    read: &AckRead,
    before: &Summary,
    after: &Summary,
    timing: &AckContext,
) {
    if after.acked == before.acked {
        return;
    }
    let (number, sent_at) = match read.fresh_largest {
        Some(sent_at) => (read.largest, sent_at),
        None => (after.newly, space.sent_time[space.slot(after.newly)]),
    };
    let mut newly: Table<u64, RttPacket, 1> = Table::new();
    // A one-row table always has room.
    let _ = newly.insert(
        number,
        RttPacket {
            path: 0,
            sent_at,
            eliciting: after.newly_eliciting,
        },
    );
    // `Connection::new` refuses an exponent above 20 and a varint is below
    // 2^62, so the decode always succeeds.
    let delay = match decode_ack_delay(timing.ack_delay_exponent, read.delay) {
        Some(delay) => delay,
        None => return,
    };
    let ack = RttAck {
        space: RttSpace::Application,
        path: 0,
        largest: read.largest,
        newly: &newly,
        received_at: timing.now_ms,
        processed_at: timing.now_ms,
        keys: KeyWait::Available,
        confirmation: timing.confirmation,
        delay,
        max_ack_delay: timing.peer_max_ack_delay,
        role: timing.role,
        peer_validation: timing.peer_validation,
    };
    let choice = RttChoice {
        ignore_initial_delay: false,
        skip_undercut: false,
    };
    recovery.rtt = Rtt::receive(recovery.rtt, &choice, &ack);
    recovery.timer_set = timing.now_ms;
}

/// RFC 9000 section 12.3 and RFC 9002 section 2: one packet number space.
/// Sent packets live in a ring in packet number order: the packet numbered
/// `base + i` is in row `(head + i) % SENT_SLOTS` for `i < len`, and
/// `base + len = next`. Received packets are remembered as ACK ranges,
/// highest first, with gaps between them, and every number below
/// `receive_floor` is treated as already processed.
#[derive(Clone, Copy)]
pub struct PacketSpace {
    pub next: u64,
    pub largest_acked: u64,
    pub acked_any: bool,
    pub base: u64,
    pub head: usize,
    pub len: usize,
    pub sent_time: [u64; SENT_SLOTS],
    pub sent_bytes: [u64; SENT_SLOTS],
    /// In flight and neither acknowledged nor declared lost.
    pub sent_outstanding: [bool; SENT_SLOTS],
    pub sent_eliciting: [bool; SENT_SLOTS],
    /// The stream row whose data the packet carried, or `NO_STREAM`.
    pub sent_stream: [u64; SENT_SLOTS],
    pub sent_offset: [u64; SENT_SLOTS],
    /// STREAM payload lengths, excluding frame headers, packet headers and padding.
    pub sent_stream_bytes: [u64; SENT_SLOTS],
    pub in_flight: u64,
    pub largest_received: u64,
    pub received_any: bool,
    pub receive_floor: u64,
    pub range_low: [u64; ACK_RANGES],
    pub range_high: [u64; ACK_RANGES],
    pub ranges: usize,
    pub ack_owed: bool,
    /// Highest ack-eliciting receipt, or `PN_LIMIT` before any.
    pub largest_eliciting: u64,
    /// Packet slots containing a STREAM FIN.
    pub sent_fin: [bool; SENT_SLOTS],
    pub sent_acknowledged: [bool; SENT_SLOTS],
    fin_packets: usize,
    loss_time_ms: Option<u64>,
}

impl PacketSpace {
    pub fn new() -> Self {
        Self {
            next: 0,
            largest_acked: 0,
            acked_any: false,
            base: 0,
            head: 0,
            len: 0,
            sent_time: [0; SENT_SLOTS],
            sent_bytes: [0; SENT_SLOTS],
            sent_outstanding: [false; SENT_SLOTS],
            sent_eliciting: [false; SENT_SLOTS],
            sent_stream: [0; SENT_SLOTS],
            sent_offset: [0; SENT_SLOTS],
            sent_stream_bytes: [0; SENT_SLOTS],
            in_flight: 0,
            largest_received: 0,
            received_any: false,
            receive_floor: 0,
            range_low: [0; ACK_RANGES],
            range_high: [0; ACK_RANGES],
            ranges: 0,
            ack_owed: false,
            largest_eliciting: PN_LIMIT,
            sent_fin: [false; SENT_SLOTS],
            sent_acknowledged: [false; SENT_SLOTS],
            fin_packets: 0,
            loss_time_ms: None,
        }
    }

    /// The largest packet number processed, for decoding.
    pub fn largest(&self) -> Option<u64> {
        if self.received_any {
            Some(self.largest_received)
        } else {
            None
        }
    }

    /// The ring row of a tracked packet number.
    pub fn slot(&self, number: u64) -> usize {
        (self.head + (number - self.base) as usize) % SENT_SLOTS
    }

    /// Whether a send has room in the ring and a packet number left.
    pub fn can_send(&self) -> bool {
        if self.len >= SENT_SLOTS {
            return false;
        }
        self.next < PN_LIMIT - 1
    }

    /// Whether a protected send can record its packet, reclaiming the
    /// oldest settled record on success if all slots are in use.
    fn can_track(&self) -> bool {
        if self.len < SENT_SLOTS {
            return self.can_send();
        }
        if self.sent_outstanding[self.head] {
            return false;
        }
        self.next < PN_LIMIT - 1
    }

    fn fits_flight(&self, bytes: u64) -> bool {
        bytes <= u64::MAX - self.in_flight
    }

    /// RFC 9000 section 12.3: takes the next packet number and tracks the
    /// packet when its number, slot and flight charge fit. Refusal leaves
    /// all records unchanged. The raw record has no STREAM payload or FIN.
    pub fn record_sent(&mut self, time: u64, bytes: u64, stream: u64, offset: u64) -> Option<u64> {
        if !self.can_send() {
            return None;
        }
        if !self.fits_flight(bytes) {
            return None;
        }
        let number = self.record_packet(
            time,
            bytes,
            &SentStream {
                row: stream,
                offset,
                length_bytes: 0,
                fin: false,
            },
        );
        Some(number)
    }

    fn record_packet(&mut self, time: u64, packet_bytes: u64, stream: &SentStream) -> u64 {
        let row = (self.head + self.len) % SENT_SLOTS;
        self.sent_time[row] = time;
        self.sent_bytes[row] = packet_bytes;
        self.sent_outstanding[row] = true;
        self.sent_eliciting[row] = true;
        self.sent_stream[row] = stream.row;
        self.sent_offset[row] = stream.offset;
        self.sent_stream_bytes[row] = stream.length_bytes;
        self.sent_fin[row] = stream.fin;
        self.sent_acknowledged[row] = false;
        if stream.fin {
            self.fin_packets += 1;
        }
        self.len += 1;
        let number = self.next;
        self.next = number + 1;
        self.in_flight += packet_bytes;
        number
    }

    fn release(&mut self, bytes: u64) {
        if self.in_flight >= bytes {
            self.in_flight -= bytes;
        } else {
            self.in_flight = 0;
        }
    }

    /// RFC 9000 section 13.1: marks every tracked packet numbered from
    /// `low` to `high` acknowledged. Numbers outside the ring are already
    /// retired or were never sent; the caller rejected the latter.
    pub fn mark_range(&mut self, low: u64, high: u64, summary: &mut Summary) {
        if self.len == 0 {
            return;
        }
        let last = self.base + self.len as u64 - 1;
        if low > last {
            return;
        }
        if high < self.base {
            return;
        }
        let mut number = if low < self.base { self.base } else { low };
        let top = if high > last { last } else { high };
        while number <= top {
            self.acknowledge(number, summary);
            number += 1;
        }
    }

    fn acknowledge(&mut self, number: u64, summary: &mut Summary) {
        let row = self.slot(number);
        summary.visited += 1;
        if self.sent_acknowledged[row] {
            return;
        }
        self.sent_acknowledged[row] = true;
        summary.acked += 1;
        summary.newly = number;
        if self.sent_eliciting[row] {
            summary.newly_eliciting = true;
        }
        if self.sent_outstanding[row] {
            self.sent_outstanding[row] = false;
            let bytes = self.sent_bytes[row];
            self.release(bytes);
        }
    }

    /// RFC 9000 section 19.3 and RFC 9002 section 6.1: reads an ACK frame
    /// from `at` (after its type), acknowledges what it covers, declares
    /// losses and retires the acknowledged prefix. Returns the position after it.
    pub fn read_ack(
        &mut self,
        streams: &mut Streams,
        payload: &[u8],
        at: usize,
        ecn: bool,
        now: u64,
        loss_delay: u64,
        summary: &mut Summary,
    ) -> Result<usize, Error> {
        let read = match self.read_ack_frame(streams, payload, at, ecn, summary) {
            Ok(read) => read,
            Err(error) => return Err(error),
        };
        self.detect_lost(streams, now, loss_delay, summary);
        self.retire();
        Ok(read.end)
    }

    /// The send time of `number` if it is tracked and not yet acknowledged.
    fn unacknowledged_sent_at(&self, number: u64) -> Option<u64> {
        if number < self.base {
            return None;
        }
        if number - self.base >= self.len as u64 {
            return None;
        }
        let row = self.slot(number);
        if self.sent_acknowledged[row] {
            return None;
        }
        Some(self.sent_time[row])
    }

    /// Decodes and validates one ACK frame, marks what it covers and
    /// settles acknowledged FINs. Loss detection is the caller's, after
    /// the recovery update (RFC 9002 Appendix A.7).
    fn read_ack_frame(
        &mut self,
        streams: &mut Streams,
        payload: &[u8],
        at: usize,
        ecn: bool,
        summary: &mut Summary,
    ) -> Result<AckRead, Error> {
        let (largest, at) = match read_varint(payload, at) {
            Some(v) => v,
            None => return Err(Error::FrameEncoding),
        };
        let (delay, at) = match read_varint(payload, at) {
            Some(v) => v,
            None => return Err(Error::FrameEncoding),
        };
        let (count, at) = match read_varint(payload, at) {
            Some(v) => v,
            None => return Err(Error::FrameEncoding),
        };
        let (first, at) = match read_varint(payload, at) {
            Some(v) => v,
            None => return Err(Error::FrameEncoding),
        };
        if first > largest {
            return Err(Error::FrameEncoding);
        }
        let ranges_end = match validate_ack_ranges(payload, at, largest - first, count) {
            Some(end) => end,
            None => return Err(Error::FrameEncoding),
        };
        let frame_end = match skip_ecn(payload, ranges_end, ecn) {
            Some(end) => end,
            None => return Err(Error::FrameEncoding),
        };
        // RFC 9000 sections 13.1 and 19.3.1: check for an unsent packet
        // once the ACK is well formed.
        if largest >= self.next {
            return Err(Error::ProtocolViolation);
        }
        let fresh_largest = self.unacknowledged_sent_at(largest);
        match self.read_ranges(payload, at, largest - first, largest, count, summary) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }
        self.note_largest_acked(largest);
        self.acknowledge_fins(streams, summary);
        Ok(AckRead {
            end: frame_end,
            largest,
            delay,
            fresh_largest,
        })
    }

    fn acknowledge_fins(&self, streams: &mut Streams, summary: &mut Summary) {
        if self.fin_packets == 0 {
            return;
        }
        let mut i = 0;
        while i < self.len {
            let row = (self.head + i) % SENT_SLOTS;
            if self.sent_fin[row] & self.sent_acknowledged[row] {
                streams.acknowledge_fin(self.sent_stream[row] as usize);
            }
            summary.visited += 1;
            i += 1;
        }
    }

    /// RFC 9000 section 19.3.1: the first range, then `count` more, each
    /// below the previous one; an underflow is FRAME_ENCODING_ERROR.
    fn read_ranges(
        &mut self,
        payload: &[u8],
        at: usize,
        low: u64,
        high: u64,
        count: u64,
        summary: &mut Summary,
    ) -> Result<usize, Error> {
        self.mark_range(low, high, summary);
        summary.ranges += 1;
        let mut low = low;
        let mut at = at;
        let mut remaining = count;
        while remaining > 0 {
            let (gap, after_gap) = match read_varint(payload, at) {
                Some(v) => v,
                None => return Err(Error::FrameEncoding),
            };
            let (length, after_length) = match read_varint(payload, after_gap) {
                Some(v) => v,
                None => return Err(Error::FrameEncoding),
            };
            if gap + 2 > low {
                return Err(Error::FrameEncoding);
            }
            let top = low - gap - 2;
            if length > top {
                return Err(Error::FrameEncoding);
            }
            low = top - length;
            self.mark_range(low, top, summary);
            summary.ranges += 1;
            at = after_length;
            remaining -= 1;
        }
        Ok(at)
    }

    fn note_largest_acked(&mut self, largest: u64) {
        if self.acked_any {
            if largest > self.largest_acked {
                self.largest_acked = largest;
            }
        } else {
            self.acked_any = true;
            self.largest_acked = largest;
        }
    }

    /// RFC 9002 section 6.1: an outstanding packet below the largest
    /// acknowledged one is lost three packets below it, or once it was sent
    /// `loss_delay` before now. Its stream data is queued again.
    pub fn detect_lost(
        &mut self,
        streams: &mut Streams,
        now: u64,
        loss_delay: u64,
        summary: &mut Summary,
    ) {
        self.loss_time_ms = None;
        if !self.acked_any {
            return;
        }
        let mut i = 0;
        while i < self.len {
            let number = self.base + i as u64;
            if number >= self.largest_acked {
                return;
            }
            let row = (self.head + i) % SENT_SLOTS;
            if self.sent_outstanding[row] {
                if self.lost_by(row, number, now, loss_delay) {
                    self.lose(row, streams);
                    summary.lost += 1;
                } else {
                    self.remember_loss_time(row, loss_delay);
                }
            } else if self.settled_loss_group(i, number, row) {
                summary.visited += RECOVERY_GROUP as u64;
                i += RECOVERY_GROUP;
                continue;
            }
            summary.visited += 1;
            i += 1;
        }
    }

    /// RFC 9002 Appendix A.9: remember the earliest time threshold among
    /// outstanding packets preceding the greatest ACK.
    fn remember_loss_time(&mut self, row: usize, loss_delay_ms: u64) {
        let sent_ms = self.sent_time[row];
        if loss_delay_ms > u64::MAX - sent_ms {
            return;
        }
        let deadline_ms = sent_ms + loss_delay_ms;
        if let Some(previous_ms) = self.loss_time_ms {
            if previous_ms <= deadline_ms {
                return;
            }
        }
        self.loss_time_ms = Some(deadline_ms);
    }

    /// The most recent send in this spike elicited an ACK. When bytes are
    /// in flight, prefix retirement necessarily leaves its ring row intact,
    /// even if that particular packet has already been acknowledged.
    fn last_eliciting_sent_ms(&self) -> Option<u64> {
        if self.len == 0 {
            return None;
        }
        let row = (self.head + self.len - 1) % SENT_SLOTS;
        Some(self.sent_time[row])
    }

    /// The current row is settled. Skip a contiguous group only if every
    /// other row is settled and its number precedes the largest ACK.
    fn settled_loss_group(&self, position: usize, number: u64, row: usize) -> bool {
        if number + RECOVERY_GROUP as u64 > self.largest_acked {
            return false;
        }
        if self.len - position < RECOVERY_GROUP {
            return false;
        }
        if row > SENT_SLOTS - RECOVERY_GROUP {
            return false;
        }
        let active = self.sent_outstanding[row + 1]
            | self.sent_outstanding[row + 2]
            | self.sent_outstanding[row + 3]
            | self.sent_outstanding[row + 4]
            | self.sent_outstanding[row + 5]
            | self.sent_outstanding[row + 6]
            | self.sent_outstanding[row + 7];
        if active {
            return false;
        }
        true
    }

    fn lost_by(&self, row: usize, number: u64, now: u64, loss_delay: u64) -> bool {
        if number + 3 <= self.largest_acked {
            return true;
        }
        if now < loss_delay {
            return false;
        }
        self.sent_time[row] <= now - loss_delay
    }

    fn lose(&mut self, row: usize, streams: &mut Streams) {
        self.sent_outstanding[row] = false;
        let bytes = self.sent_bytes[row];
        self.release(bytes);
        let stream = self.sent_stream[row];
        if stream < STREAMS as u64 {
            if self.sent_fin[row] {
                streams.lose_fin(stream as usize);
            }
        }
    }

    /// Drops the acknowledged prefix. A lost record remains eligible for
    /// late ACKs until its slot is needed by a successful protected send.
    pub fn retire(&mut self) {
        while self.len > 0 {
            if !self.sent_acknowledged[self.head] {
                return;
            }
            self.remove_head();
        }
    }

    fn remove_head(&mut self) {
        if self.sent_fin[self.head] {
            self.fin_packets -= 1;
        }
        self.head = (self.head + 1) % SENT_SLOTS;
        self.base += 1;
        self.len -= 1;
    }

    /// Called after successful sealing and before writing the new record.
    /// The send guard established that a full ring's head is settled.
    /// A loss verdict has already been delivered by the owned receive path.
    fn reclaim_for_send(&mut self) {
        if self.len == SENT_SLOTS {
            self.remove_head();
        }
    }

    /// RFC 9000 section 12.3: a packet number at or below the floor, or in
    /// a remembered range, was processed (or may have been).
    pub fn is_duplicate(&self, number: u64) -> bool {
        if number < self.receive_floor {
            return true;
        }
        let mut i = 0;
        while i < self.ranges {
            if self.range_low[i] <= number {
                if number <= self.range_high[i] {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// The first range wholly below `number`, or `ranges` if none.
    fn range_below(&self, number: u64) -> usize {
        let mut i = 0;
        while i < self.ranges {
            if self.range_high[i] < number {
                return i;
            }
            i += 1;
        }
        self.ranges
    }

    /// RFC 9000 sections 13.2.1 and 13.2.2: the second outstanding
    /// eliciting packet, reordered data, an unfilled gap, or a CE mark.
    fn immediate_ack(&self, number: u64, congestion_experienced: bool) -> bool {
        if self.ack_owed | congestion_experienced {
            return true;
        }
        let highest = self.largest_eliciting;
        if highest == PN_LIMIT {
            return false;
        }
        if number < highest {
            return true;
        }
        let start = (highest + 1).max(self.receive_floor);
        if start >= number {
            return false;
        }
        let at = self.range_below(number - 1);
        if at == 0 {
            return true;
        }
        self.range_low[at - 1] > start
    }

    fn joins_above(&self, at: usize, number: u64) -> bool {
        if at == 0 {
            return false;
        }
        self.range_low[at - 1] == number + 1
    }

    fn joins_below(&self, at: usize, number: u64) -> bool {
        if at >= self.ranges {
            return false;
        }
        self.range_high[at] + 1 == number
    }

    fn remove_range(&mut self, at: usize) {
        let mut i = at;
        while i + 1 < self.ranges {
            self.range_low[i] = self.range_low[i + 1];
            self.range_high[i] = self.range_high[i + 1];
            i += 1;
        }
        self.ranges -= 1;
    }

    /// RFC 9000 section 13.2.3: with every row in use, the lowest range is
    /// forgotten and the floor raised above it, so its numbers stay
    /// treated as processed.
    fn insert_range(&mut self, at: usize, number: u64) {
        if self.make_room(at) {
            self.shift_in(at, number);
        }
    }

    /// Frees the last row when every row is in use. Returns whether a range
    /// at `at` still belongs above the floor.
    fn make_room(&mut self, at: usize) -> bool {
        if self.ranges < ACK_RANGES {
            return true;
        }
        let last = ACK_RANGES - 1;
        self.receive_floor = self.range_high[last] + 1;
        self.ranges = last;
        at <= last
    }

    /// Moves the ranges from `at` down one row and puts `number` at `at`.
    fn shift_in(&mut self, at: usize, number: u64) {
        let mut i = self.ranges;
        while i > at {
            self.range_low[i] = self.range_low[i - 1];
            self.range_high[i] = self.range_high[i - 1];
            i -= 1;
        }
        self.range_low[at] = number;
        self.range_high[at] = number;
        self.ranges += 1;
    }

    /// RFC 9000 sections 13.1 and 13.2.3: remembers a processed packet
    /// number, which `is_duplicate` has rejected.
    pub fn record_received(&mut self, number: u64) {
        if self.received_any {
            if number > self.largest_received {
                self.largest_received = number;
            }
        } else {
            self.received_any = true;
            self.largest_received = number;
        }
        let at = self.range_below(number);
        let above = self.joins_above(at, number);
        let below = self.joins_below(at, number);
        if above {
            if below {
                self.range_low[at - 1] = self.range_low[at];
                self.remove_range(at);
            } else {
                self.range_low[at - 1] = number;
            }
        } else if below {
            self.range_high[at] = number;
        } else {
            self.insert_range(at, number);
        }
    }
}

impl Default for PacketSpace {
    fn default() -> Self {
        Self::new()
    }
}

/// Checks the variable-length tail before any sent-packet state is updated.
fn validate_ack_ranges(
    payload: &[u8],
    mut at: usize,
    mut low: u64,
    mut count: u64,
) -> Option<usize> {
    while count > 0 {
        let (gap, after_gap) = match read_varint(payload, at) {
            Some(v) => v,
            None => return None,
        };
        let (length, after_length) = match read_varint(payload, after_gap) {
            Some(v) => v,
            None => return None,
        };
        if gap + 2 > low {
            return None;
        }
        let high = low - gap - 2;
        if length > high {
            return None;
        }
        low = high - length;
        at = after_length;
        count -= 1;
    }
    Some(at)
}

fn skip_ecn(payload: &[u8], at: usize, ecn: bool) -> Option<usize> {
    if !ecn {
        return Some(at);
    }
    let (_, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return None,
    };
    let (_, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return None,
    };
    match read_varint(payload, at) {
        Some((_, at)) => Some(at),
        None => None,
    }
}

/// RFC 9000 section 20.1: the connection errors these paths raise.
#[derive(Clone, Copy)]
pub enum Error {
    FrameEncoding,
    ProtocolViolation,
    FlowControl,
    StreamLimit,
    StreamState,
    FinalSize,
    ConnectionIdLimit,
    AeadLimitReached,
    /// INTERNAL_ERROR (0x01): this endpoint failed to seal a packet, or its
    /// stream table broke the invariant that every created name has a row.
    Internal,
}

/// Packets dropped without a connection error.
pub enum Discard {
    Short,
    LongHeader,
    FixedBit,
    UnknownConnectionId,
    NoKeys,
    KeyPhase,
    Number,
    Authentication,
    Duplicate,
    Closed,
    /// RFC 9000 sections 8.2.2 and 12.3: the packet's PATH_CHALLENGE frames
    /// would owe more than `PATH_RESPONSES` PATH_RESPONSE frames (the
    /// connection spec's `ReceiveFull`). Nothing in it is processed.
    Responses,
}

pub enum ReceiveError {
    Discard(Discard),
    Close(Error),
}

/// RFC 9000 sections 2 to 4: the stream table and flow control. Every
/// stream name below its type's mark in `control` has a row: a frame or a
/// local open that names a stream creates the rows of every lower name of
/// its type too (sections 2.1 and 3.2), and rows are never retired.
#[derive(Clone, Copy)]
pub struct Streams {
    pub id: [u64; STREAMS],
    pub open: [bool; STREAMS],
    /// The next fresh byte offset. Recovery leaves it in place.
    pub send_next: [u64; STREAMS],
    /// The highest offset ever sent; data below it is a retransmission.
    pub send_high: [u64; STREAMS],
    /// The peer's MAX_STREAM_DATA.
    pub send_max: [u64; STREAMS],
    /// The highest offset received.
    pub recv_high: [u64; STREAMS],
    /// The MAX_STREAM_DATA this endpoint advertised.
    pub recv_max: [u64; STREAMS],
    pub final_size: [u64; STREAMS],
    pub fin_known: [bool; STREAMS],
    /// RFC 9000 sections 3.2 and 19.4: the peer reset the receiving part;
    /// its final size is then `final_size`.
    pub recv_reset: [bool; STREAMS],
    /// RFC 9000 sections 3.5 and 19.5: a STOP_SENDING asked this endpoint to
    /// reset the sending part; the row owes a RESET_STREAM with
    /// `reset_code`, the code the STOP_SENDING carried.
    pub reset_owed: [bool; STREAMS],
    pub reset_code: [u64; STREAMS],
    /// The sum of `send_high`, against `control.peer_max_data()`.
    pub data_sent: u64,
    /// The sum of `recv_high`, against `control.local_max_data()`.
    pub data_received: u64,
    /// RFC 9000 sections 4.1, 4.6 and 18.2: the connection credit, the stream
    /// names of each type with their limits, and the initial stream limits.
    pub control: Control,
    /// Once a FIN is sent, `send_high` is also the immutable final size.
    pub send_fin_known: [bool; STREAMS],
    pub send_fin_pending: [bool; STREAMS],
    pub send_fin_acknowledged: [bool; STREAMS],
}

impl Streams {
    pub fn find(&self, id: u64) -> usize {
        let mut i = 0;
        while i < STREAMS {
            if self.open[i] {
                if self.id[i] == id {
                    return i;
                }
            }
            i += 1;
        }
        STREAMS
    }

    fn free_row(&self) -> usize {
        let mut i = 0;
        while i < STREAMS {
            if !self.open[i] {
                return i;
            }
            i += 1;
        }
        STREAMS
    }

    fn free_rows(&self) -> u64 {
        let mut count = 0;
        let mut i = 0;
        while i < STREAMS {
            if !self.open[i] {
                count += 1;
            }
            i += 1;
        }
        count
    }

    /// RFC 9000 section 18.2: a new stream starts with the initial limits
    /// of its type and initiator (`Control::initial_limits`).
    fn open_row(&mut self, row: usize, id: u64) {
        let limits = self.control.initial_limits(id);
        self.id[row] = id;
        self.open[row] = true;
        self.send_next[row] = 0;
        self.send_high[row] = 0;
        self.send_max[row] = limits.send;
        self.recv_high[row] = 0;
        self.recv_max[row] = limits.receive;
        self.final_size[row] = 0;
        self.fin_known[row] = false;
        self.recv_reset[row] = false;
        self.reset_owed[row] = false;
        self.reset_code[row] = 0;
    }

    /// RFC 9000 sections 2.1 and 3.2: commits the names of `opened` and
    /// gives each a row, lowest first, if there are rows for all of them.
    /// Returns the row of the last name, the one the frame or open named.
    fn open_names(&mut self, opened: &Openings) -> Option<usize> {
        let first = opened.first();
        let last = opened.last();
        if (last - first) / 4 + 1 > self.free_rows() {
            return None;
        }
        if !self.control.commit(opened) {
            return None;
        }
        let mut row = STREAMS;
        let mut id = first;
        while id <= last {
            row = self.free_row();
            self.open_row(row, id);
            id += 4;
        }
        Some(row)
    }

    /// RFC 9000 sections 2.1, 3.2, 4.6, 19.4, 19.5, 19.8, 19.10 and 19.13
    /// (the stream spec's `prepare`): the row of the stream a frame names,
    /// creating it and every lower name of its type if it is new. `sending`
    /// is true for frames about this endpoint's sending part. A peer stream
    /// at or past the advertised count is STREAM_LIMIT_ERROR; a local stream
    /// not opened, or the absent part of a unidirectional stream, is
    /// STREAM_STATE_ERROR. A name below its type's mark always has a row,
    /// and every peer name within the limits finds one (`open_local`), so
    /// INTERNAL_ERROR stands only for a broken table.
    fn row_for(&mut self, id: u64, sending: bool) -> Result<usize, Error> {
        match self.control.admit(id, sending) {
            PeerAdmission::Existing => {
                let row = self.find(id);
                if row < STREAMS {
                    Ok(row)
                } else {
                    Err(Error::Internal)
                }
            }
            PeerAdmission::New(opened) => match self.open_names(&opened) {
                Some(row) => Ok(row),
                None => Err(Error::Internal),
            },
            PeerAdmission::Encoding => Err(Error::FrameEncoding),
            PeerAdmission::StreamState => Err(Error::StreamState),
            PeerAdmission::StreamLimit => Err(Error::StreamLimit),
        }
    }

    /// The row of a stream whose receiving part a frame is about (STREAM,
    /// RESET_STREAM, STREAM_DATA_BLOCKED).
    pub fn row_for_receive(&mut self, id: u64) -> Result<usize, Error> {
        self.row_for(id, false)
    }

    /// The row of a stream whose sending part a frame is about
    /// (STOP_SENDING, MAX_STREAM_DATA).
    pub fn row_for_send(&mut self, id: u64) -> Result<usize, Error> {
        self.row_for(id, true)
    }

    /// RFC 9000 sections 2.1 and 4.6: opens stream `id`, which this endpoint
    /// initiates, and every unused lower name of its type, within the
    /// peer's stream limit. The rows left over must still hold every peer
    /// stream the peer may open under this endpoint's limits.
    pub fn open_local(&mut self, id: u64) -> Option<usize> {
        let opened = match self.control.prepare_open(id) {
            Some(opened) => opened,
            None => return None,
        };
        let needed = (opened.last() - opened.first()) / 4 + 1;
        if needed + self.control.peer_unused() > self.free_rows() {
            return None;
        }
        self.open_names(&opened)
    }

    /// RFC 9000 sections 4.5 and 19.8: a frame ending at `end` agrees with
    /// a known final size, and a FIN does not end below received data.
    fn final_size_ok(&self, row: usize, end: u64, fin: bool) -> bool {
        if self.fin_known[row] {
            if end > self.final_size[row] {
                return false;
            }
            if fin {
                return end == self.final_size[row];
            }
            return true;
        }
        if fin {
            return end >= self.recv_high[row];
        }
        true
    }

    /// RFC 9000 sections 4.1 and 4.5: accepts `length` octets at `offset`
    /// (with `offset + length < 2^62`), within the stream and connection
    /// limits. Returns how many octets extend the stream.
    pub fn receive_at(
        &mut self,
        row: usize,
        offset: u64,
        length: u64,
        fin: bool,
    ) -> Result<u64, Error> {
        let end = offset + length;
        if end > self.recv_max[row] {
            return Err(Error::FlowControl);
        }
        if !self.final_size_ok(row, end, fin) {
            return Err(Error::FinalSize);
        }
        let high = self.recv_high[row];
        let fresh = if end > high { end - high } else { 0 };
        if fresh > self.control.local_max_data() - self.data_received {
            return Err(Error::FlowControl);
        }
        self.recv_high[row] = high + fresh;
        self.data_received += fresh;
        if fin {
            self.fin_known[row] = true;
            self.final_size[row] = end;
        }
        Ok(fresh)
    }

    /// RFC 9000 section 4.1: how many of `available` octets at `send_next`
    /// fit the stream limit, the connection limit for new octets, and
    /// `room`.
    pub fn sendable(&self, row: usize, available: u64, room: u64) -> u64 {
        let credit = self.control.peer_max_data() - self.data_sent;
        let next = self.send_next[row];
        let mut end = next + available;
        if end > next + room {
            end = next + room;
        }
        if end > self.send_max[row] {
            end = self.send_max[row];
        }
        let high = self.send_high[row];
        if end > high + credit {
            end = high + credit;
        }
        if self.send_fin_known[row] {
            end = end.min(high);
        }
        if end > next { end - next } else { 0 }
    }

    fn carries_fin(&self, row: usize, take: u64, available: u64, finish: bool) -> bool {
        let end = self.send_next[row] + take;
        let high = self.send_high[row];
        if self.send_fin_known[row] {
            return self.send_fin_pending[row] & (end == high);
        }
        finish & (take == available) & (end >= high)
    }

    fn sent_fin(&mut self, row: usize) {
        self.send_fin_known[row] = true;
        self.send_fin_pending[row] = false;
    }

    fn acknowledge_fin(&mut self, row: usize) {
        self.send_fin_acknowledged[row] = true;
        self.send_fin_pending[row] = false;
    }

    fn lose_fin(&mut self, row: usize) {
        if !self.send_fin_acknowledged[row] {
            self.send_fin_pending[row] = true;
        }
    }

    /// Records `take` octets sent from `send_next`.
    pub fn advance(&mut self, row: usize, take: u64) {
        let end = self.send_next[row] + take;
        self.send_next[row] = end;
        if end > self.send_high[row] {
            self.data_sent += end - self.send_high[row];
            self.send_high[row] = end;
        }
    }

    /// RFC 9000 section 19.10: MAX_STREAM_DATA only raises the limit of the
    /// stream in `row`, whose sending part `row_for_send` admitted.
    pub fn raise_max_stream_data(&mut self, row: usize, maximum: u64) {
        if maximum > self.send_max[row] {
            self.send_max[row] = maximum;
        }
    }

    /// RFC 9000 sections 3.2, 4.5 and 19.4 (the stream spec's
    /// `receiveReset`): a RESET_STREAM states the final size of the
    /// receiving part in `row`. It is checked and charged as a STREAM frame
    /// with FIN ending there: above the stream limit or the connection
    /// credit is FLOW_CONTROL_ERROR, and a size that differs from a known
    /// one or ends below received data is FINAL_SIZE_ERROR. A repeat with
    /// the same size changes nothing.
    pub fn receive_reset(&mut self, row: usize, final_size: u64) -> Result<(), Error> {
        match self.receive_at(row, final_size, 0, true) {
            Ok(_) => {
                self.recv_reset[row] = true;
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    /// RFC 9000 section 3.5: a STOP_SENDING for the sending part in `row`
    /// owes a RESET_STREAM, unless the peer already acknowledged the FIN
    /// (Data Sent may defer the reset, Data Recvd needs none). The first
    /// STOP_SENDING's code is kept.
    pub fn stop_sending(&mut self, row: usize, code: u64) {
        if self.send_fin_acknowledged[row] {
            return;
        }
        if !self.reset_owed[row] {
            self.reset_owed[row] = true;
            self.reset_code[row] = code;
        }
    }
}

/// RFC 9000 section 5.1: the peer's connection IDs, at most
/// active_connection_id_limit of them active, and the retirements owed.
#[derive(Clone, Copy)]
pub struct PeerIds {
    pub used: [bool; CIDS],
    pub sequence: [u64; CIDS],
    pub length: [u8; CIDS],
    pub id: [[u8; CID]; CIDS],
    pub token: [[u8; RESET_TOKEN]; CIDS],
    pub retire_prior_to: u64,
    pub limit: usize,
    pub retire_queue: [u64; RETIRE_QUEUE],
    pub retiring: usize,
    /// Stable slot of the destination ID used on this path.
    pub selected: usize,
}

impl PeerIds {
    pub fn new(limit: usize) -> Self {
        Self {
            used: [false; CIDS],
            sequence: [0; CIDS],
            length: [0; CIDS],
            id: [[0; CID]; CIDS],
            token: [[0; RESET_TOKEN]; CIDS],
            retire_prior_to: 0,
            limit,
            retire_queue: [0; RETIRE_QUEUE],
            retiring: 0,
            selected: CIDS,
        }
    }

    fn with_initial(limit: usize, cid: &[u8; CID], len: usize) -> Self {
        let mut ids = Self::new(limit);
        ids.used[0] = true;
        ids.length[0] = len as u8;
        ids.id[0] = *cid;
        ids.selected = 0;
        ids
    }

    pub fn active(&self) -> usize {
        let mut count = 0;
        let mut i = 0;
        while i < CIDS {
            if self.used[i] {
                count += 1;
            }
            i += 1;
        }
        count
    }

    /// RFC 9000 section 5.1.2: a retirement owed; past twice the limit the
    /// endpoint closes with CONNECTION_ID_LIMIT_ERROR.
    fn owe_retirement(&mut self, sequence: u64) -> bool {
        let mut i = 0;
        while i < self.retiring {
            if self.retire_queue[i] == sequence {
                return true;
            }
            i += 1;
        }
        if self.retiring >= 2 * self.limit.min(CIDS) {
            return false;
        }
        self.retire_queue[self.retiring] = sequence;
        self.retiring += 1;
        true
    }

    fn retire_below(&mut self, prior: u64) -> bool {
        let mut i = 0;
        while i < CIDS {
            if self.used[i] {
                if self.sequence[i] < prior {
                    self.used[i] = false;
                    if i == self.selected {
                        self.selected = CIDS;
                    }
                    if !self.owe_retirement(self.sequence[i]) {
                        return false;
                    }
                }
            }
            i += 1;
        }
        if self.selected == CIDS {
            self.selected = self.first_used();
        }
        true
    }

    fn first_used(&self) -> usize {
        let mut row = 0;
        while row < CIDS {
            if self.used[row] {
                return row;
            }
            row += 1;
        }
        CIDS
    }

    fn holds(&self, sequence: u64) -> bool {
        let mut i = 0;
        while i < CIDS {
            if self.used[i] {
                if self.sequence[i] == sequence {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    fn free_row(&self) -> usize {
        let mut i = 0;
        while i < CIDS {
            if !self.used[i] {
                return i;
            }
            i += 1;
        }
        CIDS
    }

    /// RFC 9000 sections 5.1.1, 5.1.2 and 19.15: takes a NEW_CONNECTION_ID
    /// whose fields were checked (`1 <= cid.len() <= CID`, a token of
    /// `RESET_TOKEN` octets, `prior <= sequence`).
    pub fn add(
        &mut self,
        sequence: u64,
        prior: u64,
        cid: &[u8],
        token: &[u8],
    ) -> Result<(), Error> {
        if self.selected < CIDS {
            if self.length[self.selected] == 0 {
                return Err(Error::ProtocolViolation);
            }
        }
        if prior > self.retire_prior_to {
            self.retire_prior_to = prior;
            if !self.retire_below(prior) {
                return Err(Error::ConnectionIdLimit);
            }
        }
        if sequence < self.retire_prior_to {
            if !self.owe_retirement(sequence) {
                return Err(Error::ConnectionIdLimit);
            }
            return Ok(());
        }
        if self.holds(sequence) {
            return Ok(());
        }
        if self.active() >= self.limit {
            return Err(Error::ConnectionIdLimit);
        }
        let row = self.free_row();
        if row >= CIDS {
            return Err(Error::ConnectionIdLimit);
        }
        self.store(row, sequence, cid, token);
        if self.selected == CIDS {
            self.selected = row;
        }
        Ok(())
    }

    fn store(&mut self, row: usize, sequence: u64, cid: &[u8], token: &[u8]) {
        self.used[row] = true;
        self.sequence[row] = sequence;
        self.length[row] = cid.len() as u8;
        let mut i = 0;
        while i < cid.len() {
            self.id[row][i] = cid[i];
            i += 1;
        }
        let mut j = 0;
        while j < RESET_TOKEN {
            self.token[row][j] = token[j];
            j += 1;
        }
    }
}

/// The reads of a STREAM frame's optional fields.
fn read_optional(payload: &[u8], at: usize, present: bool) -> Option<(u64, usize)> {
    if !present {
        return Some((0, at));
    }
    read_varint(payload, at)
}

fn read_length(payload: &[u8], at: usize, present: bool) -> Option<(u64, usize)> {
    if !present {
        return Some(((payload.len() - at) as u64, at));
    }
    read_varint(payload, at)
}

/// RFC 9000 section 19.8: a STREAM frame from `at` (after its type).
fn read_stream(
    streams: &mut Streams,
    payload: &[u8],
    at: usize,
    kind: u8,
    summary: &mut Summary,
) -> Result<usize, Error> {
    let (id, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (offset, at) = match read_optional(payload, at, kind & 0x04 != 0) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (length, at) = match read_length(payload, at, kind & 0x02 != 0) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    if length > (payload.len() - at) as u64 {
        return Err(Error::FrameEncoding);
    }
    // RFC 9000 section 19.8: the largest offset stays below 2^62.
    if offset + length >= PN_LIMIT {
        return Err(Error::FrameEncoding);
    }
    let row = match streams.row_for_receive(id) {
        Ok(row) => row,
        Err(e) => return Err(e),
    };
    match streams.receive_at(row, offset, length, kind & 0x01 != 0) {
        Ok(_) => {}
        Err(e) => return Err(e),
    }
    summary.stream_bytes += length;
    Ok(at + length as usize)
}

/// RFC 9000 section 19.15: a NEW_CONNECTION_ID frame from `at`.
fn read_new_connection_id(peer: &mut PeerIds, payload: &[u8], at: usize) -> Result<usize, Error> {
    let (sequence, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (prior, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    if prior > sequence {
        return Err(Error::FrameEncoding);
    }
    if at >= payload.len() {
        return Err(Error::FrameEncoding);
    }
    let length = payload[at] as usize;
    if length == 0 {
        return Err(Error::FrameEncoding);
    }
    if length > CID {
        return Err(Error::FrameEncoding);
    }
    let start = at + 1;
    if payload.len() - start < length + RESET_TOKEN {
        return Err(Error::FrameEncoding);
    }
    let token_start = start + length;
    let end = token_start + RESET_TOKEN;
    match peer.add(
        sequence,
        prior,
        &payload[start..token_start],
        &payload[token_start..end],
    ) {
        Ok(()) => Ok(end),
        Err(e) => Err(e),
    }
}

/// The transport error of a refused connection-wide stream frame
/// (`Control`'s `receive_*`); a quiet outcome accepts it.
fn control_outcome(outcome: Receive, at: usize) -> Result<usize, Error> {
    match outcome {
        Receive::Quiet => Ok(at),
        Receive::Opened(_) => Ok(at),
        Receive::EncodingError => Err(Error::FrameEncoding),
        Receive::StreamStateError => Err(Error::StreamState),
        Receive::StreamLimitError => Err(Error::StreamLimit),
    }
}

/// RFC 9000 section 19.9: a MAX_DATA frame from `at` (after its type).
fn read_max_data(streams: &mut Streams, payload: &[u8], at: usize) -> Result<usize, Error> {
    match read_varint(payload, at) {
        Some((maximum, at)) => control_outcome(streams.control.receive_max_data(maximum), at),
        None => Err(Error::FrameEncoding),
    }
}

/// RFC 9000 sections 3.5 and 19.10: a MAX_STREAM_DATA frame. A
/// receive-only stream, or a local stream not yet opened, is
/// STREAM_STATE_ERROR; a new peer bidirectional stream is created.
fn read_max_stream_data(streams: &mut Streams, payload: &[u8], at: usize) -> Result<usize, Error> {
    let (id, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (maximum, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let row = match streams.row_for_send(id) {
        Ok(row) => row,
        Err(e) => return Err(e),
    };
    streams.raise_max_stream_data(row, maximum);
    Ok(at)
}

/// RFC 9000 sections 3.2, 4.5 and 19.4: a RESET_STREAM frame: stream ID,
/// application error code and final size.
fn read_reset_stream(streams: &mut Streams, payload: &[u8], at: usize) -> Result<usize, Error> {
    let (id, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (_, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (final_size, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let row = match streams.row_for_receive(id) {
        Ok(row) => row,
        Err(e) => return Err(e),
    };
    match streams.receive_reset(row, final_size) {
        Ok(()) => Ok(at),
        Err(e) => Err(e),
    }
}

/// RFC 9000 sections 3.5 and 19.5: a STOP_SENDING frame: stream ID and
/// application error code. A receive-only stream, or a local stream not
/// yet opened, is STREAM_STATE_ERROR.
fn read_stop_sending(streams: &mut Streams, payload: &[u8], at: usize) -> Result<usize, Error> {
    let (id, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (code, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let row = match streams.row_for_send(id) {
        Ok(row) => row,
        Err(e) => return Err(e),
    };
    streams.stop_sending(row, code);
    Ok(at)
}

/// RFC 9000 sections 4.6 and 19.11: a MAX_STREAMS frame of `dir`.
fn read_max_streams(
    streams: &mut Streams,
    payload: &[u8],
    at: usize,
    dir: Direction,
) -> Result<usize, Error> {
    match read_varint(payload, at) {
        Some((maximum, at)) => {
            control_outcome(streams.control.receive_max_streams(dir, maximum), at)
        }
        None => Err(Error::FrameEncoding),
    }
}

/// RFC 9000 section 19.12: a DATA_BLOCKED frame changes no limit.
fn read_data_blocked(streams: &mut Streams, payload: &[u8], at: usize) -> Result<usize, Error> {
    match read_varint(payload, at) {
        Some((maximum, at)) => control_outcome(streams.control.receive_data_blocked(maximum), at),
        None => Err(Error::FrameEncoding),
    }
}

/// RFC 9000 section 19.13: a STREAM_DATA_BLOCKED frame changes no limit,
/// but names the stream: a send-only stream, or a local stream not yet
/// opened, is STREAM_STATE_ERROR, and a new peer stream is created.
fn read_stream_data_blocked(
    streams: &mut Streams,
    payload: &[u8],
    at: usize,
) -> Result<usize, Error> {
    let (id, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (_, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    match streams.row_for_receive(id) {
        Ok(_) => Ok(at),
        Err(e) => Err(e),
    }
}

/// RFC 9000 section 19.14: a STREAMS_BLOCKED frame changes no limit.
fn read_streams_blocked(streams: &mut Streams, payload: &[u8], at: usize) -> Result<usize, Error> {
    match read_varint(payload, at) {
        Some((maximum, at)) => {
            control_outcome(streams.control.receive_streams_blocked(maximum), at)
        }
        None => Err(Error::FrameEncoding),
    }
}

/// RFC 9000 sections 8.2.2 and 19.17: PATH_RESPONSE frames owed, at most
/// this many (the connection spec's `responseLimit`). A packet whose
/// PATH_CHALLENGE frames would owe more is discarded (`ReceiveFull`).
pub const PATH_RESPONSES: usize = 8;

/// RFC 9000 section 7.5: the out-of-order CRYPTO bytes this endpoint
/// buffers past what TLS has read, the section's minimum.
pub const CRYPTO_BUFFER: usize = 4096;
/// The words of the held-byte bitmap.
const CRYPTO_WORDS: usize = CRYPTO_BUFFER / 64;

/// RFC 9000 section 7.5: whether CRYPTO frames are still buffered.
#[derive(Clone, Copy)]
pub enum CryptoMode {
    Buffer,
    /// After the handshake, a frame the buffer could not hold was discarded,
    /// and so is every later one.
    Discard,
}

/// RFC 9000 sections 7.5 and 19.6, RFC 9001 section 4.1.3: the CRYPTO
/// stream of the application space. Byte `offset` lives in slot
/// `offset % CRYPTO_BUFFER` of the connection's `crypto_data`, which holds
/// the window from `delivered` (what TLS has read) for `CRYPTO_BUFFER`
/// octets; `held` marks the slots that hold received bytes.
#[derive(Clone, Copy)]
pub struct CryptoReceive {
    pub delivered: u64,
    pub held: [u64; CRYPTO_WORDS],
    pub mode: CryptoMode,
}

impl CryptoReceive {
    pub fn new() -> Self {
        Self {
            delivered: 0,
            held: [0; CRYPTO_WORDS],
            mode: CryptoMode::Buffer,
        }
    }

    pub fn is_held(&self, slot: usize) -> bool {
        self.held[slot / 64] & (1u64 << (slot % 64)) != 0
    }

    /// RFC 9000 sections 2.2, 7.5 and 19.6 (the connection spec's `Insert`):
    /// the first copy of each byte is kept; bytes TLS has read are
    /// duplicates. Only slots not yet held are written, so the bytes of
    /// held slots never change. A frame that ends past the window is
    /// discarded with every later frame, which section 7.5 permits once the
    /// handshake is complete; this connection is confirmed.
    fn insert(&mut self, data: &mut [u8; CRYPTO_BUFFER], offset: u64, bytes: &[u8]) {
        if let CryptoMode::Discard = self.mode {
            return;
        }
        let end = offset + bytes.len() as u64;
        if end > self.delivered {
            if end - self.delivered > CRYPTO_BUFFER as u64 {
                self.mode = CryptoMode::Discard;
                return;
            }
        }
        let mut i = 0;
        while i < bytes.len() {
            let at = offset + i as u64;
            if at >= self.delivered {
                let slot = (at % CRYPTO_BUFFER as u64) as usize;
                if !self.is_held(slot) {
                    data[slot] = bytes[i];
                    self.held[slot / 64] |= 1u64 << (slot % 64);
                }
            }
            i += 1;
        }
    }

    /// RFC 9001 section 4.1.3: TLS reads the bytes in order from
    /// `delivered`, as many as are held without a gap and fit `out`.
    pub fn read(&mut self, data: &[u8; CRYPTO_BUFFER], out: &mut [u8]) -> usize {
        let mut n = 0;
        while n < out.len() {
            let slot = (self.delivered % CRYPTO_BUFFER as u64) as usize;
            if !self.is_held(slot) {
                return n;
            }
            out[n] = data[slot];
            self.held[slot / 64] &= !(1u64 << (slot % 64));
            self.delivered += 1;
            n += 1;
        }
        n
    }
}

impl Default for CryptoReceive {
    fn default() -> Self {
        Self::new()
    }
}

/// RFC 9000 section 19.19: which layer a CONNECTION_CLOSE came from.
#[derive(Clone, Copy)]
pub enum CloseLayer {
    /// Type 0x1c: QUIC, with the type of the frame that caused it.
    Transport(u64),
    /// Type 0x1d: the application.
    Application,
}

/// RFC 9000 sections 10.2.2 and 19.19: the CONNECTION_CLOSE the peer sent.
#[derive(Clone, Copy)]
pub struct PeerClose {
    pub code: u64,
    pub layer: CloseLayer,
}

/// The connection state the frame walk reads and writes besides the packet
/// space, the stream table and the peer's connection IDs. Drafted with
/// them, so it changes only when the whole packet is accepted.
#[derive(Clone, Copy)]
pub struct Link {
    /// RFC 9000 section 8.2.2: the data of each PATH_CHALLENGE to echo in a
    /// PATH_RESPONSE, each the eight octets read as one big-endian integer.
    /// A ring: the oldest is in row `response_head`, and `responding` rows
    /// follow it.
    pub responses: [u64; PATH_RESPONSES],
    pub response_head: usize,
    pub responding: usize,
    /// RFC 9000 sections 5.1.1 and 19.16: the sequence numbers below this
    /// were issued to the peer. This endpoint issues only the connection ID
    /// of the handshake, sequence 0.
    pub local_issued: u64,
    /// The sequence number of the connection ID packets reach this
    /// endpoint with (`check_short_header` accepts only that one).
    pub local_sequence: u64,
    /// The length of that connection ID.
    pub local_cid_len: usize,
    /// RFC 9000 section 10.2.2: the peer's CONNECTION_CLOSE.
    pub peer_close: Option<PeerClose>,
    pub crypto: CryptoReceive,
}

impl Link {
    fn new(local_cid_len: usize) -> Self {
        Self {
            responses: [0; PATH_RESPONSES],
            response_head: 0,
            responding: 0,
            local_issued: 1,
            local_sequence: 0,
            local_cid_len,
            peer_close: None,
            crypto: CryptoReceive::new(),
        }
    }

    /// The oldest owed PATH_RESPONSE data, removed from the queue.
    fn take_response(&mut self) -> Option<u64> {
        if self.responding == 0 {
            return None;
        }
        let data = self.responses[self.response_head];
        self.response_head = (self.response_head + 1) % PATH_RESPONSES;
        self.responding -= 1;
        Some(data)
    }

    /// Owes a PATH_RESPONSE with `data`, if the ring has room.
    fn owe_response(&mut self, data: u64) -> Responses {
        if self.responding >= PATH_RESPONSES {
            return Responses::Overflow;
        }
        let row = (self.response_head + self.responding) % PATH_RESPONSES;
        self.responses[row] = data;
        self.responding += 1;
        Responses::Fit
    }
}

/// RFC 9000 sections 7.5 and 19.6: a CRYPTO frame: offset, length and data.
/// The end stays below 2^62.
fn read_crypto(
    link: &mut Link,
    data: &mut [u8; CRYPTO_BUFFER],
    payload: &[u8],
    at: usize,
) -> Result<usize, Error> {
    let (offset, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (length, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    if length > (payload.len() - at) as u64 {
        return Err(Error::FrameEncoding);
    }
    if offset + length >= PN_LIMIT {
        return Err(Error::FrameEncoding);
    }
    let end = at + length as usize;
    link.crypto.insert(data, offset, &payload[at..end]);
    Ok(end)
}

/// RFC 9000 section 19.7: a NEW_TOKEN frame. Only a server sends one, so a
/// server that receives one has a PROTOCOL_VIOLATION (sections 12.4 and
/// 12.5); an empty token is FRAME_ENCODING_ERROR. A client may keep the
/// token for a future connection; this one drops it.
fn read_new_token(payload: &[u8], at: usize, role: Role) -> Result<usize, Error> {
    let (length, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    if length > (payload.len() - at) as u64 {
        return Err(Error::FrameEncoding);
    }
    if let Role::Server = role {
        return Err(Error::ProtocolViolation);
    }
    if length == 0 {
        return Err(Error::FrameEncoding);
    }
    Ok(at + length as usize)
}

/// RFC 9000 sections 5.1.2 and 19.16: a RETIRE_CONNECTION_ID frame. A
/// sequence number this endpoint never issued, the one of the connection ID
/// the packet arrived with, or any when this endpoint uses a zero-length
/// connection ID, is PROTOCOL_VIOLATION. Every other issued sequence number
/// is retired; this endpoint issues no other.
fn read_retire_connection_id(link: &Link, payload: &[u8], at: usize) -> Result<usize, Error> {
    let (sequence, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    if link.local_cid_len == 0 {
        return Err(Error::ProtocolViolation);
    }
    if sequence >= link.local_issued {
        return Err(Error::ProtocolViolation);
    }
    if sequence == link.local_sequence {
        return Err(Error::ProtocolViolation);
    }
    Ok(at)
}

/// The eight data octets of a PATH_CHALLENGE or PATH_RESPONSE frame, read
/// as one big-endian integer.
fn read_path_data(payload: &[u8], at: usize) -> Option<u64> {
    if payload.len() - at < 8 {
        return None;
    }
    let mut data = 0u64;
    let mut i = 0;
    while i < 8 {
        data = (data << 8) | payload[at + i] as u64;
        i += 1;
    }
    Some(data)
}

/// The eight octets of path data held as one big-endian integer.
fn path_octets(data: u64) -> [u8; 8] {
    let mut out = [0u8; 8];
    let mut i = 0;
    while i < 8 {
        out[i] = (data >> (8 * (7 - i))) as u8;
        i += 1;
    }
    out
}

/// RFC 9000 sections 8.2.2 and 19.17: a PATH_CHALLENGE owes a PATH_RESPONSE
/// with the same data. When `PATH_RESPONSES` are already owed the packet is
/// marked for discarding.
fn read_path_challenge(
    link: &mut Link,
    walk: &mut Walk,
    payload: &[u8],
    at: usize,
) -> Result<usize, Error> {
    let data = match read_path_data(payload, at) {
        Some(data) => data,
        None => return Err(Error::FrameEncoding),
    };
    match link.owe_response(data) {
        Responses::Fit => {}
        Responses::Overflow => walk.responses = Responses::Overflow,
    }
    Ok(at + 8)
}

/// RFC 9000 sections 8.2.3 and 19.18: a PATH_RESPONSE validates the path of
/// a PATH_CHALLENGE with the same data. This endpoint sends no challenge,
/// so none matches; an unmatched response is ignored (`QuicPathEngineSpec`:
/// only a matching one validates; section 19.18 makes the error a MAY).
fn read_path_response(payload: &[u8], at: usize) -> Result<usize, Error> {
    match read_path_data(payload, at) {
        Some(_) => Ok(at + 8),
        None => Err(Error::FrameEncoding),
    }
}

/// RFC 9000 sections 10.2.2 and 19.19: a CONNECTION_CLOSE frame of type
/// `kind`: error code, the triggering frame type for 0x1c, and the reason.
/// The connection drains, and stream activity ends (section 3.4). The
/// frames after it are not processed (the connection spec's
/// `Frames.stop`), so the walk resumes at the end of the payload.
fn read_connection_close(
    streams: &mut Streams,
    link: &mut Link,
    payload: &[u8],
    at: usize,
    kind: u8,
) -> Result<usize, Error> {
    let (code, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    let (layer, at) = if kind == 0x1c {
        match read_varint(payload, at) {
            Some((frame, at)) => (CloseLayer::Transport(frame), at),
            None => return Err(Error::FrameEncoding),
        }
    } else {
        (CloseLayer::Application, at)
    };
    let (length, at) = match read_varint(payload, at) {
        Some(v) => v,
        None => return Err(Error::FrameEncoding),
    };
    if length > (payload.len() - at) as u64 {
        return Err(Error::FrameEncoding);
    }
    link.peer_close = Some(PeerClose { code, layer });
    let _ = streams.control.close();
    Ok(payload.len())
}

/// RFC 9000 section 19.20: only a server sends HANDSHAKE_DONE, so a server
/// that receives one has a PROTOCOL_VIOLATION. A client confirms the
/// handshake (RFC 9001 section 4.1.2); this connection starts confirmed,
/// so the frame and any repeat change nothing.
fn read_handshake_done(at: usize, role: Role) -> Result<usize, Error> {
    match role {
        Role::Server => Err(Error::ProtocolViolation),
        Role::Client => Ok(at),
    }
}

/// RFC 9000 section 12.4: a frame type outside Table 3 is
/// FRAME_ENCODING_ERROR. The type is a variable-length integer; a defined
/// type in a longer encoding than necessary may be PROTOCOL_VIOLATION,
/// which this endpoint reports.
fn read_unknown_type(payload: &[u8], at: usize) -> Result<usize, Error> {
    match read_varint(payload, at) {
        Some((kind, _)) => {
            if kind <= 0x1e {
                Err(Error::ProtocolViolation)
            } else {
                Err(Error::FrameEncoding)
            }
        }
        None => Err(Error::FrameEncoding),
    }
}

/// Whether the PATH_RESPONSE frames a packet owes fit the connection's.
#[derive(Clone, Copy)]
enum Responses {
    Fit,
    /// The packet is discarded (the connection spec's `ReceiveFull`).
    Overflow,
}

/// The state a packet's frame walk carries besides the tables: the staged
/// recovery estimates, what the frames found so far, and whether the
/// PATH_RESPONSE frames the packet owes fit.
struct Walk {
    recovery: Recovery,
    summary: Summary,
    responses: Responses,
}

/// One ACK frame at `at` (after its type): mark what it covers, then apply
/// its recovery update (`AckRecovery`). Returns the position after it.
fn read_ack_step(
    space: &mut PacketSpace,
    streams: &mut Streams,
    walk: &mut Walk,
    payload: &[u8],
    at: usize,
    ecn: bool,
    context: &AckContext,
) -> Result<usize, Error> {
    walk.summary.newly_eliciting = false;
    let before = walk.summary;
    let read = match space.read_ack_frame(streams, payload, at, ecn, &mut walk.summary) {
        Ok(read) => read,
        Err(error) => return Err(error),
    };
    ack_recovery(
        &mut walk.recovery,
        space,
        &read,
        &before,
        &walk.summary,
        context,
    );
    Ok(read.end)
}

/// One frame at `at`, by its type (RFC 9000 section 12.4, Table 3).
/// Returns the position after it. PADDING, ACK and CONNECTION_CLOSE are not
/// ack-eliciting (section 13.2.1); every other frame is.
fn read_frame(
    space: &mut PacketSpace,
    streams: &mut Streams,
    peer: &mut PeerIds,
    link: &mut Link,
    crypto: &mut [u8; CRYPTO_BUFFER],
    walk: &mut Walk,
    payload: &[u8],
    at: usize,
    context: &AckContext,
) -> Result<usize, Error> {
    let kind = payload[at];
    let after = at + 1;
    if kind == 0x00 {
        return Ok(after);
    }
    if kind == 0x02 {
        return read_ack_step(space, streams, walk, payload, after, false, context);
    }
    if kind == 0x03 {
        return read_ack_step(space, streams, walk, payload, after, true, context);
    }
    if kind == 0x1c {
        return read_connection_close(streams, link, payload, after, kind);
    }
    if kind == 0x1d {
        return read_connection_close(streams, link, payload, after, kind);
    }
    walk.summary.eliciting = true;
    if kind == 0x01 {
        return Ok(after);
    }
    if kind >= 0x08 {
        if kind <= 0x0f {
            return read_stream(streams, payload, after, kind, &mut walk.summary);
        }
    }
    if kind == 0x04 {
        return read_reset_stream(streams, payload, after);
    }
    if kind == 0x05 {
        return read_stop_sending(streams, payload, after);
    }
    if kind == 0x06 {
        return read_crypto(link, crypto, payload, after);
    }
    if kind == 0x07 {
        return read_new_token(payload, after, context.role);
    }
    if kind == 0x10 {
        return read_max_data(streams, payload, after);
    }
    if kind == 0x11 {
        return read_max_stream_data(streams, payload, after);
    }
    if kind == 0x12 {
        return read_max_streams(streams, payload, after, Direction::Bidi);
    }
    if kind == 0x13 {
        return read_max_streams(streams, payload, after, Direction::Uni);
    }
    if kind == 0x14 {
        return read_data_blocked(streams, payload, after);
    }
    if kind == 0x15 {
        return read_stream_data_blocked(streams, payload, after);
    }
    if kind == 0x16 {
        return read_streams_blocked(streams, payload, after);
    }
    if kind == 0x17 {
        return read_streams_blocked(streams, payload, after);
    }
    if kind == 0x18 {
        return read_new_connection_id(peer, payload, after);
    }
    if kind == 0x19 {
        return read_retire_connection_id(link, payload, after);
    }
    if kind == 0x1a {
        return read_path_challenge(link, walk, payload, after);
    }
    if kind == 0x1b {
        return read_path_response(payload, after);
    }
    if kind == 0x1e {
        return read_handshake_done(after, context.role);
    }
    read_unknown_type(payload, at)
}

/// RFC 9000 section 12.4: the frames of a payload, in order. The tables,
/// `link` and `recovery` change only if every frame is accepted and the
/// packet is not discarded. CRYPTO bytes are written straight into
/// `crypto`, only into slots `link.crypto` does not hold, so the bytes it
/// holds change only with it.
pub fn read_frames(
    space: &mut PacketSpace,
    streams: &mut Streams,
    peer: &mut PeerIds,
    link: &mut Link,
    crypto: &mut [u8; CRYPTO_BUFFER],
    recovery: &mut Recovery,
    payload: &[u8],
    context: &AckContext,
) -> Result<Summary, ReceiveError> {
    if !payload.is_empty() {
        let kind = payload[0];
        if kind >= 0x08 && kind <= 0x0f {
            let mut stream_draft = *streams;
            let mut summary = Summary::new();
            let end = match read_stream(&mut stream_draft, payload, 1, kind, &mut summary) {
                Ok(end) => end,
                Err(error) => return Err(ReceiveError::Close(error)),
            };
            if end == payload.len() {
                summary.eliciting = true;
                *streams = stream_draft;
                return Ok(summary);
            }
        }
    }
    let mut space_draft = *space;
    let mut stream_draft = *streams;
    let mut peer_draft = *peer;
    let mut link_draft = *link;
    let mut walk = Walk {
        recovery: *recovery,
        summary: Summary::new(),
        responses: Responses::Fit,
    };
    match read_frames_in_order(
        &mut space_draft,
        &mut stream_draft,
        &mut peer_draft,
        &mut link_draft,
        crypto,
        &mut walk,
        payload,
        context,
    ) {
        Ok(()) => match walk.responses {
            Responses::Fit => {
                *space = space_draft;
                *streams = stream_draft;
                *peer = peer_draft;
                *link = link_draft;
                *recovery = walk.recovery;
                Ok(walk.summary)
            }
            Responses::Overflow => Err(ReceiveError::Discard(Discard::Responses)),
        },
        Err(error) => Err(ReceiveError::Close(error)),
    }
}

fn read_frames_in_order(
    space: &mut PacketSpace,
    streams: &mut Streams,
    peer: &mut PeerIds,
    link: &mut Link,
    crypto: &mut [u8; CRYPTO_BUFFER],
    walk: &mut Walk,
    payload: &[u8],
    context: &AckContext,
) -> Result<(), Error> {
    let mut at = 0;
    while at < payload.len() {
        at = match read_frame(
            space, streams, peer, link, crypto, walk, payload, at, context,
        ) {
            Ok(next) => next,
            Err(e) => return Err(e),
        };
    }
    if walk.summary.ranges != 0 {
        // RFC 9002 Appendix A.7: losses are detected after every ACK frame's
        // RTT update, with the threshold of the updated estimates
        // (`LossAllowed` reads the RTT after the packet). A later ACK frame
        // in this packet can still settle a packet an earlier frame left
        // outstanding, so detection and retirement wait for the sequence.
        let lost = walk.summary.lost;
        let delay = rtt_loss_delay(&walk.recovery.rtt);
        space.detect_lost(streams, context.now_ms, delay, &mut walk.summary);
        if walk.summary.lost != lost {
            // `Step.lost` sets the timer again (Appendix A.9).
            walk.recovery.timer_set = context.now_ms;
        }
        space.retire();
    }
    Ok(())
}

/// What a received packet's protection removal yields.
pub struct Opened {
    pub number: u64,
    pub start: usize,
    pub payload: usize,
    pub reserved: u8,
}

/// RFC 9001 sections 5.3, 5.4 and RFC 9000 section 17.1: remove header
/// protection, decode the packet number, and open the payload. The caller
/// has checked `pn_offset + 4 + SAMPLE <= packet.len()`.
pub fn open_packet<A: Aead>(
    keys: &Keys<A>,
    packet: &mut [u8],
    pn_offset: usize,
    largest: Option<u64>,
    key_phase: bool,
) -> Result<Opened, Discard> {
    let header = remove_header_protection(&keys.aead, packet, pn_offset);
    if header.key_phase != key_phase {
        return Err(Discard::KeyPhase);
    }
    let number = match decode_number(largest, header.octets, header.truncated) {
        Some(n) => n,
        None => return Err(Discard::Number),
    };
    let start = pn_offset + header.octets;
    let payload = packet.len() - start - TAG;
    let n = nonce(&keys.iv, number);
    if !keys.aead.open(&n, packet, start, payload) {
        return Err(Discard::Authentication);
    }
    Ok(Opened {
        number,
        start,
        payload,
        reserved: header.reserved,
    })
}

/// What sealing one packet did.
pub enum Sealed {
    /// The payload is sealed and the header protected.
    Done,
    /// The keys reached their confidentiality limit (RFC 9001 section 6.6);
    /// nothing was written.
    KeysSpent,
    /// The cipher failed (the connection spec's `Step.sealFailure`); the
    /// packet octets are unspecified and the keys' count is unchanged.
    Failed,
}

/// RFC 9001 sections 5.3, 5.4 and 6.6: seal the payload and protect the
/// header, unless the keys reached their confidentiality limit or the
/// cipher fails.
pub fn seal_packet<A: Aead>(
    keys: &mut Keys<A>,
    packet: &mut [u8],
    pn_offset: usize,
    octets: usize,
    payload: usize,
    number: u64,
) -> Sealed {
    if keys.packets >= keys.limit {
        return Sealed::KeysSpent;
    }
    let n = nonce(&keys.iv, number);
    if !keys.aead.seal(&n, packet, pn_offset + octets, payload) {
        return Sealed::Failed;
    }
    keys.packets += 1;
    apply_header_protection(&keys.aead, packet, pn_offset, octets);
    Sealed::Done
}

/// RFC 9000 section 17.3.1: a short header to this endpoint's connection
/// ID, long enough for the header protection sample.
fn check_short_header(packet: &[u8], cid: &[u8; CID], cid_len: usize) -> Option<Discard> {
    if packet.len() < 1 + cid_len + 4 + SAMPLE {
        return Some(Discard::Short);
    }
    if packet[0] & 0x80 != 0 {
        return Some(Discard::LongHeader);
    }
    if packet[0] & 0x40 == 0 {
        return Some(Discard::FixedBit);
    }
    let mut i = 0;
    while i < cid_len {
        if packet[1 + i] != cid[i] {
            return Some(Discard::UnknownConnectionId);
        }
        i += 1;
    }
    None
}

/// Why a send did not happen.
pub enum SendRefusal {
    Closed,
    UnknownStream,
    /// RFC 9000 sections 3.3 and 3.5: the peer's STOP_SENDING owes a
    /// RESET_STREAM, after which no STREAM frame may be sent.
    Reset,
    Tracking,
    Unencodable,
    NoRoom,
    Blocked,
    NoKeys,
    KeysSpent,
    /// The cipher failed; the connection is now closing with INTERNAL_ERROR.
    SealFailed,
}

/// What a received packet did.
pub struct Received {
    pub number: u64,
    pub summary: Summary,
}

/// Trusted local configuration.
pub struct Config {
    pub role: Role,
    pub local_cid: [u8; CID],
    pub local_cid_len: usize,
    pub peer_cid: [u8; CID],
    pub peer_cid_len: usize,
    /// This endpoint's max_ack_delay in milliseconds: how long it may delay
    /// an ACK (RFC 9000 sections 13.2.1 and 18.2).
    pub local_max_ack_delay: u64,
    /// The peer's max_ack_delay transport parameter in milliseconds, which
    /// the RTT estimate and the PTO read (RFC 9002 sections 5.3 and 6.2.1).
    pub peer_max_ack_delay: u64,
    /// The peer's ack_delay_exponent (RFC 9000 section 18.2), at most 20.
    pub ack_delay_exponent: u8,
    /// Negotiated idle timeout in milliseconds, or zero if disabled.
    pub idle_timeout: u64,
    pub active_cid_limit: usize,
    /// RFC 9000 sections 4.6 and 18.2: the stream counts this endpoint
    /// allows the peer (its initial_max_streams_bidi and _uni).
    pub peer_bidi_limit: u64,
    pub peer_uni_limit: u64,
    /// The stream counts the peer allows this endpoint (the peer's
    /// initial_max_streams_bidi and _uni).
    pub local_bidi_limit: u64,
    pub local_uni_limit: u64,
    pub max_data_local: u64,
    pub max_data_peer: u64,
    pub max_stream_data_local: u64,
    pub max_stream_data_peer: u64,
    /// The storage limits of the send buffers the caller keeps per stream.
    pub send_limits: SendLimits,
    pub key_limit: u64,
    /// Maximum failed opens across the connection's negotiated AEAD keys.
    pub integrity_limit: u64,
}

/// RFC 9000 section 4.1: the interval at which a blocked sender repeats
/// DATA_BLOCKED; any positive one is permitted.
const BLOCKED_PERIOD_MS: u64 = 1000;

/// RFC 9000 sections 4.1, 4.6 and 18.2: the stream control of a
/// connection with `config`'s transport parameters. One limit stands for
/// the three initial_max_stream_data parameters of each side.
fn stream_control(config: &Config) -> Option<Control> {
    let server = match config.role {
        Role::Client => false,
        Role::Server => true,
    };
    let local = StreamParameters {
        max_data: config.max_data_local,
        bidi_local: config.max_stream_data_local,
        bidi_remote: config.max_stream_data_local,
        uni: config.max_stream_data_local,
        streams_bidi: config.peer_bidi_limit,
        streams_uni: config.peer_uni_limit,
    };
    let peer = StreamParameters {
        max_data: config.max_data_peer,
        bidi_local: config.max_stream_data_peer,
        bidi_remote: config.max_stream_data_peer,
        uni: config.max_stream_data_peer,
        streams_bidi: config.local_bidi_limit,
        streams_uni: config.local_uni_limit,
    };
    let rows = StreamConfig {
        receive_window: config.max_stream_data_local,
        connection_window: config.max_data_local,
        send: config.send_limits,
        live_capacity: [STREAMS as u64; 4],
    };
    Control::new(server, local, peer, BLOCKED_PERIOD_MS, rows)
}

/// The connection state of `QuicConnSpec.Machine` that the hot paths touch:
/// three packet number spaces, keys per level and direction, the stream
/// table, the peer connection IDs, timers in core's `TimerTable`, and
/// core's RFC 9002 RTT estimates.
pub struct Connection<A> {
    pub role: Role,
    pub phase: State,
    /// The Initial and Handshake spaces, on the heap while their keys are
    /// in use and dropped at discard (RFC 9001 section 4.9), so a confirmed
    /// connection carries only the Application ring.
    pub initial: Option<Box<PacketSpace>>,
    pub handshake: Option<Box<PacketSpace>>,
    pub application: PacketSpace,
    pub initial_read: Option<Keys<A>>,
    pub initial_write: Option<Keys<A>>,
    pub handshake_read: Option<Keys<A>>,
    pub handshake_write: Option<Keys<A>>,
    pub application_read: Option<Keys<A>>,
    pub application_write: Option<Keys<A>>,
    pub key_phase: bool,
    pub local_cid: [u8; CID],
    pub local_cid_len: usize,
    pub peer_ids: PeerIds,
    pub streams: Streams,
    pub timers: TimerTable<TIMER_ROWS>,
    pub recovery: Recovery,
    pub auth_failures: u64,
    pub integrity_limit: u64,
    pub close_error: Option<Error>,
    /// This endpoint's max_ack_delay (RFC 9000 section 13.2.1).
    pub local_max_ack_delay: u64,
    /// The peer's max_ack_delay (RFC 9002 sections 5.3 and 6.2.1).
    pub peer_max_ack_delay: u64,
    /// The peer's ack_delay_exponent.
    pub peer_ack_delay_exponent: u8,
    pub idle_timeout: u64,
    pub idle_armed_by_send: bool,
    /// The connection state the frame walk keeps besides the tables above.
    pub link: Link,
    /// RFC 9000 section 7.5: the application-level CRYPTO bytes, in the
    /// slots `link.crypto` describes.
    pub crypto: [u8; CRYPTO_BUFFER],
}

fn keys<A>(aead: A, iv: [u8; NONCE], limit: u64) -> Keys<A> {
    Keys {
        aead,
        iv,
        packets: 0,
        limit,
    }
}

impl<A: Aead> Connection<A> {
    /// A connection whose handshake is confirmed, with 1-RTT keys. The
    /// stream limits must leave a row for every stream they allow.
    pub fn new(
        config: &Config,
        read: A,
        read_iv: [u8; NONCE],
        write: A,
        write_iv: [u8; NONCE],
    ) -> Option<Self> {
        if config.local_cid_len > CID {
            return None;
        }
        if config.peer_cid_len > CID {
            return None;
        }
        if config.active_cid_limit > CIDS {
            return None;
        }
        if config.active_cid_limit < 2 {
            return None;
        }
        if config.ack_delay_exponent > 20 {
            return None;
        }
        if config.peer_bidi_limit.saturating_add(config.peer_uni_limit) > STREAMS as u64 {
            return None;
        }
        let control = match stream_control(config) {
            Some(control) => control,
            None => return None,
        };
        let role = config.role;
        let streams = Streams {
            id: [0; STREAMS],
            open: [false; STREAMS],
            send_next: [0; STREAMS],
            send_high: [0; STREAMS],
            send_max: [0; STREAMS],
            recv_high: [0; STREAMS],
            recv_max: [0; STREAMS],
            final_size: [0; STREAMS],
            fin_known: [false; STREAMS],
            recv_reset: [false; STREAMS],
            reset_owed: [false; STREAMS],
            reset_code: [0; STREAMS],
            data_sent: 0,
            data_received: 0,
            control,
            send_fin_known: [false; STREAMS],
            send_fin_pending: [false; STREAMS],
            send_fin_acknowledged: [false; STREAMS],
        };
        Some(Self {
            role,
            phase: State::Confirmed,
            // A confirmed connection has discarded both early spaces.
            initial: None,
            handshake: None,
            application: PacketSpace::new(),
            initial_read: None,
            initial_write: None,
            handshake_read: None,
            handshake_write: None,
            application_read: Some(keys(read, read_iv, config.key_limit)),
            application_write: Some(keys(write, write_iv, config.key_limit)),
            key_phase: false,
            local_cid: config.local_cid,
            local_cid_len: config.local_cid_len,
            peer_ids: PeerIds::with_initial(
                config.active_cid_limit,
                &config.peer_cid,
                config.peer_cid_len,
            ),
            streams,
            timers: TimerTable::new(),
            recovery: Recovery {
                rtt: Rtt::new(&RttConfig::default()),
                timer_set: 0,
            },
            auth_failures: 0,
            integrity_limit: config.integrity_limit,
            close_error: None,
            local_max_ack_delay: config.local_max_ack_delay,
            peer_max_ack_delay: config.peer_max_ack_delay,
            peer_ack_delay_exponent: config.ack_delay_exponent,
            idle_timeout: config.idle_timeout,
            idle_armed_by_send: false,
            link: Link::new(config.local_cid_len),
            crypto: [0; CRYPTO_BUFFER],
        })
    }

    /// RFC 9001 section 4.1.3: TLS reads the application-level CRYPTO bytes
    /// in order into `out`. Returns how many were read.
    pub fn read_crypto(&mut self, out: &mut [u8]) -> usize {
        self.link.crypto.read(&self.crypto, out)
    }

    /// RFC 9000 section 8.2.2: the data of the oldest PATH_CHALLENGE still
    /// owed a PATH_RESPONSE, removed as the caller sends that response.
    pub fn take_path_response(&mut self) -> Option<[u8; 8]> {
        match self.link.take_response() {
            Some(data) => Some(path_octets(data)),
            None => None,
        }
    }

    fn live(&self) -> bool {
        match self.phase {
            State::Active => true,
            State::Confirmed => true,
            _ => false,
        }
    }

    /// RFC 9002 section 6.1.2: nine eighths of the larger of the latest
    /// and smoothed RTT, at least one millisecond.
    pub fn loss_delay(&self) -> u64 {
        rtt_loss_delay(&self.recovery.rtt)
    }

    /// What an ACK frame of this connection's 1-RTT space is processed
    /// against at `now`. This connection is confirmed, so the client knows
    /// the server validated its address (RFC 9002 Appendix A.8).
    fn ack_context(&self, now: Time) -> AckContext {
        let (confirmation, peer_validation) = match self.phase {
            State::Confirmed => (Confirmation::Confirmed, PeerValidation::Complete),
            _ => (Confirmation::Unconfirmed, PeerValidation::Pending),
        };
        AckContext {
            now_ms: now.0,
            ack_delay_exponent: self.peer_ack_delay_exponent,
            peer_max_ack_delay: self.peer_max_ack_delay,
            confirmation,
            role: self.role,
            peer_validation,
        }
    }

    /// RFC 9002 section 6.2.1: the PTO period without backoff.
    pub fn pto(&self) -> u64 {
        let confirmed = self.confirmed();
        let period_ms = self.recovery.rtt.base_pto(
            &RttConfig::default(),
            RttSpace::Application,
            confirmed,
            self.peer_max_ack_delay,
        );
        if period_ms > u64::MAX as u128 {
            return u64::MAX;
        }
        period_ms as u64
    }

    fn confirmed(&self) -> bool {
        match self.phase {
            State::Confirmed => true,
            _ => false,
        }
    }

    /// Receives one 1-RTT packet, in place. Use
    /// `Self::receive_with_recovery` to deliver STREAM verdicts to send owners.
    pub fn receive(&mut self, packet: &mut [u8], now: Time) -> Result<Received, ReceiveError> {
        self.receive_with_ecn(packet, now, false)
    }

    /// Receives one 1-RTT packet with the network layer's ECN CE indication.
    pub fn receive_with_ecn(
        &mut self,
        packet: &mut [u8],
        now: Time,
        congestion_experienced: bool,
    ) -> Result<Received, ReceiveError> {
        if !self.live() {
            return Err(ReceiveError::Discard(Discard::Closed));
        }
        match check_short_header(packet, &self.local_cid, self.local_cid_len) {
            Some(d) => return Err(ReceiveError::Discard(d)),
            None => {}
        }
        let largest = self.application.largest();
        let pn_offset = 1 + self.local_cid_len;
        let opened = match &self.application_read {
            Some(k) => open_packet(k, packet, pn_offset, largest, self.key_phase),
            None => Err(Discard::NoKeys),
        };
        match opened {
            Ok(o) => self.accept(packet, o, now, congestion_experienced),
            Err(d) => Err(self.discard(d)),
        }
    }

    fn discard(&mut self, reason: Discard) -> ReceiveError {
        if let Discard::Authentication = reason {
            // RFC 9001 section 6.6. Test before incrementing so a saturated
            // counter still closes on the first attempt beyond the limit.
            let exceeded = self.auth_failures >= self.integrity_limit;
            self.auth_failures = self.auth_failures.saturating_add(1);
            if exceeded {
                return self.close(Error::AeadLimitReached);
            }
        }
        ReceiveError::Discard(reason)
    }

    fn close(&mut self, error: Error) -> ReceiveError {
        self.phase = State::Closing;
        self.close_error = Some(error);
        ReceiveError::Close(error)
    }

    /// RFC 9000 sections 12.3, 12.4, 13.1 and 17.3.1: after authentication,
    /// check the reserved bits and duplicates, process the frames, and only
    /// then remember the packet for acknowledgment.
    fn accept(
        &mut self,
        packet: &[u8],
        opened: Opened,
        now: Time,
        congestion_experienced: bool,
    ) -> Result<Received, ReceiveError> {
        if opened.reserved != 0 {
            return Err(self.close(Error::ProtocolViolation));
        }
        if opened.payload == 0 {
            return Err(self.close(Error::ProtocolViolation));
        }
        if self.application.is_duplicate(opened.number) {
            return Err(ReceiveError::Discard(Discard::Duplicate));
        }
        let context = self.ack_context(now);
        let payload = &packet[opened.start..opened.start + opened.payload];
        let summary = match read_frames(
            &mut self.application,
            &mut self.streams,
            &mut self.peer_ids,
            &mut self.link,
            &mut self.crypto,
            &mut self.recovery,
            payload,
            &context,
        ) {
            Ok(s) => s,
            Err(ReceiveError::Close(e)) => return Err(self.close(e)),
            Err(ReceiveError::Discard(d)) => return Err(ReceiveError::Discard(d)),
        };
        self.after_receive(&summary, now, opened.number, congestion_experienced);
        self.application.record_received(opened.number);
        match self.link.peer_close {
            Some(_) => self.drain(now),
            None => {}
        }
        Ok(Received {
            number: opened.number,
            summary,
        })
    }

    /// RFC 9000 section 10.2.2: after the peer's CONNECTION_CLOSE the
    /// connection drains: it sends nothing more, so no acknowledgment or
    /// loss timer runs, and it ends three PTOs later (section 10.2), when
    /// the idle row fires.
    fn drain(&mut self, now: Time) {
        let pto = self.pto();
        self.phase = State::Draining;
        self.timers.cancel(ACK_TIMER);
        self.timers.cancel(LOSS_TIMER);
        let period = pto.saturating_add(pto).saturating_add(pto);
        let _ = self
            .timers
            .arm(IDLE_TIMER, Time(now.0.saturating_add(period)));
    }

    /// RFC 9000 sections 10.1 and 13.2.1; RFC 9002 section 6.2: an
    /// ack-eliciting packet owes an ACK within max_ack_delay. Every
    /// processed packet restarts idle timing and permits the next send
    /// to restart it once more.
    fn after_receive(
        &mut self,
        summary: &Summary,
        now: Time,
        number: u64,
        congestion_experienced: bool,
    ) {
        if summary.eliciting {
            let delay = if self
                .application
                .immediate_ack(number, congestion_experienced)
            {
                0
            } else {
                self.local_max_ack_delay
            };
            self.arm_ack_before(Time(now.0.saturating_add(delay)));
            self.application.ack_owed = true;
            let highest = self.application.largest_eliciting;
            if (highest == PN_LIMIT) | (number > highest) {
                self.application.largest_eliciting = number;
            }
        }
        self.idle_armed_by_send = false;
        self.restart_idle(now);
        if (summary.acked > 0) | (summary.lost > 0) {
            self.rearm_loss();
        }
    }

    fn arm_ack_before(&mut self, deadline: Time) {
        if let Some(current) = self.timers.deadline(ACK_TIMER) {
            if current.0 <= deadline.0 {
                return;
            }
        }
        // The three fixed timer rows each have a reserved slot.
        let _ = self.timers.arm(ACK_TIMER, deadline);
    }

    fn restart_idle(&mut self, now: Time) {
        if self.idle_timeout == 0 {
            return;
        }
        let pto = self.pto();
        let period = self
            .idle_timeout
            .max(pto.saturating_add(pto).saturating_add(pto));
        let _ = self
            .timers
            .arm(IDLE_TIMER, Time(now.0.saturating_add(period)));
    }

    /// RFC 9002 Appendix A.8: time threshold loss takes priority, then
    /// PTO is anchored to the space's last ack-eliciting send.
    fn recovery_deadline(&self) -> Option<Time> {
        if let Some(deadline_ms) = self.application.loss_time_ms {
            return Some(Time(deadline_ms));
        }
        if self.application.in_flight == 0 {
            return None;
        }
        if !self.confirmed() {
            return None;
        }
        let sent_ms = match self.application.last_eliciting_sent_ms() {
            Some(sent_ms) => sent_ms,
            None => return None,
        };
        let idle_ms = match self.timers.deadline(IDLE_TIMER) {
            Some(deadline) => deadline.0,
            None => u64::MAX,
        };
        match self.recovery.rtt.pto(
            &RttConfig::default(),
            RttSpace::Application,
            true,
            self.peer_max_ack_delay,
            idle_ms,
            sent_ms,
        ) {
            TimerOutcome::Deadline(deadline_ms) => Some(Time(deadline_ms)),
            TimerOutcome::Lifetime(_) => None,
        }
    }

    fn rearm_loss(&mut self) {
        match self.recovery_deadline() {
            Some(deadline) => {
                let _ = self.timers.arm(LOSS_TIMER, deadline);
            }
            None => self.timers.cancel(LOSS_TIMER),
        }
    }

    fn send_check(&self, row: usize) -> Option<SendRefusal> {
        if !self.live() {
            return Some(SendRefusal::Closed);
        }
        if row >= STREAMS {
            return Some(SendRefusal::UnknownStream);
        }
        if !self.streams.open[row] {
            return Some(SendRefusal::UnknownStream);
        }
        let id = self.streams.id[row];
        if (id & 2 != 0) & !self.streams.control.local(id) {
            return Some(SendRefusal::UnknownStream);
        }
        if self.streams.reset_owed[row] {
            return Some(SendRefusal::Reset);
        }
        if !self.application.can_track() {
            return Some(SendRefusal::Tracking);
        }
        None
    }

    /// Lays out the short header with the packet number in the clear.
    fn write_header(&self, packet: &mut [u8], octets: usize, number: u64) -> usize {
        let phase: u8 = if self.key_phase { 0x04 } else { 0 };
        packet[0] = 0x40 | phase | (octets - 1) as u8;
        let row = self.peer_ids.selected;
        let len = self.peer_ids.length[row] as usize;
        let mut i = 0;
        while i < len {
            packet[1 + i] = self.peer_ids.id[row][i];
            i += 1;
        }
        let pn_offset = 1 + len;
        let mut j = 0;
        while j < octets {
            let shift = 8 * (octets - 1 - j);
            packet[pn_offset + j] = (number >> shift) as u8;
            j += 1;
        }
        pn_offset + octets
    }

    /// RFC 9000 section 19.8: include Length and omit Offset at zero.
    fn write_stream_frame(
        &self,
        packet: &mut [u8],
        at: usize,
        stream: &SentStream,
        data: &[u8],
    ) -> usize {
        let kind = stream_frame_type(stream.offset, stream.fin);
        packet[at] = kind;
        let at = write_varint(packet, at + 1, self.streams.id[stream.row as usize]);
        let at = write_stream_offset(packet, at, stream.offset);
        let at = write_varint(packet, at, stream.length_bytes);
        let take = stream.length_bytes as usize;
        let end = at + take;
        packet[at..end].copy_from_slice(&data[..take]);
        end
    }

    /// Sends fresh 1-RTT STREAM bytes or a standalone FIN at the next
    /// unsent offset. Send lost bytes with `Self::send_stream_repair`.
    /// The packet slice sets the maximum datagram size.
    pub fn send_stream(
        &mut self,
        packet: &mut [u8],
        row: usize,
        data: &[u8],
        fin: bool,
        now: Time,
    ) -> Result<usize, SendRefusal> {
        let layout = match self.short_packet(row, packet.len()) {
            Ok(layout) => layout,
            Err(reason) => return Err(reason),
        };
        let offset = self.streams.send_next[row];
        if offset != self.streams.send_high[row] {
            return Err(SendRefusal::Blocked);
        }
        let available = data.len() as u64;
        let take = self
            .streams
            .sendable(row, available, layout.stream_budget_bytes as u64);
        let ends = self.streams.carries_fin(row, take, available, fin);
        if (take == 0) & !ends {
            return Err(SendRefusal::Blocked);
        }
        let stream = SentStream {
            row: row as u64,
            offset,
            length_bytes: take,
            fin: ends,
        };
        match self.transmit_stream(packet, &layout, &stream, data, now) {
            Ok(total) => {
                self.streams.advance(row, take);
                Ok(total)
            }
            Err(reason) => Err(reason),
        }
    }

    fn short_packet(&self, row: usize, capacity_bytes: usize) -> Result<ShortPacket, SendRefusal> {
        if let Some(reason) = self.send_check(row) {
            return Err(reason);
        }
        let number = self.application.next;
        let pn_bytes = packet_number_octets(
            self.application.acked_any,
            self.application.largest_acked,
            number,
        );
        if pn_bytes == 0 {
            return Err(SendRefusal::Unencodable);
        }
        let pn_offset = 1 + self.peer_ids.length[self.peer_ids.selected] as usize;
        let header_bytes = pn_offset + pn_bytes;
        if capacity_bytes < header_bytes + STREAM_OVERHEAD + TAG + 4 {
            return Err(SendRefusal::NoRoom);
        }
        Ok(ShortPacket {
            number,
            pn_offset,
            pn_bytes,
            header_bytes,
            stream_budget_bytes: capacity_bytes - header_bytes - STREAM_OVERHEAD - TAG,
        })
    }

    fn transmit_stream(
        &mut self,
        packet: &mut [u8],
        layout: &ShortPacket,
        stream: &SentStream,
        data: &[u8],
        now: Time,
    ) -> Result<usize, SendRefusal> {
        if !self.stream_fits_flight(layout, stream, packet.len()) {
            return Err(SendRefusal::Tracking);
        }
        if let Some(reason) = self.write_key_refusal() {
            return Err(reason);
        }
        self.seal_stream(packet, layout, stream, data, now)
    }

    fn write_key_refusal(&self) -> Option<SendRefusal> {
        match &self.application_write {
            Some(keys) => {
                if keys.packets >= keys.limit {
                    Some(SendRefusal::KeysSpent)
                } else {
                    None
                }
            }
            None => Some(SendRefusal::NoKeys),
        }
    }

    fn seal_stream(
        &mut self,
        packet: &mut [u8],
        layout: &ShortPacket,
        stream: &SentStream,
        data: &[u8],
        now: Time,
    ) -> Result<usize, SendRefusal> {
        let at = self.write_header(packet, layout.pn_bytes, layout.number);
        let end = self.write_stream_frame(packet, at, stream, data);
        let payload = padded_payload(packet, layout.header_bytes, end, layout.pn_bytes);
        let sealed = match &mut self.application_write {
            Some(k) => seal_packet(
                k,
                packet,
                layout.pn_offset,
                layout.pn_bytes,
                payload,
                layout.number,
            ),
            None => return Err(SendRefusal::NoKeys),
        };
        match sealed {
            Sealed::Done => Ok(self.after_send(stream, layout.header_bytes + payload + TAG, now)),
            Sealed::KeysSpent => Err(SendRefusal::KeysSpent),
            Sealed::Failed => {
                self.seal_failed();
                Err(SendRefusal::SealFailed)
            }
        }
    }

    /// The connection spec's `Step.sealFailure` (RFC 9000 sections 10.2 and
    /// 12.3, RFC 9001 section 5.3): the failed packet's number is spent and
    /// never used again, nothing is recorded as sent, and the connection
    /// closes with INTERNAL_ERROR. The send checks left a number after it.
    fn seal_failed(&mut self) {
        self.application.next += 1;
        self.phase = State::Closing;
        self.close_error = Some(Error::Internal);
    }

    fn stream_fits_flight(
        &self,
        layout: &ShortPacket,
        stream: &SentStream,
        capacity_bytes: usize,
    ) -> bool {
        if self.application.fits_flight(capacity_bytes as u64) {
            return true;
        }
        let id = self.streams.id[stream.row as usize];
        let payload_bytes =
            stream_payload_bytes(id, stream.offset, stream.length_bytes, layout.pn_bytes);
        self.application
            .fits_flight((layout.header_bytes + payload_bytes + TAG) as u64)
    }

    fn after_send(&mut self, stream: &SentStream, total: usize, now: Time) -> usize {
        self.application.reclaim_for_send();
        self.application.record_packet(now.0, total as u64, stream);
        // `recordSend`: a tracked send sets the timer again.
        self.recovery.timer_set = now.0;
        let row = stream.row as usize;
        if stream.fin {
            self.streams.sent_fin(row);
        }
        if !self.idle_armed_by_send {
            self.restart_idle(now);
            self.idle_armed_by_send = true;
        }
        self.rearm_loss();
        total
    }
}

fn stream_frame_type(offset: u64, fin: bool) -> u8 {
    let flags = if fin { 0x0b } else { 0x0a };
    if offset == 0 { flags } else { flags | 0x04 }
}

fn write_stream_offset(packet: &mut [u8], at: usize, offset: u64) -> usize {
    if offset == 0 {
        return at;
    }
    write_varint(packet, at, offset)
}

fn stream_payload_bytes(id: u64, offset: u64, length_bytes: u64, pn_bytes: usize) -> usize {
    let offset_bytes = if offset == 0 { 0 } else { varint_len(offset) };
    let frame_bytes =
        1 + varint_len(id) + offset_bytes + varint_len(length_bytes) + length_bytes as usize;
    frame_bytes.max(4 - pn_bytes)
}

/// RFC 9001 section 5.4.2: PADDING until the packet number and payload
/// together hold at least four octets, so the sample is complete.
fn padded_payload(packet: &mut [u8], header: usize, end: usize, octets: usize) -> usize {
    let mut payload = end - header;
    while octets + payload < 4 {
        packet[header + payload] = 0;
        payload += 1;
    }
    payload
}

/// Stand-ins for tests and measurement. Not cryptography.
pub mod testing {
    use super::{Aead, MASK, NONCE, SAMPLE, TAG};

    /// Not a cipher. XORs each payload octet with a key and nonce octet,
    /// tags header and ciphertext with a position-weighted checksum, and
    /// masks headers with the key XORed into the sample.
    pub struct Mask {
        pub key: [u8; 16],
    }

    impl Mask {
        fn pad(&self, nonce: &[u8; NONCE], i: usize) -> u8 {
            self.key[i % 16] ^ nonce[i % NONCE]
        }

        fn tag(
            &self,
            nonce: &[u8; NONCE],
            packet: &[u8],
            header: usize,
            payload: usize,
        ) -> [u8; TAG] {
            let mut tag = self.key;
            let mut k = 0;
            while k < NONCE {
                tag[k] ^= nonce[k];
                k += 1;
            }
            let mut i = 0;
            while i < header + payload {
                let slot = i % TAG;
                tag[slot] = tag[slot].wrapping_mul(31).wrapping_add(packet[i]);
                i += 1;
            }
            tag
        }
    }

    impl Aead for Mask {
        fn seal(
            &self,
            nonce: &[u8; NONCE],
            packet: &mut [u8],
            header: usize,
            payload: usize,
        ) -> bool {
            let mut i = 0;
            while i < payload {
                packet[header + i] ^= self.pad(nonce, i);
                i += 1;
            }
            let tag = self.tag(nonce, packet, header, payload);
            let mut j = 0;
            while j < TAG {
                packet[header + payload + j] = tag[j];
                j += 1;
            }
            true
        }

        fn open(
            &self,
            nonce: &[u8; NONCE],
            packet: &mut [u8],
            header: usize,
            payload: usize,
        ) -> bool {
            let tag = self.tag(nonce, packet, header, payload);
            let mut same = true;
            let mut j = 0;
            while j < TAG {
                same &= packet[header + payload + j] == tag[j];
                j += 1;
            }
            if !same {
                return false;
            }
            let mut i = 0;
            while i < payload {
                packet[header + i] ^= self.pad(nonce, i);
                i += 1;
            }
            true
        }

        fn mask(&self, sample: &[u8; SAMPLE]) -> [u8; MASK] {
            let mut out = [0u8; MASK];
            let mut i = 0;
            while i < MASK {
                out[i] = self.key[i] ^ sample[i];
                i += 1;
            }
            out
        }
    }
}
