//! The TCP table: the TCP layer, one entry per row, and the calls a TCP
//! socket's user makes. Each call is one host call of the layer, or one
//! read of it, on the row the handle names, made at the moment of the
//! set's last poll: the application calls after the poll, so at no earlier
//! moment, and TCP's own clock moves only with its segments.

use fictionet_core::layer::{Layer, Pulled, Rows, Takes};
use fictionet_core::{Address, Endpoint, Time};
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHopLimit, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpRowReport,
    TcpSetting, TcpState,
};
use fictionet_layer_tcp::{BufferSizes, Tcp, full_limit};

use super::{
    Full, InvalidHandle, ListenEndpoint, TcpBuffers, TcpEntry, TcpHandle, TcpMemory, TcpPlaces,
    Use, row_u32, tag_of,
};
use core::time::Duration;

/// Where a connection is in its life, in the names of RFC 9293 section 3.3.2.
///
/// [`TcpStatus::may_send`] and [`TcpStatus::may_recv`] answer most questions without it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum State {
    /// There is no connection, or it has ended.
    Closed,
    /// A listener waits for a client.
    Listen,
    /// You have asked for a connection, and the other side has not answered yet.
    SynSent,
    /// A client asks for a connection, and it is not open yet.
    SynReceived,
    /// The connection is open.
    Established,
    /// You closed your side, and the other side has not confirmed it yet.
    FinWait1,
    /// You closed your side, and the other side may still send.
    FinWait2,
    /// The other side sends no more, and you may still send.
    CloseWait,
    /// Both sides closed at the same time.
    Closing,
    /// Both sides have closed, the other one first. Its last confirmation is missing.
    LastAck,
    /// Both sides have closed, yours first. The socket stays in use for four minutes, so
    /// that late packets are not taken for those of a new connection.
    TimeWait,
}

/// The state a STATUS answer gives; CLOSED is no answer.
pub(super) const fn state_of(state: Option<TcpState>) -> State {
    match state {
        None => State::Closed,
        Some(TcpState::Listen) => State::Listen,
        Some(TcpState::SynSent) => State::SynSent,
        Some(TcpState::SynReceived) => State::SynReceived,
        Some(TcpState::Established) => State::Established,
        Some(TcpState::FinWait1) => State::FinWait1,
        Some(TcpState::FinWait2) => State::FinWait2,
        Some(TcpState::CloseWait) => State::CloseWait,
        Some(TcpState::Closing) => State::Closing,
        Some(TcpState::LastAck) => State::LastAck,
        Some(TcpState::TimeWait) => State::TimeWait,
    }
}

/// How a connection finds out how fast it may send.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Algorithm {
    /// The standard one, and the default (RFC 5681, RFC 6582).
    Reno,
    /// CUBIC, which gets faster sooner on fast connections over long ways (RFC 9438).
    #[cfg(feature = "cubic")]
    Cubic,
}

/// Whether `algorithm` is CUBIC (RFC 9438).
const fn is_cubic(algorithm: Algorithm) -> bool {
    #[cfg(feature = "cubic")]
    {
        matches!(algorithm, Algorithm::Cubic)
    }
    #[cfg(not(feature = "cubic"))]
    {
        let _ = algorithm;
        false
    }
}

/// What state a TCP connection is in, and how much data waits, at the moment you asked.
#[derive(Clone, Copy, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each is one of RFC 9293's questions about the connection"
)]
pub struct TcpStatus {
    /// Where the connection is in its life.
    pub state: State,
    /// Whether the socket listens or has a connection that has not ended.
    pub is_open: bool,
    /// Whether it is a listener that waits for a client.
    pub is_listening: bool,
    /// Whether there is a connection, open or not yet, that has not ended.
    pub is_active: bool,
    /// Whether the connection is open for sending: the other side has answered, and you
    /// have not closed your side.
    ///
    /// You can give data to send before that. It waits.
    pub may_send: bool,
    /// Whether data may still come, or some is left to read.
    pub may_recv: bool,
    /// Whether the connection is open for sending and there is room now.
    pub can_send: bool,
    /// Whether data has arrived that you have not read.
    pub can_recv: bool,
    /// The size of the receive buffer, in bytes.
    pub recv_capacity: usize,
    /// The size of the send buffer, in bytes.
    pub send_capacity: usize,
    /// How many bytes have arrived that you have not read.
    pub recv_queue: usize,
    /// How many bytes the other side has not confirmed yet, those that are still to be sent
    /// included.
    pub send_queue: usize,
    /// The address and port on this side, if there is a connection.
    pub local: Option<Endpoint>,
    /// The address and port of the other side, if there is a connection.
    pub remote: Option<Endpoint>,
    /// What the listener listens on, or the one that this connection was made to.
    pub listen: ListenEndpoint,
}

/// The settings of a TCP connection or listener. Those you leave out keep their default.
///
/// ```
/// # use fictionet_stack::sockets::TcpOptions;
/// # use core::time::Duration;
///
/// let options = TcpOptions::new()
///     .timeout(Some(Duration::from_secs(20)))
///     .nagle(false);
/// assert_eq!(options.get_keep_alive(), None); // the default
/// ```
#[derive(Clone, Copy, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each is one setting of RFC 9293 or RFC 7323"
)]
#[must_use]
pub struct TcpOptions {
    pub(crate) timeout: Option<Duration>,
    pub(crate) keep_alive: Option<Duration>,
    pub(crate) ack_delay: Option<Duration>,
    pub(crate) nagle_enabled: bool,
    pub(crate) hop_limit: Option<u8>,
    pub(crate) tos: u8,
    pub(crate) congestion_control: Algorithm,
    pub(crate) timestamps: bool,
}

impl TcpOptions {
    /// The default of every setting.
    pub const fn new() -> Self {
        Settings::NEW.options()
    }

    /// Ends the connection when the other machine does not answer `connect`, or does not
    /// confirm your data, for this long.
    ///
    /// By default there is no such limit, and a connection gives up after about three
    /// minutes. An open connection with nothing to send is not affected: see
    /// [`keep_alive`](Self::keep_alive). Nor is one whose other machine answers that it has
    /// no room, because its program does not read (RFC 9293 section 3.8.6.1).
    ///
    /// A limit longer than that does not hold yet: a connection whose packets get no answer
    /// ends after about three minutes all the same.
    ///
    /// This is the user timeout of RFC 9293 section 3.9.1.1. It is read back in whole
    /// milliseconds. A part of one counts as a whole one.
    pub const fn timeout(mut self, timeout: Option<Duration>) -> Self {
        self.timeout = timeout;
        self
    }

    /// Asks the other side after this much silence whether it is still there, and again after
    /// the same time if it does not answer. After nine questions without an answer the
    /// connection ends. By default it is off.
    ///
    /// It counts in whole milliseconds, and a part of one counts as a whole one. RFC 9293
    /// section 3.8.4 calls the question a keep-alive.
    pub const fn keep_alive(mut self, interval: Option<Duration>) -> Self {
        self.keep_alive = interval;
        self
    }

    /// How long the connection may wait before it confirms data that has arrived, so that one
    /// packet confirms more, or carries your answer too. `None`: not at all.
    ///
    /// The default is 10 milliseconds, and the most is 200. It counts in whole milliseconds,
    /// and a part of one counts as a whole one.
    pub const fn ack_delay(mut self, delay: Option<Duration>) -> Self {
        self.ack_delay = delay;
        self
    }

    /// Whether small pieces of data wait until the other side has confirmed the ones before, so
    /// that they travel in fewer packets. The default is `true`.
    ///
    /// Turn it off where every short message has to go at once, as in a game or a terminal.
    /// Other systems call that `TCP_NODELAY`. The rule is Nagle's algorithm (RFC 9293 section
    /// 3.7.4).
    pub const fn nagle(mut self, on: bool) -> Self {
        self.nagle_enabled = on;
        self
    }

    /// Through how many routers a packet may go before it is dropped. `None`, the default,
    /// leaves it to the network.
    ///
    /// Zero is refused by the call that takes these settings.
    pub const fn hop_limit(mut self, hops: Option<u8>) -> Self {
        self.hop_limit = hops;
        self
    }

    /// Marks the packets for routers that treat some traffic differently. The default is 0,
    /// no mark.
    ///
    /// This is the byte of the Diffserv field. TCP sets its two low bits itself (RFC 3168).
    pub const fn tos(mut self, tos: u8) -> Self {
        self.tos = tos;
        self
    }

    /// How the connection finds out how fast it may send. The default is [`Algorithm::Reno`].
    pub const fn congestion_control(mut self, algorithm: Algorithm) -> Self {
        self.congestion_control = algorithm;
        self
    }

    /// Whether to offer the other side to put the time into each packet, by which both measure
    /// the delay better. The default is `false`.
    ///
    /// It is agreed when the connection is made, so later changes do nothing (RFC 7323).
    pub const fn timestamps(mut self, on: bool) -> Self {
        self.timestamps = on;
        self
    }

    /// What [`timeout`](Self::timeout) is set to.
    #[must_use]
    pub const fn get_timeout(&self) -> Option<Duration> {
        self.timeout
    }

    /// What [`keep_alive`](Self::keep_alive) is set to.
    #[must_use]
    pub const fn get_keep_alive(&self) -> Option<Duration> {
        self.keep_alive
    }

    /// What [`ack_delay`](Self::ack_delay) is set to.
    #[must_use]
    pub const fn get_ack_delay(&self) -> Option<Duration> {
        self.ack_delay
    }

    /// What [`nagle`](Self::nagle) is set to.
    #[must_use]
    pub const fn get_nagle(&self) -> bool {
        self.nagle_enabled
    }

    /// What [`hop_limit`](Self::hop_limit) is set to.
    #[must_use]
    pub const fn get_hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// What [`tos`](Self::tos) is set to.
    #[must_use]
    pub const fn get_tos(&self) -> u8 {
        self.tos
    }

    /// What [`congestion_control`](Self::congestion_control) is set to.
    #[must_use]
    pub const fn get_congestion_control(&self) -> Algorithm {
        self.congestion_control
    }

    /// What [`timestamps`](Self::timestamps) is set to.
    #[must_use]
    pub const fn get_timestamps(&self) -> bool {
        self.timestamps
    }
}

impl Default for TcpOptions {
    fn default() -> Self {
        Self::new()
    }
}

/// Why `listen` was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ListenError {
    /// The handle names no live socket of this set.
    InvalidHandle,
    /// The socket has a connection.
    InvalidState,
    /// The port is zero.
    Unaddressable,
}

/// Why `connect` was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConnectError {
    /// The handle names no live socket of this set.
    InvalidHandle,
    /// The socket has a connection, or a connection of the set has the
    /// same four ends (RFC 9293 section 3.10.1).
    InvalidState,
    /// An address or port is unspecified, or the remote is no address a
    /// connection goes to.
    Unaddressable,
}

/// Why this side of a connection could not be closed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CloseError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// The connection has already ended, or there never was one. (Linux: `ENOTCONN`.)
    InvalidState,
}

/// Why nothing could be sent on a connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// You said that you send no more, or the connection has ended.
    InvalidState,
    /// There is no room now. Try again after a later poll.
    WouldBlock,
    /// You said you wrote more bytes than you had room for, or there was a poll since
    /// you got the room.
    InvalidCount,
}

/// Why a connection gives no data.
///
/// `WouldBlock` and `Finished` are not failures: the first means "not now", and the
/// second is the normal end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecvError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// You closed this side before the connection was open.
    InvalidState,
    /// Nothing has arrived. Try again after a later poll.
    WouldBlock,
    /// The other side sends no more, and you have read everything.
    Finished,
    /// The other side cut the connection, and you have read everything that arrived
    /// before. (Linux: `ECONNRESET`.)
    Reset,
    /// The other side did not take the connection, most often because the port is not
    /// open there. (Linux: `ECONNREFUSED`.)
    Refused,
    /// The other side stopped answering, and you have read everything that arrived
    /// before. (Linux: `ETIMEDOUT`.)
    TimedOut,
    /// You said you read more bytes than you were shown.
    InvalidCount,
}

/// Why the settings of a TCP socket were refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptionsError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// A hop limit of zero.
    InvalidOption,
}

/// A time that never comes: no user timeout, no keep-alive.
const FAR: u64 = u64::MAX;

/// The longest delayed-ACK time in milliseconds, the TCP layer's. RFC 9293
/// section 3.8.6.3 requires a delay under half a second.
const MAX_ACK_DELAY_MS: u64 = 200;

/// The ephemeral ports there are (RFC 6056 section 3.3.1).
pub(super) const EPHEMERAL_COUNT: u32 = 0x1_0000 - fictionet_layer_tcp::EPHEMERAL_FIRST as u32;

/// The settings a socket keeps: given to its row as `Set` calls after each
/// OPEN, which resets a row's settings.
#[derive(Clone, Copy, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each is one setting the layer takes"
)]
pub struct Settings {
    pub(crate) ack_delay_ms: u64,
    pub(crate) timestamps: bool,
    pub(crate) nagle: bool,
    pub(crate) hop_limit: Option<u8>,
    pub(crate) tos: u8,
    pub(crate) algorithm: Algorithm,
    /// As the program asked for it: read back rounded down, counted rounded
    /// up.
    pub(crate) user_timeout_us: u64,
    pub(crate) keep_alive_ms: u64,
}

impl Settings {
    /// A row's settings after an OPEN (the TCP layer's defaults).
    pub(crate) const OPENED: Self = Self {
        ack_delay_ms: 0,
        timestamps: false,
        nagle: true,
        hop_limit: None,
        tos: 0,
        algorithm: Algorithm::Reno,
        user_timeout_us: FAR,
        keep_alive_ms: FAR,
    };

    /// A new socket's: a delayed ACK of 10 ms.
    pub(crate) const NEW: Self = Self {
        ack_delay_ms: 10,
        ..Self::OPENED
    };

    /// These settings as the program reads them.
    const fn options(&self) -> TcpOptions {
        let ack_delay = if self.ack_delay_ms == 0 {
            None
        } else {
            Some(Duration::from_millis(self.ack_delay_ms))
        };
        TcpOptions {
            timeout: user_timeout(self.user_timeout_us),
            keep_alive: duration_or_none(self.keep_alive_ms),
            ack_delay,
            nagle_enabled: self.nagle,
            hop_limit: self.hop_limit,
            tos: self.tos,
            congestion_control: self.algorithm,
            timestamps: self.timestamps,
        }
    }
}

/// A duration in milliseconds, a part of one as a whole one, `FAR` for none.
const fn millis_or_far(duration: Option<Duration>) -> u64 {
    match duration {
        Some(d) => Time::micros_of(d).div_ceil(1000),
        None => FAR,
    }
}

/// A span of whole milliseconds, `None` for `FAR`.
const fn duration_or_none(ms: u64) -> Option<Duration> {
    if ms == FAR {
        None
    } else {
        Some(Duration::from_millis(ms))
    }
}

/// A user timeout in microseconds, `FAR` for none. The longest is one less.
const fn user_timeout_us(timeout: Option<Duration>) -> u64 {
    match timeout {
        Some(d) => {
            let us = Time::micros_of(d);
            if us == FAR { FAR - 1 } else { us }
        }
        None => FAR,
    }
}

/// The user timeout the program reads back.
const fn user_timeout(us: u64) -> Option<Duration> {
    if us == FAR {
        None
    } else {
        Some(Duration::from_millis(us.div_ceil(1000)))
    }
}

/// The user timeout TCP counts, in milliseconds, `FAR` for none.
const fn counted_user_timeout(us: u64) -> u64 {
    if us == FAR {
        FAR
    } else {
        full_limit(us.div_ceil(1000))
    }
}

/// The delayed-ACK time in milliseconds for `duration`, at most
/// [`MAX_ACK_DELAY_MS`]; zero for none.
const fn ack_delay_ms(duration: Option<Duration>) -> u64 {
    let ms = match duration {
        Some(d) => Time::micros_of(d).div_ceil(1000),
        None => 0,
    };
    if ms > MAX_ACK_DELAY_MS {
        MAX_ACK_DELAY_MS
    } else {
        ms
    }
}

/// The `Set` call for a hop limit.
const fn hop_limit_setting(hop_limit: Option<u8>) -> TcpSetting {
    match hop_limit {
        Some(v) => TcpSetting::HopLimit(TcpHopLimit::Set(v)),
        None => TcpSetting::HopLimit(TcpHopLimit::Default),
    }
}

/// The ICMP message TCP reported, with the four octets after the checksum
/// read as zero (TCP's report does not carry them).
const fn icmp_message(kind: u8, code: u8) -> IcmpMessage {
    IcmpMessage {
        kind,
        code,
        rest: [0; 4],
    }
}

/// The ephemeral port after `port`, round the range (RFC 6056 section
/// 3.3.1, Algorithm 1).
pub(super) const fn next_ephemeral(port: u16) -> u16 {
    let first = fictionet_layer_tcp::EPHEMERAL_FIRST;
    if (port == u16::MAX) | (port < first) {
        first
    } else {
        port + 1
    }
}

/// What `listen` binds the OPEN to.
pub(super) const fn bound_of(address: Option<Address>) -> TcpBound {
    match address {
        None => TcpBound::Any,
        Some(Address::V4(o)) => TcpBound::V4(u32::from_be_bytes(o)),
        Some(Address::V6(o)) => TcpBound::V6(u128::from_be_bytes(o)),
    }
}

/// The octets of both buffers.
const fn octets(sizes: &BufferSizes) -> usize {
    sizes.receive_bytes.saturating_add(sizes.send_bytes)
}

/// Whether the buffers of a row with the sizes `a` have fewer octets than those
/// of one with the sizes `b`, or as many and it holds fewer early runs.
const fn smaller(a: &BufferSizes, b: &BufferSizes) -> bool {
    (octets(a) < octets(b)) | ((octets(a) == octets(b)) & (a.early_runs < b.early_runs))
}

/// The TCP table.
#[allow(
    clippy::struct_excessive_bools,
    reason = "marks of the layer's state, each read on its own path"
)]
pub struct TcpSockets<TM: TcpMemory> {
    /// The set's identity, in every handle it gives.
    set: u32,
    /// The TCP layer.
    pub(crate) host: Tcp<TM>,
    pub(crate) entries: TM::Entries,
    /// Rows a handle names.
    pub(crate) count: usize,
    /// The moment of the set's last poll, in milliseconds.
    pub(crate) now: u64,
    /// The moment the layer's egress is next asked: zero after an input
    /// (a segment, a host call, the link resolved); after an egress, the
    /// moment the layer next has work with no new input (`Tcp::idle_wake`).
    pub(crate) due_at: u64,
    /// The layer had an input since its last egress.
    pub(crate) input: bool,
    /// The layer had an input, ran its egress or had a report, or
    /// `send_room` gave a room, since the last poll ended.
    pub(crate) touched: bool,
    /// A host call changed a connection since the set last said so.
    pub(crate) called: bool,
    /// The layer's reports came up since the set last said so.
    pub(crate) reported: bool,
    /// The layer may have work with no socket named: a reset owed for a
    /// segment, or a row a removed socket left.
    pub(crate) pending: bool,
    /// Polls that ended with a room given, for the room `send_room` gave.
    pub(crate) epoch: u64,
    /// `send_room` gave a room since the last poll ended.
    pub(crate) room_given: bool,
}

/// Forgets every room given, when the count of polls starts again at zero:
/// a later room is told from them by that count alone.
#[cold]
#[inline(never)]
pub(super) fn forget_rooms(entries: &mut [TcpEntry]) {
    let mut at = 0;
    while at < entries.len() {
        if let Some(e) = entries.get_mut(at) {
            e.room = 0;
        }
        at += 1;
    }
}

impl<TM: TcpMemory> Clone for TcpSockets<TM>
where
    Tcp<TM>: Clone,
    TM::Entries: Clone,
{
    fn clone(&self) -> Self {
        Self {
            set: self.set,
            host: self.host.clone(),
            entries: self.entries.clone(),
            count: self.count,
            now: self.now,
            due_at: self.due_at,
            input: self.input,
            touched: self.touched,
            called: self.called,
            reported: self.reported,
            pending: self.pending,
            epoch: self.epoch,
            room_given: self.room_given,
        }
    }
}

impl<TM: TcpMemory> TcpSockets<TM> {
    pub(crate) const fn new(set: u32, host: Tcp<TM>, entries: TM::Entries) -> Self {
        Self {
            set,
            host,
            entries,
            count: 0,
            now: 0,
            due_at: u64::MAX,
            input: false,
            touched: false,
            called: false,
            reported: false,
            pending: false,
            epoch: 0,
            room_given: false,
        }
    }

    /// The layer's rows.
    pub(crate) fn rows(&self) -> usize {
        Rows::count(self.host.memory())
    }

    /// Whether there is one entry per row; every entry is made free.
    pub(crate) fn entries_match(&mut self) -> bool {
        let rows = self.rows();
        let entries = self.entries.as_mut();
        if entries.len() != rows {
            return false;
        }
        let mut at = 0;
        while at < rows {
            entries[at] = TcpEntry::EMPTY;
            at += 1;
        }
        true
    }

    /// Whether each row has memory, or none has where a row takes it at the open.
    pub(crate) fn memory_matches(&self) -> bool {
        let rows = self.rows();
        let mut at = 0;
        while at < rows {
            if self.host.has_memory(at) == TM::AT_OPEN {
                return false;
            }
            at += 1;
        }
        true
    }

    /// The layer had an input.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) const fn mark_input(&mut self) {
        self.due_at = 0;
        self.input = true;
        self.touched = true;
    }

    /// Whether the layer's egress is asked at `now`: it had an input since,
    /// or its quiet time is over.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) const fn egress_due(&self, now: u64) -> bool {
        now >= self.due_at
    }

    /// After the layer's egress: when it had no input and sent nothing,
    /// the layer is quiet until `Tcp::idle_wake` says it has work.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn egress_done(&mut self, sent: bool) {
        if !(sent | self.input) {
            self.due_at = self.host.idle_wake();
        }
        self.input = false;
        self.touched = true;
    }

    /// Pulls every report the layer holds (one compare when it holds
    /// none): a soft ICMP error and the octets a connection abandoned are
    /// kept in the socket's entry, the others are read in the connection's
    /// state. True if there was one.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn pull_reports(&mut self, now: u64) -> bool {
        if !self.pull_one(now) {
            return false;
        }
        self.keep_reports(now);
        true
    }

    #[cold]
    #[inline(never)]
    fn keep_reports(&mut self, now: u64) {
        while self.pull_one(now) {}
    }

    /// Takes one report and keeps it; whether there was one.
    fn pull_one(&mut self, now: u64) -> bool {
        match Takes::pull(&mut self.host, now) {
            Pulled::Nothing => false,
            Pulled::Taken => true,
            Pulled::Up(notice) => {
                if let Notice::Report(TcpRowReport { name, report }) = notice {
                    self.keep_report(name, report);
                }
                true
            }
        }
    }

    fn keep_report(&mut self, name: TcpName, report: TcpReport) {
        if let Some(entry) = self.entries.as_mut().get_mut(name.row) {
            let opened = entry.opened;
            if !matches!(opened, Some(g) if g == name.generation) {
                return;
            }
            match report {
                TcpReport::Icmp { kind, code, .. } => entry.icmp = Some(icmp_message(kind, code)),
                TcpReport::Abandoned { octets } => {
                    entry.abandoned = entry.abandoned.saturating_add(octets);
                }
                _ => {}
            }
        }
    }

    /// Whether entry `at` is leaving.
    fn leaving(&self, at: usize) -> bool {
        match self.entries.as_ref().get(at) {
            Some(e) => {
                let state = e.state;
                matches!(state, Use::Leaving)
            }
            None => false,
        }
    }

    /// Frees the entries of removed sockets whose rows owe nothing more.
    /// True if the layer had a report, which is pulled first.
    #[cold]
    #[inline(never)]
    pub(crate) fn sweep_leaving(&mut self, now: u64) -> bool {
        let reported = self.pull_reports(now);
        let rows = self.rows();
        let mut at = 0;
        while at < rows {
            if self.leaving(at)
                && self.settle(at)
                && let Some(e) = self.entries.as_mut().get_mut(at)
            {
                e.state = Use::Free;
            }
            at += 1;
        }
        reported
    }

    /// Whether the row at `at` settled ([`Tcp::settle`]). It has then given its
    /// memory back, when rows take it at the open.
    fn settle(&mut self, at: usize) -> bool {
        self.give_memory_back(at);
        self.host.settle(at)
    }

    /// Gives back the memory of the row at `at` when rows take it at the open and
    /// the row needs it no more ([`Tcp::refit`]).
    fn give_memory_back(&mut self, at: usize) {
        if TM::AT_OPEN
            && self.host.has_memory(at)
            && let Some(none) = TM::row_memory(self.host.memory_mut(), &TcpPlaces::NONE)
        {
            self.host.refit(at, none);
        }
    }

    /// Whether a removed socket's row still owes something.
    pub(crate) fn any_leaving(&self) -> bool {
        let rows = self.rows();
        let mut at = 0;
        while at < rows {
            if self.leaving(at) {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Whether the layer may have work: a named socket, or with none a
    /// reset owed or a removed socket's row.
    #[inline]
    pub(crate) const fn live(&self) -> bool {
        (self.count > 0) | self.pending
    }

    /// After a poll that marked the layer pending: frees the entries whose
    /// rows settled, and keeps the mark while the layer still has work.
    /// True if the layer had a report.
    #[cold]
    #[inline(never)]
    pub(crate) fn settle_pending(&mut self) -> bool {
        let reported = self.sweep_leaving(self.now);
        self.pending =
            self.any_leaving() || ((self.count == 0) && (Layer::wake(&self.host) != u64::MAX));
        reported
    }

    /// Names a free row with memory for `buffers`: some it takes now, or, when
    /// rows keep what they have, that of the free row with the fewest octets that
    /// has enough.
    pub(crate) fn add(&mut self, buffers: &TcpBuffers) -> Result<TcpHandle, Full> {
        let found = if TM::AT_OPEN {
            self.fitted_row(buffers)
        } else {
            self.free_row(&buffers.sizes())
        };
        match found {
            Some(at) => self.name(at),
            None => Err(Full),
        }
    }

    /// A free row, or a new one when none is free, on memory for `buffers` that it
    /// has just taken; `None` when it is refused.
    fn fitted_row(&mut self, buffers: &TcpBuffers) -> Option<usize> {
        let rows = self.rows();
        let at = match self.first_free() {
            Some(at) => at,
            None if self.grow() => rows,
            None => return None,
        };
        let places = TcpPlaces::at_open(buffers);
        if let Some(memory) = TM::row_memory(self.host.memory_mut(), &places)
            && self.host.refit(at, memory)
        {
            Some(at)
        } else {
            None
        }
    }

    /// Makes one more row, free and with no memory; `false` when there is no
    /// room for it or when a handle could not name it. The other rows stay as
    /// they are.
    fn grow(&mut self) -> bool {
        row_u32(self.rows()).is_some() && TM::grow(self.host.memory_mut(), &mut self.entries)
    }

    /// The first free row.
    fn first_free(&self) -> Option<usize> {
        let rows = self.rows();
        let mut at = 0;
        while at < rows {
            if self.free(at) {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// Of the free rows with at least the sizes `least`, the one whose buffers have
    /// the fewest octets, then the one that holds the fewest early runs, and of
    /// several the first.
    fn free_row(&self, least: &BufferSizes) -> Option<usize> {
        let rows = self.rows();
        let (mut found, mut fewest) = (
            None,
            BufferSizes {
                receive_bytes: usize::MAX,
                send_bytes: usize::MAX,
                early_runs: usize::MAX,
            },
        );
        let mut at = 0;
        while (at < rows) && smaller(least, &fewest) {
            let held = self.buffer_sizes(at);
            if self.free(at)
                && (held.receive_bytes >= least.receive_bytes)
                && (held.send_bytes >= least.send_bytes)
                && (held.early_runs >= least.early_runs)
                && smaller(&held, &fewest)
            {
                (found, fewest) = (Some(at), held);
            }
            at += 1;
        }
        found
    }

    /// Whether entry `at` can name a socket.
    fn free(&self, at: usize) -> bool {
        match self.entries.as_ref().get(at) {
            Some(e) => {
                let state = e.state;
                matches!(state, Use::Free) && (e.generation < u32::MAX)
            }
            None => false,
        }
    }

    /// The sizes of the row at `at`, zero past the last.
    fn buffer_sizes(&self, at: usize) -> BufferSizes {
        match self.host.buffer_sizes(at) {
            Some(sizes) => sizes,
            None => BufferSizes {
                receive_bytes: 0,
                send_bytes: 0,
                early_runs: 0,
            },
        }
    }

    /// Names the free row at `at`.
    fn name(&mut self, at: usize) -> Result<TcpHandle, Full> {
        let set = self.set;
        let (Some(e), Some(row)) = (self.entries.as_mut().get_mut(at), row_u32(at)) else {
            return Err(Full);
        };
        let generation = e.generation + 1;
        *e = TcpEntry::EMPTY;
        let tag = tag_of(set, generation);
        e.generation = generation;
        e.tag = tag;
        e.state = Use::Named;
        self.count += 1;
        Ok(TcpHandle { tag, row })
    }

    /// The row `h` names, when it names a live socket of set `set`.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn row_of(&self, h: TcpHandle) -> Result<usize, InvalidHandle> {
        let at = h.row as usize;
        match self.entries.as_ref().get(at) {
            Some(e) if e.tag == h.tag => Ok(at),
            _ => Err(InvalidHandle),
        }
    }

    /// The handle naming row `at`, if one does.
    pub(crate) fn handle_at(&self, at: usize) -> Option<TcpHandle> {
        match self.entries.as_ref().get(at) {
            Some(e) => {
                let state = e.state;
                match (state, row_u32(at)) {
                    (Use::Named, Some(row)) => Some(TcpHandle { tag: e.tag, row }),
                    _ => None,
                }
            }
            None => None,
        }
    }

    /// The connection the socket at `at` opened last, if its entry has one.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(super) fn name_at(&self, at: usize) -> Option<TcpName> {
        match self.entries.as_ref().get(at) {
            Some(e) => match e.opened {
                Some(generation) => Some(TcpName {
                    row: at,
                    generation,
                }),
                None => None,
            },
            None => None,
        }
    }

    /// The entry at `at` stops naming a socket; its row leaves once it
    /// settles.
    fn leave(&mut self, at: usize) {
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.state = Use::Leaving;
            e.tag = 0;
            e.opened = None;
            e.room = 0;
        }
        self.count = self.count.saturating_sub(1);
        self.pending = true;
        self.mark_input();
    }

    /// Removes the socket at `at`, aborting its connection.
    pub(crate) fn remove(&mut self, at: usize) {
        if matches!(self.host.abort_at(self.now, at), Some(true)) {
            self.called = true;
        }
        self.leave(at);
        self.free_if_settled(at);
    }

    /// Releases the socket at `at`: its connection closes gracefully in a
    /// row the layer keeps. With no connection, the socket is removed.
    pub(crate) fn release(&mut self, at: usize) {
        let released = match self.name_at(at) {
            Some(name) => matches!(
                self.host.host_call(self.now, TcpHostCall::Release { name }),
                TcpHostAnswer::Taken
            ),
            None => false,
        };
        if !released {
            self.remove(at);
            return;
        }
        self.called = true;
        self.leave(at);
        self.give_memory_back(at);
    }

    /// Frees the leaving entry at `at` when its row owes nothing.
    fn free_if_settled(&mut self, at: usize) {
        let _ = self.pull_reports(self.now);
        if self.settle(at)
            && let Some(e) = self.entries.as_mut().get_mut(at)
        {
            e.state = Use::Free;
        }
    }
}

impl<TM: TcpMemory> TcpSockets<TM> {
    /// The state of the socket at `at`.
    pub(super) fn state_at(&self, at: usize) -> State {
        state_of(self.host.row_state(at))
    }

    /// Whether the other end acknowledged the SYN of the connection on the
    /// socket `h`; false when `h` names no live socket.
    pub(super) fn syn_acknowledged(&self, h: TcpHandle) -> bool {
        match self.row_of(h) {
            Ok(at) => self.host.row_syn_acknowledged(at),
            Err(_) => false,
        }
    }

    /// The socket at `at` as its user reads it.
    #[allow(
        clippy::inline_always,
        reason = "a caller that reads one field pays for that field alone"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn status_at(&self, at: usize) -> TcpStatus {
        let state = self.state_at(at);
        let st = match self.name_at(at) {
            Some(name) => self.host.status(name),
            None => None,
        };
        let (recv_queue, send_queue, local, remote) = match st {
            Some(s) if !matches!(state, State::Listen) => (
                s.ready,
                s.queued,
                Some(Endpoint {
                    address: s.local_address,
                    port: s.local_port,
                }),
                Some(Endpoint {
                    address: s.remote_address,
                    port: s.remote_port,
                }),
            ),
            Some(s) => (s.ready, s.queued, None, None),
            None => (self.host.row_unread(at), 0, None, None),
        };
        let capacity = self.buffer_sizes(at);
        TcpStatus {
            state,
            is_open: !matches!(state, State::Closed | State::TimeWait),
            is_listening: matches!(state, State::Listen),
            is_active: !matches!(state, State::Closed | State::Listen | State::TimeWait),
            may_send: self.host.row_may_send(at),
            may_recv: self.host.row_may_recv(at),
            can_send: self.host.row_can_send(at),
            can_recv: self.host.row_ready(at),
            recv_capacity: capacity.receive_bytes,
            send_capacity: capacity.send_bytes,
            recv_queue,
            send_queue,
            local,
            remote,
            listen: self.listened_at(at, state),
        }
    }

    /// What the socket at `at` listens on or listened on, in a state with
    /// a connection.
    fn listened_at(&self, at: usize, state: State) -> ListenEndpoint {
        if matches!(state, State::Closed) {
            return ListenEndpoint::default();
        }
        match self.entries.as_ref().get(at) {
            Some(e) => e.listen,
            None => ListenEndpoint::default(),
        }
    }

    /// The socket's settings.
    fn settings_at(&self, at: usize) -> Settings {
        match self.entries.as_ref().get(at) {
            Some(e) => e.settings,
            None => Settings::NEW,
        }
    }

    /// The status of the socket `h` names in set `set`.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    #[allow(
        clippy::inline_always,
        reason = "a caller that reads one field pays for that field alone"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn status(&self, h: TcpHandle) -> Result<TcpStatus, InvalidHandle> {
        let at = self.row_of(h)?;
        Ok(self.status_at(at))
    }

    /// The settings of the socket `h` names.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    pub fn options(&self, h: TcpHandle) -> Result<TcpOptions, InvalidHandle> {
        let at = self.row_of(h)?;
        Ok(self.settings_at(at).options())
    }

    /// [`TcpCalls::set_options`](super::TcpCalls::set_options).
    pub(super) fn set_options(
        &mut self,
        h: TcpHandle,
        options: &TcpOptions,
    ) -> Result<(), OptionsError> {
        let Ok(at) = self.row_of(h) else {
            return Err(OptionsError::InvalidHandle);
        };
        if matches!(options.hop_limit, Some(0)) {
            return Err(OptionsError::InvalidOption);
        }
        let old = self.settings_at(at);
        let new = Settings {
            ack_delay_ms: ack_delay_ms(options.ack_delay),
            timestamps: options.timestamps,
            nagle: options.nagle_enabled,
            hop_limit: options.hop_limit,
            tos: options.tos,
            algorithm: options.congestion_control,
            user_timeout_us: user_timeout_us(options.timeout),
            keep_alive_ms: millis_or_far(options.keep_alive),
        };
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.settings = new;
        }
        if let Some(name) = self.name_at(at) {
            self.give_changed(name, &old, &new);
        }
        Ok(())
    }

    /// Gives the connection `name` each setting of `new` that differs from
    /// `old`.
    #[inline]
    fn give_changed(&mut self, name: TcpName, old: &Settings, new: &Settings) {
        if !same_settings(old, new) {
            self.give_each(name, old, new);
        }
    }

    #[cold]
    #[inline(never)]
    fn give_each(&mut self, name: TcpName, old: &Settings, new: &Settings) {
        if new.ack_delay_ms != old.ack_delay_ms {
            self.give(name, TcpSetting::AckDelayMs(new.ack_delay_ms));
        }
        if new.timestamps != old.timestamps {
            self.give(name, TcpSetting::Timestamps(new.timestamps));
        }
        if new.nagle != old.nagle {
            self.give(name, TcpSetting::Nagle(new.nagle));
        }
        if !same_hop_limit(new.hop_limit, old.hop_limit) {
            self.give(name, hop_limit_setting(new.hop_limit));
        }
        if new.tos != old.tos {
            self.give(name, TcpSetting::Tos(new.tos));
        }
        if !same_algorithm(new.algorithm, old.algorithm) {
            self.give(name, TcpSetting::Cubic(is_cubic(new.algorithm)));
        }
        if new.user_timeout_us != old.user_timeout_us {
            self.give(
                name,
                TcpSetting::UserTimeoutMs(counted_user_timeout(new.user_timeout_us)),
            );
        }
        if new.keep_alive_ms != old.keep_alive_ms {
            // The interval paces every keep-alive.
            self.give(name, TcpSetting::KeepAliveIntvlMs(new.keep_alive_ms));
            self.give(name, TcpSetting::KeepAliveMs(new.keep_alive_ms));
        }
    }

    /// One `Set` call on the connection `name`.
    fn give(&mut self, name: TcpName, setting: TcpSetting) {
        self.mark_input();
        let _ = self
            .host
            .host_call(self.now, TcpHostCall::Set { name, setting });
    }

    /// After an accepted OPEN on the socket at `at`: its entry names the
    /// connection, and the connection gets the socket's settings.
    #[inline]
    pub(super) fn finish_open(&mut self, at: usize, name: TcpName, listen: ListenEndpoint) {
        let settings = self.settings_at(at);
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.opened = Some(name.generation);
            e.icmp = None;
            e.abandoned = 0;
            e.listen = listen;
            e.room = 0;
            e.shown = 0;
        }
        self.called = true;
        self.mark_input();
        self.give_changed(name, &Settings::OPENED, &settings);
    }
}

/// Whether two hop limits are the same setting.
const fn same_hop_limit(a: Option<u8>, b: Option<u8>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

/// Whether two algorithms are the same.
const fn same_algorithm(a: Algorithm, b: Algorithm) -> bool {
    is_cubic(a) == is_cubic(b)
}

/// Whether two socket settings give a connection the same `Set` calls.
const fn same_settings(a: &Settings, b: &Settings) -> bool {
    (a.ack_delay_ms == b.ack_delay_ms)
        & (a.timestamps == b.timestamps)
        & (a.nagle == b.nagle)
        & same_hop_limit(a.hop_limit, b.hop_limit)
        & (a.tos == b.tos)
        & same_algorithm(a.algorithm, b.algorithm)
        & (a.user_timeout_us == b.user_timeout_us)
        & (a.keep_alive_ms == b.keep_alive_ms)
}
