//! The user's calls on one row (RFC 9293 section 3.10.1 to 3.10.6): OPEN,
//! SEND, RECEIVE, CLOSE, ABORT and STATUS, with the data read and written
//! in place in the row's buffers, each answered with the RFC's own error
//! where the RFC refuses it.

use fictionet_core::rtt::Tcp as Estimator;
#[cfg(feature = "trace")]
use fictionet_layer_tcp_trace_derive::traced;
use fictionet_proto_tcp::segment::{self, Network};

use crate::arrive::Seg;
use crate::assemble::Run;
use crate::congestion::Congestion;
use crate::conn::{
    Bound, COLD_DEFERRED, COLD_IW, COLD_RX, Cc, ChallengeLimit, CloseReport, Conn, DEFAULT_MSS_V4,
    DEFAULT_MSS_V6, Ecn, EcnState, Ends, Fin, FirstHandoff, IcmpReport, Idle, Isn, Nagle, Opened,
    RecvCold, ReopenState, Reset, RetransLimits, Sack, SendCold, Stamps, State, Timers, device_mss,
};
use crate::output::shift_for;
use crate::seq::{CYCLE, FAR};

/// Why a call was refused and not serviced (section 3.10): the RFC's
/// errors, each in its own words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallError {
    /// "error: connection does not exist" (sections 3.10.2 to 3.10.6,
    /// CLOSED STATE).
    ConnectionDoesNotExist,
    /// "error: connection closing" (sections 3.10.2 and 3.10.4): a SEND
    /// or CLOSE after CLOSE.
    ConnectionClosing,
    /// "error: connection already exists" (section 3.10.1): an OPEN on a
    /// connection in any state but CLOSED and LISTEN.
    ConnectionAlreadyExists,
    /// "error: remote socket unspecified" (section 3.10.1 and 3.10.2,
    /// LISTEN STATE): a passive OPEN or a SEND on a row in LISTEN, or an
    /// active OPEN without a remote socket.
    RemoteSocketUnspecified,
    /// An active OPEN to a broadcast or multicast address (section 3.9.1.1:
    /// "A TCP implementation MUST reject as an error a local OPEN call for
    /// an invalid remote IP address (e.g., a broadcast or multicast
    /// address) (MUST-46)").
    InvalidRemote,
    /// "error: insufficient resources" (sections 3.10.1, 3.10.2 and
    /// 3.10.3): an OPEN with no row to hold the connection, or a SEND of
    /// more octets than the send buffer has room for ("If there is
    /// insufficient space to remember this buffer, simply return "error:
    /// insufficient resources"").
    InsufficientResources,
    /// A passive OPEN conflicted with an existing non-SYN connection record
    /// on the same local port (RFC 9293 section 3.9.1.1, MUST-42).
    PortInUse,
}

/// What a RECEIVE finds (section 3.10.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Receive {
    /// Octets are ready, or the call waits for them: in LISTEN, SYN-SENT
    /// and SYN-RECEIVED it is "queued for processing after entering
    /// ESTABLISHED state", and in the synchronized states before the
    /// peer's FIN it waits for segments.
    Ready,
    /// "error: connection closing": the peer sent its FIN and every octet
    /// before it was read (CLOSE-WAIT, CLOSING, LAST-ACK, TIME-WAIT).
    Closing,
    /// "error: connection does not exist" (CLOSED STATE).
    DoesNotExist,
}

/// Whether `network`'s remote (destination) address is one no connection
/// may be opened to: an IPv4 multicast or limited broadcast address, or an
/// IPv6 multicast address (MUST-46).
#[must_use]
pub const fn invalid_remote(network: &Network) -> bool {
    match *network {
        // 224.0.0.0/4 (multicast) or 255.255.255.255 (limited broadcast).
        Network::V4 { destination, .. } => {
            ((0xe000_0000 <= destination) & (destination < 0xf000_0000))
                | (destination == 0xffff_ffff)
        }
        // ff00::/8.
        Network::V6 { destination, .. } => 0xff00_0000_0000_0000_0000_0000_0000_0000 <= destination,
    }
}

/// The first ephemeral port (RFC 6335 section 6: the Dynamic Ports,
/// 49152-65535).
pub const EPHEMERAL_FIRST: u16 = 49152;

/// The ephemeral port of an active OPEN that names no local port, from the
/// random value `draw` (RFC 6056 section 3.3.1, Algorithm 1:
/// "`next_ephemeral = min_ephemeral + (random() % num_ephemeral)`").
#[must_use]
pub const fn ephemeral_port(draw: u32) -> u16 {
    EPHEMERAL_FIRST + (draw % 16384) as u16
}

/// Whether `network`'s remote (destination) address is unspecified.
#[must_use]
pub const fn unspecified_remote(network: &Network) -> bool {
    match *network {
        Network::V4 { destination, .. } => destination == 0,
        Network::V6 { destination, .. } => destination == 0,
    }
}

impl<B, E> Conn<B, E> {
    /// The refusal of an active OPEN to `ends` (section 3.10.1), or `None`
    /// when it is carried out: "error: connection already exists" in every
    /// state but CLOSED and LISTEN, "error: remote socket unspecified"
    /// without a remote socket, and MUST-46's rejection of a broadcast or
    /// multicast remote.
    #[must_use]
    pub const fn open_active_refusal(&self, ends: &Ends) -> Option<CallError> {
        let state = self.incarnation.state;
        if !matches!(state, State::Closed | State::Listen) {
            return Some(CallError::ConnectionAlreadyExists);
        }
        if (ends.remote_port == 0) | unspecified_remote(&ends.network) {
            return Some(CallError::RemoteSocketUnspecified);
        }
        if invalid_remote(&ends.network) {
            return Some(CallError::InvalidRemote);
        }
        None
    }

    /// The refusal of a passive OPEN (section 3.10.1), or `None` in CLOSED:
    /// "error: remote socket unspecified" in LISTEN, "error: connection
    /// already exists" in the states after.
    #[must_use]
    pub const fn open_passive_refusal(&self) -> Option<CallError> {
        let state = self.incarnation.state;
        match state {
            State::Closed => None,
            State::Listen => Some(CallError::RemoteSocketUnspecified),
            _ => Some(CallError::ConnectionAlreadyExists),
        }
    }

    /// The refusal of a SEND (section 3.10.2), or `None` where it is
    /// queued: "error: connection closing" after CLOSE and in the states
    /// after this end's FIN, "error: connection does not exist" in CLOSED,
    /// "error: remote socket unspecified" in LISTEN.
    #[must_use]
    pub const fn send_refusal(&self) -> Option<CallError> {
        let fin = self.incarnation.send.fin;
        if !matches!(fin, Fin::None) {
            return Some(CallError::ConnectionClosing);
        }
        let state = self.incarnation.state;
        match state {
            State::SynSent | State::SynReceived | State::Established | State::CloseWait => None,
            State::Closed => Some(CallError::ConnectionDoesNotExist),
            State::Listen => Some(CallError::RemoteSocketUnspecified),
            _ => Some(CallError::ConnectionClosing),
        }
    }

    /// The refusal of a CLOSE (section 3.10.4), or `None` where it is
    /// carried out: "error: connection closing" after an earlier CLOSE
    /// and in the states after this end's FIN, "error: connection does not
    /// exist" in CLOSED.
    #[must_use]
    pub const fn close_refusal(&self) -> Option<CallError> {
        let fin = self.incarnation.send.fin;
        if !matches!(fin, Fin::None) {
            return Some(CallError::ConnectionClosing);
        }
        let state = self.incarnation.state;
        match state {
            State::Closed => Some(CallError::ConnectionDoesNotExist),
            State::Listen
            | State::SynSent
            | State::SynReceived
            | State::Established
            | State::CloseWait => None,
            _ => Some(CallError::ConnectionClosing),
        }
    }

    /// The refusal of an ABORT (section 3.10.5), or `None`: "error:
    /// connection does not exist" in CLOSED alone.
    #[must_use]
    pub const fn abort_refusal(&self) -> Option<CallError> {
        let state = self.incarnation.state;
        match state {
            State::Closed => Some(CallError::ConnectionDoesNotExist),
            _ => None,
        }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// The sending side, its ISS chosen when the first SYN is built
    /// (`seat_iss`), and the connection's timers stopped, the keep-alive
    /// counted from now.
    fn start_sending(&mut self) {
        self.seat_iss(0);
        self.incarnation.isn = Isn::Due;
        self.incarnation.soft_error = None;
        self.incarnation.send.window = 0;
        self.incarnation.send.max_window = 0;
        self.incarnation.send.fin = Fin::None;
        self.incarnation.send_cold = SendCold::EMPTY;
        self.incarnation.has_rx_ack_window = false;
        self.incarnation.last_rx_ack_window = 0;
        self.sacked.clear();
        self.send_buffer.clear();
        self.flight.clear();
        self.recv_buffer.clear();
        self.early.clear();
        self.incarnation.recv_cold = RecvCold::EMPTY;
        self.incarnation.recv.unacknowledged = 0;
        self.incarnation.recv.fin = false;
        self.incarnation.timers = Timers::NONE;
        self.incarnation.ack_owed = false;
        self.incarnation.agreed.stamps = Stamps::Off;
        self.incarnation.agreed.send_shift = 0;
        self.incarnation.agreed.scaling = crate::conn::Scaling::Off;
        self.incarnation.agreed.sack = Sack::Off;
        self.incarnation.agreed.ecn = Ecn::Off;
        self.incarnation.agreed.receive_shift = shift_for(self.recv_buffer.capacity());
        self.incarnation.retrans.una_since = self.now;
        self.incarnation.retrans.retry_since = self.now;
        self.incarnation.retrans.probe_since = FAR;
        self.incarnation.retrans.probe_at = FAR;
        self.incarnation.retrans.probe_seen = false;
        self.incarnation.retrans.r1_advised = false;
        self.incarnation.retrans.retransmissions = 0;
        self.incarnation.retrans.negative_advice_owed = false;
        self.incarnation.karn.active = false;
        self.incarnation.ecn = EcnState {
            enabled: self.settings.offer_ecn,
            ..EcnState::OFF
        };
        #[cfg(feature = "cubic")]
        {
            self.incarnation.cc.cubic = crate::congestion::Cubic::INITIAL;
        }
        self.incarnation.rtt_config = self.next_rtt_config;
        self.incarnation.rtt = Estimator::new(&self.incarnation.rtt_config);
        self.incarnation.min_rtt_sample = None;
        self.incarnation.congestion = Congestion::opened(
            DEFAULT_MSS_V4,
            self.incarnation.send.iss,
            crate::congestion::Repair::Partial,
        );
        // A reset an ABORT still owes is the deleted connection's: it stays
        // owed and goes before this one's first segment (section 3.10.5).
        self.incarnation.cold_mask &= !COLD_DEFERRED;
        self.settle_idle();
        self.start_idle();
        self.refresh_cold_mask();
    }

    /// Whether the row's ISS is still to be chosen: its first SYN is still
    /// to go, in SYN-SENT or SYN-RECEIVED with nothing sent (SND.NXT never
    /// past ISS), and no ISS was seated.
    #[must_use]
    pub const fn syn_unsent(&self) -> bool {
        if !matches!(self.incarnation.isn, Isn::Due) {
            return false;
        }
        if !matches!(self.incarnation.state, State::SynSent | State::SynReceived) {
            return false;
        }
        self.incarnation.send.max == self.incarnation.send.iss
    }

    /// Whether the row is in SYN-RECEIVED with its SYN,ACK not yet gone
    /// (SND.UNA = SND.MAX = ISS, the ISS seated or not): no SYN of this end
    /// exists.
    #[must_use]
    pub const fn syn_ack_unsent(&self) -> bool {
        matches!(self.incarnation.state, State::SynReceived)
            & (self.incarnation.send.max == self.incarnation.send.iss)
            & (self.incarnation.send.una == self.incarnation.send.iss)
    }

    /// Seats the ISS `iss` (wire value), lifted, while the first SYN has
    /// not gone (`syn_unsent`): the ISN is the clock's at the time that SYN
    /// is sent (RFC 9293 section 3.4.1). RFC 6582's `recover` is seated with
    /// it.
    #[cfg_attr(feature = "trace", traced(conn::seat_iss))]
    pub fn seat_iss(&mut self, iss: u32) {
        let start = CYCLE + u64::from(iss);
        if self.incarnation.send_cold.urgent_active {
            let off = crate::seq::sub0(
                self.incarnation.send_cold.urgent,
                self.incarnation.send.iss.saturating_add(1),
            );
            self.incarnation.send_cold.urgent = start.saturating_add(1).saturating_add(off);
        }
        self.incarnation.send.iss = start;
        self.incarnation.send.una = start;
        self.incarnation.send.next = start;
        self.incarnation.send.max = start;
        self.incarnation.send.wl2 = start;
        // RFC 6582 section 3.2 step 1: "recover is set to the initial send
        // sequence number".
        self.incarnation.congestion.recover = start;
        self.incarnation.isn = Isn::Seated;
    }

    /// Resets per-connection settings to their `Conn::closed` defaults so
    /// reusing a closed slot never leaks configuration from a prior
    /// incarnation.
    #[cold]
    #[inline(never)]
    pub(crate) const fn reset_settings(&mut self) {
        self.settings = crate::conn::Settings::DEFAULT;
        self.incarnation.retrans = RetransLimits::DEFAULT;
        self.incarnation.challenge = ChallengeLimit::DEFAULT;
        self.incarnation.ecn = EcnState::OFF;
        self.incarnation.cc = Cc::DEFAULT;
    }

    /// An active OPEN to `ends` at `now` (section 3.10.1): SYN-SENT; the
    /// SYN goes at the next pull, with the ISN chosen then. In LISTEN the
    /// connection changes from passive to active.
    ///
    /// # Errors
    ///
    /// `ConnectionAlreadyExists` when the row is neither CLOSED nor LISTEN;
    /// `RemoteSocketUnspecified` for a remote address or port of zero;
    /// `InvalidRemote` for a broadcast or multicast remote (MUST-46).
    pub fn open_active(&mut self, ends: Ends, now: u64) -> Result<(), CallError> {
        self.open_active_with_mtu(ends, now, 0)
    }

    /// Opens actively using the device's IP MTU for the local MSS.
    ///
    /// # Errors
    ///
    /// As for [`Conn::open_active`].
    #[cfg_attr(feature = "trace", traced(conn::open_active))]
    pub fn open_active_with_mtu(
        &mut self,
        ends: Ends,
        now: u64,
        mtu: u32,
    ) -> Result<(), CallError> {
        if let Some(e) = self.open_active_refusal(&ends) {
            return Err(e);
        }
        self.orphaned = false;
        self.reset_settings();
        self.owes = true;
        self.incarnation.ends = ends;
        self.incarnation.tx_base_sum = segment::pseudo_const(&ends.network)
            + u64::from(ends.local_port)
            + u64::from(ends.remote_port);
        self.incarnation.tx_max_len = segment::max_segment_len(&ends.network);
        self.incarnation.opened = Opened::Active;
        self.recovery_exit = None;
        self.generation = self.generation.wrapping_add(1);
        self.now = now;
        self.start_sending();
        self.reports.close = CloseReport::None;
        self.reports.urgent = false;
        self.reports.icmp = IcmpReport::NONE;
        self.reports.r1 = false;
        self.reports.abandoned = 0;
        self.reports.pending = false;
        let local_mss = device_mss(&ends.network, mtu);
        let default = match ends.network {
            Network::V4 { .. } => DEFAULT_MSS_V4,
            Network::V6 { .. } => DEFAULT_MSS_V6,
        };
        let send_mss = crate::seq::min64(default, local_mss);
        self.incarnation.agreed.receive_mss = local_mss;
        self.incarnation.agreed.send_mss = send_mss;
        self.incarnation.congestion = Congestion::opened(
            send_mss,
            self.incarnation.send.iss,
            crate::congestion::Repair::Partial,
        );
        self.incarnation.recv.irs = CYCLE;
        self.incarnation.recv.edge = CYCLE;
        self.incarnation.recv.next = CYCLE;
        self.incarnation.recv_cold.consumed = CYCLE;
        self.reopen = ReopenState::NONE;
        self.incarnation.tw_at_far = false;
        self.incarnation.state = State::SynSent;
        self.refresh_cold_mask();
        self.changed = true;
        Ok(())
    }

    /// A passive OPEN on the local port `port` for connections to `bound`
    /// (section 3.10.1): LISTEN.
    ///
    /// # Errors
    ///
    /// `RemoteSocketUnspecified` in LISTEN (section 3.10.1, LISTEN STATE:
    /// "If the remote socket was not specified, then return "error: remote
    /// socket unspecified""), `ConnectionAlreadyExists` in the states after.
    #[cfg_attr(feature = "trace", traced(conn::open_passive))]
    pub const fn open_passive(&mut self, port: u16, bound: Bound) -> Result<(), CallError> {
        if let Some(e) = self.open_passive_refusal() {
            return Err(e);
        }
        self.orphaned = false;
        self.reset_settings();
        self.incarnation.soft_error = None;
        self.incarnation.idle = Idle::Off;
        self.refresh_cold_mask();
        self.incarnation.ends.local_port = port;
        self.incarnation.ends.remote_port = 0;
        self.bound = bound;
        self.incarnation.opened = Opened::Passive;
        self.recovery_exit = None;
        self.generation = self.generation.wrapping_add(1);
        self.listen_again();
        Ok(())
    }

    /// A SYN in LISTEN (section 3.10.7.2, fourth check), from the peer at
    /// `ends`: SYN-RECEIVED; the SYN,ACK goes at the next pull, with the
    /// ISN chosen then.
    #[cold]
    #[inline(never)]
    pub fn accept_syn(
        &mut self,
        mss: Option<u16>,
        window_scale: Option<u8>,
        sack_permitted: segment::Permitted,
        seg: Seg,
        ends: Ends,
        now: u64,
    ) {
        self.accept_syn_with_mtu(mss, window_scale, sack_permitted, seg, ends, now, 0);
    }

    /// Accepts a SYN using the device's IP MTU for the local MSS.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn accept_syn_with_mtu(
        &mut self,
        mss: Option<u16>,
        window_scale: Option<u8>,
        sack_permitted: segment::Permitted,
        seg: Seg,
        ends: Ends,
        now: u64,
        mtu: u32,
    ) {
        self.owes = true;
        self.incarnation.ends = ends;
        self.incarnation.tx_base_sum = segment::pseudo_const(&ends.network)
            + u64::from(ends.local_port)
            + u64::from(ends.remote_port);
        self.incarnation.tx_max_len = segment::max_segment_len(&ends.network);
        self.now = now;
        self.start_sending();
        self.incarnation.agreed.receive_mss = device_mss(&ends.network, mtu);
        self.incarnation.challenge = ChallengeLimit::DEFAULT;
        self.incarnation.retrans.first_handoff = FirstHandoff::None;
        let shift = shift_for(self.recv_buffer.capacity());
        self.incarnation.recv.irs = CYCLE + u64::from(seg.seq);
        self.incarnation.recv.next = self.incarnation.recv.irs + 1;
        self.incarnation.recv.urgent = self.incarnation.recv.next;
        self.incarnation.recv_cold.consumed = self.incarnation.recv.next;
        self.incarnation.recv.edge = self.incarnation.recv.next;
        self.incarnation.last_ack_sent = self.incarnation.recv.next;
        self.agree(mss, window_scale, seg.stamps, sack_permitted, shift);
        let ecn_enabled = self.incarnation.ecn.enabled;
        if matches!(ecn_enabled, Ecn::On)
            & crate::arrive::has(seg.flags, crate::arrive::ECE)
            & crate::arrive::has(seg.flags, crate::arrive::CWR)
        {
            self.incarnation.agreed.ecn = Ecn::On;
        }
        self.incarnation.send.window = u64::from(seg.window);
        self.incarnation.send.max_window = self.incarnation.send.window;
        self.incarnation.send.wl1 = self.incarnation.recv.irs;
        self.incarnation.state = State::SynReceived;
        self.refresh_cold_mask();
        self.offer_syn_window();
        self.changed = true;
    }

    /// Whether text queued now could take a position at or past
    /// `seq::LIMIT`: `SND.UNA + capacity + 4 + CYCLE >= LIMIT`. The `CYCLE` of
    /// headroom covers the ISS seat, which moves SND.UNA up from the
    /// placeholder `CYCLE` by less than a cycle. Every SEND entry point
    /// refuses with `InsufficientResources` when it holds.
    #[must_use]
    pub fn send_past_limit(&self) -> bool {
        let cap = self.send_buffer.capacity() as u64;
        self.incarnation
            .send
            .una
            .saturating_add(cap)
            .saturating_add(4)
            .saturating_add(CYCLE)
            >= crate::seq::LIMIT
    }

    /// SEND (section 3.10.2): as much of `data` as the send buffer has
    /// room for; in SYN-SENT and SYN-RECEIVED it is queued for after the
    /// handshake. Answers the octets taken.
    ///
    /// # Errors
    ///
    /// `ConnectionClosing` after CLOSE and in the states after this end's
    /// FIN; `ConnectionDoesNotExist` in CLOSED; `RemoteSocketUnspecified`
    /// in LISTEN.
    #[cfg_attr(feature = "trace", traced(conn::send))]
    pub fn send(&mut self, data: &[u8]) -> Result<usize, CallError> {
        if let Some(e) = self.send_refusal() {
            return Err(e);
        }
        if self.send_past_limit() {
            return Err(CallError::InsufficientResources);
        }
        self.owes = true;
        Ok(self.send_buffer.write(data))
    }

    /// What a RECEIVE finds now (section 3.10.3, section 3.6).
    ///
    /// In CLOSED, returns `DoesNotExist`. While unread octets are buffered in
    /// any live state (including CLOSE-WAIT, CLOSING, LAST-ACK, and TIME-WAIT
    /// after half-close, section 3.6), returns `Ready` so buffered text is never
    /// dropped. Once drained after peer FIN (or in CLOSING/LAST-ACK/TIME-WAIT),
    /// returns `Closing`.
    #[must_use]
    pub const fn receive(&self) -> Receive {
        if matches!(self.incarnation.state, State::Closed) {
            return Receive::DoesNotExist;
        }
        if self.recv_buffer.len > 0 {
            return Receive::Ready;
        }
        if self.incarnation.recv.fin
            || matches!(
                self.incarnation.state,
                State::Closing | State::LastAck | State::TimeWait
            )
        {
            return Receive::Closing;
        }
        Receive::Ready
    }

    /// The octets ready to read, in the one or two runs they lie in.
    #[must_use]
    pub fn readable(&self) -> (&[u8], &[u8]) {
        self.recv_buffer.front(self.recv_buffer.len)
    }

    /// RECEIVE (section 3.10.3): the reader took `count` of the ready
    /// octets where they lie. The room read moves the right edge once it
    /// reaches `update_step` (section 3.8.6.2.2), on the next segment that
    /// carries an acknowledgment. A window update of its own is owed only
    /// when the read freed octets and the window offered is at most half
    /// the buffer (Fr of RCV.BUFF), where the peer may be held back by it;
    /// a larger window moves with the next acknowledgment the text owes. A
    /// read that freed nothing owes nothing. Nothing else a pull sends
    /// changes with the room read.
    #[cfg_attr(feature = "trace", traced(conn::consume))]
    pub fn consume(&mut self, count: usize) {
        let freed = if count < self.recv_buffer.len {
            count
        } else {
            self.recv_buffer.len
        };
        if (count >= self.recv_buffer.len) & (self.early.len == 0) {
            self.recv_buffer.clear();
        } else {
            self.recv_buffer.consume(count);
        }
        if (self.incarnation.cold_mask & COLD_RX) != 0 {
            self.consume_cold();
        }
        let offered = self.receive_window();
        let cap = self.recv_buffer.capacity() as u64;
        let synchronized = matches!(
            self.incarnation.state,
            State::Established | State::FinWait1 | State::FinWait2
        );
        if synchronized && (freed > 0) && (2 * offered <= cap) {
            let next = self.window_offered();
            let shift = self.incarnation.agreed.receive_shift;
            let scaled = crate::seq::min64(next >> shift, 65_535) << shift;
            if scaled > offered {
                self.incarnation.ack_owed = true;
                self.owes = true;
            }
        }
    }

    /// Updates cold urgent-consumption state when `COLD_RX` is active.
    #[cold]
    #[inline(never)]
    const fn consume_cold(&mut self) {
        let held = (self.recv_buffer.len as u64) + (self.incarnation.recv.fin as u64);
        self.incarnation.recv_cold.consumed = crate::seq::sub0(self.incarnation.recv.next, held);
        if self.incarnation.recv_cold.consumed >= self.incarnation.recv.urgent {
            self.incarnation.recv_cold.urgent_signaled = false;
            self.refresh_cold_mask();
        }
    }

    /// CLOSE (section 3.10.4). Answers `Ok` when the call was taken. The
    /// FIN goes after every octet queued before it, and after the SYN. In
    /// ESTABLISHED the connection enters FIN-WAIT-1 at once ("In any case,
    /// enter FIN-WAIT-1 state"); in SYN-RECEIVED too when nothing was
    /// queued ("If no SENDs have been issued and there is no pending data
    /// to send, then form a FIN segment and send it, and enter FIN-WAIT-1
    /// state"), else the CLOSE waits for ESTABLISHED; in CLOSE-WAIT the
    /// state stays until the FIN goes (LAST-ACK).
    ///
    /// # Errors
    ///
    /// `ConnectionDoesNotExist` in CLOSED, and `ConnectionClosing` after
    /// an earlier CLOSE.
    #[cfg_attr(feature = "trace", traced(conn::close))]
    pub const fn close(&mut self) -> Result<(), CallError> {
        if let Some(e) = self.close_refusal() {
            return Err(e);
        }
        let state = self.incarnation.state;
        match state {
            State::Listen => self.close_row(),
            State::SynSent => {
                if self.send_buffer.len > 0 {
                    self.reports.close = CloseReport::Closing;
                    self.reports.pending = true;
                }
                self.send_buffer.clear();
                self.close_row();
            }
            State::SynReceived => {
                // Queue the FIN and stay in SYN-RECEIVED until the FIN is
                // actually sent on the wire (`after_fin_sent` transitions to
                // FIN-WAIT-1) or the peer's ACK completes the handshake
                // (`arrive_ack` transitions to FIN-WAIT-1), RFC 9293 §3.10.4.
                self.incarnation.send.fin = Fin::Queued;
                self.owes = true;
            }
            State::Established => {
                self.incarnation.send.fin = Fin::Queued;
                self.owes = true;
                self.incarnation.state = State::FinWait1;
                if self.idle_on() {
                    self.arm_idle();
                }
            }
            // CLOSE-WAIT: the FIN is queued, and LAST-ACK follows it.
            _ => {
                self.incarnation.send.fin = Fin::Queued;
                self.owes = true;
            }
        }
        // No text can be queued after CLOSE: with none left unsent, the
        // initial window has no new segments to count.
        if self.unsent() == 0 {
            self.incarnation.cold_mask &= !COLD_IW;
        }
        self.changed = true;
        Ok(())
    }

    /// Whether the application released this connection.
    #[must_use]
    pub const fn is_orphaned(&self) -> bool {
        self.orphaned
    }

    /// Gives up the application's ownership and closes its send side.
    /// The transport can finish the close in the background. When this row
    /// is in FIN-WAIT-2, its orphan deadline starts at `now`.
    pub const fn release_application(&mut self, now: u64) {
        if self.orphaned {
            return;
        }
        self.orphaned = true;
        if now > self.now {
            self.now = now;
        }
        let _ = self.close();
        if matches!(self.incarnation.state, State::FinWait2) {
            self.arm_fin_wait_2();
        }
    }

    /// ABORT (section 3.10.5): the row CLOSED, its buffers flushed. In
    /// SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT the
    /// reset `<SEQ=SND.NXT><CTL=RST>` is owed, held by the row until the
    /// host sends it.
    ///
    /// # Errors
    ///
    /// `ConnectionDoesNotExist` in CLOSED.
    #[cfg_attr(feature = "trace", traced(conn::abort))]
    pub const fn abort(&mut self) -> Result<(), CallError> {
        if let Some(e) = self.abort_refusal() {
            return Err(e);
        }
        let state = self.incarnation.state;
        let sends = matches!(
            state,
            State::SynReceived
                | State::Established
                | State::FinWait1
                | State::FinWait2
                | State::CloseWait
        );
        // <SEQ=SND.NXT><CTL=RST>: SND.NXT is the highest position sent
        // (`send.max`).
        if sends {
            let tos = self.settings.tos & 0xfc;
            let ts_present = matches!(self.incarnation.agreed.stamps, Stamps::On);
            let ts_val = if ts_present { self.tx_tsval() } else { 0 };
            self.reset = Reset::Owed {
                ends: self.incarnation.ends,
                seq: if self.incarnation.send.max > self.incarnation.send.iss {
                    crate::seq::wire(self.incarnation.send.max)
                } else {
                    0
                },
                tos,
                hop_limit: self.settings.hop_limit,
                ts_present,
                ts_val,
                ts_ecr: 0,
            };
        }
        self.close_row();
        self.send_buffer.clear();
        self.recv_buffer.clear();
        self.early.clear();
        Ok(())
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// Counts `count` octets the user wrote in place into the send
    /// buffer's free room (`Ring::free_mut`) as held (SEND in place).
    #[cfg_attr(feature = "trace", traced(conn::commit))]
    pub fn commit(&mut self, count: usize) {
        self.owes = true;
        self.send_buffer.commit(count);
    }

    /// SEND of `count` octets the user wrote in place, in the send buffer's
    /// free room (section 3.10.2): held for sending.
    ///
    /// # Errors
    ///
    /// As `send_refusal`; `InsufficientResources` when the room holds fewer
    /// than `count` ("If there is insufficient space to remember this
    /// buffer, simply return "error: insufficient resources""), or when
    /// `send_past_limit` holds.
    #[cfg_attr(feature = "trace", traced(conn::send_written))]
    pub fn send_written(&mut self, count: usize) -> Result<(), CallError> {
        self.send_written_urgent(count, false)
    }

    /// SEND of `count` octets written in place, with the URGENT flag
    /// (RFC 9293 section 3.8.5 MUST-30/31, section 3.10.2).
    ///
    /// # Errors
    ///
    /// As `send_written`.
    #[cfg_attr(feature = "trace", traced(conn::send_written_urgent))]
    pub fn send_written_urgent(&mut self, count: usize, urgent: bool) -> Result<(), CallError> {
        if let Some(e) = self.send_refusal() {
            return Err(e);
        }
        if self.send_past_limit() {
            return Err(CallError::InsufficientResources);
        }
        if count > self.send_buffer.room() {
            return Err(CallError::InsufficientResources);
        }
        self.owes = true;
        self.send_buffer.commit(count);
        if urgent {
            let text_start = crate::seq::max64(
                self.incarnation.send.una,
                self.incarnation.send.iss.saturating_add(1),
            );
            let end = text_start.saturating_add(self.send_buffer.len as u64);
            self.incarnation.send_cold.urgent = end;
            self.incarnation.send_cold.urgent_active = self.send_buffer.len > 0;
            self.refresh_cold_mask();
        }
        Ok(())
    }

    /// RECEIVE of `count` ready octets the user read in place (section
    /// 3.10.3): their room is free again (`consume`).
    ///
    /// # Errors
    ///
    /// `ConnectionClosing` once the peer's FIN came and every octet before
    /// it was read; `ConnectionDoesNotExist` in CLOSED.
    #[cfg_attr(feature = "trace", traced(conn::receive_read))]
    pub fn receive_read(&mut self, count: usize) -> Result<(), CallError> {
        match self.receive() {
            Receive::Ready => {
                self.consume(count);
                Ok(())
            }
            Receive::Closing => Err(CallError::ConnectionClosing),
            Receive::DoesNotExist => Err(CallError::ConnectionDoesNotExist),
        }
    }

    /// SEND of `data` copied into the send buffer (section 3.10.2), with the
    /// URGENT flag (RFC 9293 section 3.8.5, MUST-30/31).
    ///
    /// Either all of `data` is queued, or `InsufficientResources` is returned
    /// without changing the buffer.
    ///
    /// # Errors
    ///
    /// As `send_refusal`; `InsufficientResources` when the send buffer has
    /// fewer than `data.len()` free octets, or when `send_past_limit` holds.
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(conn::send_data))]
    pub fn send_data(&mut self, data: &[u8], urgent: bool) -> Result<(), CallError> {
        if let Some(e) = self.send_refusal() {
            return Err(e);
        }
        if self.send_past_limit() {
            return Err(CallError::InsufficientResources);
        }
        if data.len() > self.send_buffer.room() {
            return Err(CallError::InsufficientResources);
        }
        self.owes = true;
        let _ = self.send_buffer.write(data);
        if urgent {
            let text_start = crate::seq::max64(
                self.incarnation.send.una,
                self.incarnation.send.iss.saturating_add(1),
            );
            let end = text_start.saturating_add(self.send_buffer.len as u64);
            self.incarnation.send_cold.urgent = end;
            self.incarnation.send_cold.urgent_active = self.send_buffer.len > 0;
            self.refresh_cold_mask();
        }
        Ok(())
    }

    /// The octets in the send buffer: sent and not acknowledged, and not
    /// yet sent (STATUS, section 3.10.6: "send buffer").
    #[must_use]
    pub const fn send_queue(&self) -> usize {
        self.send_buffer.len
    }

    /// The octets ready to read (STATUS, section 3.10.6: "number of
    /// octets awaiting acceptance").
    #[must_use]
    pub const fn receive_queue(&self) -> usize {
        self.recv_buffer.len
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// Enables or disables Nagle's algorithm (RFC 9293 section 3.7.4, MUST-17).
    /// Disabling Nagle immediately schedules any buffered small send.
    #[cfg_attr(feature = "trace", traced(conn::nagle))]
    pub const fn set_nagle(&mut self, enabled: bool) {
        self.settings.nagle = if enabled { Nagle::On } else { Nagle::Off };
        if !enabled {
            self.release_nagle();
        }
    }

    /// Turns Nagle's algorithm off: small segments go at once, releasing any
    /// already buffered small send immediately.
    #[cfg_attr(feature = "trace", traced(conn::nagle_off))]
    pub const fn set_nagle_off(&mut self) {
        self.settings.nagle = Nagle::Off;
        self.release_nagle();
    }

    /// Marks the row as owing output when disabling Nagle releases buffered
    /// unsent text in a synchronized sending state.
    const fn release_nagle(&mut self) {
        let can_send = matches!(
            self.incarnation.state,
            State::Established | State::CloseWait | State::FinWait1 | State::Closing
        );
        if can_send & (self.send_buffer.len > 0) {
            self.owes = true;
            self.changed = true;
        }
    }
}
