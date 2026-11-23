//! One connection's variables (RFC 9293 section 3.3.1, the TCB), its
//! buffers and its timers.

use fictionet_core::rtt::{Tcp as Estimator, TcpConfig};
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_proto_tcp::segment::Network;

use crate::assemble::Early;
use crate::congestion::Congestion;
use crate::ring::Ring;
use crate::seq::{CYCLE, FAR, min64, sub0};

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
/// 3.4.1): it is chosen when the first SYN or SYN,ACK is built, so the ISN
/// is the clock's at the time that segment is sent.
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
    pub network: Network,
    /// The local port.
    pub local_port: u16,
    /// The remote port.
    pub remote_port: u16,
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

/// The reset an ABORT owes (RFC 9293 section 3.10.5,
/// `<SEQ=SND.NXT><CTL=RST>`), held by the row until the host sends it, so
/// a row opened again before then still sends it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reset {
    /// None owed.
    None,
    /// Owed to the connection with these ends, at this sequence number.
    Owed {
        /// The aborted connection's ends.
        ends: Ends,
        /// Its SND.NXT.
        seq: u32,
    },
}

/// Whether a keep-alive is owed now (section 3.8.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeepAlive {
    /// None owed.
    No,
    /// One owed.
    Owed,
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

/// Whether to send the first unacknowledged segment again now (RFC 5681
/// section 3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resend {
    /// No.
    No,
    /// Yes: fast retransmit (RFC 5681 section 3.2, step 2).
    First,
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
    pub retransmit: u64,
    /// The persist timer (RFC 9293 section 3.8.6.1).
    pub persist: u64,
    /// The 2 MSL timer of TIME-WAIT (section 3.10.7.4).
    pub time_wait: u64,
    /// A delayed acknowledgment is due (section 3.8.6.3).
    pub ack: u64,
    /// The next keep-alive is due (section 3.8.4) or the user timeout
    /// expires (section 3.9.1.1), whichever is first (`alive.rs`).
    pub idle: u64,
    /// The earliest of the five.
    pub wake: u64,
}

impl Timers {
    /// No timer running.
    pub const NONE: Self = Self {
        retransmit: FAR,
        persist: FAR,
        time_wait: FAR,
        ack: FAR,
        idle: FAR,
        wake: FAR,
    };

    /// The earliest deadline, worked out again.
    pub const fn settle(&mut self) {
        let first = min64(self.retransmit, self.persist);
        let second = min64(self.time_wait, self.ack);
        self.wake = min64(min64(first, second), self.idle);
    }
}

/// The sending side: SND.UNA, SND.NXT, the highest position sent, the send
/// window and its update variables (section 3.10.7.4), and the send
/// buffer, whose octets from SND.UNA on are text (the SYN and FIN are not
/// in it).
#[derive(Debug)]
pub struct Sending<B> {
    /// ISS, lifted.
    pub iss: u64,
    /// SND.UNA, lifted.
    pub una: u64,
    /// SND.NXT, lifted.
    pub next: u64,
    /// The highest position sent: SND.NXT goes back to SND.UNA on a
    /// retransmission timeout, and comes up again to here.
    pub max: u64,
    /// SND.WND, in octets (scaled).
    pub window: u64,
    /// SND.WL1, lifted on the receiving side.
    pub wl1: u64,
    /// SND.WL2, lifted on the sending side.
    pub wl2: u64,
    /// The largest window the peer offered (RFC 5961 section 5.2).
    pub max_window: u64,
    /// The text from SND.UNA on.
    pub buffer: Ring<B>,
    /// This end's FIN.
    pub fin: Fin,
}

/// The receiving side: IRS, RCV.NXT, the right edge of the window last
/// offered, the urgent pointer, and the receive buffer, whose octets are
/// those up to RCV.NXT not yet read.
#[repr(C)]
#[derive(Debug)]
pub struct Receiving<B> {
    /// RCV.NXT, lifted.
    pub next: u64,
    /// RCV.NXT + RCV.WND as last offered: the window never shrinks
    /// (section 3.8.6.2.2).
    pub edge: u64,
    /// The text up to RCV.NXT, not yet read, and early text past it.
    pub buffer: Ring<B>,
    /// IRS, lifted.
    pub irs: u64,
    /// RCV.UP, lifted (section 3.8.5).
    pub urgent: u64,
    /// Segments of text taken since the last acknowledgment sent (RFC 9293
    /// section 3.8.6.3: an ACK for at least every second one).
    pub unacknowledged: u8,
    /// The peer's FIN came: RCV.NXT is past it.
    pub fin: bool,
    /// The runs of early text held in the buffer's room.
    pub early: Early,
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
    pub send_mss: u64,
    /// The MSS this end offers.
    pub receive_mss: u64,
    /// The shift applied to the peer's window field (RFC 7323 section 2.3).
    pub send_shift: u8,
    /// The shift this end applies to its own window field.
    pub receive_shift: u8,
    /// Timestamps.
    pub stamps: Stamps,
    /// Window scaling.
    pub scaling: Scaling,
}

/// One connection, or a row of the host holding none (CLOSED) or waiting
/// for one (LISTEN).
///
/// Hot established-connection fields sit together in the opening cache
/// lines; cold handshake, idle-timer and error fields sit at the tail.
#[repr(C)]
pub struct Conn<B> {
    /// The state.
    pub state: State,
    /// The row may owe a segment: set by every call that can make one owed
    /// (an arrival, a timer, a user call), cleared when a pull finds none
    /// owed. A row with it clear is passed over without planning.
    pub owes: bool,
    /// An acknowledgment is owed now.
    pub ack_owed: bool,
    /// Something happened the socket layer reads (data, state).
    pub changed: bool,
    /// Nagle.
    pub nagle: Nagle,
    /// Whether keep-alives or the user timeout are on.
    pub idle: Idle,
    /// The first unacknowledged segment is owed again now: fast
    /// retransmit (RFC 5681 section 3.2, step 3).
    pub resend: Resend,
    /// A keep-alive is owed now.
    pub keep_alive_owed: KeepAlive,
    /// TS.Recent (RFC 7323 section 4.3).
    pub ts_recent: u32,
    /// The connection's clock, in milliseconds: the latest time it was
    /// stepped at.
    pub now: u64,
    /// Last.ACK.sent (RFC 7323 section 4.3), lifted.
    pub last_ack_sent: u64,
    /// When this end last sent text, for the restart after idle.
    pub last_send: u64,
    /// The delayed-ACK time in milliseconds; zero acknowledges at once.
    pub ack_delay_ms: u64,
    /// The ends; the local port alone in LISTEN.
    pub ends: Ends,
    /// Precomputed constant pseudo-header + ports sum for RFC 1624
    /// incremental checksums on established segments (both TX and RX).
    pub tx_base_sum: u64,
    /// Cached `segment::max_segment_len(&ends.network)`.
    pub tx_max_len: usize,
    /// The agreed options.
    pub agreed: Agreed,
    /// The timers.
    pub timers: Timers,
    /// The sending side.
    pub send: Sending<B>,
    /// The receiving side.
    pub recv: Receiving<B>,
    /// RFC 5681's state.
    pub congestion: Congestion,
    /// RTT (RFC 6298).
    pub rtt: Estimator,
    /// Its settings.
    pub rtt_config: TcpConfig,
    /// How it was opened.
    pub opened: Opened,
    /// Whether its ISS is still to be chosen.
    pub isn: Isn,
    /// Keep-alives sent since a segment last arrived.
    pub probes_unanswered: u8,
    /// An acknowledgment arrived since the last zero-window probe went
    /// (section 3.8.6.1, MUST-37).
    pub probe_answered: Answered,
    /// The local address a row in LISTEN takes connections for.
    pub bound: Bound,
    /// The reset an ABORT owes.
    pub reset: Reset,
    /// The keep-alive interval in milliseconds (section 3.8.4, MUST-24 and
    /// MUST-27); `FAR` while keep-alives are off, as they are by default
    /// (MUST-25).
    pub keep_alive_ms: u64,
    /// The user timeout in milliseconds (section 3.9.1.1: "If data is not
    /// successfully delivered to the destination within the timeout
    /// period, the TCP endpoint will abort the connection"); `FAR` for
    /// none.
    pub user_timeout_ms: u64,
    /// When a segment last arrived for the row.
    pub last_heard: u64,
    /// The later of `last_heard` and when the last keep-alive went: the
    /// next keep-alive is due an interval after it.
    pub keep_alive_from: u64,
    /// A time no earlier than the first transmission of the oldest
    /// position outstanding: the user timeout runs from it.
    pub outstanding_since: u64,
    /// When the next keep-alive is due.
    pub keep_alive_at: u64,
    /// When the user timeout expires.
    pub user_timeout_at: u64,
    /// The last soft ICMP error about the connection, for the application
    /// (RFC 1122 section 4.2.3.9).
    pub soft_error: Option<IcmpMessage>,
    /// How many OPENs the row has carried out: with the row's place, the
    /// local connection name an OPEN returns (`Name`; RFC 9293 section
    /// 3.9.1.1). Every OPEN makes a new connection record (MUST-41), so a
    /// name from before it names no connection.
    pub generation: u64,
}

/// The MSS this end offers on IPv4: 1460 octets of a 1500-octet MTU.
pub const MSS_V4: u64 = 1460;
/// The MSS this end offers on IPv6: 1440 octets of a 1500-octet MTU.
pub const MSS_V6: u64 = 1440;
/// The default send MSS without an MSS option (RFC 9293 section 3.7.1).
pub const DEFAULT_MSS_V4: u64 = 536;
/// The same on IPv6 (RFC 8200 section 8.3).
pub const DEFAULT_MSS_V6: u64 = 1220;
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

impl<B: AsRef<[u8]> + AsMut<[u8]>> Conn<B> {
    /// A closed row on the buffers `rx` and `tx`.
    #[must_use]
    pub fn closed(rx: B, tx: B) -> Self {
        let rtt_config = TcpConfig::default();
        Self {
            state: State::Closed,
            opened: Opened::Active,
            isn: Isn::Seated,
            ends: NO_ENDS,
            tx_base_sum: 0,
            tx_max_len: 0,
            bound: Bound::Any,
            reset: Reset::None,
            send: Sending {
                iss: CYCLE,
                una: CYCLE,
                next: CYCLE,
                max: CYCLE,
                window: 0,
                wl1: CYCLE,
                wl2: CYCLE,
                max_window: 0,
                buffer: Ring::new(tx),
                fin: Fin::None,
            },
            recv: Receiving {
                irs: CYCLE,
                next: CYCLE,
                edge: CYCLE,
                urgent: CYCLE,
                fin: false,
                buffer: Ring::new(rx),
                early: Early::EMPTY,
                unacknowledged: 0,
            },
            agreed: Agreed {
                send_mss: DEFAULT_MSS_V4,
                receive_mss: MSS_V4,
                send_shift: 0,
                receive_shift: 0,
                stamps: Stamps::Off,
                scaling: Scaling::Off,
            },
            ts_recent: 0,
            last_ack_sent: CYCLE,
            timers: Timers::NONE,
            rtt: Estimator::new(&rtt_config),
            rtt_config,
            congestion: Congestion::new(DEFAULT_MSS_V4),
            ack_owed: false,
            ack_delay_ms: 0,
            nagle: Nagle::On,
            last_send: 0,
            now: 0,
            changed: false,
            owes: false,
            keep_alive_ms: FAR,
            user_timeout_ms: FAR,
            last_heard: 0,
            keep_alive_from: 0,
            probes_unanswered: 0,
            keep_alive_owed: KeepAlive::No,
            outstanding_since: 0,
            probe_answered: Answered::No,
            idle: Idle::Off,
            resend: Resend::No,
            keep_alive_at: FAR,
            user_timeout_at: FAR,
            soft_error: None,
            generation: 0,
        }
    }

    /// RCV.WND: the window last offered, less what came since.
    #[must_use]
    pub const fn receive_window(&self) -> u64 {
        sub0(self.recv.edge, self.recv.next)
    }

    /// The octets held but not yet sent once (SND.NXT up to the end of the
    /// buffer).
    #[must_use]
    pub const fn unsent(&self) -> u64 {
        let sent = sub0(self.send.next, self.send.una);
        sub0(self.send.buffer.len as u64, sent)
    }

    /// The retransmission timeout in milliseconds.
    #[must_use]
    pub const fn rto_ms(&self) -> u64 {
        let rto = self.rtt.rto();
        if rto > FAR as u128 { FAR } else { rto as u64 }
    }

    /// The window this end offers now, before scaling: the free room of
    /// the receive buffer.
    #[must_use]
    pub fn room(&self) -> u64 {
        self.recv.buffer.room() as u64
    }

    /// The least the right edge of the offered window moves by (RFC 9293
    /// section 3.8.6.2.2): min(Fr * RCV.BUFF, Eff.snd.MSS), with Fr = 1/2
    /// and this end's own Eff.snd.MSS ("the receiver must use its own
    /// Eff.snd.MSS").
    #[must_use]
    pub fn update_step(&self) -> u64 {
        min64(
            (self.recv.buffer.capacity() / 2) as u64,
            self.agreed.send_mss,
        )
    }

    /// RCV.WND as the next segment offers it, before scaling (RFC 9293
    /// section 3.8.6.2.2, the receiver's SWS avoidance): the window that
    /// keeps RCV.NXT + RCV.WND where it was, "until the reduction
    /// satisfies: RCV.BUFF - RCV.USER - RCV.WND >= min( Fr * RCV.BUFF,
    /// Eff.snd.MSS )"; then RCV.BUFF - RCV.USER, the free room.
    #[must_use]
    pub fn window_offered(&self) -> u64 {
        let kept = self.receive_window();
        let room = self.room();
        if room >= kept + self.update_step() {
            room
        } else {
            kept
        }
    }

    /// Sets the retransmission deadline.
    pub const fn set_retransmit(&mut self, at: u64) {
        self.timers.retransmit = at;
        self.timers.settle();
    }

    /// Sets the persist deadline.
    pub const fn set_persist(&mut self, at: u64) {
        self.timers.persist = at;
        self.timers.settle();
    }

    /// Sets the delayed-ACK deadline.
    pub const fn set_ack(&mut self, at: u64) {
        self.timers.ack = at;
        self.timers.settle();
    }

    /// Sets the 2 MSL deadline and stops the others (section 3.10.7.4,
    /// eighth check: "turn off the other timers").
    #[cold]
    #[inline(never)]
    pub const fn enter_time_wait(&mut self, now: u64) {
        self.state = State::TimeWait;
        self.timers = Timers::NONE;
        self.timers.time_wait = now.saturating_add(2 * MSL_MS);
        self.timers.settle();
        self.changed = true;
    }
}
