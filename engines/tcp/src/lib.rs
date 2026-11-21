#![no_std]
// The code keeps the shapes Aeneas translates: a `match` for each `Option`
// step, no closures or `?`, branches written out in the spec's order.
#![allow(
    clippy::collapsible_if,
    clippy::manual_map,
    clippy::manual_filter,
    clippy::question_mark,
    clippy::needless_range_loop,
    clippy::manual_range_contains,
    clippy::len_without_is_empty,
    clippy::too_many_arguments,
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    clippy::implicit_saturating_sub,
    clippy::collapsible_match,
    clippy::redundant_pattern_matching,
    clippy::match_like_matches_macro,
    clippy::if_same_then_else,
    clippy::type_complexity,
    clippy::new_without_default,
    clippy::large_enum_variant,
    clippy::single_match,
    clippy::manual_checked_ops
)]
//! One TCP connection between IP and an application, with no I/O
//! (RFC 9293, RFC 6298, RFC 5681, RFC 7323, RFC 2018, RFC 3168 and RFC
//! 5961), built from `engines/tcp/verification/TcpEngineSpec.lean`.
//!
//! Each input is one `TcpSpec.EngineStep`: the spec's `step` at the
//! connection's clock, then `enqueue`. A machine step reads whether it has
//! room for input, runs at the later of its time and the clock, polling
//! each due timer once while the engine's own work has room, then takes
//! inputs while every result they can cause has room, then serves the
//! engine's own events: ending a reception batch (`finishBatch`), sending
//! (`dispatch`) and delivering (`deliver`). Work left for lack of room is
//! owed, and the wake says so once room returns. The clock is the time of
//! the last event the RFC log records: a step that records none leaves it
//! where it was.
//!
//! The receive and send buffers come from whoever opens the connection:
//! an open, a listen and a request bring them, and `Event::Closed` gives
//! them back when the connection closes. Arriving text is copied into the
//! receive buffer, where the taker reads it in place (`readable`) until it
//! says how much it took (`Call::Receive`). A write is copied into the
//! send buffer, where it stays until acknowledged. A step records what it
//! owes IP (`send::Owed`): a segment's header as `decorate` made it, the
//! positions of its text, and one packet of the network's pool taken for
//! it then, with room in front of the text for the headers below; the
//! segment is built into the shared SEND record when IP pulls it, its text
//! written into that packet then (or before its octets leave the buffer),
//! so whatever is owed can be given. The bitmaps and the queues are the
//! caller's memory (`memory::Memory`), given once when the connection is
//! made; nothing is allocated.

pub mod control;
pub mod host;
pub mod memory;
pub mod receive;
pub mod rules;
pub mod send;
pub mod types;
pub mod wire;

use fictionet_codec::parse::Span;
use fictionet_core::rtt::{Tcp as Estimator, TcpConfig};
use fictionet_core::{Down, Holds, Ring, Room, SM, Source, Time, TimerTable, Up, Wake};
use fictionet_interface_datagrams as datagrams;
pub use fictionet_interface_datagrams::{IcmpMessage, Leading, PathNotice, Reply, Upward};
use fictionet_interface_streams as streams;

use control::{Choice, Congestion, RECEIVE_BASE, Saved, Tcb, retry_below};
use host::rows::Cover;
pub use memory::{Fixed, Memory, Parts};
use receive::Window;
use rules::{Effect, FX};
use send::{Owed, Owing, Scoreboard, SendBuffer, SentRing};
pub use types::{
    CallError, Changes, Dscp, Endpoint, IcmpError, KeepAlive, MAX_ROUTE, MAX_SACK, MPTCP, Mptcp,
    OpenOptions, Options, Outgoing, Payload, Report, Route, RouteKind, SackBlock, Segment,
    SendParams, Socket, SocketPair, State, Status, Threshold, Timestamps, flags, options_octets,
    piece_of, put_route, route_len, route_octets,
};
use wire::Reading;

// The shared records of TCP's sides, in the types of a memory `M`, so a
// user names them by the memory alone (interfaces/README.md, "Records in
// an engine's types"). Below is "datagrams with network facts"
// (`fictionet-interface-datagrams`), a segment as its octets: the
// connection reads them in place and writes a segment it sends into its
// own packet (`wire`); above is "many streams"
// (`fictionet-interface-streams`). The host (`host::Tcp`) has the same
// records below and its own slots above (`host::Command`, `host::Event`).

/// A datagram IP hands TCP (`StackBoundary.Received`): a segment's octets
/// in the packet they came in, where they lie in it, and IP's facts.
pub type Datagram<M> = datagrams::Datagram<<M as Memory>::Packet>;

/// An ICMP error IP passes up for TCP (`StackBoundary.TransportError`), in
/// the packet it came in: the message as received, the quoted packet's
/// header and the octets after it, as ranges of that packet.
pub type TransportError<M> = datagrams::Errored<<M as Memory>::Packet, Span>;

/// What IP hands TCP (the datagrams interface's `Up`): a segment, an ICMP
/// error, a path's MTU, the answers to its calls.
pub type IpUp<M> = datagrams::Up<Datagram<M>, TransportError<M>>;

/// A SEND one connection gives its host (`StackBoundary.IpSend`): the
/// segment's octets in their packet, after the IP options (`Leading`: the
/// connection's source route, RFC 9293 section 3.9.2.1), with RCV.BUFF and
/// RCV.USER (`Outgoing`).
pub type IpSend<M> = datagrams::IpSend<Outgoing<<M as Memory>::Packet>, Leading>;

/// What one connection asks of IP through its host: a SEND with RCV.BUFF
/// and RCV.USER (`IpSend`), or `ADVISE_DELIVPROB`.
pub type Request<M> = datagrams::Request<Datagram<M>, Outgoing<<M as Memory>::Packet>>;

/// What TCP asks of IP (the datagrams interface's `Request`), as IP takes
/// it: a SEND of the segment's packet, or `ADVISE_DELIVPROB`.
pub type IpRequest<M> = datagrams::Request<Datagram<M>, <M as Memory>::Packet>;

/// A command to the connection (`ByteStream.Many.Command`), its one
/// stream named `()`.
pub type Command<M> = streams::Command<
    (),
    Endpoint,
    <M as Memory>::Buffer,
    <M as Memory>::Packet,
    SendParams,
    Changes,
>;

/// A call on the connection's stream (`ByteStream.Many.Call`).
pub type Call<M> = streams::Call<<M as Memory>::Packet, SendParams>;

/// What the connection tells the application (`ByteStream.Many.Event`).
pub type Event<M> =
    streams::Event<(), SocketPair, <M as Memory>::Buffer, Status, Report, CallError>;

/// What the connection tells of its stream (`ByteStream.Many.Notice`).
pub type Notice = streams::Notice<Report, CallError>;

/// TCP's protocol number (RFC 9293 section 3.1; RFC 790).
pub const PROTOCOL: u8 = 6;

/// The most outputs to IP one input or timer can cause, besides the
/// deferred segments a batch already holds.
pub const IP_RESERVE: usize = 8;
/// The most notices to the application one input or timer can cause, the
/// buffers given back included.
pub const USER_RESERVE: usize = 9;
/// The most outputs to IP one of the engine's own events (a poll, a send
/// or a delivery) can cause.
pub const IP_WORK: usize = 4;
/// The most notices one of the engine's own events can cause, the buffers
/// given back included.
pub const USER_WORK: usize = 5;
/// The most timer polls one step runs before it takes input.
pub const POLLS: usize = 4;
/// The outputs to IP of a spent connection's abort (`abort_spent`): its
/// reset.
pub const SPENT_IP: usize = 1;
/// The notices of a spent connection's abort: the report of the reset and
/// the buffers given back.
pub const SPENT_USER: usize = 2;
/// Places an input is admitted with toward IP: room for a step's polls,
/// then for the input's own result, and for one abort of a spent
/// connection (`TcpSpec.Engine.Room`). A step aborts at most once: an
/// abort leaves a fresh closed TCB, whose words no later event of the step
/// brings near a limit.
pub const IP_ROOM: usize = IP_RESERVE + POLLS * IP_WORK + SPENT_IP;
/// The same toward the application.
pub const USER_ROOM: usize = USER_RESERVE + POLLS * USER_WORK + SPENT_USER;

/// Whether the segment under way is kept once the event is done with it
/// (`TcpConnection::holding`).
#[derive(Clone, Copy)]
enum Hold {
    /// No.
    Nothing,
    /// As the SYN the connection retains (`retainedSyn`).
    Syn,
}

/// Every place of `places` emptied.
fn empty_places<T>(places: &mut [Option<T>]) {
    let mut i = 0;
    while i < places.len() {
        let _ = places[i].take();
        i += 1;
    }
}

/// What one dispatch of the settle sends (`dispatch_plan`).
#[derive(Clone, Copy)]
enum Dispatch {
    /// Nothing.
    Nothing,
    /// The FIN.
    Fin,
    /// This many octets of text.
    Text(u64),
}

/// The connection's settings (the spec's `ValidConfig` fields and what
/// `initial` copies), with the engine's capacities and choices.
#[derive(Clone, Copy)]
pub struct Config {
    pub nagle: bool,
    pub override_timeout: u64,
    /// R1, a count of transmissions (RFC 9293 section 3.8.3 (b)).
    pub r1: u64,
    /// R2 for data; `None` is infinite (section 3.8.3 (c)).
    pub r2: Option<Threshold>,
    /// R2 for a SYN (section 3.8.3, MUST-23).
    pub r2_syn: Option<Threshold>,
    pub report_delivery: bool,
    pub challenge_limit: u64,
    pub challenge_interval: u64,
    pub offered_scale: u8,
    pub local_mss: u64,
    pub mms_r: u64,
    pub byte_counting: bool,
    /// Fs as numerator and denominator (RFC 9293 section 3.8.6.2.1).
    pub send_fraction: (u64, u64),
    /// Fr as numerator and denominator (RFC 9293 section 3.8.6.2.2).
    pub receive_fraction: (u64, u64),
    pub timer_slack: u64,
    pub ipv6: bool,
    pub path_mtu: u64,
    pub timestamps_enabled: bool,
    pub scale_enabled: bool,
    pub ts_offset: u32,
    /// RFC 6528 section 3: `F()`, the keyed part of the ISS for the
    /// connection's socket pair. The ISS of a SYN sent at `now`
    /// milliseconds is the four-microsecond clock, `250 * now`, plus it,
    /// modulo 2^32 (RFC 9293 section 3.4.1).
    pub iss_offset: u32,
    pub initial_rto: u64,
    pub granularity: u64,
    pub ceiling: Option<u64>,
    pub ecn_enabled: bool,
    pub ack_mitigation: bool,
    pub sack_enabled: bool,
    pub diffserv: Dscp,
    pub ttl: u8,
    pub report_errors: bool,
    pub keep_alive: bool,
    /// The default keep-alive interval (RFC 9293 section 3.8.4, MUST-28).
    pub keep_idle: u64,
    /// The time between unanswered keep-alives.
    pub keep_interval: u64,
    /// The unanswered keep-alives after which the connection is dead
    /// (MUST-29: at least two).
    pub keep_limit: u64,
    /// Started after losing sequence-space memory: quiet for one MSL.
    pub recovery: bool,
    /// Places kept free in the IP queue while a batch of arrivals is
    /// pending (`TcpSpec.Engine.batchReserve`).
    pub batch_reserve: usize,
    /// The delayed-ACK choice (RFC 9293 section 3.8.6.3): `None` sends
    /// every ACK at once.
    pub ack_delay: Option<u64>,
}

impl Default for Config {
    /// The spec's default settings.
    fn default() -> Self {
        Self {
            nagle: true,
            override_timeout: 200,
            r1: 3,
            r2: Some(Threshold::Elapsed(300000)),
            r2_syn: Some(Threshold::Elapsed(300000)),
            report_delivery: true,
            challenge_limit: 10,
            challenge_interval: 5000,
            offered_scale: 7,
            local_mss: 1460,
            mms_r: 1480,
            byte_counting: false,
            send_fraction: (1, 2),
            receive_fraction: (1, 2),
            timer_slack: 100,
            ipv6: false,
            path_mtu: 1500,
            timestamps_enabled: true,
            scale_enabled: true,
            ts_offset: 0,
            iss_offset: 0,
            initial_rto: 1000,
            granularity: 1,
            ceiling: Some(60000),
            ecn_enabled: true,
            ack_mitigation: false,
            sack_enabled: true,
            diffserv: Dscp::DEFAULT,
            ttl: 64,
            report_errors: true,
            keep_alive: false,
            keep_idle: 7200000,
            keep_interval: 75000,
            keep_limit: 9,
            recovery: false,
            batch_reserve: 16,
            ack_delay: None,
        }
    }
}

/// One TCP connection, on the memory `M` (`memory::Memory`): its packets
/// and the packet pool, the receive and send buffers an open hands over,
/// its bitmaps and its queues.
pub struct TcpConnection<M: Memory> {
    tcb: Tcb,
    unsent: u64,
    sent: SentRing<M::Sent>,
    send_buffer: SendBuffer<M::Buffer>,
    window: Window<M::Buffer, M::Bitmap>,
    peer: Scoreboard<M::Bitmap>,
    ip: Ring<Owed<M::Packet>, M::Ip>,
    user: Ring<Event<M>, M::User>,
    /// The effects toward IP of the event under way, as it made them.
    fx: [Option<Effect<M::Packet>>; FX],
    fx_len: usize,
    /// The segments a reception batch defers, as their events made them.
    deferred: M::Deferred,
    deferred_len: usize,
    releasing: usize,
    retained_syn: Option<Segment<M::Packet>>,
    /// The segment under way is a SYN the connection keeps
    /// (`retainedSyn`): it moves into `retained_syn` once the event is
    /// done with it.
    holding: Hold,
    /// The TIME-WAIT connection a reused SYN replaced, while the new one is
    /// in SYN-RECEIVED (`TcpSpec.Engine.previousTimeWait`).
    previous_time_wait: Option<Saved>,
    /// The lowest send-buffer position a sent segment's payload names
    /// while one may sit in the IP queue, the deferred segments or the
    /// effects of the event under way (`Payload::Sent`). Before octets at
    /// or above it leave the buffer, or the buffer's positions move, those
    /// payloads get their octets copied out (`own_sent`).
    pinned: Option<u64>,
    /// The network's packet pool, for segments that must own their text.
    packets: M::Packets,
    choice: Choice,
    /// The most places toward IP that requests and deferred segments may
    /// take for the engine's own work to run: `IPQ` less the batch reserve,
    /// `IP_WORK` and `SPENT_IP` (`TcpSpec.Engine.Free`).
    ip_work_limit: usize,
    /// The same for an input to be admitted: `IPQ` less the batch reserve
    /// and `IP_ROOM`.
    ip_room_limit: usize,
    /// The last settle stopped for room with work left: a send or a
    /// delivery is waiting for the outputs to be pulled.
    owed: bool,
    /// The last settle left text that only the timestamp clock held back
    /// (`tick_holds`): the clock's next tick, when it may go.
    tick_at: Option<u64>,
    /// The step under way has done something the RFC log records: taken an
    /// input, or queued an output (`finish_effects`). Read at the step's
    /// end (`end`).
    logged: bool,
    /// The event under way has told the application something.
    told: bool,
    /// The SYN that reached the connection in LISTEN, kept until IP's
    /// sizes for its pair come (`GET_MAXSIZES`, RFC 1122 section 3.4); the
    /// host then gives the connection the path's facts and the SYN.
    syn: Option<Datagram<M>>,
    /// An active OPEN waits for IP's sizes for its pair before its SYN
    /// (`sized`).
    sizes_wait: bool,
}

/// The engine's queue sizes, as its const parameters give them, and the
/// octets the configured route's IP options take.
struct Storage {
    option_octets: u64,
    sent: usize,
    ipq: usize,
    userq: usize,
    defer: usize,
}

/// Whether `config` is one the spec allows (`TcpSpec.ValidConfig` and
/// `Allowed`) and the engine's queues hold.
fn valid(config: &Config, storage: &Storage) -> bool {
    valid_retries(config)
        & valid_settings(config)
        & valid_segments(config, storage.option_octets)
        & valid_storage(config, storage)
}

/// RFC 9293 section 3.8.3: R1, R2 and the SYN R2; RFC 6298 sections 2.4
/// and 2.5. The shared estimator also needs the initial RTO under the cap.
fn valid_retries(c: &Config) -> bool {
    if c.r1 < 3 {
        return false;
    }
    if c.initial_rto < 1000 {
        return false;
    }
    if let Some(r2) = c.r2 {
        if !r2_beyond(c, r2, 100000) {
            return false;
        }
    }
    if let Some(r2) = c.r2_syn {
        if !r2_beyond(c, r2, 180000) {
            return false;
        }
    }
    if c.granularity == 0 {
        return false;
    }
    if let Some(cap) = c.ceiling {
        if (cap < 60000) | (c.initial_rto > cap) {
            return false;
        }
    }
    true
}

/// RFC 9293 section 3.8.3 (c): R2 is "a threshold R2 greater than R1", and
/// reaches no sooner than `floor` milliseconds under the initial RTO and its
/// backoffs: 100 seconds for data (SHLD-11), three minutes for a SYN
/// (MUST-23).
fn r2_beyond(c: &Config, r2: Threshold, floor: u64) -> bool {
    match r2 {
        Threshold::Elapsed(ms) => {
            (floor <= ms) & retry_below(c.initial_rto as u128, c.ceiling, c.r1, ms)
        }
        Threshold::Count(n) => {
            (c.r1 < n) & !retry_below(c.initial_rto as u128, c.ceiling, n, floor)
        }
    }
}

/// RFC 9293 sections 3.8.6.2.1, 3.8.6.3 and 3.8.4; RFC 5961 section 7;
/// RFC 7323 section 2.3.
fn valid_settings(c: &Config) -> bool {
    if (c.override_timeout < 100) | (c.override_timeout > 1000) {
        return false;
    }
    if (c.challenge_limit == 0) | (c.challenge_interval == 0) {
        return false;
    }
    if c.offered_scale > 14 {
        return false;
    }
    if c.timer_slack >= 500 {
        return false;
    }
    if (c.keep_idle == 0) | (c.keep_interval == 0) | (c.keep_limit < 2) {
        return false;
    }
    if let Some(d) = c.ack_delay {
        if (d == 0) | (d >= 500 - c.timer_slack) {
            return false;
        }
    }
    let (fs_num, fs_den) = c.send_fraction;
    let (fr_num, fr_den) = c.receive_fraction;
    if (fs_num == 0) | (fs_num > fs_den) | (fr_num == 0) | (fr_num > fr_den) {
        return false;
    }
    true
}

/// RFC 9293 section 3.7.1: the MSS fits its option and MMS_R, and the path
/// leaves room for the headers. Each guard returns before the arithmetic
/// it protects: `|` evaluates both sides.
fn valid_segments(c: &Config, option_octets: u64) -> bool {
    if (c.local_mss == 0) | (c.local_mss > 65535) {
        return false;
    }
    if c.mms_r < 20 {
        return false;
    }
    if c.local_mss > c.mms_r - 20 {
        return false;
    }
    if (c.path_mtu > u32::MAX as u64) | (option_octets >= c.path_mtu) {
        return false;
    }
    if c.path_mtu - option_octets <= 60 {
        return false;
    }
    true
}

/// The engine's queues hold the configuration (`Sized`), with room in
/// the IP queue for the batch reserve and the room for input. The
/// buffers' sizes are checked when they are handed over.
fn valid_storage(c: &Config, s: &Storage) -> bool {
    if s.sent == 0 {
        return false;
    }
    if c.batch_reserve >= s.ipq {
        return false;
    }
    if s.ipq - c.batch_reserve < IP_ROOM {
        return false;
    }
    (USER_ROOM <= s.userq) & (s.ipq <= s.defer)
}

/// A closed connection's TCB with `c`'s settings (`TcpSpec.initial`): one
/// line per field of `control::Tcb`.
fn initial_tcb(c: &Config, rtt_config: TcpConfig) -> Tcb {
    let rtt = Estimator::new(&rtt_config);
    Tcb {
        snd_una: 0,
        snd_next: 0,
        rcv_next: RECEIVE_BASE,
        now: 0,
        snd_window: 0,
        rcv_window: 0,
        max_rcv_right: RECEIVE_BASE,
        last_ack_sent: RECEIVE_BASE,
        snd_wl1: RECEIVE_BASE,
        snd_wl2: 0,
        congestion: Congestion::new(),
        state: State::Closed,
        passive: false,
        scaling: false,
        timestamps_active: false,
        sack_peer: false,
        sack_reported: false,
        sack_cover: None,
        sack_new: false,
        ecn_active: false,
        batch_pending: false,
        peer_fin: false,
        end_sent: false,
        close_queued: false,
        syn_retransmitted: false,
        peer_syns: 0,
        send_scale: 0,
        receive_scale: 0,
        iss: 0,
        max_window: 0,
        peer_mss: None,
        snd_up: None,
        rcv_up: None,
        held_fin: None,
        fin_seq: None,
        delivered: 0,
        last_sent_at: 0,
        user_deadline: None,
        timers: TimerTable::new(),
        probe_interval: 1000,
        unacked_bytes: 0,
        unacked_segments: 0,
        timing: None,
        challenge_start: 0,
        challenge_count: 0,
        rtt,
        rtt_config,
        ceiling: c.ceiling,
        ts_recent: None,
        last_peer_timestamp: None,
        ts_last_sent: 0,
        ts_clock_start: 0,
        echo_ce: false,
        cwr_pending: false,
        congestion_end: 0,
        ecn_blocked_until: None,
        sack_trigger: None,
        sack_history: [(0, 0); 4],
        sack_history_len: 0,
        keep_probes: 0,
        last_received: 0,
        quiet_until: if c.recovery { Some(120000) } else { None },
        source_route: None,
        nagle: c.nagle,
        keep_alive: c.keep_alive,
        report_errors: c.report_errors,
        report_delivery: c.report_delivery,
        route_from_user: false,
        local_address: None,
        remote_address: None,
        local_port: 0,
        remote_port: 0,
        source_wait: false,
        byte_counting: c.byte_counting,
        ipv6: c.ipv6,
        scale_enabled: c.scale_enabled,
        timestamps_enabled: c.timestamps_enabled,
        ecn_enabled: c.ecn_enabled,
        sack_enabled: c.sack_enabled,
        ack_mitigation: c.ack_mitigation,
        diffserv: c.diffserv.value(),
        ttl: c.ttl,
        offered_scale: c.offered_scale,
        override_timeout: c.override_timeout,
        r1: c.r1,
        r2: c.r2,
        r2_syn: c.r2_syn,
        challenge_limit: c.challenge_limit,
        challenge_interval: c.challenge_interval,
        send_capacity: 0,
        receive_capacity: 0,
        local_mss: c.local_mss,
        mms_r: c.mms_r,
        send_fraction: c.send_fraction,
        receive_fraction: c.receive_fraction,
        timer_slack: c.timer_slack,
        initial_rto: c.initial_rto,
        path_mtu: c.path_mtu,
        ts_offset: c.ts_offset,
        iss_offset: c.iss_offset,
        keep_idle: c.keep_idle,
        keep_interval: c.keep_interval,
        keep_limit: c.keep_limit,
    }
}

/// A fresh closed TCB after `old` (`TcpSpec.initial`), for a connection
/// that aborts itself when spent (`abort_spent`): every word of the
/// connection as `initial_tcb` starts it, with `old`'s clock, its settings
/// (`initial_tcb`'s from `nagle` on, as the commands left them, and the
/// estimator's), and its quiet time after a loss of memory (RFC 9293
/// section 3.4.3). The source route, the socket pair and the buffers'
/// capacities belonged to the connection and go with it.
fn fresh_tcb(old: &Tcb) -> Tcb {
    Tcb {
        snd_una: 0,
        snd_next: 0,
        rcv_next: RECEIVE_BASE,
        now: old.now,
        snd_window: 0,
        rcv_window: 0,
        max_rcv_right: RECEIVE_BASE,
        last_ack_sent: RECEIVE_BASE,
        snd_wl1: RECEIVE_BASE,
        snd_wl2: 0,
        congestion: Congestion::new(),
        state: State::Closed,
        passive: false,
        scaling: false,
        timestamps_active: false,
        sack_peer: false,
        sack_reported: false,
        sack_cover: None,
        sack_new: false,
        ecn_active: false,
        batch_pending: false,
        peer_fin: false,
        end_sent: false,
        close_queued: false,
        syn_retransmitted: false,
        peer_syns: 0,
        send_scale: 0,
        receive_scale: 0,
        iss: 0,
        max_window: 0,
        peer_mss: None,
        snd_up: None,
        rcv_up: None,
        held_fin: None,
        fin_seq: None,
        delivered: 0,
        last_sent_at: 0,
        user_deadline: None,
        timers: TimerTable::new(),
        probe_interval: 1000,
        unacked_bytes: 0,
        unacked_segments: 0,
        timing: None,
        challenge_start: 0,
        challenge_count: 0,
        rtt: Estimator::new(&old.rtt_config),
        ts_recent: None,
        last_peer_timestamp: None,
        ts_last_sent: 0,
        ts_clock_start: 0,
        echo_ce: false,
        cwr_pending: false,
        congestion_end: 0,
        ecn_blocked_until: None,
        sack_trigger: None,
        sack_history: [(0, 0); 4],
        sack_history_len: 0,
        keep_probes: 0,
        last_received: 0,
        source_route: None,
        route_from_user: false,
        local_address: None,
        remote_address: None,
        local_port: 0,
        remote_port: 0,
        source_wait: false,
        send_capacity: 0,
        receive_capacity: 0,
        ..*old
    }
}

impl<M: Memory> TcpConnection<M> {
    /// A closed connection with `config` (`TcpSpec.initial`) on the memory
    /// `parts`, with no buffers yet. `Err` gives `parts` back when the
    /// settings are outside the spec's ranges or do not fit its queues.
    pub fn new(config: Config, parts: Parts<M>) -> Result<Self, Parts<M>> {
        let storage = Storage {
            option_octets: route_octets(&None) as u64,
            sent: parts.sent.as_ref().len(),
            ipq: parts.ip.as_ref().len(),
            userq: parts.user.as_ref().len(),
            defer: parts.deferred.as_ref().len(),
        };
        if !valid(&config, &storage) {
            return Err(parts);
        }
        let rtt_config =
            match TcpConfig::new(config.granularity, config.initial_rto, 1000, config.ceiling) {
                Some(rtt_config) => rtt_config,
                None => return Err(parts),
            };
        let c = &config;
        let tcb = initial_tcb(c, rtt_config);
        let mut window = Window::new(parts.held);
        window.reset(RECEIVE_BASE);
        let mut deferred = parts.deferred;
        empty_places(deferred.as_mut());
        Ok(Self {
            tcb,
            unsent: 0,
            sent: SentRing::new(parts.sent),
            send_buffer: SendBuffer::new(),
            window,
            peer: Scoreboard::new(parts.board),
            ip: Ring::new(parts.ip),
            user: Ring::new(parts.user),
            fx: core::array::from_fn(|_| None),
            fx_len: 0,
            deferred,
            deferred_len: 0,
            releasing: 0,
            retained_syn: None,
            holding: Hold::Nothing,
            previous_time_wait: None,
            pinned: None,
            packets: parts.packets,
            choice: Choice {
                ack_delay: c.ack_delay,
                initial_window: None,
                loss_threshold: None,
                one_segment: None,
                restart_window: None,
                growth: None,
                close_ok: false,
            },
            // `valid_storage` keeps the batch reserve and `IP_ROOM` (which
            // is more than `IP_WORK + SPENT_IP`) within the IP queue.
            ip_work_limit: storage.ipq - c.batch_reserve - (IP_WORK + SPENT_IP),
            ip_room_limit: storage.ipq - c.batch_reserve - IP_ROOM,
            owed: false,
            tick_at: None,
            logged: false,
            told: false,
            syn: None,
            sizes_wait: false,
        })
    }

    /// The connection's memory back, its queues emptied: what `new` was
    /// given. The buffers an open brought, if it still holds them, are
    /// dropped with it; a connection gives them back when it closes
    /// (`Event::Closed`).
    pub fn into_parts(self) -> Parts<M> {
        Parts {
            packets: self.packets,
            held: self.window.into_held(),
            board: self.peer.into_words(),
            sent: self.sent.into_entries(),
            ip: self.ip.into_slots(),
            user: self.user.into_slots(),
            deferred: self.deferred,
        }
    }

    /// The sizes of the connection's queues.
    fn storage(&self) -> Storage {
        Storage {
            option_octets: route_octets(&None) as u64,
            sent: self.sent.capacity(),
            ipq: self.ip.capacity(),
            userq: self.user.capacity(),
            defer: self.deferred.as_ref().len(),
        }
    }

    /// RFC 9293 section 3.10.7.2 (`TcpSpec.Host.receive`): a record in
    /// LISTEN takes the path of the SYN that reached it before it processes
    /// that SYN: the family, `MMS_R`, the local MSS and the path MTU of
    /// `config`, which is its own configuration with the path's facts, and
    /// the keyed part of its ISS, which is the pair's. Everything else it
    /// was given stays. `false`, and nothing changes, when the record is
    /// not in LISTEN or `config` is not valid on the path.
    pub fn take_path(&mut self, config: &Config) -> bool {
        if !matches!(self.tcb.state, State::Listen) {
            return false;
        }
        self.path_of(config)
    }

    /// The family, `MMS_R`, the local MSS, the path MTU and the keyed part
    /// of the ISS of `config` taken, when `config` is valid on the
    /// connection's queues; whether it was.
    fn path_of(&mut self, config: &Config) -> bool {
        let storage = self.storage();
        if !valid(config, &storage) {
            return false;
        }
        self.tcb.ipv6 = config.ipv6;
        self.tcb.mms_r = config.mms_r;
        self.tcb.local_mss = config.local_mss;
        self.tcb.path_mtu = config.path_mtu;
        self.tcb.iss_offset = config.iss_offset;
        true
    }

    /// Keeps the SYN `d` that reached the connection in LISTEN until IP's
    /// sizes for its pair come; `false`, and `d` dropped, when the
    /// connection is not in LISTEN or keeps one already.
    pub fn park(&mut self, d: Datagram<M>) -> bool {
        if !matches!(self.tcb.state, State::Listen) | self.syn.is_some() {
            return false;
        }
        self.syn = Some(d);
        true
    }

    /// The SYN kept by `park`, taken out.
    pub fn unpark(&mut self) -> Option<Datagram<M>> {
        self.syn.take()
    }

    /// Whether the connection keeps a SYN that reached it in LISTEN.
    pub const fn parked(&self) -> bool {
        self.syn.is_some()
    }

    /// The next active OPEN sends its SYN only once IP's sizes for its
    /// pair come (`sized`), as an OPEN that names no local address waits
    /// for IP's selection (MUST-44).
    pub const fn await_sizes(&mut self) {
        self.sizes_wait = true;
    }

    /// Whether the connection waits for IP's sizes for its pair: it keeps
    /// a SYN that reached it in LISTEN, or its active OPEN waits for them.
    pub fn needs_sizes(&self) -> bool {
        self.syn.is_some() | (self.sizes_wait & (self.tcb.state == State::SynSent))
    }

    /// IP's sizes for the pair of the active OPEN waiting for them, as the
    /// settings on that path `config` (`TcpSpec.Host.configured`), at
    /// `now`, with the local socket the host gave it, `local`: the
    /// connection takes them, when they are valid on its queues, and sends
    /// its SYN (RFC 9293 section 3.10.1). An OPEN that named no local
    /// address takes `local` as IP's selection (MUST-44: "the TCP
    /// implementation MUST ask the IP layer to select a local IP address
    /// before sending the (first) SYN") and the port the host chose. An
    /// event like an input from IP. Nothing when no OPEN waits.
    pub fn sized(&mut self, now: Time, config: Option<Config>, local: Socket) {
        let waiting = self.sizes_wait & (self.tcb.state == State::SynSent);
        self.sizes_wait = false;
        if !waiting {
            return;
        }
        let start = self.begin(now.0);
        let _ = self.time();
        self.logged = true;
        if let Some(config) = config {
            let _ = self.path_of(&config);
        }
        let before = self.before();
        if self.tcb.source_wait {
            self.tcb.source_wait = false;
            self.tcb.local_address = Some(local.address);
            self.tcb.local_port = local.port;
        }
        let iss = self.draw_iss();
        self.start_syn(iss, false);
        self.finalize(&before, false);
        let _ = self.finish_step(true);
        self.end(start);
    }

    /// RFC 6528 section 3: `F()`, the keyed part of the connection's ISS,
    /// for the socket pair it is on, before its ISS is drawn.
    pub fn set_iss_offset(&mut self, offset: u32) {
        self.tcb.iss_offset = offset;
    }

    /// RFC 9293 section 3.3.2: the connection's state.
    pub fn state(&self) -> State {
        self.tcb.state
    }

    /// RFC 2474 section 3: the DSCP the connection sends with now.
    pub fn diffserv(&self) -> u8 {
        self.tcb.diffserv
    }

    /// RFC 9293 section 3.7.1: the MSS the peer's SYN offered, if any.
    pub fn peer_mss(&self) -> Option<u16> {
        self.tcb.peer_mss
    }

    /// RFC 9293 section 3.9.1.1: the local address of every segment the
    /// connection sends (MUST-45): the one its OPEN named, IP selected
    /// (`Reply::SrcAddr`, MUST-44) or the peer's first segment came
    /// to; `None` before any of these.
    pub fn local_address(&self) -> Option<fictionet_core::Address> {
        self.tcb.local_address
    }

    /// Whether the connection runs over IPv6.
    pub fn ipv6(&self) -> bool {
        self.tcb.ipv6
    }

    /// RFC 9293 section 3.9.1.2: whether a write of `length` octets is one
    /// the connection refuses now for room in its send buffer alone (a
    /// writable state, no close queued, `unsent + flight + length` over the
    /// send capacity; `write` in rules.rs) and takes once acknowledgments
    /// empty the buffer: it is no longer than the whole buffer.
    pub fn write_waits(&self, length: u64) -> bool {
        let flight = control::sub0(self.tcb.snd_next, self.tcb.snd_una);
        control::writable(self.tcb.state)
            & !self.tcb.close_queued
            & (length <= self.tcb.send_capacity)
            & (length > control::sub0(self.tcb.send_capacity, self.unsent + flight))
    }

    /// Whether every connection made from `config` is taken by `new`
    /// whatever its path and its queues' sizes: the checks of `valid` that
    /// read neither (its family, `MMS_R`, path MTU and the option octets of
    /// its route; the queues), and the estimator's settings.
    pub fn admits(config: &Config) -> bool {
        let estimator =
            TcpConfig::new(config.granularity, config.initial_rto, 1000, config.ceiling);
        valid_retries(config) & valid_settings(config) & estimator.is_some()
    }

    /// Whether the connection holds the buffers an open handed over.
    pub const fn has_buffers(&self) -> bool {
        self.tcb.send_capacity > 0
    }

    /// RFC 9293 section 3.9.1.2: the send buffer's capacity in octets, zero
    /// without buffers.
    pub const fn send_capacity(&self) -> u64 {
        self.tcb.send_capacity
    }

    /// The receive buffer's capacity in octets, zero without buffers.
    pub const fn receive_capacity(&self) -> u64 {
        self.tcb.receive_capacity
    }

    /// The connection's clock, in milliseconds.
    pub fn now(&self) -> u64 {
        self.tcb.now
    }

    /// Octets written and not yet sent.
    pub fn unsent(&self) -> u64 {
        self.unsent
    }

    /// Octets sent and not yet acknowledged, with SYN and FIN.
    pub fn in_flight(&self) -> u64 {
        self.tcb.snd_next - self.tcb.snd_una
    }

    /// Octets received in order and not yet consumed.
    pub fn ready(&self) -> u64 {
        self.window.ready()
    }

    /// RFC 9293 section 3.9.1.3: the ready octets, in order, where they
    /// lie in the receive buffer: the part up to the buffer's end, then the
    /// part from its start. The taker says how many it took with
    /// `Call::Receive`.
    pub fn readable(&self) -> (&[u8], &[u8]) {
        self.window.readable(self.window.ready())
    }

    /// The first part `readable` gives, for the taker to read and change in
    /// place (as smoltcp's `recv` gives its ring). The octets are the
    /// application's: TCP has acknowledged them and never reads them again.
    /// `None` before an OPEN has brought the buffers (none ready).
    pub fn readable_front_mut(&mut self) -> Option<&mut [u8]> {
        self.window.readable_front_mut()
    }

    /// Octets the application consumed so far.
    pub fn delivered(&self) -> u64 {
        self.tcb.delivered
    }

    /// RFC 9293 section 3.9.1.2: the octets a SEND can give now, the room
    /// left in the send buffer (`write` in rules.rs); zero when the
    /// connection takes no SEND (not a writable state, or a CLOSE queued).
    pub fn send_room(&self) -> u64 {
        if control::writable(self.tcb.state) & !self.tcb.close_queued {
            let flight = control::sub0(self.tcb.snd_next, self.tcb.snd_una);
            control::sub0(self.tcb.send_capacity, self.unsent + flight)
        } else {
            0
        }
    }

    /// RFC 9293 section 3.9.1.2: whether the connection takes a SEND now: a
    /// writable state, and no CLOSE queued (`write` in rules.rs).
    pub fn takes_send(&self) -> bool {
        control::writable(self.tcb.state) & !self.tcb.close_queued
    }

    /// RFC 9293 section 3.3.1: SND.UNA, in the connection's sequence space
    /// (its wire value is the low 32 bits).
    pub const fn snd_una(&self) -> u64 {
        self.tcb.snd_una
    }

    /// The sequence number the next octet a SEND gives takes, in the
    /// connection's sequence space: after those sent and those waiting.
    pub const fn send_end(&self) -> u64 {
        self.tcb.snd_next + self.unsent
    }

    /// Octets SEND gave that are not yet acknowledged: those the send
    /// buffer holds.
    pub const fn unacknowledged(&self) -> u64 {
        self.send_buffer.bytes()
    }

    /// RFC 9293 section 3.8.5 (MUST-33): how much urgent data remains to be
    /// read.
    pub fn urgent_left(&self) -> u64 {
        let t = &self.tcb;
        // With no urgent pointer there is no urgent data; RCV.NXT counts
        // the FIN, so it is not a pointer.
        match t.rcv_up {
            Some(up) => {
                let fin = if t.peer_fin { 1 } else { 0 };
                control::sub0(up, t.rcv_next - fin - self.window.ready())
            }
            None => 0,
        }
    }

    /// RFC 9293 section 3.9.1.1: when the user timeout ends the
    /// connection, in milliseconds of its clock, or `None`.
    pub fn user_timeout_at(&self) -> Option<u64> {
        self.tcb.deadline(control::APPLICATION)
    }

    /// RFC 9293 section 3.3.1: SND.WND.
    pub fn snd_wnd(&self) -> u64 {
        self.tcb.snd_window
    }

    /// RFC 9293 section 3.3.1: RCV.WND.
    pub fn rcv_wnd(&self) -> u64 {
        self.tcb.rcv_window
    }

    /// RFC 5681: the congestion window.
    pub fn congestion_window(&self) -> u64 {
        self.tcb.congestion.cwnd
    }

    /// RFC 6298: the retransmission timeout.
    pub fn rto(&self) -> u64 {
        self.tcb.rto()
    }

    /// Whether a reception batch is pending.
    pub fn batch_pending(&self) -> bool {
        self.tcb.batch_pending
    }

    /// Requests owed to IP.
    pub fn ip_queued(&self) -> usize {
        self.ip.len()
    }

    /// RFC 9293 section 3.9.1.5: STATUS's answer from the TCB: of "local
    /// socket, remote socket, local connection name, receive window, send
    /// window, connection state, number of buffers awaiting acknowledgment,
    /// number of buffers pending receipt, urgent state, Diffserv field
    /// value, security/compartment, and transmission timeout", the ones the
    /// TCB holds (`Status`).
    pub fn status_info(&self) -> Status {
        Status {
            state: self.state(),
            receive_window: self.rcv_wnd(),
            send_window: self.snd_wnd(),
            unacknowledged: self.unacknowledged(),
            ready: self.ready(),
            urgent: self.urgent_left(),
            diffserv: self.diffserv(),
            timeout_at: self.user_timeout_at(),
        }
    }

    /// RFC 9293 section 3.4.3: the host lost its memory of the sequence
    /// numbers it used, at `now`: the connection goes, its application is
    /// told it was aborted, and it sends no segment for one MSL. An event
    /// like an input from IP, taken only when every result it can cause
    /// has room (`Room<Up<IpUp>>`); whether it was taken.
    pub fn lose_memory(&mut self, now: Time) -> bool {
        if !self.room_below() {
            return false;
        }
        let start = self.begin(now.0);
        let _ = self.time();
        self.lost_event();
        let _ = self.finish_step(true);
        self.end(start);
        true
    }

    /// Forgets the pinned position once no segment's text can name the
    /// send buffer: nothing is owed to IP and no segment is deferred
    /// (between events there are no effects).
    fn unpin(&mut self) {
        if self.ip.is_empty() & (self.deferred_len == 0) {
            self.pinned = None;
        }
    }

    /// Notices queued for the application.
    pub fn user_queued(&self) -> usize {
        self.user.len()
    }

    // ---- Room (`TcpSpec.Engine.Free`, reserved for the largest result).
    // The retransmission queue is not among the queues counted: a send waits
    // for a place in it (`TcpSpec.mayDispatch`, `finReady`), so an
    // acknowledgment that frees places is always taken.

    /// Whether the requests for IP and the deferred segments stay within
    /// `limit` (`ip_work_limit` or `ip_room_limit`, which leave out the
    /// places a pending batch is promised and the places reserved), and
    /// `user` places are free toward the application. Each count is at
    /// most its queue's size, so no sum overflows.
    #[inline(always)]
    fn free(&self, limit: usize, user: usize) -> bool {
        (self.ip.len() + self.deferred_len <= limit)
            & (self.user.len() + user <= self.user.capacity())
    }

    /// Whether the connection is spent (`TcpSpec.Engine.Spent`): a word of
    /// the TCB is near its limit (`Tcb::spent`), or the oldest unacknowledged
    /// segment's transmission count is within a `CYCLE` of `HORIZON`. A
    /// retransmission needs no time, so no clock bounds that count. Every
    /// event that leaves the connection spent is followed by its abort
    /// (`finalize`, `abort_spent`), so between events it is never spent.
    fn spent(&self) -> bool {
        let head = match self.sent.front() {
            Some(entry) => entry.transmissions >= control::HORIZON - control::CYCLE,
            None => false,
        };
        self.tcb.spent() | head
    }

    /// Whether the engine's own work (a poll, a send or a delivery) may run:
    /// room for its one result and for the abort that follows it if it
    /// spends the connection (`TcpSpec.Engine.WorkRoom`).
    fn work_room(&self) -> bool {
        self.free(self.ip_work_limit, USER_WORK + SPENT_USER)
    }

    /// Whether an input is admitted: room for a step's polls, then for the
    /// input's own result (`TcpSpec.Engine.Room`).
    fn output_room(&self) -> bool {
        self.free(self.ip_room_limit, USER_ROOM)
    }

    fn room_below(&self) -> bool {
        self.output_room()
    }

    fn room_above(&self) -> bool {
        !self.tcb.batch_pending & self.output_room()
    }

    // ---- One `EngineStep` each.

    /// A command at the connection's clock, after the deletion of a
    /// TIME-WAIT connection whose timer has run out.
    fn command_event(&mut self, command: Command<M>) {
        self.logged = true;
        self.time_wait_event();
        match command {
            streams::Command::Stream {
                call: streams::Call::Receive { count },
                ..
            } => self.receive_event(count),
            other => {
                let before = self.before();
                let refresh = self.command_core(other);
                self.finalize(&before, refresh);
            }
        }
    }

    /// RECEIVE (`Call::Receive`): the taker read `count` ready octets
    /// where they lie (`consume`). When that changes nothing but the
    /// receive side and has no effect (no window update, no urgent report)
    /// in a state other than CLOSED, `finalize` would leave everything as
    /// it is but for its spent test (`delivered` moved): no effect to
    /// queue, no buffers to give back, the head entry and cwnd unchanged
    /// (no advice), the timers recomputed from send-side state the last
    /// event left (each row as the last `finalize` set it), and no
    /// TIME-WAIT to restore. It is run only when there is an effect;
    /// otherwise only the spent test is (`abort_if_spent`). `consume`
    /// changes none of what `before` reads, so `before` is read after it.
    fn receive_event(&mut self, count: u64) {
        let effects = self.fx_len;
        self.told = false;
        self.consume(count);
        if (self.fx_len == effects) & !self.told & (self.tcb.state != State::Closed) {
            self.abort_if_spent();
        } else {
            let before = self.before();
            self.finalize(&before, false);
        }
    }

    /// An input from IP at the connection's clock. A TIME-WAIT connection
    /// whose timer has run out is deleted first, and anything but a segment
    /// first ends a pending reception batch.
    fn below_event(&mut self, below: IpUp<M>, reading: &Reading) {
        self.logged = true;
        self.time_wait_event();
        // A segment that carries nothing for the connection ends the batch
        // as IP's `Upward::None` does.
        let segment = matches!(reading, Reading::Segment(_));
        if self.tcb.batch_pending & !segment {
            self.finish_batch_event();
        }
        let before = self.before();
        let time_wait = if self.tcb.state == State::TimeWait {
            Some(Saved {
                tcb: self.tcb,
                start: self.window.start(),
                ready: self.window.ready(),
            })
        } else {
            None
        };
        let refresh = self.below_core(below, reading);
        if self.tcb.state == State::SynReceived {
            if let Some(saved) = time_wait {
                self.previous_time_wait = Some(saved);
            }
        }
        self.finalize(&before, refresh);
    }

    /// The loss of memory (`lose_memory`) at the connection's clock, as an
    /// input from IP other than a segment: a TIME-WAIT connection whose
    /// timer has run out is deleted first, and a pending reception batch
    /// ends.
    fn lost_event(&mut self) {
        self.logged = true;
        self.time_wait_event();
        if self.tcb.batch_pending {
            self.finish_batch_event();
        }
        let before = self.before();
        self.memory_lost();
        self.finalize(&before, false);
    }

    /// `TcpProtoSpec.EventOk`: in TIME-WAIT, an event at or after the
    /// timer's end is the deletion. Timers are polled when the clock moves,
    /// so this is a TIME-WAIT connection that came back with its timer run
    /// out (`keep_time_wait`) during a step that takes another input.
    fn time_wait_event(&mut self) {
        if self.time_wait_over() {
            let before = self.before();
            self.end_time_wait();
            self.finalize(&before, false);
        }
    }

    fn finish_batch_event(&mut self) {
        let before = self.before();
        self.finish_batch();
        self.finalize(&before, false);
    }

    /// `dispatch` of what `dispatch_plan` found: the FIN, or `count`
    /// octets of text, which `may_dispatch` allowed with the congestion
    /// state after the idle restart. `dispatch` would find the same, as
    /// nothing changed since the plan, so it is not asked again.
    fn dispatch_event(&mut self, plan: Dispatch) {
        let before = self.before();
        match plan {
            Dispatch::Text(count) => {
                let idle = control::sub0(self.tcb.now, self.tcb.last_sent_at);
                let rto = self.tcb.rto();
                self.tcb.congestion =
                    control::idle_restart(self.tcb.congestion, &self.choice, idle, rto);
                self.send_text(count);
            }
            Dispatch::Fin => self.send_fin(),
            Dispatch::Nothing => {}
        }
        self.finalize(&before, false);
    }

    fn deliver_event(&mut self) {
        let before = self.before();
        self.deliver();
        self.finalize(&before, false);
    }

    /// `TimerAdvance.service`: one poll at `target`.
    fn poll_event(&mut self) {
        let before = self.before();
        self.poll();
        self.finalize(&before, false);
    }

    // ---- The engine's own events.

    /// The earliest deadline a poll services (`TcpSpec.nextDeadline`).
    #[inline(always)]
    fn next_deadline(&self) -> Option<u64> {
        let table = match self.tcb.timers.next_deadline() {
            Some(time) => Some(time.0),
            None => None,
        };
        let user = if self.failure_ready() {
            self.tcb.user_deadline
        } else {
            None
        };
        match (table, user) {
            (Some(a), Some(b)) => Some(if a < b { a } else { b }),
            (Some(a), None) => Some(a),
            (None, b) => b,
        }
    }

    /// The start of a step at `now`: its events run at the later of `now`
    /// and the clock (`TcpSpec.Clock`, `TcpSpec.advance`). Answers the clock
    /// before, for `end`.
    fn begin(&mut self, now: u64) -> u64 {
        let start = self.tcb.now;
        self.tcb.advance(now);
        self.logged = false;
        start
    }

    /// The end of a step: the clock is the time of the last event the RFC
    /// log records, so a step that recorded none (no input taken, and no
    /// poll, send or delivery that queued an output) leaves it where it
    /// was, even when a timer it polled changed the connection's own
    /// variables.
    fn end(&mut self, start: u64) {
        if !self.logged {
            self.tcb.now = start;
        }
    }

    /// Polls each timer due by the clock, which `begin` brought to the
    /// step's time: once each while the engine's own work has room, at
    /// most `POLLS` times. A deadline at `FAR` never comes.
    fn time(&mut self) -> bool {
        let mut did = false;
        let mut polls = 0;
        while polls < POLLS {
            polls += 1;
            match self.next_deadline() {
                Some(deadline) => {
                    if !control::reached(deadline, self.tcb.now) {
                        return did;
                    }
                    if !self.work_room() {
                        return did;
                    }
                    self.poll_event();
                    did = true;
                }
                None => return did,
            }
        }
        did
    }

    /// What a dispatch of `dispatch_count`'s count would send: the FIN
    /// when it is ready (there is then nothing unsent), else that count of
    /// text when `may_dispatch` allows it with the congestion state after
    /// the idle restart, else nothing. Both read that state, so it is
    /// worked out once.
    fn dispatch_plan(&mut self) -> Dispatch {
        if self.fin_ready() {
            return Dispatch::Fin;
        }
        // `may_dispatch` refuses a count of zero, and with nothing unsent
        // the count is zero whatever the windows allow.
        if self.unsent == 0 {
            return Dispatch::Nothing;
        }
        let saved = self.tcb.congestion;
        let idle = control::sub0(self.tcb.now, self.tcb.last_sent_at);
        let rto = self.tcb.rto();
        self.tcb.congestion = control::idle_restart(saved, &self.choice, idle, rto);
        let room = control::sub0(self.tcb.usable_right(), self.tcb.snd_next);
        let count = control::min64(room, control::min64(self.unsent, self.payload_limit()));
        let text = self.dispatches(count);
        self.tcb.congestion = saved;
        if text {
            Dispatch::Text(count)
        } else {
            Dispatch::Nothing
        }
    }

    /// Whether `count` octets of text may go now: a count, a state that
    /// sends, and `may_dispatch`.
    fn dispatches(&self, count: u64) -> bool {
        if count == 0 {
            return false;
        }
        if !self.tcb.sending() {
            return false;
        }
        self.may_dispatch(count)
    }

    /// Whether something may be sent (text unsent, or the FIN ready) and the
    /// engine's own work has room. The room is read only when something may
    /// be sent.
    fn send_has_room(&self) -> bool {
        if !((self.unsent > 0) | self.fin_ready()) {
            return false;
        }
        self.work_room()
    }

    /// Whether the end of the stream is due and the engine's own work has
    /// room.
    fn delivery_has_room(&self) -> bool {
        if !self.deliverable() {
            return false;
        }
        self.work_room()
    }

    /// Whether work is left (text unsent, the FIN ready, or the end of the
    /// stream due) that has no room. The room is read only when work is
    /// left.
    fn work_waits(&self) -> bool {
        if !((self.unsent > 0) | self.fin_ready() | self.deliverable()) {
            return false;
        }
        !self.work_room()
    }

    /// Whether a step settles: it polled a timer or took an input, a settle
    /// is owed and has room, or the tick text waits for has come.
    fn settles(&self, did: bool) -> bool {
        if did {
            return true;
        }
        if self.owed {
            if self.work_room() {
                return true;
            }
        }
        self.tick_due()
    }

    /// The count the engine dispatches: as much as both windows and one
    /// segment allow.
    fn dispatch_count(&mut self) -> u64 {
        // With nothing unsent the count is zero whatever the windows allow.
        if self.unsent == 0 {
            return 0;
        }
        let saved = self.tcb.congestion;
        let idle = control::sub0(self.tcb.now, self.tcb.last_sent_at);
        let rto = self.tcb.rto();
        self.tcb.congestion = control::idle_restart(saved, &self.choice, idle, rto);
        let room = control::sub0(self.tcb.usable_right(), self.tcb.snd_next);
        let count = control::min64(room, control::min64(self.unsent, self.payload_limit()));
        self.tcb.congestion = saved;
        count
    }

    /// RFC 9293 section 3.10.3 (`TcpSpec.Deliverable`): the end of the
    /// stream is due.
    fn deliverable(&self) -> bool {
        self.tcb.peer_fin & (self.window.ready() == 0) & !self.tcb.end_sent
    }

    /// Ends a pending batch, then sends what may be sent and delivers what
    /// is ready while the engine's own work has room (`TcpSpec.Settle`).
    /// Records whether it stopped for room with work left (`owed`).
    fn settle(&mut self) {
        if self.tcb.batch_pending {
            self.finish_batch_event();
        }
        let quiet = match self.tcb.quiet_until {
            Some(d) => self.tcb.now < d,
            None => false,
        };
        let mut going = !quiet;
        while going {
            going = false;
            // With nothing unsent and no FIN ready, `dispatch_plan` finds
            // nothing whatever the room, so the room is read only when
            // something may be sent.
            if self.send_has_room() {
                let plan = self.dispatch_plan();
                if !matches!(plan, Dispatch::Nothing) {
                    let before = self.tcb.snd_next;
                    self.dispatch_event(plan);
                    going = self.tcb.snd_next > before;
                }
            }
        }
        let mut delivering = true;
        while delivering {
            delivering = self.delivery_has_room();
            if delivering {
                self.deliver_event();
            }
        }
        // The room is read only when work is left.
        self.owed = self.work_waits();
        self.tick_at = if quiet { None } else { self.next_tick() };
    }

    /// The timestamp clock's next tick (one millisecond on), when text is
    /// left that only the clock holds back (RFC 7323 section 5.4); none
    /// otherwise, and none without room, where the owed work decides the
    /// wake.
    fn next_tick(&mut self) -> Option<u64> {
        // With nothing unsent nothing else is read.
        if self.unsent == 0 {
            return None;
        }
        if !self.work_room() | !self.tcb.sending() {
            return None;
        }
        let count = self.dispatch_count();
        if (count > 0) & self.tick_holds(count) {
            Some(control::later(self.tcb.now, 1))
        } else {
            None
        }
    }

    /// Whether the tick text waits for has come.
    fn tick_due(&self) -> bool {
        match self.tick_at {
            Some(at) => control::reached(at, self.tcb.now),
            None => false,
        }
    }

    /// The end of a step that may have done something: a step that polled
    /// a timer or took an input settles, and so does one with a settle
    /// owed and room for it. Answers whether the step did something.
    fn finish_step(&mut self, did: bool) -> bool {
        // The room is read only when it decides.
        if self.settles(did) {
            self.settle();
            return true;
        }
        false
    }

    /// The earliest moment a step has work with no new input. `Time(0)`
    /// for work waiting now: a settle owed, or a deadline at or before the
    /// clock. A deadline at `FAR` never comes: its wake is none. None
    /// while the engine's own work has no room.
    pub fn wake_at(&self) -> Option<Time> {
        let wake = self.wake_wanted();
        // With no wake wanted the room cannot change the answer, so it is
        // read only when there is one.
        match wake {
            Some(_) => {
                if self.work_room() {
                    wake
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// `wake_at` as if the engine's own work had room.
    fn wake_wanted(&self) -> Option<Time> {
        if self.owed {
            return Some(Time(0));
        }
        let deadline = match (self.next_deadline(), self.tick_at) {
            (Some(a), Some(b)) => Some(if a < b { a } else { b }),
            (Some(a), None) => Some(a),
            (None, b) => b,
        };
        match deadline {
            Some(deadline) => {
                if deadline == control::FAR {
                    None
                } else if deadline <= self.tcb.now {
                    Some(Time(0))
                } else {
                    Some(Time(deadline))
                }
            }
            None => None,
        }
    }
}

/// From below: IP's segments and reports. Each is taken only while every
/// result it can cause has room; a segment is read from its octets in
/// place (`wire::reading`), and octets that do not decode are dropped, as if
/// they never came.
impl<M: Memory> SM<Up<IpUp<M>>> for TcpConnection<M> {
    /// The room for the first input is read before the polls run: the
    /// polls keep it (`IP_ROOM`), so an input offered with room is taken.
    fn step<I: Source<Up<IpUp<M>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut going = self.room_below();
        let start = self.begin(now.0);
        let mut did = self.time();
        while going {
            match inputs.next() {
                Some(Up(below)) => {
                    let reading = wire::reading::<M>(&below);
                    if !matches!(reading, Reading::Dropped) {
                        self.below_event(below, &reading);
                        did = true;
                        going = self.room_below();
                    }
                }
                None => going = false,
            }
        }
        self.step_end(start, did, now)
    }
}

impl<M: Memory> TcpConnection<M> {
    /// The end of a step from below or above: the settle, the clock, and
    /// the wake.
    fn step_end(&mut self, start: u64, did: bool, now: Time) -> Option<Time> {
        let worked = self.finish_step(did);
        self.end(start);
        if worked { Some(now) } else { self.wake_at() }
    }

    /// A step from below with the one input `input`, already read as
    /// `reading` (the host reads a segment's octets to route it): as
    /// `SM::step`, the input taken out of `input` when there is room for
    /// it.
    pub(crate) fn step_read(
        &mut self,
        now: Time,
        input: &mut Option<IpUp<M>>,
        reading: &Reading,
    ) -> Option<Time> {
        let going = self.room_below();
        let start = self.begin(now.0);
        let mut did = self.time();
        if going {
            if let Some(below) = input.take() {
                self.below_event(below, reading);
                did = true;
            }
        }
        self.step_end(start, did, now)
    }
}

/// From above: the application's commands.
impl<M: Memory> SM<Down<Command<M>>> for TcpConnection<M> {
    /// The same order as from below: room, then the clock, then the
    /// commands, then the settle.
    fn step<I: Source<Down<Command<M>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut going = self.room_above();
        let start = self.begin(now.0);
        let mut did = self.time();
        while going {
            match inputs.next() {
                Some(Down(command)) => {
                    self.command_event(command);
                    did = true;
                    going = self.room_above();
                }
                None => going = false,
            }
        }
        self.step_end(start, did, now)
    }
}

/// Upward: notices for the application, oldest first (`drainUser`).
impl<M: Memory> Source<Up<Event<M>>> for TcpConnection<M> {
    fn next(&mut self) -> Option<Up<Event<M>>> {
        match self.user.pop() {
            Some(notice) => Some(Up(notice)),
            None => None,
        }
    }
}

/// No MPTCP options: what a segment pulled on its own carries.
const NO_MPTCP: Mptcp = Mptcp::empty();

/// Whether a segment with `flags` at `seq` carrying `text` octets carries
/// the MPTCP options `held`, given for the segments `cover` names: the
/// next segment; a segment with SYN; or a segment whose sequence space,
/// SYN and FIN counted, holds the octet at that sequence number (RFC 9293
/// section 3.4).
fn carries(held: &Mptcp, cover: Cover, flags: u8, seq: u32, text: u64) -> bool {
    if held.is_empty() {
        return false;
    }
    match cover {
        Cover::Next => true,
        Cover::Syn => flags & flags::SYN != 0,
        Cover::Octet(at) => {
            let syn = u64::from(flags & flags::SYN != 0);
            let fin = u64::from(flags & flags::FIN != 0);
            let length = text + syn + fin;
            let offset = (at as u32).wrapping_sub(seq);
            u64::from(offset) < length
        }
    }
}

impl<M: Memory> TcpConnection<M> {
    /// The next request for IP, oldest first (`drainIp`), built from what
    /// is owed when it is pulled: a segment's header is written into the
    /// packet taken for it when it became owed, in front of its text
    /// (`wire::sent`), with the MPTCP options `held` when it carries them
    /// (`carries`); and whether it did. A segment with no encoding is
    /// dropped, and the next one pulled.
    pub(crate) fn pull(&mut self, held: &Mptcp, cover: Cover) -> Option<(Request<M>, bool)> {
        loop {
            let owed = match self.ip.pop() {
                Some(owed) => owed,
                None => return None,
            };
            self.unpin();
            match owed {
                Owed::Segment(owing) => {
                    let h = owing.header;
                    let text = owing.text.octets();
                    let carried = carries(held, cover, h.flags, h.seq, text);
                    let extra: &[u8] = if carried { held.octets() } else { &[] };
                    if let Some(send) = self.sent_segment(owing, extra) {
                        return Some((datagrams::Request::Send(send), carried));
                    }
                }
                Owed::Query(query) => return Some((datagrams::Request::Query(query), false)),
            }
        }
    }

    /// The SEND of the owed segment `owing`, `extra` after its options, or
    /// `None` when it has no encoding (`wire::sent`).
    fn sent_segment(&mut self, owing: Owing<M::Packet>, extra: &[u8]) -> Option<IpSend<M>> {
        let fields = wire::wire_of(owing.source_port, owing.destination_port, &owing.header);
        let route = self.tcb.source_route;
        let Some((segment, leading)) = wire::sent::<M>(
            &self.send_buffer,
            &mut self.packets,
            (&owing.source, &owing.destination),
            &fields,
            owing.text,
            extra,
            &route,
        ) else {
            return None;
        };
        Some(datagrams::IpSend {
            source: owing.source,
            destination: owing.destination,
            protocol: PROTOCOL,
            tos: owing.tos,
            hop_limit: Some(owing.ttl),
            dont_fragment: true,
            options: leading,
            payload: Outgoing {
                segment,
                rcv_buff: owing.rcv_buff,
                rcv_user: owing.rcv_user,
            },
            receiver_limit: Some(owing.receiver_limit),
            initializing: false,
        })
    }
}

/// Downward: requests for IP, oldest first (`pull`), with no MPTCP
/// options.
impl<M: Memory> Source<Down<Request<M>>> for TcpConnection<M> {
    fn next(&mut self) -> Option<Down<Request<M>>> {
        match self.pull(&NO_MPTCP, Cover::Next) {
            Some((request, _)) => Some(Down(request)),
            None => None,
        }
    }
}

impl<M: Memory> Holds<Up<Event<M>>> for TcpConnection<M> {
    fn holds(&self) -> bool {
        !self.user.is_empty()
    }
}

impl<M: Memory> Holds<Down<Request<M>>> for TcpConnection<M> {
    fn holds(&self) -> bool {
        !self.ip.is_empty()
    }
}

impl<M: Memory> Room<Up<IpUp<M>>> for TcpConnection<M> {
    fn room(&self) -> bool {
        self.room_below()
    }
}

impl<M: Memory> Room<Down<Command<M>>> for TcpConnection<M> {
    fn room(&self) -> bool {
        self.room_above()
    }
}

impl<M: Memory> Wake for TcpConnection<M> {
    fn wake(&self) -> Option<Time> {
        self.wake_at()
    }
}
