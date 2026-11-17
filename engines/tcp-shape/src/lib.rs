#![no_std]
//! Translation and storage experiment for a TCP connection and a table of
//! machines. This is not a TCP engine. Protocol decisions stay in TcpEngineSpec;
//! these operations exercise its prospective storage and the shared traits.

use fictionet_core::byte_stream::{Buffers, octets::Octets};
use fictionet_core::byte_stream::{Choice, ReceiveBuffer, Refusal};
use fictionet_core::rtt::{Tcp, TcpConfig};
use fictionet_core::{
    Holds, Queue, Room, SM, Source, Table, Time, TimerArmError, TimerTable, Wake,
};

pub const RECEIVE_BYTES: usize = 65536;
pub const RECEIVE_WORDS: usize = 1024;
pub const SEND_SLOTS: usize = 64;
pub const TIMER_KINDS: usize = 12;

/// Addresses include the full IPv6 form; v4 uses the low four octets.
pub struct FourTuple {
    pub local: [u8; 16],
    pub remote: [u8; 16],
    pub local_port: u16,
    pub remote_port: u16,
}

pub enum Phase {
    Closed,
    Listen,
    SynSent,
    SynReceived,
    Established,
    FinWait1,
    FinWait2,
    CloseWait,
    Closing,
    LastAck,
    TimeWait,
}

pub struct Congestion {
    pub window: u32,
    pub threshold: u32,
    pub duplicate_acks: u32,
    pub recovered: u32,
    pub in_recovery: bool,
    pub acknowledged: usize,
}

pub struct Timestamp {
    pub value: u32,
    pub at: Time,
    pub end: u32,
}

pub struct Sack {
    pub left: u32,
    pub right: u32,
}

pub struct Sent<B> {
    pub start: u32,
    pub bytes: Octets<B>,
    pub first_sent: Time,
    pub retransmitted: bool,
    pub syn: bool,
    pub fin: bool,
}

/// Scalar state, with bounded descriptors in place of unbounded histories.
/// Trusted route lookup remains a caller parameter, not a retained closure.
pub struct Tcb {
    pub phase: Phase,
    pub passive: bool,
    pub iss: u32,
    pub syn_retransmitted: bool,
    pub snd_una: u32,
    pub snd_next: u32,
    pub snd_window: u32,
    pub scaling: bool,
    pub scale_enabled: bool,
    pub send_scale: u8,
    pub receive_scale: u8,
    pub snd_wl1: u32,
    pub snd_wl2: u32,
    pub max_window: u32,
    pub max_rcv_right: u32,
    pub peer_mss: Option<u16>,
    pub snd_up: Option<u32>,
    pub rcv_next: u32,
    pub rcv_window: u32,
    pub rcv_up: Option<u32>,
    pub held_fin: Option<u32>,
    pub delivered: u64,
    pub fin_seq: Option<u32>,
    pub peer_fin: bool,
    pub end_sent: bool,
    pub close_queued: bool,
    pub now: Time,
    pub last_sent_at: Time,
    pub probe_interval: u64,
    pub unacked_bytes: usize,
    pub unacked_segments: usize,
    pub timing: Option<Timestamp>,
    pub challenge_start: Time,
    pub challenge_count: u32,
    pub rtt: Tcp,
    pub congestion: Congestion,
    pub nagle: bool,
    pub override_timeout: u64,
    pub r1: u32,
    pub r2: Option<u64>,
    pub r2_syn: u64,
    pub report_delivery: bool,
    pub challenge_limit: u32,
    pub challenge_interval: u64,
    pub offered_scale: u8,
    pub local_mss: u16,
    pub mms_r: u32,
    pub byte_counting: bool,
    pub send_fraction_numerator: u32,
    pub send_fraction_denominator: u32,
    pub receive_fraction_numerator: u32,
    pub receive_fraction_denominator: u32,
    pub timer_slack: u64,
    pub hold_window: bool,
    pub ipv6: bool,
    pub path_mtu: u32,
    pub timestamps_enabled: bool,
    pub timestamps_active: bool,
    pub ts_recent: Option<Timestamp>,
    pub last_peer_timestamp: Option<u32>,
    pub last_ack_sent: u32,
    pub ts_offset: u32,
    pub ts_last_sent: u32,
    pub ts_clock_start: Time,
    pub ecn_enabled: bool,
    pub ack_mitigation: bool,
    pub ecn_active: bool,
    pub echo_ce: bool,
    pub cwr_pending: bool,
    pub congestion_end: u32,
    pub sack_enabled: bool,
    pub sack_peer: bool,
    pub sack_trigger: Option<u32>,
    pub diffserv: u8,
    pub ttl: u8,
    pub route_from_user: bool,
    pub report_errors: bool,
    pub batch_pending: bool,
    pub keep_alive: bool,
    pub keep_idle: u64,
    pub keep_interval: u64,
    pub keep_limit: u32,
    pub keep_probes: u32,
    pub last_received: Time,
}

impl Tcb {
    pub fn new(cfg: &TcpConfig) -> Self {
        Self {
            phase: Phase::Closed,
            passive: false,
            iss: 0,
            syn_retransmitted: false,
            snd_una: 0,
            snd_next: 0,
            snd_window: 0,
            scaling: false,
            scale_enabled: true,
            send_scale: 0,
            receive_scale: 0,
            snd_wl1: 0,
            snd_wl2: 0,
            max_window: 0,
            max_rcv_right: 0,
            peer_mss: None,
            snd_up: None,
            rcv_next: 0,
            rcv_window: RECEIVE_BYTES as u32,
            rcv_up: None,
            held_fin: None,
            delivered: 0,
            fin_seq: None,
            peer_fin: false,
            end_sent: false,
            close_queued: false,
            now: Time(0),
            last_sent_at: Time(0),
            probe_interval: 1000,
            unacked_bytes: 0,
            unacked_segments: 0,
            timing: None,
            challenge_start: Time(0),
            challenge_count: 0,
            rtt: Tcp::new(cfg),
            congestion: Congestion {
                window: 14600,
                threshold: u32::MAX,
                duplicate_acks: 0,
                recovered: 0,
                in_recovery: false,
                acknowledged: 0,
            },
            nagle: true,
            override_timeout: 200,
            r1: 3,
            r2: Some(300000),
            r2_syn: 300000,
            report_delivery: true,
            challenge_limit: 10,
            challenge_interval: 5000,
            offered_scale: 7,
            local_mss: 1460,
            mms_r: 1480,
            byte_counting: false,
            send_fraction_numerator: 1,
            send_fraction_denominator: 2,
            receive_fraction_numerator: 1,
            receive_fraction_denominator: 2,
            timer_slack: 100,
            hold_window: false,
            ipv6: false,
            path_mtu: 1500,
            timestamps_enabled: true,
            timestamps_active: false,
            ts_recent: None,
            last_peer_timestamp: None,
            last_ack_sent: 0,
            ts_offset: 0,
            ts_last_sent: 0,
            ts_clock_start: Time(0),
            ecn_enabled: true,
            ack_mitigation: false,
            ecn_active: false,
            echo_ce: false,
            cwr_pending: false,
            congestion_end: 0,
            sack_enabled: true,
            sack_peer: false,
            sack_trigger: None,
            diffserv: 0,
            ttl: 64,
            route_from_user: false,
            report_errors: true,
            batch_pending: false,
            keep_alive: false,
            keep_idle: 7200000,
            keep_interval: 75000,
            keep_limit: 9,
            keep_probes: 0,
            last_received: Time(0),
        }
    }
}

/// A real-size row. Receive bytes and their occupancy bitmap are inline.
/// Payload owners, retransmission records and timers have fixed slot counts.
/// The timestamp, SACK and route capacities are storage choices for this
/// experiment; their eventual protocol admission proofs are not supplied here.
pub struct Connection<M, B> {
    pub machine: M,
    pub tcb: Tcb,
    pub receive: ReceiveBuffer<RECEIVE_BYTES, RECEIVE_WORDS>,
    pub send: Buffers<B, SEND_SLOTS>,
    pub outstanding: Queue<Sent<B>, SEND_SLOTS>,
    pub timestamps: Queue<Timestamp, SEND_SLOTS>,
    pub sacks: Queue<Sack, 4>,
    pub peer_sacks: Queue<Sack, 4>,
    pub source_route: Queue<u32, 9>,
    pub timers: TimerTable<TIMER_KINDS>,
    pub retained_syn: Option<Octets<B>>,
    pub deferred: Queue<Octets<B>, 2>,
}

impl<M, B: AsRef<[u8]>> Connection<M, B> {
    pub fn new(machine: M, cfg: &TcpConfig) -> Self {
        let send = match Buffers::new(65536, 1460, 65536) {
            Some(queue) => queue,
            None => panic!("fixed send layout"),
        };
        Self {
            machine,
            tcb: Tcb::new(cfg),
            receive: ReceiveBuffer::new(0),
            send,
            outstanding: Queue::new(),
            timestamps: Queue::new(),
            sacks: Queue::new(),
            peer_sacks: Queue::new(),
            source_route: Queue::new(),
            timers: TimerTable::new(),
            retained_syn: None,
            deferred: Queue::new(),
        }
    }

    pub fn receive_bytes(
        &mut self,
        choice: Choice,
        offset: u64,
        bytes: &[u8],
    ) -> Result<(), Refusal> {
        self.receive.insert(choice, offset, bytes)
    }

    pub fn write(&mut self, bytes: Octets<B>) -> Result<(), Octets<B>> {
        self.send.push(bytes)
    }

    pub fn take_write(&mut self) -> Option<Octets<B>> {
        self.send.pop()
    }

    pub fn arm(&mut self, kind: usize, at: Time) -> Result<(), TimerArmError> {
        self.timers.arm(kind, at)
    }
}

/// The host's table contains machines by value. Forwarding a step borrows
/// one row and completes that borrow before another table operation.
pub struct Connections<M, B, const N: usize> {
    pub rows: Table<FourTuple, Connection<M, B>, N>,
}

impl<M, B, const N: usize> Connections<M, B, N> {
    pub fn new() -> Self {
        Self { rows: Table::new() }
    }

    // The experiment retains ownership on refusal, including the inline window.
    // Stepping borrows a row in place; this large move is only admission.
    #[allow(clippy::result_large_err)]
    pub fn insert(
        &mut self,
        key: FourTuple,
        value: Connection<M, B>,
    ) -> Result<usize, (FourTuple, Connection<M, B>)> {
        self.rows.insert(key, value)
    }

    pub fn remove(&mut self, row: usize) -> Option<(FourTuple, Connection<M, B>)> {
        self.rows.remove(row)
    }

    pub fn step_row<I, S: Source<I>>(
        &mut self,
        row: usize,
        now: Time,
        input: &mut S,
    ) -> Option<Time>
    where
        M: SM<I>,
    {
        match self.rows.get_mut(row) {
            Some(connection) => connection.machine.step(now, input),
            None => None,
        }
    }

    pub fn room<I>(&self, row: usize) -> bool
    where
        M: Room<I>,
    {
        match self.rows.get(row) {
            Some(connection) => connection.machine.room(),
            None => false,
        }
    }

    pub fn holds<O>(&self, row: usize) -> bool
    where
        M: Holds<O>,
    {
        match self.rows.get(row) {
            Some(connection) => connection.machine.holds(),
            None => false,
        }
    }

    pub fn take<O>(&mut self, row: usize) -> Option<O>
    where
        M: Source<O>,
    {
        match self.rows.get_mut(row) {
            Some(connection) => connection.machine.next(),
            None => None,
        }
    }

    pub fn wake(&self, row: usize) -> Option<Time>
    where
        M: Wake,
    {
        match self.rows.get(row) {
            Some(connection) => connection.machine.wake(),
            None => None,
        }
    }
}

impl<M, B, const N: usize> Default for Connections<M, B, N> {
    fn default() -> Self {
        Self::new()
    }
}
