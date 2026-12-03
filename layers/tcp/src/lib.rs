#![no_std]
//! TCP as one layer of Fictionet's fused stack (RFC 9293, with RFC 7323's
//! window scaling and timestamps, RFC 6298's retransmission timer, RFC
//! 5681's congestion control and RFC 5961's checks).
//!
//! The layer is every connection of one host. A row holds one connection,
//! or waits in LISTEN on a port, or is CLOSED; the rows and their buffers
//! are the caller's memory, given once. A segment from IP is decoded once
//! where it lies (`fictionet_proto_tcp::segment::decode`, proved against
//! `rfc/tcp`), matched to its row, and the rules of section 3.10.7 run on
//! its fields and the row's. A pull writes one segment into the caller's
//! packet, its text copied from the send buffer and summed into the
//! checksum in one pass. The user's calls read and write the buffers in
//! place.

mod alive;
mod arrive;
mod assemble;
mod congestion;
mod conn;
mod cookie;
mod flight;
mod icmp;
mod listener;
mod memory;
mod output;
mod ring;
mod seq;
mod stream;
#[cfg(feature = "trace")]
pub mod trace;
mod user;

#[cfg(feature = "trace")]
extern crate std;

pub use arrive::{ACK, CWR, ECE, FIN, PSH, RST, Reply, SYN, Seg, URG, acceptable, has, seg_of};
pub use assemble::{Run, Runs};
pub use congestion::{Algorithm, Congestion, Recovery, Repair};
#[cfg(feature = "cubic")]
pub use congestion::{
    CUBIC_DELTA_MAX_MS, Cubic, cubic_duplicate_ack, cubic_hystart_exit, cubic_idle_restart,
    cubic_k_ms, cubic_new_ack, cubic_on_ece, cubic_on_loss, cubic_ssthresh, cubic_target,
    cubic_timeout, cubic_w, cubic_w_max_update, icbrt,
};
pub use conn::{
    Agreed, Answered, Bound, COLD_DEFERRED, COLD_RX, COLD_TX, Cc, ChallengeLimit, CloseReport,
    Conn, Crossing, DEFAULT_CHALLENGE_LIMIT, DEFAULT_R2_MS, Ecn, EcnState, Ends, Fin, FirstHandoff,
    INVALID_RATELIMIT_MS, IcmpReport, Idle, Incarnation, Isn, KarnRtt, KeepAlive, MIN_R2_SYN_MS,
    MSL_MS, Nagle, Opened, PartialAck, R1_RETRANSMISSIONS, RecoveryExit, RecvCold, ReopenState,
    Report, ReportSwitch, Reports, Reset, RetransLimits, Sack, Scaling, SendCold, Settings, Stamps,
    State, TCP_FIN_TIMEOUT_MS, TCP_KEEPALIVE_INTVL_MS, TCP_KEEPALIVE_PROBES, Timers,
};
pub use cookie::{Cookie, TsOptions};
pub use flight::{flight_runs_for, flight_runs_for_ipv4_floor};
pub use icmp::{Effect, MTU_MIN_V4, MTU_MIN_V6};
pub use listener::{LISTENERS, Listener, NO_LISTENER};
pub use memory::{Arenas, Config, EARLY_RUNS, Layout, MAX_HALF, Memory, layout, runs_for};
pub use output::{Built, Plan, Planned, shift_for};
pub use ring::Ring;
pub use seq::{CYCLE, FAR, lift_seq, lt32, reached, sub0, wire};
pub use stream::Status;
pub use user::{
    CallError, EPHEMERAL_FIRST, Receive, ephemeral_port, invalid_remote, unspecified_remote,
};

use fictionet_codec::checksum::Internet;
use fictionet_core::Address;
use fictionet_core::endpoints::{isn_hash, ts_offset_hash};
use fictionet_core::layer::Rows;
use fictionet_core::layer::{Arrival, Header, Holds, Layer, NoUnit, Pulled, Sending, Takes};
use fictionet_interface_datagrams::{
    Datagram, Errored, IpSend, LinkCast, PortUnreachable, Query, SendRefusal, TooBig, Up, Upward,
    length,
};
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpRowReport, TcpSetting,
    TcpState,
};
use fictionet_interface_streams::{Call, Called, Notice};
#[cfg(feature = "trace")]
use fictionet_layer_tcp_trace_derive::traced;

/// What IP hands TCP: a datagram, or an ICMP error, in the packet it came
/// in.
pub type FromIp<'a> = Up<Datagram<&'a [u8]>, Errored<&'a [u8]>>;

/// TCP's SEND to IP, the segment written in place behind IP's header: the
/// record carries the segment's length (RFC 1122 3.4 SEND's `len`).
pub type ToIp = IpSend<u32, ()>;

/// A report handed up asynchronously by `Tcp::pull`, tagged with the
/// connection's local name (RFC 9293 sections 3.6, 3.8.3, 3.8.5, 3.9.1.8).
pub type RowReport = TcpRowReport;

/// Additional parameters for `Call::Send` (RFC 9293 section 3.9.1.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SendParams {
    /// URGENT flag (RFC 9293 section 3.8.5, MUST-30/31).
    pub urgent: bool,
}

impl SendParams {
    /// Default SEND parameters (non-urgent).
    pub const NONE: Self = Self { urgent: false };
}

/// What TCP tells the layer above of a stream (`interfaces/streams`): its
/// asynchronous reports (`Notice::Report`) and refused calls.
pub type ToUser = Notice<TcpRowReport, TcpError>;

/// A call on a stream from the layer above (`interfaces/streams`).
///
/// RFC 9293 3.9.1: SEND (with optional URGENT flag) and RECEIVE of octets
/// written and read in place, CLOSE, ABORT.
pub type FromUser = Call<SendParams>;
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

/// What IP's facts about a datagram let TCP do with a SYN it carries
/// (RFC 9293 section 3.9.2.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Syns {
    /// Take it.
    Taken,
    /// Ignore it: "An incoming SYN with an invalid source address MUST be
    /// ignored either by TCP or by the IP layer (MUST-63)"; "A TCP
    /// implementation MUST silently discard an incoming SYN segment that is
    /// addressed to a broadcast or multicast address (MUST-57)".
    Ignored,
}

/// What IP's verdicts on the datagram `d` let TCP do with a SYN it carries.
///
/// A SYN is ignored when IP says it is addressed to a broadcast address (a
/// directed broadcast, or a frame not sent to this host alone) or comes
/// from a source invalid as a source (a directed broadcast, or an IPv6
/// anycast address). The addresses themselves TCP tests on the segment's
/// network (`syn_ignored`).
#[must_use]
pub const fn syns_of(d: &Datagram<&[u8]>) -> Syns {
    let link = d.link;
    let to_broadcast = d.directed_broadcast | !matches!(link, LinkCast::Unicast);
    let from_invalid = d.source_directed_broadcast | d.source_anycast;
    if to_broadcast | from_invalid {
        Syns::Ignored
    } else {
        Syns::Taken
    }
}

/// Whether a segment with control bits `flags` over `network` is a SYN TCP
/// ignores (RFC 9293 section 3.9.2.3, MUST-57 and MUST-63).
///
/// It is when IP's verdicts `syns` say so, when either address is a
/// multicast or limited broadcast address (a group source is invalid as a
/// source), or when the source is unspecified: IPv4 `{0, 0}` or
/// `{0, <Host-number>}`, a source only "as part of an initialization procedure by
/// which the host learns its own IP address" (RFC 1122 section 3.2.1.3 (a),
/// (b)), which IP lets through for that procedure and which no connection
/// is; the IPv6 unspecified address, "the absence of an address" (RFC 4291
/// section 2.5.2).
#[must_use]
#[inline]
pub const fn syn_ignored(flags: u8, syns: Syns, network: &Network) -> bool {
    if !has(flags, SYN) {
        return false;
    }
    syn_ignored_at(syns, network)
}

/// `syn_ignored` of a SYN. Out of line: a SYN is rare, and the test on
/// every other segment stays one instruction where it is made.
#[inline(never)]
const fn syn_ignored_at(syns: Syns, network: &Network) -> bool {
    if matches!(syns, Syns::Ignored) {
        return true;
    }
    let (source, destination) = addresses_of(network);
    syn_source_unspecified(network) | source.is_group() | destination.is_group()
}

#[inline]
const fn syn_source_unspecified(network: &Network) -> bool {
    match *network {
        Network::V4 { source, .. } => source >> 24 == 0,
        Network::V6 { source, .. } => source == 0,
    }
}

/// A local connection name, RFC 9293 section 3.9.1.1's.
///
/// "A local connection name will be returned to the user by the TCP
/// implementation": the row that holds the connection and how many OPENs
/// the row had carried out then. A name from an earlier OPEN of the row names no connection
/// (MUST-41: every OPEN makes a new connection record).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    /// The row's place.
    pub row: usize,
    /// The row's OPEN count when it was named.
    pub generation: u64,
}

/// The options and window of a SYN,ACK the host owes with no row: a SYN
/// cookie's (RFC 4987 section 3.6). A reset carries none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynOptions {
    /// The MSS option; 0 for none.
    pub mss: u16,
    /// The Window Scale option's shift.
    pub shift: Option<u8>,
    /// Whether it carries SACK-Permitted.
    pub sack: segment::Permitted,
    /// The window field.
    pub window: u16,
}

impl SynOptions {
    /// None: a reset.
    pub const NONE: Self = Self {
        mss: 0,
        shift: None,
        sack: segment::Permitted::No,
        window: 0,
    };
}

/// Whether the host answers a SYN its listener has no room for with a SYN
/// cookie (Linux `tcp_syncookies` 1: only when the queue overflows).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cookies {
    /// No cookie key was given: such a SYN is dropped.
    Off,
    /// Cookies under `key`, the last sent at `sent_at` (`FAR` for none).
    On {
        /// The cookie key, from its own entropy source.
        key: [u8; 32],
        /// When the last cookie went: a cookie ACK is checked only within
        /// two minutes of it (Linux `tcp_synq_no_recent_overflow`).
        sent_at: u64,
    },
}

/// A reset the host owes for a segment no connection took, or a SYN
/// cookie's SYN,ACK (`syn` not [`SynOptions::NONE`]).
#[derive(Clone, Copy, Debug)]
pub struct Owed {
    /// The ends, as a segment this host sends reads them.
    pub ends: Ends,
    /// The reset's sequence number.
    pub seq: u32,
    /// Its acknowledgment number; zero without the ACK bit.
    pub ack: u32,
    /// Its control bits: RST, or RST and ACK.
    pub flags: u8,
    /// Per-connection Diffserv / TOS octet (RFC 9293 MUST-48).
    pub tos: u8,
    /// Per-connection IP TTL / Hop Limit (RFC 9293 MUST-49).
    pub hop_limit: Option<u8>,
    /// Whether the reset carries an RFC 7323 Timestamps option.
    pub ts_present: bool,
    /// `TSval` carried when `ts_present` is true.
    pub ts_val: u32,
    /// `TSecr` carried when `ts_present` is true.
    pub ts_ecr: u32,
    /// A SYN,ACK's options and window.
    pub syn: SynOptions,
}

impl PartialEq for Owed {
    fn eq(&self, other: &Self) -> bool {
        (self.ends == other.ends)
            & (self.seq == other.seq)
            & (self.ack == other.ack)
            & (self.flags == other.flags)
            & (self.tos == other.tos)
            & conn::opt_u8_eq(self.hop_limit, other.hop_limit)
            & (self.ts_present == other.ts_present)
            & (self.ts_val == other.ts_val)
            & (self.ts_ecr == other.ts_ecr)
            & (self.syn == other.syn)
    }
}

impl Eq for Owed {}

/// The resets a host holds for sending at once by default
/// ([`Config::resets`]).
pub const RESETS: usize = 4;

/// What became of a segment from IP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arrived {
    /// Not taken: the host holds as many resets as it can, and sends one
    /// at the next pull. The segment is lost, as one lost on the wire.
    Untaken,
    /// Not a segment `rfc/tcp` decodes: dropped.
    Dropped,
    /// A SYN IP's facts have TCP ignore (`Syns::Ignored`): dropped before
    /// any row sees it.
    Ignored,
    /// Taken by the row at this index.
    Row(usize),
    /// For no row: answered by the CLOSED rules, or, a SYN for a listener
    /// with no room, with a SYN cookie.
    Closed,
}

/// The segment `prepare` chose: a reset the host owes, or a row's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prepared {
    /// None.
    Nothing,
    /// The first reset owed.
    Reset,
    /// The segment of the row at this index, built in the host's `built`.
    Row(usize),
}

/// Bit in `Tcp::deferred_mask`: at least one row has `COLD_DEFERRED` set.
pub const DEFERRED_ROWS: u8 = 0x01;
/// Bit in `Tcp::deferred_mask`: the head closed-port reset in `owed` was
/// deferred by the layer below at `deferred_at`.
pub const DEFERRED_OWED: u8 = 0x02;

/// The host: its rows, and the resets it owes, in the arenas `M` names.
pub struct Tcp<M: Memory> {
    /// The rows.
    pub rows: M::Rows,
    /// The resets owed, `owed_len` from `owed_start` round, in the owed
    /// arena.
    pub owed: M::Owed,
    /// Where the first owed lies.
    pub owed_start: usize,
    /// How many.
    pub owed_len: usize,
    /// The secret key of the ISN's keyed function `F()` (RFC 6528 section
    /// 3, RFC 9293 section 3.4.1), from the caller's entropy.
    pub key: [u8; 32],
    /// Whether a SYN the listener has no room for gets a SYN cookie.
    pub cookies: Cookies,
    /// The listeners: each port and bound a passive OPEN listens on, kept
    /// while a row it opened is open.
    pub listeners: M::Listeners,
    /// The row a pull looks at first.
    pub turn: usize,
    /// What `prepare` chose.
    pub prepared: Prepared,
    /// The row's segment `prepare` chose, built, kept in place for `emit`
    /// to write.
    pub built: Built,
    /// Fast-path flag: true only when at least one row has a pending upward
    /// report for `pull` (0 extra work on steady-state hot path).
    pub reports_owed: bool,
    /// Fast-path flag: true only when at least one row has pending negative
    /// delivery advice for IP (`ADVISE_DELIVPROB`, RFC 9293 §3.8.3 (b)).
    pub advice_owed: bool,
    /// What the last ICMP error [`Tcp::report`] took reports of a path,
    /// when it was a Fragmentation Needed or Packet Too Big quoting a
    /// sequence number of a connection's in SND.UNA up to SND.MAX: IP may
    /// lower the path MTU (Linux `tcp_v4_err` checks the sequence number
    /// before `tcp_v4_mtu_reduced`). The layer that hands TCP its errors
    /// reads and clears it.
    pub too_big: Option<TooBig>,
    /// Fast-path bitmask: `DEFERRED_ROWS` when at least one row was deferred,
    /// `DEFERRED_OWED` when the head owed reset was deferred at `deferred_at`.
    pub deferred_mask: u8,
    /// Timestamp `now` at which outputs were deferred by the layer below.
    pub deferred_at: u64,
    /// Host-wide monotonic clock (maximum `now` seen across all host entries),
    /// matching `Rfc.clock l now = max (latest l) now`.
    pub clock: u64,
    /// The link MTU of each family, IPv4 then IPv6, as the host last set
    /// it, or zero where it set none. It sets the MSS offered in a SYN and
    /// provides a fallback when a segment is refused without a path MTU.
    pub link_mtu: (u32, u32),
    /// The flow index: for each chain, the first row of the rows whose
    /// connection's ports fall in it (`flow_of`), linked by place through
    /// `Conn::flow_next`; `FLOW_END` for none.
    pub flows: [u32; FLOWS],
    /// What the clause checker's recorder keeps of the host's calls.
    #[cfg(feature = "trace")]
    pub trace: trace::HostTrace,
}

/// How many chains the flow index has (a power of two).
pub const FLOWS: usize = 256;

/// No row: the end of a flow chain, and the chain of a row in none.
pub const FLOW_END: u32 = u32::MAX;

/// The flow chain of a connection with local port `local` and remote port
/// `remote`.
///
/// A multiplicative hash of the two ports, its top eight bits. The
/// addresses are left out; the rows a chain holds are told apart by their
/// whole ends.
#[inline]
#[must_use]
pub const fn flow_of(local: u16, remote: u16) -> usize {
    (((local as u32) << 16 | remote as u32).wrapping_mul(0x9E37_79B1) >> 24) as usize
}

/// The flow chain `row` belongs in: by its ends while synchronizing or
/// synchronized; none (`FLOW_END`) in CLOSED or LISTEN.
#[must_use]
pub const fn flow_chain<B, E>(row: &Conn<B, E>) -> u32 {
    match row.incarnation.state {
        State::Closed | State::Listen => FLOW_END,
        _ => flow_of(
            row.incarnation.ends.local_port,
            row.incarnation.ends.remote_port,
        ) as u32,
    }
}

/// The ends of a segment that arrived over `network` (remote source),
/// with its ports, seen from this host.
#[must_use]
pub const fn ends_of(network: &Network, source_port: u16, destination_port: u16) -> Ends {
    let local = match network {
        Network::V4 {
            source,
            destination,
        } => Network::V4 {
            source: *destination,
            destination: *source,
        },
        Network::V6 {
            source,
            destination,
        } => Network::V6 {
            source: *destination,
            destination: *source,
        },
    };
    Ends {
        network: local,
        local_port: destination_port,
        remote_port: source_port,
    }
}

/// Whether two ends are the same pair of sockets.
#[must_use]
pub const fn same_ends(a: &Ends, b: &Ends) -> bool {
    if (a.local_port != b.local_port) | (a.remote_port != b.remote_port) {
        return false;
    }
    match (a.network, b.network) {
        (
            Network::V4 {
                source: s1,
                destination: d1,
            },
            Network::V4 {
                source: s2,
                destination: d2,
            },
        ) => (s1 == s2) & (d1 == d2),
        (
            Network::V6 {
                source: s1,
                destination: d1,
            },
            Network::V6 {
                source: s2,
                destination: d2,
            },
        ) => (s1 == s2) & (d1 == d2),
        _ => false,
    }
}

/// The ticks of the ISN clock M in a millisecond: RFC 9293 section 3.4.1's
/// clock ticks every 4 microseconds.
const ISS_PER_MS: u32 = 250;

/// The local and remote addresses of `network`, a network as a segment
/// this host sends reads it (local source).
#[must_use]
pub const fn addresses_of(network: &Network) -> (Address, Address) {
    match *network {
        Network::V4 {
            source,
            destination,
        } => (Address::v4(source), Address::v4(destination)),
        Network::V6 {
            source,
            destination,
        } => (Address::v6(source), Address::v6(destination)),
    }
}

/// The ISN of the connection with `ends` sending its first SYN at `now`.
///
/// "ISN = M + F(localip, localport, remoteip, remoteport, secretkey)" (RFC
/// 6528 section 3, RFC 9293 section 3.4.1, MUST-8 and MUST-9), in
/// milliseconds: M is the clock that ticks every 4 microseconds, taken
/// modulo 2^32; `F()` is the keyed pseudorandom function of `key` (core's
/// `isn_hash`).
#[must_use]
#[cold]
#[inline(never)]
pub fn isn(key: &[u8; 32], ends: &Ends, now: u64) -> u32 {
    let (local, remote) = addresses_of(&ends.network);
    let offset = isn_hash(key, &local, ends.local_port, &remote, ends.remote_port);
    offset.wrapping_add((now as u32).wrapping_mul(ISS_PER_MS))
}

/// Per-connection timestamp clock offset (RFC 7323 section 7.1, RECOMMENDED).
///
/// Derived from `key` and the connection 4-tuple via a domain-separated
/// SipHash-2-4 input so it is independent of the ISN offset while preserving
/// RFC 6191 timestamp monotonicity across incarnations of the same 4-tuple.
#[must_use]
#[cold]
#[inline(never)]
pub fn ts_offset(key: &[u8; 32], ends: &Ends) -> u32 {
    let (local, remote) = addresses_of(&ends.network);
    ts_offset_hash(key, &local, ends.local_port, &remote, ends.remote_port)
}

/// The source and destination of a quoted packet, read from its IP
/// header `original` (RFC 792: the "Internet Header" quoted; RFC 4443 2.4
/// (c): the invoking packet); `None` when it is too short.
const fn quoted_ends(original: &[u8]) -> Option<(Address, Address)> {
    if original.is_empty() {
        return None;
    }
    if original[0] >> 4 == 6 {
        if original.len() < 40 {
            return None;
        }
        let mut s = [0u8; 16];
        let mut d = [0u8; 16];
        let mut at = 0;
        while at < 16 {
            s[at] = original[8 + at];
            d[at] = original[24 + at];
            at += 1;
        }
        return Some((Address::V6(s), Address::V6(d)));
    }
    if original.len() < 20 {
        return None;
    }
    Some((
        Address::V4([original[12], original[13], original[14], original[15]]),
        Address::V4([original[16], original[17], original[18], original[19]]),
    ))
}

/// The addresses of an IP header as TCP's pseudo-header reads them; `None`
/// when the two are of different families.
#[must_use]
pub const fn network_of(source: Address, destination: Address) -> Option<Network> {
    match (source, destination) {
        (Address::V4(s), Address::V4(d)) => Some(Network::V4 {
            source: u32::from_be_bytes(s),
            destination: u32::from_be_bytes(d),
        }),
        (Address::V6(s), Address::V6(d)) => Some(Network::V6 {
            source: u128::from_be_bytes(s),
            destination: u128::from_be_bytes(d),
        }),
        _ => None,
    }
}

/// The SEND of a segment over `network` (RFC 1122 3.4; RFC 9293 3.9.2).
///
/// Its addresses and protocol, the default TOS and hop limit, DF set (RFC
/// 7323 section 5.7: "The only way to protect against incorrect IP
/// fragment reassembly is to not allow the segments to be fragmented"),
/// no options; the segment's length (RFC 1122 3.4 SEND's `len`), the
/// segment written in place behind IP's header.
#[must_use]
pub const fn send_of(network: &Network, len: usize) -> ToIp {
    send_of_with(network, len, 0, None)
}

/// The SEND of a segment over `network` with per-connection `tos` (Diffserv /
/// ECN, RFC 9293 MUST-48, RFC 3168) and `hop_limit` (TTL, RFC 9293 MUST-49).
#[must_use]
pub const fn send_of_with(network: &Network, len: usize, tos: u8, hop_limit: Option<u8>) -> ToIp {
    let (source, destination) = addresses_of(network);
    IpSend {
        source,
        destination,
        protocol: PROTOCOL,
        tos,
        hop_limit,
        dont_fragment: true,
        options: (),
        payload: length(len),
        receiver_limit: None,
        initializing: false,
    }
}

/// A reset owed for nothing: the value of an empty place of the owed
/// arena.
/// The segment `owed` is: a reset, or a SYN cookie's SYN,ACK with its
/// options.
const fn owed_outgoing(owed: &Owed) -> Outgoing {
    let mut options = Summary::absent();
    if owed.ts_present {
        options.timestamps = Some(segment::Timestamps {
            value: owed.ts_val,
            echo: owed.ts_ecr,
        });
    }
    if owed.syn.mss != 0 {
        options.mss = Some(owed.syn.mss);
    }
    options.window_scale = owed.syn.shift;
    options.sack_permitted = owed.syn.sack;
    Outgoing {
        source_port: owed.ends.local_port,
        destination_port: owed.ends.remote_port,
        sequence: owed.seq,
        acknowledgment: owed.ack,
        flags: owed.flags,
        window: owed.syn.window,
        urgent: 0,
        options,
    }
}

/// The length of the segment `owed` is.
const fn owed_segment_len(owed: &Owed) -> usize {
    match segment::header_len(&owed.ends.network, &owed_outgoing(owed), 0, 0) {
        Some(len) => len,
        None => segment::FIXED_LEN,
    }
}

/// The host's empty owed place.
pub const NO_RESET: Owed = Owed {
    ends: Ends {
        network: Network::V4 {
            source: 0,
            destination: 0,
        },
        local_port: 0,
        remote_port: 0,
    },
    seq: 0,
    ack: 0,
    flags: 0,
    tos: 0,
    hop_limit: None,
    ts_present: false,
    ts_val: 0,
    ts_ecr: 0,
    syn: SynOptions::NONE,
};

/// TCP's protocol number.
pub const PROTOCOL: u8 = 6;

/// The place after `at` in a ring of `size` places.
const fn after(at: usize, size: usize) -> usize {
    if at + 1 < size { at + 1 } else { 0 }
}

/// Big-endian 32 bits at `at` in `bytes`.
#[inline]
const fn be32(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

impl<M: Memory> Tcp<M> {
    /// A host for `config` on the arenas `arenas`, the key of its ISNs
    /// `key`; `None` when an arena is smaller than `layout(config)` says,
    /// or the owed arena has no place (a host that can hold no reset could
    /// take no segment).
    #[must_use]
    #[cfg_attr(feature = "trace", traced(host::new))]
    pub fn new(config: &Config, arenas: Arenas<M>, key: [u8; 32]) -> Option<Self> {
        Self::with_listeners(config, arenas, key, M::Listeners::default())
    }

    /// Creates a host using an explicit listener arena. Each place holds
    /// one distinct passive bind. The arena is cleared during construction.
    #[must_use]
    pub fn with_listeners(
        config: &Config,
        mut arenas: Arenas<M>,
        key: [u8; 32],
        mut listeners: M::Listeners,
    ) -> Option<Self> {
        if (config.receive_bytes > MAX_HALF) | (config.send_bytes > MAX_HALF) {
            return None;
        }
        let need = layout(config);
        if arenas.rows.count() < need.rows {
            return None;
        }
        let owed = arenas.owed.as_ref().len();
        if (owed < need.owed) | (owed == 0) | (owed > MAX_HALF) {
            return None;
        }
        if !memory::buffers_fit(&arenas.rows, &need) {
            return None;
        }
        memory::reset_rows(&mut arenas.rows);
        listeners.as_mut().fill(NO_LISTENER);
        Some(Self {
            rows: arenas.rows,
            owed: arenas.owed,
            owed_start: 0,
            owed_len: 0,
            key,
            cookies: Cookies::Off,
            listeners,
            turn: 0,
            prepared: Prepared::Nothing,
            built: Built::NONE,
            reports_owed: false,
            advice_owed: false,
            too_big: None,
            deferred_mask: 0,
            deferred_at: FAR,
            clock: 0,
            link_mtu: (0, 0),
            flows: [FLOW_END; FLOWS],
            #[cfg(feature = "trace")]
            trace: trace::HostTrace::new(),
        })
    }

    /// Advances the host's monotonic clock to at least `now`, read by
    /// [`seq::clock_at`], and returns it.
    #[inline]
    pub(crate) const fn step_clock(&mut self, now: u64) -> u64 {
        let now = seq::clock_at(now);
        let clock = self.clock;
        if now > clock {
            self.clock = now;
            now
        } else {
            clock
        }
    }

    /// The row whose connection the segment with `ends` belongs to: a
    /// synchronizing or synchronized row with those ends, or else a row in
    /// LISTEN on the local port.
    #[allow(
        clippy::inline_always,
        reason = "inlining into Tcp::take keeps Ends in registers and avoids stack STLF"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[must_use]
    pub fn find(&self, ends: &Ends) -> Option<usize> {
        let count = self.rows.count();
        let mut listener = count;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                match matches_row(row, ends) {
                    Match::Connection => return Some(at),
                    Match::Listener => {
                        if listener == count {
                            listener = at;
                        }
                    }
                    Match::No => {}
                }
            }
            at += 1;
        }
        if listener < count {
            Some(listener)
        } else {
            None
        }
    }

    /// Like [`find`](Self::find), comparing against the incoming `network`
    /// (peer as source) and ports in place without copying `Network` into
    /// `Ends` on the hot path. The connection is looked for in the flow
    /// chain of the segment's ports first; when none there holds it, every
    /// row is looked at, which also finds the listener (`find_after`).
    #[allow(
        clippy::inline_always,
        reason = "inlining into Tcp::take avoids materializing 56-byte Ends on established segments"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn find_for(
        &mut self,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        let first = self.flows[flow_of(destination_port, source_port)] as usize;
        if let Some(row) = self.rows.row(first)
            && matches!(
                matches_peer(row, network, source_port, destination_port),
                Match::Connection
            )
        {
            return Some(first);
        }
        self.find_after(first, network, source_port, destination_port)
    }

    /// [`find_for`](Self::find_for) past the first row of the segment's
    /// flow chain, `first`: the rest of the chain, then every row.
    #[cold]
    #[inline(never)]
    fn find_after(
        &mut self,
        first: usize,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        let count = self.rows.count();
        let mut found = count;
        let mut at = first;
        while at < count && found == count {
            // A chain runs up by place; anything else ends it (the rows
            // changed under it), and the scan below finds the row.
            let next = if let Some(row) = self.rows.row(at) {
                row.flow_next as usize
            } else {
                count
            };
            at = if next > at { next } else { count };
            if at < count
                && let Some(row) = self.rows.row(at)
                && matches!(
                    matches_peer(row, network, source_port, destination_port),
                    Match::Connection
                )
            {
                found = at;
            }
        }
        if found < count {
            return Some(found);
        }

        // No row of the chain is the connection: every row, the first
        // that is, or else the first in LISTEN that takes the segment. A
        // connection found here was missing from its chain (its ends were
        // written where the host did not see it), so the index is built
        // again.
        let mut listener = count;
        let mut at = 0;
        while at < count && found == count {
            if let Some(row) = self.rows.row(at) {
                match matches_peer(row, network, source_port, destination_port) {
                    Match::Connection => found = at,
                    Match::Listener => {
                        if listener == count {
                            listener = at;
                        }
                    }
                    Match::No => {}
                }
            }
            at += 1;
        }
        if found < count {
            self.refile_all();
            Some(found)
        } else if listener < count {
            Some(listener)
        } else {
            None
        }
    }

    /// Builds the flow index again from the rows: each row that is
    /// synchronizing or synchronized goes in the chain of its ends, in
    /// place order. For when rows changed where the host did not see them
    /// (a socket set's added, removed or reconnected sockets).
    #[cold]
    #[inline(never)]
    pub fn refile_all(&mut self) {
        self.flows = [FLOW_END; FLOWS];
        let mut at = self.rows.count();
        while at > 0 {
            at -= 1;
            if let Some(row) = self.rows.row_mut(at) {
                let chain = if at < FLOW_END as usize {
                    flow_chain(row)
                } else {
                    FLOW_END
                };
                if chain == FLOW_END {
                    row.flow_next = FLOW_END;
                } else {
                    row.flow_next = self.flows[chain as usize];
                    self.flows[chain as usize] = at as u32;
                }
                row.flow_filed = chain;
            }
        }
    }

    /// Puts the row at `at` in the flow chain its ends now belong in
    /// (`flow_chain`), out of the one it was in: after a call that opened
    /// it or gave it new ends.
    #[inline]
    pub fn file(&mut self, at: usize) {
        let (want, have, next) = match self.rows.row(at) {
            Some(row) if at < FLOW_END as usize => (flow_chain(row), row.flow_filed, row.flow_next),
            _ => return,
        };
        if want == have {
            return;
        }
        if have != FLOW_END {
            // The first row of its chain leaves it at once; a later one
            // through the chain.
            if self.flows[have as usize] as usize == at {
                self.flows[have as usize] = next;
            } else {
                self.unlink_later(at, have);
            }
        }
        let first = if want == FLOW_END {
            FLOW_END
        } else {
            self.flows[want as usize]
        };
        if first as usize > at {
            // It goes first: the chain is empty or starts at a later place.
            if let Some(row) = self.rows.row_mut(at) {
                row.flow_next = first;
                row.flow_filed = want;
            }
            if want != FLOW_END {
                self.flows[want as usize] = at as u32;
            }
        } else {
            self.link_later(at, want);
        }
    }

    fn flow_next_at(&self, at: usize) -> Option<u32> {
        match self.rows.row(at) {
            Some(row) => Some(row.flow_next),
            None => None,
        }
    }

    /// Takes the row at `at` out of the flow chain `chain`, where it is not
    /// the first row.
    #[cold]
    #[inline(never)]
    fn unlink_later(&mut self, at: usize, chain: u32) {
        let count = self.rows.count();
        let mut before = self.flows[chain as usize] as usize;
        while before < count {
            let Some(next) = self.flow_next_at(before) else {
                return;
            };
            let next = next as usize;
            if next <= before {
                return;
            }
            if next == at {
                let after = self.flow_next_at(at).unwrap_or(FLOW_END);
                if let Some(row) = self.rows.row_mut(before) {
                    row.flow_next = after;
                }
                return;
            }
            before = next;
        }
    }

    /// Puts the row at `at` in the flow chain `chain`, whose first row
    /// lies at an earlier place, before the first row at a later place.
    #[cold]
    #[inline(never)]
    fn link_later(&mut self, at: usize, chain: u32) {
        let count = self.rows.count();
        let mut before = self.flows[chain as usize] as usize;
        let mut next = FLOW_END;
        while before < count {
            let Some(row) = self.rows.row(before) else {
                break;
            };
            next = row.flow_next;
            if next as usize <= before {
                // A broken chain ends here.
                next = FLOW_END;
                break;
            }
            if next as usize > at {
                break;
            }
            before = next as usize;
        }
        if (next as usize == at) | (before >= at) {
            // Already there, or the chain is broken: the row stays out,
            // and the scan finds it.
            if let Some(row) = self.rows.row_mut(at) {
                row.flow_next = FLOW_END;
                row.flow_filed = FLOW_END;
            }
            return;
        }
        if let Some(row) = self.rows.row_mut(at) {
            row.flow_next = next;
            row.flow_filed = chain;
        }
        if let Some(row) = self.rows.row_mut(before) {
            row.flow_next = at as u32;
        }
    }

    /// Takes the row at `at` out of the flow index: before it leaves the
    /// rows.
    #[cold]
    #[inline(never)]
    pub fn unfile(&mut self, at: usize) {
        let (have, next) = match self.rows.row(at) {
            Some(row) => (row.flow_filed, row.flow_next),
            None => return,
        };
        if have != FLOW_END {
            if self.flows[have as usize] as usize == at {
                self.flows[have as usize] = next;
            } else {
                self.unlink_later(at, have);
            }
        }
        if let Some(row) = self.rows.row_mut(at) {
            row.flow_next = FLOW_END;
            row.flow_filed = FLOW_END;
        }
    }

    /// The first row in LISTEN that takes a segment from `network` to
    /// `destination_port` from `source_port`, whatever connection holds the
    /// pair: where a SYN that may reopen TIME-WAIT is handed.
    fn listener_for(
        &self,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at)
                && matches!(
                    matches_peer(row, network, source_port, destination_port),
                    Match::Listener
                )
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// The row holding the connection with `ends`, synchronizing or
    /// synchronized; a listener does not count.
    #[must_use]
    pub fn connection(&self, ends: &Ends) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at)
                && matches!(matches_row(row, ends), Match::Connection)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// An ICMP error `e` about a segment this host sent, read in the packet
    /// it came in: for the connection that sent it (RFC 1122
    /// section 4.2.3.9: "TCP MUST act on an ICMP error message passed up
    /// from the IP layer, directing it to the connection that created the
    /// error"), found by the quoted header's addresses and the quoted
    /// segment's ports. The quote must hold the ports and the sequence
    /// number (RFC 792 quotes eight octets).
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::report))]
    pub fn report(&mut self, e: Errored<&[u8]>) {
        self.too_big = None;
        if e.protocol != 6 || e.bytes().len() < 2 {
            return;
        }
        let quoted = e.quoted();
        if quoted.len() < 8 {
            return;
        }
        let orig = e.original_header();
        let Some((source, destination)) = quoted_ends(orig) else {
            return;
        };
        let Some(network) = network_of(source, destination) else {
            return;
        };
        let v6 = e.ipv6();
        if v6 != matches!(network, Network::V6 { .. }) {
            return;
        }
        let (quoted_total_len, quoted_ihl_bytes) = if !v6 && orig.len() >= 4 {
            (
                (u16::from(orig[2]) << 8) | u16::from(orig[3]),
                u16::from(orig[0] & 0x0f) * 4,
            )
        } else {
            (0, 0)
        };
        let ends = Ends {
            network,
            local_port: (u16::from(quoted[0]) << 8) | u16::from(quoted[1]),
            remote_port: (u16::from(quoted[2]) << 8) | u16::from(quoted[3]),
        };
        let quoted_seq = (u32::from(quoted[4]) << 24)
            | (u32::from(quoted[5]) << 16)
            | (u32::from(quoted[6]) << 8)
            | u32::from(quoted[7]);
        let Some(at) = self.connection(&ends) else {
            return;
        };
        let message = e.message();
        let Some(row) = self.rows.row_mut(at) else {
            return;
        };
        if message.too_big(v6) & row.sent_unacknowledged(quoted_seq) {
            self.too_big = e.too_big();
        }
        let effect =
            row.icmp_error_with_quote(message, v6, quoted_seq, quoted_total_len, quoted_ihl_bytes);
        let returned_to_listen = matches!(effect, Effect::Abort) && row.hard_icmp_close();
        let reported = row.reports.pending;
        if returned_to_listen {
            let _ = self.settle_listen(at);
        }
        if reported {
            self.reports_owed = true;
        }
    }

    /// Queues a reset for `ends` with per-connection `tos`, `hop_limit`, and
    /// optional RFC 7323 Timestamps option, unless the queue is full.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn owe_with_ts(
        &mut self,
        ends: Ends,
        reply: Reply,
        tos: u8,
        hop_limit: Option<u8>,
        ts_present: bool,
        ts_val: u32,
        ts_ecr: u32,
    ) {
        let places = self.owed.as_mut();
        let size = places.len();
        if self.owed_len >= size {
            return;
        }
        let owed = match reply {
            Reply::None => return,
            Reply::Reset(seq) => Owed {
                ends,
                seq,
                ack: 0,
                flags: RST,
                tos,
                hop_limit,
                ts_present,
                ts_val,
                ts_ecr,
                syn: SynOptions::NONE,
            },
            Reply::ResetAck(ack) => Owed {
                ends,
                seq: 0,
                ack,
                flags: RST | ACK,
                tos,
                hop_limit,
                ts_present,
                ts_val,
                ts_ecr,
                syn: SynOptions::NONE,
            },
        };
        let mut at = self.owed_start + self.owed_len;
        if at >= size {
            at -= size;
        }
        places[at] = owed;
        self.owed_len += 1;
    }

    /// A segment's octets `bytes` from IP, over `network` (the peer's
    /// address the source), at `now`, a SYN among them taken or ignored as
    /// `syns` says. While the host holds as many resets as it can it takes
    /// no segment: one taken might owe another reset, which would be lost.
    ///
    /// Established, in-order ACK/data segments with standard 20-byte or
    /// 32-byte Timestamps headers take the speculative fused path: header
    /// fields are validated in registers using the connection's precomputed
    /// `tx_base_sum`, payload octets are copied directly into the receive
    /// ring's free tail while folding into the checksum (committed only if
    /// the checksum verifies to zero), and pure ACKs verify in registers
    /// without invoking `segment::decode`. Every other segment takes
    /// `take_general` with identical RFC 9293/7323/5961 semantics.
    #[allow(
        clippy::too_many_lines,
        reason = "speculative fused RX fast path keeps header words in registers without spilling Seg or Decoded"
    )]
    #[cfg_attr(feature = "trace", traced(host::take))]
    pub fn take(&mut self, network: &Network, bytes: &[u8], syns: Syns, now: u64) -> Arrived {
        let now = self.step_clock(now);
        if bytes.len() >= 20 {
            let w0 = be32(bytes, 0);
            let source_port = (w0 >> 16) as u16;
            let destination_port = (w0 & 0xffff) as u16;
            let seq_wire = be32(bytes, 4);
            let ack_wire = be32(bytes, 8);
            let w3 = be32(bytes, 12);
            let data_offset = (w3 >> 28) as usize;
            let flags = ((w3 >> 16) & 0xff) as u8;
            let window = (w3 & 0xffff) as u16;
            let w4 = be32(bytes, 16);
            let header_len = data_offset * 4;
            if ((data_offset == 5) | (data_offset == 8))
                & (header_len <= bytes.len())
                & ((flags & (SYN | RST | FIN | URG | ECE | CWR | ACK)) == ACK)
                && let Some(at) = self.find_for(network, source_port, destination_port)
                && let Some(row) = self.rows.row_mut(at)
                && (bytes.len() <= row.incarnation.tx_max_len)
                    & matches!(row.incarnation.state, State::Established)
                    & (seq_wire == wire(row.incarnation.recv.next))
                    & (row.early.len == 0)
                    & matches!(row.incarnation.send.fin, Fin::None)
                    & matches!(row.incarnation.idle, Idle::Off)
                    & (row.incarnation.send.window > 0)
                    & (window > 0)
                    & !reached(row.incarnation.timers.wake, now)
            {
                let (opt_ok, opt_sum, stamps) = if data_offset == 8 {
                    let o0 = be32(bytes, 20);
                    let o1 = be32(bytes, 24);
                    let o2 = be32(bytes, 28);
                    let sum = u64::from(o0) + u64::from(o1) + u64::from(o2);
                    let (ok_ts, ts) = if o0 == 0x0101_080a {
                        (true, Some((o1, o2)))
                    } else if ((o0 >> 16) == 0x080a) & ((o2 as u16) == 0) {
                        (
                            true,
                            Some(((o0 << 16) | (o1 >> 16), (o1 << 16) | (o2 >> 16))),
                        )
                    } else {
                        (false, None)
                    };
                    let opt_ok =
                        matches!((ok_ts, row.paws_rejects_fields(flags, ts)), (true, false));
                    (opt_ok, sum, ts)
                } else {
                    (true, 0, None)
                };
                if opt_ok {
                    let hdr_total = row.incarnation.tx_base_sum
                        + (bytes.len() as u64)
                        + u64::from(seq_wire)
                        + u64::from(ack_wire)
                        + u64::from(w3)
                        + u64::from(w4)
                        + opt_sum;
                    let text = bytes.len() - header_len;
                    if text > 0 {
                        let text64 = text as u64;
                        if (ack_wire == wire(row.incarnation.send.una))
                            & (row.incarnation.send.una <= row.incarnation.send.max)
                            & (text64 <= row.receive_window())
                            & (text64 <= row.room())
                            & ((row.incarnation.recv.next >> 61) == 0)
                        {
                            let mut sum = Internet::of_total(hdr_total);
                            row.recv_buffer
                                .copy_into_free(&mut sum, &bytes[header_len..]);
                            if sum.value() != 0 {
                                return Arrived::Dropped;
                            }
                            if now > row.now {
                                row.now = now;
                            }
                            row.recovery_exit = None;
                            row.incarnation.has_rx_ack_window = true;
                            row.incarnation.last_rx_ack_window = window;
                            let offered = u64::from(window) << row.incarnation.agreed.send_shift;
                            if offered > row.incarnation.send.max_window {
                                row.incarnation.send.max_window = offered;
                            }
                            row.update_window_scaled(
                                row.incarnation.recv.next,
                                row.incarnation.send.una,
                                offered,
                            );
                            if matches!(row.incarnation.agreed.stamps, Stamps::On)
                                && let Some((value, _)) = stamps
                                && row.incarnation.recv.next <= row.incarnation.last_ack_sent
                                && (seq::le32(row.incarnation.ts_recent, value)
                                    || sub0(row.now, row.incarnation.recv_cold.ts_recent_at)
                                        > arrive::TS_IDLE_LIMIT_MS)
                            {
                                row.incarnation.ts_recent = value;
                                row.incarnation.recv_cold.ts_recent_at = row.now;
                            }
                            row.recv_buffer.len += text;
                            row.incarnation.recv.next += text64;
                            row.changed = true;
                            row.text_taken();
                            if row.incarnation.ack_owed
                                || ((row.unsent() > 0)
                                    | !matches!(row.incarnation.resend, congestion::Resend::No)
                                    | matches!(row.incarnation.keep_alive_owed, KeepAlive::Owed)
                                    | (row.incarnation.send.next == row.incarnation.send.iss))
                            {
                                row.owes = true;
                            }
                            return Arrived::Row(at);
                        }
                    } else {
                        let ack = lift_seq(row.incarnation.send.una, ack_wire);
                        if (row.incarnation.send.una < ack) & (ack <= row.incarnation.send.max) {
                            if Internet::of_total(hdr_total).value() != 0 {
                                return Arrived::Dropped;
                            }
                            if now > row.now {
                                row.now = now;
                            }
                            row.incarnation.has_rx_ack_window = true;
                            row.incarnation.last_rx_ack_window = window;
                            let offered = u64::from(window) << row.incarnation.agreed.send_shift;
                            if offered > row.incarnation.send.max_window {
                                row.incarnation.send.max_window = offered;
                            }
                            let una = row.incarnation.send.una;
                            row.advance_una(ack, stamps);
                            row.take_window(row.incarnation.recv.next, una, ack, offered);
                            if matches!(row.incarnation.agreed.stamps, Stamps::On)
                                && let Some((value, _)) = stamps
                                && row.incarnation.recv.next <= row.incarnation.last_ack_sent
                                && (seq::le32(row.incarnation.ts_recent, value)
                                    || sub0(row.now, row.incarnation.recv_cold.ts_recent_at)
                                        > arrive::TS_IDLE_LIMIT_MS)
                            {
                                row.incarnation.ts_recent = value;
                                row.incarnation.recv_cold.ts_recent_at = row.now;
                            }
                            if row.incarnation.ack_owed
                                | (row.unsent() > 0)
                                | !matches!(row.incarnation.resend, congestion::Resend::No)
                                | matches!(row.incarnation.keep_alive_owed, KeepAlive::Owed)
                                | (row.incarnation.send.next == row.incarnation.send.iss)
                            {
                                row.owes = true;
                            }
                            return Arrived::Row(at);
                        }
                    }
                }
            }
        }
        self.take_general(network, bytes, syns, false, now)
    }

    /// As [`Tcp::take`], carrying IP's ECN Congestion Experienced (`ce`) bit
    /// (RFC 3168 section 6.1).
    #[cfg_attr(feature = "trace", traced(host::take_with_ce))]
    pub fn take_with_ce(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        ce: bool,
        now: u64,
    ) -> Arrived {
        if !ce {
            return self.take(network, bytes, syns, now);
        }
        self.take_general(network, bytes, syns, true, now)
    }

    /// General RFC 9293 segment reception path for handshake, control,
    /// out-of-order, non-standard option, and unmatched segments.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_lines)]
    fn take_general(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        ce: bool,
        now: u64,
    ) -> Arrived {
        let now = self.step_clock(now);
        // Borrowed where `decode_received` left it: the summary of the
        // options is not moved again.
        let received = segment::decode_received(network, bytes);
        let Ok(decoded) = &received else {
            return Arrived::Dropped;
        };
        let seg = seg_of(decoded, bytes.len());
        if syn_ignored(seg.flags, syns, network) {
            return Arrived::Ignored;
        }
        let (seg_ts_present, seg_ts_ecr) = match seg.stamps {
            Some((v, _)) => (true, v),
            None => (false, 0),
        };
        let source_port = decoded.fields.source_port;
        let destination_port = decoded.fields.destination_port;
        let found = match self.find_admitted(network, source_port, destination_port) {
            Some(at) => Some(at),
            // A cookie ACK for a listener with no row in LISTEN.
            None => match self.cookie_room(network, &seg, source_port, destination_port, now) {
                Some(cookie::Room::Row(at)) => Some(at),
                Some(cookie::Room::Wait) => return Arrived::Dropped,
                None => None,
            },
        };
        let Some(at) = found else {
            if self.owed_len == self.owed.as_ref().len() {
                return Arrived::Untaken;
            }
            if let Some(arrived) = self.overflow(
                network,
                &seg,
                &decoded.options,
                source_port,
                destination_port,
                now,
            ) {
                return arrived;
            }
            let ends = ends_of(network, source_port, destination_port);
            self.owe_with_ts(
                ends,
                arrive::reset_for(seg),
                0,
                None,
                seg_ts_present,
                0,
                seg_ts_ecr,
            );
            return Arrived::Closed;
        };
        let at = if self.tick_row_for_take(at, now) {
            let Some(at2) = self.find_for(network, source_port, destination_port) else {
                // An arriving RST is never answered (RFC 9293 3.10.7.1), so
                // it needs no reset slot.
                if (self.owed_len == self.owed.as_ref().len()) & !has(seg.flags, RST) {
                    return Arrived::Untaken;
                }
                let ends = ends_of(network, source_port, destination_port);
                self.owe_with_ts(
                    ends,
                    arrive::reset_for(seg),
                    0,
                    None,
                    seg_ts_present,
                    0,
                    seg_ts_ecr,
                );
                return Arrived::Closed;
            };
            at2
        } else {
            at
        };
        // A SYN that may reopen a TIME-WAIT row (RFC 9293 3.6.1 MAY-2, RFC
        // 6191) goes to a record in LISTEN on the port, as a new connection:
        // the TIME-WAIT record ends, and the row the user closed never
        // reopens. With no listener the TIME-WAIT row answers it.
        // RFC 6191 reads "TCP Timestamps would be enabled for the new
        // incarnation" from the listener's offer, or with none from the
        // row's own. A listener that would answer the SYN with a reset (no
        // room for text, section 3.7.1) does not take it.
        let (tw_offers, handed) = self.time_wait_handoff(
            at,
            network,
            source_port,
            destination_port,
            &seg,
            decoded.options.mss,
        );
        let tw = at;
        let at = match handed {
            Some(listener) => listener,
            None => at,
        };
        // An ACK to a listener may complete a SYN cookie's handshake: the
        // row then takes it in SYN-RECEIVED.
        if ((seg.flags & (SYN | ACK | RST)) == ACK)
            && let Some(row) = self.rows.row(at)
            && matches!(row.incarnation.state, State::Listen)
        {
            let _ = self.cookie_open(at, network, &seg, source_port, destination_port, now);
        }
        if self.owed_len == self.owed.as_ref().len()
            && (self.row_would_owe_reset(at, &seg)
                || self.listen_syn_would_owe_reset(at, &seg, decoded.options.mss, network))
        {
            return Arrived::Untaken;
        }
        let prev_max = match (handed, self.rows.row_mut(tw)) {
            (Some(_), Some(row)) => {
                let prev_max = row.incarnation.send.max;
                row.end_time_wait();
                self.reports_owed = true;
                Some(prev_max)
            }
            _ => None,
        };
        let mtu = self.link_mtu_for(network);
        let (reply, reported, rst_tos, rst_hop, rst_ts_val, relisten, opened) =
            match self.rows.row_mut(at) {
                Some(row) => {
                    let was_syn_recv = matches!(row.incarnation.state, State::SynReceived);
                    let was_listen = matches!(row.incarnation.state, State::Listen);
                    let r = arrive_row_with(
                        row,
                        &self.key,
                        decoded,
                        seg,
                        bytes,
                        network,
                        source_port,
                        destination_port,
                        ce,
                        tw_offers,
                        now,
                        mtu,
                    );
                    if let Some(prev_max) = prev_max
                        && matches!(row.incarnation.state, State::SynReceived)
                    {
                        row.reopen.from_tw = true;
                        row.reopen.prev_max = prev_max;
                        row.refresh_cold_mask();
                    }
                    let st = row.incarnation.state;
                    // A connection using Timestamps puts its clock in the reset.
                    let (tos, hop, ts_val) = if matches!(st, State::Closed | State::Listen) {
                        (0, None, 0)
                    } else {
                        (
                            row.tx_tos(0, 0, RST),
                            row.settings.hop_limit,
                            row.reset_tsval(),
                        )
                    };
                    (
                        r,
                        row.reports.pending,
                        tos,
                        hop,
                        ts_val,
                        was_syn_recv & matches!(st, State::Listen),
                        was_listen & !matches!(st, State::Closed | State::Listen),
                    )
                }
                None => (Reply::None, false, 0, None, 0, false, false),
            };
        if relisten {
            let _ = self.settle_listen(at);
        }
        // A listener that took a SYN holds its connection now.
        if opened {
            self.file(at);
        }
        if reported {
            self.reports_owed = true;
        }
        if !matches!(reply, Reply::None) {
            let ends = ends_of(network, source_port, destination_port);
            self.owe_with_ts(
                ends,
                reply,
                rst_tos,
                rst_hop,
                seg_ts_present,
                rst_ts_val,
                seg_ts_ecr,
            );
        }
        Arrived::Row(at)
    }

    /// Advances row `at`'s clock and ticks any due timers before general segment
    /// arrival, returning whether the row is now `State::Closed` (so an arriving
    /// segment can re-dispatch to any `Listen` slot on the port).
    #[cold]
    #[inline(never)]
    fn tick_row_for_take(&mut self, at: usize, now: u64) -> bool {
        let (expired_closed, expired_listen, expired_reported, expired_advised) =
            match self.rows.row_mut(at) {
                Some(row) => {
                    let was_syn_recv = matches!(row.incarnation.state, State::SynReceived);
                    if now > row.now {
                        row.now = now;
                    }
                    if reached(row.incarnation.timers.wake, now)
                        || ((now == FAR) & row.incarnation.tw_at_far)
                    {
                        row.tick(now);
                    }
                    (
                        matches!(row.incarnation.state, State::Closed),
                        was_syn_recv & matches!(row.incarnation.state, State::Listen),
                        row.reports.pending,
                        row.incarnation.retrans.negative_advice_owed,
                    )
                }
                None => (false, false, false, false),
            };
        let closed = if expired_listen {
            self.settle_listen(at)
        } else {
            expired_closed
        };
        if expired_reported {
            self.reports_owed = true;
        }
        if expired_advised {
            self.advice_owed = true;
        }
        closed
    }

    /// Whether processing `seg` on row `at` at `now` could push a reset onto
    /// `self.owed`.
    ///
    /// Covers RFC 9293 §3.10.7.2 LISTEN+ACK, §3.10.7.3 SYN-SENT bad ACK,
    /// §3.10.7.4 SYN-RECEIVED bad ACK, CLOSED non-RST, or an expired timer
    /// that closes the row before processing. Checked only when `self.owed`
    /// is full so no owed reset is silently dropped while open connections
    /// continue taking segments.
    #[cold]
    #[inline(never)]
    fn row_would_owe_reset(&self, at: usize, seg: &Seg) -> bool {
        let Some(row) = self.rows.row(at) else {
            return false;
        };
        if has(seg.flags, RST) {
            return false;
        }
        match row.incarnation.state {
            State::Closed => true,
            State::Listen => has(seg.flags, ACK),
            State::SynSent => {
                has(seg.flags, ACK) && {
                    let ack = lift_seq(row.incarnation.send.una, seg.ack);
                    (ack <= row.incarnation.send.iss) | (ack > row.incarnation.send.max)
                }
            }
            State::SynReceived => {
                has(seg.flags, ACK) && {
                    let ack = lift_seq(row.incarnation.send.una, seg.ack);
                    let low = sub0(row.incarnation.send.una, row.incarnation.send.max_window);
                    (low <= ack) & (ack <= row.incarnation.send.una)
                }
            }
            _ => false,
        }
    }

    fn row_timestamp_offer(&self, at: usize) -> Option<bool> {
        match self.rows.row(at) {
            Some(row) => Some(row.settings.offer_timestamps),
            None => None,
        }
    }

    fn row_in_time_wait(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => matches!(row.incarnation.state, State::TimeWait),
            None => false,
        }
    }

    fn row_may_hand_off(&self, at: usize, seg: &Seg, offers: bool) -> bool {
        match self.rows.row(at) {
            Some(row) => row.may_hand_off_time_wait(seg, offers),
            None => false,
        }
    }

    fn time_wait_handoff(
        &self,
        at: usize,
        network: &Network,
        source_port: u16,
        destination_port: u16,
        seg: &Seg,
        mss: Option<u16>,
    ) -> (bool, Option<usize>) {
        let current_offer = self.row_timestamp_offer(at).unwrap_or(false);
        if !has(seg.flags, SYN) || !self.row_in_time_wait(at) {
            return (current_offer, None);
        }
        let Some(listener) = self.listener_for(network, source_port, destination_port) else {
            return (current_offer, None);
        };
        let Some(offers) = self.row_timestamp_offer(listener) else {
            return (current_offer, None);
        };
        let takes = self.row_may_hand_off(at, seg, offers);
        let reset = self.listen_syn_would_owe_reset(listener, seg, mss, network);
        (
            offers,
            if takes && !reset {
                Some(listener)
            } else {
                None
            },
        )
    }

    /// Whether a SYN leaves room for no text and must be reset.
    #[cold]
    #[inline(never)]
    fn listen_syn_would_owe_reset(
        &self,
        at: usize,
        seg: &Seg,
        mss: Option<u16>,
        network: &Network,
    ) -> bool {
        if !has(seg.flags, SYN) || has(seg.flags, RST) {
            return false;
        }
        let Some(row) = self.rows.row(at) else {
            return false;
        };
        if matches!(row.incarnation.state, State::SynSent) {
            return row.send_mss_for(mss, seg.stamps.is_some()) == 0;
        }
        if has(seg.flags, FIN) || !matches!(row.incarnation.state, State::Listen) {
            return false;
        }
        let overhead = if row.syn_timestamp_offer() && seg.stamps.is_some() {
            arrive::TIMESTAMPS_LEN
        } else {
            0
        };
        let room = conn::device_mss(network, self.link_mtu_for(network));
        let peer = match mss {
            Some(m) => u64::from(m),
            None => room,
        };
        (if peer < room { peer } else { room }) <= overhead
    }

    /// The next segment owed at `now`, chosen and kept for `emit`: a reset
    /// the host owes, else a row's, each row in turn. Its length and
    /// addresses.
    #[allow(
        clippy::inline_always,
        reason = "the walk over clear rows is a few instructions, made in every pull"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[cfg_attr(feature = "trace", traced(host::choose))]
    pub fn choose(&mut self, now: u64) -> Option<(usize, Network)> {
        let Some(len) = self.choose_len(now) else {
            return None;
        };
        match self.prepared {
            Prepared::Reset => Some((len, self.owed.as_ref()[self.owed_start].ends.network)),
            Prepared::Row(at) => match self.rows.row(at) {
                Some(row) => Some((len, row.incarnation.ends.network)),
                None => None,
            },
            Prepared::Nothing => None,
        }
    }

    /// Chooses the next segment owed at `now`, recording it in `self.prepared`,
    /// and returns only its wire length so callers can read its `Network` in
    /// place without copying the 48-byte enum through the stack.
    #[allow(
        clippy::inline_always,
        reason = "the walk over clear rows is a few instructions, made in every pull"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn choose_len(&mut self, now: u64) -> Option<usize> {
        let now = seq::clock_at(now);
        if (self.owed_len > 0) | (self.deferred_mask != 0) {
            let eff = self.step_clock(now);
            if self.deferred_mask != 0 {
                self.maybe_clear_deferred(eff);
            }
            if self.owed_len > 0 {
                if (self.deferred_mask & DEFERRED_OWED) != 0
                    && let Some((at, len)) = self.choose_rows_cold(eff)
                {
                    self.prepared = Prepared::Row(at);
                    return Some(len);
                }
                self.prepared = Prepared::Reset;
                return Some(owed_segment_len(&self.owed.as_ref()[self.owed_start]));
            }
        }
        let count = self.rows.count();
        if count > 0 {
            let start = if self.turn < count { self.turn } else { 0 };
            let mut at = start;
            loop {
                if let Some(len) = self.offer(at, now) {
                    return Some(len);
                }
                at += 1;
                if at == count {
                    at = 0;
                }
                if at == start {
                    break;
                }
            }
        }
        self.prepared = Prepared::Nothing;
        None
    }

    /// Cold row walk used when the head closed-port reset is deferred at `now`,
    /// so ready open rows send before falling back to the deferred reset.
    /// Returns `Some((row, len))` when a row segment was built, or `None` when
    /// a reset (either an abort reset moved onto `owed` or the deferred head
    /// reset) should be prepared.
    #[cold]
    #[inline(never)]
    fn choose_rows_cold(&mut self, now: u64) -> Option<(usize, usize)> {
        let count = self.rows.count();
        let mut at = if self.turn < count { self.turn } else { 0 };
        let mut seen = 0;
        while seen < count {
            if let Some(len) = self.offer(at, now) {
                return match self.prepared {
                    Prepared::Row(row) => Some((row, len)),
                    Prepared::Reset | Prepared::Nothing => None,
                };
            }
            seen += 1;
            at += 1;
            if at == count {
                at = 0;
            }
        }
        None
    }

    /// Clears deferred rows and resets if time has moved past `deferred_at`.
    #[cold]
    #[inline(never)]
    fn maybe_clear_deferred(&mut self, now: u64) {
        if self.deferred_at != now {
            self.clear_deferred();
        }
    }

    /// The segment the row at `at` owes at `now`, if any, chosen and kept
    /// for `emit`: its length. A row found to owe none is marked so, and
    /// passed over until something makes it owe one.
    #[allow(
        clippy::inline_always,
        reason = "the walk over clear rows is a few instructions, made in every pull"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn offer(&mut self, at: usize, now: u64) -> Option<usize> {
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        // An exact TIME-WAIT deadline at FAR still expires.
        if (row.incarnation.timers.wake < FAR)
            | (row.incarnation.tw_at_far & (row.incarnation.state == State::TimeWait))
        {
            let eff = if now < self.clock { self.clock } else { now };
            if row.incarnation.timers.wake <= eff {
                return self.offer_after_tick(at, now, eff);
            }
        }
        if !row.owes {
            return None;
        }
        if !matches!(row.reset, Reset::None) {
            return self.offer_reset(at, now);
        }
        let clock = self.clock;
        let eff = if now > clock {
            self.clock = now;
            now
        } else {
            clock
        };
        let mut planned = plan_row(row, &self.key, &mut self.built, eff);
        if planned == PLAN_AGAIN {
            planned = plan_row(row, &self.key, &mut self.built, eff);
        }
        if planned != 1 {
            return None;
        }
        self.prepared = Prepared::Row(at);
        Some(self.built.length())
    }

    /// Cold path of [`offer`](Self::offer) when `row.incarnation.timers.wake <= eff`: ticks
    /// the row, updates host flags, settles any `SynReceived -> Listen`
    /// collision ([`settle_listen`](Self::settle_listen)), then plans output.
    #[cold]
    #[inline(never)]
    fn offer_after_tick(&mut self, at: usize, now: u64, eff: u64) -> Option<usize> {
        let (reported, advised, relisten) = match self.rows.row_mut(at) {
            Some(row) => tick_if_not_deferred(row, eff),
            None => return None,
        };
        self.clock = eff;
        if reported {
            self.reports_owed = true;
        }
        if advised {
            self.advice_owed = true;
        }
        if relisten {
            let _ = self.settle_listen(at);
        }
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        if !row.owes {
            return None;
        }
        if !matches!(row.reset, Reset::None) {
            return self.offer_reset(at, now);
        }
        let clock = self.clock;
        let eff = if now > clock {
            self.clock = now;
            now
        } else {
            clock
        };
        let mut planned = plan_row(row, &self.key, &mut self.built, eff);
        if planned == PLAN_AGAIN {
            planned = plan_row(row, &self.key, &mut self.built, eff);
        }
        if planned != 1 {
            return None;
        }
        self.prepared = Prepared::Row(at);
        Some(self.built.length())
    }

    /// Whether any row other than `at` is currently in `State::Listen` on an
    /// overlapping bound of `port`.
    #[cold]
    #[inline(never)]
    fn has_listen_conflict(&self, at: usize, port: u16, bound: Bound) -> bool {
        let count = self.rows.count();
        let mut j = 0;
        while j < count {
            if j != at
                && let Some(other) = self.rows.row(j)
                && row_listen_conflicts(other, port, bound)
            {
                return true;
            }
            j += 1;
        }
        false
    }

    /// A row a passive SYN-RECEIVED just returned to LISTEN (RFC 9293
    /// section 3.10.7.4) closes instead when another row listens on an
    /// overlapping bound of its port: MUST-42 let the user open that
    /// listener while this row was in SYN-RECEIVED, and at most one row
    /// listens on a port and address. CLOSED with no report: the
    /// connection was never established and no user call is owed. Called
    /// only for a row in LISTEN; a row that was in LISTEN before the step
    /// has no such neighbour.
    /// Returns `true` if the row was closed due to a conflicting listener.
    #[cold]
    #[inline(never)]
    fn settle_listen(&mut self, at: usize) -> bool {
        let (port, bound) = match self.rows.row(at) {
            Some(row) => (row.incarnation.ends.local_port, row.bound),
            None => return false,
        };
        if self.has_listen_conflict(at, port, bound)
            && let Some(row) = self.rows.row_mut(at)
        {
            row.close_row();
            return true;
        }
        false
    }

    /// The reset an ABORT left owed on the row at `at`, moved to the host's
    /// owed segments and chosen. Out of line: an abort is rare, and the walk
    /// over rows stays a few instructions where it is made.
    #[cold]
    #[inline(never)]
    fn offer_reset(&mut self, at: usize, now: u64) -> Option<usize> {
        if self.owed_len >= self.owed.as_ref().len() {
            return None;
        }
        let _ = self.step_clock(now);
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        let Reset::Owed {
            ends,
            seq,
            tos,
            hop_limit,
            ts_present,
            ts_val,
            ts_ecr,
        } = row.reset
        else {
            return None;
        };
        row.reset = Reset::None;
        if matches!(row.incarnation.state, State::Closed) {
            row.owes = false;
        }
        self.owe_with_ts(
            ends,
            Reply::Reset(seq),
            tos,
            hop_limit,
            ts_present,
            ts_val,
            ts_ecr,
        );
        self.prepared = Prepared::Reset;
        Some(owed_segment_len(&self.owed.as_ref()[self.owed_start]))
    }

    /// Chooses the next segment and writes it into the start of `out`.
    /// Its length and addresses, or `None` when nothing is owed or `out` is
    /// too short.
    #[cfg_attr(feature = "trace", traced(host::pull, out))]
    pub fn pull(&mut self, out: &mut [u8], now: u64) -> Option<(usize, Network)> {
        let Some((len, network)) = self.choose(now) else {
            return None;
        };
        if out.len() < len {
            self.prepared = Prepared::Nothing;
            return None;
        }
        self.write_chosen(now, &mut out[..len]);
        Some((len, network))
    }

    /// Writes the segment `choose` chose into `out`, as long as it said,
    /// and records that it went.
    #[cfg_attr(feature = "trace", traced(host::write_chosen, out))]
    pub fn write_chosen(&mut self, now: u64, out: &mut [u8]) {
        let now = self.step_clock(now);
        match self.prepared {
            Prepared::Reset => self.write_reset(out),
            Prepared::Row(row) => {
                if let Some(conn) = self.rows.row_mut(row)
                    && conn.write(&self.built, out)
                {
                    if now > conn.now {
                        conn.now = now;
                    }
                    conn.sent(&self.built, now);
                }
                // The row after it is looked at first next: a row that
                // always has a segment holds up no other row's.
                let next = row + 1;
                self.turn = if next < self.rows.count() { next } else { 0 };
            }
            Prepared::Nothing => {}
        }
        self.prepared = Prepared::Nothing;
    }

    /// The segment `choose` chose can never go: IP answered its SEND with
    /// an error (RFC 1122 3.4). It is recorded as sent, as one lost on the
    /// way: a reset is not owed again (RFC 9293 3.10.7.1 answers the next
    /// segment), and a row's segment goes again on its retransmission
    /// timer, which gives up as the connection's timeouts say (RFC 9293
    /// 3.8.3, R2).
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::unsent_chosen))]
    pub fn unsent_chosen(&mut self, now: u64) {
        let now = self.step_clock(now);
        match self.prepared {
            Prepared::Reset => {
                let _ = self.take_owed();
            }
            Prepared::Row(row) => {
                let plan = self.built.plan;
                if let Some(conn) = self.rows.row_mut(row) {
                    if now > conn.now {
                        conn.now = now;
                    }
                    // A refused segment counts as sent and lost on the wire, as the
                    // endpoint record logs it, so a timer retransmission keeps its
                    // resend mark (RFC 5681 section 3.1, equation 4).
                    conn.sent(&self.built, now);
                    conn.refused_after_sent(&plan);
                }
                let next = row + 1;
                self.turn = if next < self.rows.count() { next } else { 0 };
            }
            Prepared::Nothing => {}
        }
        self.prepared = Prepared::Nothing;
    }

    const fn link_mtu_for(&self, network: &Network) -> u32 {
        match network {
            Network::V4 { .. } => self.link_mtu.0,
            Network::V6 { .. } => self.link_mtu.1,
        }
    }

    /// IP refused the segment `choose` chose. `MMS_S` follows the link MTU
    /// (RFC 9293 section 3.7.1: `Eff.snd.MSS = min(SendMSS + 20, MMS_S) -
    /// TCPhdrsize - IPoptionsize`), so the row's send MSS is recomputed from
    /// its family's `link_mtu`, as [`Tcp::too_large_chosen`] recomputes it
    /// from the path's MTU.
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::refused_chosen))]
    pub fn refused_chosen(&mut self, now: u64) {
        if let Prepared::Row(row) = self.prepared {
            let mtu = self.link_mtu_of(row);
            self.too_large_chosen(now, mtu);
            return;
        }
        self.unsent_chosen(now);
    }

    /// The `link_mtu` of the family of the row at `row`, or zero when no
    /// row is there.
    #[cold]
    #[inline(never)]
    fn link_mtu_of(&self, row: usize) -> u32 {
        match self.rows.row(row) {
            Some(conn) => self.link_mtu_for(&conn.incarnation.ends.network),
            None => 0,
        }
    }

    /// IP refused the segment `choose` chose as larger than the path to its
    /// destination carries, and the path's MTU is `mtu` (RFC 1191 section
    /// 6.4 and RFC 8201 section 5.4: TCP uses the PMTU IP holds for the
    /// destination, however IP learned it; RFC 9293 section 3.7.1: `MMS_S`
    /// is the path's MTU less the IP header). The row's send MSS is
    /// recomputed from `mtu`. When that lowers it, the segment is chosen
    /// again at the new size, as after `Sending::Later`: nothing of it was
    /// sent, so SND.NXT stays (RFC 9293 section 3.3.1). Otherwise the
    /// refusal is taken as `unsent_chosen` takes it.
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::too_large_chosen))]
    pub fn too_large_chosen(&mut self, now: u64, mtu: u32) {
        if let Prepared::Row(row) = self.prepared
            && let Some(conn) = self.rows.row_mut(row)
        {
            let before = conn.incarnation.agreed.send_mss;
            conn.path_mtu(mtu, 0, 0, false);
            if conn.incarnation.agreed.send_mss < before {
                self.prepared = Prepared::Nothing;
                return;
            }
        }
        self.unsent_chosen(now);
    }

    /// Clears all lower-layer deferrals once time advances or an arrival
    /// updates lower-layer state (e.g., ARP/ND resolution via
    /// `Layer::unblocked`).
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::clear_deferred))]
    pub fn clear_deferred(&mut self) {
        let had_rows = (self.deferred_mask & DEFERRED_ROWS) != 0;
        self.deferred_mask = 0;
        self.deferred_at = FAR;
        if had_rows {
            let count = self.rows.count();
            let mut at = 0;
            while at < count {
                if let Some(row) = self.rows.row_mut(at)
                    && (row.incarnation.cold_mask & COLD_DEFERRED) != 0
                {
                    row.incarnation.cold_mask &= !COLD_DEFERRED;
                    row.owes = true;
                }
                at += 1;
            }
        }
    }

    /// The segment `choose` chose cannot go yet: the layer below answered
    /// `Sending::Later` at `now`. Marks that row (or the head owed reset)
    /// deferred at `now` until time advances or `Layer::unblocked` fires, so
    /// `earliest` stops returning `0` while the layer below resolves and
    /// `turn` advances so other rows can still send.
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::deferred_chosen))]
    pub fn deferred_chosen(&mut self, now: u64) {
        let now = self.step_clock(now);
        match self.prepared {
            Prepared::Row(row) => {
                if let Some(c) = self.rows.row_mut(row) {
                    c.arm_deferred_first(&self.built.plan, now);
                    c.incarnation.cold_mask |= COLD_DEFERRED;
                    c.owes = false;
                }
                self.deferred_mask |= DEFERRED_ROWS;
                self.deferred_at = now;
                let next = row + 1;
                self.turn = if next < self.rows.count() { next } else { 0 };
            }
            Prepared::Reset => {
                self.deferred_mask |= DEFERRED_OWED;
                self.deferred_at = now;
            }
            Prepared::Nothing => {}
        }
        self.prepared = Prepared::Nothing;
    }

    /// The first reset owed, taken off the queue.
    fn take_owed(&mut self) -> Owed {
        let places = self.owed.as_ref();
        let owed = places[self.owed_start];
        self.owed_start = after(self.owed_start, places.len());
        self.owed_len -= 1;
        self.deferred_mask &= !DEFERRED_OWED;
        if self.deferred_mask == 0 {
            self.deferred_at = FAR;
        }
        owed
    }

    /// Writes the first segment owed into `out`: a reset, 20 octets (or 32
    /// with `TSopt`), or a SYN cookie's SYN,ACK.
    #[cold]
    #[inline(never)]
    fn write_reset(&mut self, out: &mut [u8]) {
        let owed = self.take_owed();
        let outgoing = owed_outgoing(&owed);
        let header_len = owed_segment_len(&owed);
        let _ = segment::write(&owed.ends.network, &outgoing, &[], header_len, out);
    }

    /// The earliest moment the host has work with no new input: now, when
    /// a segment is owed or held text waits for its persist timer to
    /// start; else the earliest deadline of its rows.
    #[must_use]
    pub fn earliest(&self) -> u64 {
        if (self.owed_len > 0) & ((self.deferred_mask & DEFERRED_OWED) == 0) {
            return 0;
        }
        if self.deferred_mask != 0 {
            return self.earliest_deferred();
        }
        let count = self.rows.count();
        let mut wake = FAR;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                // A reset or segment owed, or text held whose persist timer
                // the next pull starts (`offer`): work now.
                if row.owes
                    && (matches!(row.reset, Reset::Owed { .. })
                        | !matches!(row.plan(), Planned::Nothing))
                {
                    return 0;
                }
                if row.incarnation.timers.wake < wake {
                    wake = row.incarnation.timers.wake;
                }
            }
            at += 1;
        }
        if (wake == FAR) & (self.clock >= FAR / 2) {
            return self.earliest_near_max();
        }
        wake
    }

    /// Cold check used only when `self.clock >= FAR / 2` and all row deadlines
    /// saturated to `FAR`: returns `FAR - 1` whenever any row holds unfinished
    /// timer-governed state (`TimeWait`, unacked data, held text, queued FIN,
    /// or active idle timer) so `wake` never falsely reports `u64::MAX`.
    #[cold]
    #[inline(never)]
    fn earliest_near_max(&self) -> u64 {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                let st = row.incarnation.state;
                let has_work = matches!(st, State::TimeWait)
                    | (row.incarnation.send.una < row.incarnation.send.max)
                    | (row.send_buffer.len > 0)
                    | !matches!(row.incarnation.send.fin, Fin::None)
                    | row.idle_on();
                if !matches!(st, State::Closed | State::Listen) & has_work {
                    return FAR - 1;
                }
            }
            at += 1;
        }
        FAR
    }

    /// Cold path of [`earliest`](Self::earliest) when at least one row or owed
    /// reset was deferred by the layer below (`Layer::deferred`). Clamps every
    /// deferred row's deadline strictly past `deferred_at` (for `MeetsRfc`
    /// progress clause 3) and returns `FAR - 1` when only deferred work remains
    /// so `Chain::wake` takes the lower layer's own resolution retry wake while
    /// standalone `Tcp` stays non-quiescent. A row whose abort reset cannot
    /// join the full owed ring is not work now: `offer` would not send it.
    #[cold]
    #[inline(never)]
    fn earliest_deferred(&self) -> u64 {
        if self.clock != self.deferred_at {
            return 0;
        }
        let has_deferred_rows = (self.deferred_mask & DEFERRED_ROWS) != 0;
        let floor = if self.deferred_at < FAR - 1 {
            self.deferred_at + 1
        } else {
            FAR - 1
        };
        let count = self.rows.count();
        let mut wake = FAR;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                if has_deferred_rows && (row.incarnation.cold_mask & COLD_DEFERRED) != 0 {
                    let w = if row.incarnation.timers.wake < FAR {
                        if row.incarnation.timers.wake < floor {
                            floor
                        } else {
                            row.incarnation.timers.wake
                        }
                    } else {
                        FAR - 1
                    };
                    if w < wake {
                        wake = w;
                    }
                } else {
                    // A row's abort reset waits while the owed ring is full
                    // (`offer_reset`): it goes once the deferred head does.
                    let owed = matches!(row.reset, Reset::Owed { .. });
                    if row.owes
                        && ((owed & (self.owed_len < self.owed.as_ref().len()))
                            | (!owed & !matches!(row.plan(), Planned::Nothing)))
                    {
                        return 0;
                    }
                    if row.incarnation.timers.wake < wake {
                        wake = row.incarnation.timers.wake;
                    }
                }
            }
            at += 1;
        }
        if (self.owed_len > 0) & (wake == FAR) {
            return FAR - 1;
        }
        if (wake == FAR) & (self.clock >= FAR / 2) {
            return self.earliest_near_max();
        }
        wake
    }

    /// Whether another row (excluding `skip`) already holds an active TCB
    /// with `ends`.
    #[must_use]
    pub fn connect_conflicts(&self, skip: usize, ends: &Ends) -> bool {
        let count = self.rows.count();
        let mut i = 0;
        while i < count {
            if i != skip
                && let Some(row) = self.rows.row(i)
            {
                let st = row.incarnation.state;
                if !matches!(st, State::Closed | State::Listen)
                    & same_ends(&row.incarnation.ends, ends)
                {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Whether another row (excluding `skip`) conflicts with a passive OPEN
    /// on `(port, bound)` (RFC 9293 section 3.9.1.1, MUST-41 and MUST-42):
    /// conflicts only with an existing listener on overlapping `(port, bound)`
    /// (rows in `SYN-SENT` or `SYN-RECEIVED` on `port` are explicitly
    /// permitted by MUST-42).
    #[must_use]
    pub fn listen_conflicts(&self, skip: usize, port: u16, bound: Bound) -> bool {
        let count = self.rows.count();
        let mut i = 0;
        while i < count {
            if i != skip
                && let Some(row) = self.rows.row(i)
                && row_listen_conflicts(row, port, bound)
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether `self.owed` currently holds a pending reset for `ends`.
    #[cold]
    #[inline(never)]
    fn owed_matches_ends(&self, ends: &Ends) -> bool {
        let places = self.owed.as_ref();
        let size = places.len();
        if size == 0 {
            return false;
        }
        let mut at = if self.owed_start < size {
            self.owed_start
        } else {
            0
        };
        let mut seen = 0;
        let limit = if self.owed_len < size {
            self.owed_len
        } else {
            size
        };
        while seen < limit {
            if same_ends(&places[at].ends, ends) {
                return true;
            }
            at = after(at, size);
            seen += 1;
        }
        false
    }

    /// Checks whether row `at` can be reused for a new OPEN (no generation
    /// wrap, no unread upward report, and any pending abort reset can be
    /// flushed into `self.owed`).
    #[cold]
    #[inline(never)]
    fn row_reusable(&self, at: usize) -> bool {
        let Some(row) = self.rows.row(at) else {
            return false;
        };
        if (row.generation == u64::MAX) | row.reports.pending {
            return false;
        }
        let reset = row.reset;
        if !matches!(reset, Reset::None) & (self.owed_len >= self.owed.as_ref().len()) {
            return false;
        }
        true
    }

    /// Flushes any pending abort reset on row `at` into `self.owed`.
    #[cold]
    #[inline(never)]
    fn flush_row_reset(&mut self, at: usize) {
        let Some(row) = self.rows.row_mut(at) else {
            return;
        };
        let Reset::Owed {
            ends,
            seq,
            tos,
            hop_limit,
            ts_present,
            ts_val,
            ts_ecr,
        } = row.reset
        else {
            return;
        };
        row.reset = Reset::None;
        if matches!(row.incarnation.state, State::Closed) {
            row.owes = false;
        }
        self.owe_with_ts(
            ends,
            Reply::Reset(seq),
            tos,
            hop_limit,
            ts_present,
            ts_val,
            ts_ecr,
        );
    }

    /// Opens the row at `at` actively to `ends` at `now`.
    ///
    /// # Errors
    ///
    /// As `Conn::open_active`; `InsufficientResources` when there is no
    /// such row to hold the connection; `ConnectionAlreadyExists` when
    /// another row already holds `ends`.
    #[cfg_attr(feature = "trace", traced(host::connect))]
    pub fn connect(&mut self, at: usize, ends: Ends, now: u64) -> Result<Name, CallError> {
        if self.rows.row(at).is_none() {
            return Err(CallError::InsufficientResources);
        }
        if self.connect_conflicts(at, &ends) {
            return Err(CallError::ConnectionAlreadyExists);
        }
        let now = self.step_clock(now);
        let ts_off = ts_offset(&self.key, &ends);
        let mtu = self.link_mtu_for(&ends.network);
        let Some(row) = self.rows.row_mut(at) else {
            return Err(CallError::InsufficientResources);
        };
        match row.open_active_with_mtu(ends, now, mtu) {
            Ok(()) => {
                row.incarnation.send_cold.ts_offset = ts_off;
                let name = Name {
                    row: at,
                    generation: row.generation,
                };
                self.file(at);
                Ok(name)
            }
            Err(e) => Err(e),
        }
    }

    /// A passive OPEN on the row at `at`, on the local port `port` for
    /// connections to `bound` (section 3.10.1, MUST-41, MUST-42).
    ///
    /// # Errors
    ///
    /// As `Conn::open_passive`; `InsufficientResources` when there is no
    /// such row to hold the connection or every listener record is taken;
    /// `PortInUse` when another listener (a row in LISTEN or a record kept
    /// for its connections) already holds the port with an overlapping
    /// other address binding. One on the same binding joins it as another
    /// accept slot.
    #[cfg_attr(feature = "trace", traced(host::listen))]
    pub fn listen(&mut self, at: usize, port: u16, bound: Bound) -> Result<Name, CallError> {
        if self.rows.row(at).is_none() {
            return Err(CallError::InsufficientResources);
        }
        if self.listen_conflicts(at, port, bound) | self.listener_conflicts(port, bound) {
            return Err(CallError::PortInUse);
        }
        let Some(row) = self.rows.row_mut(at) else {
            return Err(CallError::InsufficientResources);
        };
        if let Err(e) = row.open_passive(port, bound) {
            return Err(e);
        }
        let generation = row.generation;
        if let Err(e) = self.admit_listen(at) {
            if let Some(row) = self.rows.row_mut(at) {
                row.close_row();
            }
            return Err(e);
        }
        Ok(Name {
            row: at,
            generation,
        })
    }

    /// Unified host-level application call entry point (RFC 9293 sections
    /// 3.9.1.1 to 3.9.1.6 and per-connection settings). Out of line so
    /// steady-state packet paths pay zero instructions.
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::host_call, out))]
    pub fn host_call(
        &mut self,
        now: u64,
        call: TcpHostCall,
        data: &[u8],
        out: &mut [u8],
    ) -> TcpHostAnswer {
        let now = self.step_clock(now);
        match call {
            TcpHostCall::OpenActive {
                row,
                local_address,
                local_port,
                remote_address,
                remote_port,
            } => self.host_open_active(
                now,
                row,
                local_address,
                local_port,
                remote_address,
                remote_port,
            ),
            TcpHostCall::OpenPassive {
                row,
                local_port,
                bound,
            } => self.host_open_passive(row, local_port, bound),
            TcpHostCall::Send { name, urgent } => self.host_send(now, name, data, urgent),
            TcpHostCall::Receive { name } => self.host_receive(now, name, out),
            TcpHostCall::Close { name } => self.host_close(now, name),
            TcpHostCall::Abort { name } => self.host_abort(now, name),
            TcpHostCall::Status { name } => self.host_status(name),
            TcpHostCall::Set { name, setting } => self.host_set(now, name, setting),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_open_active(
        &mut self,
        now: u64,
        row: usize,
        local_address: Address,
        local_port: u16,
        remote_address: Address,
        remote_port: u16,
    ) -> TcpHostAnswer {
        let Some(network) = network_of(local_address, remote_address) else {
            return TcpHostAnswer::Refused(TcpError::InvalidRemote);
        };
        let ends = Ends {
            network,
            local_port,
            remote_port,
        };
        if self.rows.row(row).is_none() {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        }
        if self.connect_conflicts(row, &ends) {
            return TcpHostAnswer::Refused(TcpError::ConnectionAlreadyExists);
        }
        if let Some(c) = self.rows.row(row) {
            if matches!(c.incarnation.state, State::Listen) {
                return TcpHostAnswer::Refused(TcpError::InsufficientResources);
            }
            if let Some(e) = c.open_active_refusal(&ends) {
                return TcpHostAnswer::Refused(tcp_error_of(e));
            }
        }
        if !self.row_reusable(row) || self.owed_matches_ends(&ends) {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        }
        self.flush_row_reset(row);
        let ts_off = ts_offset(&self.key, &ends);
        let mtu = self.link_mtu_for(&ends.network);
        let Some(c) = self.rows.row_mut(row) else {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        };
        match c.open_active_with_mtu(ends, now, mtu) {
            Ok(()) => {
                c.incarnation.send_cold.ts_offset = ts_off;
                let name = TcpName {
                    row,
                    generation: c.generation,
                };
                self.file(row);
                TcpHostAnswer::Named(name)
            }
            Err(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_open_passive(&mut self, row: usize, local_port: u16, bound: TcpBound) -> TcpHostAnswer {
        let b = bound_of(bound);
        if self.rows.row(row).is_none() {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        }
        if self.listen_conflicts(row, local_port, b) {
            return TcpHostAnswer::Refused(TcpError::PortInUse);
        }
        if let Some(conn) = self.rows.row(row)
            && let Some(e) = conn.open_passive_refusal()
        {
            return TcpHostAnswer::Refused(tcp_error_of(e));
        }
        if !self.row_reusable(row) {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        }
        self.flush_row_reset(row);
        let Some(conn) = self.rows.row_mut(row) else {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        };
        match conn.open_passive(local_port, b) {
            Ok(()) => TcpHostAnswer::Named(TcpName {
                row,
                generation: conn.generation,
            }),
            Err(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_send(&mut self, now: u64, name: TcpName, data: &[u8], urgent: bool) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if row.generation != name.generation {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        match row.send_data(data, urgent) {
            Ok(()) => TcpHostAnswer::Taken,
            Err(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_receive(&mut self, now: u64, name: TcpName, out: &mut [u8]) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if row.generation != name.generation {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        match row.receive() {
            Receive::Ready => {
                let avail = row.recv_buffer.len;
                let n = if out.len() < avail { out.len() } else { avail };
                row.recv_buffer.read_at(0, &mut out[..n]);
                row.consume(n);
                TcpHostAnswer::Received(n)
            }
            Receive::Closing => TcpHostAnswer::Refused(TcpError::ConnectionClosing),
            Receive::DoesNotExist => TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_close(&mut self, now: u64, name: TcpName) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if row.generation != name.generation {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        let res = row.close();
        let reported = row.reports.pending;
        if reported {
            self.reports_owed = true;
        }
        match res {
            Ok(()) => TcpHostAnswer::Taken,
            Err(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_abort(&mut self, now: u64, name: TcpName) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if row.generation != name.generation {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        if row.time_wait_due(now) {
            row.tick(now);
        }
        let res = row.abort();
        let reported = row.reports.pending;
        if reported {
            self.reports_owed = true;
        }
        match res {
            Ok(()) => TcpHostAnswer::Taken,
            Err(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_status(&self, name: TcpName) -> TcpHostAnswer {
        let Some(row) = self.rows.row(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if row.generation != name.generation {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        match tcp_state_of(row.incarnation.state) {
            Some(st) => TcpHostAnswer::Status(st),
            None => TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_set(&mut self, now: u64, name: TcpName, setting: TcpSetting) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        let st = row.incarnation.state;
        if matches!(st, State::Closed) | (row.generation != name.generation) {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        row.apply_setting(setting);
        TcpHostAnswer::Taken
    }

    /// A call of the application on the connection `name` at `now` (RFC
    /// 9293 sections 3.9.1.2 to 3.9.1.4 and 3.9.1.6, `interfaces/streams`'
    /// `Call`): SEND of the octets written in place (with optional URGENT
    /// flag), RECEIVE of the octets read in place, CLOSE, ABORT. Answered
    /// `Taken` when carried out, `Refused` with RFC 9293 section 3.10's
    /// error when refused, `Gone` when the name names no connection.
    #[cfg_attr(feature = "trace", traced(host::call))]
    pub fn call(
        &mut self,
        now: u64,
        name: &Name,
        call: &Call<SendParams>,
    ) -> Called<Call<SendParams>, CallError> {
        let now = self.step_clock(now);
        let Some(row) = self.rows.row_mut(name.row) else {
            return Called::Gone(CallError::ConnectionDoesNotExist);
        };
        if row.generation != name.generation {
            return Called::Gone(CallError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        let done = match call {
            Call::Send { count, params } => row.send_written_urgent(*count as usize, params.urgent),
            Call::Receive { count } => row.receive_read(*count as usize),
            Call::Close => row.close(),
            Call::Abort => row.abort(),
        };
        let reported = row.reports.pending;
        if reported {
            self.reports_owed = true;
        }
        match done {
            Ok(()) => Called::Taken,
            Err(e) => Called::Refused(e),
        }
    }

    /// Pulls the next pending upward asynchronous report across all rows
    /// (RFC 9293 sections 3.6, 3.8.3, 3.8.5, 3.9.1.8). Out of line so
    /// steady-state `Takes::pull` pays zero cycles when `!self.reports_owed`.
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::pull_report))]
    pub fn pull_report(&mut self) -> Pulled<ToUser> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row_mut(at)
                && row.reports.pending
            {
                let generation = row.generation;
                if let Some(report) = row.take_report() {
                    return Pulled::Up(Notice::Report(TcpRowReport {
                        name: TcpName {
                            row: at,
                            generation,
                        },
                        report: tcp_report_of(report),
                    }));
                }
            }
            at += 1;
        }
        self.reports_owed = false;
        Pulled::Nothing
    }

    #[cold]
    #[inline(never)]
    fn pull_report_at(&mut self, now: u64) -> Pulled<ToUser> {
        let _ = self.step_clock(now);
        self.pull_report()
    }

    /// Pulls the next pending negative delivery advice for IP across all rows
    /// (RFC 9293 §3.8.3 (b), RFC 1122 §3.4 `ADVISE_DELIVPROB`). Out of line so
    /// steady-state TX pays zero cycles when `!self.advice_owed`.
    #[cold]
    #[inline(never)]
    #[cfg_attr(feature = "trace", traced(host::take_negative_advice))]
    pub fn take_negative_advice(&mut self) -> Option<Query<Address>> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row_mut(at)
                && row.incarnation.retrans.negative_advice_owed
            {
                let _ = row.take_negative_advice();
                let (local_address, remote) = addresses_of(&row.incarnation.ends.network);
                return Some(Query::Advise {
                    positive: false,
                    local_address,
                    remote,
                    tos: row.settings.tos,
                });
            }
            at += 1;
        }
        self.advice_owed = false;
        None
    }

    /// Runs every row's timers due at `now`.
    #[cfg_attr(feature = "trace", traced(host::tick))]
    pub fn tick(&mut self, now: u64) {
        let now = self.step_clock(now);
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            let (reported, advised, relisten) = if let Some(row) = self.rows.row_mut(at)
                && (reached(row.incarnation.timers.wake, now) || row.time_wait_due(now))
            {
                let was_syn_recv = matches!(row.incarnation.state, State::SynReceived);
                row.tick(now);
                (
                    row.reports.pending,
                    row.incarnation.retrans.negative_advice_owed,
                    was_syn_recv & matches!(row.incarnation.state, State::Listen),
                )
            } else {
                (false, false, false)
            };
            if relisten {
                let _ = self.settle_listen(at);
            }
            if reported {
                self.reports_owed = true;
            }
            if advised {
                self.advice_owed = true;
            }
            at += 1;
        }
    }
}

/// Converts an internal [`Report`] into the shared boundary [`TcpReport`].
const fn tcp_report_of(r: Report) -> TcpReport {
    match r {
        Report::ClosedNormally => TcpReport::ClosedNormally,
        Report::Aborted => TcpReport::Aborted,
        Report::Refused => TcpReport::Refused,
        Report::UserTimeout => TcpReport::UserTimeout,
        Report::Closing => TcpReport::Closing,
        Report::Icmp { ipv6, kind, code } => TcpReport::Icmp { ipv6, kind, code },
        Report::ExcessiveRetransmission => TcpReport::ExcessiveRetransmission,
        Report::Urgent { remaining } => TcpReport::Urgent { remaining },
        Report::Abandoned { octets } => TcpReport::Abandoned { octets },
    }
}

/// Converts an internal [`CallError`] into the shared boundary [`TcpError`].
const fn tcp_error_of(e: CallError) -> TcpError {
    match e {
        CallError::ConnectionDoesNotExist => TcpError::ConnectionDoesNotExist,
        CallError::ConnectionClosing => TcpError::ConnectionClosing,
        CallError::ConnectionAlreadyExists => TcpError::ConnectionAlreadyExists,
        CallError::RemoteSocketUnspecified => TcpError::RemoteSocketUnspecified,
        CallError::InvalidRemote => TcpError::InvalidRemote,
        CallError::InsufficientResources => TcpError::InsufficientResources,
        CallError::PortInUse => TcpError::PortInUse,
    }
}

/// Converts a live internal [`State`] into the shared boundary [`TcpState`],
/// or `None` for `State::Closed`.
const fn tcp_state_of(state: State) -> Option<TcpState> {
    match state {
        State::Closed => None,
        State::Listen => Some(TcpState::Listen),
        State::SynSent => Some(TcpState::SynSent),
        State::SynReceived => Some(TcpState::SynReceived),
        State::Established => Some(TcpState::Established),
        State::FinWait1 => Some(TcpState::FinWait1),
        State::FinWait2 => Some(TcpState::FinWait2),
        State::CloseWait => Some(TcpState::CloseWait),
        State::Closing => Some(TcpState::Closing),
        State::LastAck => Some(TcpState::LastAck),
        State::TimeWait => Some(TcpState::TimeWait),
    }
}

/// Converts a shared boundary [`TcpBound`] into the internal [`Bound`].
const fn bound_of(bound: TcpBound) -> Bound {
    match bound {
        TcpBound::Any => Bound::Any,
        TcpBound::V4(addr) => Bound::V4(addr),
        TcpBound::V6(addr) => Bound::V6(addr),
    }
}

/// Whether two listening address bindings overlap.
#[must_use]
pub const fn bounds_overlap(a: Bound, b: Bound) -> bool {
    match (a, b) {
        (Bound::Any, _) | (_, Bound::Any) => true,
        (Bound::V4(x), Bound::V4(y)) => x == y,
        (Bound::V6(x), Bound::V6(y)) => x == y,
        _ => false,
    }
}

/// Whether `row` conflicts with a passive OPEN on `(port, bound)` under
/// RFC 9293 section 3.9.1.1 MUST-42 (rows in CLOSED, SYN-SENT, or
/// SYN-RECEIVED never conflict).
///
/// A listener on the same bound does not: the OPEN joins it as another
/// accept slot.
#[must_use]
pub const fn row_listen_conflicts<B, E>(row: &Conn<B, E>, port: u16, bound: Bound) -> bool {
    if row.incarnation.ends.local_port != port {
        return false;
    }
    let st = row.incarnation.state;
    match st {
        // A passive OPEN on exactly the listener's bound joins it as an
        // accept slot; an overlapping other bound conflicts.
        State::Listen => bounds_overlap(row.bound, bound) & !bounds_equal(row.bound, bound),
        _ => false,
    }
}

/// Whether `a` and `b` are the same bound.
const fn bounds_equal(a: Bound, b: Bound) -> bool {
    match (a, b) {
        (Bound::Any, Bound::Any) => true,
        (Bound::V4(x), Bound::V4(y)) => x == y,
        (Bound::V6(x), Bound::V6(y)) => x == y,
        _ => false,
    }
}

/// How a row stands to a segment's ends.
enum Match {
    /// The row is that connection.
    Connection,
    /// The row listens on the local port.
    Listener,
    /// Neither.
    No,
}

/// Cold path of [`matches_peer`] for `Closed`, `Listen`, and `SynSent` rows.
#[cold]
const fn matches_peer_early<B, E>(
    row: &Conn<B, E>,
    network: &Network,
    source_port: u16,
    destination_port: u16,
    state: State,
) -> Match {
    if matches!(state, State::Listen) {
        if (row.incarnation.ends.local_port == destination_port) & bound_to_peer(row.bound, network)
        {
            return Match::Listener;
        }
        return Match::No;
    }
    if matches!(state, State::Closed) {
        return Match::No;
    }
    if (row.incarnation.ends.local_port != destination_port)
        | (row.incarnation.ends.remote_port != source_port)
    {
        return Match::No;
    }
    match (row.incarnation.ends.network, *network) {
        (
            Network::V4 {
                source: local,
                destination: remote,
            },
            Network::V4 {
                source: peer,
                destination: us,
            },
        ) => {
            if (local == us) & (remote == peer) {
                Match::Connection
            } else {
                Match::No
            }
        }
        (
            Network::V6 {
                source: local,
                destination: remote,
            },
            Network::V6 {
                source: peer,
                destination: us,
            },
        ) => {
            if (local == us) & (remote == peer) {
                Match::Connection
            } else {
                Match::No
            }
        }
        _ => Match::No,
    }
}

/// How `row` stands to an arriving segment over `network` (peer as source)
/// with `source_port` and `destination_port`.
#[inline]
const fn matches_peer<B, E>(
    row: &Conn<B, E>,
    network: &Network,
    source_port: u16,
    destination_port: u16,
) -> Match {
    let state = row.incarnation.state;
    if matches!(state, State::Closed | State::Listen | State::SynSent) {
        return matches_peer_early(row, network, source_port, destination_port, state);
    }
    if (row.incarnation.ends.local_port != destination_port)
        | (row.incarnation.ends.remote_port != source_port)
    {
        return Match::No;
    }
    match (row.incarnation.ends.network, *network) {
        (
            Network::V4 {
                source: local,
                destination: remote,
            },
            Network::V4 {
                source: peer,
                destination: us,
            },
        ) => {
            if (local == us) & (remote == peer) {
                Match::Connection
            } else {
                Match::No
            }
        }
        (
            Network::V6 {
                source: local,
                destination: remote,
            },
            Network::V6 {
                source: peer,
                destination: us,
            },
        ) => {
            if (local == us) & (remote == peer) {
                Match::Connection
            } else {
                Match::No
            }
        }
        _ => Match::No,
    }
}

/// Whether a listener bound to `bound` takes an arriving segment whose peer
/// network (peer as source, local as destination) is `network`.
const fn bound_to_peer(bound: Bound, network: &Network) -> bool {
    match (bound, network) {
        (Bound::Any, _) => true,
        (Bound::V4(a), Network::V4 { destination, .. }) => a == *destination,
        (Bound::V6(a), Network::V6 { destination, .. }) => a == *destination,
        _ => false,
    }
}

/// How `row` stands to a segment with `ends`.
const fn matches_row<B, E>(row: &Conn<B, E>, ends: &Ends) -> Match {
    let state = row.incarnation.state;
    if matches!(state, State::Listen) {
        if (row.incarnation.ends.local_port == ends.local_port) & bound_to(row.bound, &ends.network)
        {
            return Match::Listener;
        }
        return Match::No;
    }
    if matches!(state, State::Closed) {
        return Match::No;
    }
    if same_ends(&row.incarnation.ends, ends) {
        Match::Connection
    } else {
        Match::No
    }
}

/// Whether a row in LISTEN bound to `bound` takes a segment whose ends,
/// seen from this host, are `network` (the local address the source).
const fn bound_to(bound: Bound, network: &Network) -> bool {
    match (bound, network) {
        (Bound::Any, _) => true,
        (Bound::V4(a), Network::V4 { source, .. }) => a == *source,
        (Bound::V6(a), Network::V6 { source, .. }) => a == *source,
        _ => false,
    }
}

/// Ticks `row` at `now` unless it is marked [`COLD_DEFERRED`], returning
/// `(reports_pending, negative_advice_owed, in_listen)`: `in_listen` when
/// the tick returned the row to LISTEN, for
/// [`Tcp::settle_listen`]. Out of line so steady-state `offer` stays
/// compact.
#[cold]
#[inline(never)]
fn tick_if_not_deferred<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    now: u64,
) -> (bool, bool, bool) {
    if (row.incarnation.cold_mask & COLD_DEFERRED) != 0 {
        return (false, false, false);
    }
    let was_syn_recv = matches!(row.incarnation.state, State::SynReceived);
    row.tick(now);
    (
        row.reports.pending,
        row.incarnation.retrans.negative_advice_owed,
        was_syn_recv & matches!(row.incarnation.state, State::Listen),
    )
}

/// Seats the initial sequence number on the first SYN (RFC 9293 §3.4.1 and
/// RFC 6191 TIME-WAIT reuse), outlined off the steady-state `plan_row` path.
/// The timestamp offset (`send_cold.ts_offset`) is already seated when the
/// row acquires its four-tuple (`open_active`, `listen`, or a SYN handed from TIME-WAIT).
#[cold]
#[inline(never)]
fn seat_syn_iss<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    key: &[u8; 32],
    now: u64,
) {
    let mut iss = isn(key, &row.incarnation.ends, now);
    if row.reopen.from_tw {
        let prev_last = wire(sub0(row.reopen.prev_max, 1));
        if !lt32(prev_last, iss) {
            iss = wire(row.reopen.prev_max).wrapping_add(1);
        }
    }
    row.seat_iss(iss);
    row.incarnation.isn_chosen_at = now;
}

/// What [`plan_row`] answers when the restart after idle lowered cwnd
/// before the planned segment was built: the row is planned again.
const PLAN_AGAIN: u8 = 2;

/// Plans the segment `row`, marked as owing one, owes at `now`, and builds
/// it into `built`: answers whether there is one (1, else 0, or
/// [`PLAN_AGAIN`]). A row found to owe none
/// is marked so. A row whose first SYN is still to go has its ISS chosen
/// first, from the ISN key `key`. Out of line, so a pull that finds every
/// row clear is a few instructions where it is made.
#[allow(
    clippy::useless_let_if_seq,
    reason = "Keeping the selected plan fields scalar avoids copies on the send path"
)]
#[inline(never)]
fn plan_row<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    key: &[u8; 32],
    built: &mut Built,
    now: u64,
) -> u8 {
    if row.syn_unsent() {
        seat_syn_iss(row, key, now);
    }
    let plan = match row.plan() {
        Planned::Segment(plan) => plan,
        Planned::Held => {
            row.owes = false;
            row.hold(now);
            return 0;
        }
        Planned::Nothing => {
            row.owes = false;
            return 0;
        }
    };
    // The restart after idle lowers cwnd before a segment with text is
    // built (RFC 5681 section 4.1); the segment is then planned again.
    if (plan.text > 0)
        && (sub0(now, row.incarnation.last_send) > row.rto_ms())
        && row.restart_after_idle(now)
    {
        return PLAN_AGAIN;
    }
    let mut chosen_seq = plan.seq;
    let mut chosen_text = plan.text;
    let mut chosen_flags = plan.flags;
    if (plan.seq < row.incarnation.send.max)
        && ((plan.text > 0) | ((plan.flags & (SYN | FIN)) != 0))
        && !row.check_retrans_r1_r2(now)
    {
        if reached(row.incarnation.timers.persist, now) {
            row.incarnation.timers.persist = FAR;
            row.incarnation.timers.settle();
        }
        // A denied retransmission does not cancel an owed acknowledgment.
        let Some(ack) = row.plan_ack() else {
            row.owes = false;
            return 0;
        };
        chosen_seq = ack.seq;
        chosen_text = ack.text;
        chosen_flags = ack.flags;
    }
    if now > row.now {
        row.now = now;
    }
    let chosen = Plan {
        seq: chosen_seq,
        text: chosen_text,
        flags: chosen_flags,
    };
    let Some(b) = row.build(&chosen) else {
        return 0;
    };
    built.plan.seq = b.plan.seq;
    built.plan.text = b.plan.text;
    built.plan.flags = b.plan.flags;
    built.header = b.header;
    built.window = b.window;
    1
}

/// The segment for `row`, by its state, with decoded options and IP's CE
/// flag; in TIME-WAIT, whether the new incarnation a SYN may open would
/// offer Timestamps (`tw_offers`, RFC 6191).
#[allow(
    clippy::too_many_arguments,
    reason = "cold general arrival path avoids constructing Ends until needed"
)]
fn arrive_row_with<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    key: &[u8; 32],
    decoded: &segment::Decoded,
    seg: Seg,
    bytes: &[u8],
    network: &Network,
    source_port: u16,
    destination_port: u16,
    ce: bool,
    tw_offers: bool,
    now: u64,
    mtu: u32,
) -> Reply {
    // The row's clock steps to `now`; its timers run only when one is due
    // (`Conn::tick` does both).
    if now > row.now {
        row.now = now;
    }
    if reached(row.incarnation.timers.wake, now) {
        row.tick(now);
    }
    match row.incarnation.state {
        State::Listen => {
            let ends = ends_of(network, source_port, destination_port);
            listen(
                row,
                key,
                decoded.options.mss,
                decoded.options.window_scale,
                decoded.options.sack_permitted,
                seg,
                ends,
                now,
                mtu,
            )
        }
        State::SynSent => {
            // A SYN-SENT row whose SYN has not gone yet (SND.MAX = ISS) takes
            // the segment by RFC 9293 section 3.10.7.3 at once. No ACK is
            // acceptable there: "If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send
            // a reset (unless the RST bit is set, if so drop the segment and
            // return) <SEQ=SEG.ACK><CTL=RST>"; "If the RST bit is set, ...
            // Otherwise (no ACK), drop the segment and return"; on a SYN,
            // "RCV.NXT is set to SEG.SEQ+1, IRS is set to SEG.SEQ ...
            // Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment
            // <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK> and send it"; "If neither of
            // the SYN or RST bits is set, then drop the segment and return."
            // The SYN,ACK goes at ISS, so a bare SYN seats the ISS first.
            if row.syn_unsent() & !has(seg.flags, ACK) & !has(seg.flags, RST) & has(seg.flags, SYN)
            {
                seat_syn_iss(row, key, now);
            }
            let shift = row.incarnation.agreed.receive_shift;
            row.arrive_syn_sent(
                decoded.options.mss,
                decoded.options.window_scale,
                decoded.options.sack_permitted,
                seg,
                bytes,
                shift,
            )
        }
        State::Closed => arrive::reset_for(seg),
        State::TimeWait => {
            if (now == FAR) & row.incarnation.tw_at_far {
                row.tick(now);
                return arrive::reset_for(seg);
            }
            row.arrive_open_with(decoded, seg, bytes, ce, tw_offers)
        }
        _ => row.arrive_open_with(decoded, seg, bytes, ce, tw_offers),
    }
}

/// A segment for a row in LISTEN (section 3.10.7.2): a reset ignored, an
/// ACK answered with a reset, a SYN taken. A SYN that also carries FIN is
/// dropped, as Linux does (`tcp_rcv_state_process`, `TCP_LISTEN`: "if
/// (th->fin) goto discard"): no client opens with one.
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn listen<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    key: &[u8; 32],
    mss: Option<u16>,
    window_scale: Option<u8>,
    sack_permitted: segment::Permitted,
    seg: Seg,
    ends: Ends,
    now: u64,
    mtu: u32,
) -> Reply {
    if has(seg.flags, RST) {
        return Reply::None;
    }
    if has(seg.flags, ACK) {
        return Reply::Reset(seg.ack);
    }
    if has(seg.flags, SYN) & !has(seg.flags, FIN) {
        let ts_off = ts_offset(key, &ends);
        row.accept_syn_with_mtu(mss, window_scale, sack_permitted, seg, ends, now, mtu);
        row.incarnation.send_cold.ts_offset = ts_off;
        if row.incarnation.agreed.send_mss == 0 {
            // An effective send MSS of 0 (RFC 9293 section 3.7.1) leaves no
            // room for text: back to LISTEN, the SYN answered with a reset.
            row.reset();
            return arrive::reset_for(seg);
        }
    }
    Reply::None
}

/// Whether the IP header of `d` carries the ECN Congestion Experienced
/// codepoint (`0b11`, RFC 3168 section 5).
#[inline]
const fn ce_of(network: &Network, d: &Datagram<&[u8]>) -> bool {
    let p = d.packet;
    if p.len() < 2 {
        return false;
    }
    let tos = match network {
        Network::V4 { .. } => p[1],
        Network::V6 { .. } => ((p[0] & 0x0f) << 4) | (p[1] >> 4),
    };
    (tos & 3) == 3
}

/// Builds the `ToIp` request for an owed reset. Marked `#[cold]` (without
/// `#[inline(never)]`) so LLVM places the reset arm out of line without
/// introducing a call boundary or `sret` spill in `Layer::prepare`.
#[cold]
const fn send_of_owed(item: &Owed, len: usize) -> ToIp {
    send_of_with(&item.ends.network, len, item.tos, item.hop_limit)
}

/// Computes per-connection IP TOS and Hop Limit for a row with `COLD_TX` set,
/// outlined off the steady-state TX path and returning scalars in registers.
#[cold]
#[inline(never)]
const fn tx_ip_fields<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &Conn<B, E>,
    plan: &Plan,
) -> (u8, Option<u8>) {
    (
        row.tx_tos(plan.seq, plan.text, plan.flags),
        row.settings.hop_limit,
    )
}

/// TCP as a layer over IP: it takes segments with their datagram's
/// addresses and keeps what they carry; it sends its segments down with
/// the addresses to send them with. It is the top of the chain: its user
/// calls go to its rows.
impl<'a, M: Memory> Takes<'a> for Tcp<M> {
    type Below = FromIp<'a>;
    type Above = ToUser;
    type Refusal = PortUnreachable<Datagram<&'a [u8]>>;
    type UpperRefusal = TcpError;

    /// A datagram from IP: the segment it carries, read where it lies in
    /// the packet, over the addresses of its header; or an ICMP error, for
    /// the connection it reports on.
    #[allow(
        clippy::inline_always,
        reason = "a transport's arrival is one body with IP's: out of line it costs a call and spills every poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[cfg_attr(feature = "trace", traced(host::arrive))]
    fn arrive(
        &mut self,
        now: u64,
        below: FromIp<'a>,
    ) -> Arrival<ToUser, PortUnreachable<Datagram<&'a [u8]>>> {
        match below {
            Up::Upward(Upward::Transport { d, .. }) => {
                let network = if d.has_ipv6_header() {
                    let (source, destination) = d.ipv6_endpoints();
                    if destination >> 120 == 0xff {
                        None
                    } else {
                        Some(Network::V6 {
                            source,
                            destination,
                        })
                    }
                } else {
                    let (source, destination) = d.ipv4_endpoints();
                    if (destination >> 28 != 14) & (destination != u32::MAX) {
                        Some(Network::V4 {
                            source,
                            destination,
                        })
                    } else {
                        None
                    }
                };
                if let Some(network) = network
                    && (!d.directed_broadcast & matches!(d.link, LinkCast::Unicast))
                {
                    let syns = if d.source_directed_broadcast | d.source_anycast {
                        Syns::Ignored
                    } else {
                        Syns::Taken
                    };
                    if ce_of(&network, &d) {
                        let _ = self.take_with_ce(&network, d.datagram(), syns, true, now);
                    } else {
                        let _ = self.take(&network, d.datagram(), syns, now);
                    }
                } else {
                    let _ = self.step_clock(now);
                }
            }
            Up::Upward(Upward::Error { e, .. }) => {
                let _ = self.step_clock(now);
                self.report(e);
            }
            _ => {
                let _ = self.step_clock(now);
            }
        }
        Arrival::Done
    }

    fn refused(&mut self, _now: u64, _why: TcpError) {}

    fn held(&'a self) -> Option<ToUser> {
        None
    }

    fn held_refused(&self, _why: TcpError) {}

    /// Asynchronous upward reports (MUST-12 close cause, MUST-32 urgent,
    /// MUST-47 soft ICMP and R1 excessive retransmission). Fast-path check
    /// on `reports_owed` costs zero cycles when no report is pending.
    #[allow(
        clippy::inline_always,
        reason = "asked before every prepare: fast-path check on reports_owed stays one instruction"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[cfg_attr(feature = "trace", traced(host::takes_pull))]
    fn pull(&mut self, now: u64) -> Pulled<ToUser> {
        if !self.reports_owed {
            return Pulled::Nothing;
        }
        self.pull_report_at(now)
    }
}

/// TCP's output: its segments, sent down with the addresses to send them
/// with.
impl<M: Memory> Layer for Tcp<M> {
    type Request = NoUnit;
    type Requested = ToIp;
    type Unsendable = SendRefusal;

    /// No layer above sends a unit through TCP: there is no request.
    fn header(&self, _request: &NoUnit) -> Sending<ToIp, SendRefusal> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &NoUnit) {}

    #[allow(
        clippy::inline_always,
        reason = "the check that every row is clear is a few instructions, made in every pull"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[cfg_attr(feature = "trace", traced(host::prepare))]
    fn prepare(&mut self, now: u64) -> Option<Header<ToIp>> {
        let Some(len) = self.choose_len(now) else {
            return None;
        };
        let requested = match self.prepared {
            Prepared::Row(at) => match self.rows.row(at) {
                Some(row) => {
                    let (tos, hop_limit) = if (row.incarnation.cold_mask & COLD_TX) != 0 {
                        tx_ip_fields(row, &self.built.plan)
                    } else {
                        (0, None)
                    };
                    send_of_with(&row.incarnation.ends.network, len, tos, hop_limit)
                }
                None => return None,
            },
            Prepared::Reset => send_of_owed(&self.owed.as_ref()[self.owed_start], len),
            Prepared::Nothing => return None,
        };
        Some(Header {
            len,
            requested,
            least: 0,
        })
    }

    #[inline]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        self.write_chosen(now, out);
    }

    #[cold]
    #[inline(never)]
    fn unsent(&mut self, now: u64, _why: SendRefusal) {
        self.refused_chosen(now);
    }

    #[cold]
    #[inline(never)]
    fn deferred(&mut self, now: u64) {
        self.deferred_chosen(now);
    }

    #[inline]
    fn unblocked(&mut self) {
        if self.deferred_mask != 0 {
            self.clear_deferred();
        }
    }

    fn wrap(&mut self, _now: u64, _request: &NoUnit, _out: &mut [u8]) {}

    fn wake(&self) -> u64 {
        self.earliest()
    }
}

impl<M: Memory> Holds for Tcp<M> {
    /// TCP holds no unit of its own.
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}
