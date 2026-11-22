//! `Tcp`: the machine that holds a host's TCP connections (RFC 9293),
//! between IP below and the applications above.
//!
//! Every connection record, a record in LISTEN included, is one slot of the
//! caller's pool `R`, named by the pool's handle `H`. The handle is the
//! slot's name above: a passive OPEN (`Command::Listen`) or an active OPEN
//! (`Command::Open`) answers with it (`Event::Named`), every call names it,
//! and every event comes up with it. The pool's size is in no type: the same
//! code serves ten connections or a million.
//!
//! Above is the many-streams interface (`upper`): OPEN with its parameters,
//! RFC 9293 3.9.1's SEND, RECEIVE, CLOSE and ABORT on a slot, and STATUS,
//! answered from the connection's state and windows; the calls come as
//! commands or are made at once (`streams::Calls`). A slot tells `Opened`
//! once its connection is synchronized, `Readable` when its octets ready
//! to read rise and `Writable` when its room to write grows (unless the
//! application reads both in place, `Readiness`), its connection's reports
//! and refused calls, and `Closed` with its buffers.
//! IP's calls that pass through TCP are a separate input (`Query`), and
//! a loss of the host's memory a call of its own (`Tcp::recover`).
//!
//! Below are the records of the datagrams interface, as IP has them
//! (`crate::IpUp`, `crate::IpRequest`): a segment goes to the connection
//! on its socket pair, else to a record in LISTEN that takes it, else it
//! is processed in CLOSED and answered with a reset (RFC 9293 section
//! 3.10.7). A record in LISTEN becomes the connection a SYN makes of it
//! (section 3.10.7.2: "the unspecified fields should be filled in now");
//! listening again is a new passive OPEN. What TCP knows of IP it learns
//! from IP: the facts of each datagram ride on it (`Datagram`), and the
//! sizes of a connection's pair, and the local address of an active OPEN
//! that names none, are IP's answers to `GET_MAXSIZES` and `GET_SRCADDR`
//! (RFC 1122 section 3.4), asked one at a time when a SYN reaches a record
//! in LISTEN and at an active OPEN (`ask`, `answered`); the SYN waits for
//! them. Nothing here costs more as the number of connections
//! grows: finding a record is a keyed hash (`index`); deadlines come from a
//! timer table (`timers`); the records with something for IP or for the
//! application wait in lists threaded through them (`rows::Fifo`), so a
//! step does work only for the records that have something to do.
//!
//! Binding a port with a backlog, and deciding which connection an
//! application gets, are the socket layer's, above this one.

pub mod index;
pub mod rows;
pub mod timers;
pub mod upper;

use fictionet_core::endpoints::{PortRange, Suitable, isn_hash, port_hash, select_port};
use fictionet_core::pool::Pool;
use fictionet_core::{
    Address, ChaCha20, Down, Holds, Ring, Room, SM, Source, Stream, Time, Up, Wake,
};

use fictionet_interface_datagrams as datagrams;
use fictionet_interface_streams as streams;

use fictionet_proto_tcp::segment::Decoded;

use crate::rules::{receiver_limit, reset_reply};
use crate::wire::{self, Reading};
use crate::{
    CallError, Changes, Datagram, Endpoint, IpRequest, IpUp, Leading, Mptcp, Outgoing, PROTOCOL,
    Parts, PathNotice, SendParams, Socket, SocketPair, State, Status, TcpConnection,
    TransportError, Upward, flags,
};

pub use index::{Bucket, Index};
use rows::{All, Cover, Fifo, Line, Told};
pub use rows::{Key, Listening, Row};
use timers::Wheel;
pub use upper::{Call, Command, Event, Fact, Notice, Opening, Query, Reply, opened};

/// The facts of a path a connection is made for (`TcpSpec.Host.configured`):
/// its family, `MMS_R` (a TCP segment includes its header, RFC 9293
/// section 3.7.1) and the path MTU, which includes the IP header.
#[derive(Clone, Copy, Debug)]
pub struct Path {
    /// Whether the path is IPv6.
    pub ipv6: bool,
    /// `MMS_R`.
    pub mms_r: u64,
    /// The path MTU.
    pub path_mtu: u64,
}

/// All of a host's memory, as one type: every place one connection keeps
/// something (the supertrait), and the host's own: the pool of records,
/// named by `Handle`, the index's buckets (a power of two of them; twice
/// the pool's slots keeps chains short), and the spare connection memory a
/// new record takes (`Parts`), one for each connection the host can hold
/// at once, which comes back when the record's slot does.
pub trait Memory: crate::Memory + Sized {
    /// A record's name: the slot's handle.
    type Handle: Copy;
    /// The pool of records.
    type Rows: Pool<Row<TcpConnection<Self>, Self::Handle>, Handle = Self::Handle>;
    /// The index's buckets.
    type Buckets: AsRef<[Bucket<Self::Handle>]> + AsMut<[Bucket<Self::Handle>]>;
    /// The places of spare connection memory.
    type Spare: AsRef<[Option<Parts<Self>>]> + AsMut<[Option<Parts<Self>>]>;
}

/// `config` with a path's facts in place of its own
/// (`TcpSpec.Host.configured`), or `None` when the path cannot carry a
/// segment.
const fn on_path(config: &crate::Config, path: &Path) -> Option<crate::Config> {
    if path.mms_r < 21 {
        return None;
    }
    let mut config = *config;
    config.ipv6 = path.ipv6;
    config.mms_r = path.mms_r;
    if config.local_mss > path.mms_r - 20 {
        config.local_mss = path.mms_r - 20;
    }
    config.path_mtu = path.path_mtu;
    Some(config)
}

/// The pair a segment from IP names, seen from this host: the addresses
/// of its IP header, `source` and `destination`, and the ports of its TCP
/// header, `decoded`.
pub const fn pair_of((source, destination): (&Address, &Address), decoded: &Decoded) -> SocketPair {
    SocketPair {
        local: Socket {
            address: *destination,
            port: decoded.fields.destination_port,
        },
        remote: Socket {
            address: *source,
            port: decoded.fields.source_port,
        },
    }
}

/// A connection's request for IP as IP takes it: a SEND of the segment's
/// packet; RCV.BUFF and RCV.USER, which the connection records with each
/// segment it sends (`Outgoing`), stay with TCP.
fn for_ip<M: crate::Memory>(request: crate::Request<M>) -> IpRequest<M> {
    match request {
        datagrams::Request::Send(send) => datagrams::Request::Send(send_for_ip(send)),
        datagrams::Request::Probe { send, mtu } => datagrams::Request::Probe {
            send: send_for_ip(send),
            mtu,
        },
        datagrams::Request::ProbeSucceeded {
            source,
            destination,
            tos,
            mtu,
        } => datagrams::Request::ProbeSucceeded {
            source,
            destination,
            tos,
            mtu,
        },
        datagrams::Request::PortUnreachable(p) => datagrams::Request::PortUnreachable(p),
        datagrams::Request::Query(query) => datagrams::Request::Query(query),
        datagrams::Request::SetTtl(ttl) => datagrams::Request::SetTtl(ttl),
        datagrams::Request::SetHopLimit(limit) => datagrams::Request::SetHopLimit(limit),
        datagrams::Request::Redirect {
            sender,
            destination,
            tos,
            gateway,
        } => datagrams::Request::Redirect {
            sender,
            destination,
            tos,
            gateway,
        },
        datagrams::Request::Install {
            address,
            anycast,
            preferred_lifetime,
            valid_lifetime,
        } => datagrams::Request::Install {
            address,
            anycast,
            preferred_lifetime,
            valid_lifetime,
        },
        datagrams::Request::Withdraw(address) => datagrams::Request::Withdraw(address),
    }
}

/// A connection's SEND as IP takes it: the segment's packet (`for_ip`).
fn send_for_ip<P>(send: datagrams::IpSend<Outgoing<P>, Leading>) -> datagrams::IpSend<P, Leading> {
    datagrams::IpSend {
        source: send.source,
        destination: send.destination,
        protocol: send.protocol,
        tos: send.tos,
        hop_limit: send.hop_limit,
        dont_fragment: send.dont_fragment,
        options: send.options,
        payload: send.payload.segment,
        receiver_limit: send.receiver_limit,
        initializing: send.initializing,
    }
}

/// The MPTCP options of a segment's octets `bytes` that decoded to
/// `decoded`: those of its option area, after the fixed header and up to
/// the data offset (RFC 9293 section 3.1).
fn mptcp_of(bytes: &[u8], decoded: &Decoded) -> Mptcp {
    let header_len = 4 * (decoded.fields.data_offset as usize);
    if (header_len < 20) | (header_len > bytes.len()) {
        return Mptcp::empty();
    }
    Mptcp::of_area(&bytes[20..header_len])
}

/// The number the `n` octets of `bytes` from `at` spell big-endian; the
/// caller has checked they are there.
fn big_endian(bytes: &[u8], at: usize, n: usize) -> u128 {
    let mut value: u128 = 0;
    let mut i = 0;
    while i < n {
        value = (value << 8) | u128::from(bytes[at + i]);
        i += 1;
    }
    value
}

/// RFC 9293 section 3.9.2.2, RFC 1122 section 3.2.2 and RFC 4443 section
/// 2.4 (b): the pair of the segment an ICMP error quotes, seen from this
/// host, which sent it: the addresses of the quoted IPv4 or IPv6 header
/// (RFC 791 section 3.1, RFC 8200 section 3) and the ports that begin the
/// quoted TCP header (RFC 9293 section 3.1). `None` when the quote is too
/// short to hold them or its version is neither.
fn quoted_pair(header: &[u8], quoted: &[u8]) -> Option<SocketPair> {
    if (header.is_empty()) | (quoted.len() < 4) {
        return None;
    }
    let version = header[0] >> 4;
    let (source, destination) = if version == 4 {
        if header.len() < 20 {
            return None;
        }
        (
            Address::v4(big_endian(header, 12, 4) as u32),
            Address::v4(big_endian(header, 16, 4) as u32),
        )
    } else if version == 6 {
        if header.len() < 40 {
            return None;
        }
        (
            Address::v6(big_endian(header, 8, 16)),
            Address::v6(big_endian(header, 24, 16)),
        )
    } else {
        return None;
    };
    Some(SocketPair {
        local: Socket {
            address: source,
            port: big_endian(quoted, 0, 2) as u16,
        },
        remote: Socket {
            address: destination,
            port: big_endian(quoted, 2, 2) as u16,
        },
    })
}

/// The reset `reset` from `source` to `destination` in a packet of
/// `packets`, after the IP option of `route` (`wire::sent`), and how many
/// of its octets lead as IP options; `None` when it has no encoding or the
/// pool no packet.
fn written_reset<M: crate::Memory>(
    packets: &mut M::Packets,
    ends: (&Address, &Address),
    reset: &crate::Segment<M::Packet>,
    route: &Option<crate::Route>,
) -> Option<(M::Packet, Leading)> {
    let fields = crate::rules::Header {
        source_port: reset.source_port,
        destination_port: reset.destination_port,
        sequence: reset.seq,
        acknowledgment: reset.ack,
        flags: reset.flags,
        window: reset.window,
        urgent: reset.urgent,
        options: reset.options,
    };
    // Room for the longest header and the route's option.
    let room = fictionet_proto_tcp::segment::HEADER_MAX + crate::types::route_len(route);
    let Some(packet) = fictionet_core::pool::Packets::take(packets, room) else {
        return None;
    };
    wire::sent(packet, room, ends, &fields, route)
}

/// Why an OPEN made no record (`Event::Refused`), counted
/// (`Tcp::refusals`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenError {
    /// The named local address is not one of this host's.
    AddressNotLocal,
    /// A passive OPEN named port 0: the local port is the caller's to
    /// choose.
    NoPort,
    /// The pair already has a connection, or its local endpoint a record
    /// in LISTEN.
    InUse,
    /// No ephemeral port is free for the remote.
    NoEphemeral,
    /// The pool has no free slot.
    NoRoom,
    /// RFC 9293 section 3.9.1.1: the remote is a group or directed
    /// broadcast address.
    BadRemote,
    /// IP has no source address for the remote, or the named one is of
    /// the other family.
    NoSource,
    /// The connection settings were refused.
    Refused,
    /// RFC 9293 section 3.4.3: the host is in its quiet time
    /// (`TcpSpec.Host.open`: `.error .resources`).
    Resources,
    /// An active OPEN named no remote socket (RFC 9293 section 3.10.1:
    /// "If active and the remote socket is unspecified, return "error:
    /// remote socket unspecified"").
    NoRemote,
}

impl OpenError {
    const fn index(self) -> usize {
        match self {
            Self::AddressNotLocal => 0,
            Self::NoPort => 1,
            Self::InUse => 2,
            Self::NoEphemeral => 3,
            Self::NoRoom => 4,
            Self::BadRemote => 5,
            Self::NoSource => 6,
            Self::Refused => 7,
            Self::Resources => 8,
            Self::NoRemote => 9,
        }
    }
}

/// A SEND's MPTCP options and the length of its octets; none for any
/// other call.
fn send_options(call: &Call) -> (Mptcp, u64) {
    match call {
        streams::Call::Send { count, params } => (params.mptcp, *count),
        _ => (Mptcp::empty(), 0),
    }
}

/// What a call or a settings call on a slot meets now (`Tcp::fate`).
#[derive(Clone, Copy)]
enum Fate {
    /// The slot names no record, or a retired one: "error: connection does
    /// not exist" (RFC 9293 section 3.10).
    Gone,
    /// Its record cannot take it now.
    Waits,
    /// Its record takes it.
    Takes,
}

/// The record an arriving segment reaches (`Tcp::route`).
#[derive(Clone, Copy)]
enum Reaches<H> {
    /// The TCB of its pair.
    Tcb(H),
    /// A record in LISTEN that awaits it.
    Listen(H),
    /// None: it is processed in CLOSED.
    Closed,
}

/// Who a `GET_SRCADDR` or `GET_MAXSIZES` handed to IP is for (RFC 1122
/// section 3.4), so IP's answer reaches it.
#[derive(Clone, Copy)]
enum Asker<H> {
    /// The record whose pair's sizes were asked.
    Row(H),
    /// The record waiting for a local address (`Tcp::opening`).
    Open,
    /// An application's question (`Tcp::question`).
    User,
    /// One the host forgot when it lost its memory (`Tcp::recover`): the
    /// answer is dropped.
    Gone,
}

/// How `Tcp::read_after` reads what a record owes the application.
#[derive(Clone, Copy)]
enum Look {
    /// Anew (`owes`).
    Owed,
    /// As the list of records to tell holds it.
    Queued,
}

/// Why the host discarded a segment or a report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    /// The destination is not one of this host's addresses.
    NotLocal,
    /// RFC 9293 section 3.10.7: an invalid envelope (a broadcast or
    /// multicast destination, an invalid source).
    Invalid,
    /// The connection had no room for the segment, or the pool no slot for
    /// a new connection; to TCP it is a segment lost on the way.
    Full,
    /// A reset for a closed port could not be queued: one waits.
    ReportWaiting,
    /// No connection matches an ICMP report or path MTU.
    NoConnection,
    /// A segment to a record in LISTEN that LISTEN ignores (RST, or
    /// neither SYN nor ACK).
    Ignored,
    /// A SYN whose path gives settings the connection refuses.
    Refused,
    /// Octets that do not decode as a segment (RFC 9293 section 3.1: a
    /// wrong checksum, a bad Data Offset, an illegal option length).
    Malformed,
}

impl DropReason {
    const fn index(self) -> usize {
        match self {
            Self::NotLocal => 0,
            Self::Invalid => 1,
            Self::Full => 2,
            Self::ReportWaiting => 3,
            Self::NoConnection => 4,
            Self::Ignored => 5,
            Self::Refused => 6,
            Self::Malformed => 7,
        }
    }
}

/// The host's settings: the RFCs leave each open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostConfig {
    /// Where an active OPEN to port 0 picks from, inside 1024..65535
    /// (RFC 6056 3.2).
    pub ephemeral_low: u16,
    /// Last ephemeral port, inclusive.
    pub ephemeral_high: u16,
    /// RFC 9293 section 3.10.7.1: answer a segment to a closed port with a
    /// reset.
    pub reset_closed: bool,
    /// The TTL of a reset for a closed port.
    pub ttl: u8,
    /// RFC 9293 section 3.4.3: the host starts after losing its memory of
    /// sequence numbers, so it keeps quiet for one MSL from time 0
    /// (`TcpSpec.HostRun.initial`: `quietUntil = some (seconds 120)`).
    pub recovery: bool,
    /// How the application learns how many octets are ready to read and
    /// how much room there is to write.
    pub readiness: Readiness,
}

/// How the application learns how many octets a connection has ready to
/// read (RFC 9293 3.9.1.3, RECEIVE's byte count) and how much room it has
/// to write (3.9.1.2, "a SEND later elicits some kind of SIGNAL").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Readiness {
    /// It is told: `Readable` when the octets ready rise, `Writable` when
    /// the room grows.
    Told,
    /// It reads both in place when it asks (`streams::InPlace::ready`,
    /// `streams::InPlace::room`), and is told neither: no such event is
    /// built.
    InPlace,
}

/// The memory a host is built on, all of it the caller's: one value of
/// each of the host's places (`Memory`).
pub struct Arenas<M: Memory> {
    /// The records.
    pub rows: M::Rows,
    /// The index's buckets.
    pub buckets: M::Buckets,
    /// The spare connection memory, every place holding one `Parts`.
    pub spare: M::Spare,
    /// The host's own packets, for the resets it sends for closed ports.
    pub packets: M::Packets,
}

/// The TCP host on the memory `M`: its records in the pool of rows, each
/// holding one connection, found through the buckets.
pub struct Tcp<M: Memory> {
    config: HostConfig,
    /// The host's own packets (`Arenas::packets`).
    packets: M::Packets,
    /// The settings every connection is made from; the path's own replace
    /// the family, `MMS_R` and path MTU (`TcpSpec.Host.configured`), and
    /// the pair's keyed hash the ISS offset.
    settings: crate::Config,
    rows: M::Rows,
    index: Index<M::Handle, M::Buckets>,
    /// Connection memory for new records.
    spare: Ring<Parts<M>, M::Spare>,
    timers: Wheel<M::Handle>,
    /// Records with requests for IP, each once, in turn.
    sending: Fifo<M::Handle>,
    /// Records with events for the application, each once, in turn.
    telling: Fifo<M::Handle>,
    /// Records that wait for IP's sizes of their pair (`GET_MAXSIZES`),
    /// each once, in turn.
    asking: Fifo<M::Handle>,
    /// Who the one `GET_SRCADDR` or `GET_MAXSIZES` handed to IP and not
    /// yet answered is for. IP answers its queries in order, one answer
    /// for each, so one at a time is asked and the answer goes to it.
    asked: Option<Asker<M::Handle>>,
    /// The record whose active OPEN named no local address, waiting for
    /// IP's `GET_SRCADDR` (RFC 9293 section 3.9.1.1, MUST-44). No command
    /// is taken while it waits.
    opening: Option<M::Handle>,
    /// An application's `GET_SRCADDR` or `GET_MAXSIZES`, waiting to be
    /// asked of IP.
    question: Option<Query>,
    /// Every record.
    all: All<M::Handle>,
    isn_key: [u8; 32],
    port_key: [u8; 32],
    /// RFC 6056 section 3.3.3: `next_ephemeral`.
    next_ephemeral: u32,
    /// The answer owed for the last command, built when it is pulled
    /// (`tell`), before any other event. No command is taken while it is
    /// owed.
    answer: Option<Answer<M::Handle, M::Buffer>>,
    /// The answer to the last query. No query is taken while it waits.
    reply: Option<Reply>,
    /// A call or a settings call on a slot, taken from a source that
    /// cannot show its items in place, which its record could not take
    /// yet, as its connection is to take it. No command is taken until it
    /// is.
    parked: Option<(M::Handle, crate::Command)>,
    /// The reset for a closed port, waiting for IP.
    report: Option<IpRequest<M>>,
    /// The reset goes before a connection's request.
    report_turn: bool,
    /// An application's advice waiting for IP (`ADVISE_DELIVPROB`).
    pending: Option<IpRequest<M>>,
    /// The connection the last segment reached (`route`), checked before
    /// use.
    located: Option<M::Handle>,
    /// RFC 9293 section 3.4.3: no segment is taken and no connection
    /// opened before this time (`TcpSpec.Host.quietUntil`).
    quiet_until: Option<u64>,
    /// The host's clock: the latest time a step was given, never moved
    /// back (`TcpSpec.Host.now`).
    now: u64,
    drops: [u64; 8],
    /// OPENs refused, by why (`OpenError::index`).
    refusals: [u64; 10],
}

/// RFC 9293 section 3.4.3: the quiet time, one MSL (`TcpSpec`: `seconds
/// 120`).
const QUIET: u64 = 120_000;

/// What `new` draws from its entropy: the ISN and port keys (32 octets
/// each), the index's two hash keys (8 each) and the first ephemeral
/// cursor (4).
const KEY_OCTETS: u64 = 32 + 32 + 8 + 8 + 4;

/// The MPTCP options from above were carried by a segment handed to IP:
/// options for the next segment are spent; others stay for the segments
/// they cover (`release`).
fn spend<C, H>(row: &mut Row<C, H>) {
    let cover = row.cover;
    if matches!(cover, Cover::Next) {
        row.mptcp_down = Mptcp::empty();
    }
}

/// Lets go of the MPTCP options from above once no segment can carry them
/// again: OPEN's once the connection is past its handshake (no longer in
/// LISTEN, SYN-SENT or SYN-RECEIVED), a SEND's once its first octet is
/// acknowledged (SND.UNA past it, RFC 9293 section 3.3.1).
fn release<M: crate::Memory, H>(row: &mut Row<TcpConnection<M>, H>, state: State) {
    if row.mptcp_down.is_empty() {
        return;
    }
    let done = match row.cover {
        Cover::Next => false,
        Cover::Syn => !matches!(state, State::Listen | State::SynSent | State::SynReceived),
        Cover::Octet(at) => row.engine.snd_una() > at,
    };
    if done {
        row.mptcp_down = Mptcp::empty();
    }
}

/// Whether the record `row`, whose connection is in `state`, owes the
/// application an event of the host's own: `Opened` once its connection
/// has finished its handshake, then, when the application is told of them
/// (`readiness`), `Readable` when its octets ready to read rise and
/// `Writable` when its room to write grows. What RECEIVE took and SEND
/// filled lowers the counts last told, so the next rise is told.
fn owes<M: crate::Memory, H>(
    row: &mut Row<TcpConnection<M>, H>,
    state: State,
    readiness: Readiness,
) -> bool {
    release(row, state);
    let told = row.told;
    let fact = !row.mptcp_up.is_empty() & !matches!(told, Told::Closed);
    fact | match told {
        Told::Waiting => {
            if opened(state) {
                row.told = Told::Due;
                true
            } else {
                false
            }
        }
        Told::Due => true,
        Told::Open => {
            if matches!(readiness, Readiness::InPlace) {
                return fact;
            }
            let ready = row.engine.ready();
            if ready < row.ready_told {
                row.ready_told = ready;
            }
            let room = row.engine.send_room();
            if room < row.room_told {
                row.room_told = room;
            }
            (ready > row.ready_told) | (room > row.room_told)
        }
        Told::Closed => false,
    }
}

/// The answer the host owes for its last command (`Tcp::answer`), built
/// when it is pulled (`answered`).
enum Answer<H, B> {
    /// The slot an OPEN or a LISTEN made (`Event::Named`).
    Named(H),
    /// An OPEN or a LISTEN that made no slot, its buffers back
    /// (`Event::Refused`).
    Refused(B, B),
    /// A call on a slot that names no record: "error: connection does not
    /// exist".
    Gone(H),
    /// STATUS's answer for the slot.
    Status(H, Status),
}

/// The event the answer `answer` is.
fn answered<H, B>(
    answer: Answer<H, B>,
) -> streams::Event<H, SocketPair, B, Status, Fact, CallError> {
    match answer {
        Answer::Named(slot) => streams::Event::Named { slot },
        Answer::Refused(receive, send) => streams::Event::Refused { receive, send },
        Answer::Gone(slot) => streams::Event::Stream {
            slot,
            notice: streams::Notice::Refused(CallError::ConnectionDoesNotExist),
        },
        Answer::Status(slot, info) => streams::Event::Status { slot, info },
    }
}

/// Who an event a record gives comes from (`event_of`): the host, which
/// leaves the connection as it was, or the connection's own notices; or
/// that the record had none to give.
#[derive(Clone, Copy)]
enum Origin {
    Host,
    Connection,
    Nothing,
}

/// The next event of the record `row` on `slot`, written into `out`: the
/// host's own first (`Opened`, and `Readable` and `Writable` when the
/// application is told of them, `readiness`), then its connection's
/// notices in their order, the buffers given back (`Closed`) last of all.
/// `out` is left as it is when there is none. Written in place: an event
/// is large, and each move of it a copy.
fn event_of<M: crate::Memory, H: Copy>(
    row: &mut Row<TcpConnection<M>, H>,
    slot: H,
    readiness: Readiness,
    out: &mut Option<streams::Event<H, SocketPair, M::Buffer, Status, Fact, CallError>>,
) -> Origin {
    let told = row.told;
    if matches!(told, Told::Due) {
        row.told = Told::Open;
        row.room_told = row.engine.send_room();
        if let Key::Pair(peer) = row.key {
            *out = Some(streams::Event::Opened { slot, peer });
            return Origin::Host;
        }
    }
    let told = row.told;
    if !row.mptcp_up.is_empty() & !matches!(told, Told::Closed) {
        let options = row.mptcp_up;
        row.mptcp_up = Mptcp::empty();
        let notice = streams::Notice::Report(Fact::Mptcp(options));
        *out = Some(streams::Event::Stream { slot, notice });
        return Origin::Host;
    }
    if matches!(told, Told::Open) & matches!(readiness, Readiness::Told) {
        let ready = row.engine.ready();
        if ready > row.ready_told {
            row.ready_told = ready;
            let notice = streams::Notice::Readable { ready };
            *out = Some(streams::Event::Stream { slot, notice });
            return Origin::Host;
        }
        let room = row.engine.send_room();
        if room > row.room_told {
            row.room_told = room;
            let room = room as usize;
            *out = Some(streams::Event::Writable { slot, room });
            return Origin::Host;
        }
    }
    match Source::<Up<crate::Event<M>>>::next(&mut row.engine) {
        Some(Up(event)) => connection_event(row, slot, event, out),
        None => return Origin::Nothing,
    }
    Origin::Connection
}

/// The connection's event `event` as the record `row` on `slot` tells it,
/// written into `out`: its reports and refused calls, and its buffers back
/// (`Closed`, or `Refused` when its OPEN took none), told as `Closed`, the
/// record's last event. The connection names no slot and tells no other.
fn connection_event<M: crate::Memory, H: Copy>(
    row: &mut Row<TcpConnection<M>, H>,
    slot: H,
    event: crate::Event<M>,
    out: &mut Option<streams::Event<H, SocketPair, M::Buffer, Status, Fact, CallError>>,
) {
    match event {
        streams::Event::Stream { notice, .. } => {
            let notice = match notice {
                streams::Notice::Report(report) => streams::Notice::Report(Fact::Report(report)),
                streams::Notice::Refused(error) => streams::Notice::Refused(error),
                streams::Notice::Readable { ready } => streams::Notice::Readable { ready },
            };
            *out = Some(streams::Event::Stream { slot, notice });
        }
        streams::Event::Closed { receive, send, .. } => {
            row.told = Told::Closed;
            *out = Some(streams::Event::Closed {
                slot,
                receive,
                send,
            });
        }
        streams::Event::Refused { receive, send } => {
            row.told = Told::Closed;
            *out = Some(streams::Event::Closed {
                slot,
                receive,
                send,
            });
        }
        streams::Event::Status { info, .. } => {
            *out = Some(streams::Event::Status { slot, info });
        }
        streams::Event::Opened { peer, .. } => {
            *out = Some(streams::Event::Opened { slot, peer });
        }
        streams::Event::Named { .. } => {}
        streams::Event::Writable { room, .. } => {
            *out = Some(streams::Event::Writable { slot, room });
        }
    }
}

/// RFC 9293 section 3.9.1.5: STATUS's answer for the record `row`, or
/// `None` once it is retired.
fn status_of<M: crate::Memory, H>(row: &Row<TcpConnection<M>, H>) -> Option<Status> {
    if row.retired {
        return None;
    }
    Some(row.engine.status_info())
}

/// The pair of the record `row`, when it is keyed on one.
fn pair_key<C, H>(row: &Row<C, H>) -> Option<SocketPair> {
    let key = row.key;
    match key {
        Key::Pair(pair) => Some(pair),
        Key::Listen(_) => None,
    }
}

/// The pair of the record `row`, when its connection waits for IP's
/// answer to a query about it (`TcpConnection::needs_sizes`).
fn waiting_pair<M: crate::Memory, H>(row: &Row<TcpConnection<M>, H>) -> Option<SocketPair> {
    if !row.engine.needs_sizes() {
        return None;
    }
    pair_key(row)
}

/// RFC 9293 section 3.10.7.4: what a connection with `key`, made by a
/// passive OPEN on `origin`, listens on again once it is back in LISTEN;
/// nothing while it holds the SYN that made it (`parked`), which it takes
/// once IP's sizes for its pair come.
const fn relisten_on(
    key: &Key,
    origin: &Option<Listening>,
    state: State,
    parked: bool,
) -> Option<Listening> {
    let connection = match key {
        Key::Pair(_) => true,
        Key::Listen(_) => false,
    };
    if connection & matches!(state, State::Listen) & !parked {
        *origin
    } else {
        None
    }
}

/// Whether a record's place in the timer table, `timer`, can stay for the
/// deadline `wake`: it is not later than the deadline. A place that comes
/// before the deadline is checked then (`Tcp::service`).
const fn keeps<H>(timer: &Option<rows::Timer<H>>, wake: Option<u64>) -> bool {
    match timer {
        Some(t) => match wake {
            Some(at) => t.at <= at,
            None => true,
        },
        None => wake.is_none(),
    }
}

/// A deadline read where it lies.
const fn copied(deadline: &Option<u64>) -> Option<u64> {
    match deadline {
        Some(at) => Some(*at),
        None => None,
    }
}

/// Whether a deadline has come at `now`.
const fn due_at(deadline: Option<u64>, now: Time) -> bool {
    match deadline {
        Some(at) => at <= now.0,
        None => false,
    }
}

/// The deadline in milliseconds a wake asks for.
const fn deadline(wake: Option<Time>) -> Option<u64> {
    match wake {
        Some(t) => Some(t.0),
        None => None,
    }
}

/// The endpoint an active OPEN asks for on `local`, with the remote it is
/// to: RFC 6056 section 2.2's five-tuple without the protocol.
#[derive(Clone, Copy)]
pub struct Outbound {
    local: Address,
    remote: Socket,
}

impl<M: Memory> Tcp<M> {
    /// A host with no records, on the caller's memory, its secret keys
    /// drawn from `entropy` (RFC 6528 section 3, RFC 6056 section 3.3.3),
    /// or `None` when the settings are not valid: the ephemeral range must
    /// lie in 1024..65535 and be ordered, the connection settings must be
    /// ones every connection takes whatever its path, the buckets must be a
    /// power of two of them, and `entropy` must have the keys' octets left.
    /// Nothing is drawn from `entropy` unless all of it can be.
    pub fn new(
        config: HostConfig,
        settings: crate::Config,
        memory: Arenas<M>,
        entropy: &mut Stream,
    ) -> Option<Self> {
        if config.ephemeral_low < 1024 {
            return None;
        }
        if config.ephemeral_low > config.ephemeral_high {
            return None;
        }
        if !TcpConnection::<M>::admits(&settings) {
            return None;
        }
        if !memory.buckets.as_ref().len().is_power_of_two() {
            return None;
        }
        if !entropy.can_draw(KEY_OCTETS) {
            return None;
        }
        let mut isn_key = [0u8; 32];
        entropy.fill(&mut isn_key);
        let mut port_key = [0u8; 32];
        entropy.fill(&mut port_key);
        let k0 = entropy.random_u64();
        let k1 = entropy.random_u64();
        let Some(index) = Index::new(memory.buckets, k0, k1) else {
            return None;
        };
        let next_ephemeral = entropy.random_u32();
        Some(Self {
            config,
            settings,
            rows: memory.rows,
            spare: Ring::filled(memory.spare),
            packets: memory.packets,
            index,
            timers: Wheel::new(),
            sending: Fifo::new(Line::Sending),
            telling: Fifo::new(Line::Telling),
            asking: Fifo::new(Line::Asking),
            asked: None,
            opening: None,
            question: None,
            all: All::new(),
            isn_key,
            port_key,
            next_ephemeral,
            answer: None,
            reply: None,
            parked: None,
            report: None,
            report_turn: false,
            pending: None,
            located: None,
            quiet_until: if config.recovery { Some(QUIET) } else { None },
            now: 0,
            drops: [0; 8],
            refusals: [0; 10],
        })
    }

    /// Moves the host's clock to `now` if that is later, and gives the
    /// clock: every step runs at the latest time it was given
    /// (`TcpSpec.HostStep.advance`), never earlier.
    fn advance(&mut self, now: Time) -> Time {
        if now.0 > self.now {
            self.now = now.0;
        }
        Time(self.now)
    }

    /// How many discards were counted under `reason`, modulo 2^64.
    pub const fn drops(&self, reason: DropReason) -> u64 {
        self.drops[reason.index()]
    }

    const fn drop(&mut self, reason: DropReason) {
        let at = reason.index();
        self.drops[at] = self.drops[at].wrapping_add(1);
    }

    /// How many OPENs were refused under `reason`, modulo 2^64.
    pub const fn refusals(&self, reason: OpenError) -> u64 {
        self.refusals[reason.index()]
    }

    /// Counts an OPEN refused under `reason`.
    const fn refuse(&mut self, reason: OpenError) {
        let at = reason.index();
        self.refusals[at] = self.refusals[at].wrapping_add(1);
    }

    /// How many records the host holds, in LISTEN, live, or closed with
    /// something not yet taken.
    pub const fn records(&self) -> usize {
        self.all.count()
    }

    /// The state of the record `slot`.
    pub fn state(&self, slot: &M::Handle) -> Option<State> {
        match self.rows.get(slot) {
            Some(row) => Some(row.engine.state()),
            None => None,
        }
    }

    /// The socket pair of the connection `slot`; `None` for a record in
    /// LISTEN or one that is gone.
    pub fn pair(&self, slot: &M::Handle) -> Option<SocketPair> {
        match self.rows.get(slot) {
            Some(row) => match row.key {
                Key::Pair(pair) => Some(pair),
                Key::Listen(_) => None,
            },
            None => None,
        }
    }

    /// RFC 9293 section 3.9.1.3: the received octets of the record `slot`
    /// ready for the application, where they lie
    /// (`TcpConnection::readable`); empty for a slot with no record. The
    /// application says how many it took with a RECEIVE call
    /// (`Call::Receive`) on the slot.
    pub fn readable(&self, slot: &M::Handle) -> (&[u8], &[u8]) {
        match self.rows.get(slot) {
            Some(row) => row.engine.readable(),
            None => (&[], &[]),
        }
    }

    /// The first run of the received octets of the record `slot` ready for
    /// the application, to read and change in place
    /// (`TcpConnection::readable_front_mut`); `None` for a slot with no
    /// record or nothing ready. As with `readable`, a RECEIVE says how many
    /// were taken.
    pub fn readable_front_mut(&mut self, slot: &M::Handle) -> Option<&mut [u8]> {
        match self.rows.get_mut(slot) {
            Some(row) => row.engine.readable_front_mut(),
            None => None,
        }
    }

    /// The connection of the record `slot`, to read its state, windows and
    /// buffers; `None` for a slot with no record.
    pub fn connection(&self, slot: &M::Handle) -> Option<&TcpConnection<M>> {
        match self.rows.get(slot) {
            Some(row) => Some(&row.engine),
            None => None,
        }
    }

    /// The live connection on `pair`.
    pub fn find(&self, pair: &SocketPair) -> Option<M::Handle> {
        self.index.find_pair(&self.rows, pair)
    }

    /// The ephemeral range (RFC 6056 section 3.2).
    const fn ephemeral_ports(&self) -> PortRange {
        PortRange {
            low: self.config.ephemeral_low,
            high: self.config.ephemeral_high,
        }
    }

    /// The path facts for a pair from IP's `GET_MAXSIZES` answer `MMS_R`
    /// and `MMS_S` (RFC 1122 section 3.4): the path MTU is `MMS_S` with the
    /// IP header (RFC 1122 section 3.3.3).
    const fn path(pair: &SocketPair, receive: usize, send: usize) -> Path {
        let ipv6 = !pair.local.address.is_v4();
        let header: u64 = if ipv6 { 40 } else { 20 };
        Path {
            ipv6,
            mms_r: receive as u64,
            path_mtu: (send as u64).saturating_add(header),
        }
    }

    /// The path facts a connection on `pair` starts with, before IP's
    /// sizes for it come: its family, and the host's settings' `MMS_R` and
    /// path MTU.
    const fn configured(&self, pair: &SocketPair) -> Path {
        Path {
            ipv6: !pair.local.address.is_v4(),
            mms_r: self.settings.mms_r,
            path_mtu: self.settings.path_mtu,
        }
    }

    /// RFC 6528 section 3: `F()` of the pair under the host's ISN key.
    fn iss_offset(&self, pair: &SocketPair) -> u32 {
        isn_hash(
            &ChaCha20,
            &self.isn_key,
            &pair.local.address,
            pair.local.port,
            &pair.remote.address,
            pair.remote.port,
        )
    }

    // ---- Records.

    /// Puts a new record in the pool, the index and the list of all
    /// records, or gives the engine back when the pool has no slot.
    fn insert(
        &mut self,
        engine: TcpConnection<M>,
        key: Key,
        origin: Option<Listening>,
    ) -> Option<M::Handle> {
        let id = match self.rows.take(Row::new(engine, key, origin)) {
            Ok(id) => id,
            Err(row) => {
                let _ = self.spare.push(row.engine.into_parts());
                return None;
            }
        };
        self.index.link(&mut self.rows, id);
        self.all.link(&mut self.rows, id);
        Some(id)
    }

    /// Reads the record `id` after its connection moved: queues it for IP
    /// and for the application, keeps its deadline, returns it to LISTEN
    /// when a reset sent a passively opened connection back there (RFC 9293
    /// section 3.10.7.4), retires it once it is closed, and gives its slot
    /// back once it is retired and holds nothing (`TcpSpec.Host.collect`).
    fn after(&mut self, id: M::Handle) {
        self.read_after(id, Look::Owed);
    }

    /// `after`, reading what the record owes the application (`owes`) as
    /// `look` says: anew, or as the list of records to tell holds it,
    /// after a step that changes nothing `owes` reads (a hand-off to IP).
    /// Every step that can change it reads it anew, and a record that owes
    /// anything is in that list.
    fn read_after(&mut self, id: M::Handle, look: Look) {
        let readiness = self.config.readiness;
        let (state, sends, tells, wake, retired, relisten, queued, timed) =
            match self.rows.get_mut(&id) {
                Some(row) => {
                    let state = row.engine.state();
                    let relisten = relisten_on(&row.key, &row.origin, state, row.engine.parked());
                    let wake = deadline(row.engine.wake());
                    // The deadline the table holds is already this one: the
                    // usual case, after a step that moved no timer.
                    let timed = keeps(&row.timer, wake);
                    row.deadline = wake;
                    let owed = match look {
                        Look::Owed => owes(row, state, readiness),
                        Look::Queued => row.telling,
                    };
                    (
                        state,
                        Holds::<Down<crate::Request<M>>>::holds(&row.engine) | row.asking,
                        Holds::<Up<crate::Event<M>>>::holds(&row.engine) | owed,
                        wake,
                        row.retired,
                        relisten,
                        (row.sending, row.telling),
                        timed,
                    )
                }
                None => return,
            };
        if sends & !queued.0 {
            self.sending.push(&mut self.rows, id);
        }
        if tells & !queued.1 {
            self.telling.push(&mut self.rows, id);
        }
        if retired {
            if !sends & !tells {
                self.collect(id);
            }
            return;
        }
        if matches!(state, State::Closed) {
            self.retire(id);
            if !sends & !tells {
                self.collect(id);
            }
            return;
        }
        if let Some(origin) = relisten {
            self.relisten(id, origin);
        }
        if !timed {
            self.timers.arm(&mut self.rows, id, wake);
        }
    }

    /// Reads the record `id` after it told an event of the host's own, or
    /// nothing, which left its connection as `after` last read it: it is
    /// queued again for the application if it has more to tell, and its
    /// slot goes back once it is retired and holds nothing.
    fn retell(&mut self, id: M::Handle) {
        let readiness = self.config.readiness;
        let (sends, tells, retired) = match self.rows.get_mut(&id) {
            Some(row) => {
                let state = row.engine.state();
                let owed = owes(row, state, readiness);
                (
                    Holds::<Down<crate::Request<M>>>::holds(&row.engine),
                    Holds::<Up<crate::Event<M>>>::holds(&row.engine) | owed,
                    row.retired,
                )
            }
            None => return,
        };
        if tells {
            self.telling.push(&mut self.rows, id);
        }
        if retired & !sends & !tells {
            self.collect(id);
        }
    }

    /// The connection `id` is closed: no segment reaches it any more
    /// (RFC 9293 section 3.10.7.1: "If the state is CLOSED (i.e., TCB does
    /// not exist)"), and it keeps no deadline.
    fn retire(&mut self, id: M::Handle) {
        self.index.unlink(&mut self.rows, id);
        self.timers.disarm(&mut self.rows, id);
        if let Some(row) = self.rows.get_mut(&id) {
            row.retired = true;
        }
    }

    /// RFC 9293 section 3.10.7.4: the passively opened connection `id` is
    /// back in LISTEN on `origin`.
    fn relisten(&mut self, id: M::Handle, origin: Listening) {
        self.index.unlink(&mut self.rows, id);
        if let Some(row) = self.rows.get_mut(&id) {
            row.key = Key::Listen(origin);
        }
        self.index.link(&mut self.rows, id);
    }

    /// Gives the slot of the retired record `id` back to the pool.
    // Kept out of line: the removed row holds the whole engine, and a
    // caller that inlined it would carry that frame on every call.
    #[inline(never)]
    fn collect(&mut self, id: M::Handle) {
        self.index.unlink(&mut self.rows, id);
        self.timers.disarm(&mut self.rows, id);
        self.all.unlink(&mut self.rows, id);
        self.give_back(id);
    }

    /// Gives the slot of the record `id` back to the pool, and its
    /// connection's memory back to the spare memory.
    fn give_back(&mut self, id: M::Handle) {
        if let Some(row) = self.rows.give(id) {
            let _ = self.spare.push(row.engine.into_parts());
        }
    }

    /// A closed connection for `path`, with `iss_offset` the keyed part of
    /// its ISS (RFC 6528 section 3), on spare memory; with no path, on the
    /// settings' own. `NoRoom` when no spare memory is left, `Refused` when
    /// the settings are refused on that path or do not fit the memory.
    fn make(
        &mut self,
        path: Option<&Path>,
        iss_offset: u32,
    ) -> Result<TcpConnection<M>, OpenError> {
        let mut config = match path {
            Some(path) => match on_path(&self.settings, path) {
                Some(config) => config,
                None => return Err(OpenError::Refused),
            },
            None => self.settings,
        };
        config.iss_offset = iss_offset;
        let Some(parts) = self.spare.pop() else {
            return Err(OpenError::NoRoom);
        };
        match TcpConnection::new(config, parts) {
            Ok(engine) => Ok(engine),
            Err(parts) => {
                let _ = self.spare.push(parts);
                Err(OpenError::Refused)
            }
        }
    }

    // ---- Stepping one connection.

    /// Whether the deadline of `id` has come at `now`.
    fn due(&self, id: &M::Handle, now: Time) -> bool {
        match self.rows.get(id) {
            Some(row) => due_at(row.deadline, now),
            None => false,
        }
    }

    /// Steps the connection `id` with no input: its timers and its own
    /// work, as far as one step of it goes.
    fn tick(&mut self, id: M::Handle, now: Time) {
        let mut none = One(None);
        if let Some(row) = self.rows.get_mut(&id) {
            let _ = SM::<Up<IpUp<M>>>::step(&mut row.engine, now, &mut none);
        }
        self.after(id);
    }

    /// Steps the connection `id` with no input until its deadline has not
    /// come, so an input routed to it next finds its timers serviced up to
    /// `now` (`TcpSpec.Clock`'s `rest` or `stall`).
    fn serve(&mut self, id: M::Handle, now: Time) {
        while self.due(&id, now) {
            self.timers.disarm(&mut self.rows, id);
            self.tick(id, now);
        }
    }

    /// Steps the connection `id` from below with `input`, its timers
    /// serviced first; answers whether the input was taken.
    #[inline(always)]
    fn below(&mut self, id: M::Handle, now: Time, input: IpUp<M>, reading: &Reading) -> bool {
        let mut one = Some(input);
        // Usually no deadline has come: one lookup checks and steps.
        let waiting = match self.rows.get_mut(&id) {
            Some(row) => {
                let waiting = due_at(row.deadline, now);
                if !waiting {
                    let _ = row.engine.step_read(now, &mut one, reading);
                }
                waiting
            }
            None => false,
        };
        if waiting {
            self.serve(id, now);
            if let Some(row) = self.rows.get_mut(&id) {
                let _ = row.engine.step_read(now, &mut one, reading);
            }
        }
        self.after(id);
        one.is_none()
    }

    /// Steps the record `id` from above with `call`, its timers serviced
    /// first, and reads it after (`after`); gives the call back when the
    /// record did not take it.
    fn above<C>(&mut self, id: M::Handle, now: Time, command: C) -> Option<C>
    where
        TcpConnection<M>: SM<Down<C>>,
    {
        let mut one = One(Some(Down(command)));
        let waiting = match self.rows.get_mut(&id) {
            Some(row) => {
                let waiting = due_at(row.deadline, now);
                if !waiting {
                    let _ = SM::<Down<C>>::step(&mut row.engine, now, &mut one);
                }
                waiting
            }
            None => false,
        };
        if waiting {
            self.serve(id, now);
            if let Some(row) = self.rows.get_mut(&id) {
                let _ = SM::<Down<C>>::step(&mut row.engine, now, &mut one);
            }
        }
        self.after(id);
        match one.0 {
            Some(Down(back)) => Some(back),
            None => None,
        }
    }

    /// Puts the record `id`, whose place in the timer table came before its
    /// deadline, at its deadline.
    fn replace(&mut self, id: M::Handle) {
        let at = self.deadline_of(&id);
        self.timers.arm(&mut self.rows, id, at);
    }

    /// The deadline of the record `id`, as last read.
    fn deadline_of(&self, id: &M::Handle) -> Option<u64> {
        match self.rows.get(id) {
            Some(row) => copied(&row.deadline),
            None => None,
        }
    }

    /// RFC 9293 section 3.10.8: every connection whose deadline has come,
    /// taken from the timer table, services its timers and its own work.
    /// One connection cannot postpone another's.
    fn service(&mut self, now: Time) -> bool {
        let mut did = false;
        loop {
            match self.timers.due(&mut self.rows, now.0) {
                Some(id) => {
                    if self.due(&id, now) {
                        self.tick(id, now);
                        did = true;
                    } else {
                        // The deadline moved later after the place was
                        // set: the place moves to it.
                        self.replace(id);
                    }
                }
                None => return did,
            }
        }
    }

    // ---- To IP.

    /// One hand-off of the request for IP of the connection `id`, moved
    /// into `out`, its MPTCP options from above written in (`stamp`):
    /// whether it held one. The record goes to the back of the list again
    /// when it holds more.
    fn hand_request(&mut self, id: M::Handle, out: &mut Option<IpRequest<M>>) -> bool {
        let handed = match self.rows.get_mut(&id) {
            Some(row) => {
                if let Key::Listen(_) = row.key {
                    return false;
                }
                // The segment carries the record's MPTCP options from
                // above when they are given for it, and options for the
                // next segment are spent.
                let held = row.mptcp_down;
                match row.engine.pull(&held, row.cover) {
                    Some((request, carried)) => {
                        if carried {
                            spend(row);
                        }
                        *out = Some(for_ip::<M>(request));
                        true
                    }
                    None => false,
                }
            }
            None => false,
        };
        if handed {
            self.read_after(id, Look::Queued);
        }
        handed
    }

    /// The reset for a closed port, handed off into `out`: the reset goes
    /// after a connection's request next.
    fn hand_report(&mut self, out: &mut Option<IpRequest<M>>) {
        self.report_turn = false;
        *out = self.report.take();
    }

    /// One hand-off to IP (`Source<IpRequest>`), the item moved into `out`.
    /// An application's advice goes first; then the reset for a closed port
    /// and the connections' requests take turns; the connections take turns
    /// one request at a time (the scheduling point), and each connection's
    /// requests stay in its order.
    fn hand(&mut self, out: &mut Option<IpRequest<M>>) {
        if let Some(advice) = self.pending.take() {
            *out = Some(advice);
            return;
        }
        if self.asks() {
            if let Some(query) = self.ask() {
                *out = Some(datagrams::Request::Query(query));
                return;
            }
        }
        let report_first = self.report_turn | self.sending.is_empty();
        if report_first & self.report.is_some() {
            return self.hand_report(out);
        }
        self.hand_rows(out);
    }

    /// The records queued for IP in turn: the first that holds a request
    /// hands one off, else the reset for a closed port, if one waits. A
    /// record that holds none leaves the list.
    fn hand_rows(&mut self, out: &mut Option<IpRequest<M>>) {
        while let Some(id) = self.sending.pop(&mut self.rows) {
            if self.hand_request(id, out) {
                self.report_turn = true;
                return;
            }
            // It held nothing: it may now be collectable.
            self.read_after(id, Look::Queued);
        }
        if self.report.is_some() {
            self.hand_report(out);
        }
    }

    // ---- To the application.

    /// The answer to the last command, else the next event of the records
    /// in turn, one event each.
    fn tell(&mut self, out: &mut Option<Event<M>>) {
        if let Some(answer) = self.answer.take() {
            *out = Some(answered(answer));
            return;
        }
        let readiness = self.config.readiness;
        while out.is_none() {
            let Some(id) = self.telling.pop(&mut self.rows) else {
                return;
            };
            let (origin, gone) = match self.rows.get_mut(&id) {
                Some(row) => {
                    let origin = event_of(row, id, readiness, out);
                    // A record with nothing to tell waits for no telling:
                    // nothing was owed (`event_of` looked at each event
                    // `owes` counts) and its connection held no notice. Its
                    // slot goes back once it is retired and holds nothing
                    // for IP either.
                    let gone = matches!(origin, Origin::Nothing)
                        & row.retired
                        & !Holds::<Down<crate::Request<M>>>::holds(&row.engine);
                    (origin, gone)
                }
                None => (Origin::Nothing, false),
            };
            match origin {
                Origin::Connection => self.after(id),
                Origin::Host => self.retell(id),
                Origin::Nothing => {
                    if gone {
                        self.collect(id);
                    }
                }
            }
        }
    }

    // ---- From IP.

    /// RFC 9293 section 3.10.7.1: the reset for a segment that reached no
    /// connection and no record in LISTEN, processed in CLOSED, in a packet
    /// of the host's pool, after the IP option of the arrival's return
    /// route (RFC 9293 section 3.9.2.1).
    fn closed(&mut self, d: Datagram<M>, decoded: &Decoded) {
        if !self.config.reset_closed {
            return;
        }
        let (source, destination) = d.ends();
        let read = wire::segment_of(d.packet, d.start, d.end, decoded);
        let Some(reset) = reset_reply(&read) else {
            return;
        };
        if self.report.is_some() {
            return self.drop(DropReason::ReportWaiting);
        }
        // IP hands up the options in place (`Datagram::options`); the return
        // route of a completed source route is not read from them.
        let route = None;
        let Some((segment, leading)) =
            written_reset::<M>(&mut self.packets, (&destination, &source), &reset, &route)
        else {
            return;
        };
        let ipv6 = !destination.is_v4();
        let datagram = datagrams::IpSend {
            source: destination,
            destination: source,
            protocol: PROTOCOL,
            tos: 0,
            hop_limit: Some(self.config.ttl),
            dont_fragment: true,
            options: leading,
            payload: segment,
            receiver_limit: Some(receiver_limit(ipv6, None)),
            initializing: false,
        };
        self.report = Some(datagrams::Request::Send(datagram));
    }

    /// RFC 9293 section 3.10.7.2: a segment to the record `id` in LISTEN.
    /// A reset is ignored; an acknowledgment is answered with
    /// `<SEQ=SEG.ACK><CTL=RST>`, the reset CLOSED gives it; a SYN makes the
    /// record the connection on the segment's pair, its unspecified fields
    /// filled in from the segment and its path's facts from the pair's
    /// path, and the record processes it; anything else is dropped.
    fn listening(&mut self, id: M::Handle, d: Datagram<M>, decoded: &Decoded) {
        let bits = decoded.fields.flags;
        if bits & flags::RST != 0 {
            return self.drop(DropReason::Ignored);
        }
        if bits & flags::ACK != 0 {
            return self.closed(d, decoded);
        }
        if bits & flags::SYN == 0 {
            return self.drop(DropReason::Ignored);
        }
        let (source, destination) = d.ends();
        let pair = pair_of((&source, &destination), decoded);
        let parked = match self.rows.get_mut(&id) {
            Some(row) => row.engine.park(d),
            None => false,
        };
        if !parked {
            return self.drop(DropReason::Full);
        }
        // The record is the connection on the SYN's pair from now on; it
        // takes the SYN once IP's sizes for the pair have come (`sized`).
        self.index.unlink(&mut self.rows, id);
        if let Some(row) = self.rows.get_mut(&id) {
            if let Key::Listen(l) = row.key {
                row.origin = Some(l);
            }
            row.key = Key::Pair(pair);
        }
        self.index.link(&mut self.rows, id);
        self.asking.push(&mut self.rows, id);
    }

    /// IP's sizes for the pair of the record `id` (`GET_MAXSIZES`'s `MMS_R`
    /// and `MMS_S`, RFC 1122 section 3.4), which it waited for: a record
    /// that a SYN reached in LISTEN takes the path's facts (RFC 9293 section
    /// 3.10.7.2, `TcpSpec.Host.configured`) and the SYN, or drops it and
    /// listens again when the settings are refused on the path; an active
    /// OPEN's connection takes them and sends its SYN.
    fn sized(&mut self, now: Time, id: M::Handle, receive: usize, send: usize) {
        let Some(pair) = self.keyed_on(&id) else {
            return;
        };
        let path = Self::path(&pair, receive, send);
        let offset = self.iss_offset(&pair);
        let config = match on_path(&self.settings, &path) {
            Some(mut config) => {
                config.iss_offset = offset;
                Some(config)
            }
            None => None,
        };
        let syn = match self.rows.get_mut(&id) {
            Some(row) => row.engine.unpark(),
            None => None,
        };
        match syn {
            Some(d) => self.take_parked(now, id, d, config),
            None => {
                if let Some(row) = self.rows.get_mut(&id) {
                    row.engine.sized(now, config, pair.local);
                }
                self.after(id);
            }
        }
    }

    /// The SYN `d` that reached the record `id` in LISTEN, taken on the
    /// path's settings `config`, or dropped when they are refused.
    fn take_parked(
        &mut self,
        now: Time,
        id: M::Handle,
        d: Datagram<M>,
        config: Option<crate::Config>,
    ) {
        let taken = match (self.rows.get_mut(&id), config) {
            (Some(row), Some(config)) => row.engine.take_path(&config),
            _ => false,
        };
        let arrival = if taken {
            let (source, destination) = d.ends();
            match wire::decode(&source, &destination, d.bytes()) {
                Ok(decoded) => Some(wire::arrival::<M>(&d, decoded, source, destination)),
                Err(_) => None,
            }
        } else {
            None
        };
        match arrival {
            Some(arrival) => self.segment_to(id, now, d, arrival),
            None => {
                self.drop(DropReason::Refused);
                self.after(id);
            }
        }
    }

    /// Steps the record `id` with a segment from IP. Its MPTCP options, if
    /// it carries any, are held to be told above with it (`Fact::Mptcp`); a
    /// segment whose options find the record still holding others not yet
    /// told is dropped, as one with no room is: to TCP it is a segment lost
    /// on the way.
    #[inline(always)]
    fn segment_to(&mut self, id: M::Handle, now: Time, d: Datagram<M>, arrival: wire::Arrival) {
        let mptcp = mptcp_of(d.bytes(), &arrival.decoded);
        let options = if mptcp.is_empty() {
            None
        } else {
            if !self.fact_room(&id) {
                return self.drop(DropReason::Full);
            }
            Some(mptcp)
        };
        let input = datagrams::Up::Upward(Upward::Transport {
            protocol: PROTOCOL,
            d,
        });
        if !self.below(id, now, input, &Reading::Segment(arrival)) {
            return self.drop(DropReason::Full);
        }
        if let Some(options) = options {
            self.hold_fact(id, options);
        }
    }

    /// The pair the record `id` is keyed on, when it is a connection's.
    fn keyed_on(&self, id: &M::Handle) -> Option<SocketPair> {
        match self.rows.get(id) {
            Some(row) => pair_key(row),
            None => None,
        }
    }

    /// The pair of the record `id`, when its connection waits for IP's
    /// answer to a query about it.
    fn waiting_on(&self, id: &M::Handle) -> Option<SocketPair> {
        match self.rows.get(id) {
            Some(row) => waiting_pair(row),
            None => None,
        }
    }

    /// Whether the record `id` holds the SYN that reached it in LISTEN,
    /// waiting for IP's sizes of its pair.
    fn parked(&self, id: &M::Handle) -> bool {
        match self.rows.get(id) {
            Some(row) => row.engine.parked(),
            None => false,
        }
    }

    /// Whether the record `id` can hold a segment's MPTCP options.
    fn fact_room(&self, id: &M::Handle) -> bool {
        match self.rows.get(id) {
            Some(row) => row.mptcp_up.is_empty(),
            None => false,
        }
    }

    /// The record `id` holds `options` to tell above.
    fn hold_fact(&mut self, id: M::Handle, options: Mptcp) {
        let held = match self.rows.get_mut(&id) {
            Some(row) => {
                let told = row.told;
                if matches!(told, Told::Closed) {
                    false
                } else {
                    row.mptcp_up = options;
                    true
                }
            }
            None => false,
        };
        if held {
            self.telling.push(&mut self.rows, id);
        }
    }

    /// The record in LISTEN that takes a segment to `pair`: the most
    /// specific listening endpoint that matches it (RFC 9293 section
    /// 3.9.1.1: a passive OPEN may leave the local address and the remote
    /// socket unspecified).
    fn listener_for(&self, pair: &SocketPair) -> Option<M::Handle> {
        let tries = [
            Listening {
                address: Some(pair.local.address),
                port: pair.local.port,
                remote: Some(pair.remote),
            },
            Listening {
                address: Some(pair.local.address),
                port: pair.local.port,
                remote: None,
            },
            Listening {
                address: None,
                port: pair.local.port,
                remote: Some(pair.remote),
            },
            Listening {
                address: None,
                port: pair.local.port,
                remote: None,
            },
        ];
        let mut at = 0;
        while at < 4 {
            if let Some(id) = self.index.find_listening(&self.rows, &tries[at]) {
                return Some(id);
            }
            at += 1;
        }
        None
    }

    /// RFC 9293 sections 3.9.1.1 and 3.10.7 (`TcpSpec.Host.receive`): the
    /// connection with the segment's pair, else a record in LISTEN, else
    /// CLOSED.
    #[inline(always)]
    fn receive(&mut self, now: Time, d: Datagram<M>) {
        if self.quiet(now) {
            return;
        }
        // IP's facts say whether the destination is one of the host's
        // unicast addresses (`Datagram::to_host`).
        let (source, destination) = d.ends();
        if !d.to_host_at(&destination) {
            return self.drop(DropReason::NotLocal);
        }
        // The octets are read in place: a segment that does not decode is
        // dropped (rfc/tcp's `Received`), one with an illegal option
        // length too, which carries nothing for any connection (MUST-7).
        let Ok(decoded) = wire::decode(&source, &destination, d.bytes()) else {
            return self.drop(DropReason::Malformed);
        };
        let arrival = wire::arrival::<M>(&d, decoded, source, destination);
        if !arrival.envelope {
            return self.drop(DropReason::Invalid);
        }
        match self.route(&pair_of((&source, &destination), &decoded)) {
            Reaches::Tcb(id) => {
                self.located = Some(id);
                // A record that holds the SYN that made it takes nothing
                // else before it: to TCP the segment is lost on the way.
                if self.parked(&id) {
                    return self.drop(DropReason::Full);
                }
                self.segment_to(id, now, d, arrival);
            }
            Reaches::Listen(id) => self.listening(id, d, &decoded),
            Reaches::Closed => self.closed(d, &decoded),
        }
    }

    /// Whether `id` is the connection in the index on `pair`: the record
    /// `route` found last is checked so, and a segment on the same pair
    /// skips the keyed hash. Pairs are unique in the index, so this is
    /// the record `find_pair` would find.
    fn indexed_on(&self, id: &M::Handle, pair: &SocketPair) -> bool {
        match self.rows.get(id) {
            Some(row) => {
                row.indexed
                    & match row.key {
                        Key::Pair(p) => p.same(pair),
                        Key::Listen(_) => false,
                    }
            }
            None => false,
        }
    }

    /// RFC 9293 sections 3.3.1, 3.9.1.1 and 3.10.7 (`rfc/tcp`'s
    /// `Lookup.Dispatch`): the record a segment for `pair` reaches: the TCB
    /// of its pair, else a record in LISTEN that awaits it, else none, and
    /// it is processed in CLOSED.
    #[inline(always)]
    fn route(&self, pair: &SocketPair) -> Reaches<M::Handle> {
        if let Some(id) = self.located {
            if self.indexed_on(&id, pair) {
                return Reaches::Tcb(id);
            }
        }
        if let Some(id) = self.index.find_pair(&self.rows, pair) {
            return Reaches::Tcb(id);
        }
        match self.listener_for(pair) {
            Some(id) => Reaches::Listen(id),
            None => Reaches::Closed,
        }
    }

    /// Whether the connection `id` is on the path cache entry IP named: for
    /// IPv4, with the entry's DSCP as its current diffserv.
    fn on_entry(&self, id: &M::Handle, dscp: Option<u8>) -> bool {
        match self.rows.get(id) {
            Some(row) => match dscp {
                Some(d) => row.engine.diffserv() == d,
                None => true,
            },
            None => false,
        }
    }

    /// RFC 1191 section 6.2 and RFC 8201 section 5.2: every connection on
    /// the path hears its new MTU, found through the index of paths. IPv4
    /// keys its path cache on the type of service as well (RFC 1191
    /// section 5): the connections on an IPv4 entry are those whose current
    /// DSCP (RFC 2474 section 3) is the entry's TOS's; IPv6 keys it on the
    /// addresses alone.
    fn path_mtu(&mut self, now: Time, notice: PathNotice) {
        let local = notice.source;
        let remote = notice.destination;
        let dscp = if local.is_v4() {
            Some(notice.tos >> 2)
        } else {
            None
        };
        let mut heard = false;
        let head = self.index.path_head(&local, &remote);
        let mut at =
            Index::<M::Handle, M::Buckets>::on_path_from(&self.rows, &local, &remote, head);
        while let Some(id) = at {
            // Read before the step: the step may take `id` off the path.
            let next = Index::<M::Handle, M::Buckets>::path_after(&self.rows, &id);
            if self.on_entry(&id, dscp) {
                heard = true;
                let input = datagrams::Up::PathMtu {
                    protocol: PROTOCOL,
                    notice,
                };
                if !self.below(id, now, input, &Reading::Other) {
                    self.drop(DropReason::Full);
                }
            }
            at = Index::<M::Handle, M::Buckets>::on_path_from(&self.rows, &local, &remote, next);
        }
        if !heard {
            self.drop(DropReason::NoConnection);
        }
    }

    /// RFC 9293 section 3.9.2.2: an ICMP error IP passed up goes to the
    /// connection on the pair its quote names (`quoted_pair`).
    fn icmp(&mut self, now: Time, error: TransportError<M>) {
        let found = match quoted_pair(error.original_header(), error.quoted()) {
            Some(pair) => self.index.find_pair(&self.rows, &pair),
            None => None,
        };
        match found {
            Some(id) => {
                let input = datagrams::Up::Upward(Upward::Error {
                    protocol: PROTOCOL,
                    e: error,
                });
                if !self.below(id, now, input, &Reading::Other) {
                    self.drop(DropReason::Full);
                }
            }
            None => self.drop(DropReason::NoConnection),
        }
    }

    /// What IP hands up: a segment, an ICMP error, a path's new MTU, or
    /// the answer to a query (`answered`). The host asks for no probe and
    /// makes no setting, and reads nothing of a SEND's result, so those
    /// have nothing to reach.
    #[inline(always)]
    fn ip_input(&mut self, now: Time, input: IpUp<M>) {
        match input {
            datagrams::Up::Upward(upward) => match upward {
                Upward::Transport { d, .. } => self.receive(now, d),
                Upward::Error { e, .. } => self.icmp(now, e),
                Upward::None => {}
            },
            datagrams::Up::PathMtu { notice, .. } => self.path_mtu(now, notice),
            datagrams::Up::Answer { reply, .. } => self.answered(now, reply),
            datagrams::Up::Done { .. }
            | datagrams::Up::ProbeDue { .. }
            | datagrams::Up::RefusedSetting { .. } => {}
        }
    }

    /// Whether `now` is inside the host's quiet time.
    const fn quiet(&self, now: Time) -> bool {
        match self.quiet_until {
            Some(until) => now.0 < until,
            None => false,
        }
    }

    /// RFC 9293 section 3.4.3 (`TcpSpec.HostStep.recover`): the host lost
    /// its memory of the sequence numbers it used: forget every record and
    /// waiting IP request, and keep quiet for one MSL from `now`, the later
    /// of the time given and the host's clock.
    pub fn recover(&mut self, now: Time) {
        let now = self.advance(now);
        while let Some(id) = self.all.head() {
            self.all.unlink(&mut self.rows, id);
            self.give_back(id);
        }
        self.index.clear();
        self.timers.clear();
        self.sending.clear();
        self.telling.clear();
        self.asking.clear();
        // An answer IP still owes is for no one now.
        if self.asked.is_some() {
            self.asked = Some(Asker::Gone);
        }
        self.opening = None;
        self.report = None;
        self.pending = None;
        self.parked = None;
        self.located = None;
        self.quiet_until = Some(now.0.saturating_add(QUIET));
    }

    // ---- From applications.

    /// RFC 9293 section 3.9.1.1, passive OPEN: a new record in LISTEN on
    /// the opener's buffers, or the buffers back.
    fn listen(
        &mut self,
        now: Time,
        endpoint: Endpoint,
        receive: M::Buffer,
        send: M::Buffer,
    ) -> Result<M::Handle, (M::Buffer, M::Buffer)> {
        let listening = endpoint.listening();
        let error = if listening.port == 0 {
            Some(OpenError::NoPort)
        } else {
            match listening.address {
                Some(_) => {
                    if endpoint.local_foreign {
                        Some(OpenError::AddressNotLocal)
                    } else {
                        None
                    }
                }
                None => None,
            }
        };
        if let Some(error) = error {
            self.refuse(error);
            return Err((receive, send));
        }
        let engine = match self.make(None, 0) {
            Ok(engine) => engine,
            Err(error) => {
                self.refuse(error);
                return Err((receive, send));
            }
        };
        let Some(id) = self.insert(engine, Key::Listen(listening), Some(listening)) else {
            self.refuse(OpenError::NoRoom);
            return Err((receive, send));
        };
        self.syn_options(id, &endpoint.options);
        // A new record has room for its OPEN.
        let _ = self.above(
            id,
            now,
            streams::Opening::Listen {
                endpoint,
                receive,
                send,
            },
        );
        Ok(id)
    }

    /// Whether a record in LISTEN would take a segment from `remote` to
    /// the local socket `local`.
    fn listened(&self, local: &Socket, remote: &Socket) -> bool {
        self.listener_for(&SocketPair {
            local: *local,
            remote: *remote,
        })
        .is_some()
    }

    /// The local socket an active OPEN from the local address `local` gets:
    /// the named port, or RFC 6056 Algorithm 3's.
    fn local_for(
        &mut self,
        local: Address,
        port: u16,
        remote: Socket,
    ) -> Result<Socket, OpenError> {
        let key = Outbound { local, remote };
        if port != 0 {
            if !self.suitable(&key, port) {
                return Err(OpenError::InUse);
            }
            return Ok(Socket {
                address: local,
                port,
            });
        }
        let offset = port_hash(
            &ChaCha20,
            &self.port_key,
            &local,
            &remote.address,
            remote.port,
        );
        let range = self.ephemeral_ports();
        let (found, next) = select_port(range, offset, self.next_ephemeral, self, &key);
        self.next_ephemeral = next;
        match found {
            Some(port) => Ok(Socket {
                address: local,
                port,
            }),
            None => Err(OpenError::NoEphemeral),
        }
    }

    /// RFC 9293 section 3.9.1.1, active OPEN on the opener's buffers: the
    /// slot named, or the buffers back. The connection is in SYN-SENT; its
    /// SYN goes once IP's sizes for its pair have come (`GET_MAXSIZES`,
    /// `sized`), and, for an OPEN that named no local address, after IP
    /// selected one (`GET_SRCADDR`, MUST-44, `sourced`).
    fn open(
        &mut self,
        now: Time,
        endpoint: Endpoint,
        receive: M::Buffer,
        send: M::Buffer,
    ) -> Answer<M::Handle, M::Buffer> {
        let Some(remote) = endpoint.remote else {
            return self.refused(OpenError::NoRemote, receive, send);
        };
        if self.quiet(now) {
            return self.refused(OpenError::Resources, receive, send);
        }
        // RFC 9293 section 3.9.1.1 (MUST-46): no OPEN to a group, or to a
        // directed broadcast, which the OPEN brings IP's verdict on.
        if remote.address.is_group() | endpoint.remote_broadcast {
            return self.refused(OpenError::BadRemote, receive, send);
        }
        let made = match endpoint.address {
            Some(local) => self.make_active(local, endpoint.local_foreign, endpoint.port, remote),
            None => self.make_unbound(remote),
        };
        let (engine, pair) = match made {
            Ok(made) => made,
            Err(error) => return self.refused(error, receive, send),
        };
        let Some(id) = self.insert(engine, Key::Pair(pair), None) else {
            return self.refused(OpenError::NoRoom, receive, send);
        };
        let bound = endpoint.address.is_some();
        if !bound {
            // No segment reaches it before it has its local socket.
            self.index.unlink(&mut self.rows, id);
            self.opening = Some(id);
        }
        // The connection opens on the pair the host chose, or with no local
        // socket yet. A new record has room for its OPEN.
        let opened = Endpoint {
            address: endpoint.address,
            port: pair.local.port,
            remote: Some(pair.remote),
            route: endpoint.route,
            remote_broadcast: endpoint.remote_broadcast,
            local_foreign: endpoint.local_foreign,
            options: endpoint.options,
        };
        self.syn_options(id, &endpoint.options);
        if let Some(row) = self.rows.get_mut(&id) {
            row.engine.await_sizes();
        }
        let _ = self.above(
            id,
            now,
            streams::Opening::Open {
                endpoint: opened,
                receive,
                send,
            },
        );
        if bound {
            self.asking.push(&mut self.rows, id);
        }
        Answer::Named(id)
    }

    /// OPEN `endpoint` refused for `error`: counted, its buffers back.
    fn refused(
        &mut self,
        error: OpenError,
        receive: M::Buffer,
        send: M::Buffer,
    ) -> Answer<M::Handle, M::Buffer> {
        self.refuse(error);
        Answer::Refused(receive, send)
    }

    /// IP's answer to the `GET_SRCADDR` of the record `id`, whose OPEN
    /// named no local address (MUST-44): the record gets its local socket,
    /// the address IP selected and a port (`local_for`), and waits for IP's
    /// sizes for the pair; when IP has no address of the remote's family,
    /// or no port is free, the connection is aborted (RFC 9293 section
    /// 3.10.5), which gives its buffers back.
    fn sourced(&mut self, now: Time, local: Option<Address>) {
        let Some(id) = self.opening.take() else {
            return;
        };
        let Some(unbound) = self.keyed_on(&id) else {
            return;
        };
        let remote = unbound.remote;
        let found = match local {
            Some(address) => {
                if address.is_v4() == remote.address.is_v4() {
                    self.local_for(address, 0, remote)
                } else {
                    Err(OpenError::NoSource)
                }
            }
            None => Err(OpenError::NoSource),
        };
        match found {
            Ok(local) => {
                let pair = SocketPair { local, remote };
                let offset = self.iss_offset(&pair);
                if let Some(row) = self.rows.get_mut(&id) {
                    row.key = Key::Pair(pair);
                    row.engine.set_iss_offset(offset);
                }
                self.index.link(&mut self.rows, id);
                self.asking.push(&mut self.rows, id);
                self.after(id);
            }
            Err(error) => {
                self.refuse(error);
                let abort: crate::Command = streams::Command::Stream {
                    slot: (),
                    call: streams::Call::Abort,
                };
                let _ = self.above(id, now, abort);
            }
        }
    }

    /// OPEN's MPTCP options, held for the record `id`'s segments with SYN,
    /// before the OPEN, so its SYN carries them (`stamp`).
    fn syn_options(&mut self, id: M::Handle, options: &crate::OpenOptions) {
        if options.mptcp.is_empty() {
            return;
        }
        if let Some(row) = self.rows.get_mut(&id) {
            row.mptcp_down = options.mptcp;
            row.cover = Cover::Syn;
        }
    }

    /// The pair and the closed connection an active OPEN from `local`
    /// makes, or why it makes none: `local` is of the remote's family and,
    /// by the OPEN's verdict, one of the host's (`foreign` not). The
    /// connection starts with its family and the host's sizes
    /// (`configured`).
    fn make_active(
        &mut self,
        local: Address,
        foreign: bool,
        port: u16,
        remote: Socket,
    ) -> Result<(TcpConnection<M>, SocketPair), OpenError> {
        if local.is_v4() != remote.address.is_v4() {
            return Err(OpenError::NoSource);
        }
        if foreign {
            return Err(OpenError::AddressNotLocal);
        }
        let local = match self.local_for(local, port, remote) {
            Ok(local) => local,
            Err(e) => return Err(e),
        };
        let pair = SocketPair { local, remote };
        if !self.rows.room() {
            return Err(OpenError::NoRoom);
        }
        let path = self.configured(&pair);
        let offset = self.iss_offset(&pair);
        match self.make(Some(&path), offset) {
            Ok(engine) => Ok((engine, pair)),
            Err(error) => Err(error),
        }
    }

    /// The closed connection an active OPEN that named no local address
    /// makes, before IP selects one, on the pair of `remote` with the
    /// unspecified local socket of its family; or why it makes none. It
    /// starts with its family and the host's sizes (`configured`).
    fn make_unbound(
        &mut self,
        remote: Socket,
    ) -> Result<(TcpConnection<M>, SocketPair), OpenError> {
        let unspecified = if remote.address.is_v4() {
            Address::v4(0)
        } else {
            Address::v6(0)
        };
        let pair = SocketPair {
            local: Socket {
                address: unspecified,
                port: 0,
            },
            remote,
        };
        if !self.rows.room() {
            return Err(OpenError::NoRoom);
        }
        let path = self.configured(&pair);
        match self.make(Some(&path), 0) {
            Ok(engine) => Ok((engine, pair)),
            Err(error) => Err(error),
        }
    }

    /// What `call` on the record `slot` meets now: no live record; a live
    /// connection or record in LISTEN that cannot take it (its engine has
    /// no room for it, or it is a SEND that waits for room in the send
    /// buffer alone); or one that takes it.
    fn fate(&self, slot: &M::Handle, call: &Call) -> Fate {
        match self.rows.get(slot) {
            Some(row) => {
                if row.retired {
                    return Fate::Gone;
                }
                let write = match call {
                    streams::Call::Send { count, params } => {
                        row.engine.write_waits(*count)
                            | (!params.mptcp.is_empty() & !row.mptcp_down.is_empty())
                    }
                    _ => false,
                };
                if write | !Room::<Down<crate::Command>>::room(&row.engine) {
                    Fate::Waits
                } else {
                    Fate::Takes
                }
            }
            None => Fate::Gone,
        }
    }

    /// Whether the record `slot` holds a live connection or a record in
    /// LISTEN that cannot take `call` now (`fate`).
    fn waits(&self, slot: &M::Handle, call: &Call) -> bool {
        matches!(self.fate(slot, call), Fate::Waits)
    }

    /// What a settings call on the record `slot` meets now: no live record;
    /// a live one whose engine has no room for a command; or one that takes
    /// it.
    fn set_fate(&self, slot: &M::Handle) -> Fate {
        match self.rows.get(slot) {
            Some(row) => {
                if row.retired {
                    Fate::Gone
                } else if Room::<Down<crate::Command>>::room(&row.engine) {
                    Fate::Takes
                } else {
                    Fate::Waits
                }
            }
            None => Fate::Gone,
        }
    }

    /// Whether a command must wait before it is taken: a call its record
    /// cannot take now (`waits`).
    fn command_waits(&self, command: &Command<M>) -> bool {
        match command {
            streams::Command::Stream { slot, call } => self.waits(slot, call),
            streams::Command::Set { slot, .. } => matches!(self.set_fate(slot), Fate::Waits),
            streams::Command::Status { .. } => false,
        }
    }

    /// Steps the record `id` with the call `call` (RFC 9293 sections
    /// 3.9.1.2 to 3.9.1.4 and 3.9.1.6) on its connection's stream; gives
    /// back the call when the record did not take it. A SEND's MPTCP
    /// options are held for the segments that carry its first octet
    /// (`give_options`).
    fn above_stream(&mut self, id: M::Handle, now: Time, call: Call) -> Option<Call> {
        let (mptcp, length) = send_options(&call);
        let start = if mptcp.is_empty() {
            None
        } else {
            self.send_end(&id)
        };
        let command: crate::Command = streams::Command::Stream { slot: (), call };
        // The connection gives back only the command it was given.
        if let Some(streams::Command::Stream { call, .. }) = self.above(id, now, command) {
            return Some(call);
        }
        if !mptcp.is_empty() {
            self.give_options(id, mptcp, start, length);
        }
        None
    }

    /// Where the next octet a SEND on the record `id` gives goes.
    fn send_end(&self, id: &M::Handle) -> Option<u64> {
        match self.rows.get(id) {
            Some(row) => Some(row.engine.send_end()),
            None => None,
        }
    }

    /// The MPTCP options of a SEND of `length` octets on the record `id`,
    /// whose first octet was to take the sequence number `start`, held for
    /// the segments that carry that octet, if the SEND put its octets in
    /// the send buffer; with no octets, for the next segment, if the
    /// connection takes SENDs.
    fn give_options(&mut self, id: M::Handle, options: Mptcp, start: Option<u64>, length: u64) {
        let Some(start) = start else {
            return;
        };
        let given = match self.rows.get_mut(&id) {
            Some(row) => {
                let cover = if length == 0 {
                    if row.engine.takes_send() {
                        Some(Cover::Next)
                    } else {
                        None
                    }
                } else if row.engine.send_end() == start + length {
                    Some(Cover::Octet(start))
                } else {
                    None
                };
                if let Some(cover) = cover {
                    row.mptcp_down = options;
                    row.cover = cover;
                    true
                } else {
                    false
                }
            }
            None => false,
        };
        if given {
            self.after(id);
        }
    }

    /// A call on the record `slot` (RFC 9293 sections 3.9.1.2 to 3.9.1.4
    /// and 3.9.1.6), at `now`: taken by its connection; handed back when
    /// its record cannot take it now; answered "error: connection does not
    /// exist" (RFC 9293 section 3.10) when the slot names no live record.
    fn stream_call(
        &mut self,
        now: Time,
        slot: M::Handle,
        call: Call,
    ) -> streams::Called<Call, CallError> {
        match self.fate(&slot, &call) {
            Fate::Gone => streams::Called::Gone(CallError::ConnectionDoesNotExist),
            Fate::Waits => streams::Called::Waits(call),
            Fate::Takes => match self.above_stream(slot, now, call) {
                Some(call) => streams::Called::Waits(call),
                None => streams::Called::Taken,
            },
        }
    }

    /// The settings `settings` for the record `slot`, at `now`, as
    /// `stream_call` takes a call.
    fn set_call(
        &mut self,
        now: Time,
        slot: M::Handle,
        settings: Changes,
    ) -> streams::Called<Changes, CallError> {
        match self.set_fate(&slot) {
            Fate::Gone => streams::Called::Gone(CallError::ConnectionDoesNotExist),
            Fate::Waits => streams::Called::Waits(settings),
            Fate::Takes => {
                let command: crate::Command = streams::Command::Set { slot: (), settings };
                match self.above(slot, now, command) {
                    Some(streams::Command::Set { settings, .. }) => {
                        streams::Called::Waits(settings)
                    }
                    // The connection gives back only the command it was given.
                    _ => streams::Called::Taken,
                }
            }
        }
    }

    /// A call or a settings call on a slot from the commands (`command`,
    /// the slot `()`), as `stream_call` and `set_call` take it: one the
    /// record cannot take yet is parked; one on a slot with no live record
    /// is answered (`gone`).
    fn on_slot(&mut self, now: Time, slot: M::Handle, command: crate::Command) {
        let back = match command {
            streams::Command::Stream { call, .. } => match self.stream_call(now, slot, call) {
                streams::Called::Taken => None,
                streams::Called::Waits(call) => Some(streams::Command::Stream { slot: (), call }),
                streams::Called::Gone(_) => return self.gone(slot),
                // This engine tells its refusals as the stream's events; a
                // call it answers `Refused` changed nothing.
                streams::Called::Refused(_) => None,
            },
            streams::Command::Set { settings, .. } => match self.set_call(now, slot, settings) {
                streams::Called::Taken => None,
                streams::Called::Waits(settings) => {
                    Some(streams::Command::Set { slot: (), settings })
                }
                streams::Called::Gone(_) => return self.gone(slot),
                // This engine tells its refusals as the stream's events; a
                // call it answers `Refused` changed nothing.
                streams::Called::Refused(_) => None,
            },
            streams::Command::Status { .. } => return self.answer_status(now, slot),
        };
        if let Some(back) = back {
            self.parked = Some((slot, back));
        }
    }

    /// The answer for a call on `slot`, which names no record.
    fn gone(&mut self, slot: M::Handle) {
        self.answer = Some(Answer::Gone(slot));
    }

    /// RFC 9293 section 3.9.1.5: STATUS's answer for `slot`, from its
    /// connection's state and windows once its timers are serviced up to
    /// `now`; "error: connection does not exist" for a slot with no live
    /// record.
    fn status_call(&mut self, now: Time, slot: M::Handle) -> Result<Status, CallError> {
        if !self.live(&slot) {
            return Err(CallError::ConnectionDoesNotExist);
        }
        self.serve(slot, now);
        match self.status_now(&slot) {
            Some(info) => Ok(info),
            None => Err(CallError::ConnectionDoesNotExist),
        }
    }

    /// STATUS on `slot` from the commands, answered (`status_call`).
    fn answer_status(&mut self, now: Time, slot: M::Handle) {
        self.answer = match self.status_call(now, slot) {
            Ok(info) => Some(Answer::Status(slot, info)),
            Err(_) => Some(Answer::Gone(slot)),
        };
    }

    /// STATUS's answer for the record `slot`, if it is live.
    fn status_now(&self, slot: &M::Handle) -> Option<Status> {
        match self.rows.get(slot) {
            Some(row) => status_of(row),
            None => None,
        }
    }

    /// Whether `slot` names a record that is not retired.
    fn live(&self, slot: &M::Handle) -> bool {
        match self.rows.get(slot) {
            Some(row) => !row.retired,
            None => false,
        }
    }

    /// Whether a command or an OPEN from above waits: the answer to the
    /// last, a parked call, or an OPEN waiting for IP's source address.
    const fn held_above(&self) -> bool {
        self.answer.is_some() | self.parked.is_some() | self.opening.is_some()
    }

    /// The records' timers serviced up to `now`, and the parked call
    /// offered again when no answer waits; whether either did anything.
    fn serviced_above(&mut self, now: Time) -> bool {
        let mut serviced = self.service(now);
        if self.parked.is_some() & self.answer.is_none() {
            serviced |= self.retry(now);
        }
        serviced
    }

    /// The free room of the send buffer of the record `slot`, to write a
    /// SEND's octets into in place (`TcpConnection::writable_front_mut`);
    /// `None` for a slot with no record or no buffers. A SEND on the slot
    /// (`Call::Send`) says how many were written.
    pub fn writable_front_mut(&mut self, slot: &M::Handle) -> Option<&mut [u8]> {
        match self.rows.get_mut(slot) {
            Some(row) => row.engine.writable_front_mut(),
            None => None,
        }
    }

    /// The parked call offered again.
    fn retry(&mut self, now: Time) -> bool {
        let Some((slot, command)) = self.parked.take() else {
            return false;
        };
        self.on_slot(now, slot, command);
        true
    }

    fn opening(&mut self, now: Time, opening: Opening<M>) {
        let answer = match opening {
            streams::Opening::Listen {
                endpoint,
                receive,
                send,
            } => match self.listen(now, endpoint, receive, send) {
                Ok(slot) => Answer::Named(slot),
                Err((receive, send)) => Answer::Refused(receive, send),
            },
            streams::Opening::Open {
                endpoint,
                receive,
                send,
            } => self.open(now, endpoint, receive, send),
        };
        self.answer = Some(answer);
    }

    fn command(&mut self, now: Time, command: Command<M>) {
        match command {
            streams::Command::Stream { slot, call } => {
                self.on_slot(now, slot, streams::Command::Stream { slot: (), call });
            }
            streams::Command::Status { slot } => self.answer_status(now, slot),
            streams::Command::Set { slot, settings } => {
                self.on_slot(now, slot, streams::Command::Set { slot: (), settings });
            }
        }
    }

    /// IP's calls that pass through TCP (RFC 1122 section 3.4):
    /// `GET_SRCADDR` and `GET_MAXSIZES` asked of IP, and answered with IP's
    /// answer when it comes (`answered`); `ADVISE_DELIVPROB` passed down to
    /// IP and answered with the advice given.
    fn query(&mut self, query: Query) {
        match query {
            datagrams::Query::Advise {
                positive,
                local_address,
                remote,
                tos,
            } => {
                self.pending = Some(datagrams::Request::Query(query));
                self.reply = Some(datagrams::Reply::Advise {
                    positive,
                    local_address,
                    remote,
                    tos,
                });
            }
            _ => self.question = Some(query),
        }
    }

    /// The next `GET_SRCADDR` or `GET_MAXSIZES` to ask of IP, with who it
    /// is for: the waiting OPEN's, the application's, else the sizes of the
    /// pair of the next record that waits for them. A record that no longer
    /// waits is passed over.
    fn ask(&mut self) -> Option<Query> {
        if let Some(id) = self.opening {
            let waiting = self.waiting_on(&id);
            match waiting {
                Some(pair) => {
                    self.asked = Some(Asker::Open);
                    return Some(datagrams::Query::SrcAddr {
                        remote: pair.remote.address,
                        tos: 0,
                    });
                }
                // Its connection went before IP was asked.
                None => self.opening = None,
            }
        }
        if let Some(question) = self.question.take() {
            self.asked = Some(Asker::User);
            return Some(question);
        }
        while let Some(id) = self.asking.pop(&mut self.rows) {
            let pair = self.waiting_on(&id);
            match pair {
                Some(pair) => {
                    self.asked = Some(Asker::Row(id));
                    return Some(datagrams::Query::MaxSizes {
                        local_address: pair.local.address,
                        remote: pair.remote.address,
                        tos: 0,
                    });
                }
                None => self.after(id),
            }
        }
        None
    }

    /// Whether a `GET_SRCADDR` or `GET_MAXSIZES` waits to be asked of IP:
    /// none is asked and not yet answered, and one waits.
    fn asks(&self) -> bool {
        if self.asked.is_some() {
            return false;
        }
        self.opening.is_some() | self.question.is_some() | !self.asking.is_empty()
    }

    /// IP's answer to the one `GET_SRCADDR` or `GET_MAXSIZES` it was asked
    /// (RFC 1122 section 3.4), for whoever asked. IP answers advice with
    /// the advice given (`Reply::Advise`), which TCP has no use for.
    fn answered(&mut self, now: Time, reply: datagrams::Reply<Address>) {
        if let datagrams::Reply::Advise { .. } = reply {
            return;
        }
        let Some(asker) = self.asked.take() else {
            return;
        };
        match asker {
            Asker::Row(id) => {
                if let datagrams::Reply::MaxSizes { receive, send } = reply {
                    self.sized(now, id, receive, send);
                }
            }
            Asker::Open => {
                if let datagrams::Reply::SrcAddr { local_address } = reply {
                    self.sourced(now, local_address);
                }
            }
            Asker::User => self.reply = Some(reply),
            Asker::Gone => {}
        }
    }

    /// When the host next has work with no new input: a moment at or
    /// before its earliest deadline.
    fn next_wake(&self) -> Option<Time> {
        match self.timers.earliest() {
            Some(at) => Some(Time(at)),
            None => None,
        }
    }
}

/// One item as a source.
struct One<T>(Option<T>);

impl<T> Source<T> for One<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }
}

/// RFC 6056 section 2.2: a port is suitable for an active OPEN when the
/// pair it makes has no connection and no record in LISTEN would take a
/// segment on it.
impl<M: Memory> Suitable<Outbound> for Tcp<M> {
    fn suitable(&self, key: &Outbound, port: u16) -> bool {
        let local = Socket {
            address: key.local,
            port,
        };
        let pair = SocketPair {
            local,
            remote: key.remote,
        };
        if self.index.find_pair(&self.rows, &pair).is_some() {
            return false;
        }
        !self.listened(&local, &key.remote)
    }
}

/// What IP hands up (the datagrams interface's `Up`, as the connections
/// have it). The host takes every input: what it cannot keep it drops and
/// counts, as a segment lost on the way. Timers whose time has come are
/// serviced first.
impl<M: Memory> SM<Up<IpUp<M>>> for Tcp<M> {
    fn step<I: Source<Up<IpUp<M>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let now = self.advance(now);
        let mut did = self.service(now);
        let mut going = true;
        while going {
            match inputs.next() {
                Some(Up(input)) => {
                    self.ip_input(now, input);
                    did = true;
                }
                None => going = false,
            }
        }
        // An acknowledgment may have made room for the parked call.
        if self.parked.is_some() & self.answer.is_none() {
            did |= self.retry(now);
        }
        if did { Some(now) } else { self.next_wake() }
    }
}

/// Commands from applications (many streams), one at a time: a command is
/// taken only when no answer waits. A call its record cannot take now stays with its
/// source when the source shows it in place (`Source::front`), and is
/// parked here otherwise.
impl<M: Memory> SM<Down<Command<M>>> for Tcp<M> {
    fn step<I: Source<Down<Command<M>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let now = self.advance(now);
        let serviced = self.serviced_above(now);
        if self.held_above() {
            return if serviced {
                Some(now)
            } else {
                self.next_wake()
            };
        }
        if let Some(Down(command)) = inputs.front() {
            if self.command_waits(command) {
                return if serviced {
                    Some(now)
                } else {
                    self.next_wake()
                };
            }
        }
        match inputs.next() {
            Some(Down(command)) => {
                self.command(now, command);
                Some(now)
            }
            None => {
                if serviced {
                    Some(now)
                } else {
                    self.next_wake()
                }
            }
        }
    }
}

/// OPENs from applications (many streams), one at a time, taken as a
/// command is: only when no answer, parked call or OPEN waiting for IP's
/// source address waits.
impl<M: Memory> SM<Down<Opening<M>>> for Tcp<M> {
    fn step<I: Source<Down<Opening<M>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let now = self.advance(now);
        let serviced = self.serviced_above(now);
        if !self.held_above() {
            if let Some(Down(opening)) = inputs.next() {
                self.opening(now, opening);
                return Some(now);
            }
        }
        if serviced {
            Some(now)
        } else {
            self.next_wake()
        }
    }
}

/// IP's calls, one at a time: a query is taken only when its answer has
/// been taken and no advice waits for IP.
impl<M: Memory> SM<Query> for Tcp<M> {
    fn step<I: Source<Query>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let now = self.advance(now);
        let serviced = self.service(now);
        let asked = self.asked;
        let asking = self.question.is_some() | matches!(asked, Some(Asker::User));
        if self.reply.is_some() | self.pending.is_some() | asking {
            return if serviced {
                Some(now)
            } else {
                self.next_wake()
            };
        }
        match inputs.next() {
            Some(query) => {
                self.query(query);
                Some(now)
            }
            None => {
                if serviced {
                    Some(now)
                } else {
                    self.next_wake()
                }
            }
        }
    }
}

/// The answer to the last query.
impl<M: Memory> Source<Reply> for Tcp<M> {
    fn next(&mut self) -> Option<Reply> {
        self.reply.take()
    }
}

/// What goes to IP (the datagrams interface's `Request`, as the
/// connections have it), built when it is pulled.
impl<M: Memory> Source<Down<IpRequest<M>>> for Tcp<M> {
    fn next(&mut self) -> Option<Down<IpRequest<M>>> {
        let mut out = None;
        self.hand(&mut out);
        match out {
            Some(request) => Some(Down(request)),
            None => None,
        }
    }
}

/// The events for applications: the answer to the last command first,
/// then each record's, the records in turn.
impl<M: Memory> Source<Up<Event<M>>> for Tcp<M> {
    fn next(&mut self) -> Option<Up<Event<M>>> {
        let mut out = None;
        self.tell(&mut out);
        match out {
            Some(event) => Some(Up(event)),
            None => None,
        }
    }
}

/// From below: every input is taken (`SM<Up<IpUp>>`).
impl<M: Memory> Room<Up<IpUp<M>>> for Tcp<M> {
    fn room(&self) -> bool {
        true
    }
}

/// From above: a command is taken when no answer and no parked call wait,
/// and a call only when its record can take it now (`command_waits`).
impl<M: Memory> Room<Down<Command<M>>> for Tcp<M> {
    fn room(&self) -> bool {
        !self.held_above()
    }

    fn room_for(&self, item: &Down<Command<M>>) -> bool {
        if self.held_above() {
            return false;
        }
        !self.command_waits(&item.0)
    }
}

/// From above: an OPEN is taken when no answer, no parked call and no OPEN
/// waiting for IP's source address wait.
impl<M: Memory> Room<Down<Opening<M>>> for Tcp<M> {
    fn room(&self) -> bool {
        !self.held_above()
    }
}

/// Whether a request for IP waits: advice, a query to ask, the reset for a
/// closed port, or a record in the list of records with requests.
impl<M: Memory> Holds<Down<IpRequest<M>>> for Tcp<M> {
    fn holds(&self) -> bool {
        self.pending.is_some() | self.asks() | self.report.is_some() | !self.sending.is_empty()
    }
}

/// Whether an event for the application waits: the answer to the last
/// command, or a record in the list of records to tell.
impl<M: Memory> Holds<Up<Event<M>>> for Tcp<M> {
    fn holds(&self) -> bool {
        self.answer.is_some() | !self.telling.is_empty()
    }
}

/// A moment at or before the earliest time a connection has work with no
/// new input.
impl<M: Memory> Wake for Tcp<M> {
    fn wake(&self) -> Option<Time> {
        self.next_wake()
    }
}

/// The many-streams interface's reads in place: a record's received
/// octets, its send buffer's free room, and STATUS's answer as it stands
/// (RFC 9293 3.9.1.2, 3.9.1.3, 3.9.1.5).
impl<M: Memory> streams::InPlace<M::Handle> for Tcp<M> {
    type Info = Status;

    fn readable(&self, slot: &M::Handle) -> (&[u8], &[u8]) {
        Self::readable(self, slot)
    }

    fn readable_front_mut(&mut self, slot: &M::Handle) -> Option<&mut [u8]> {
        Self::readable_front_mut(self, slot)
    }

    fn writable_front_mut(&mut self, slot: &M::Handle) -> Option<&mut [u8]> {
        Self::writable_front_mut(self, slot)
    }

    fn room(&self, slot: &M::Handle) -> usize {
        match self.rows.get(slot) {
            Some(row) => row.engine.send_room() as usize,
            None => 0,
        }
    }

    fn ready(&self, slot: &M::Handle) -> u64 {
        match self.rows.get(slot) {
            Some(row) => row.engine.ready(),
            None => 0,
        }
    }

    fn status(&self, slot: &M::Handle) -> Option<Status> {
        self.status_now(slot)
    }
}

/// The many-streams interface's calls made at once: a call, a settings
/// call or STATUS on a slot, carried out by its record when it is made,
/// at the latest time the host was given (`advance`). The record's timers
/// whose time has come are serviced first; no other record's are. What the
/// call makes the record tell comes up as its events.
impl<M: Memory> streams::Calls<M::Handle, SendParams, Changes, Status, CallError> for Tcp<M> {
    fn takes(&self, slot: &M::Handle, call: &Call) -> bool {
        !self.waits(slot, call)
    }

    fn call(
        &mut self,
        now: Time,
        slot: &M::Handle,
        call: Call,
    ) -> streams::Called<Call, CallError> {
        let now = self.advance(now);
        self.stream_call(now, *slot, call)
    }

    fn set(
        &mut self,
        now: Time,
        slot: &M::Handle,
        settings: Changes,
    ) -> streams::Called<Changes, CallError> {
        let now = self.advance(now);
        self.set_call(now, *slot, settings)
    }

    fn status(&mut self, now: Time, slot: &M::Handle) -> Result<Status, CallError> {
        let now = self.advance(now);
        self.status_call(now, *slot)
    }
}
