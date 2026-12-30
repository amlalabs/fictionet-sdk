#![cfg_attr(not(test), no_std)]
//! TCP as one layer of Fictionet's combined stack (RFC 9293, with RFC 7323's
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
pub mod cookie;
mod flight;
mod icmp;
mod memory;
mod output;
mod ring;
mod seq;
mod stream;
mod user;

// The layer's tests (`tests/common`, `tests/suite`) are built inside the
// crate, so they can read the fields of `Tcp` and `Conn`, which are the
// crate's own. They name the crate `fictionet_layer_tcp`, as a caller does.
#[cfg(test)]
extern crate self as fictionet_layer_tcp;
#[cfg(test)]
#[path = "../tests/common/mod.rs"]
mod common;
#[cfg(test)]
#[path = "../tests/suite/mod.rs"]
mod suite;

// The crate's own names for what its modules hold; the API is `pub`. The
// layer's tests read the rest.
pub(crate) use arrive::seg_of;
pub(crate) use arrive::{ACK, CWR, ECE, FIN, RST, Reply, SYN, Seg, URG, has};
#[cfg(test)]
pub(crate) use arrive::{PSH, acceptable};
pub use assemble::Run;
#[cfg(test)]
pub(crate) use assemble::Runs;
#[cfg(test)]
pub(crate) use congestion::Algorithm;
#[cfg(test)]
pub(crate) use congestion::{Congestion, Recovery, Repair};
#[cfg(test)]
#[cfg(feature = "cubic")]
pub(crate) use congestion::{
    Cubic, cubic_k_ms, cubic_new_ack, cubic_on_ece, cubic_on_loss, cubic_ssthresh, cubic_timeout,
    cubic_w, cubic_w_max_update, icbrt,
};
pub use conn::Conn;
pub use conn::MIN_SEND_MSS;
#[cfg(test)]
pub(crate) use conn::ReportSwitch;
use conn::device_mss;
#[cfg(test)]
pub(crate) use conn::{Answered, MSL_MS, Opened, Reports, Sack, Scaling};
pub(crate) use conn::{Bound, Ends, Fin, Idle, KeepAlive, Report, Reset, State};
pub(crate) use conn::{COLD_DEFERRED, COLD_TX, RecoveryExit, Stamps};
#[cfg(test)]
pub(crate) use conn::{
    COLD_RX, ChallengeLimit, CloseReport, FirstHandoff, FirstSynAck, Incarnation, Isn,
    R1_RETRANSMISSIONS, ReopenState, RetransLimits,
};
#[cfg(test)]
pub(crate) use conn::{Ecn, Nagle, Settings};
pub use flight::{first_flight_runs_for, flight_runs_for};
pub(crate) use icmp::Effect;
pub use memory::{Arenas, BufferSizes, Config, EARLY_RUNS, MAX_HALF, Memory, RowMemory, runs_for};
#[cfg(test)]
pub(crate) use output::shift_for;
pub(crate) use output::{Built, Plan, Planned};
#[cfg(test)]
pub(crate) use seq::CYCLE;
pub use seq::full_limit;
pub(crate) use seq::{FAR, reached, wire};
pub(crate) use seq::{lift_seq, lt32, sub0};
#[cfg(fictionet_model)]
pub use user::CallError;
#[cfg(not(fictionet_model))]
pub(crate) use user::CallError;
pub use user::{EPHEMERAL_FIRST, ephemeral_port};

use fictionet_codec::checksum::Internet;
use fictionet_core::endpoints::{isn_hash, ts_offset_hash};
use fictionet_core::layer::{
    Arrival, Header, Holds, Layer, Learns, NoUnit, Pulled, Rows, Sending, Takes,
};
use fictionet_core::{Address, CookieKey};
use fictionet_interface_datagrams::{
    Datagram, DatagramDelivery, DatagramEndpoints, DatagramSource, DfMode, Errored, IpSend,
    PortUnreachable, SendRefusal, TooBig, Up, Upward, length,
};
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpRowReport, TcpSetting,
    TcpState, TcpStatus,
};

/// What IP hands TCP: a datagram, or an ICMP error, in the packet it came
/// in.
pub type FromIp<'a> = Up<Datagram<&'a [u8]>, Errored<&'a [u8]>>;

/// TCP's SEND to IP, the segment written in place behind IP's header: the
/// record carries the segment's length (RFC 1122 3.4 SEND's `len`).
pub type ToIp = IpSend<u32, ()>;

/// What TCP tells the layer above of a stream (`crates/interfaces/streams`): its
/// asynchronous reports (`Notice::Report`) and refused calls.
pub type ToUser = Notice<TcpRowReport, TcpError>;

use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

/// What IP's facts about a datagram let TCP do with a SYN it carries
/// (RFC 9293 section 3.9.2.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Syns {
    /// Take it.
    Taken,
    /// Ignore it: "An incoming SYN with an invalid source address MUST be
    /// ignored either by TCP or by the IP layer (MUST-63)"; "A TCP
    /// implementation MUST silently discard an incoming SYN segment that is
    /// addressed to a broadcast or multicast address (MUST-57)".
    Ignored,
}

/// What the carrier's delivery and source classes let TCP do with a SYN.
/// TCP also checks the connection's network addresses in `syn_ignored`.
#[cfg(any(test, fictionet_model))]
#[allow(
    private_interfaces,
    reason = "available only in test and translation builds"
)]
#[must_use]
pub const fn syns_of(d: Datagram<&[u8]>) -> Syns {
    if matches!(d.delivery, DatagramDelivery::Unicast) {
        source_syns(d.source_class)
    } else {
        Syns::Ignored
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
pub(crate) const fn syn_ignored(flags: u8, syns: Syns, network: &Network) -> bool {
    if !has(flags, SYN) {
        return false;
    }
    syn_ignored_at(syns, network)
}

/// `syn_ignored` of a SYN. Out of line: a SYN is rare, and the test on
/// every other segment stays one instruction where it is made.
pub(crate) const fn syn_ignored_at(syns: Syns, network: &Network) -> bool {
    if matches!(syns, Syns::Ignored) {
        return true;
    }
    let (source, destination) = addresses_of(network);
    syn_source_unspecified(network) | source.is_group() | destination.is_group()
}

/// Whether the arriving segment's source, the peer of `network` as an
/// arrival reads it, is an IPv4-mapped IPv6 address (`::ffff:a.b.c.d`, RFC
/// 4291 section 2.5.5.2). A listener opens nothing for a SYN from one, as
/// Linux's `tcp_v6_conn_request` ("if
/// (ipv6_addr_v4mapped(&ipv6_hdr(skb)->saddr)) ... return 0;").
pub(crate) const fn mapped_source(network: &Network) -> bool {
    match *network {
        Network::V4 { .. } => false,
        Network::V6 { source, .. } => source >> 32 == 0xffff,
    }
}

/// [`mapped_source`] of the ends of a connection, whose network is read
/// local first: the peer is its destination.
const fn mapped_peer(ends: &Ends) -> bool {
    match ends.network {
        Network::V4 { .. } => false,
        Network::V6 { destination, .. } => destination >> 32 == 0xffff,
    }
}

#[inline]
const fn syn_source_unspecified(network: &Network) -> bool {
    match *network {
        Network::V4 { source, .. } => source >> 24 == 0,
        Network::V6 { source, .. } => source == 0,
    }
}

/// A control reply the host owes outside the connection rows.
#[derive(Clone, Copy, Debug)]
pub struct Owed {
    /// The ends, as a segment this host sends reads them.
    pub(crate) ends: Ends,
    /// The reset's sequence number.
    pub(crate) seq: u32,
    /// Its acknowledgment number; zero without the ACK bit.
    pub(crate) ack: u32,
    /// Its control bits.
    pub(crate) flags: u8,
    /// The MSS advertised by a cookie SYN,ACK, or zero for a reset.
    pub(crate) syn_mss: u16,
    /// Per-connection Diffserv / TOS octet (RFC 9293 MUST-48).
    pub(crate) tos: u8,
    /// Per-connection IP TTL / Hop Limit (RFC 9293 MUST-49).
    pub(crate) hop_limit: Option<u8>,
    /// Whether the reset carries an RFC 7323 Timestamps option.
    pub(crate) ts_present: bool,
    /// `TSval` carried when `ts_present` is true.
    pub(crate) ts_val: u32,
    /// `TSecr` carried when `ts_present` is true.
    pub(crate) ts_ecr: u32,
}

impl PartialEq for Owed {
    fn eq(&self, other: &Self) -> bool {
        (self.ends == other.ends)
            & (self.seq == other.seq)
            & (self.ack == other.ack)
            & (self.flags == other.flags)
            & (self.syn_mss == other.syn_mss)
            & (self.tos == other.tos)
            & conn::opt_u8_eq(self.hop_limit, other.hop_limit)
            & (self.ts_present == other.ts_present)
            & (self.ts_val == other.ts_val)
            & (self.ts_ecr == other.ts_ecr)
    }
}

impl Eq for Owed {}

impl Owed {
    const fn wire_len(&self) -> usize {
        if self.ts_present {
            segment::FIXED_LEN + 12
        } else if self.syn_mss != 0 {
            segment::FIXED_LEN + 4
        } else {
            segment::FIXED_LEN
        }
    }
}

/// The resets a host holds for sending at once by default
/// ([`Config::resets`]).
pub const RESETS: usize = 4;

/// The row lookup made before the general path: the row `find_for`
/// names, that it names none, or no lookup yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lookup {
    /// `find_for` names this row.
    Found(usize),
    /// `find_for` names no row.
    Missing,
    /// No lookup was made.
    Unlooked,
}

/// What became of a segment from IP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Arrived {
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
    /// For no row: answered by the CLOSED rules.
    Closed,
    /// For no row: a listener cookie SYN,ACK was queued.
    Cookie,
}

/// The segment `prepare` chose: a reply the host owes or a row's segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Prepared {
    /// None.
    Nothing,
    /// The queued control reply `chosen_owed` names.
    Reset,
    /// The segment of the row at this index, built in the host's `built`.
    Row(usize),
}

/// Bit in `Tcp::deferred_mask`: at least one row has `COLD_DEFERRED` set.
pub(crate) const DEFERRED_ROWS: u8 = 0x01;
/// Bit in `Tcp::deferred_mask`: the first reply in `owed`, and the
/// `owed_behind` after it, were deferred by the layer below at `deferred_at`.
pub(crate) const DEFERRED_OWED: u8 = 0x02;

/// The host, its rows, and its queued control replies in the arenas `M` names.
pub struct Tcp<M: Memory> {
    /// The rows.
    ///
    /// Public because the stack's fused egress (`crates/stack/src/tx.rs`, translated
    /// and proved) reads it.
    pub(crate) rows: M::Rows,
    /// The control replies owed, `owed_len` from `owed_start` round, in the owed
    /// arena.
    pub(crate) owed: M::Owed,
    /// Where the first owed lies.
    pub(crate) owed_start: usize,
    /// How many.
    pub(crate) owed_len: usize,
    /// How many of them wait behind the first, with `DEFERRED_OWED` set: the
    /// layer below has no link address for their peers yet. They hold back no
    /// reply to another peer (RFC 4861 section 7.2.2: "for each neighbor,
    /// retain a small queue of packets").
    pub(crate) owed_behind: usize,
    /// The secret key of the ISN's keyed function `F()` (RFC 6528 section
    /// 3, RFC 9293 section 3.4.1), from the caller's entropy.
    pub(crate) key: [u8; 32],
    cookies: Option<cookie::CookieCodec>,
    /// The host clock when the last cookie SYN,ACK was written since the key
    /// was set, if one was.
    cookie_sent_at: Option<u64>,
    /// The device IP MTU a SYN cookie is confirmed at: zero, except while
    /// `take_cookie_ack` takes a segment that may confirm one.
    cookie_ack_mtu: u32,
    /// The generation of the last name an OPEN gave. Every OPEN takes the
    /// next one, so a name is never given twice in the host's life, even
    /// to a row that settled and is opened again.
    pub(crate) generation: u64,
    /// The row a pull looks at first.
    pub(crate) turn: usize,
    /// What `prepare` chose.
    ///
    /// Public because the stack's fused egress (`crates/stack/src/tx.rs`, translated
    /// and proved) reads it.
    pub(crate) prepared: Prepared,
    /// The row's segment `prepare` chose, built, kept in place for `emit`
    /// to write.
    pub(crate) built: Built,
    /// Fast-path flag: true only when at least one row has a pending upward
    /// report for `pull` (0 extra work on steady-state hot path).
    pub(crate) reports_owed: bool,
    /// Fast-path flag: true only when at least one row has pending negative
    /// delivery advice for IP (`ADVISE_DELIVPROB`, RFC 9293 §3.8.3 (b)).
    ///
    /// Public because the stack's fused egress (`crates/stack/src/tx.rs`, translated
    /// and proved) reads it.
    pub(crate) advice_owed: bool,
    /// What the last ICMP error [`Tcp::report`] took reports of a path,
    /// when it was a Fragmentation Needed or Packet Too Big quoting a
    /// sequence number of a connection's in SND.UNA up to SND.MAX: IP may
    /// lower the path MTU (Linux `tcp_v4_err` checks the sequence number
    /// before `tcp_v4_mtu_reduced`). The layer that hands TCP its errors
    /// reads and clears it.
    pub(crate) too_big: Option<TooBig>,
    /// The device's IP MTU, which TCP reads segments at: the local MSS of
    /// a passive open, a TIME-WAIT handoff or a cookie handshake comes
    /// from it (RFC 9293 section 3.7.1: `MMS_R`); zero selects the
    /// standalone defaults.
    pub(crate) device_mtu: u32,
    /// The caller's clock in microseconds, which an initial sequence number
    /// is chosen by; every other time of TCP's is in whole milliseconds.
    pub(crate) micros: u64,
    /// Fast-path bitmask: `DEFERRED_ROWS` when at least one row was deferred,
    /// `DEFERRED_OWED` when the first owed reply was deferred at `deferred_at`.
    pub(crate) deferred_mask: u8,
    /// Timestamp `now` at which outputs were deferred by the layer below.
    pub(crate) deferred_at: u64,
    /// A SEND left text on a connection with nothing in flight and no persist
    /// timer, or an active OPEN left a SYN with no number, and
    /// [`Tcp::held_text_waits`] has not run since. While it is false, the text
    /// a connection holds back has its timer, or was put off by the layer
    /// below.
    pub(crate) text_untimed: bool,
    /// Host-wide monotonic clock (maximum `now` seen across all host entries),
    /// matching `Rfc.clock l now = max (latest l) now`.
    pub(crate) clock: u64,
    /// The flow table: for each bucket of two ports (`flow_of`), up to
    /// `FLOW_WAYS` rows that held a connection with those ports when a
    /// segment for it was last found by the scan. A hint: a row it names is
    /// used only after `matches_peer` says it is the segment's connection.
    ///
    /// It is written in two places, cleared by `Tcp::new` and one entry by
    /// `file`, and read only by `find_in_flows`; no open, close or
    /// hand-off touches it, and an entry for a row that is no longer that
    /// connection costs a compare, never a wrong row. Its limits:
    ///
    /// - A bucket names 4 rows. With connections spread evenly, the share
    ///   that find their bucket full and stay on the scan is 0.0% at 64
    ///   connections, 0.4% at 256, 3.8% at 512, 19.5% at 1,024 and 75% at
    ///   4,096. The scan is what every segment cost without the table.
    /// - A peer that picks its source ports can fill a bucket with its own
    ///   connections; the others in that bucket then pay the scan.
    /// - Only predicted segments (header prediction in `take_predicted`)
    ///   read it. The scan in `take_general` finds SYN, FIN, RST, URG, ECE
    ///   and CWR segments, headers other than 20 or 32 octets (SACK blocks),
    ///   and every segment `take_predicted` declines. A connection's first
    ///   predicted segment pays the scan once, and is filed then.
    /// - The listener lookup, the TIME-WAIT hand-off's listener-only
    ///   lookup, `connection` (ICMP errors) and `connect_conflicts`
    ///   (active OPEN) stay scans.
    pub(crate) flows: [[u16; FLOW_WAYS]; FLOW_BUCKETS],
}

impl<M: Memory> Clone for Tcp<M>
where
    M::Rows: Clone,
    M::Owed: Clone,
{
    fn clone(&self) -> Self {
        Self {
            rows: self.rows.clone(),
            owed: self.owed.clone(),
            owed_start: self.owed_start,
            owed_len: self.owed_len,
            owed_behind: self.owed_behind,
            key: self.key,
            cookies: self.cookies,
            cookie_sent_at: self.cookie_sent_at,
            cookie_ack_mtu: self.cookie_ack_mtu,
            generation: self.generation,
            turn: self.turn,
            prepared: self.prepared,
            built: self.built,
            reports_owed: self.reports_owed,
            advice_owed: self.advice_owed,
            too_big: self.too_big,
            device_mtu: self.device_mtu,
            micros: self.micros,
            deferred_mask: self.deferred_mask,
            deferred_at: self.deferred_at,
            text_untimed: self.text_untimed,
            clock: self.clock,
            flows: self.flows,
        }
    }
}

/// The ends of a segment that arrived over `network` (remote source),
/// with its ports, seen from this host.
#[must_use]
pub(crate) const fn ends_of(network: &Network, source_port: u16, destination_port: u16) -> Ends {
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
pub(crate) const fn same_ends(a: &Ends, b: &Ends) -> bool {
    if (a.local_port != b.local_port) | (a.remote_port != b.remote_port) {
        return false;
    }
    same_addresses(&a.network, &b.network)
}

/// Whether two networks have the same local and the same remote address.
const fn same_addresses(a: &Network, b: &Network) -> bool {
    match (*a, *b) {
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

/// Brings the reply `nth` after the place `start` of the ring `places` to
/// `start`. Each one before it moves one place on.
const fn bring_to_front(places: &mut [Owed], start: usize, nth: usize) {
    let size = places.len();
    let mut left = nth;
    while left > 0 {
        let from = place_after(start, left, size);
        left -= 1;
        places.swap(from, place_after(start, left, size));
    }
}

/// The microseconds of a tick of the ISN clock M (RFC 9293 section 3.4.1).
const ISN_TICK_MICROS: u64 = 4;

/// The local and remote addresses of `network`, a network as a segment
/// this host sends reads it (local source).
#[must_use]
pub(crate) const fn addresses_of(network: &Network) -> (Address, Address) {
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

/// The ISN of the connection with `ends` whose number is chosen at `micros`,
/// in microseconds.
///
/// "ISN = M + F(localip, localport, remoteip, remoteport, secretkey)" (RFC
/// 6528 section 3, RFC 9293 section 3.4.1, MUST-8 and MUST-9): M is the clock
/// that ticks every 4 microseconds, taken modulo 2^32; `F()` is the keyed pseudorandom function of `key` (core's
/// `isn_hash`).
#[must_use]
#[cold]
#[inline(never)]
pub(crate) fn isn(key: &[u8; 32], ends: &Ends, micros: u64) -> u32 {
    let (local, remote) = addresses_of(&ends.network);
    let offset = isn_hash(key, &local, ends.local_port, &remote, ends.remote_port);
    offset.wrapping_add((micros / ISN_TICK_MICROS) as u32)
}

/// Per-connection timestamp clock offset (RFC 7323 section 7.1, RECOMMENDED).
///
/// Derived from `key` and the connection 4-tuple via a domain-separated
/// SipHash-2-4 input so it is independent of the ISN offset while preserving
/// RFC 6191 timestamp monotonicity across incarnations of the same 4-tuple.
#[must_use]
#[cold]
#[inline(never)]
pub(crate) fn ts_offset(key: &[u8; 32], ends: &Ends) -> u32 {
    let (local, remote) = addresses_of(&ends.network);
    ts_offset_hash(key, &local, ends.local_port, &remote, ends.remote_port)
}

#[inline]
const fn source_syns(source: DatagramSource) -> Syns {
    match source {
        DatagramSource::Broadcast | DatagramSource::Anycast => Syns::Ignored,
        _ => Syns::Taken,
    }
}

/// Whether the destination is a broadcast or multicast address. TCP
/// silently discards every segment addressed to one, whatever class the
/// carrier gave the delivery (RFC 1122 section 4.2.3.14, "Silently discard
/// seg to bcast/mcast addr"; RFC 9293 section 3.9.2.3).
#[inline]
const fn destination_group(endpoints: DatagramEndpoints) -> bool {
    match endpoints {
        DatagramEndpoints::V4 { destination, .. } => {
            (destination >> 28 == 14) | (destination == u32::MAX)
        }
        DatagramEndpoints::V6 { destination, .. } => destination >> 120 == 0xff,
    }
}

/// Whether the segment asks to open a connection: SYN, without RST and without ACK.
#[inline]
const fn asks_to_open(segment: &[u8]) -> bool {
    segment.len() >= segment::FIXED_LEN && segment[13] & (SYN | RST | ACK) == SYN
}

/// The logical pair used for connection lookup and the segment checksum.
#[inline]
const fn transport_network(endpoints: DatagramEndpoints) -> Network {
    match endpoints {
        DatagramEndpoints::V4 {
            source,
            destination,
        } => Network::V4 {
            source,
            destination,
        },
        DatagramEndpoints::V6 {
            source,
            destination,
        } => Network::V6 {
            source,
            destination,
        },
    }
}

/// The addresses of an IP header as TCP's pseudo-header reads them; `None`
/// when the two are of different families.
#[must_use]
pub(crate) const fn network_of(source: Address, destination: Address) -> Option<Network> {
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

/// The SEND of a segment over `network` with per-connection `tos` (Diffserv /
/// ECN, RFC 9293 MUST-48, RFC 3168) and `hop_limit` (TTL, RFC 9293 MUST-49).
///
/// Its addresses and protocol, path MTU discovery when allowed by the path,
/// no options, and the segment's length (RFC 1122
/// 3.4 SEND's `len`), the segment written in place behind IP's header.
#[must_use]
pub(crate) const fn send_of_with(
    network: &Network,
    len: usize,
    tos: u8,
    hop_limit: Option<u8>,
) -> ToIp {
    let (source, destination) = addresses_of(network);
    IpSend {
        source,
        destination,
        protocol: PROTOCOL,
        tos,
        hop_limit,
        df_mode: DfMode::Want,
        options: (),
        payload: length(len),
        receiver_limit: None,
        initializing: false,
    }
}

/// A reset owed for nothing: the value of an empty place of the owed
/// arena.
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
    syn_mss: 0,
    tos: 0,
    hop_limit: None,
    ts_present: false,
    ts_val: 0,
    ts_ecr: 0,
};

/// TCP's protocol number.
pub const PROTOCOL: u8 = 6;

/// The place after `at` in a ring of `size` places.
const fn after(at: usize, size: usize) -> usize {
    if at + 1 < size { at + 1 } else { 0 }
}

/// The place `nth` after `start` in a ring of `size` places, `nth` at most
/// `size`.
const fn place_after(start: usize, nth: usize, size: usize) -> usize {
    let left = size - start;
    if nth < left { start + nth } else { nth - left }
}

/// How many buckets the flow table has (a power of two).
pub(crate) const FLOW_BUCKETS: usize = 256;
/// How many rows one bucket names.
pub(crate) const FLOW_WAYS: usize = 4;
/// No row. A row whose number is not below this is never named: the scan finds it.
pub(crate) const FLOW_NONE: u16 = u16::MAX;

/// The bucket of a connection with local port `local` and remote port
/// `remote`: the top eight bits of a multiplicative hash of the two.
#[inline]
#[must_use]
pub(crate) const fn flow_of(local: u16, remote: u16) -> usize {
    let ports = ((local as u32) << 16) | (remote as u32);
    ((ports.wrapping_mul(0x9E37_79B1) >> 24) as usize) & (FLOW_BUCKETS - 1)
}

/// Big-endian 32 bits at `at` in `bytes`.
#[inline]
const fn be32(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

impl<M: Memory> Tcp<M> {
    /// A host for `config` on the arenas `arenas`, the key of its ISNs
    /// `key`; `None` when an arena has fewer places than `config` says, a
    /// place below `arenas.rows.count()` holds no row, or the owed arena has
    /// no place (a host that can hold no reset could take no segment).
    ///
    /// An arena can also be too large. Each buffer of a row and the owed
    /// arena are at most [`MAX_HALF`], half of `usize::MAX`.
    #[must_use]
    pub fn new(config: &Config, mut arenas: Arenas<M>, key: [u8; 32]) -> Option<Self> {
        if arenas.rows.count() < config.connections {
            return None;
        }
        let owed = arenas.owed.as_ref().len();
        if (owed < config.resets) | (owed == 0) | (owed > MAX_HALF) {
            return None;
        }
        if !memory::buffers_fit(&arenas.rows) {
            return None;
        }
        memory::reset_rows(&mut arenas.rows);
        Some(Self {
            rows: arenas.rows,
            owed: arenas.owed,
            owed_start: 0,
            owed_len: 0,
            owed_behind: 0,
            key,
            cookies: None,
            cookie_sent_at: None,
            cookie_ack_mtu: 0,
            generation: 0,
            turn: 0,
            prepared: Prepared::Nothing,
            built: Built::NONE,
            reports_owed: false,
            advice_owed: false,
            too_big: None,
            device_mtu: 0,
            micros: 0,
            deferred_mask: 0,
            deferred_at: FAR,
            text_untimed: false,
            clock: 0,
            flows: [[FLOW_NONE; FLOW_WAYS]; FLOW_BUCKETS],
        })
    }

    /// Sets the device's IP MTU TCP reads segments at, whose MSS an active
    /// or a passive OPEN offers (RFC 9293 section 3.7.1); zero selects the
    /// standalone defaults.
    pub const fn set_device_mtu(&mut self, mtu: u32) {
        self.device_mtu = mtu;
    }

    /// Sets the caller's clock in microseconds. The calls after it are made
    /// in its millisecond. An initial sequence number needs the finer time,
    /// since its clock ticks every 4 microseconds (RFC 9293 section 3.4.1).
    pub const fn set_micros(&mut self, micros: u64) {
        self.micros = micros;
    }

    /// Enables SYN cookies with independently sourced entropy for this host.
    pub const fn set_cookie_key(&mut self, key: CookieKey) {
        self.cookies = Some(cookie::CookieCodec::new(key));
        self.cookie_sent_at = None;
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

    /// The row whose connection a segment belongs to: a synchronizing or
    /// synchronized row with its ends, or else a row in LISTEN on the
    /// local port. It compares against the incoming `network`
    /// (peer as source) and ports in place without copying `Network` into
    /// `Ends` on the hot path.
    #[allow(
        clippy::inline_always,
        reason = "inlining into Tcp::take avoids materializing 56-byte Ends on established segments"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn find_for(
        &self,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        self.find_for_with::<false>(network, source_port, destination_port)
    }

    /// Finds a matching connection, or else a matching listener: the first
    /// bound to the segment's address, else the first bound to none, as Linux
    /// does (`__inet_lookup_listener`). A TIME-WAIT hand-off looks for a
    /// listener only.
    #[allow(
        clippy::inline_always,
        reason = "a scan of a few rows costs less than the call"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn find_for_with<const LISTENER_ONLY: bool>(
        &self,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        let count = self.rows.count();
        // The listeners so far; `count` is none.
        let mut bound = count;
        let mut unbound = count;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                match matches_peer(row, network, source_port, destination_port) {
                    Match::Connection => {
                        if !LISTENER_ONLY {
                            return Some(at);
                        }
                    }
                    Match::Listener => {
                        if matches!(row.bound, Bound::Any) {
                            if unbound == count {
                                unbound = at;
                            }
                        } else if bound == count {
                            bound = at;
                        }
                    }
                    Match::No => {}
                }
            }
            at += 1;
        }
        let listener = if bound < count { bound } else { unbound };
        if listener < count {
            Some(listener)
        } else {
            None
        }
    }

    /// The row a segment's connection is in, without the scan: the row at
    /// place 0 when it is that connection, else a row the flow table names
    /// that is. `None` says only that neither was; `find_for` then decides.
    #[allow(
        clippy::inline_always,
        reason = "inlined into Tcp::take, a host of one row runs the scan's first step and no more"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn find_filed(
        &self,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        let count = self.rows.count();
        if 0 < count
            && let Some(row) = self.rows.row(0)
            && matches!(
                matches_peer(row, network, source_port, destination_port),
                Match::Connection
            )
        {
            return Some(0);
        }
        self.find_in_flows(count, network, source_port, destination_port)
    }

    /// The rows the segment's bucket names, in order: the first that is the
    /// segment's connection.
    #[allow(
        clippy::inline_always,
        reason = "out of line, its register saves and restores cost more than the lookup"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn find_in_flows(
        &self,
        count: usize,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        let bucket = flow_of(destination_port, source_port);
        let mut way = 0;
        while way < FLOW_WAYS {
            let at = self.flows[bucket][way] as usize;
            if at < count
                && let Some(row) = self.rows.row(at)
                && matches!(
                    matches_peer(row, network, source_port, destination_port),
                    Match::Connection
                )
            {
                return Some(at);
            }
            way += 1;
        }
        None
    }

    /// Whether the row at `at` is a connection whose ports fall in `bucket`.
    fn flow_holds(&self, at: usize, bucket: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => {
                !matches!(row.incarnation.state, State::Closed | State::Listen)
                    && flow_of(
                        row.incarnation.ends.local_port,
                        row.incarnation.ends.remote_port,
                    ) == bucket
            }
            None => false,
        }
    }

    /// Names the row at `at` in `bucket`, unless it is there already: in the
    /// first way that names no connection of this bucket. A full bucket is
    /// left as it is, and the scan goes on finding the row.
    #[inline(never)]
    fn file(&mut self, at: usize, bucket: usize) {
        if at >= FLOW_NONE as usize {
            return;
        }
        let mut free = FLOW_WAYS;
        let mut way = 0;
        while way < FLOW_WAYS {
            let named = self.flows[bucket][way] as usize;
            if named == at {
                return;
            }
            if (free == FLOW_WAYS) && !self.flow_holds(named, bucket) {
                free = way;
            }
            way += 1;
        }
        if free < FLOW_WAYS {
            self.flows[bucket][free] = at as u16;
        }
    }

    /// The slot whose passive OPEN still holds this binding when ordinary
    /// lookup finds neither this peer nor a row in LISTEN: the lowest one
    /// bound to the segment's address, else the lowest bound to none.
    #[must_use]
    pub fn exhausted_listener_slot(
        &self,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        if self
            .find_for(network, source_port, destination_port)
            .is_some()
        {
            return None;
        }
        self.persistent_listener_slot(network, destination_port)
    }

    /// The occupied slot that still owns this passive binding: the lowest one
    /// bound to the segment's address, else the lowest bound to none, as for a
    /// row in LISTEN (`find_for_with`). A row in TIME-WAIT still owns it, so a
    /// server that closes first keeps its port for other peers.
    fn persistent_listener_slot(&self, network: &Network, destination_port: u16) -> Option<usize> {
        let count = self.rows.count();
        // The first bound to none; `count` is none.
        let mut unbound = count;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at)
                && let Some(port) = row.listener_port
                && port == destination_port
                && !row.orphaned
                && !matches!(row.incarnation.state, State::Closed)
                && bound_to_peer(row.bound, network)
            {
                if !matches!(row.bound, Bound::Any) {
                    return Some(at);
                }
                if unbound == count {
                    unbound = at;
                }
            }
            at += 1;
        }
        if unbound < count { Some(unbound) } else { None }
    }

    /// The row holding the connection with `ends`, synchronizing or
    /// synchronized; a listener does not count.
    #[must_use]
    pub(crate) fn connection(&self, ends: &Ends) -> Option<usize> {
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
    pub(crate) fn report(&mut self, e: Errored<&[u8]>) {
        #[cfg(test)]
        self.assert_flights();
        self.too_big = None;
        if e.protocol != 6 || e.bytes().len() < 2 {
            return;
        }
        let quoted = e.quoted();
        if quoted.len() < 8 {
            return;
        }
        let network = transport_network(e.quoted_endpoints);
        let v6 = e.ipv6();
        if v6 != matches!(network, Network::V6 { .. }) {
            return;
        }
        // An IPv4 header is IHL x 4 octets, IHL 5 to 15 (RFC 791 section
        // 3.1): a quote naming another length is not a header, and is ignored.
        let header = e.quoted_header_len;
        if !v6 & ((header & 3 != 0) | (header < 20) | (header > 60)) {
            return;
        }
        let (quoted_total_len, quoted_ihl_bytes) = if v6 {
            (0, 0)
        } else {
            (e.quoted_ip_len, e.quoted_header_len)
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
        if matches!(effect, Effect::Abort) {
            row.hard_icmp_close();
        }
        let reported = row.reports.pending;
        if reported {
            self.reports_owed = true;
        }
        if matches!(effect, Effect::Advise) {
            self.advice_owed = true;
        }
    }

    /// Queues a reset for `ends` with per-connection `tos`, `hop_limit`, and
    /// optional RFC 7323 Timestamps option, unless the queue is full. The
    /// `Advise` reply of a passive SYN retry past R1 queues no reset: it
    /// raises the host's negative advice (RFC 9293 section 3.8.3 (b)), full
    /// queue or not. No other arriving segment raises advice, so no other take
    /// reads the row's flag after its arrival.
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
        if matches!(reply, Reply::Advise) {
            self.advice_owed = true;
            return;
        }
        let owed = match reply {
            Reply::None | Reply::Advise => return,
            Reply::Reset(seq) => Owed {
                ends,
                seq,
                ack: 0,
                flags: RST,
                syn_mss: 0,
                tos,
                hop_limit,
                ts_present,
                ts_val,
                ts_ecr,
            },
            Reply::ResetAck(ack) => Owed {
                ends,
                seq: 0,
                ack,
                flags: RST | ACK,
                syn_mss: 0,
                tos,
                hop_limit,
                ts_present,
                ts_val,
                ts_ecr,
            },
        };
        let _ = self.queue_owed(owed);
    }

    /// Holds a rowless reply in the same queue as closed-port resets.
    fn queue_owed(&mut self, owed: Owed) -> bool {
        let places = self.owed.as_mut();
        let size = places.len();
        if self.owed_len >= size {
            return false;
        }
        let mut at = self.owed_start + self.owed_len;
        if at >= size {
            at -= size;
        }
        places[at] = owed;
        self.owed_len += 1;
        true
    }

    /// A segment's octets `bytes` from IP, over `network` (the peer's
    /// address the source), at `now`, a SYN among them taken or ignored as
    /// `syns` says. A reset that belongs to no connection leaves with the
    /// datagram's `traffic_class`, its ECN bits zero, as in Linux. While the host
    /// holds as many resets as it can it takes no segment: one taken might owe
    /// another reset, which would be lost.
    ///
    /// Established, in-order ACK/data segments with standard 20-byte or
    /// 32-byte Timestamps headers, on a row with keep-alives off and none
    /// outstanding from before, qualify as predicted segments (header
    /// prediction). The connection's precomputed `tx_base_sum` helps
    /// validate header fields in registers. Payload octets are copied into
    /// the receive ring's free tail while folding into the checksum. The
    /// copy commits if the checksum verifies to zero. Pure ACKs verify in
    /// registers without invoking `segment::decode`. Every other segment takes
    /// `take_general` with identical RFC 9293/7323/5961 semantics.
    ///
    /// The row of such a segment is looked for first at place 0 and in the
    /// flow table (`find_filed`); only when neither holds its connection
    /// does the scan (`find_for`) run, in `take_unfiled`, which files the
    /// row it found. Either way it is the row `find_for` names. A segment
    /// the header prediction declines goes to the general path with
    /// that lookup (`Lookup`) and the clock already stepped, so neither is
    /// done twice.
    #[allow(
        clippy::too_many_lines,
        reason = "speculative fused RX fast path keeps header words in registers without spilling Seg or Decoded"
    )]
    pub(crate) fn take(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        traffic_class: u8,
        now: u64,
    ) -> Arrived {
        #[cfg(test)]
        self.assert_flights();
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
            {
                match self.find_filed(network, source_port, destination_port) {
                    Some(at) => {
                        if let Some(taken) = self.take_predicted(
                            at,
                            bytes,
                            seq_wire,
                            ack_wire,
                            w3,
                            w4,
                            data_offset,
                            header_len,
                            flags,
                            window,
                            now,
                        ) {
                            return taken;
                        }
                        return self.take_general_looked(
                            network,
                            bytes,
                            syns,
                            traffic_class,
                            now,
                            0,
                            Lookup::Found(at),
                        );
                    }
                    None => {
                        return self.take_unfiled(network, bytes, syns, traffic_class, now);
                    }
                }
            }
        }
        self.take_general_looked(
            network,
            bytes,
            syns,
            traffic_class,
            now,
            0,
            Lookup::Unlooked,
        )
    }

    /// Handles a predicted segment (header prediction) on the row at `at`,
    /// using the header words `take` read. If the row or segment fails the
    /// prediction, it returns `None` without writing anything.
    #[allow(
        clippy::inline_always,
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "inlined at both callers, the header words stay in registers: no struct is built for them"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn take_predicted(
        &mut self,
        at: usize,
        bytes: &[u8],
        seq_wire: u32,
        ack_wire: u32,
        w3: u32,
        w4: u32,
        data_offset: usize,
        header_len: usize,
        flags: u8,
        window: u16,
        now: u64,
    ) -> Option<Arrived> {
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        if !((bytes.len() <= row.incarnation.tx_max_len)
            & matches!(row.incarnation.state, State::Established)
            & (seq_wire == wire(row.incarnation.recv.next))
            & (row.early.len == 0)
            & matches!(row.incarnation.send.fin, Fin::None)
            & matches!(row.incarnation.idle, Idle::Off)
            & (row.incarnation.last_keep_alive == FAR)
            & (row.incarnation.send.window > 0)
            & (window > 0)
            & !reached(row.incarnation.timers.wake, now))
        {
            if matches!(
                row.incarnation.state,
                State::SynReceived
                    | State::FinWait1
                    | State::CloseWait
                    | State::Closing
                    | State::LastAck
            ) {
                return self.take_predicted_state_ack(at, bytes, now);
            }
            return None;
        }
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
            let opt_ok = matches!((ok_ts, row.paws_rejects_fields(flags, ts)), (true, false));
            (opt_ok, sum, ts)
        } else {
            (
                matches!(row.incarnation.agreed.stamps, Stamps::Off),
                0,
                None,
            )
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
                        return Some(Arrived::Dropped);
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
                    return Some(Arrived::Row(at));
                }
            } else {
                let ack = lift_seq(row.incarnation.send.una, ack_wire);
                if (row.incarnation.send.una < ack) & (ack <= row.incarnation.send.max) {
                    if Internet::of_total(hdr_total).value() != 0 {
                        return Some(Arrived::Dropped);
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
                    return Some(Arrived::Row(at));
                }
            }
        }
        None
    }

    /// Handles a predicted segment (header prediction) carrying only an ACK
    /// (no text, no SYN, RST, FIN, URG, ECE or CWR, at RCV.NXT) on the row
    /// at `at` in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK,
    /// at `now`, the host clock `take` stepped. It checks the whole prediction itself; when the
    /// segment is not what it predicts it answers `None` and writes nothing.
    /// It makes the general path's steps for such an
    /// ACK (section 3.10.7.4, fifth check), in its order: the ACK of our
    /// SYN (`ack_of_syn`), SND.UNA and the send window as on an ESTABLISHED
    /// row, then the state's own step (`after_ack`): FIN-WAIT-1 to
    /// FIN-WAIT-2, CLOSING to TIME-WAIT, LAST-ACK to CLOSED.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::too_many_lines,
        reason = "the predicted ACK and the state's own steps, in one body"
    )]
    fn take_predicted_state_ack(&mut self, at: usize, bytes: &[u8], now: u64) -> Option<Arrived> {
        if bytes.len() < segment::FIXED_LEN {
            return None;
        }
        let seq_wire = be32(bytes, 4);
        let ack_wire = be32(bytes, 8);
        let w3 = be32(bytes, 12);
        let data_offset = (w3 >> 28) as usize;
        let flags = ((w3 >> 16) & 0xff) as u8;
        let window = (w3 & 0xffff) as u16;
        let w4 = be32(bytes, 16);
        let header_len = data_offset * 4;
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        if !(matches!(
            row.incarnation.state,
            State::SynReceived
                | State::FinWait1
                | State::CloseWait
                | State::Closing
                | State::LastAck
        ) & ((data_offset == 5) | (data_offset == 8))
            & (bytes.len() == header_len)
            & ((flags & (SYN | RST | FIN | URG | ECE | CWR | ACK)) == ACK)
            & (seq_wire == wire(row.incarnation.recv.next))
            & (row.early.len == 0)
            & matches!(row.incarnation.idle, Idle::Off)
            & (row.incarnation.last_keep_alive == FAR)
            & (row.incarnation.send.window > 0)
            & (window > 0)
            & !reached(row.incarnation.timers.wake, now)
            & !row.incarnation.tw_at_far)
        {
            return None;
        }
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
            let opt_ok = matches!((ok_ts, row.paws_rejects_fields(flags, ts)), (true, false));
            (opt_ok, sum, ts)
        } else {
            (
                matches!(row.incarnation.agreed.stamps, Stamps::Off),
                0,
                None,
            )
        };
        if !opt_ok {
            return None;
        }
        let ack = lift_seq(row.incarnation.send.una, ack_wire);
        if !((row.incarnation.send.una < ack) & (ack <= row.incarnation.send.max)) {
            return None;
        }
        // The pseudo-header from the row's own ends, which are the
        // segment's: the sum the general path's decode checks.
        let ends = &row.incarnation.ends;
        let hdr_total = segment::pseudo_const(&ends.network)
            + u64::from(ends.local_port)
            + u64::from(ends.remote_port)
            + (bytes.len() as u64)
            + u64::from(seq_wire)
            + u64::from(ack_wire)
            + u64::from(w3)
            + u64::from(w4)
            + opt_sum;
        if Internet::of_total(hdr_total).value() != 0 {
            return Some(Arrived::Dropped);
        }
        if now > row.now {
            row.now = now;
        }
        if matches!(row.incarnation.state, State::SynReceived)
            | (row.incarnation.send.una == row.incarnation.send.iss)
        {
            row.ack_of_syn(
                seq_wire,
                u64::from(window) << row.incarnation.agreed.send_shift,
                ack,
            );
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
        if matches!(row.after_ack(), arrive::Step::Go) {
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
                | !matches!(row.incarnation.send.fin, Fin::None)
                | !matches!(row.incarnation.resend, congestion::Resend::No)
                | matches!(row.incarnation.keep_alive_owed, KeepAlive::Owed)
                | (row.incarnation.send.next == row.incarnation.send.iss)
            {
                row.owes = true;
            }
        } else if row.incarnation.ack_owed {
            row.owes = true;
        }
        if row.reports.pending {
            self.reports_owed = true;
        }
        Some(Arrived::Row(at))
    }

    /// The branch for a segment no filed row holds: the scan, then the
    /// header prediction on the row it names, which is then filed.
    /// It reads the header words again from `bytes`, which `take` checked
    /// (at least 20 octets): passing them would keep them live in `take`.
    #[inline(never)]
    fn take_unfiled(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        traffic_class: u8,
        now: u64,
    ) -> Arrived {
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
        let Some(at) = self.find_for(network, source_port, destination_port) else {
            return self.take_general_looked(
                network,
                bytes,
                syns,
                traffic_class,
                now,
                0,
                Lookup::Missing,
            );
        };
        if let Some(taken) = self.take_predicted(
            at,
            bytes,
            seq_wire,
            ack_wire,
            w3,
            w4,
            data_offset,
            header_len,
            flags,
            window,
            now,
        ) {
            if matches!(taken, Arrived::Row(_)) {
                self.file(at, flow_of(destination_port, source_port));
            }
            return taken;
        }
        self.take_general_looked(
            network,
            bytes,
            syns,
            traffic_class,
            now,
            0,
            Lookup::Found(at),
        )
    }

    /// As [`Tcp::take`], for a datagram that may carry ECN's Congestion
    /// Experienced in its `traffic_class` (RFC 3168 section 6.1).
    #[allow(
        clippy::inline_always,
        reason = "a branch in the caller to the path the segment takes"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn take_with_ce(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        traffic_class: u8,
        now: u64,
    ) -> Arrived {
        if traffic_class & 3 != 3 {
            return self.take(network, bytes, syns, traffic_class, now);
        }
        self.take_general(network, bytes, syns, traffic_class, now)
    }

    /// As [`Tcp::take_with_ce`], using the device IP MTU for the local MSS in
    /// passive opens, TIME-WAIT handoffs and cookie handshakes. Zero selects
    /// the standalone defaults.
    #[allow(
        clippy::inline_always,
        reason = "a branch in the caller to the path the segment takes"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn take_with_mtu(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        traffic_class: u8,
        now: u64,
        mtu: u32,
    ) -> Arrived {
        if mtu == 0 {
            return self.take_with_ce(network, bytes, syns, traffic_class, now);
        }
        if bytes.len() >= segment::FIXED_LEN && (bytes[13] & SYN) == 0 {
            if self.cookie_sent_at.is_none() {
                return self.take_with_ce(network, bytes, syns, traffic_class, now);
            }
            return self.take_cookie_ack(network, bytes, syns, traffic_class, now, mtu);
        }
        self.take_general_with_mtu(network, bytes, syns, traffic_class, now, mtu)
    }

    /// A segment without SYN once a cookie SYN,ACK has been sent. With ACK
    /// and without RST it may confirm the cookie, which seats it at the
    /// device MTU: `take` takes it with `mtu` in `cookie_ack_mtu`, which only
    /// the cookie's seating reads. Every other segment is taken as without
    /// the MTU.
    #[allow(
        clippy::inline_always,
        reason = "the caller ignores what take answers, so take need not compute it"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn take_cookie_ack(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        traffic_class: u8,
        now: u64,
        mtu: u32,
    ) -> Arrived {
        if mtu == 0 || bytes[13] & (ACK | RST) != ACK {
            return self.take_with_ce(network, bytes, syns, traffic_class, now);
        }
        if traffic_class & 3 == 3 {
            return self.take_general_with_mtu(network, bytes, syns, traffic_class, now, mtu);
        }
        self.cookie_ack_mtu = mtu;
        let arrived = self.take(network, bytes, syns, traffic_class, now);
        self.cookie_ack_mtu = 0;
        arrived
    }

    /// General RFC 9293 segment reception path for handshake, control,
    /// out-of-order, non-standard option, and unmatched segments.
    #[allow(clippy::inline_always, reason = "a call straight to the general path")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn take_general(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        traffic_class: u8,
        now: u64,
    ) -> Arrived {
        self.take_general_with_mtu(network, bytes, syns, traffic_class, now, 0)
    }

    /// General RFC 9293 segment reception path using `mtu` as the device's IP
    /// MTU for the local MSS (`0` for the standalone defaults).
    #[cold]
    #[inline(never)]
    fn take_general_with_mtu(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        traffic_class: u8,
        now: u64,
        mtu: u32,
    ) -> Arrived {
        let now = self.step_clock(now);
        self.take_general_looked(
            network,
            bytes,
            syns,
            traffic_class,
            now,
            mtu,
            Lookup::Unlooked,
        )
    }

    /// The general path on the host clock `now`, already stepped, with
    /// the row lookup the caller made (`looked`).
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_lines, clippy::too_many_arguments)]
    fn take_general_looked(
        &mut self,
        network: &Network,
        bytes: &[u8],
        syns: Syns,
        traffic_class: u8,
        now: u64,
        mtu: u32,
        looked: Lookup,
    ) -> Arrived {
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
        let found = match looked {
            Lookup::Found(at) => Some(at),
            Lookup::Missing => None,
            Lookup::Unlooked => self.find_for(network, source_port, destination_port),
        };
        let Some(at) = found else {
            if let Some(reply) = self.cookie_overflow(network, decoded, &seg, now, mtu) {
                return reply;
            }
            if self.owed_len == self.owed.as_ref().len() {
                return Arrived::Untaken;
            }
            let ends = ends_of(network, source_port, destination_port);
            self.owe_with_ts(
                ends,
                arrive::reset_for(seg),
                traffic_class & 0xfc,
                None,
                seg_ts_present,
                0,
                seg_ts_ecr,
            );
            return Arrived::Closed;
        };
        let at = if self.tick_row_for_take(at, now) {
            let Some(at2) = self.find_for(network, source_port, destination_port) else {
                if let Some(reply) = self.cookie_overflow(network, decoded, &seg, now, mtu) {
                    return reply;
                }
                // An arriving RST is never answered (RFC 9293 3.10.7.1), so
                // it needs no reset slot.
                if (self.owed_len == self.owed.as_ref().len()) & !has(seg.flags, RST) {
                    return Arrived::Untaken;
                }
                let ends = ends_of(network, source_port, destination_port);
                self.owe_with_ts(
                    ends,
                    arrive::reset_for(seg),
                    traffic_class & 0xfc,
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
        self.confirm_cookie(at, network, decoded, &seg, syns, now, mtu);
        // A SYN that may reopen a TIME-WAIT row (RFC 9293 3.6.1 MAY-2, RFC
        // 6191) goes to a record in LISTEN on the port, as a new connection:
        // the TIME-WAIT record ends. When no listener can take the SYN,
        // the TIME-WAIT row handles it.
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
            mtu,
        );
        let tw = at;
        let at = match handed {
            Some(listener) => listener,
            None => at,
        };
        if self.owed_len == self.owed.as_ref().len()
            && (self.row_would_owe_reset(at, &seg)
                || self.syn_would_owe_reset(at, &seg, decoded.options.mss, network, mtu))
        {
            return Arrived::Untaken;
        }
        let prev_max = match handed {
            Some(_) => match self.rows.row_mut(tw) {
                Some(row) => {
                    let prev_max = row.incarnation.send.max;
                    row.end_time_wait();
                    self.reports_owed = true;
                    Some(prev_max)
                }
                None => None,
            },
            None => None,
        };
        let (reply, reported, rst_tos, rst_hop, rst_ts_val) = match self.rows.row_mut(at) {
            Some(row) => {
                let before = row.incarnation.state;
                let r = if mtu == 0 {
                    arrive_row_with(
                        row,
                        &self.key,
                        self.micros,
                        decoded,
                        seg,
                        bytes,
                        network,
                        source_port,
                        destination_port,
                        traffic_class & 3 == 3,
                        tw_offers,
                        now,
                    )
                } else {
                    arrive_row_with_mtu(
                        row,
                        &self.key,
                        self.micros,
                        decoded,
                        seg,
                        bytes,
                        network,
                        source_port,
                        destination_port,
                        traffic_class & 3 == 3,
                        tw_offers,
                        now,
                        mtu,
                    )
                };
                settle_taken_syn(row, before, prev_max, &self.key, self.micros, now);
                // The reset is of the connection the segment came to, if there
                // was one. One using Timestamps puts its clock in it.
                let (tos, hop, ts_val) =
                    if matches!(r, Reply::None) | matches!(before, State::Closed | State::Listen) {
                        (traffic_class & 0xfc, None, 0)
                    } else {
                        (
                            row.tx_tos(0, 0, RST),
                            row.settings.hop_limit,
                            row.reset_tsval(),
                        )
                    };
                (r, row.reports.pending, tos, hop, ts_val)
            }
            None => (Reply::None, false, 0, None, 0),
        };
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
    fn tick_row_for_take(&mut self, at: usize, now: u64) -> bool {
        let (closed, expired_reported, expired_advised) = match self.rows.row_mut(at) {
            Some(row) => {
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
                    row.reports.pending,
                    row.incarnation.retrans.negative_advice_owed,
                )
            }
            None => (false, false, false),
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
    /// Covers RFC 9293 §3.10.7.2 LISTEN+ACK, §3.10.7.3 SYN-SENT bad ACK or
    /// unsent timestamp echo, §3.10.7.4 SYN-RECEIVED bad ACK, CLOSED non-RST,
    /// or an expired timer that closes the row before processing. Checked only
    /// when `self.owed` is full so no owed reset is silently dropped while open
    /// connections continue taking segments.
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
                    (ack <= row.incarnation.send.iss)
                        || (ack > row.incarnation.send.max)
                        || row.echoes_unsent(seg.stamps)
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

    #[allow(clippy::too_many_arguments)]
    fn time_wait_handoff(
        &self,
        at: usize,
        network: &Network,
        source_port: u16,
        destination_port: u16,
        seg: &Seg,
        mss: Option<u16>,
        mtu: u32,
    ) -> (bool, Option<usize>) {
        if !has(seg.flags, SYN) {
            return (false, None);
        }
        let Some(previous) = self.rows.row(at) else {
            return (false, None);
        };
        let current_offer = previous.settings.offer_timestamps;
        if !matches!(previous.incarnation.state, State::TimeWait) {
            return (current_offer, None);
        }
        let Some(listener) = self.find_for_with::<true>(network, source_port, destination_port)
        else {
            return (current_offer, None);
        };
        let Some(next) = self.rows.row(listener) else {
            return (current_offer, None);
        };
        let offers = next.settings.offer_timestamps;
        if !previous.may_hand_off_time_wait(seg, offers) {
            return (offers, None);
        }
        if self.syn_would_owe_reset(listener, seg, mss, network, mtu) {
            // Keep the freshness decision when the donor takes this SYN.
            return (offers, None);
        }
        (offers, Some(listener))
    }

    /// Whether a SYN would leave no send room and owe a reset.
    ///
    /// An active open reads the connection's path allowance. A listener
    /// checks the device MTU because the peer's minimum MSS already leaves
    /// room for the Timestamp option.
    #[cold]
    #[inline(never)]
    fn syn_would_owe_reset(
        &self,
        at: usize,
        seg: &Seg,
        mss: Option<u16>,
        network: &Network,
        mtu: u32,
    ) -> bool {
        if !has(seg.flags, SYN) || has(seg.flags, RST) {
            return false;
        }
        let Some(row) = self.rows.row(at) else {
            return false;
        };
        match row.incarnation.state {
            State::SynSent => row.send_mss_for(mss, seg.stamps.is_some()) == 0,
            State::Listen => {
                if mtu == 0 || has(seg.flags, FIN) {
                    return false;
                }
                let overhead = if row.settings.offer_timestamps && seg.stamps.is_some() {
                    arrive::TIMESTAMPS_LEN
                } else {
                    0
                };
                device_mss(network, mtu) <= overhead
            }
            _ => false,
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
                if let Some(len) = self.next_owed() {
                    return Some(len);
                }
                // Every owed reply waits, for the time to move on or for
                // `unblocked`, as a deferred row does: a row's segment goes.
                if let Some((at, len)) = self.choose_rows_cold(eff) {
                    self.prepared = Prepared::Row(at);
                    return Some(len);
                }
                // An abort reset the walk put onto `owed` may go.
                return self.next_owed();
            }
        }
        let count = self.rows.count();
        if count > 0 {
            let start = if self.turn < count { self.turn } else { 0 };
            let mut at = start;
            let mut end = count;
            let chosen = loop {
                if let Some(len) = self.offer(at, now) {
                    break Some(len);
                }
                at += 1;
                if at == end {
                    if end == start || start == 0 {
                        break None;
                    }
                    at = 0;
                    end = start;
                }
            };
            if chosen.is_some() {
                return chosen;
            }
        }
        self.prepared = Prepared::Nothing;
        None
    }

    /// Chooses the first owed reply that does not wait: its length. A reply on
    /// the path of an earlier one waits with that one, so those on one path
    /// leave in the order they were owed.
    #[cold]
    #[inline(never)]
    fn next_owed(&mut self) -> Option<usize> {
        while self.chosen_owed() < self.owed_len {
            let nth = self.chosen_owed();
            if !self.follows_same_path(nth) {
                self.prepared = Prepared::Reset;
                return Some(self.owed_at(nth).wire_len());
            }
            self.owed_behind = nth;
        }
        self.prepared = Prepared::Nothing;
        None
    }

    /// The place in the queue, from the first, of the first owed reply that
    /// was not deferred.
    const fn chosen_owed(&self) -> usize {
        if (self.deferred_mask & DEFERRED_OWED) == 0 {
            0
        } else {
            self.owed_behind.saturating_add(1)
        }
    }

    /// The owed reply `nth` from the first.
    fn owed_at(&self, nth: usize) -> &Owed {
        let places = self.owed.as_ref();
        &places[place_after(self.owed_start, nth, places.len())]
    }

    /// Whether one of the owed replies before the `nth` takes its path: goes
    /// from its local address to its remote one with its type of service. IP
    /// may have a next hop for each path (RFC 792), and a local address that
    /// is still tested sends nothing yet (RFC 4862 section 5.4).
    fn follows_same_path(&self, nth: usize) -> bool {
        let owed = self.owed_at(nth);
        let mut earlier = 0;
        while earlier < nth {
            let before = self.owed_at(earlier);
            if same_addresses(&before.ends.network, &owed.ends.network) && before.tos == owed.tos {
                return true;
            }
            earlier += 1;
        }
        false
    }

    /// Cold row walk used when every owed reply is deferred at `now`:
    /// the rows ready to send go while the replies wait. Returns
    /// `Some((row, len))` when a row segment was built, or `None` when no row
    /// has one. A row's abort reset found on the way goes onto `owed`, behind
    /// the deferred ones, and the row is offered once more for its own segment.
    #[cold]
    #[inline(never)]
    fn choose_rows_cold(&mut self, now: u64) -> Option<(usize, usize)> {
        let count = self.rows.count();
        let mut at = if self.turn < count { self.turn } else { 0 };
        let mut seen = 0;
        while seen < count {
            if let Some(len) = self.offer(at, now) {
                match self.prepared {
                    Prepared::Row(row) => return Some((row, len)),
                    Prepared::Reset => {
                        // The row's abort reset went onto `owed`; its own
                        // segment, if it owes one, may go now.
                        self.prepared = Prepared::Nothing;
                        if let Some(len) = self.offer(at, now) {
                            if let Prepared::Row(row) = self.prepared {
                                return Some((row, len));
                            }
                            self.prepared = Prepared::Nothing;
                        }
                    }
                    // `offer` answers a row's segment or a reset it moved.
                    Prepared::Nothing => return None,
                }
            }
            seen += 1;
            at += 1;
            if at == count {
                at = 0;
            }
        }
        None
    }

    /// The device is full and takes no segment at `now`. What the connections
    /// owe waits for the next `prepare`: the timer of a first segment starts,
    /// and the timers due of every connection run (RFC 6298 section 5, RFC 9293
    /// sections 3.8.3 and 3.10.8).
    #[cold]
    #[inline(never)]
    pub fn run_timers(&mut self, now: u64) {
        // What was put off before may be able to send text now that waited then.
        self.unblocked();
        self.put_off_firsts(now);
        self.unblocked();
        let now = self.step_clock(now);
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row_mut(at) {
                if row.incarnation.timers.wake <= now {
                    let (reported, advised) = tick_if_not_deferred(row, now);
                    self.reports_owed |= reported;
                    self.advice_owed |= advised;
                }
                self.reports_owed |= row.end_half_open(now);
            }
            at += 1;
        }
    }

    /// Puts off every first segment owed at `now`, as a layer below does that
    /// cannot send it yet: its retransmission timer runs from here, whether it
    /// finds room or not. For the others nothing is to be done: their timer
    /// runs. The connections send in the same turn after it as before.
    fn put_off_firsts(&mut self, now: u64) {
        let turn = self.turn;
        // The clock doesn't go back: a timer is due that it has reached.
        let clock = if now < self.clock { self.clock } else { now };
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            self.put_off_first(at, now, clock);
            at += 1;
        }
        self.turn = turn;
    }

    /// Puts off the first segment of the row at `at`, and the owed replies that
    /// go before it, at `now`, when the host's clock shows `clock`.
    fn put_off_first(&mut self, at: usize, now: u64, clock: u64) {
        while self.first_waits(at, clock) {
            self.turn = at;
            if self.prepare(now).is_none() {
                return;
            }
            self.deferred(now);
        }
    }

    /// Whether the row at `at` owes a first segment with no timer, or may owe
    /// one now that a timer of it is due at `clock`.
    fn first_waits(&self, at: usize, clock: u64) -> bool {
        match self.rows.row(at) {
            Some(row) => (row.incarnation.timers.wake <= clock) || (row.owes && row.first_waits()),
            None => false,
        }
    }

    /// Whether a row or an owed reply waits for the layer below
    /// (`Layer::deferred`).
    #[must_use]
    pub const fn waits_below(&self) -> bool {
        self.deferred_mask != 0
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
        // An exact closing deadline at FAR still expires.
        if (row.incarnation.timers.wake < FAR)
            || (row.incarnation.tw_at_far
                && matches!(row.incarnation.state, State::TimeWait | State::FinWait2))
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
        let mut planned = plan_row(row, &self.key, self.micros, &mut self.built, eff);
        if planned == PLAN_AGAIN {
            planned = plan_row(row, &self.key, self.micros, &mut self.built, eff);
        }
        if planned != 1 {
            return None;
        }
        self.prepared = Prepared::Row(at);
        Some(self.built.length())
    }

    /// Cold path of [`offer`](Self::offer) when `row.incarnation.timers.wake <= eff`: ticks
    /// the row, updates host flags, then plans output.
    #[cold]
    #[inline(never)]
    fn offer_after_tick(&mut self, at: usize, now: u64, eff: u64) -> Option<usize> {
        let (reported, advised) = match self.rows.row_mut(at) {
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
        let mut planned = plan_row(row, &self.key, self.micros, &mut self.built, eff);
        if planned == PLAN_AGAIN {
            planned = plan_row(row, &self.key, self.micros, &mut self.built, eff);
        }
        if planned != 1 {
            return None;
        }
        self.prepared = Prepared::Row(at);
        Some(self.built.length())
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
        Some(self.owed.as_ref()[self.owed_start].wire_len())
    }

    /// Writes the segment `prepare` chose into `out`, as long as it said,
    /// and records that it went.
    pub(crate) fn write_chosen(&mut self, now: u64, out: &mut [u8]) {
        #[cfg(test)]
        self.assert_flights();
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

    /// The segment `prepare` chose can never go: IP answered its SEND with
    /// an error (RFC 1122 3.4). It is recorded as sent, as one lost on the
    /// way: a reset is not owed again (RFC 9293 3.10.7.1 answers the next
    /// segment), and a row's segment goes again on its retransmission
    /// timer, which gives up as the connection's timeouts say (RFC 9293
    /// 3.8.3, R2).
    #[cold]
    #[inline(never)]
    pub(crate) fn unsent_chosen(&mut self, now: u64) {
        #[cfg(test)]
        self.assert_flights();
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

    /// A carrier refused the selected segment and returned its transport
    /// capacity in octets including the TCP header. If that lowers the send
    /// MSS, reselect without advancing SND.NXT. Otherwise treat it as unsent.
    #[cold]
    #[inline(never)]
    pub(crate) fn too_large_chosen(&mut self, now: u64, limit: icmp::Limit) {
        #[cfg(test)]
        self.assert_flights();
        if let Prepared::Row(row) = self.prepared
            && let Some(conn) = self.rows.row_mut(row)
        {
            let before = conn.incarnation.agreed.send_mss;
            conn.limit_segment(limit, 0, 0);
            if conn.incarnation.agreed.send_mss < before {
                self.prepared = Prepared::Nothing;
                self.step_clock(now);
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
    pub(crate) fn clear_deferred(&mut self) {
        let had_rows = (self.deferred_mask & DEFERRED_ROWS) != 0;
        self.deferred_mask = 0;
        self.deferred_at = FAR;
        if had_rows {
            let count = self.rows.count();
            let mut at = 0;
            while at < count {
                if let Some(row) = self.rows.row_mut(at) {
                    row.unblocked();
                }
                at += 1;
            }
        }
    }

    /// The segment `prepare` chose cannot go yet: the layer below answered
    /// `Sending::Later` at `now`. Marks that row (or the head owed reset)
    /// deferred at `now` until time advances or `Layer::unblocked` fires, so
    /// `earliest` stops returning `0` while the layer below resolves and
    /// `turn` advances so other rows can still send.
    #[cold]
    #[inline(never)]
    pub(crate) fn deferred_chosen(&mut self, now: u64) {
        #[cfg(test)]
        self.assert_flights();
        let now = self.step_clock(now);
        match self.prepared {
            Prepared::Row(row) => {
                if let Some(c) = self.rows.row_mut(row) {
                    c.arm_deferred_first(&self.built.plan, now);
                    // Text held back beside a put-off ACK waits from here.
                    c.start_wait();
                    c.put_off(true);
                    c.owes = false;
                }
                self.deferred_mask |= DEFERRED_ROWS;
                self.deferred_at = now;
                let next = row + 1;
                self.turn = if next < self.rows.count() { next } else { 0 };
            }
            Prepared::Reset => {
                if now < FAR - 1 {
                    self.owed_behind = self.chosen_owed();
                    self.deferred_mask |= DEFERRED_OWED;
                    self.deferred_at = now;
                } else {
                    // At the clock's ceiling no later time comes to wait
                    // for: the reply is dropped, as one the layer below
                    // refused (`unsent_chosen`).
                    let _ = self.take_owed();
                }
            }
            Prepared::Nothing => {}
        }
        self.prepared = Prepared::Nothing;
    }

    /// The control reply `chosen_owed` names, taken off the queue.
    fn take_owed(&mut self) -> Owed {
        let nth = self.chosen_owed();
        let places = self.owed.as_mut();
        let size = places.len();
        bring_to_front(places, self.owed_start, nth);
        let owed = places[self.owed_start];
        self.owed_start = after(self.owed_start, size);
        self.owed_len -= 1;
        owed
    }

    /// Writes the queued control reply `chosen_owed` names into `out`.
    #[cold]
    #[inline(never)]
    fn write_reset(&mut self, out: &mut [u8]) {
        let owed = self.take_owed();
        let mut options = Summary::absent();
        if owed.ts_present {
            options.timestamps = Some(segment::Timestamps {
                value: owed.ts_val,
                echo: owed.ts_ecr,
            });
        } else if owed.syn_mss != 0 {
            options.mss = Some(owed.syn_mss);
        }
        let outgoing = Outgoing {
            source_port: owed.ends.local_port,
            destination_port: owed.ends.remote_port,
            sequence: owed.seq,
            acknowledgment: owed.ack,
            flags: owed.flags,
            window: 0,
            urgent: 0,
            options,
        };
        let written = segment::write(&owed.ends.network, &outgoing, &[], owed.wire_len(), out);
        if written && owed.syn_mss != 0 {
            self.cookie_sent_at = Some(self.clock);
        }
    }

    /// The earliest moment the host has work with no new input: now, when
    /// a segment is owed or held text waits for its persist timer to
    /// start; else the earliest deadline of its rows.
    #[must_use]
    pub(crate) fn earliest(&self) -> u64 {
        #[cfg(test)]
        self.assert_flights();
        if self.chosen_owed() < self.owed_len {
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
    /// standalone `Tcp` stays non-quiescent.
    #[cold]
    #[inline(never)]
    fn earliest_deferred(&self) -> u64 {
        // A closed row can leave the aggregate deferred bit set. Only
        // a reset or a row still waiting makes a later clock immediately due.
        let time_advanced = self.clock != self.deferred_at;
        if time_advanced && self.owed_len != 0 {
            return 0;
        }
        let has_deferred_rows = (self.deferred_mask & DEFERRED_ROWS) != 0;
        let floor = if self.deferred_at < FAR - 1 {
            self.deferred_at + 1
        } else {
            FAR - 1
        };
        let ring_free = self.owed_len < self.owed.as_ref().len();
        let count = self.rows.count();
        let mut wake = FAR;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                if has_deferred_rows && (row.incarnation.cold_mask & COLD_DEFERRED) != 0 {
                    // A user timeout reached at this clock ends the connection
                    // at the next poll, put off or not (`tick_if_not_deferred`).
                    if time_advanced || row.incarnation.user_timeout_at <= self.clock {
                        return 0;
                    }
                    let due = row.incarnation.timers.after_put_off(self.deferred_at);
                    wake = seq::min64(wake, seq::min64(seq::max64(due, floor), FAR - 1));
                } else {
                    // A reset the row owes goes only into a free place of the
                    // owed ring (`offer_reset`); with the ring full of deferred
                    // replies, it waits for a place, as deferred work.
                    if row.owes
                        && ((matches!(row.reset, Reset::Owed { .. }) & ring_free)
                            | !matches!(row.plan(), Planned::Nothing))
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
            let terminal = self.earliest_near_max();
            // Let a poll settle any remaining work at the clock ceiling.
            if time_advanced && terminal < FAR {
                return 0;
            }
            return terminal;
        }
        wake
    }

    /// Whether another row (excluding `skip`) already holds an active TCB
    /// with `ends`.
    #[must_use]
    pub(crate) fn connect_conflicts(&self, skip: usize, ends: &Ends) -> bool {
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

    /// Whether a SYN,ACK with a cookie for `ends` waits in `self.owed`.
    #[inline]
    fn cookie_waits(&self, ends: &Ends) -> bool {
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
            let owed = &places[at];
            if has(owed.flags, SYN) && same_ends(&owed.ends, ends) {
                return true;
            }
            at = after(at, size);
            seen += 1;
        }
        false
    }

    /// Whether an active OPEN in row `skip` finds `ends` in use: another row
    /// has a connection between them, or a SYN,ACK with a cookie for them
    /// waits.
    fn ends_in_use(&self, skip: usize, ends: &Ends) -> bool {
        self.connect_conflicts(skip, ends) || self.cookie_waits(ends)
    }

    /// Checks whether row `at` can be reused for a new OPEN (a generation
    /// left to give, no unread upward report, and any pending abort reset
    /// can be flushed into `self.owed`).
    #[inline]
    fn row_reusable(&self, at: usize) -> bool {
        let Some(row) = self.rows.row(at) else {
            return false;
        };
        if (self.generation == u64::MAX) | row.reports.pending {
            return false;
        }
        let reset = row.reset;
        matches!(reset, Reset::None) | (self.owed_len < self.owed.as_ref().len())
    }

    /// Flushes any pending abort reset on row `at` into `self.owed`.
    #[inline]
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

    /// Whether row `i` owes a reset that leaves before a SYN for `ends` is
    /// sent from row `at`, or a segment that opens is answered: that row's own,
    /// or one for `ends`.
    #[inline]
    fn reset_first(rows: &M::Rows, i: usize, at: usize, ends: &Ends) -> bool {
        let Some(row) = rows.row(i) else {
            return false;
        };
        match &row.reset {
            Reset::None => false,
            Reset::Owed { ends: owed, .. } => i == at || same_ends(owed, ends),
        }
    }

    /// The number of the resets that leave before a SYN for `ends` is sent from
    /// row `at`, or answered (`at` is then past the last row).
    fn resets_first(&self, at: usize, ends: &Ends) -> usize {
        let count = self.rows.count();
        let mut resets = 0;
        let mut i = 0;
        while i < count {
            if Self::reset_first(&self.rows, i, at, ends) {
                resets += 1;
            }
            i += 1;
        }
        resets
    }

    /// Flushes the resets that `resets_first` counts into `self.owed`.
    fn flush_resets_first(&mut self, at: usize, ends: &Ends) {
        let count = self.rows.count();
        let mut i = 0;
        while i < count {
            if Self::reset_first(&self.rows, i, at, ends) {
                self.flush_row_reset(i);
            }
            i += 1;
        }
    }

    /// Whether the segment may open a connection: a SYN, or an ACK that may
    /// confirm a cookie.
    #[allow(
        clippy::inline_always,
        reason = "a few instructions before every segment"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    const fn may_open(&self, segment: &[u8]) -> bool {
        asks_to_open(segment)
            || self.cookie_sent_at.is_some()
                && segment.len() >= segment::FIXED_LEN
                && segment[13] & (SYN | RST | ACK) == ACK
    }

    /// Before a segment that may open a connection is answered: runs the timers
    /// due at `now` of the connection it is for, and moves the resets owed for
    /// its pair to `self.owed`, so that they leave before the answer. ABORT
    /// sends its reset in the call (RFC 9293 section 3.10.5). Without room for
    /// them all, moves none and answers false. An ACK moves them only if a
    /// listener takes it for the cookie that it confirms.
    #[cold]
    #[inline(never)]
    fn resets_before_answer(
        &mut self,
        now: u64,
        endpoints: DatagramEndpoints,
        segment: &[u8],
    ) -> bool {
        let source_port = u16::from_be_bytes([segment[0], segment[1]]);
        let destination_port = u16::from_be_bytes([segment[2], segment[3]]);
        let network = transport_network(endpoints);
        let ends = ends_of(&network, source_port, destination_port);
        let now = self.step_clock(now);
        let filed = self.find_filed(&network, source_port, destination_port);
        let found = match filed {
            Some(at) => Some(at),
            None => self.find_for(&network, source_port, destination_port),
        };
        let ended = match found {
            Some(at) => self.tick_row_for_take(at, now),
            None => false,
        };
        let found = if ended {
            self.find_for(&network, source_port, destination_port)
        } else {
            found
        };
        if !asks_to_open(segment) && !self.confirms_cookie(found, &ends, segment, now) {
            return true;
        }
        let no_row = self.rows.count();
        if self.resets_first(no_row, &ends) > self.owed.as_ref().len() - self.owed_len {
            return false;
        }
        self.flush_resets_first(no_row, &ends);
        true
    }

    /// What the application's calls left waits from `now` at the latest, since
    /// a call may come long after the time it is given. A SYN owed has its
    /// number chosen: the clock of RFC 9293 section 3.4.1 is read when the
    /// connection is opened (section 3.10.1), not when the segment finds room.
    /// For text held back for a larger window the override timeout of section
    /// 3.8.6.2.1 runs, although nothing below asks for a segment. For a poll
    /// that ends before every connection was asked.
    #[cold]
    #[inline(never)]
    pub fn held_text_waits(&mut self, now: u64) {
        if !self.text_untimed {
            return;
        }
        self.text_untimed = false;
        let now = self.step_clock(now);
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row_mut(at)
                && row.owes
            {
                if now > row.now {
                    row.now = now;
                }
                if row.syn_unsent() {
                    seat_syn_iss(row, &self.key, self.micros, now);
                }
                row.start_wait();
            }
            at += 1;
        }
    }

    /// Every call of the application on the host (RFC 9293 sections
    /// 3.9.1.1 to 3.9.1.6 and per-connection settings). SEND and RECEIVE
    /// are made in place: the caller writes the octets it sends into
    /// `send_room` and reads the octets it receives in `readable`, then
    /// says how many. The calls that move data stay inline; the others go
    /// out of line. An active OPEN offers the MSS of the device TCP is on
    /// (`set_device_mtu`), as a passive open does (RFC 9293 section 3.7.1,
    /// MUST-67).
    #[allow(
        clippy::inline_always,
        reason = "inlined into each caller, the call's kind is known there and the match folds away"
    )]
    #[inline(always)]
    pub fn host_call(&mut self, now: u64, call: TcpHostCall) -> TcpHostAnswer {
        let mtu = self.device_mtu;
        #[cfg(test)]
        self.assert_flights();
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
                (local_address, local_port),
                (remote_address, remote_port),
                mtu,
            ),
            TcpHostCall::OpenPassive {
                row,
                local_port,
                bound,
            } => self.host_open_passive(row, local_port, bound),
            TcpHostCall::SendWritten {
                name,
                count,
                urgent,
            } => self.host_send(now, name, count, urgent),
            TcpHostCall::ReceiveRead { name, count } => self.host_receive(now, name, count),
            TcpHostCall::Close { name } => self.host_close(now, name),
            TcpHostCall::Release { name } => self.host_release(now, name),
            TcpHostCall::Abort { name } => self.host_abort(now, name),
            TcpHostCall::Status { name } => self.host_status(name),
            TcpHostCall::Set { name, setting } => self.host_set(now, name, setting),
        }
    }

    /// Whether the row at `at` has memory for a connection: an octet of a
    /// buffer, or a place in its scoreboard.
    #[must_use]
    pub fn has_memory(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => {
                (row.recv_buffer.capacity() > 0)
                    | (row.send_buffer.capacity() > 0)
                    | (row.sacked.capacity() > 0)
            }
            None => false,
        }
    }

    #[cold]
    #[inline(never)]
    fn host_open_active(
        &mut self,
        now: u64,
        row: usize,
        (local_address, local_port): (Address, u16),
        (remote_address, remote_port): (Address, u16),
        mtu: u32,
    ) -> TcpHostAnswer {
        let Some(network) = network_of(local_address, remote_address) else {
            return TcpHostAnswer::Refused(TcpError::InvalidRemote);
        };
        let ends = Ends {
            network,
            local_port,
            remote_port,
        };
        if !self.has_memory(row) {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        }
        if self.ends_in_use(row, &ends) {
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
        if !self.row_reusable(row) {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        }
        // A device whose IP MTU leaves no room for a segment (MSS 0) sends
        // nothing: refused, as a listener refuses a SYN.
        if device_mss(&network, mtu) == 0 {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        }
        if local_port == 0 {
            return TcpHostAnswer::Refused(TcpError::ConnectionIllegal);
        }
        if self.resets_first(row, &ends) > self.owed.as_ref().len() - self.owed_len {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        }
        self.flush_resets_first(row, &ends);
        let generation = self.generation + 1;
        let Some(c) = self.rows.row_mut(row) else {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        };
        match c.open_active_on_device(ends, now, generation, mtu) {
            Ok(()) => {
                self.generation = generation;
                self.text_untimed = true;
                TcpHostAnswer::Named(TcpName { row, generation })
            }
            Err(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_open_passive(&mut self, row: usize, local_port: u16, bound: TcpBound) -> TcpHostAnswer {
        let b = bound_of(bound);
        if !self.has_memory(row) {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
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
        let generation = self.generation + 1;
        let Some(conn) = self.rows.row_mut(row) else {
            return TcpHostAnswer::Refused(TcpError::InsufficientResources);
        };
        match conn.open_passive(local_port, b, generation) {
            Ok(()) => {
                self.generation = generation;
                TcpHostAnswer::Named(TcpName { row, generation })
            }
            Err(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    /// The octets of the two buffers of the row at `at`, also while it has
    /// no connection; `None` when no row is there.
    #[inline]
    #[must_use]
    pub fn buffer_sizes(&self, at: usize) -> Option<BufferSizes> {
        match self.rows.row(at) {
            Some(row) => Some(BufferSizes {
                receive_bytes: row.recv_buffer.capacity(),
                send_bytes: row.send_buffer.capacity(),
            }),
            None => None,
        }
    }

    /// The caller's memory the rows live in, for what else the caller
    /// keeps there. A row in it changes only through the host's calls.
    #[inline]
    #[must_use]
    pub const fn memory(&self) -> &M::Rows {
        &self.rows
    }

    /// The caller's memory the rows live in, to change what else the caller
    /// keeps there. A row in it changes only through the host's calls.
    #[inline]
    pub const fn memory_mut(&mut self) -> &mut M::Rows {
        &mut self.rows
    }

    /// Whether the segment `prepare` chose belongs to a connection row.
    #[inline]
    #[must_use]
    pub const fn prepared_is_row(&self) -> bool {
        matches!(self.prepared, Prepared::Row(_))
    }

    /// When the host next has work with no new input, as `Layer::wake` says it,
    /// in one walk over the rows that plans no segment. `0` when a segment may
    /// be owed or waits for the layer below, or near the end of the clock.
    #[inline]
    #[must_use]
    pub fn idle_wake(&self) -> u64 {
        if ((self.owed_len | (self.deferred_mask as usize)) != 0) | (self.clock >= FAR / 2) {
            return 0;
        }
        let count = self.rows.count();
        let mut wake = FAR;
        // From the row that sent last, the one before `turn`: it owes the next
        // segment most often.
        let mut at = if self.turn > 0 { self.turn } else { count }.saturating_sub(1);
        let mut left = count;
        while left > 0 {
            if at >= count {
                at = 0;
            }
            if let Some(row) = self.rows.row(at) {
                if row.owes {
                    return 0;
                }
                if row.incarnation.timers.wake < wake {
                    wake = row.incarnation.timers.wake;
                }
            }
            at += 1;
            left -= 1;
        }
        wake
    }

    /// Whether the row at `at` is CLOSED and owes nothing more, for a place
    /// whose row stays in it: no report the application has not pulled,
    /// and no reset (a reset it still owes goes to the host's ring first).
    /// A row that settles is cleared to a new CLOSED row on its buffers
    /// and run tables, ready for its place's next OPEN. `false`, with
    /// nothing changed, when the place holds no row, the row is not CLOSED,
    /// it has a report not pulled, or it owes a reset and the ring is full.
    #[cold]
    #[inline(never)]
    pub fn settle(&mut self, at: usize) -> bool {
        let Some(row) = self.rows.row(at) else {
            return false;
        };
        if !matches!(row.incarnation.state, State::Closed) | row.reports.pending {
            return false;
        }
        if !matches!(row.reset, Reset::None) {
            if self.owed_len >= self.owed.as_ref().len() {
                return false;
            }
            self.flush_row_reset(at);
        }
        if matches!(self.prepared, Prepared::Row(p) if p == at) {
            self.prepared = Prepared::Nothing;
        }
        if let Some(row) = self.rows.row_mut(at) {
            row.reset_closed_in_place();
        }
        true
    }

    /// Settles the row at `at` as [`Self::settle`] does and puts `replacement`
    /// in place of its memory, which is dropped. `false` when the row does not
    /// settle, or when [`Self::new`] would refuse the buffers: the row then
    /// keeps its memory, and `replacement` is dropped.
    ///
    /// With buffers and a scoreboard of no place at all, a row has no memory for
    /// a connection: OPEN refuses it until it is given some.
    #[cold]
    #[inline(never)]
    pub fn refit(&mut self, at: usize, replacement: RowMemory<M::Buffer, M::Runs>) -> bool {
        if !memory::lengths_fit(
            replacement.receive.as_ref().len(),
            replacement.send.as_ref().len(),
        ) || !self.settle(at)
        {
            return false;
        }
        if let Some(row) = self.rows.row_mut(at) {
            row.set_memory(replacement);
        }
        true
    }

    /// After a segment of the row `chosen` names: when the row's table of sent
    /// packets may have no place for the next one, asks for a larger one
    /// ([`Memory::more_sent`]). If the memory is refused, the row keeps the table
    /// it has.
    #[inline]
    fn grow_sent(&mut self, chosen: Prepared) {
        if self.built.plan.text != 0
            && let Prepared::Row(at) = chosen
            && let Some(row) = self.rows.row(at)
            && row.flight.is_short()
        {
            self.move_sent(at);
        }
    }

    /// Moves the sent packets of the row at `at` to a larger table, if there is
    /// one.
    #[cold]
    #[inline(never)]
    fn move_sent(&mut self, at: usize) {
        if let Some(row) = self.rows.row(at)
            && let Some(runs) = row
                .flight
                .more_runs(flight_runs_for(row.send_buffer.capacity()))
            && let Some(larger) = M::more_sent(&mut self.rows, runs)
            && let Some(row) = self.rows.row_mut(at)
        {
            row.flight.move_to(larger);
        }
    }

    #[inline]
    fn host_send(&mut self, now: u64, name: TcpName, count: usize, urgent: bool) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if !row.matches_name(name.generation) {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        match row.send_written_urgent(count, urgent) {
            Ok(()) => {
                self.text_untimed |= row.text_untimed();
                TcpHostAnswer::Taken
            }
            Err(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    #[allow(
        clippy::inline_always,
        reason = "inlined into the caller's RECEIVE, so the answer is not written to memory and read back"
    )]
    #[inline(always)]
    fn host_receive(&mut self, now: u64, name: TcpName, count: usize) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if !row.matches_name(name.generation) {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        match row.receive_refusal() {
            None => {
                let avail = row.recv_buffer.len;
                let n = if count < avail { count } else { avail };
                row.consume(n);
                TcpHostAnswer::Received(n)
            }
            Some(e) => TcpHostAnswer::Refused(tcp_error_of(e)),
        }
    }

    #[allow(
        clippy::inline_always,
        reason = "inlined into the caller, whose row lookup it shares"
    )]
    #[inline(always)]
    fn host_close(&mut self, now: u64, name: TcpName) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if !row.matches_name(name.generation) {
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
    fn host_release(&mut self, now: u64, name: TcpName) -> TcpHostAnswer {
        let Some(row) = self.named_mut(&name) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        row.release_application(now);
        self.reports_owed |= row.reports.pending;
        TcpHostAnswer::Taken
    }

    #[allow(
        clippy::inline_always,
        reason = "inlined into the caller, whose row lookup it shares"
    )]
    #[inline(always)]
    fn host_abort(&mut self, now: u64, name: TcpName) -> TcpHostAnswer {
        let Some(row) = self.rows.row_mut(name.row) else {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        };
        if !row.matches_name(name.generation) {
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
        if !row.matches_name(name.generation) {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        match tcp_status_of(row) {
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
        if matches!(st, State::Closed) | (!row.matches_name(name.generation)) {
            return TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        row.apply_setting(setting);
        if row.takes_ts_offset(setting) {
            row.incarnation.send_cold.ts_offset = ts_offset(&self.key, &row.incarnation.ends);
        }
        TcpHostAnswer::Taken
    }

    /// Checks every seated row's flight table against the host invariant
    /// (`Flight::assert_host_invariant`), in every state.
    #[cfg(test)]
    pub(crate) fn assert_flights(&self) {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                let send = &row.incarnation.send;
                let text_start = seq::max64(send.una, send.iss + 1);
                row.flight.assert_host_invariant(
                    send.iss,
                    send.una,
                    send.max,
                    text_start + row.send_buffer.len as u64,
                );
                // Lean `RowRecovery.recover_cover`: every position from SND.UNA
                // above `recover` and below SND.MAX was first sent after the
                // last retransmission timeout with data outstanding.
                let low = seq::max64(
                    send.una,
                    row.incarnation.congestion.recover.saturating_add(1),
                );
                assert!(
                    send.max <= low || row.incarnation.rto_max <= low,
                    "a position above recover was sent before the last timeout"
                );
                assert_row_path(&row.incarnation);
            }
            at += 1;
        }
    }

    /// Pulls the next pending upward asynchronous report across all rows
    /// (RFC 9293 sections 3.6, 3.8.3, 3.8.5, 3.9.1.8). Out of line so
    /// steady-state `Takes::pull` pays zero cycles when `!self.reports_owed`.
    #[cold]
    #[inline(never)]
    pub(crate) fn pull_report(&mut self) -> Pulled<ToUser> {
        #[cfg(test)]
        self.assert_flights();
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
#[inline]
const fn tcp_error_of(e: CallError) -> TcpError {
    match e {
        CallError::ConnectionDoesNotExist => TcpError::ConnectionDoesNotExist,
        CallError::ConnectionClosing => TcpError::ConnectionClosing,
        CallError::ConnectionAlreadyExists => TcpError::ConnectionAlreadyExists,
        CallError::RemoteSocketUnspecified => TcpError::RemoteSocketUnspecified,
        CallError::InvalidRemote => TcpError::InvalidRemote,
        CallError::InsufficientResources => TcpError::InsufficientResources,
        CallError::ConnectionReset => TcpError::ConnectionReset,
        CallError::ConnectionRefused => TcpError::ConnectionRefused,
        CallError::ConnectionTimedOut => TcpError::ConnectionTimedOut,
        #[cfg(any(test, fictionet_model))]
        CallError::PortInUse => TcpError::PortInUse,
    }
}

/// Converts a live internal [`State`] into the shared boundary [`TcpState`],
/// or `None` for `State::Closed`.
#[inline]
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

/// The network of a listener opened on `bound`: its local address, or the
/// unspecified one, and an unspecified remote address of the same family.
const fn listening_network(bound: Bound) -> Network {
    match bound {
        Bound::Any => Network::V4 {
            source: 0,
            destination: 0,
        },
        Bound::V4(source) => Network::V4 {
            source,
            destination: 0,
        },
        Bound::V6(source) => Network::V6 {
            source,
            destination: 0,
        },
    }
}

/// STATUS of `row` (RFC 9293 section 3.10.6), or `None` in CLOSED.
/// Inlined: a caller that reads one field of it computes only that one.
#[inline]
pub(crate) fn tcp_status_of<B: AsRef<[u8]> + AsMut<[u8]>, E>(
    row: &Conn<B, E>,
) -> Option<TcpStatus> {
    let Some(state) = tcp_state_of(row.incarnation.state) else {
        return None;
    };
    let ends = row.incarnation.ends;
    // In LISTEN the local socket is the one the passive OPEN gave, and no
    // remote socket is specified (section 3.9.1.1).
    let (network, remote_port) = match state {
        TcpState::Listen => (listening_network(row.bound), 0),
        _ => (ends.network, ends.remote_port),
    };
    let (local_address, remote_address) = addresses_of(&network);
    Some(TcpStatus {
        state,
        ready: row.recv_buffer.len,
        queued: row.send_buffer.len,
        room: row.send_buffer.room(),
        closed_here: !matches!(row.incarnation.send.fin, Fin::None),
        closed_there: row.incarnation.recv.fin,
        local_address,
        local_port: ends.local_port,
        remote_address,
        remote_port,
    })
}

/// Converts a shared boundary [`TcpBound`] into the internal [`Bound`].
const fn bound_of(bound: TcpBound) -> Bound {
    match bound {
        TcpBound::Any => Bound::Any,
        TcpBound::V4(addr) => Bound::V4(addr),
        TcpBound::V6(addr) => Bound::V6(addr),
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

/// Ticks `row` at `now`, returning `(reports_pending, negative_advice_owed)`.
/// A row marked [`COLD_DEFERRED`] was ticked at this time already: only its
/// user timeout, which the program can set since, is still looked at. Out of
/// line so steady-state `offer` stays compact.
#[cold]
#[inline(never)]
fn tick_if_not_deferred<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    now: u64,
) -> (bool, bool) {
    if (row.incarnation.cold_mask & COLD_DEFERRED) != 0
        && !reached(row.incarnation.user_timeout_at, now)
    {
        return (false, false);
    }
    row.tick(now);
    (
        row.reports.pending,
        row.incarnation.retrans.negative_advice_owed,
    )
}

/// Seats the initial sequence number of a row that sent no SYN (RFC 9293 §3.4.1 and
/// RFC 6191 TIME-WAIT reuse), outlined off the steady-state `plan_row` path.
/// It is chosen in the millisecond `now`, at the microsecond of it that the
/// caller's clock `micros` shows.
/// The timestamp offset (`send_cold.ts_offset`) is already seated when the
/// row may use Timestamps (`listen` or `host_set`).
fn seat_syn_iss<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    key: &[u8; 32],
    micros: u64,
    now: u64,
) {
    let at = now.wrapping_mul(1000).wrapping_add(micros % 1000);
    let mut iss = isn(key, &row.incarnation.ends, at);
    if row.reopen.from_tw {
        let prev_last = wire(sub0(row.reopen.prev_max, 1));
        if !lt32(prev_last, iss) {
            iss = wire(row.reopen.prev_max).wrapping_add(1);
        }
    }
    row.seat_iss(iss);
    row.incarnation.isn_chosen_at = at;
}

/// Settles `row`, in state `before` when a segment arrived on it, if it took
/// a SYN: the SND.MAX of the connection in TIME-WAIT whose place it took
/// (`prev_max`) is recorded, and a row that was in LISTEN has its ISS
/// chosen ("ISS should be selected" while the SYN is processed, RFC 9293
/// section 3.10.7.2; Linux `tcp_conn_request`).
fn settle_taken_syn<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    before: State,
    prev_max: Option<u64>,
    key: &[u8; 32],
    micros: u64,
    now: u64,
) {
    if let Some(prev_max) = prev_max
        && matches!(row.incarnation.state, State::SynReceived)
    {
        row.reopen.from_tw = true;
        row.reopen.prev_max = prev_max;
        row.refresh_cold_mask();
    }
    if matches!(before, State::Listen) && row.syn_unsent() {
        seat_syn_iss(row, key, micros, now);
    }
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
    micros: u64,
    built: &mut Built,
    now: u64,
) -> u8 {
    // The plan reads the row's time: the octets of RFC 7323 section 5.4 are
    // those of the millisecond the segment's TSval names.
    if now > row.now {
        row.now = now;
    }
    if row.syn_unsent() {
        seat_syn_iss(row, key, micros, now);
    }
    // What waits for the window may be due already.
    row.resume_wait();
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
    // A window probe (empty, at SND.UNA - 1) is held to R2 when it goes,
    // as a resend is: the expiry that owed it may lie before R2's time and
    // the pull that sends it after (RFC 9293 section 3.8.3 (c)).
    if (plan.seq < row.incarnation.send.max)
        && ((plan.text > 0) | ((plan.flags & (SYN | FIN)) != 0) | row.probing())
        && !row.retransmission_allowed(plan.flags, now)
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
    micros: u64,
    decoded: &segment::Decoded,
    seg: Seg,
    bytes: &[u8],
    network: &Network,
    source_port: u16,
    destination_port: u16,
    ce: bool,
    tw_offers: bool,
    now: u64,
) -> Reply {
    arrive_row_with_mtu(
        row,
        key,
        micros,
        decoded,
        seg,
        bytes,
        network,
        source_port,
        destination_port,
        ce,
        tw_offers,
        now,
        0,
    )
}

/// The segment for `row`, by its state, using `mtu` as the device's IP MTU for
/// passive opens (`0` for the standalone defaults).
#[allow(
    clippy::too_many_arguments,
    reason = "cold general arrival path avoids constructing Ends until needed"
)]
fn arrive_row_with_mtu<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &mut Conn<B, E>,
    key: &[u8; 32],
    micros: u64,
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
    let reply = match row.incarnation.state {
        State::Listen => {
            let ends = ends_of(network, source_port, destination_port);
            if mtu == 0 {
                listen(
                    row,
                    key,
                    decoded.options.mss,
                    decoded.options.window_scale,
                    decoded.options.sack_permitted,
                    seg,
                    ends,
                    now,
                )
            } else {
                listen_with_mtu(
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
                seat_syn_iss(row, key, micros, now);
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
                arrive::reset_for(seg)
            } else {
                row.arrive_open_with(decoded, seg, bytes, ce, tw_offers)
            }
        }
        _ => row.arrive_open_with(decoded, seg, bytes, ce, tw_offers),
    };
    // What waits does so from this segment, also from one that changed nothing.
    row.start_wait();
    reply
}

/// A segment for a row in LISTEN (section 3.10.7.2): a reset ignored, an
/// ACK answered with a reset, a SYN taken. A SYN that also carries FIN is
/// dropped without a reply, as Linux does (`tcp_rcv_state_process`,
/// `TCP_LISTEN`), and so is one from an IPv4-mapped source
/// ([`mapped_peer`]).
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
) -> Reply {
    listen_with_mtu(
        row,
        key,
        mss,
        window_scale,
        sack_permitted,
        seg,
        ends,
        now,
        0,
    )
}

/// As [`listen`], using `mtu` as the device's IP MTU for the local MSS.
#[allow(clippy::too_many_arguments)]
fn listen_with_mtu<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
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
        if mapped_peer(&ends) {
            return Reply::None;
        }
        if mtu == 0 {
            row.accept_syn(mss, window_scale, sack_permitted, seg, ends, now);
        } else {
            row.accept_syn_with_mtu(mss, window_scale, sack_permitted, seg, ends, now, mtu);
        }
        // The timestamp offset only for a row that offers Timestamps: the
        // agreement `accept_syn` made read the same offer.
        if row.settings.offer_timestamps {
            row.incarnation.send_cold.ts_offset = ts_offset(key, &ends);
        }
        if row.incarnation.agreed.send_mss == 0 {
            // An effective send MSS of 0 (RFC 9293 section 3.7.1) leaves no
            // room for text: back to LISTEN, the SYN answered with a reset.
            row.reset();
            return arrive::reset_for(seg);
        }
    }
    Reply::None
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
impl<M: Memory> Tcp<M> {
    /// A datagram from IP: the segment it carries, read where it lies in
    /// the packet, over the addresses of its header; or an ICMP error, for
    /// the connection it reports on. A passive open, including a SYN
    /// handed from TIME-WAIT, offers the MSS of the device TCP is on
    /// (`set_device_mtu`); zero selects the standalone MSS defaults.
    #[allow(
        clippy::inline_always,
        reason = "a transport's arrival is one body with IP's: out of line it costs a call and spills every poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive_ready<'a>(
        &mut self,
        now: u64,
        below: FromIp<'a>,
    ) -> Arrival<ToUser, PortUnreachable<Datagram<&'a [u8]>>> {
        let mtu = self.device_mtu;
        match below {
            Up::Upward(Upward::Transport { protocol, d }) => {
                if let DatagramEndpoints::V4 {
                    source,
                    destination,
                } = d.endpoints
                    && matches!(d.delivery, DatagramDelivery::Unicast)
                    && (destination >> 28 != 14)
                    && (destination != u32::MAX)
                    && d.traffic_class & 3 != 3
                {
                    let network = Network::V4 {
                        source,
                        destination,
                    };
                    let syns = source_syns(d.source_class);
                    let _ =
                        self.take_with_mtu(&network, d.datagram(), syns, d.traffic_class, now, mtu);
                    return Arrival::Done;
                }
                self.arrive_slow(now, Up::Upward(Upward::Transport { protocol, d }), mtu)
            }
            other => self.arrive_slow(now, other, mtu),
        }
    }

    /// Out-of-line slow arrival path for IPv6, ECN CE, multicast/broadcast
    /// delivery or destination,
    /// ICMP errors, and probe notifications.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::needless_pass_by_value,
        reason = "Aeneas requires owned FromIp across match joins"
    )]
    fn arrive_slow<'a>(
        &mut self,
        now: u64,
        below: FromIp<'a>,
        mtu: u32,
    ) -> Arrival<ToUser, PortUnreachable<Datagram<&'a [u8]>>> {
        match below {
            Up::Upward(Upward::Transport { d, .. }) => {
                if matches!(d.delivery, DatagramDelivery::Unicast)
                    && !destination_group(d.endpoints)
                {
                    let network = transport_network(d.endpoints);
                    let syns = source_syns(d.source_class);
                    let _ =
                        self.take_with_mtu(&network, d.datagram(), syns, d.traffic_class, now, mtu);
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
}

impl<'a, M: Memory> Takes<'a> for Tcp<M> {
    type Below = FromIp<'a>;
    type Above = ToUser;
    type Refusal = PortUnreachable<Datagram<&'a [u8]>>;
    type UpperRefusal = TcpError;

    /// A datagram from IP (`Tcp::arrive_ready`). A segment that opens a
    /// connection waits for the resets owed for its pair: without room for them
    /// it is not taken, as if lost.
    #[allow(
        clippy::inline_always,
        reason = "a transport's arrival is one body with IP's: out of line it costs a call and spills every poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive(
        &mut self,
        now: u64,
        below: FromIp<'a>,
    ) -> Arrival<ToUser, PortUnreachable<Datagram<&'a [u8]>>> {
        if let Up::Upward(Upward::Transport { d, .. }) = &below {
            let segment = d.datagram();
            if self.may_open(segment) && !self.resets_before_answer(now, d.endpoints, segment) {
                return Arrival::Done;
            }
        }
        self.arrive_ready(now, below)
    }

    fn refused(&mut self, _now: u64, _why: TcpError) {}

    fn held(&'a self) -> Option<ToUser> {
        None
    }

    fn held_refused(&self, _why: TcpError) {}

    /// Asynchronous upward reports (MUST-12 close cause, MUST-32 urgent,
    /// MUST-47 soft ICMP and R1 excessive retransmission). Fast-path check
    /// on `reports_owed` costs zero cycles when no report is pending.
    /// While a segment is put off the clock moves on, so `wake` says that it
    /// is to be offered again once time has passed.
    #[allow(
        clippy::inline_always,
        reason = "asked before every prepare: fast-path check on reports_owed stays one instruction"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, now: u64) -> Pulled<ToUser> {
        if self.deferred_mask != 0 {
            self.step_clock(now);
        }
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
    fn header(&mut self, _request: &NoUnit) -> Sending<ToIp, SendRefusal> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &NoUnit) {}

    #[allow(
        clippy::inline_always,
        reason = "the check that every row is clear is a few instructions, made in every pull"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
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
            Prepared::Reset => send_of_owed(self.owed_at(self.chosen_owed()), len),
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
        let chosen = self.prepared;
        self.write_chosen(now, out);
        self.grow_sent(chosen);
    }

    /// A carrier size refusal supplies the segment budget including TCP
    /// headers. The host can get a route or the source address at any time, so
    /// a connection's segment without one waits as one the layer below answers
    /// "later". Other refusals count as a segment lost in transit.
    #[cold]
    #[inline(never)]
    fn unsent(&mut self, now: u64, why: SendRefusal) {
        let chosen = self.prepared;
        match why {
            SendRefusal::TooLarge(limit) => self.too_large_chosen(now, icmp::Limit::Segment(limit)),
            SendRefusal::Arguments | SendRefusal::NoRoute if self.prepared_is_row() => {
                self.deferred_chosen(now);
            }
            SendRefusal::Arguments | SendRefusal::NoRoute | SendRefusal::LocalNetwork => {
                self.unsent_chosen(now);
            }
            SendRefusal::AddressUnreachable6 => {
                if let Prepared::Row(row) = self.prepared
                    && let Some(conn) = self.rows.row_mut(row)
                {
                    conn.resolution_failed_v6();
                    self.reports_owed |= conn.reports.pending;
                }
                self.unsent_chosen(now);
            }
        }
        self.grow_sent(chosen);
    }

    #[cold]
    #[inline(never)]
    fn deferred(&mut self, now: u64) {
        self.deferred_chosen(now);
    }

    #[cold]
    fn waiting_for_v6(&mut self, hop: u128) {
        if let Prepared::Row(row) = self.prepared
            && let Some(conn) = self.rows.row_mut(row)
        {
            conn.incarnation.wait_v6 = hop;
        }
    }

    #[cold]
    fn failed_v6(&mut self, _now: u64, hop: u128) {
        // 0 is what a row waiting for no resolution holds: it names none.
        if hop == 0 {
            return;
        }
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(conn) = self.rows.row_mut(at)
                && conn.incarnation.wait_v6 == hop
            {
                conn.resolution_failed_v6();
                self.reports_owed |= conn.reports.pending;
            }
            at += 1;
        }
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

/// A Fragmentation Needed or Packet Too Big about a segment of one of
/// TCP's connections, its quoted sequence number in SND.UNA up to SND.MAX
/// (RFC 5927 section 4.1): the path IP must lower (RFC 1191 section 6.3,
/// RFC 8201 section 5.2). Asking clears it.
impl<M: Memory> Learns for Tcp<M> {
    type Lesson = TooBig;

    #[inline]
    fn learned(&mut self) -> Option<TooBig> {
        let too_big = self.too_big;
        self.too_big = None;
        too_big
    }
}

impl<M: Memory> Holds for Tcp<M> {
    /// TCP holds no unit of its own.
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

/// The path facts of `RowPathCong` on one row's incarnation.
#[cfg(test)]
fn assert_row_path(inc: &Incarnation) {
    // Lean `RowPathCong.send_path`: once a path MSS is learned, the
    // send MSS with its options fits it, TIME-WAIT included.
    let four = !matches!(inc.state, State::Closed | State::Listen);
    let options = match inc.agreed.stamps {
        Stamps::On => arrive::TIMESTAMPS_LEN,
        Stamps::Off => 0,
    };
    // Lean `RowPathCong.syn_sent_open`: in SYN-SENT the send MSS
    // with its options fits the opening MMS_S (RFC 9293 section
    // 3.7.1), the default path less the IP and TCP headers.
    if matches!(inc.state, State::SynSent) {
        let opening = match inc.ends.network {
            Network::V4 { .. } => conn::MSS_V4,
            Network::V6 { .. } => conn::MSS_V6,
        };
        assert!(
            inc.agreed.send_mss + options <= opening,
            "syn_sent_open: send_mss {} + options {} > opening {}",
            inc.agreed.send_mss,
            options,
            opening
        );
    }
    // Lean `RowPathCong.cong_send` and `RowPathCong.cong_send_tw`: on
    // a row with a four-tuple, TIME-WAIT included, the congestion SMSS
    // is the send MSS (RFC 5681 section 2: SMSS).
    if four {
        assert!(
            inc.congestion.mss == inc.agreed.send_mss,
            "cong_send: congestion mss {} != send_mss {} in {:?}",
            inc.congestion.mss,
            inc.agreed.send_mss,
            inc.state
        );
    }
    if four && inc.send_cold.path_mss != FAR {
        assert!(
            inc.agreed.send_mss + options <= inc.send_cold.path_mss,
            "send_path: send_mss {} + options {} > path_mss {} in {:?}",
            inc.agreed.send_mss,
            options,
            inc.send_cold.path_mss,
            inc.state
        );
    }
    // Lean `RowPathCong.path_floor`: the learned path MSS is at
    // least 28 (TIME-WAIT included).
    if four {
        assert!(
            inc.send_cold.path_mss > 27,
            "path_floor: path_mss {} in {:?}",
            inc.send_cold.path_mss,
            inc.state
        );
    }
}

#[cfg(test)]
mod tests {
    mod flow;
}
