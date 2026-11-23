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
mod icmp;
mod memory;
mod output;
mod ring;
mod seq;
mod user;

pub use arrive::{ACK, FIN, PSH, RST, Reply, SYN, Seg, URG, acceptable, has, seg_of};
pub use assemble::{Early, RUNS};
pub use congestion::{Congestion, Recovery};
pub use conn::{
    Agreed, Answered, Bound, Conn, Ends, Fin, Idle, Isn, KeepAlive, MSL_MS, Nagle, Opened, Reset,
    Scaling, Stamps, State, Timers,
};
pub use icmp::{Effect, MTU_MIN_V4, MTU_MIN_V6};
pub use memory::{Arenas, Config, Layout, Memory, layout};
pub use output::{Built, Plan, Planned, shift_for};
pub use ring::Ring;
pub use seq::reached;
pub use seq::{CYCLE, FAR, lift_seq, wire};
pub use user::{
    CallError, EPHEMERAL_FIRST, Receive, ephemeral_port, invalid_remote, unspecified_remote,
};

use fictionet_codec::checksum::Internet;
use fictionet_core::Address;
use fictionet_core::ChaCha20;
use fictionet_core::endpoints::isn_hash;
use fictionet_core::layer::Rows;
use fictionet_core::layer::{Arrival, Header, Holds, Layer, NoUnit, Pulled, Sending, Takes};
use fictionet_interface_datagrams::{
    Datagram, Errored, IpSend, LinkCast, PortUnreachable, SendRefusal, Up, Upward, length,
};
use fictionet_interface_streams::{Call, Called, Notice};

/// What IP hands TCP: a datagram, or an ICMP error, in the packet it came
/// in.
pub type FromIp<'a> = Up<Datagram<&'a [u8]>, Errored<&'a [u8]>>;

/// TCP's SEND to IP, the segment written in place behind IP's header: the
/// record carries the segment's length (RFC 1122 3.4 SEND's `len`).
pub type ToIp = IpSend<u32, ()>;

/// What TCP tells the layer above of a stream (`interfaces/streams`): the
/// octets ready where they sit, its reports, a refused call. The rows'
/// calls carry it today; nothing goes up through the trait.
pub type ToUser<'a> = Notice<&'a [u8], CallError>;

/// A call on a stream from the layer above (`interfaces/streams`).
///
/// RFC 9293 3.9.1: SEND and RECEIVE of octets written and read in place,
/// CLOSE, ABORT. The rows take them as calls, outside the layer's trait:
/// nothing above TCP sends a unit through it (its `Request` is
/// `NoRequest`).
pub type FromUser = Call<()>;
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
/// It is when IP's verdicts `syns` say so, or when either address is a
/// multicast or limited broadcast address (a group source is invalid as a
/// source).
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
    source.is_group() | destination.is_group()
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

/// A reset the host owes for a segment no connection took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owed {
    /// The ends, as a segment this host sends reads them.
    pub ends: Ends,
    /// The reset's sequence number.
    pub seq: u32,
    /// Its acknowledgment number; zero without the ACK bit.
    pub ack: u32,
    /// Its control bits: RST, or RST and ACK.
    pub flags: u8,
}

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
    /// For no row: answered by the CLOSED rules.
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
    /// The row a pull looks at first.
    pub turn: usize,
    /// What `prepare` chose.
    pub prepared: Prepared,
    /// The row's segment `prepare` chose, built, kept in place for `emit`
    /// to write.
    pub built: Built,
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
    let offset = isn_hash(
        &ChaCha20,
        key,
        &local,
        ends.local_port,
        &remote,
        ends.remote_port,
    );
    offset.wrapping_add((now as u32).wrapping_mul(ISS_PER_MS))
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
    let (source, destination) = addresses_of(network);
    IpSend {
        source,
        destination,
        protocol: PROTOCOL,
        tos: 0,
        hop_limit: None,
        dont_fragment: true,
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
    pub fn new(config: &Config, arenas: Arenas<M>, key: [u8; 32]) -> Option<Self> {
        let need = layout(config);
        if arenas.rows.count() < need.rows {
            return None;
        }
        let owed = arenas.owed.as_ref().len();
        if owed < need.owed || owed == 0 {
            return None;
        }
        if !memory::buffers_fit(&arenas.rows, &need) {
            return None;
        }
        Some(Self {
            rows: arenas.rows,
            owed: arenas.owed,
            owed_start: 0,
            owed_len: 0,
            key,
            turn: 0,
            prepared: Prepared::Nothing,
            built: Built::NONE,
        })
    }

    /// The row whose connection the segment with `ends` belongs to: a
    /// synchronizing or synchronized row with those ends, or else a row in
    /// LISTEN on the local port.
    #[allow(
        clippy::inline_always,
        reason = "inlining into Tcp::take keeps Ends in registers and avoids stack STLF"
    )]
    #[inline(always)]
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
    /// `Ends` on the hot path.
    #[allow(
        clippy::inline_always,
        reason = "inlining into Tcp::take avoids materializing 56-byte Ends on established segments"
    )]
    #[inline(always)]
    fn find_for(
        &self,
        network: &Network,
        source_port: u16,
        destination_port: u16,
    ) -> Option<usize> {
        let count = self.rows.count();
        let mut listener = count;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                match matches_peer(row, network, source_port, destination_port) {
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
    pub fn report(&mut self, e: Errored<&[u8]>) {
        let quoted = e.quoted();
        if quoted.len() < 8 {
            return;
        }
        let Some((source, destination)) = quoted_ends(e.original_header()) else {
            return;
        };
        let Some(network) = network_of(source, destination) else {
            return;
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
        let v6 = e.ipv6();
        if let Some(row) = self.rows.row_mut(at)
            && matches!(row.icmp_error(message, v6, quoted_seq), Effect::Abort)
        {
            // A hard error in SYN-SENT: the connection is aborted (RFC 1122
            // section 4.2.3.9); in SYN-SENT ABORT sends nothing.
            let _ = row.abort();
        }
    }

    /// Queues a reset for `ends`, unless the queue is full.
    #[cold]
    #[inline(never)]
    fn owe(&mut self, ends: Ends, reply: Reply) {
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
            },
            Reply::ResetAck(ack) => Owed {
                ends,
                seq: 0,
                ack,
                flags: RST | ACK,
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
    pub fn take(&mut self, network: &Network, bytes: &[u8], syns: Syns, now: u64) -> Arrived {
        if self.owed_len == self.owed.as_ref().len() {
            return Arrived::Untaken;
        }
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
            if ((data_offset == 8) | (data_offset == 5))
                & (header_len <= bytes.len())
                & ((flags & (SYN | RST | FIN | URG | ACK)) == ACK)
                && let Some(at) = self.find_for(network, source_port, destination_port)
                && let Some(row) = self.rows.row_mut(at)
                && (bytes.len() <= row.tx_max_len)
                    & matches!(row.state, State::Established)
                    & (seq_wire == wire(row.recv.next))
                    & (row.recv.early.len == 0)
                    & matches!(row.send.fin, Fin::None)
                    & matches!(row.idle, Idle::Off)
                    & !reached(row.timers.wake, now)
            {
                let (opt_ok, opt_sum, stamps) = if data_offset == 8 {
                    let o0 = be32(bytes, 20);
                    let o1 = be32(bytes, 24);
                    let o2 = be32(bytes, 28);
                    let sum = u64::from(o0) + u64::from(o1) + u64::from(o2);
                    if o0 == 0x0101_080a {
                        (true, sum, Some((o1, o2)))
                    } else if ((o0 >> 16) == 0x080a) & ((o2 as u16) == 0) {
                        (
                            true,
                            sum,
                            Some(((o0 << 16) | (o1 >> 16), (o1 << 16) | (o2 >> 16))),
                        )
                    } else {
                        (false, 0, None)
                    }
                } else {
                    (true, 0, None)
                };
                if opt_ok & !row.paws_rejects_fields(flags, stamps) {
                    let hdr_total = row.tx_base_sum
                        + (bytes.len() as u64)
                        + u64::from(seq_wire)
                        + u64::from(ack_wire)
                        + u64::from(w3)
                        + u64::from(w4)
                        + opt_sum;
                    let text = bytes.len() - header_len;
                    if text > 0 {
                        let text64 = text as u64;
                        if (ack_wire == wire(row.send.una))
                            & (row.send.una <= row.send.max)
                            & (text64 <= row.receive_window())
                            & (text64 <= row.room())
                        {
                            let mut sum = Internet::of_total(hdr_total);
                            row.recv
                                .buffer
                                .copy_into_free(&mut sum, &bytes[header_len..]);
                            if sum.value() != 0 {
                                return Arrived::Dropped;
                            }
                            if now > row.now {
                                row.now = now;
                            }
                            row.heard(now);
                            let offered = u64::from(window) << row.agreed.send_shift;
                            if offered > row.send.max_window {
                                row.send.max_window = offered;
                            }
                            row.update_window(row.recv.next, row.send.una, window);
                            if let Some((value, _)) = stamps
                                && row.recv.next <= row.last_ack_sent
                            {
                                row.ts_recent = value;
                            }
                            row.recv.buffer.len += text;
                            row.recv.next += text64;
                            row.changed = true;
                            row.text_taken();
                            if row.recv.next >= seq::LIMIT {
                                row.reset();
                            }
                            if row.ack_owed
                                | (row.unsent() > 0)
                                | !matches!(row.resend, congestion::Resend::No)
                                | matches!(row.keep_alive_owed, KeepAlive::Owed)
                                | (row.send.next == row.send.iss)
                            {
                                row.owes = true;
                            }
                            return Arrived::Row(at);
                        }
                    } else {
                        let ack = lift_seq(row.send.una, ack_wire);
                        if (row.send.una < ack) & (ack <= row.send.max) {
                            if Internet::of_total(hdr_total).value() != 0 {
                                return Arrived::Dropped;
                            }
                            if now > row.now {
                                row.now = now;
                            }
                            row.heard(now);
                            let offered = u64::from(window) << row.agreed.send_shift;
                            if offered > row.send.max_window {
                                row.send.max_window = offered;
                            }
                            row.advance_una(ack, stamps);
                            row.update_window(row.recv.next, ack, window);
                            if let Some((value, _)) = stamps
                                && row.recv.next <= row.last_ack_sent
                            {
                                row.ts_recent = value;
                            }
                            if row.recv.next >= seq::LIMIT {
                                row.reset();
                            }
                            if row.ack_owed
                                | (row.unsent() > 0)
                                | !matches!(row.resend, congestion::Resend::No)
                                | matches!(row.keep_alive_owed, KeepAlive::Owed)
                                | (row.send.next == row.send.iss)
                            {
                                row.owes = true;
                            }
                            return Arrived::Row(at);
                        }
                    }
                }
            }
        }
        self.take_general(network, bytes, syns, now)
    }

    /// General RFC 9293 segment reception path for handshake, control,
    /// out-of-order, non-standard option, and unmatched segments.
    #[cold]
    #[inline(never)]
    fn take_general(&mut self, network: &Network, bytes: &[u8], syns: Syns, now: u64) -> Arrived {
        let Ok(decoded) = segment::decode(network, bytes) else {
            return Arrived::Dropped;
        };
        let seg = seg_of(&decoded, bytes.len());
        if syn_ignored(seg.flags, syns, network) {
            return Arrived::Ignored;
        }
        let source_port = decoded.fields.source_port;
        let destination_port = decoded.fields.destination_port;
        let Some(at) = self.find_for(network, source_port, destination_port) else {
            let ends = ends_of(network, source_port, destination_port);
            self.owe(ends, arrive::reset_for(seg));
            return Arrived::Closed;
        };
        let reply = match self.rows.row_mut(at) {
            Some(row) => arrive_row(
                row,
                decoded.options.mss,
                decoded.options.window_scale,
                seg,
                bytes,
                network,
                source_port,
                destination_port,
                now,
            ),
            None => Reply::None,
        };
        if !matches!(reply, Reply::None) {
            let ends = ends_of(network, source_port, destination_port);
            self.owe(ends, reply);
        }
        Arrived::Row(at)
    }

    /// The next segment owed at `now`, chosen and kept for `emit`: a reset
    /// the host owes, else a row's, each row in turn. Its length and
    /// addresses.
    #[allow(
        clippy::inline_always,
        reason = "the walk over clear rows is a few instructions, made in every pull"
    )]
    #[inline(always)]
    pub fn choose(&mut self, now: u64) -> Option<(usize, Network)> {
        let Some(len) = self.choose_len(now) else {
            return None;
        };
        match self.prepared {
            Prepared::Reset => Some((len, self.owed.as_ref()[self.owed_start].ends.network)),
            Prepared::Row(at) => match self.rows.row(at) {
                Some(row) => Some((len, row.ends.network)),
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
    #[inline(always)]
    fn choose_len(&mut self, now: u64) -> Option<usize> {
        if self.owed_len > 0 {
            self.prepared = Prepared::Reset;
            return Some(segment::FIXED_LEN);
        }
        let count = self.rows.count();
        let mut at = if self.turn < count { self.turn } else { 0 };
        let mut seen = 0;
        while seen < count {
            if let Some(len) = self.offer(at, now) {
                return Some(len);
            }
            seen += 1;
            at += 1;
            if at == count {
                at = 0;
            }
        }
        self.prepared = Prepared::Nothing;
        None
    }

    /// The segment the row at `at` owes at `now`, if any, chosen and kept
    /// for `emit`: its length. A row found to owe none is marked so, and
    /// passed over until something makes it owe one.
    #[allow(
        clippy::inline_always,
        reason = "the walk over clear rows is a few instructions, made in every pull"
    )]
    #[inline(always)]
    fn offer(&mut self, at: usize, now: u64) -> Option<usize> {
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        if reached(row.timers.wake, now) {
            row.tick(now);
        }
        if !row.owes {
            return None;
        }
        if !matches!(row.reset, Reset::None) {
            return self.offer_reset(at);
        }
        if !plan_row(row, &self.key, &mut self.built, now) {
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
    fn offer_reset(&mut self, at: usize) -> Option<usize> {
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        let Reset::Owed { ends, seq } = row.reset else {
            return None;
        };
        row.reset = Reset::None;
        self.owe(ends, Reply::Reset(seq));
        self.prepared = Prepared::Reset;
        Some(segment::FIXED_LEN)
    }

    /// Chooses the next segment and writes it into the start of `out`.
    /// Its length and addresses, or `None` when nothing is owed or `out` is
    /// too short.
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
    pub fn write_chosen(&mut self, now: u64, out: &mut [u8]) {
        match self.prepared {
            Prepared::Reset => self.write_reset(out),
            Prepared::Row(row) => {
                if let Some(conn) = self.rows.row_mut(row)
                    && conn.write(&self.built, out)
                {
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
    pub fn unsent_chosen(&mut self, now: u64) {
        match self.prepared {
            Prepared::Reset => {
                let _ = self.take_owed();
            }
            Prepared::Row(row) => {
                if let Some(conn) = self.rows.row_mut(row) {
                    conn.sent(&self.built, now);
                }
                let next = row + 1;
                self.turn = if next < self.rows.count() { next } else { 0 };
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
        owed
    }

    /// Writes the first reset owed into `out`, twenty octets.
    #[cold]
    #[inline(never)]
    fn write_reset(&mut self, out: &mut [u8]) {
        let owed = self.take_owed();
        let outgoing = Outgoing {
            source_port: owed.ends.local_port,
            destination_port: owed.ends.remote_port,
            sequence: owed.seq,
            acknowledgment: owed.ack,
            flags: owed.flags,
            window: 0,
            urgent: 0,
            options: Summary::absent(),
        };
        let _ = segment::write(&owed.ends.network, &outgoing, &[], segment::FIXED_LEN, out);
    }

    /// The earliest moment the host has work with no new input: now, when
    /// a segment is owed or held text waits for its persist timer to
    /// start; else the earliest deadline of its rows.
    #[must_use]
    pub fn earliest(&self) -> u64 {
        if self.owed_len > 0 {
            return 0;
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
                if row.timers.wake < wake {
                    wake = row.timers.wake;
                }
            }
            at += 1;
        }
        wake
    }

    /// Opens the row at `at` actively to `ends` at `now`.
    ///
    /// # Errors
    ///
    /// As `Conn::open_active`; `InsufficientResources` when there is no
    /// such row to hold the connection.
    pub fn connect(&mut self, at: usize, ends: Ends, now: u64) -> Result<Name, CallError> {
        let Some(row) = self.rows.row_mut(at) else {
            return Err(CallError::InsufficientResources);
        };
        match row.open_active(ends, now) {
            Ok(()) => Ok(Name {
                row: at,
                generation: row.generation,
            }),
            Err(e) => Err(e),
        }
    }

    /// A passive OPEN on the row at `at`, on the local port `port` for
    /// connections to `bound` (section 3.10.1).
    ///
    /// # Errors
    ///
    /// As `Conn::open_passive`; `InsufficientResources` when there is no
    /// such row to hold the connection.
    pub fn listen(&mut self, at: usize, port: u16, bound: Bound) -> Result<Name, CallError> {
        let Some(row) = self.rows.row_mut(at) else {
            return Err(CallError::InsufficientResources);
        };
        match row.open_passive(port, bound) {
            Ok(()) => Ok(Name {
                row: at,
                generation: row.generation,
            }),
            Err(e) => Err(e),
        }
    }

    /// A call of the application on the connection `name` at `now` (RFC
    /// 9293 sections 3.9.1.2 to 3.9.1.4 and 3.9.1.6, `interfaces/streams`'
    /// `Call`): SEND of the octets written in place, RECEIVE of the octets
    /// read in place, CLOSE, ABORT. Answered `Taken` when carried out,
    /// `Refused` with RFC 9293 section 3.10's error when refused, `Gone`
    /// when the name names no connection (its row was opened again or
    /// does not exist).
    pub fn call(&mut self, now: u64, name: &Name, call: &Call<()>) -> Called<Call<()>, CallError> {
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
            Call::Send { count, .. } => row.send_written(*count as usize),
            Call::Receive { count } => row.receive_read(*count as usize),
            Call::Close => row.close(),
            Call::Abort => row.abort(),
        };
        match done {
            Ok(()) => Called::Taken,
            Err(e) => Called::Refused(e),
        }
    }

    /// Runs every row's timers due at `now`.
    pub fn tick(&mut self, now: u64) {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row_mut(at)
                && reached(row.timers.wake, now)
            {
                row.tick(now);
            }
            at += 1;
        }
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

/// How `row` stands to an arriving segment over `network` (peer as source)
/// with `source_port` and `destination_port`.
#[inline]
const fn matches_peer<B>(
    row: &Conn<B>,
    network: &Network,
    source_port: u16,
    destination_port: u16,
) -> Match {
    let state = row.state;
    if matches!(state, State::Listen) {
        if (row.ends.local_port == destination_port) & bound_to_peer(row.bound, network) {
            return Match::Listener;
        }
        return Match::No;
    }
    if matches!(state, State::Closed) {
        return Match::No;
    }
    if (row.ends.local_port != destination_port) | (row.ends.remote_port != source_port) {
        return Match::No;
    }
    match (row.ends.network, *network) {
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
const fn matches_row<B>(row: &Conn<B>, ends: &Ends) -> Match {
    let state = row.state;
    if matches!(state, State::Listen) {
        if (row.ends.local_port == ends.local_port) & bound_to(row.bound, &ends.network) {
            return Match::Listener;
        }
        return Match::No;
    }
    if matches!(state, State::Closed) {
        return Match::No;
    }
    if same_ends(&row.ends, ends) {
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

/// Plans the segment `row`, marked as owing one, owes at `now`, and builds
/// it into `built`: answers whether there is one. A row found to owe none
/// is marked so. A row whose first SYN is still to go has its ISS chosen
/// first, from the ISN key `key`. Out of line, so a pull that finds every
/// row clear is a few instructions where it is made.
#[inline(never)]
fn plan_row<B: AsRef<[u8]> + AsMut<[u8]>>(
    row: &mut Conn<B>,
    key: &[u8; 32],
    built: &mut Built,
    now: u64,
) -> bool {
    if row.syn_unsent() {
        row.seat_iss(isn(key, &row.ends, now));
    }
    let plan = match row.plan() {
        Planned::Segment(plan) => plan,
        Planned::Held => {
            row.owes = false;
            row.hold(now);
            return false;
        }
        Planned::Nothing => {
            row.owes = false;
            return false;
        }
    };
    if now > row.now {
        row.now = now;
    }
    let Some(b) = row.build(&plan) else {
        return false;
    };
    built.plan.seq = b.plan.seq;
    built.plan.text = b.plan.text;
    built.plan.flags = b.plan.flags;
    built.header = b.header;
    built.window = b.window;
    true
}

/// The segment for `row`, by its state.
#[allow(
    clippy::inline_always,
    clippy::too_many_arguments,
    reason = "inlining into Tcp::take lets DSE eliminate Decoded and avoids constructing Ends on established segments"
)]
#[inline(always)]
fn arrive_row<B: AsRef<[u8]> + AsMut<[u8]>>(
    row: &mut Conn<B>,
    mss: Option<u16>,
    window_scale: Option<u8>,
    seg: Seg,
    bytes: &[u8],
    network: &Network,
    source_port: u16,
    destination_port: u16,
    now: u64,
) -> Reply {
    // The row's clock steps to `now`; its timers run only when one is due
    // (`Conn::tick` does both).
    if now > row.now {
        row.now = now;
    }
    if reached(row.timers.wake, now) {
        row.tick(now);
    }
    row.heard(now);
    match row.state {
        State::Listen => {
            let ends = ends_of(network, source_port, destination_port);
            listen(row, mss, window_scale, seg, ends, now)
        }
        State::SynSent => {
            let shift = row.agreed.receive_shift;
            row.arrive_syn_sent(mss, window_scale, seg, shift)
        }
        State::Closed => arrive::reset_for(seg),
        _ => row.arrive_open(seg, bytes),
    }
}

/// A segment for a row in LISTEN (section 3.10.7.2): a reset ignored, an
/// ACK answered with a reset, a SYN taken.
#[cold]
#[inline(never)]
fn listen<B: AsRef<[u8]> + AsMut<[u8]>>(
    row: &mut Conn<B>,
    mss: Option<u16>,
    window_scale: Option<u8>,
    seg: Seg,
    ends: Ends,
    now: u64,
) -> Reply {
    if has(seg.flags, RST) {
        return Reply::None;
    }
    if has(seg.flags, ACK) {
        return Reply::Reset(seg.ack);
    }
    if has(seg.flags, SYN) {
        row.accept_syn(mss, window_scale, seg, ends, now);
    }
    Reply::None
}

/// TCP as a layer over IP: it takes segments with their datagram's
/// addresses and keeps what they carry; it sends its segments down with
/// the addresses to send them with. It is the top of the chain: its user
/// calls go to its rows.
impl<'a, M: Memory> Takes<'a> for Tcp<M> {
    type Below = FromIp<'a>;
    type Above = ToUser<'a>;
    type Refusal = PortUnreachable<Datagram<&'a [u8]>>;
    type UpperRefusal = CallError;

    /// A datagram from IP: the segment it carries, read where it lies in
    /// the packet, over the addresses of its header; or an ICMP error, for
    /// the connection it reports on.
    #[allow(
        clippy::inline_always,
        reason = "a transport's arrival is one body with IP's: out of line it costs a call and spills every poll"
    )]
    #[inline(always)]
    fn arrive(
        &mut self,
        now: u64,
        below: FromIp<'a>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        match below {
            Up::Upward(Upward::Transport { d, .. }) => {
                let (source, destination) = d.addresses();
                if let Some(network) = network_of(source, destination) {
                    let syns = syns_of(&d);
                    let _ = self.take(&network, d.datagram(), syns, now);
                }
            }
            Up::Upward(Upward::Error { e, .. }) => self.report(e),
            _ => {}
        }
        Arrival::Done
    }

    fn refused(&mut self, _now: u64, _why: CallError) {}

    fn held(&'a self) -> Option<ToUser<'a>> {
        None
    }

    fn held_refused(&self, _why: CallError) {}

    /// What TCP hands up with no segment, it answers to calls.
    #[allow(
        clippy::inline_always,
        reason = "asked before every prepare: it answers nothing and must cost nothing"
    )]
    #[inline(always)]
    fn pull(&mut self, _now: u64) -> Pulled<ToUser<'a>> {
        Pulled::Nothing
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
    #[inline(always)]
    fn prepare(&mut self, now: u64) -> Option<Header<ToIp>> {
        let Some(len) = self.choose_len(now) else {
            return None;
        };
        let requested = match self.prepared {
            Prepared::Row(at) => match self.rows.row(at) {
                Some(row) => send_of(&row.ends.network, len),
                None => return None,
            },
            Prepared::Reset => send_of(&self.owed.as_ref()[self.owed_start].ends.network, len),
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

    fn unsent(&mut self, now: u64, _why: SendRefusal) {
        self.unsent_chosen(now);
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
