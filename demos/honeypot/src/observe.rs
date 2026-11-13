//! What the honeypot writes down: every packet in a pcapng file, and a
//! typed [`Observation`] per event of interest as one JSON object per line.
//!
//! The [`Observer`] sees each packet as it crosses an attachment, before
//! the world does. The pcapng file gets each packet as it crossed
//! ([`Observer::crossed`]). The observations are made from whole packets
//! ([`Observer::whole`]): the relay puts fragments together, and the world
//! gets the whole packet it made. A packet from the sandbox side whose IPv4
//! header or TCP checksum is wrong is excluded from TCP correlation, as a host
//! discards it unread. Readable port-zero headers are still recorded with
//! checksum validity, independently of host acceptance. Other TCP packets are logged as the world sees them,
//! whether or not the world then takes it: one for an address the world
//! does not reach, or with a source its route refuses, is logged and
//! dropped, and its line names that address. For packets from the sandbox
//! side it records:
//!
//! - every SYN ([`Observation::Syn`]): source and destination, flags, the TTL
//!   it arrived with, all its TCP
//!   options in order, why the options could not all be read, the MPTCP
//!   options decoded, its payload, and the time since the same source's
//!   previous SYN when that SYN was within the burst window;
//! - every other segment with a payload, a FIN, a RST or an MPTCP option
//!   ([`Observation::Segment`]), with its options and payload;
//! - a burst of SYNs, or of SYNs with MP_JOIN, from one source address
//!   ([`Observation::Burst`]).
//!
//! A SYN carries the source address its sender wrote, which a sender can
//! spoof, so the source of a `syn` or `burst` line is a claim. A matching
//! handshake ACK provides evidence of return-path reachability. It does
//! not authenticate the sender or prove its identity.
//!
//! For packets to the sandbox side it records each RST the world sends,
//! and the SYN-ACK that first answers a SYN within the handshake timeout
//! ([`Observation::Answer`]), with their options. The SYN-ACKs the world
//! sends again, until the handshake completes, are in the capture only.
//!
//! The observer hands each observation, as a typed value, and each packet's
//! pcapng block to an [`EventSink`]. It never serializes or writes a file:
//! the bounded writer in [`crate::evidence`] does, on its own thread.
//! Rejected admission is counted, and the next observation accepted after
//! capture recovers reports it ([`Observation::Lost`]). The writer
//! separately counts persistence failures.
//!
//! Without restricted evidence, a segment's payload is logged as its
//! length only ([`Payload`]), and SSH facts are redacted
//! ([`fictionet_extras::ssh::honeypot::Record::redacted`]).
//!
//! Each option list is logged twice over: every option with its bytes, in
//! order ([`Opt`]), and the MPTCP ones decoded with every field the stdlib
//! codec reads ([`Mptcp`]). So signatures written later can be run over
//! either.
//!
//! Repeated option-bearing SYNs are a separate signal from MP_CAPABLE
//! offers that close or expire without inbound data. The former requires
//! the same attachment, address pair, ports and initial sequence number,
//! and records whether no answer was observed, a SYN-ACK was observed, or
//! an ACK matched both sequence numbers. Completed attempts remain eligible
//! only until the original first-SYN deadline, not a fresh interval after
//! the ACK. Completion and repeat timing let consumers assess proximity
//! without an arbitrary definition of "just completed". A close or a SYN
//! with a new initial sequence number on that attachment and tuple ends
//! correlation. These are bounded observations, not proof of kernel request
//! state or exploitation. Burst records remain a general traffic heuristic.
//!
//! The observer keeps burst state for a source only while that source has
//! a SYN within the burst window. Answers and probe attempts are tracked
//! separately for at most the listener's 63 second handshake timeout.
//! All expire even when no further packets arrive, bounding retention
//! after a spoofed flood.
//! The time since a source's previous SYN is given when that SYN was within
//! the window; each line's timestamp gives longer gaps.

use fictionet::stdlib::layer::ScopeSource;
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::Arc;
use std::task::{Context, Waker};
use std::time::Duration;

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::network::ip::{self, Ipv4Option, Ipv4Timestamp, protocol};
use fictionet::stdlib::network::tcp::{self, OptionsError, TcpOption};
use fictionet::stdlib::pcap;
use fictionet::stdlib::protocols::mptcp::{self, AddAddr, Capable, Dss, Join, Keys, Mapping};
use fictionet::stdlib::protocols::mptcp::{MptcpOption, Sequence};
use fictionet::time::Instant;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::Clock;
use crate::config::Burst;
use crate::evidence::EventSink;
use crate::record::{Observed, Packet, PacketSource, Provenance};
use fictionet_extras::linux::mptcp::Tokens;
use fictionet_extras::ssh::honeypot::Record as SshRecord;

const FIN: u8 = 0x01;
const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const ACK: u8 = 0x10;

const ANSWER_TIMEOUT: Duration = Duration::from_secs(63);

/// Maximum entries in each detector collection, independent of expiry.
pub const STATE_LIMIT: usize = 4096;

/// Which way a packet crosses an attachment, logged as `in` or `out`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Direction {
    /// From the sandbox (or the internet) into the world.
    In,
    /// From the world to the sandbox.
    Out,
}

impl fmt::Display for Direction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Direction::In => "in",
            Direction::Out => "out",
        })
    }
}

/// One event, as a line of the log. Times are microseconds since the Unix
/// epoch. `attachment` names the attachment the packet crossed:
/// `internet` for the route, or a sandbox's name.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum Observation {
    /// Application gate input, including refused attempts.
    Trap {
        at_us: u64,
        src: SocketAddr,
        dst: SocketAddr,
        session: String,
        trap: crate::traps::TrapEvent,
    },
    /// Transport facts independent of application interpretation.
    Network {
        at_us: u64,
        attachment: Arc<str>,
        direction: Direction,
        src: SocketAddr,
        dst: SocketAddr,
        fact: crate::network_observe::Fact,
    },
    /// An SSH protocol fact, redacted unless evidence is restricted.
    Ssh { at_us: u64, ssh: SshRecord },
    /// A readable literal zero port on an original incoming IP packet.
    PortZero {
        /// Time at the world attachment, not a hardware arrival timestamp.
        at_us: u64,
        /// The attachment carrying the original packet.
        attachment: Arc<str>,
        /// TCP or UDP as the IP protocol number.
        protocol: u8,
        /// The source address and port.
        src: SocketAddr,
        /// The destination address and port.
        dst: SocketAddr,
        /// Packet identity also recorded in the capture comment.
        capture_packet: u64,
        /// Whether the capture sink accepted this packet, not a durability claim.
        capture_queued: bool,
        /// Whether this is the first fragment of a fragmented datagram.
        fragmented: bool,
        /// IP and transport checksum validity, unknown for incomplete datagrams.
        checksum_valid: Option<bool>,
    },
    /// Correlation state could not be admitted at its hard population limit.
    StateLimit {
        /// Time of the rejected admission.
        at_us: u64,
        /// The bounded collection whose admission was rejected.
        collection: Collection,
        /// Maximum retained entries.
        limit: usize,
    },
    /// A SYN into the world.
    Syn {
        /// When it arrived.
        at_us: u64,
        /// The attachment it came through.
        attachment: Arc<str>,
        /// Its source address and port.
        src: SocketAddr,
        /// Its destination address and port.
        dst: SocketAddr,
        /// Its TCP flags.
        flags: Flags,
        /// Its initial sequence number.
        seq: u32,
        /// Its IPv4 time to live or IPv6 hop limit, as it arrived. Lines
        /// written before the honeypot kept it have none.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        ttl: Option<u8>,
        /// Its IPv4 options in wire order, including unknown or malformed data.
        ipv4_options: Vec<Ipv4Opt>,
        /// Its complete IPv4 option bytes, including padding after End of List.
        ipv4_options_raw: Hex,
        /// Its TCP options, in order, up to the first malformed one.
        options: Vec<Opt>,
        /// Why its options could not all be read.
        #[serde(skip_serializing_if = "Option::is_none")]
        options_fault: Option<OptionsFault>,
        /// Its MPTCP options, decoded.
        mptcp: Vec<Mptcp>,
        /// Its payload, when it carried one.
        #[serde(flatten)]
        payload: Option<Payload>,
        /// Microseconds since this source's previous SYN, if that was
        /// within the burst window.
        #[serde(skip_serializing_if = "Option::is_none")]
        gap_us: Option<u64>,
    },
    /// Any other segment into the world with a payload, a FIN, a RST or
    /// MPTCP options.
    Segment {
        /// When it arrived.
        at_us: u64,
        /// The attachment it came through.
        attachment: Arc<str>,
        /// Its source address and port.
        src: SocketAddr,
        /// Its destination address and port.
        dst: SocketAddr,
        /// Its TCP flags.
        flags: Flags,
        /// Its sequence number.
        seq: u32,
        /// Its TCP options, in order, up to the first malformed one.
        options: Vec<Opt>,
        /// Why its options could not all be read.
        #[serde(skip_serializing_if = "Option::is_none")]
        options_fault: Option<OptionsFault>,
        /// Its MPTCP options, decoded.
        mptcp: Vec<Mptcp>,
        /// Its payload.
        #[serde(flatten)]
        payload: Payload,
    },
    /// A RST from the world, or the SYN-ACK that first answers a SYN.
    Answer {
        /// When it left.
        at_us: u64,
        /// The attachment it went out on.
        attachment: Arc<str>,
        /// The world's address and port.
        src: SocketAddr,
        /// The address and port it went to.
        dst: SocketAddr,
        /// Its TCP flags.
        flags: Flags,
        /// Its TCP options, in order.
        options: Vec<Opt>,
        /// Its MPTCP options, decoded.
        mptcp: Vec<Mptcp>,
    },
    /// A SYN repeated an option-bearing attempt within its observation lifetime.
    IpOptionsRetransmit {
        /// When the repeated SYN arrived.
        at_us: u64,
        /// The attachment both SYNs crossed.
        attachment: Arc<str>,
        /// The claimed source address and port.
        src: SocketAddr,
        /// The destination address and port; an offer need not reach a listener.
        dst: SocketAddr,
        /// The repeated initial sequence number.
        seq: u32,
        /// When the first option-bearing SYN arrived.
        first_syn_us: u64,
        /// When the preceding SYN for this attempt arrived.
        previous_syn_us: u64,
        /// Microseconds since the preceding SYN for this attempt.
        gap_us: u64,
        /// How far the observed handshake progressed.
        phase: RequestPhase,
        /// When the first matching SYN-ACK was observed, if any.
        #[serde(skip_serializing_if = "Option::is_none")]
        answered_us: Option<u64>,
        /// When the matching handshake ACK was first observed, if any.
        #[serde(skip_serializing_if = "Option::is_none")]
        completed_us: Option<u64>,
        /// Microseconds since the matching handshake ACK, if any.
        #[serde(skip_serializing_if = "Option::is_none")]
        since_completed_us: Option<u64>,
    },
    /// An MP_CAPABLE offer ended or expired without inbound payload.
    MptcpNoData {
        /// When it ended or expired.
        at_us: u64,
        /// Its attachment.
        attachment: Arc<str>,
        /// Its claimed source address and port.
        src: SocketAddr,
        /// Its listener address and port.
        dst: SocketAddr,
        /// Its initial sequence number.
        seq: u32,
        /// Whether an ACK matched the observed SYN and SYN-ACK.
        completed: bool,
        /// How observation ended.
        end: ProbeEnd,
        /// No local capture queue rejection was seen during this observation.
        /// Unknown for reassembled packets without all fragment references.
        /// Device loss and later persistence failure are accounted separately.
        capture_queue_complete: Option<bool>,
    },
    /// A source sent a burst of SYNs: see the [module docs](self).
    Burst {
        /// When the SYN that made it a burst arrived.
        at_us: u64,
        /// The source address.
        src: IpAddr,
        /// What the SYNs carried.
        kind: BurstKind,
        /// How many there were within the window.
        syns: usize,
        /// The window, in microseconds.
        window_us: u64,
    },
    /// What the files could not take since the last line, such as while
    /// the disk was full: see the [module docs](self).
    Lost {
        /// When the log took lines again.
        at_us: u64,
        /// Packets left out of the capture.
        packets: u64,
        /// Observations left out of the log.
        observations: u64,
    },
}

/// A bounded collection of the observer's correlation state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Collection {
    /// Open connections across every service.
    Connections,
    /// Option-bearing and MP_CAPABLE connection attempts.
    Probes,
    /// SYNs in the burst window and SYNs awaiting an answer.
    Syns,
}

/// A segment's payload: its bytes with restricted evidence, otherwise only
/// its length.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Payload {
    /// The bytes, logged as `payload`.
    #[serde(rename = "payload")]
    Kept(Hex),
    /// How many bytes, logged as `payload_bytes`.
    #[serde(rename = "payload_bytes")]
    Counted(usize),
}

impl Payload {
    /// `bytes` kept whole when `restricted`, otherwise counted.
    fn new(bytes: &[u8], restricted: bool) -> Payload {
        if restricted {
            Payload::Kept(Hex(bytes.to_vec()))
        } else {
            Payload::Counted(bytes.len())
        }
    }
}

/// The observed progress of an option-bearing connection attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RequestPhase {
    /// No matching SYN-ACK was observed; this may be off-target traffic.
    Offered,
    /// A matching SYN-ACK, but no matching handshake ACK, was observed.
    Pending,
    /// Both handshake sequence numbers were acknowledged within the lifetime.
    Completed,
}

/// Why a no-data observation ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProbeEnd {
    /// Either side sent FIN or RST.
    Close,
    /// The existing handshake observation timeout elapsed.
    Expired,
}

/// A decoded IPv4 option, retaining opaque bytes when decoding is impossible.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Ipv4Opt {
    /// End of the option list.
    EndOfList,
    /// A padding byte.
    NoOperation,
    /// Recorded IPv4 addresses.
    RecordRoute { pointer: u8, routes: Vec<Ipv4Addr> },
    /// A loose source route.
    LooseSourceRoute { pointer: u8, routes: Vec<Ipv4Addr> },
    /// A strict source route.
    StrictSourceRoute { pointer: u8, routes: Vec<Ipv4Addr> },
    /// Timestamp option header and typed entries.
    Timestamp {
        pointer: u8,
        overflow: u8,
        timestamps: Timestamp,
    },
    /// The original security labels.
    Security {
        security: u16,
        compartments: u16,
        handling_restrictions: u16,
        transmission_control_code: [u8; 3],
    },
    /// The obsolete stream identifier.
    StreamId { value: u16 },
    /// Router Alert value.
    RouterAlert { value: u16 },
    /// An unrecognized option with its data.
    Unknown { number: u8, data: Hex },
    /// A malformed option with its remaining bytes.
    Malformed { number: u8, data: Hex },
}

/// The entry format selected by the IPv4 Timestamp flag.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "format", content = "entries", rename_all = "snake_case")]
pub enum Timestamp {
    /// Milliseconds since midnight UTC.
    Timestamps(Vec<u32>),
    /// Recorded address and timestamp pairs.
    Addresses(Vec<(Ipv4Addr, u32)>),
    /// Prespecified addresses and their timestamps.
    Prespecified(Vec<(Ipv4Addr, u32)>),
    /// An unknown flag and the bytes it describes.
    Unknown { flags: u8, data: Hex },
}

impl From<Ipv4Option> for Ipv4Opt {
    fn from(option: Ipv4Option) -> Self {
        match option {
            Ipv4Option::EndOfList => Self::EndOfList,
            Ipv4Option::NoOperation => Self::NoOperation,
            Ipv4Option::RecordRoute { pointer, routes } => Self::RecordRoute { pointer, routes },
            Ipv4Option::LooseSourceRoute { pointer, routes } => {
                Self::LooseSourceRoute { pointer, routes }
            }
            Ipv4Option::StrictSourceRoute { pointer, routes } => {
                Self::StrictSourceRoute { pointer, routes }
            }
            Ipv4Option::Timestamp {
                pointer,
                overflow,
                timestamps,
            } => Self::Timestamp {
                pointer,
                overflow,
                timestamps: match timestamps {
                    Ipv4Timestamp::Timestamps(values) => Timestamp::Timestamps(values),
                    Ipv4Timestamp::Addresses(values) => Timestamp::Addresses(values),
                    Ipv4Timestamp::Prespecified(values) => Timestamp::Prespecified(values),
                    Ipv4Timestamp::Unknown { flags, data } => Timestamp::Unknown {
                        flags,
                        data: Hex(data),
                    },
                },
            },
            Ipv4Option::Security {
                security,
                compartments,
                handling_restrictions,
                transmission_control_code,
            } => Self::Security {
                security,
                compartments,
                handling_restrictions,
                transmission_control_code,
            },
            Ipv4Option::StreamId(value) => Self::StreamId { value },
            Ipv4Option::RouterAlert(value) => Self::RouterAlert { value },
            Ipv4Option::Unknown { kind, data } => Self::Unknown {
                number: kind,
                data: Hex(data),
            },
            Ipv4Option::Malformed { kind, data } => Self::Malformed {
                number: kind,
                data: Hex(data),
            },
        }
    }
}

/// What the SYNs of a burst carried.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BurstKind {
    /// Any SYN.
    Syns,
    /// SYNs with MP_JOIN.
    Joins,
}

/// Why a segment's options could not all be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OptionsFault {
    /// The header length does not fit the segment.
    Header,
    /// An option's Length is under 2 or runs past the header.
    Malformed,
}

/// One TCP option, as logged.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Opt {
    /// No-Operation.
    Nop,
    /// Maximum Segment Size.
    Mss {
        /// The size.
        value: u16,
    },
    /// Window Scale.
    WindowScale {
        /// The shift.
        shift: u8,
    },
    /// SACK-Permitted.
    SackPermitted,
    /// SACK blocks.
    Sack {
        /// Left and right edges.
        blocks: Vec<(u32, u32)>,
    },
    /// Timestamps.
    Timestamps {
        /// TSval.
        tsval: u32,
        /// TSecr.
        tsecr: u32,
    },
    /// Any other kind, MPTCP's 30 included, or a known kind of another
    /// length: the bytes after Kind and Length.
    Other {
        /// The kind.
        number: u8,
        /// The data.
        data: Hex,
    },
}

impl From<&TcpOption> for Opt {
    fn from(option: &TcpOption) -> Opt {
        match option {
            TcpOption::NoOperation => Opt::Nop,
            TcpOption::MaxSegmentSize(value) => Opt::Mss { value: *value },
            TcpOption::WindowScale(shift) => Opt::WindowScale { shift: *shift },
            TcpOption::SackPermitted => Opt::SackPermitted,
            TcpOption::Sack(blocks) => Opt::Sack {
                blocks: blocks.clone(),
            },
            TcpOption::Timestamps { tsval, tsecr } => Opt::Timestamps {
                tsval: *tsval,
                tsecr: *tsecr,
            },
            TcpOption::Unknown { kind, data } => Opt::Other {
                number: *kind,
                data: Hex(data.clone()),
            },
        }
    }
}

/// One MPTCP option (RFC 8684), as logged, with every field the stdlib
/// codec reads. Keys, tokens and HMACs are in hex.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "subtype", rename_all = "snake_case")]
pub enum Mptcp {
    /// MP_CAPABLE. Which of the keys and data parameters are there says
    /// which form it has: none on a SYN, the sender's key on a SYN-ACK,
    /// both keys on the third ACK, and the data parameters too on the first
    /// data.
    MpCapable {
        /// The version.
        version: u8,
        /// Flag A.
        checksum_required: bool,
        /// Flag B.
        extensibility: bool,
        /// Flag C.
        no_new_subflows: bool,
        /// Flags D to H.
        algorithms: u8,
        /// The sender's key, when the option has one.
        #[serde(skip_serializing_if = "Option::is_none")]
        sender_key: Option<Key>,
        /// The receiver's key, when the option echoes it.
        #[serde(skip_serializing_if = "Option::is_none")]
        receiver_key: Option<Key>,
        /// The first data's length, when it carries one.
        #[serde(skip_serializing_if = "Option::is_none")]
        data_level_length: Option<u16>,
        /// The first data's DSS checksum, when it carries one.
        #[serde(skip_serializing_if = "Option::is_none")]
        checksum: Option<u16>,
    },
    /// MP_JOIN on a SYN.
    MpJoinSyn {
        /// Flag B.
        backup: bool,
        /// The sender's address ID.
        address_id: u8,
        /// The token of the connection it joins.
        token: Token,
        /// Whether one of the server's open connections has that token.
        token_known: bool,
        /// The sender's random number.
        random: u32,
    },
    /// MP_JOIN on a SYN-ACK.
    MpJoinSynAck {
        /// Flag B.
        backup: bool,
        /// The sender's address ID.
        address_id: u8,
        /// The truncated HMAC.
        hmac: Hex,
        /// The sender's random number.
        random: u32,
    },
    /// MP_JOIN on the third ACK.
    MpJoinAck {
        /// The HMAC.
        hmac: Hex,
    },
    /// DSS.
    Dss {
        /// The Data ACK, with its size.
        #[serde(skip_serializing_if = "Option::is_none")]
        data_ack: Option<Seq>,
        /// The data sequence mapping.
        #[serde(skip_serializing_if = "Option::is_none")]
        mapping: Option<DssMapping>,
        /// DATA_FIN.
        data_fin: bool,
    },
    /// ADD_ADDR.
    AddAddr {
        /// The address ID.
        address_id: u8,
        /// The address.
        address: IpAddr,
        /// The port, if given.
        #[serde(skip_serializing_if = "Option::is_none")]
        port: Option<u16>,
        /// The truncated HMAC. None for an echo (flag E), which has none.
        #[serde(skip_serializing_if = "Option::is_none")]
        hmac: Option<Hex>,
    },
    /// REMOVE_ADDR.
    RemoveAddr {
        /// The address IDs.
        address_ids: Vec<u8>,
    },
    /// MP_PRIO.
    MpPrio {
        /// Flag B.
        backup: bool,
    },
    /// MP_FAIL.
    MpFail {
        /// The data sequence number.
        data_sequence_number: u64,
    },
    /// MP_FASTCLOSE.
    MpFastclose {
        /// The receiver's key.
        receiver_key: Key,
    },
    /// MP_TCPRST.
    MpTcprst {
        /// Flag T.
        transient: bool,
        /// The reason code.
        reason: u8,
    },
    /// An option of kind 30 the codec could not read.
    Malformed {
        /// Why, as the codec says.
        fault: MptcpFault,
        /// The bytes after Kind and Length.
        data: Hex,
    },
}

/// A DSS sequence number with the size it was sent at: the stdlib codec's
/// [`Sequence`], as logged, such as `{"short": 5}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Seq {
    /// 4 octets.
    Short(u32),
    /// 8 octets.
    Long(u64),
}

impl From<Sequence> for Seq {
    fn from(sequence: Sequence) -> Seq {
        match sequence {
            Sequence::Short(n) => Seq::Short(n),
            Sequence::Long(n) => Seq::Long(n.to_bits()),
        }
    }
}

/// A DSS data sequence mapping, as logged.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DssMapping {
    /// The data sequence number of the first byte, with its size.
    pub data_sequence_number: Seq,
    /// The subflow sequence number of the first byte.
    pub subflow_sequence_number: u32,
    /// How many bytes it covers.
    pub data_level_length: u16,
    /// The DSS checksum, when it has one.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub checksum: Option<u16>,
}

/// Why an MPTCP option could not be read: the stdlib codec's
/// [`mptcp::Error`], as logged.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "fault", rename_all = "snake_case")]
pub enum MptcpFault {
    /// No subtype.
    NoSubtype,
    /// Longer than a TCP header holds.
    TooLong,
    /// An unassigned or experimental subtype.
    Subtype {
        /// The subtype.
        subtype: u8,
    },
    /// A Length the subtype does not define.
    Length {
        /// The subtype.
        subtype: u8,
        /// The option's Length.
        length: usize,
    },
    /// MP_CAPABLE with no crypto algorithm.
    NoAlgorithm,
    /// A value the codec cannot write, which reading never gives.
    Unwritable,
}

impl From<mptcp::Error> for MptcpFault {
    fn from(error: mptcp::Error) -> MptcpFault {
        match error {
            mptcp::Error::NoSubtype => MptcpFault::NoSubtype,
            mptcp::Error::TooLong(_) => MptcpFault::TooLong,
            mptcp::Error::Unwritable => MptcpFault::Unwritable,
            mptcp::Error::Subtype(subtype) => MptcpFault::Subtype { subtype },
            mptcp::Error::Length { subtype, length } => MptcpFault::Length { subtype, length },
            mptcp::Error::NoAlgorithm => MptcpFault::NoAlgorithm,
        }
    }
}

impl Mptcp {
    /// The option with this data, the bytes after Kind and Length.
    /// `known` says whether a token names an open connection.
    fn read(data: &[u8], known: impl Fn(u32) -> bool) -> Mptcp {
        match MptcpOption::parse(data) {
            Ok(option) => Mptcp::from_option(option, known),
            Err(error) => Mptcp::Malformed {
                fault: error.into(),
                data: Hex(data.to_vec()),
            },
        }
    }

    /// `option` as logged. Every field is taken apart by name, so a field
    /// the codec gains cannot be left out unseen.
    fn from_option(option: MptcpOption, known: impl Fn(u32) -> bool) -> Mptcp {
        match option {
            MptcpOption::Capable(Capable {
                version,
                checksum_required,
                extensibility,
                no_new_subflows,
                algorithms,
                keys,
            }) => {
                let (sender, receiver, data_level_length, checksum) = match keys {
                    Keys::Absent => (None, None, None, None),
                    Keys::Sender(key) => (Some(key), None, None, None),
                    Keys::Both { sender, receiver } => (Some(sender), Some(receiver), None, None),
                    Keys::Data {
                        sender,
                        receiver,
                        data_level_length,
                        checksum,
                    } => (
                        Some(sender),
                        Some(receiver),
                        Some(data_level_length),
                        checksum,
                    ),
                };
                Mptcp::MpCapable {
                    version,
                    checksum_required,
                    extensibility,
                    no_new_subflows,
                    algorithms,
                    sender_key: sender.map(Key),
                    receiver_key: receiver.map(Key),
                    data_level_length,
                    checksum,
                }
            }
            MptcpOption::Join(Join::Syn {
                backup,
                address_id,
                token,
                random,
            }) => Mptcp::MpJoinSyn {
                backup,
                address_id,
                token: Token(token),
                token_known: known(token),
                random,
            },
            MptcpOption::Join(Join::SynAck {
                backup,
                address_id,
                hmac,
                random,
            }) => Mptcp::MpJoinSynAck {
                backup,
                address_id,
                hmac: Hex(hmac.to_vec()),
                random,
            },
            MptcpOption::Join(Join::Ack { hmac }) => Mptcp::MpJoinAck {
                hmac: Hex(hmac.to_vec()),
            },
            MptcpOption::Dss(Dss {
                data_ack,
                mapping,
                data_fin,
            }) => Mptcp::Dss {
                data_ack: data_ack.map(Seq::from),
                mapping: mapping.map(
                    |Mapping {
                         data_sequence_number,
                         subflow_sequence_number,
                         data_level_length,
                         checksum,
                     }| DssMapping {
                        data_sequence_number: data_sequence_number.into(),
                        subflow_sequence_number,
                        data_level_length,
                        checksum,
                    },
                ),
                data_fin,
            },
            MptcpOption::AddAddr(AddAddr {
                address_id,
                address,
                port,
                hmac,
            }) => Mptcp::AddAddr {
                address_id,
                address,
                port,
                hmac: hmac.map(|h| Hex(h.to_vec())),
            },
            MptcpOption::RemoveAddr { address_ids } => Mptcp::RemoveAddr { address_ids },
            MptcpOption::Prio { backup } => Mptcp::MpPrio { backup },
            MptcpOption::Fail {
                data_sequence_number,
            } => Mptcp::MpFail {
                data_sequence_number: data_sequence_number.to_bits(),
            },
            MptcpOption::FastClose { receiver_key } => Mptcp::MpFastclose {
                receiver_key: Key(receiver_key),
            },
            MptcpOption::TcpRst { transient, reason } => Mptcp::MpTcprst { transient, reason },
        }
    }
}

/// Bytes, logged as lowercase hex.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Hex(pub Vec<u8>);

impl fmt::Display for Hex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl Serialize for Hex {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Hex {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let text = String::deserialize(d)?;
        if !text.len().is_multiple_of(2) || !text.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(D::Error::custom("expected pairs of hex digits"));
        }
        (0..text.len())
            .step_by(2)
            .map(|at| u8::from_str_radix(&text[at..at + 2], 16).map_err(D::Error::custom))
            .collect::<Result<_, _>>()
            .map(Hex)
    }
}

/// Exactly `digits` lowercase hex digits.
fn fixed_hex<'de, D: Deserializer<'de>>(d: D, digits: usize) -> Result<u64, D::Error> {
    let text = String::deserialize(d)?;
    if text.len() != digits || !text.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return Err(D::Error::custom(format!("expected {digits} hex digits")));
    }
    u64::from_str_radix(&text, 16).map_err(D::Error::custom)
}

/// An MPTCP key, logged as 16 hex digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Key(pub u64);

impl Serialize for Key {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&format_args!("{:016x}", self.0))
    }
}

impl<'de> Deserialize<'de> for Key {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        fixed_hex(d, 16).map(Key)
    }
}

/// An MPTCP token, logged as 8 hex digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token(pub u32);

impl Serialize for Token {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&format_args!("{:08x}", self.0))
    }
}

impl<'de> Deserialize<'de> for Token {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        fixed_hex(d, 8).map(|token| Token(token as u32))
    }
}

/// TCP flags, logged as the names of those set, such as `SYN|ACK`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Flags(pub u8);

impl Flags {
    /// Each flag's name, by bit.
    const NAMES: [&str; 8] = ["FIN", "SYN", "RST", "PSH", "ACK", "URG", "ECE", "CWR"];
}

impl fmt::Display for Flags {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut set = Self::NAMES
            .iter()
            .enumerate()
            .filter(|(bit, _)| self.0 & (1 << bit) != 0)
            .map(|(_, name)| *name);
        if let Some(first) = set.next() {
            f.write_str(first)?;
        }
        set.try_for_each(|name| write!(f, "|{name}"))
    }
}

impl Serialize for Flags {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Flags {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let text = String::deserialize(d)?;
        text.split('|')
            .filter(|name| !name.is_empty())
            .try_fold(0, |flags, name| {
                let bit = Self::NAMES
                    .iter()
                    .position(|known| *known == name)
                    .ok_or_else(|| D::Error::custom(format!("unknown TCP flag {name}")))?;
                Ok(flags | 1 << bit)
            })
            .map(Flags)
    }
}

/// What the files could not take since the log last said so.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Lost {
    packets: u64,
    observations: u64,
}

/// The answer a SYN awaits: from the address the SYN went to, to the one
/// it came from, acknowledging its sequence number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Awaited {
    from: SocketAddr,
    to: SocketAddr,
    ack: u32,
}

/// A flow on one attachment; its probe records the current initial sequence.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Attempt {
    attachment: Arc<str>,
    src: SocketAddr,
    dst: SocketAddr,
}

struct Probe {
    seq: u32,
    capture_queue_complete: Option<bool>,
    capture_generation: u64,
    first: Instant,
    last_syn: Instant,
    options: bool,
    capable: bool,
    payload: bool,
    server_seq: Option<u32>,
    answered: Option<Instant>,
    completed: Option<Instant>,
}

impl Probe {
    fn report(
        &self,
        key: &Attempt,
        at_us: u64,
        end: ProbeEnd,
        capture_generation: u64,
    ) -> Option<Observation> {
        (self.capable && !self.payload).then(|| Observation::MptcpNoData {
            at_us,
            attachment: key.attachment.clone(),
            src: key.src,
            dst: key.dst,
            seq: self.seq,
            completed: self.completed.is_some(),
            end,
            capture_queue_complete: self
                .capture_queue_complete
                .map(|complete| complete && self.capture_generation == capture_generation),
        })
    }
}

/// One source address with a SYN in the burst window.
struct Source {
    /// When its last SYN arrived.
    last: Instant,
    /// Its SYNs, and those with MP_JOIN, in the window.
    syns: usize,
    joins: usize,
    /// Which bursts were flagged since it was last quiet for a window.
    flagged_syns: bool,
    flagged_joins: bool,
}

/// Makes the observations and the packet capture. See the [module docs](self).
pub struct Observer {
    events: EventSink,
    /// Whether the capture took the last packet.
    capturing: bool,
    lost: Lost,
    clock: Clock,
    burst: Burst,
    tokens: Arc<Tokens>,
    /// The SYNs within the window, oldest first: when, from where, whether
    /// each carried MP_JOIN.
    recent: VecDeque<(Instant, IpAddr, bool)>,
    sources: HashMap<IpAddr, Source>,
    /// Pending answers, with their most recent SYN and outstanding count.
    awaited: HashMap<Awaited, (Instant, usize)>,
    pending: VecDeque<(Instant, Awaited)>,
    probes: HashMap<Attempt, Probe>,
    expiry_waiter: Option<Waker>,
    capture_packet: u64,
    probe_expiry: Option<Instant>,
    capture_generation: u64,
    restricted_evidence: bool,
    network: crate::network_observe::Observer,
}

impl Observer {
    pub(crate) fn unix_seconds(&self, at: Instant) -> u64 {
        self.clock.unix_secs(at)
    }

    /// An observer that hands what it sees to `events`. `tokens` says which
    /// MP_JOIN tokens name an open connection, and `child_scopes` is the
    /// run's source of child scopes.
    pub fn new(
        child_scopes: &ScopeSource,
        events: EventSink,
        clock: Clock,
        burst: Burst,
        tokens: Arc<Tokens>,
    ) -> Observer {
        Observer {
            events,
            capturing: true,
            lost: Lost::default(),
            clock,
            burst,
            tokens,
            recent: VecDeque::new(),
            sources: HashMap::new(),
            awaited: HashMap::new(),
            pending: VecDeque::new(),
            probes: HashMap::new(),
            expiry_waiter: None,
            capture_packet: 0,
            probe_expiry: None,
            capture_generation: 0,
            restricted_evidence: false,
            network: crate::network_observe::Observer::new(child_scopes),
        }
    }

    pub(crate) fn restricted_evidence(&mut self, enabled: bool) {
        self.restricted_evidence = enabled;
    }

    pub(crate) fn connection_limit(&mut self, now: Instant) {
        self.write_observations(
            self.clock.micros(now),
            vec![Observation::StateLimit {
                at_us: self.clock.micros(now),
                collection: Collection::Connections,
                limit: crate::CONNECTION_LIMIT,
            }],
        );
    }

    /// How many source addresses have SYNs in the burst window.
    pub fn sources(&self) -> usize {
        self.sources.len()
    }

    /// Captures `packet`, which crossed `attachment` at `now`, as it is.
    /// Any bytes may come here.
    pub fn crossed(
        &mut self,
        attachment: &Arc<str>,
        direction: Direction,
        packet: &[u8],
        now: Instant,
    ) {
        let at_us = self.clock.micros(now);
        self.capture_packet += 1;
        let mut block = Vec::with_capacity(packet.len() + 64);
        // The comment is for people reading the capture; the writer takes
        // the ordinal and direction from the typed packet.
        pcap::packet(
            &mut block,
            at_us,
            packet.len(),
            packet,
            Some(&format!(
                "{attachment} {direction} packet={}",
                self.capture_packet
            )),
        );
        self.capturing = self.events.packet(Packet {
            ordinal: self.capture_packet,
            direction,
            block,
        });
        if !self.capturing {
            self.lost.packets += 1;
            self.capture_generation = self.capture_generation.saturating_add(1);
        }
        if direction == Direction::In
            && let Some(fact) = port_zero(
                attachment,
                packet,
                at_us,
                self.capture_packet,
                self.capturing,
            )
        {
            self.write_observations(at_us, vec![fact]);
        }
    }

    /// Observes what `packet` shows: a whole packet, as the world takes it
    /// in, that crossed `attachment` at `now`. Any bytes may come here.
    pub fn whole(
        &mut self,
        attachment: &Arc<str>,
        direction: Direction,
        packet: &[u8],
        now: Instant,
    ) {
        self.whole_with_provenance(attachment, direction, packet, now, false);
    }

    /// Observe a datagram reconstructed from captured fragments. It has no
    /// single original packet reference; the fragment captures remain separate.
    pub fn reassembled(
        &mut self,
        attachment: &Arc<str>,
        direction: Direction,
        packet: &[u8],
        now: Instant,
    ) {
        self.whole_with_provenance(attachment, direction, packet, now, true);
    }

    fn whole_with_provenance(
        &mut self,
        attachment: &Arc<str>,
        direction: Direction,
        packet: &[u8],
        now: Instant,
        reassembled: bool,
    ) {
        let coverage = (!reassembled).then_some(self.capturing);
        let mut observations = self.observe(attachment, direction, packet, now, coverage);
        observations.extend(self.network.packet(
            attachment,
            direction,
            packet,
            now,
            self.clock.micros(now),
        ));
        let source = PacketSource {
            capture_packet: (!reassembled && self.capture_packet > 0)
                .then_some(self.capture_packet),
            packet_provenance: if reassembled {
                Provenance::ReassembledIp
            } else {
                Provenance::AttachmentIp
            },
        };
        self.write_packet_observations(self.clock.micros(now), observations, Some(source));
    }

    /// Record a gate input through the same bounded evidence queue as packets.
    pub fn trap(
        &mut self,
        now: Instant,
        src: SocketAddr,
        dst: SocketAddr,
        session: String,
        trap: crate::traps::TrapEvent,
    ) {
        let at_us = self.clock.micros(now);
        self.write_observations(
            at_us,
            vec![Observation::Trap {
                at_us,
                src,
                dst,
                session,
                trap,
            }],
        );
    }

    /// Record an SSH fact through the same bounded evidence queue as
    /// packets. One the codec cannot write back is counted as lost.
    pub fn ssh(
        &mut self,
        context: &fictionet::stdlib::services::ssh::Context<'_>,
        event: &fictionet::stdlib::services::ssh::Event,
    ) {
        let at_us = self.clock.micros(context.now);
        let ssh = if self.restricted_evidence {
            SshRecord::new(context, event, Instant::ZERO)
        } else {
            SshRecord::redacted(context, event, Instant::ZERO)
        };
        match ssh {
            Ok(ssh) => self.write_observations(at_us, vec![Observation::Ssh { at_us, ssh }]),
            Err(_) => self.lost.observations += 1,
        }
    }

    fn write_observations(&mut self, at_us: u64, observations: Vec<Observation>) {
        self.write_packet_observations(at_us, observations, None);
    }

    fn write_packet_observations(
        &mut self,
        at_us: u64,
        mut observations: Vec<Observation>,
        packet: Option<PacketSource>,
    ) {
        if self.lost != Lost::default() && self.capturing {
            let lost = Observation::Lost {
                at_us,
                packets: self.lost.packets,
                observations: self.lost.observations,
            };
            observations.insert(0, lost);
            self.lost = Lost::default();
        }
        for observation in observations {
            // A lost report that is refused is still owed: it goes on the
            // next observation taken.
            let owed = match observation {
                Observation::Lost {
                    packets,
                    observations,
                    ..
                } => Lost {
                    packets,
                    observations,
                },
                _ => Lost {
                    packets: 0,
                    observations: 1,
                },
            };
            if !self.events.observation(Observed {
                observation,
                packet,
            }) {
                self.lost.packets += owed.packets;
                self.lost.observations += owed.observations;
            }
        }
    }

    /// What `packet`, a whole one, shows.
    fn observe(
        &mut self,
        attachment: &Arc<str>,
        direction: Direction,
        packet: &[u8],
        now: Instant,
        capture_queue_complete: Option<bool>,
    ) -> Vec<Observation> {
        self.expire(now);
        let Some(header) = ip::Header::parse_truncated(packet) else {
            return Vec::new();
        };
        if header.protocol != protocol::TCP || header.fragment.is_some_and(|f| f.offset != 0) {
            return Vec::new();
        }
        let t = header.payload(packet);
        if t.len() < 20 {
            return Vec::new();
        }
        // A host discards a packet with a wrong checksum unread (RFC 1122
        // sections 3.2.1.2 and 4.2.2.7).
        let wrong = || {
            (header.src.is_ipv4() && ip::checksum(&packet[..header.payload.start]) != 0)
                || ip::transport_checksum(header.src, header.dst, protocol::TCP, t) != 0
        };
        let mut checksum_valid = !wrong();
        if direction == Direction::In && !checksum_valid {
            return Vec::new();
        }
        let at_us = self.clock.micros(now);
        let src = SocketAddr::new(header.src, u16::from_be_bytes([t[0], t[1]]));
        let dst = SocketAddr::new(header.dst, u16::from_be_bytes([t[2], t[3]]));
        let seq = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
        let flags = t[13];
        let (read, options_fault) = match tcp::options(t) {
            Ok(options) => (options, None),
            Err(OptionsError::Malformed(read)) => (read, Some(OptionsFault::Malformed)),
            Err(OptionsError::Header) => (Vec::new(), Some(OptionsFault::Header)),
        };
        let tokens = &self.tokens;
        let mptcp: Vec<Mptcp> = read
            .iter()
            .filter_map(|o| match o {
                TcpOption::Unknown { kind, data } if *kind == mptcp::KIND => {
                    Some(Mptcp::read(data, |token| tokens.knows(token)))
                }
                _ => None,
            })
            .collect();
        let ipv4_options = ip::ipv4_options(packet).unwrap_or_default();
        let mut flow_dst = dst;
        if direction == Direction::Out {
            for option in &ipv4_options {
                match option {
                    Ipv4Option::LooseSourceRoute { pointer, routes }
                    | Ipv4Option::StrictSourceRoute { pointer, routes }
                        if usize::from(*pointer) <= 3 + routes.len() * 4 =>
                    {
                        flow_dst.set_ip((*routes.last().expect("unconsumed route slot")).into());
                        break;
                    }
                    _ => {}
                }
            }
            if flow_dst != dst {
                checksum_valid = ip::checksum(&packet[..header.payload.start]) == 0
                    && ip::transport_checksum(header.src, flow_dst.ip(), protocol::TCP, t) == 0;
            }
        }
        let options: Vec<Opt> = read.iter().map(Opt::from).collect();
        let attachment = attachment.clone();
        let offset = usize::from(t[12] >> 4) * 4;
        let track = checksum_valid
            && ip::Header::parse_whole(packet).is_some()
            && (20..=t.len()).contains(&offset);
        let opening = flags & (SYN | ACK | RST | FIN) == SYN;
        let payload: &[u8] = t.get(offset..).filter(|_| offset >= 20).unwrap_or_default();
        let ack = u32::from_be_bytes([t[8], t[9], t[10], t[11]]);
        let mut signals = Vec::new();
        let key = Attempt {
            attachment: attachment.clone(),
            src: if direction == Direction::In {
                src
            } else {
                flow_dst
            },
            dst: if direction == Direction::In { dst } else { src },
        };
        if track
            && direction == Direction::In
            && opening
            && self.probes.get(&key).is_some_and(|probe| probe.seq != seq)
        {
            self.probes.remove(&key);
        }
        let mut closing = false;
        if track && let Some(probe) = self.probes.get_mut(&key) {
            let incoming = direction == Direction::In;
            if !incoming
                && flags & (SYN | ACK | RST | FIN) == SYN | ACK
                && ack == probe.seq.wrapping_add(1)
                && probe.completed.is_none()
            {
                probe.server_seq = Some(seq);
                probe.answered.get_or_insert(now);
            }
            if incoming
                && flags & (SYN | RST | ACK) == ACK
                && seq == probe.seq.wrapping_add(1)
                && probe
                    .server_seq
                    .is_some_and(|server| ack == server.wrapping_add(1))
            {
                probe.completed.get_or_insert(now);
            }
            let belongs = probe.completed.is_some()
                || (incoming
                    && seq
                        == if flags & SYN != 0 {
                            probe.seq
                        } else {
                            probe.seq.wrapping_add(1)
                        })
                || (!incoming && flags & ACK != 0 && ack == probe.seq.wrapping_add(1));
            if incoming && belongs && !payload.is_empty() {
                probe.payload = true;
            }
            closing = belongs && flags & (FIN | RST) != 0;
        }
        if closing {
            let probe = self.probes.remove(&key).unwrap();
            signals.extend(probe.report(&key, at_us, ProbeEnd::Close, self.capture_generation));
        }
        if direction == Direction::Out {
            let rst = flags & RST != 0;
            let syn_ack = flags & (SYN | ACK) == SYN | ACK;
            let ack = u32::from_be_bytes([t[8], t[9], t[10], t[11]]);
            let awaited = Awaited {
                from: src,
                to: flow_dst,
                ack,
            };
            // An answer with no pending SYN is a retransmission.
            let first = (rst || syn_ack) && self.answered(awaited);
            if rst || (syn_ack && first) {
                signals.push(Observation::Answer {
                    at_us,
                    attachment,
                    src,
                    dst,
                    flags: Flags(flags),
                    options,
                    mptcp,
                });
                return signals;
            }
            return signals;
        }
        if flags & (SYN | RST | ACK) == SYN {
            let join = mptcp.iter().any(|m| matches!(m, Mptcp::MpJoinSyn { .. }));
            let awaited = Awaited {
                from: dst,
                to: src,
                ack: seq.wrapping_add(1),
            };
            let key = Attempt {
                attachment: attachment.clone(),
                src,
                dst,
            };
            if track && opening {
                if let Some(probe) = self.probes.get_mut(&key) {
                    if probe.options {
                        let completed_us = probe.completed.map(|at| self.clock.micros(at));
                        signals.push(Observation::IpOptionsRetransmit {
                            at_us,
                            attachment: attachment.clone(),
                            src,
                            dst,
                            seq,
                            first_syn_us: self.clock.micros(probe.first),
                            previous_syn_us: self.clock.micros(probe.last_syn),
                            gap_us: now
                                .since_start()
                                .saturating_sub(probe.last_syn.since_start())
                                .as_micros() as u64,
                            phase: if probe.completed.is_some() {
                                RequestPhase::Completed
                            } else if probe.answered.is_some() {
                                RequestPhase::Pending
                            } else {
                                RequestPhase::Offered
                            },
                            answered_us: probe.answered.map(|at| self.clock.micros(at)),
                            completed_us,
                            since_completed_us: completed_us.map(|at| at_us.saturating_sub(at)),
                        });
                    }
                    probe.last_syn = now;
                } else {
                    let has_options = header.src.is_ipv4() && header.payload.start > 20;
                    let capable = mptcp
                        .iter()
                        .any(|option| matches!(option, Mptcp::MpCapable { .. }));
                    if (has_options || capable) && self.probes.len() >= STATE_LIMIT {
                        signals.push(Observation::StateLimit {
                            at_us,
                            collection: Collection::Probes,
                            limit: STATE_LIMIT,
                        });
                    } else if has_options || capable {
                        let deadline = now + ANSWER_TIMEOUT;
                        self.probe_expiry =
                            Some(self.probe_expiry.map_or(deadline, |at| at.min(deadline)));
                        self.probes.insert(
                            key,
                            Probe {
                                seq,
                                capture_queue_complete,
                                capture_generation: self.capture_generation,
                                first: now,
                                last_syn: now,
                                options: has_options,
                                capable,
                                payload: !payload.is_empty(),
                                server_seq: None,
                                answered: None,
                                completed: None,
                            },
                        );
                    }
                }
            }
            let (gap_us, bursts) = self.syn(src.ip(), join, awaited, now);
            let mut out = vec![Observation::Syn {
                at_us,
                attachment,
                src,
                dst,
                flags: Flags(flags),
                seq,
                ttl: Some(if header.src.is_ipv4() {
                    packet[8]
                } else {
                    packet[7]
                }),
                ipv4_options: ipv4_options.into_iter().map(Ipv4Opt::from).collect(),
                ipv4_options_raw: Hex(if header.src.is_ipv4() {
                    packet[20..header.payload.start].to_vec()
                } else {
                    Vec::new()
                }),
                options,
                options_fault,
                mptcp,
                payload: (!payload.is_empty())
                    .then(|| Payload::new(payload, self.restricted_evidence)),
                gap_us,
            }];
            out.extend(bursts.into_iter().map(|(kind, syns)| Observation::Burst {
                at_us,
                src: src.ip(),
                kind,
                syns,
                window_us: self.burst.window.as_micros() as u64,
            }));
            out.extend(signals);
            return out;
        }
        if payload.is_empty() && mptcp.is_empty() && flags & (FIN | RST) == 0 {
            return signals;
        }
        signals.push(Observation::Segment {
            at_us,
            attachment,
            src,
            dst,
            flags: Flags(flags),
            seq,
            options,
            options_fault,
            mptcp,
            payload: Payload::new(payload, self.restricted_evidence),
        });
        signals
    }

    /// Whether a SYN awaits `answer`. It awaits it no more.
    fn answered(&mut self, answer: Awaited) -> bool {
        let Some(waiting) = self.awaited.get_mut(&answer) else {
            return false;
        };
        waiting.1 -= 1;
        if waiting.1 == 0 {
            self.awaited.remove(&answer);
        }
        true
    }

    /// The next expiry, waking the caller when new state changes its deadline.
    pub(crate) fn expiry(&mut self, cx: &mut Context<'_>) -> Instant {
        self.expiry_waiter = Some(cx.waker().clone());
        let burst = self.recent.front().map(|(at, ..)| *at + self.burst.window);
        let answer = self.pending.front().map(|(at, _)| *at + ANSWER_TIMEOUT);
        burst
            .into_iter()
            .chain(answer)
            .chain(self.probe_expiry)
            .min()
            .unwrap_or(Instant::from_since_start(Duration::MAX))
    }

    /// Releases expired burst and unanswered SYN state, including while quiet.
    pub(crate) fn expire(&mut self, now: Instant) {
        let at_us = self.clock.micros(now);
        let mut expired = Vec::new();
        if self.probe_expiry.is_some_and(|deadline| now >= deadline) {
            self.probes.retain(|key, probe| {
                if now < probe.first + ANSWER_TIMEOUT {
                    return true;
                }
                expired.extend(probe.report(
                    key,
                    at_us,
                    ProbeEnd::Expired,
                    self.capture_generation,
                ));
                false
            });
            self.probe_expiry = self
                .probes
                .values()
                .map(|probe| probe.first + ANSWER_TIMEOUT)
                .min();
        }
        self.write_observations(at_us, expired);
        if self.probes.is_empty() {
            self.probes.shrink_to_fit();
        }
        while let Some(&(at, from, joined)) = self.recent.front() {
            if now < at + self.burst.window {
                break;
            }
            self.recent.pop_front();
            if let Some(source) = self.sources.get_mut(&from) {
                source.syns -= 1;
                source.joins -= usize::from(joined);
                if source.syns == 0 {
                    self.sources.remove(&from);
                }
            }
        }
        while let Some(&(at, answer)) = self.pending.front() {
            let current = self
                .awaited
                .get(&answer)
                .is_some_and(|waiting| waiting.0 == at);
            if current && now < at + ANSWER_TIMEOUT {
                break;
            }
            self.pending.pop_front();
            if current {
                self.awaited.remove(&answer);
            }
        }
        if self.recent.is_empty() {
            self.recent.shrink_to_fit();
            self.sources.shrink_to_fit();
        }
        if self.pending.is_empty() {
            self.pending.shrink_to_fit();
            self.awaited.shrink_to_fit();
        }
    }

    /// Counts a SYN from `src`, with MP_JOIN if `join`, that awaits
    /// `answer`. Returns the time since its previous SYN within the window,
    /// and the bursts it starts.
    fn syn(
        &mut self,
        src: IpAddr,
        join: bool,
        answer: Awaited,
        now: Instant,
    ) -> (Option<u64>, Vec<(BurstKind, usize)>) {
        self.expire(now);
        if self.recent.len() >= STATE_LIMIT || self.pending.len() >= STATE_LIMIT {
            self.write_observations(
                self.clock.micros(now),
                vec![Observation::StateLimit {
                    at_us: self.clock.micros(now),
                    collection: Collection::Syns,
                    limit: STATE_LIMIT,
                }],
            );
            return (None, Vec::new());
        }
        self.recent.push_back((now, src, join));
        self.pending.push_back((now, answer));
        let waiting = self.awaited.entry(answer).or_insert((now, 0));
        waiting.0 = now;
        waiting.1 += 1;
        if let Some(waiter) = self.expiry_waiter.take() {
            waiter.wake();
        }
        let source = self.sources.entry(src).or_insert(Source {
            last: now,
            syns: 0,
            joins: 0,
            flagged_syns: false,
            flagged_joins: false,
        });
        let gap = (source.syns > 0).then(|| {
            now.since_start()
                .saturating_sub(source.last.since_start())
                .as_micros() as u64
        });
        source.last = now;
        source.syns += 1;
        source.joins += usize::from(join);
        let mut bursts = Vec::new();
        if source.syns >= self.burst.syns && !source.flagged_syns {
            source.flagged_syns = true;
            bursts.push((BurstKind::Syns, source.syns));
        }
        if source.joins >= self.burst.syns && !source.flagged_joins {
            source.flagged_joins = true;
            bursts.push((BurstKind::Joins, source.joins));
        }
        (gap, bursts)
    }
}

/// Read only original packet headers; reassembly must not create a second count.
fn port_zero(
    attachment: &Arc<str>,
    packet: &[u8],
    at_us: u64,
    capture_packet: u64,
    capture_queued: bool,
) -> Option<Observation> {
    let header = ip::Header::parse_truncated(packet)?;
    if header.fragment.is_some_and(|fragment| fragment.offset != 0) {
        return None;
    }
    let transport = header.payload(packet);
    let minimum = match header.protocol {
        protocol::TCP => 20,
        protocol::UDP => 8,
        _ => return None,
    };
    if transport.len() < minimum {
        return None;
    }
    let src = SocketAddr::new(header.src, u16::from_be_bytes([transport[0], transport[1]]));
    let dst = SocketAddr::new(header.dst, u16::from_be_bytes([transport[2], transport[3]]));
    if src.port() != 0 && dst.port() != 0 {
        return None;
    }
    let fragmented = header
        .fragment
        .is_some_and(|fragment| !fragment.is_atomic());
    let checksum_valid = (!fragmented && ip::Header::parse(packet).is_some()).then(|| {
        let ip_valid = !header.src.is_ipv4() || ip::checksum(&packet[..header.payload.start]) == 0;
        ip_valid
            && if header.protocol == protocol::UDP {
                let length = usize::from(u16::from_be_bytes([transport[4], transport[5]]));
                (8..=transport.len()).contains(&length)
                    && ip::udp_checksum_ok(header.src, header.dst, &transport[..length])
            } else {
                ip::transport_checksum(header.src, header.dst, protocol::TCP, transport) == 0
            }
    });
    Some(Observation::PortZero {
        at_us,
        attachment: attachment.clone(),
        protocol: header.protocol,
        src,
        dst,
        capture_packet,
        capture_queued,
        fragmented,
        checksum_valid,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn packet(v6: bool, protocol: u8, src: u16, dst: u16) -> Vec<u8> {
        let (from, to): (IpAddr, IpAddr) = if v6 {
            (
                "2001:db8::1".parse().unwrap(),
                "2001:db8::2".parse().unwrap(),
            )
        } else {
            ("192.0.2.1".parse().unwrap(), "192.0.2.2".parse().unwrap())
        };
        let mut transport = vec![0; if protocol == protocol::TCP { 20 } else { 8 }];
        transport[..2].copy_from_slice(&src.to_be_bytes());
        transport[2..4].copy_from_slice(&dst.to_be_bytes());
        let checksum = if protocol == protocol::TCP {
            transport[12] = 5 << 4;
            transport[13] = ACK;
            16
        } else {
            transport[4..6].copy_from_slice(&8u16.to_be_bytes());
            6
        };
        let sum = ip::transport_checksum(from, to, protocol, &transport);
        transport[checksum..checksum + 2].copy_from_slice(&sum.to_be_bytes());
        ip::packet(from, to, protocol, &transport).into_vec()
    }

    #[test]
    fn zero_ports_cover_both_families_and_transports_once() {
        let attachment = Arc::from("internet");
        for v6 in [false, true] {
            for protocol in [protocol::TCP, protocol::UDP] {
                for (src, dst) in [(0, 22), (22, 0), (0, 0)] {
                    let packet = packet(v6, protocol, src, dst);
                    let fact = port_zero(&attachment, &packet, 12, 7, true).unwrap();
                    assert!(matches!(fact, Observation::PortZero {
                        src: from, dst: to, protocol: p, capture_packet: 7,
                        fragmented: false, checksum_valid: Some(true), ..
                    } if from.port() == src && to.port() == dst && p == protocol));
                }
                assert!(
                    port_zero(&attachment, &packet(v6, protocol, 22, 80), 0, 0, true).is_none()
                );
            }
        }
    }

    #[test]
    fn zero_ports_do_not_invent_headers_and_keep_bad_checksums() {
        let attachment = Arc::from("internet");
        let mut packet = packet(false, protocol::TCP, 0, 22);
        packet[36] ^= 1;
        assert!(matches!(
            port_zero(&attachment, &packet, 0, 0, false),
            Some(Observation::PortZero {
                checksum_valid: Some(false),
                capture_queued: false,
                ..
            })
        ));
        for len in 0..packet.len() {
            assert!(port_zero(&attachment, &packet[..len], 0, 0, true).is_none());
        }
        packet[6..8].copy_from_slice(&1u16.to_be_bytes());
        assert!(port_zero(&attachment, &packet, 0, 0, true).is_none());
        packet[6..8].copy_from_slice(&0x2000u16.to_be_bytes());
        assert!(matches!(
            port_zero(&attachment, &packet, 0, 0, true),
            Some(Observation::PortZero {
                fragmented: true,
                checksum_valid: None,
                ..
            })
        ));
        let quote = ip::packet(
            "192.0.2.1".parse().unwrap(),
            "192.0.2.2".parse().unwrap(),
            protocol::ICMP,
            &packet,
        );
        assert!(port_zero(&attachment, &quote[..], 0, 0, true).is_none());
    }

    #[test]
    fn udp_checksums_follow_declared_length() {
        for v6 in [false, true] {
            let mut packet = packet(v6, protocol::UDP, 0, 53);
            packet.extend_from_slice(&[0xaa, 0xbb]);
            let offset = if v6 { 40 } else { 20 };
            if v6 {
                packet[4..6].copy_from_slice(&10u16.to_be_bytes());
            } else {
                packet[2..4].copy_from_slice(&30u16.to_be_bytes());
                ip::set_header_checksum(&mut packet[..20]);
            }
            assert!(matches!(
                port_zero(&Arc::from("internet"), &packet, 0, 0, true),
                Some(Observation::PortZero {
                    checksum_valid: Some(true),
                    ..
                })
            ));
            packet[offset + 4..offset + 6].copy_from_slice(&7u16.to_be_bytes());
            packet[offset + 6..offset + 8].fill(0);
            assert!(matches!(
                port_zero(&Arc::from("internet"), &packet, 0, 0, true),
                Some(Observation::PortZero {
                    checksum_valid: Some(false),
                    ..
                })
            ));
        }
    }

    #[test]
    fn detector_population_stays_bounded_and_expires() {
        let mut observer = observer();
        for port in 0..STATE_LIMIT + 100 {
            observer.syn(
                "192.0.2.1".parse().unwrap(),
                false,
                Awaited {
                    from: "192.0.2.2:80".parse().unwrap(),
                    to: SocketAddr::new("192.0.2.1".parse().unwrap(), port as u16),
                    ack: 1,
                },
                Instant::ZERO,
            );
        }
        assert_eq!(observer.pending.len(), STATE_LIMIT);
        assert_eq!(observer.recent.len(), STATE_LIMIT);
        assert_eq!(observer.awaited.len(), STATE_LIMIT);
        observer.expire(Instant::from_since_start(ANSWER_TIMEOUT));
        assert!(observer.pending.is_empty());
        assert!(observer.recent.is_empty());
        assert!(observer.awaited.is_empty());
        assert!(observer.sources.is_empty());
    }

    fn probe_packet(seq: u32) -> Vec<u8> {
        let mut packet = packet(false, protocol::TCP, 40000, 80);
        packet[24..28].copy_from_slice(&seq.to_be_bytes());
        packet[32] = 6 << 4;
        packet[33] = SYN;
        packet.extend_from_slice(&[30, 4, 0x01, 0x01]);
        packet.splice(20..20, [1, 1, 1, 0]);
        packet[0] = 0x46;
        let len = packet.len() as u16;
        packet[2..4].copy_from_slice(&len.to_be_bytes());
        packet[40..42].fill(0);
        let sum = ip::transport_checksum(
            "192.0.2.1".parse().unwrap(),
            "192.0.2.2".parse().unwrap(),
            protocol::TCP,
            &packet[24..],
        );
        packet[40..42].copy_from_slice(&sum.to_be_bytes());
        ip::set_header_checksum(&mut packet[..24]);
        packet
    }

    #[test]
    fn probe_correlation_keeps_sequence_and_attachment_boundaries() {
        let mut observer = observer();
        let attachment = Arc::from("internet");
        let packet = probe_packet(123);
        observer.observe(
            &attachment,
            Direction::In,
            &packet,
            Instant::ZERO,
            Some(true),
        );
        assert_eq!(observer.probes.len(), 1);
        assert!(observer.probes.values().next().unwrap().capable);
        let later = Instant::from_since_start(Duration::from_millis(10));
        let events = observer.observe(&attachment, Direction::In, &packet, later, Some(true));
        assert!(events.iter().any(|event| matches!(
            event,
            Observation::IpOptionsRetransmit {
                seq: 123,
                gap_us: 10000,
                ..
            }
        )));
        let events = observer.observe(
            &Arc::from("other"),
            Direction::In,
            &packet,
            later,
            Some(true),
        );
        assert!(
            !events
                .iter()
                .any(|event| matches!(event, Observation::IpOptionsRetransmit { .. }))
        );
        let events = observer.observe(
            &attachment,
            Direction::In,
            &probe_packet(456),
            later,
            Some(true),
        );
        assert!(
            !events
                .iter()
                .any(|event| matches!(event, Observation::IpOptionsRetransmit { .. }))
        );
        assert_eq!(observer.probes.len(), 2);
        observer.expire(Instant::from_since_start(
            ANSWER_TIMEOUT + Duration::from_secs(1),
        ));
        assert!(observer.probes.is_empty());
    }

    #[test]
    fn negative_observations_preserve_unknown_or_lost_capture_coverage() {
        let mut observer = observer();
        let attachment = Arc::from("internet");
        observer.observe(
            &attachment,
            Direction::In,
            &probe_packet(123),
            Instant::ZERO,
            None,
        );
        let (key, probe) = observer.probes.iter().next().unwrap();
        assert!(matches!(
            probe.report(key, 0, ProbeEnd::Expired, observer.capture_generation),
            Some(Observation::MptcpNoData {
                capture_queue_complete: None,
                ..
            })
        ));
        observer.observe(
            &attachment,
            Direction::In,
            &probe_packet(456),
            Instant::ZERO,
            Some(true),
        );
        observer.capture_generation += 1;
        let (key, probe) = observer.probes.iter().next().unwrap();
        assert!(matches!(
            probe.report(key, 0, ProbeEnd::Expired, observer.capture_generation),
            Some(Observation::MptcpNoData {
                capture_queue_complete: Some(false),
                ..
            })
        ));
    }

    fn observer() -> Observer {
        Observer::new(
            &ScopeSource::default(),
            EventSink::detached(),
            Clock::at_unix_secs(0),
            Burst::default(),
            Arc::new(Tokens::default()),
        )
    }

    #[test]
    fn segment_payloads_are_kept_only_with_restricted_evidence() {
        let mut syn = probe_packet(7);
        syn.extend_from_slice(b"early data");
        let length = syn.len() as u16;
        syn[2..4].copy_from_slice(&length.to_be_bytes());
        ip::set_header_checksum(&mut syn[..24]);
        syn[40..42].fill(0);
        let sum = ip::transport_checksum(
            "192.0.2.1".parse().unwrap(),
            "192.0.2.2".parse().unwrap(),
            protocol::TCP,
            &syn[24..],
        );
        syn[40..42].copy_from_slice(&sum.to_be_bytes());
        for restricted in [false, true] {
            let mut observer = observer();
            observer.restricted_evidence(restricted);
            let observations = observer.observe(
                &Arc::from("internet"),
                Direction::In,
                &syn,
                Instant::ZERO,
                Some(true),
            );
            let Some(Observation::Syn { payload, .. }) = observations.first() else {
                panic!("a SYN observation, not {observations:?}");
            };
            let line = serde_json::to_value(&observations[0]).unwrap();
            if restricted {
                assert_eq!(payload, &Some(Payload::Kept(Hex(b"early data".to_vec()))));
                assert_eq!(line["payload"], "6561726c792064617461");
                assert!(line.get("payload_bytes").is_none());
            } else {
                assert_eq!(payload, &Some(Payload::Counted(10)));
                assert_eq!(line["payload_bytes"], 10);
                assert!(line.get("payload").is_none());
            }
        }
    }

    /// The SYN record keeps the IPv4 TTL or the IPv6 hop limit the packet
    /// arrived with.
    #[test]
    fn a_syn_keeps_the_ttl_it_arrived_with() {
        for (v6, ttl) in [(false, 47), (true, 113)] {
            let (from, to): (IpAddr, IpAddr) = if v6 {
                (
                    "2001:db8::1".parse().unwrap(),
                    "2001:db8::2".parse().unwrap(),
                )
            } else {
                ("192.0.2.1".parse().unwrap(), "192.0.2.2".parse().unwrap())
            };
            let mut segment = vec![0; 20];
            segment[..2].copy_from_slice(&40000u16.to_be_bytes());
            segment[2..4].copy_from_slice(&80u16.to_be_bytes());
            segment[4..8].copy_from_slice(&7u32.to_be_bytes());
            segment[12] = 5 << 4;
            segment[13] = SYN;
            segment[14..16].copy_from_slice(&64240u16.to_be_bytes());
            let sum = ip::transport_checksum(from, to, protocol::TCP, &segment);
            segment[16..18].copy_from_slice(&sum.to_be_bytes());
            let fields = ip::Fields {
                ttl,
                ..ip::Fields::default()
            };
            let packet = ip::packet_with(from, to, protocol::TCP, fields, &segment).into_vec();
            let observations = observer().observe(
                &Arc::from("internet"),
                Direction::In,
                &packet,
                Instant::ZERO,
                Some(true),
            );
            assert!(
                matches!(observations.first(), Some(Observation::Syn { ttl: seen, .. }) if *seen == Some(ttl)),
                "{observations:?}"
            );
        }
    }

    #[test]
    fn text_forms_read_back() {
        for flags in [0, SYN, SYN | ACK, 0xff] {
            let text = serde_json::to_value(Flags(flags)).unwrap();
            assert_eq!(serde_json::from_value::<Flags>(text).unwrap(), Flags(flags));
        }
        assert_eq!(serde_json::to_value(Flags(SYN | ACK)).unwrap(), "SYN|ACK");
        let key = serde_json::to_value(Key(0x0102_0304_0506_0708)).unwrap();
        assert_eq!(key, "0102030405060708");
        assert_eq!(
            serde_json::from_value::<Key>(key).unwrap().0,
            0x0102_0304_0506_0708
        );
        let token = serde_json::to_value(Token(0xab)).unwrap();
        assert_eq!(token, "000000ab");
        assert_eq!(serde_json::from_value::<Token>(token).unwrap().0, 0xab);
        let hex = serde_json::to_value(Hex(vec![0, 0xff, 0x10])).unwrap();
        assert_eq!(hex, "00ff10");
        assert_eq!(
            serde_json::from_value::<Hex>(hex).unwrap().0,
            [0, 0xff, 0x10]
        );
        for bad in ["0", "zz", "+f", "a\u{e9}0", "SYN|BOGUS"] {
            assert!(serde_json::from_value::<Hex>(bad.into()).is_err());
            assert!(serde_json::from_value::<Flags>(bad.into()).is_err());
        }
        assert!(serde_json::from_value::<Token>("abc".into()).is_err());
    }
}
