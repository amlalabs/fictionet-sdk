//! The TCP codec as a machine stacked under a connection
//! (`Connection`): it gives the connection decoded segments and takes the
//! connection's segments to encode, so the stack below it sees octets.
//!
//! From below it takes what IP hands one connection: a segment's octets
//! with IP's facts about them, in the shared `Arrival` record of the
//! datagrams interface; an ICMP error, in the shared `TransportError`
//! record; or a path or source fact. A segment that decodes
//! (`fictionet_proto_tcp::segment::decode`) goes up as the connection's
//! `Arrival`, its payload read in place in the octets IP gave. A segment
//! with an illegal option length goes up as `types::FromIp::IllegalOptions`, for
//! the connection to reset (RFC 9293 section 3.1, MUST-7); one with any
//! other decoding error is dropped, as rfc/tcp's `Received` allows. From
//! above it takes what the connection asks of IP: a segment goes down as
//! its encoded header (`segment::encode`) with the payload where it is;
//! anything else goes down as it is. A segment with no encoding (options
//! over forty octets, or too long for the IP layer) is taken and dropped.
//!
//! It holds at most one item each way and has no timers.

use fictionet_core::net::Address;
use fictionet_core::{Convert, Down, Holds, Room, SM, Source, Stack, Time, Up, Wake};
use fictionet_interface_datagrams as datagrams;
use fictionet_proto_tcp::segment::{
    self, DecodeError, Decoded, Header, Network, Outgoing as Wire, Permitted, Summary,
};

use crate::types::{
    self, Arrival, IcmpError, MAX_MTUS, MAX_SACK, Options, Payload, RecvMore, Route, SackBlock,
    Segment, SendMore, Timestamps, piece_of,
};

/// What IP hands one connection, `rfc/tcp`'s `FromIp` (`RfcFormTcp`): a
/// segment's octets with IP's facts and `RecvMore`, an ICMP error, or one
/// of the path and source facts. The connection's `types::FromIp` is the
/// same with the segment decoded.
pub enum FromIp<B> {
    /// A segment's octets and what IP knows of them (`SegmentIn`).
    Segment {
        /// The octets and IP's verdicts about them.
        arrival: datagrams::Arrival<B, Route>,
        /// The local address and IP options.
        more: RecvMore<B>,
    },
    /// An ICMP error about a segment of this connection (RFC 9293 section
    /// 3.9.2.2), with TCP's reading of it as its message.
    Icmp(datagrams::TransportError<B, IcmpError>),
    /// A smaller path MTU, as the largest TCP size (RFC 9293 section 3.7.2).
    PathMtuReduced(u32),
    /// A larger path MTU confirmed (RFC 8201 section 4).
    PathMtuConfirmed(u32),
    /// A path probe of this size may carry the segment at `seq`
    /// (RFC 4821).
    PathProbeRequested {
        /// The probe's first sequence number.
        seq: u32,
        /// The largest TCP size of the probe.
        limit: u32,
    },
    /// The effective MTUs the interface uses (RFC 9293 section 3.7.3).
    InterfaceMtus {
        /// The MTUs, the first `len` of them.
        mtus: [u32; MAX_MTUS],
        /// How many.
        len: u8,
    },
    /// IP selected the local address (MUST-44).
    SourceSelected(Address),
    /// The host lost knowledge of the sequence numbers it used (RFC 9293
    /// section 3.4.3).
    MemoryLost,
}

/// What the codec gives IP, `rfc/tcp`'s `ToIp`.
pub enum ToIp<B> {
    /// A segment: its header and option area, then its payload, with the
    /// IP fields of `SendMore`.
    Segment {
        /// The header and option area, checksum included.
        header: Header,
        /// The payload, where the connection left it.
        payload: Payload<B>,
        /// ECN-Capable Transport (RFC 3168 section 6.1.1).
        ect: bool,
        /// Don't Fragment.
        dont_fragment: bool,
        /// The IP fields and receive-buffer values.
        more: SendMore,
    },
    /// Negative advice (RFC 9293 section 3.8.3).
    NegativeAdvice,
}

/// The connection's network and ports: what every checksum and a sent
/// segment's ports need.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pair {
    /// The network, with the addresses of the pseudo-header.
    pub network: Network,
    /// This side's port.
    pub local_port: u16,
    /// The peer's port.
    pub remote_port: u16,
}

/// The codec for one connection. `B` is the buffer type of the octets.
pub struct Codec<B> {
    pair: Pair,
    up: Option<Up<types::FromIp<B>>>,
    down: Option<Down<ToIp<B>>>,
}

impl<B> Codec<B> {
    /// A codec for the connection between `pair`'s addresses and ports.
    #[must_use]
    pub const fn new(pair: Pair) -> Self {
        Self {
            pair,
            up: None,
            down: None,
        }
    }

    /// The connection's network and ports.
    #[must_use]
    pub const fn pair(&self) -> &Pair {
        &self.pair
    }
}

/// A connection with the codec under it: the stack takes and gives
/// octets below and the connection's commands and notices above.
pub type Connection<B, T> =
    Stack<Codec<B>, T, Convert<types::FromIp<B>, types::FromIp<B>, types::ToIp<B>, types::ToIp<B>>>;

/// The connection's reading of an option summary.
#[must_use]
pub const fn options_of(summary: &Summary) -> Options {
    let mut sack = [SackBlock { left: 0, right: 0 }; MAX_SACK];
    let mut index = 0;
    while index < MAX_SACK {
        sack[index] = SackBlock {
            left: summary.sack[index].left,
            right: summary.sack[index].right,
        };
        index += 1;
    }
    Options {
        mss: summary.mss,
        window_scale: summary.window_scale,
        timestamps: match summary.timestamps {
            Some(stamps) => Some(Timestamps {
                value: stamps.value,
                echo: stamps.echo,
            }),
            None => None,
        },
        sack_permitted: matches!(summary.sack_permitted, Permitted::Yes),
        sack,
        sack_len: summary.sack_len,
    }
}

/// The option summary of the connection's options.
#[must_use]
pub const fn summary_of(options: &Options) -> Summary {
    let mut sack = [segment::SackBlock { left: 0, right: 0 }; segment::SACK_MAX];
    let mut index = 0;
    while index < segment::SACK_MAX {
        sack[index] = segment::SackBlock {
            left: options.sack[index].left,
            right: options.sack[index].right,
        };
        index += 1;
    }
    Summary {
        mss: options.mss,
        window_scale: options.window_scale,
        timestamps: match options.timestamps {
            Some(stamps) => Some(segment::Timestamps {
                value: stamps.value,
                echo: stamps.echo,
            }),
            None => None,
        },
        sack_permitted: if options.sack_permitted {
            Permitted::Yes
        } else {
            Permitted::No
        },
        sack,
        sack_len: options.sack_len,
    }
}

/// The connection's segment of decoded octets: its payload is the octets
/// after the header, read in place.
pub fn segment_of<B: AsRef<[u8]>>(bytes: B, decoded: &Decoded) -> Segment<B> {
    let header_len = 4 * (decoded.fields.data_offset as usize);
    let length = bytes.as_ref().len();
    let payload = if header_len < length {
        Payload::one(piece_of(bytes, header_len, length))
    } else {
        Payload::empty()
    };
    Segment {
        seq: decoded.fields.sequence,
        ack: decoded.fields.acknowledgment,
        flags: decoded.fields.flags,
        window: decoded.fields.window,
        urgent: decoded.fields.urgent,
        options: options_of(&decoded.options),
        payload,
    }
}

/// What a segment from IP goes up as, or `None` when it is dropped.
fn arrived<B: AsRef<[u8]>>(
    network: &Network,
    arrival: datagrams::Arrival<B, Route>,
    more: RecvMore<B>,
) -> Option<types::FromIp<B>> {
    match segment::decode(network, arrival.segment.as_ref()) {
        Ok(decoded) => Some(types::FromIp::Segment {
            arrival: Arrival {
                segment: segment_of(arrival.segment, &decoded),
                broadcast_destination: arrival.broadcast_destination,
                source_valid: arrival.source_valid,
                more: arrival.more,
                ce: arrival.ce,
                return_route: arrival.return_route,
            },
            more,
        }),
        Err(DecodeError::IllegalOptionLength(_)) => Some(types::FromIp::IllegalOptions),
        Err(_) => None,
    }
}

/// What a segment to send goes down as, or `None` when it has no encoding.
fn sent<B: AsRef<[u8]>>(
    pair: &Pair,
    segment: Segment<B>,
    ect: bool,
    dont_fragment: bool,
    more: SendMore,
) -> Option<ToIp<B>> {
    let wire = Wire {
        source_port: pair.local_port,
        destination_port: pair.remote_port,
        sequence: segment.seq,
        acknowledgment: segment.ack,
        flags: segment.flags,
        window: segment.window,
        urgent: segment.urgent,
        options: summary_of(&segment.options),
    };
    match segment::encode(&pair.network, &wire, segment.payload.bytes()) {
        Some(header) => Some(ToIp::Segment {
            header,
            payload: segment.payload,
            ect,
            dont_fragment,
            more,
        }),
        None => None,
    }
}

/// From below: one item, when the upward place is empty.
impl<B: AsRef<[u8]>> SM<Up<FromIp<B>>> for Codec<B> {
    fn step<S: Source<Up<FromIp<B>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        if self.up.is_some() {
            return None;
        }
        let Some(Up(item)) = inputs.next() else {
            return None;
        };
        let up = match item {
            FromIp::Segment { arrival, more } => arrived(&self.pair.network, arrival, more),
            FromIp::Icmp(error) => Some(types::FromIp::Icmp(error.message)),
            FromIp::PathMtuReduced(limit) => Some(types::FromIp::PathMtuReduced(limit)),
            FromIp::PathMtuConfirmed(limit) => Some(types::FromIp::PathMtuConfirmed(limit)),
            FromIp::PathProbeRequested { seq, limit } => {
                Some(types::FromIp::PathProbeRequested { seq, limit })
            }
            FromIp::InterfaceMtus { mtus, len } => Some(types::FromIp::InterfaceMtus { mtus, len }),
            FromIp::SourceSelected(address) => Some(types::FromIp::SourceSelected(address)),
            FromIp::MemoryLost => Some(types::FromIp::MemoryLost),
        };
        if let Some(below) = up {
            self.up = Some(Up(below));
        }
        Some(now)
    }
}

/// From above: one item, when the downward place is empty.
impl<B: AsRef<[u8]>> SM<Down<types::ToIp<B>>> for Codec<B> {
    fn step<S: Source<Down<types::ToIp<B>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        let Some(Down(item)) = inputs.next() else {
            return None;
        };
        let down = match item {
            types::ToIp::Segment {
                segment,
                ect,
                dont_fragment,
                more,
            } => sent(&self.pair, segment, ect, dont_fragment, more),
            types::ToIp::NegativeAdvice => Some(ToIp::NegativeAdvice),
        };
        if let Some(item) = down {
            self.down = Some(Down(item));
        }
        Some(now)
    }
}

impl<B> Source<Up<types::FromIp<B>>> for Codec<B> {
    fn next(&mut self) -> Option<Up<types::FromIp<B>>> {
        self.up.take()
    }

    fn front(&self) -> Option<&Up<types::FromIp<B>>> {
        // `Option::as_ref` is an axiom in Aeneas's library.
        match &self.up {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.up = None;
    }
}

impl<B> Source<Down<ToIp<B>>> for Codec<B> {
    fn next(&mut self) -> Option<Down<ToIp<B>>> {
        self.down.take()
    }

    fn front(&self) -> Option<&Down<ToIp<B>>> {
        match &self.down {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.down = None;
    }
}

impl<B> Room<Up<FromIp<B>>> for Codec<B> {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl<B> Room<Down<types::ToIp<B>>> for Codec<B> {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl<B> Holds<Up<types::FromIp<B>>> for Codec<B> {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl<B> Holds<Down<ToIp<B>>> for Codec<B> {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

/// It has no timers.
impl<B> Wake for Codec<B> {
    fn wake(&self) -> Option<Time> {
        None
    }
}
