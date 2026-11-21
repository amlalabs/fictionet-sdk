//! The TCP codec as a machine stacked under a connection
//! (`Connection`): it gives the connection decoded segments and takes the
//! connection's segments to encode, so the stack below it sees octets.
//!
//! From below it takes what IP hands one connection: a segment's octets
//! with IP's facts about them, in the shared `Arrival` record of the
//! datagrams interface; an ICMP error, in the shared `TransportError`
//! record; or a path report. A segment that decodes
//! (`fictionet_proto_tcp::segment::decode`) goes up as the connection's
//! `Arrival`, its payload read in place in the octets IP gave. A segment
//! with an illegal option length goes up as `Below::IllegalOptions`, for
//! the connection to reset (RFC 9293 section 3.1, MUST-7); one with any
//! other decoding error is dropped, as rfc/tcp's `Received` allows. From
//! above it takes what the connection asks of IP: a segment goes down as
//! its encoded header (`segment::encode`) with the payload where it is;
//! anything else goes down as it is. A segment with no encoding (options
//! over forty octets, or too long for the IP layer) is taken and dropped.
//!
//! It holds at most one item each way and has no timers.

use fictionet_core::{Convert, Down, Holds, Room, SM, Source, Stack, Time, Up, Wake};
use fictionet_interface_datagrams as datagrams;
use fictionet_proto_tcp::segment::{
    self, DecodeError, Decoded, Header, Network, Outgoing as Wire, Permitted, Summary,
};

use crate::types::{
    Arrival, Below, IcmpError, IpOutput, MAX_SACK, Options, Outgoing, Payload, Route, SackBlock,
    Segment, Timestamps, piece_of,
};

/// What IP hands one connection.
pub enum FromIp<B> {
    /// A segment's octets and what IP knows of them.
    Segment(datagrams::Arrival<B, Route>),
    /// An ICMP error about a segment of this connection (RFC 9293 section
    /// 3.9.2.2), with TCP's reading of it as its message.
    Icmp(datagrams::TransportError<B, IcmpError>),
    /// A smaller path MTU (RFC 9293 section 3.7.2).
    PathMtu(u32),
    /// A path probe of this size is allowed (RFC 9293 section 3.7.2).
    ProbePath(u32),
}

/// What the codec gives IP.
pub enum ToIp<B> {
    /// A segment: its header and option area, then its payload, with the
    /// IP settings the connection asked for.
    Segment {
        /// The header and option area, checksum included.
        header: Header,
        /// The payload, where the connection left it.
        payload: Payload<B>,
        /// The Diffserv field.
        diffserv: u8,
        /// The time to live.
        ttl: u8,
        /// The source route.
        source_route: Option<Route>,
        /// The ECN codepoint.
        ecn: u8,
        /// The largest datagram the path allows.
        path_mtu_limit: u32,
    },
    /// Negative advice (RFC 9293 section 3.8.3).
    NegativeAdvice,
    /// Discover the path MTU (RFC 9293 section 3.7.2).
    DiscoverPath,
    /// A probe of this size was acknowledged (RFC 9293 section 3.7.2).
    PathAck(u32),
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
    up: Option<Up<Below<B>>>,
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
    Stack<Codec<B>, T, Convert<Below<B>, Below<B>, IpOutput<B>, IpOutput<B>>>;

/// The connection's reading of an option summary.
const fn options_of(summary: &Summary) -> Options {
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
const fn summary_of(options: &Options) -> Summary {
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
fn segment_of<B: AsRef<[u8]>>(bytes: B, decoded: &Decoded) -> Segment<B> {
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
) -> Option<Below<B>> {
    match segment::decode(network, arrival.segment.as_ref()) {
        Ok(decoded) => Some(Below::Segment(Arrival {
            segment: segment_of(arrival.segment, &decoded),
            broadcast_destination: arrival.broadcast_destination,
            source_valid: arrival.source_valid,
            more: arrival.more,
            ce: arrival.ce,
            return_route: arrival.return_route,
        })),
        Err(DecodeError::IllegalOptionLength(_)) => Some(Below::IllegalOptions),
        Err(_) => None,
    }
}

/// What a segment to send goes down as, or `None` when it has no encoding.
fn sent<B: AsRef<[u8]>>(pair: &Pair, outgoing: Outgoing<B>) -> Option<ToIp<B>> {
    let wire = Wire {
        source_port: pair.local_port,
        destination_port: pair.remote_port,
        sequence: outgoing.segment.seq,
        acknowledgment: outgoing.segment.ack,
        flags: outgoing.segment.flags,
        window: outgoing.segment.window,
        urgent: outgoing.segment.urgent,
        options: summary_of(&outgoing.segment.options),
    };
    match segment::encode(&pair.network, &wire, outgoing.segment.payload.bytes()) {
        Some(header) => Some(ToIp::Segment {
            header,
            payload: outgoing.segment.payload,
            diffserv: outgoing.diffserv,
            ttl: outgoing.ttl,
            source_route: outgoing.source_route,
            ecn: outgoing.ecn,
            path_mtu_limit: outgoing.path_mtu_limit,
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
            FromIp::Segment(arrival) => arrived(&self.pair.network, arrival),
            FromIp::Icmp(error) => Some(Below::Icmp(error.message)),
            FromIp::PathMtu(mtu) => Some(Below::PathMtu(mtu)),
            FromIp::ProbePath(size) => Some(Below::ProbePath(size)),
        };
        if let Some(below) = up {
            self.up = Some(Up(below));
        }
        Some(now)
    }
}

/// From above: one item, when the downward place is empty.
impl<B: AsRef<[u8]>> SM<Down<IpOutput<B>>> for Codec<B> {
    fn step<S: Source<Down<IpOutput<B>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        let Some(Down(item)) = inputs.next() else {
            return None;
        };
        let down = match item {
            IpOutput::Send(outgoing) => sent(&self.pair, outgoing),
            IpOutput::NegativeAdvice => Some(ToIp::NegativeAdvice),
            IpOutput::DiscoverPath => Some(ToIp::DiscoverPath),
            IpOutput::PathAck(size) => Some(ToIp::PathAck(size)),
        };
        if let Some(item) = down {
            self.down = Some(Down(item));
        }
        Some(now)
    }
}

impl<B> Source<Up<Below<B>>> for Codec<B> {
    fn next(&mut self) -> Option<Up<Below<B>>> {
        self.up.take()
    }

    fn front(&self) -> Option<&Up<Below<B>>> {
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

impl<B> Room<Down<IpOutput<B>>> for Codec<B> {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl<B> Holds<Up<Below<B>>> for Codec<B> {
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
