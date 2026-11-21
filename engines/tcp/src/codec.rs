//! The TCP codec as a machine stacked under a connection
//! (`Connection`): it gives the connection decoded segments and takes the
//! connection's segments to encode, so the stack below it sees octets.
//! Both of its sides are the datagrams interface's records: below, with
//! the segment's octets (`IpUp`, `IpRequest` here); above, with the
//! segment decoded (`crate::IpUp`, `crate::IpRequest`).
//!
//! From below it takes what IP hands one connection. A segment's octets,
//! with IP's addresses and facts in the shared `Incoming` and `Arrival`
//! records, that decode (`fictionet_proto_tcp::segment::decode`, over the
//! pseudo-header of the addresses) go up as the connection's `Arrival`,
//! the payload read in place in the octets IP gave and the MPTCP options
//! read from the option area. A segment with an illegal option length goes
//! up as `Upward::None`, which the connection takes as an arrival that
//! carries nothing for it (RFC 9293 section 3.1, MUST-7); one with any
//! other decoding error is dropped, as rfc/tcp's `Received` allows.
//! Everything else goes up as it is. From above, a SEND's segment goes down
//! encoded (`segment::encode_with`, its MPTCP options after its own) into
//! one packet of the network's pool, header then text; a segment with no
//! encoding (options over forty octets, or too long for the IP layer), or
//! with no packet for it, is taken and dropped, as a segment lost on the
//! way. Anything else goes down as it is, but a datagram handed back for a
//! Port Unreachable, which TCP never asks for.
//!
//! It holds at most one item each way and has no timers.

use fictionet_core::Address;
use fictionet_core::pool::Packets;
use fictionet_core::{Convert, Down, Holds, Room, SM, Source, Stack, Time, Up, Wake};
use fictionet_interface_datagrams as datagrams;
use fictionet_proto_tcp::segment::{
    self, DecodeError, Decoded, Network, Outgoing as Wire, Permitted, Summary,
};

use crate::types::{
    MAX_SACK, Mptcp, Options, Payload, Route, SackBlock, Segment, Timestamps, piece_of,
};
use crate::{Memory, TransportError, Upward};

/// A segment's octets with what IP knows of them (`StackBoundary.Arrival`).
pub type Arrival<M> = datagrams::Arrival<<M as Memory>::Packet, Route>;

/// An addressed segment's octets (`StackBoundary.Incoming`).
pub type Incoming<M> = datagrams::Incoming<Address, Arrival<M>, datagrams::Options4>;

/// What IP hands the codec (the datagrams interface's `Up`), segments as
/// octets.
pub type IpUp<M> = datagrams::Up<Incoming<M>, TransportError<M>>;

/// A SEND of a segment's octets (`StackBoundary.IpSend`).
pub type IpSend<M> = datagrams::IpSend<<M as Memory>::Packet, datagrams::Options4>;

/// What the codec asks of IP (the datagrams interface's `Request`),
/// segments as octets.
pub type IpRequest<M> = datagrams::Request<Incoming<M>, <M as Memory>::Packet>;

/// The codec for one connection, on the connection's memory: segments
/// go down in packets of its pool.
pub struct Codec<M: Memory> {
    packets: M::Packets,
    up: Option<Up<crate::IpUp<M>>>,
    down: Option<Down<IpRequest<M>>>,
}

impl<M: Memory> Codec<M> {
    /// A codec that writes segments into packets of `packets`.
    #[must_use]
    pub const fn new(packets: M::Packets) -> Self {
        Self {
            packets,
            up: None,
            down: None,
        }
    }
}

/// A connection with the codec under it: the stack takes and gives
/// octets below and the connection's commands and events above.
pub type Connection<M, T> = Stack<
    Codec<M>,
    T,
    Convert<crate::IpUp<M>, crate::IpUp<M>, crate::IpRequest<M>, crate::IpRequest<M>>,
>;

/// The pseudo-header's network of a segment from `source` to
/// `destination`, or `None` when the two are of different families.
const fn network_of(source: &Address, destination: &Address) -> Option<Network> {
    match (source, destination) {
        (Address::V4(s), Address::V4(d)) => Some(Network::V4 {
            source: *s,
            destination: *d,
        }),
        (Address::V6(s), Address::V6(d)) => Some(Network::V6 {
            source: *s,
            destination: *d,
        }),
        _ => None,
    }
}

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
/// after the header, read in place. Its MPTCP options are left empty: a
/// reader that wants them reads them from the option area (`mptcp_of`).
pub fn segment_of<B: AsRef<[u8]>>(bytes: B, decoded: &Decoded) -> Segment<B> {
    let header_len = 4 * (decoded.fields.data_offset as usize);
    let length = bytes.as_ref().len();
    let payload = if header_len < length {
        Payload::one(piece_of(bytes, header_len, length))
    } else {
        Payload::empty()
    };
    Segment {
        source_port: decoded.fields.source_port,
        destination_port: decoded.fields.destination_port,
        seq: decoded.fields.sequence,
        ack: decoded.fields.acknowledgment,
        flags: decoded.fields.flags,
        window: decoded.fields.window,
        urgent: decoded.fields.urgent,
        options: options_of(&decoded.options),
        mptcp: Mptcp::empty(),
        payload,
    }
}

/// The MPTCP options of the decoded octets `bytes`: the option area, after
/// the fixed header and up to the data offset (RFC 9293 section 3.1).
pub fn mptcp_of(bytes: &[u8], decoded: &Decoded) -> Mptcp {
    let header_len = 4 * (decoded.fields.data_offset as usize);
    if (header_len < 20) | (header_len > bytes.len()) {
        return Mptcp::empty();
    }
    Mptcp::of_area(&bytes[20..header_len])
}

/// What a segment's octets from IP go up as, or `None` when they are
/// dropped.
fn arrived<M: Memory>(
    incoming: Incoming<M>,
) -> Option<Upward<crate::Incoming<M>, TransportError<M>>> {
    let Some(network) = network_of(&incoming.source, &incoming.destination) else {
        return None;
    };
    let arrival = incoming.arrival;
    match segment::decode(&network, arrival.segment.as_ref()) {
        Ok(decoded) => {
            let mptcp = mptcp_of(arrival.segment.as_ref(), &decoded);
            let mut read = segment_of(arrival.segment, &decoded);
            read.mptcp = mptcp;
            Some(Upward::Transport {
                protocol: crate::PROTOCOL,
                d: datagrams::Incoming {
                    source: incoming.source,
                    destination: incoming.destination,
                    arrival: datagrams::Arrival {
                        segment: read,
                        broadcast_destination: arrival.broadcast_destination,
                        source_valid: arrival.source_valid,
                        more: arrival.more,
                        ce: arrival.ce,
                        return_route: arrival.return_route,
                    },
                    options: incoming.options,
                },
            })
        }
        Err(DecodeError::IllegalOptionLength(_)) => Some(Upward::None),
        Err(_) => None,
    }
}

/// What IP hands up, as the connection takes it, or `None` when it is
/// dropped (`arrived`).
fn decoded<M: Memory>(item: IpUp<M>) -> Option<crate::IpUp<M>> {
    match item {
        datagrams::Up::Upward(upward) => match upward {
            Upward::Transport { d, .. } => match arrived::<M>(d) {
                Some(up) => Some(datagrams::Up::Upward(up)),
                None => None,
            },
            Upward::Error { protocol, e } => {
                Some(datagrams::Up::Upward(Upward::Error { protocol, e }))
            }
            Upward::None => Some(datagrams::Up::Upward(Upward::None)),
        },
        datagrams::Up::Done { protocol, result } => Some(datagrams::Up::Done { protocol, result }),
        datagrams::Up::Answer { protocol, reply } => {
            Some(datagrams::Up::Answer { protocol, reply })
        }
        datagrams::Up::PathMtu { protocol, notice } => {
            Some(datagrams::Up::PathMtu { protocol, notice })
        }
        datagrams::Up::ProbeDue { protocol, notice } => {
            Some(datagrams::Up::ProbeDue { protocol, notice })
        }
        datagrams::Up::RefusedSetting { protocol, value } => {
            Some(datagrams::Up::RefusedSetting { protocol, value })
        }
    }
}

/// The octets of a SEND's segment, in a packet of `packets`: the header
/// and option area (its checksum over the pseudo-header of the SEND's
/// addresses), then the text. `None` when the segment has no encoding or
/// the pool no packet for it.
fn encoded<M: Memory>(packets: &mut M::Packets, datagram: crate::IpSend<M>) -> Option<IpSend<M>> {
    let Some(network) = network_of(&datagram.source, &datagram.destination) else {
        return None;
    };
    let s = datagram.payload.segment;
    let wire = Wire {
        source_port: s.source_port,
        destination_port: s.destination_port,
        sequence: s.seq,
        acknowledgment: s.ack,
        flags: s.flags,
        window: s.window,
        urgent: s.urgent,
        options: summary_of(&s.options),
    };
    let text = s.payload.bytes();
    let Some(header) = segment::encode_with(&network, &wire, s.mptcp.octets(), text) else {
        return None;
    };
    let header_len = header.len as usize;
    let Some(mut packet) = packets.take(header_len + text.len()) else {
        return None;
    };
    let octets = packet.as_mut();
    if octets.len() < header_len + text.len() {
        return None;
    }
    octets[..header_len].copy_from_slice(&header.bytes[..header_len]);
    octets[header_len..header_len + text.len()].copy_from_slice(text);
    Some(datagrams::IpSend {
        source: datagram.source,
        destination: datagram.destination,
        protocol: datagram.protocol,
        tos: datagram.tos,
        hop_limit: datagram.hop_limit,
        dont_fragment: datagram.dont_fragment,
        options: datagram.options,
        payload: packet,
        receiver_limit: datagram.receiver_limit,
        initializing: datagram.initializing,
    })
}

/// What the connection asks of IP, as it goes down, or `None` when it is
/// dropped (`encoded`).
fn lowered<M: Memory>(packets: &mut M::Packets, item: crate::IpRequest<M>) -> Option<IpRequest<M>> {
    match item {
        datagrams::Request::Send(datagram) => match encoded::<M>(packets, datagram) {
            Some(out) => Some(datagrams::Request::Send(out)),
            None => None,
        },
        datagrams::Request::Probe {
            send: datagram,
            mtu,
        } => match encoded::<M>(packets, datagram) {
            Some(out) => Some(datagrams::Request::Probe { send: out, mtu }),
            None => None,
        },
        datagrams::Request::ProbeSucceeded {
            source,
            destination,
            tos,
            mtu,
        } => Some(datagrams::Request::ProbeSucceeded {
            source,
            destination,
            tos,
            mtu,
        }),
        datagrams::Request::PortUnreachable(_) => None,
        datagrams::Request::Query(query) => Some(datagrams::Request::Query(query)),
        datagrams::Request::SetTtl(ttl) => Some(datagrams::Request::SetTtl(ttl)),
        datagrams::Request::SetHopLimit(limit) => Some(datagrams::Request::SetHopLimit(limit)),
        datagrams::Request::Redirect {
            sender,
            destination,
            tos,
            gateway,
        } => Some(datagrams::Request::Redirect {
            sender,
            destination,
            tos,
            gateway,
        }),
        datagrams::Request::Install {
            address,
            anycast,
            preferred_lifetime,
            valid_lifetime,
        } => Some(datagrams::Request::Install {
            address,
            anycast,
            preferred_lifetime,
            valid_lifetime,
        }),
        datagrams::Request::Withdraw(address) => Some(datagrams::Request::Withdraw(address)),
    }
}

/// From below: one item, when the upward place is empty.
impl<M: Memory> SM<Up<IpUp<M>>> for Codec<M> {
    fn step<S: Source<Up<IpUp<M>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        if self.up.is_some() {
            return None;
        }
        let Some(Up(item)) = inputs.next() else {
            return None;
        };
        if let Some(up) = decoded::<M>(item) {
            self.up = Some(Up(up));
        }
        Some(now)
    }
}

/// From above: one item, when the downward place is empty.
impl<M: Memory> SM<Down<crate::IpRequest<M>>> for Codec<M> {
    fn step<S: Source<Down<crate::IpRequest<M>>>>(
        &mut self,
        now: Time,
        inputs: &mut S,
    ) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        let Some(Down(item)) = inputs.next() else {
            return None;
        };
        if let Some(down) = lowered::<M>(&mut self.packets, item) {
            self.down = Some(Down(down));
        }
        Some(now)
    }
}

impl<M: Memory> Source<Up<crate::IpUp<M>>> for Codec<M> {
    fn next(&mut self) -> Option<Up<crate::IpUp<M>>> {
        self.up.take()
    }

    fn front(&self) -> Option<&Up<crate::IpUp<M>>> {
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

impl<M: Memory> Source<Down<IpRequest<M>>> for Codec<M> {
    fn next(&mut self) -> Option<Down<IpRequest<M>>> {
        self.down.take()
    }

    fn front(&self) -> Option<&Down<IpRequest<M>>> {
        match &self.down {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.down = None;
    }
}

impl<M: Memory> Room<Up<IpUp<M>>> for Codec<M> {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl<M: Memory> Room<Down<crate::IpRequest<M>>> for Codec<M> {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl<M: Memory> Holds<Up<crate::IpUp<M>>> for Codec<M> {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl<M: Memory> Holds<Down<IpRequest<M>>> for Codec<M> {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

/// It has no timers.
impl<M: Memory> Wake for Codec<M> {
    fn wake(&self) -> Option<Time> {
        None
    }
}
