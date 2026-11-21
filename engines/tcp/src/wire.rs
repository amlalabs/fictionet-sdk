//! A segment's octets (RFC 9293 section 3.1), read and written in place
//! with the TCP codec (`fictionet_proto_tcp::segment`).
//!
//! From IP: the octets of an arriving segment, in the packet IP's
//! `Datagram` names with IP's facts, are decoded where they lie, over the
//! pseudo-header of the addresses its IP header holds (`reading`). The
//! connection reads the segment's header from the decoding and its text as
//! the range of the octets after the header (`segment_of`); nothing is
//! copied. A segment with an illegal option length goes on as
//! `Upward::None`, which the connection takes as an arrival that carries
//! nothing for it (MUST-7); one with any other decoding error is dropped,
//! as rfc/tcp's `Received` allows.
//!
//! To IP: when IP pulls a segment owed to it, its header is written into
//! the front room of the packet taken for it when it became owed, just
//! before its text, with the checksum over both (`sent`); the SEND carries
//! that packet narrowed to the segment. A segment with no encoding
//! (options over forty octets, or too long for the IP layer), or whose
//! packet has no room for its header, is dropped, as a segment lost on the
//! way.

use fictionet_core::Address;
use fictionet_core::pool::{Packet, Packets};
use fictionet_interface_datagrams as datagrams;
use fictionet_proto_tcp::segment::{
    self, DecodeError, Decoded, Network, Outgoing as Wire, Permitted, Summary,
};

use crate::send::{SendBuffer, Text};
use crate::types::{MAX_SACK, Options, Payload, SackBlock, Segment, Timestamps, piece_of};
use crate::types::{Route, put_route, route_len};
use crate::{Datagram, IpUp, Leading, Memory, Upward};

/// The pseudo-header's network of a segment from `source` to
/// `destination`, or `None` when the two are of different families.
#[must_use]
pub const fn network_of(source: &Address, destination: &Address) -> Option<Network> {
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

/// The connection's segment of the decoded octets `start..end` of
/// `packet`: its header from the decoding, its text the octets after the
/// header, read in place (a range of `packet`, empty when there is no
/// text).
pub fn segment_of<B: AsRef<[u8]>>(
    packet: B,
    start: u32,
    end: u32,
    decoded: &Decoded,
) -> Segment<B> {
    let header_len = 4 * (decoded.fields.data_offset as usize);
    let at = start as usize;
    Segment {
        source_port: decoded.fields.source_port,
        destination_port: decoded.fields.destination_port,
        seq: decoded.fields.sequence,
        ack: decoded.fields.acknowledgment,
        flags: decoded.fields.flags,
        window: decoded.fields.window,
        urgent: decoded.fields.urgent,
        options: options_of(&decoded.options),
        payload: Payload::one(piece_of(packet, at + header_len, end as usize)),
    }
}

/// The decoding of a segment's octets `bytes` from `source` to
/// `destination` (`segment::decode` over their pseudo-header), or the
/// error; `TooShort` for addresses of two families.
///
/// # Errors
///
/// The first error `segment::decode` finds.
pub fn decode(
    source: &Address,
    destination: &Address,
    bytes: &[u8],
) -> Result<Decoded, DecodeError> {
    let Some(network) = network_of(source, destination) else {
        return Err(DecodeError::TooShort);
    };
    segment::decode(&network, bytes)
}

/// How the connection reads an input from IP (`reading`): a segment's
/// octets decoded, a segment that carries nothing for it (an illegal option
/// length, RFC 9293 section 3.1, MUST-7, or IP's `Upward::None`), anything
/// else IP hands up, or octets that are dropped (any other decoding error,
/// as rfc/tcp's `Received` allows).
pub enum Reading {
    Segment(Decoded),
    Nothing,
    Other,
    Dropped,
}

/// How the connection reads `item` (`Reading`): a segment's octets are
/// decoded where they lie, over the pseudo-header of its addresses.
pub fn reading<M: Memory>(item: &IpUp<M>) -> Reading {
    match item {
        datagrams::Up::Upward(Upward::Transport { d, .. }) => {
            match decode(&d.source(), &d.destination(), d.bytes()) {
                Ok(decoded) => Reading::Segment(decoded),
                Err(DecodeError::IllegalOptionLength(_)) => Reading::Nothing,
                Err(_) => Reading::Dropped,
            }
        }
        datagrams::Up::Upward(Upward::None) => Reading::Nothing,
        _ => Reading::Other,
    }
}

/// The header fields of a segment to send.
pub const fn wire_of(source_port: u16, destination_port: u16, h: &crate::rules::Header) -> Wire {
    Wire {
        source_port,
        destination_port,
        sequence: h.seq,
        acknowledgment: h.ack,
        flags: h.flags,
        window: h.window,
        urgent: h.urgent,
        options: summary_of(&h.options),
    }
}

/// Where an owed segment's text lies when it is pulled: its packet, the
/// position of the text in it and its length. Text still in the send
/// buffer `buffer` is written into its packet now; a segment with no text
/// and no packet takes one of `packets` with room for a header of
/// `header_len` octets, or has none.
fn placed<M: Memory>(
    buffer: &SendBuffer<M::Buffer>,
    packets: &mut M::Packets,
    text: Text<M::Packet>,
    header_len: usize,
) -> Option<(M::Packet, usize, usize)> {
    match text {
        Text::Empty => match packets.take(header_len) {
            Some(packet) => Some((packet, header_len, 0)),
            None => None,
        },
        Text::Sent {
            start,
            len,
            room,
            packet,
        } => {
            let piece = crate::rules::written(buffer, start, len, room, packet);
            let at = piece.start();
            let length = piece.len();
            Some((piece.into_buffer(), at, length))
        }
        Text::Owned(piece) => {
            let at = piece.start();
            let length = piece.len();
            Some((piece.into_buffer(), at, length))
        }
    }
}

/// The octets of the segment `fields` from `source` to `destination` with
/// the text `text`, the MPTCP options `extra` after its own, after the IP
/// option of the source route `route` (RFC 9293 section 3.9.2.1): its
/// header written in front of the text in the text's packet (`placed`),
/// the route's option in front of the header, and the packet narrowed to
/// both; and how many of its octets lead as IP options (`Leading`). `None`
/// when the segment has no encoding or no packet with room for its
/// headers.
pub(crate) fn sent<M: Memory>(
    buffer: &SendBuffer<M::Buffer>,
    packets: &mut M::Packets,
    (source, destination): (&Address, &Address),
    fields: &Wire,
    text: Text<M::Packet>,
    extra: &[u8],
    route: &Option<Route>,
) -> Option<(M::Packet, Leading)> {
    let Some(network) = network_of(source, destination) else {
        return None;
    };
    let length = text.octets() as usize;
    let Some(header_len) = segment::header_len(&network, fields, extra.len(), length) else {
        return None;
    };
    let options = route_len(route);
    let room = header_len + options;
    let Some((mut packet, at, length)) = placed::<M>(buffer, packets, text, room) else {
        return None;
    };
    if at < room {
        return None;
    }
    let start = at - room;
    let end = at + length;
    let octets = packet.as_mut();
    if end > octets.len() {
        return None;
    }
    if !segment::write(
        &network,
        fields,
        extra,
        header_len,
        &mut octets[at - header_len..end],
    ) {
        return None;
    }
    put_route(route, &mut octets[start..start + options]);
    match packet.part(start, end) {
        Some(packet) => Some((packet, Leading { len: options as u8 })),
        None => None,
    }
}

/// The header and option area of the segment `s` from `source` to
/// `destination`, its checksum over the text `s` owns, the option octets
/// `extra` after its own (`segment::encode_with`): what a sender writes in
/// front of the text. `None` when it has no encoding.
pub fn header_of<B: AsRef<[u8]>>(
    source: &Address,
    destination: &Address,
    s: &Segment<B>,
    extra: &[u8],
) -> Option<segment::Header> {
    let Some(network) = network_of(source, destination) else {
        return None;
    };
    let fields = Wire {
        source_port: s.source_port,
        destination_port: s.destination_port,
        sequence: s.seq,
        acknowledgment: s.ack,
        flags: s.flags,
        window: s.window,
        urgent: s.urgent,
        options: summary_of(&s.options),
    };
    segment::encode_with(&network, &fields, extra, s.payload.bytes())
}

/// IP's verdicts on an arriving segment's addresses, as RFC 9293 section
/// 3.9.2.3 reads them: whether it was addressed to a broadcast or multicast
/// address (its link frame was not unicast, its destination is a directed
/// broadcast, or a group; RFC 1122 3.2.1.3), and whether its source is
/// valid (neither a directed broadcast nor a group).
pub fn verdicts<M: Memory>(d: &Datagram<M>) -> (bool, bool) {
    let link = d.link;
    let broadcast = !matches!(link, datagrams::LinkCast::Unicast)
        | d.directed_broadcast
        | d.destination().is_group();
    let source_valid = !d.source_directed_broadcast & !d.source().is_group();
    (broadcast, source_valid)
}

/// Whether the IP header of `d` carried the CE codepoint (RFC 3168 section
/// 5: both ECN bits set).
pub fn ce<M: Memory>(d: &Datagram<M>) -> bool {
    d.tos() & 3 == 3
}
