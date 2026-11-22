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
//! To IP: when IP pulls a segment owed to it, the connection takes one
//! packet of the network's pool with room in front for the headers, writes
//! the header where it ends just before the text's place (`framed`), and
//! copies the segment's text into its place, the checksum computed during
//! the copy; the checksum goes into the header (`sealed`), and the SEND
//! carries that packet narrowed to the segment. A segment with no encoding
//! (options over forty octets, or too long for the IP layer), or for which
//! the pool has no packet, is dropped, as a segment lost on the way.

use fictionet_codec::checksum::Internet;
use fictionet_core::Address;
use fictionet_core::pool::Packet;
use fictionet_interface_datagrams as datagrams;
use fictionet_proto_tcp::segment::{
    self, DecodeError, Decoded, Network, Outgoing as Wire, Permitted, Summary,
};

use crate::types::{MAX_SACK, Options, Payload, SackBlock, Segment, Timestamps, piece_of};
use crate::types::{Route, put_route, route_len};
use crate::{Datagram, IpUp, Leading, Memory, Upward};

/// The pseudo-header's network of a segment from `source` to
/// `destination`, or `None` when the two are of different families.
#[must_use]
pub const fn network_of(source: &Address, destination: &Address) -> Option<Network> {
    match (source, destination) {
        (Address::V4(s), Address::V4(d)) => Some(Network::V4 {
            source: u32::from_be_bytes(*s),
            destination: u32::from_be_bytes(*d),
        }),
        (Address::V6(s), Address::V6(d)) => Some(Network::V6 {
            source: u128::from_be_bytes(*s),
            destination: u128::from_be_bytes(*d),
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
            let (source, destination) = d.ends();
            match decode(&source, &destination, d.bytes()) {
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

/// The headers of the segment `fields` from `source` to `destination`,
/// written in `octets` in front of its text's place `[at, at + length)`,
/// with the MPTCP options `extra` after its own, after the IP option of
/// the source route `route` (RFC 9293 section 3.9.2.1): the header just
/// in front of the text, its checksum field zero, and the route's option
/// in front of the header (`Framed`). The text is copied in after, taken
/// into the checksum as it is (`Internet::copy`), and `sealed` writes the
/// checksum. `None` when the segment has no encoding or `octets` no room
/// for its headers and text.
#[inline(always)]
pub(crate) fn framed(
    octets: &mut [u8],
    (at, length): (usize, usize),
    (source, destination): (&Address, &Address),
    fields: &Wire,
    extra: &[u8],
    route: &Option<Route>,
) -> Option<Framed> {
    let Some(network) = network_of(source, destination) else {
        return None;
    };
    let Some(header_len) = segment::header_len(&network, fields, extra.len(), length) else {
        return None;
    };
    let options = route_len(route);
    let room = header_len + options;
    if (at < room) | (at + length > octets.len()) {
        return None;
    }
    let start = at - room;
    let header = at - header_len;
    let Some(sum) = segment::begin(&network, fields, extra, &mut octets[header..at], length) else {
        return None;
    };
    put_route(route, &mut octets[start..header]);
    Some(Framed {
        start,
        header,
        options: options as u8,
        sum,
    })
}

/// A segment's headers written in front of its text's place (`framed`):
/// where they start, where its header starts, the octets of IP options in
/// front, and the checksum so far, which the text is taken into as it is
/// copied in.
pub(crate) struct Framed {
    start: usize,
    header: usize,
    options: u8,
    /// The checksum over the pseudo-header, the header, and the text
    /// copied in so far.
    pub(crate) sum: Internet,
}

/// The segment `framed` in `packet`, its text in place up to `end`: the
/// checksum written into its header, and the packet narrowed to the
/// segment; and how many of its octets lead as IP options (`Leading`).
#[inline(always)]
pub(crate) fn sealed<P: Packet>(
    mut packet: P,
    framed: &Framed,
    end: usize,
) -> Option<(P, Leading)> {
    let octets = packet.as_mut();
    if end > octets.len() {
        return None;
    }
    segment::seal(&mut octets[framed.header..end], &framed.sum);
    match packet.part(framed.start, end) {
        Some(packet) => Some((
            packet,
            Leading {
                len: framed.options,
            },
        )),
        None => None,
    }
}

/// The octets of a segment with no text, `fields` from `source` to
/// `destination`, in `packet`, which has room for its headers before `at`:
/// its header written in front of `at`, with the checksum, after the IP
/// option of the source route `route`, and the packet narrowed to the two
/// (`framed`, `sealed`). `None` when the segment has no encoding or the
/// packet no room for its headers.
pub(crate) fn sent<P: Packet>(
    mut packet: P,
    at: usize,
    ends: (&Address, &Address),
    fields: &Wire,
    route: &Option<Route>,
) -> Option<(P, Leading)> {
    let Some(framed) = framed(packet.as_mut(), (at, 0), ends, fields, &[], route) else {
        return None;
    };
    sealed(packet, &framed, at)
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

/// IP's verdicts on an arriving segment's addresses `source` and
/// `destination` (`Datagram::ends`), as RFC 9293 section 3.9.2.3 reads
/// them: whether it was addressed to a broadcast or multicast
/// address (its link frame was not unicast, its destination is a directed
/// broadcast, or a group; RFC 1122 3.2.1.3), and whether its source is
/// valid (neither a directed broadcast nor a group).
pub const fn verdicts<M: Memory>(
    d: &Datagram<M>,
    (source, destination): (&Address, &Address),
) -> (bool, bool) {
    let link = d.link;
    let broadcast = !matches!(link, datagrams::LinkCast::Unicast)
        | d.directed_broadcast
        | destination.is_group();
    let source_valid = !d.source_directed_broadcast & !source.is_group();
    (broadcast, source_valid)
}

/// Whether the IP header of `d` carried the CE codepoint (RFC 3168 section
/// 5: both ECN bits set).
pub fn ce<M: Memory>(d: &Datagram<M>) -> bool {
    d.tos() & 3 == 3
}
