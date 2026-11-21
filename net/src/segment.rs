//! TCP segments to and from octets, through the workspace's TCP codec
//! (`fictionet_proto_tcp::segment`): the octets are read once, header,
//! options and the checksum over the IPv4 pseudo-header (RFC 9293 3.1)
//! together, and written once.

use fictionet_engine_tcp::codec::{segment_of, summary_of};
use fictionet_engine_tcp::{Payload, Segment};
use fictionet_proto_tcp::segment::{self, Network, Outgoing};

use crate::buf::{Buf, HEAD};

/// The ports of a segment and the segment as the engine takes it, from the
/// TCP octets `bytes` sent from `source` to `destination`. `None` when the
/// octets do not decode (`segment::decode`): a wrong checksum, a bad Data
/// Offset or an illegal option length, which the connection would ignore.
/// The text is a range of `bytes`, not a copy.
pub fn decode(source: u32, destination: u32, bytes: &Buf) -> Option<(u16, u16, Segment<Buf>)> {
    let network = Network::V4 {
        source,
        destination,
    };
    let Ok(decoded) = segment::decode(&network, bytes.as_ref()) else {
        return None;
    };
    let fields = decoded.fields;
    Some((
        fields.source_port,
        fields.destination_port,
        segment_of(bytes.clone(), &decoded),
    ))
}

/// The text of `s` in a buffer of its own: the engine's range itself, or
/// a copy when the range shares its storage.
fn text(s: Segment<Buf>) -> Buf {
    match s.payload {
        Payload::Range(range) => {
            let start = range.start();
            let buf = range.buffer().part(start, start + range.len());
            drop(range);
            buf
        }
        // A segment pulled from the connection by value owns its octets
        // (a range); positions in the send buffer never reach here.
        Payload::Empty | Payload::Sent { .. } => Buf::take(0, HEAD),
    }
}

/// The TCP octets of `s` from `source:source_port` to
/// `destination:destination_port`, checksum written, or `None` when the
/// segment has no encoding (`segment::encode`: options over forty octets,
/// or too long for IPv4), which is dropped as the engine's codec drops it.
/// The header goes in front of the text, in the room the engine's buffer
/// leaves for it, so the text is not copied.
pub fn encode(
    (source, source_port): (u32, u16),
    (destination, destination_port): (u32, u16),
    s: Segment<Buf>,
) -> Option<Buf> {
    let network = Network::V4 {
        source,
        destination,
    };
    let outgoing = Outgoing {
        source_port,
        destination_port,
        sequence: s.seq,
        acknowledgment: s.ack,
        flags: s.flags,
        window: s.window,
        urgent: s.urgent,
        options: summary_of(&s.options),
    };
    let mut buf = text(s);
    let Some(header) = segment::encode(&network, &outgoing, buf.as_ref()) else {
        return None;
    };
    let header_len = usize::from(header.len);
    if !buf.grow_front(header_len) {
        let mut copy = Buf::take(header_len + buf.len(), 0);
        copy.as_mut()[header_len..].copy_from_slice(buf.as_ref());
        buf = copy;
    }
    buf.as_mut()[..header_len].copy_from_slice(&header.bytes[..header_len]);
    Some(buf)
}
