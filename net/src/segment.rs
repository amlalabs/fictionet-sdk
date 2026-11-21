//! TCP segments to and from octets: the header through the workspace's
//! TCP codec (`fictionet_proto_tcp`), the options the connection engine
//! reads, and the checksum over the IPv4 pseudo-header (RFC 9293 3.1).

use fictionet_codec::Emit;
use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_engine_tcp::{Options, Payload, SackBlock, Segment, Timestamps, piece_of};
use fictionet_proto_tcp::tcp::{HEADER_LEN, Header};

use crate::buf::{Buf, HEAD};

/// The TCP checksum of `segment` between `source` and `destination`:
/// zero over a segment whose checksum field is right.
pub fn checksum(source: u32, destination: u32, segment: &[u8]) -> u16 {
    let len = segment.len() as u32;
    let mut sum = Internet::new();
    let s = source.to_be_bytes();
    let d = destination.to_be_bytes();
    let l = len.to_be_bytes();
    sum.run(&[
        s[0], s[1], s[2], s[3], d[0], d[1], d[2], d[3], 0, 6, l[2], l[3],
    ]);
    sum.run(segment);
    sum.value()
}

/// The header at the start of `bytes`, read by the TCP codec.
fn header(bytes: &[u8]) -> Option<Header> {
    let mut parser = Header::parser();
    let _ = parser.step(Time(0), &mut Piece::new(bytes));
    match parser.next() {
        Some(Ok(found)) => Some(found.found()),
        _ => None,
    }
}

/// A big-endian `u32` at `at`.
const fn be32(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

/// The options the engine reads from a header's option octets: the first
/// of each kind, every SACK block. Others are passed over.
fn options(bytes: &[u8]) -> Options {
    let mut options = Options::absent();
    let mut at = 0;
    while at < bytes.len() {
        let kind = bytes[at];
        if kind == 0 {
            break;
        }
        if kind == 1 {
            at += 1;
            continue;
        }
        if at + 1 >= bytes.len() {
            break;
        }
        let len = usize::from(bytes[at + 1]);
        if len < 2 || at + len > bytes.len() {
            break;
        }
        match (kind, len) {
            (2, 4) if options.mss.is_none() => {
                options.mss = Some(u16::from_be_bytes([bytes[at + 2], bytes[at + 3]]));
            }
            (3, 3) if options.window_scale.is_none() => options.window_scale = Some(bytes[at + 2]),
            (4, 2) => options.sack_permitted = true,
            (5, _) if (len - 2) % 8 == 0 && options.sack_len == 0 => {
                let blocks = ((len - 2) / 8).min(options.sack.len());
                for (i, block) in options.sack.iter_mut().take(blocks).enumerate() {
                    let start = at + 2 + 8 * i;
                    *block = SackBlock {
                        left: be32(bytes, start),
                        right: be32(bytes, start + 4),
                    };
                }
                options.sack_len = blocks as u8;
            }
            (8, 10) if options.timestamps.is_none() => {
                options.timestamps = Some(Timestamps {
                    value: be32(bytes, at + 2),
                    echo: be32(bytes, at + 6),
                });
            }
            _ => {}
        }
        at += len;
    }
    options
}

/// The ports of a segment and the segment as the engine takes it, from the
/// TCP octets `bytes` sent from `source` to `destination`. `None` when the
/// checksum is wrong or the header does not parse. The text is a range of
/// `bytes`, not a copy.
pub fn decode(source: u32, destination: u32, bytes: &Buf) -> Option<(u16, u16, Segment<Buf>)> {
    let octets = bytes.as_ref();
    if octets.len() < HEADER_LEN || checksum(source, destination, octets) != 0 {
        return None;
    }
    let h = header(octets)?;
    let end = h.options.end;
    let options = options(&octets[h.options.start..end]);
    let payload = if end >= octets.len() {
        Payload::empty()
    } else {
        Payload::one(piece_of(bytes.clone(), end, octets.len()))
    };
    let segment = Segment {
        seq: h.sequence,
        ack: h.acknowledgment,
        flags: h.flags,
        window: h.window,
        urgent: h.urgent_pointer,
        options,
        payload,
    };
    Some((h.source, h.destination, segment))
}

/// The option octets of `s`, padded to a multiple of four.
fn put_options(s: &Segment<Buf>, space: &mut [u8; 40]) -> usize {
    let mut len = 0;
    let mut put = |bytes: &[u8]| {
        if len + bytes.len() <= space.len() {
            space[len..len + bytes.len()].copy_from_slice(bytes);
            len += bytes.len();
        }
    };
    if let Some(mss) = s.options.mss {
        let m = mss.to_be_bytes();
        put(&[2, 4, m[0], m[1]]);
    }
    if let Some(scale) = s.options.window_scale {
        put(&[1, 3, 3, scale]);
    }
    if s.options.sack_permitted {
        put(&[1, 1, 4, 2]);
    }
    if let Some(ts) = s.options.timestamps {
        let v = ts.value.to_be_bytes();
        let e = ts.echo.to_be_bytes();
        put(&[1, 1, 8, 10, v[0], v[1], v[2], v[3], e[0], e[1], e[2], e[3]]);
    }
    let blocks = usize::from(s.options.sack_len).min(s.options.sack.len());
    if blocks > 0 {
        put(&[1, 1, 5, 2 + 8 * blocks as u8]);
        for block in &s.options.sack[..blocks] {
            put(&block.left.to_be_bytes());
            put(&block.right.to_be_bytes());
        }
    }
    let padded = len.next_multiple_of(4);
    space[len..padded].fill(0);
    padded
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
/// `destination:destination_port`, checksum written. The header goes in
/// front of the text, in the room the engine's buffer leaves for it, so
/// the text is not copied.
pub fn encode(
    (source, source_port): (u32, u16),
    (destination, destination_port): (u32, u16),
    s: Segment<Buf>,
) -> Buf {
    let mut space = [0u8; 40];
    let options = put_options(&s, &mut space);
    let h = Header {
        source: source_port,
        destination: destination_port,
        sequence: s.seq,
        acknowledgment: s.ack,
        flags: s.flags,
        window: s.window,
        checksum: 0,
        urgent_pointer: s.urgent,
        options: Span {
            start: 0,
            end: options,
        },
    };
    let header_len = HEADER_LEN + options;
    let mut buf = text(s);
    if !buf.grow_front(header_len) {
        let mut copy = Buf::take(header_len + buf.len(), 0);
        copy.as_mut()[header_len..].copy_from_slice(buf.as_ref());
        buf = copy;
    }
    let octets = buf.as_mut();
    if let Ok(mut emitter) = h.emitter(&space[..options]) {
        let _ = emitter.emit(&mut octets[..header_len]);
    }
    let check = checksum(source, destination, octets);
    octets[16..18].copy_from_slice(&check.to_be_bytes());
    buf
}
