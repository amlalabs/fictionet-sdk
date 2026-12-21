//! TCP segments a host sent in IP fragments, put together in the log.
//!
//! A host may fragment its own segments: Linux does with a route's MTU
//! locked and MTU probing on. The rules read a segment whole, so the log
//! shows the packet where its last fragment went or arrived (RFC 791 3.2,
//! RFC 8200 4.5). Fragments of other packets stay as they are: the rules on
//! them are about the fragments.

use std::collections::BTreeMap;
use std::net::IpAddr;

use crate::link::Direction;
use crate::monitor::Event;
use crate::wire;

const TCP: u8 = 6;
const ETHERNET: usize = 14;

/// The packets being put together: by the list they are in (sent or
/// delivered), the way, the addresses and the identification.
type Key = (bool, bool, IpAddr, IpAddr, u32);

#[derive(Default)]
struct Parts {
    /// The frame of the first fragment, whose headers the whole has.
    first: Option<Vec<u8>>,
    /// Offset and octets.
    pieces: Vec<(usize, Vec<u8>)>,
    /// Where the last fragment ends.
    end: Option<usize>,
    dropped: bool,
}

impl Parts {
    /// The octets, once every one is there.
    fn whole(&mut self) -> Option<Vec<u8>> {
        let end = self.end?;
        self.first.as_ref()?;
        self.pieces.sort_by_key(|(at, _)| *at);
        let mut out = Vec::with_capacity(end);
        for (at, piece) in &self.pieces {
            if *at > out.len() {
                return None;
            }
            let known = out.len() - at;
            out.extend_from_slice(piece.get(known..).unwrap_or(&[]));
        }
        (out.len() == end).then_some(out)
    }
}

/// The frame of a whole packet with the headers of its first fragment.
fn join(first: &[u8], octets: &[u8]) -> Option<Vec<u8>> {
    let packet = first.get(ETHERNET..)?;
    let mut out = first[..ETHERNET].to_vec();
    if packet.first()? >> 4 == 4 {
        let header = usize::from(packet[0] & 15) * 4;
        let mut ip = packet.get(..header)?.to_vec();
        ip[2..4].copy_from_slice(&((header + octets.len()) as u16).to_be_bytes());
        ip[6..8].fill(0);
        ip[10..12].fill(0);
        let sum = !(wire::sum(0, &ip) as u16);
        ip[10..12].copy_from_slice(&sum.to_be_bytes());
        out.extend(ip);
    } else {
        // Only a fragment header right after the IPv6 header: what hosts
        // send.
        let mut ip = packet.get(..40)?.to_vec();
        if ip[6] != 44 {
            return None;
        }
        ip[6] = *packet.get(40)?;
        ip[4..6].copy_from_slice(&(octets.len() as u16).to_be_bytes());
        out.extend(ip);
    }
    out.extend_from_slice(octets);
    Some(out)
}

/// A TCP segment's fragment: its ends, offset, whether more follow, the
/// identification, and its octets.
fn fragment(frame: &[u8]) -> Option<(IpAddr, IpAddr, usize, bool, u32, Vec<u8>)> {
    let packet = frame.get(ETHERNET..)?;
    let view = crate::dst::frames::view(packet)?;
    if !view.fragment {
        return None;
    }
    let word = |at: usize| Some(u16::from_be_bytes([*packet.get(at)?, *packet.get(at + 1)?]));
    if view.src.is_ipv4() {
        let flags = word(6)?;
        // Past the total length is the link's padding.
        let end = usize::from(word(2)?).min(packet.len());
        return (view.protocol == TCP).then_some((
            view.src,
            view.dst,
            usize::from(flags & 0x1fff) * 8,
            flags & 0x2000 != 0,
            u32::from(view.id),
            packet.get(view.header..end)?.to_vec(),
        ));
    }
    let (flags, end) = (word(42)?, 40 + usize::from(word(4)?));
    let id = u32::from(word(44)?) << 16 | u32::from(word(46)?);
    (packet.get(40) == Some(&TCP)).then_some((
        view.src,
        view.dst,
        usize::from(flags & 0xfff8),
        flags & 1 != 0,
        id,
        packet.get(48..end.min(packet.len()))?.to_vec(),
    ))
}

/// `events` with each TCP segment sent in fragments as one frame, at the
/// place of the fragment that completed it. A packet never completed is
/// left out: no one read a segment there.
#[must_use]
pub fn segments(events: Vec<Event>) -> Vec<Event> {
    let mut open: BTreeMap<Key, Parts> = BTreeMap::new();
    let mut out = Vec::with_capacity(events.len());
    for event in events {
        let Some((src, dst, offset, more, id, octets)) = fragment(&event.frame) else {
            out.push(event);
            continue;
        };
        let key = (event.sent, event.direction == Direction::In, src, dst, id);
        let parts = open.entry(key).or_default();
        if offset == 0 {
            parts.first = Some(event.frame.clone());
        }
        if !more {
            parts.end = Some(offset + octets.len());
        }
        parts.dropped |= event.dropped;
        parts.pieces.push((offset, octets));
        if let Some(whole) = parts.whole()
            && let Some(frame) = parts.first.as_ref().and_then(|f| join(f, &whole))
        {
            let dropped = parts.dropped;
            open.remove(&key);
            out.push(Event {
                frame,
                dropped,
                ..event
            });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::segments;
    use crate::dst::frames;
    use crate::link::Direction;
    use crate::monitor::Event;
    use crate::wire::{self, Packet, Transport, flag};

    #[test]
    fn a_segment_in_fragments_reads_as_the_segment_where_its_last_one_came() {
        // 918000002183 (ours>linux, 5.15.208, mtu_probing=2 and a locked
        // route MTU): Linux sends its MTU probe in IP fragments.
        for (src, dst) in [("10.0.0.2", "10.0.0.1"), ("fd00::2", "fd00::1")] {
            let (src, dst) = (src.parse().unwrap(), dst.parse().unwrap());
            let segment = frames::tcp(
                src,
                dst,
                &frames::Seg {
                    sport: 2,
                    dport: 1,
                    seq: 7,
                    ack: 9,
                    flags: flag::ACK,
                    window: 100,
                    payload: vec![5; 1700],
                    ..frames::Seg::default()
                },
            );
            let pieces = frames::fragments(src, dst, 6, 77, &frames::cut(&segment, 1000));
            assert_eq!(pieces.len(), 2);
            let event = |time_us: i64, packet: &[u8], dropped| Event {
                time_us,
                direction: Direction::In,
                sent: true,
                frame: frames::ethernet([2; 6], [1; 6], packet),
                dropped,
            };
            let run = |order: [usize; 2], dropped| {
                segments(vec![
                    event(1, &pieces[order[0]], false),
                    event(2, &pieces[order[1]], dropped),
                ])
            };
            for (order, dropped) in [([0, 1], false), ([1, 0], false), ([0, 1], true)] {
                let out = run(order, dropped);
                assert_eq!(out.len(), 1, "{src}");
                assert_eq!((out[0].time_us, out[0].dropped), (2, dropped));
                let frame = wire::parse(&out[0].frame).unwrap();
                let Packet::Ip(ip) = frame.packet else {
                    panic!("no IP packet")
                };
                assert!(ip.header_ok && ip.fragment.is_none());
                let Transport::Tcp(t) = ip.transport else {
                    panic!("no TCP segment")
                };
                assert!(t.checksum_ok);
                assert_eq!((t.seq, t.payload.len()), (7, 1700));
            }
            // One alone is no segment.
            assert!(segments(vec![event(1, &pieces[0], false)]).is_empty());
        }
    }
}
