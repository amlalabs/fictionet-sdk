//! Whose fault it is that an application read a wrong octet, by the segments
//! that were delivered to its end.

use crate::app::WrongOctet;
use crate::link::Direction;
use crate::monitor::{Event, Violation};
use crate::reassemble;
use crate::wire::{self, Packet, Tcp, Transport, flag};

/// The rule for `wrong`, which the application of the end `reader` read.
///
/// `events` is the capture and `ports` are the connection's, the reader's
/// first. Only segments count that were delivered by then, on the connection
/// and with a right checksum. `wrong-octet` is broken by the reader: no
/// segment carried the octet at its sequence number. The other two are notes:
/// `wrong-octet-sent` on the other end, whose segment did carry it, and
/// `wrong-octet-unsettled` where the segments do not say which number it had.
#[must_use]
pub fn judge(
    events: &[Event],
    reader: Direction,
    ports: (u16, u16),
    wrong: &WrongOctet,
) -> Violation {
    let sender = reader.reversed();
    let delivered = events
        .iter()
        .filter(|e| !e.sent && e.direction == sender && e.time_us <= wrong.time_us);
    let segments: Vec<(i64, Tcp)> = reassemble::segments(delivered.cloned().collect())
        .iter()
        .filter_map(|e| Some((e.time_us, segment(&e.frame, ports)?)))
        .collect();
    let WrongOctet { offset, octet, .. } = wrong;
    let said = |rule, who, detail| Violation::new(rule, who, wrong.time_us, detail);

    let syns = segments.iter().filter(|(_, t)| t.has(flag::SYN));
    let mut starts: Vec<u32> = syns.map(|(_, t)| t.seq).collect();
    starts.dedup();
    let [start] = starts[..] else {
        let detail = format!(
            "read {octet:#04x} at offset {offset}: {} SYNs with different numbers were delivered",
            starts.len()
        );
        return said("wrong-octet-unsettled", reader, detail);
    };
    let seq = start.wrapping_add(1).wrapping_add(*offset as u32);
    // The octet each segment carried there, and the segment.
    let carried: Vec<(u8, String)> = segments
        .iter()
        .filter_map(|(at, t)| {
            let first = t.seq.wrapping_add(u32::from(t.has(flag::SYN)));
            let octet = *t.payload.get(seq.wrapping_sub(first) as usize)?;
            let (at, len) = (*at as f64 / 1e6, t.payload.len());
            let name = format!("the segment {first}+{len} at {at:.6} s carried {octet:#04x}");
            Some((octet, name))
        })
        .collect();
    let place = format!("offset {offset}, sequence number {seq}");
    let Some((_, taken)) = carried.iter().find(|(o, _)| o == octet) else {
        let detail = format!("read {octet:#04x} at {place}: no segment delivered carried it there");
        return said("wrong-octet", reader, detail);
    };
    let other = carried.iter().find(|(o, _)| o != octet);
    let other = other.map_or(String::new(), |(_, name)| format!(", {name}"));
    said(
        "wrong-octet-sent",
        sender,
        format!("at {place}: {taken}{other}"),
    )
}

/// The TCP segment in `frame`, if it is whole and on the connection.
fn segment(frame: &[u8], (to, from): (u16, u16)) -> Option<Tcp> {
    let Packet::Ip(ip) = wire::parse(frame)?.packet else {
        return None;
    };
    match ip.transport {
        Transport::Tcp(t) if ip.header_ok && t.checksum_ok && (t.dport, t.sport) == (to, from) => {
            Some(t)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::{Segment, build_tcp4};

    /// What is said of 7 read at offset 2, at 100 us, after a SYN with number
    /// 1000 and then `segments`: when, and the segment.
    fn rule(segments: Vec<(i64, Segment)>) -> &'static str {
        let syn = Segment {
            seq: 1000,
            flags: flag::SYN,
            payload: Vec::new(),
            ..text(0)
        };
        let events: Vec<Event> = std::iter::once((0, syn))
            .chain(segments)
            .map(|(time_us, s)| Event {
                time_us,
                direction: Direction::Out,
                sent: false,
                frame: build_tcp4(([2; 6], [4; 6]), [10, 0, 0, 1], [10, 0, 0, 2], &s),
                dropped: false,
            })
            .collect();
        let wrong = WrongOctet {
            offset: 2,
            octet: 7,
            time_us: 100,
        };
        judge(&events, Direction::In, (2000, 1000), &wrong).rule
    }

    /// Four octets from the start of the stream, all `octet`.
    fn text(octet: u8) -> Segment {
        Segment {
            sport: 1000,
            dport: 2000,
            seq: 1001,
            flags: flag::ACK,
            payload: vec![octet; 4],
            ..Segment::default()
        }
    }

    #[test]
    fn only_a_segment_the_reader_could_take_carried_the_octet() {
        assert_eq!(rule(vec![(50, text(7))]), "wrong-octet-sent");
        assert_eq!(rule(vec![(50, text(7)), (60, text(8))]), "wrong-octet-sent");
        assert_eq!(rule(vec![(50, text(8))]), "wrong-octet");
        assert_eq!(rule(vec![(101, text(7))]), "wrong-octet", "after the read");
        for not_taken in [
            Segment {
                bad_checksum: true,
                ..text(7)
            },
            Segment {
                sport: 1001,
                ..text(7)
            },
            Segment {
                seq: 1004,
                ..text(7)
            },
        ] {
            assert_eq!(rule(vec![(50, text(8)), (60, not_taken)]), "wrong-octet");
        }
    }

    #[test]
    fn two_starts_of_the_stream_settle_nothing() {
        let syn = Segment {
            seq: 5000,
            flags: flag::SYN,
            payload: Vec::new(),
            ..text(0)
        };
        assert_eq!(rule(vec![(50, syn)]), "wrong-octet-unsettled");
    }
}
