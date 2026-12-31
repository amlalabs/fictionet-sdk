//! Whose fault it is that an application read a wrong octet, by the segments
//! that were delivered to its end and what that end had said before.

use crate::app::WrongOctet;
use crate::link::Direction;
use crate::monitor::{Event, Violation, seq_lt};
use crate::reassemble;
use crate::wire::{self, Packet, Tcp, Transport, flag};

/// A segment of the connection that the reader sent or was delivered.
struct Seen {
    is_sent: bool,
    time_us: i64,
    segment: Tcp,
}

impl Seen {
    /// The octet it brought the reader at `seq`.
    fn octet(&self, seq: u32) -> Option<u8> {
        let t = &self.segment;
        let first = t.seq.wrapping_add(u32::from(t.has(flag::SYN)));
        let at = seq.wrapping_sub(first) as usize;
        t.payload.get(at).copied().filter(|_| !self.is_sent)
    }

    fn name(&self, octet: u8) -> String {
        let (t, at) = (&self.segment, self.time_us as f64 / 1e6);
        let len = t.payload.len();
        format!(
            "the segment {}+{len} at {at:.6} s carried {octet:#04x}",
            t.seq
        )
    }
}

/// Whether the reader could take an octet from a segment (RFC 9293 3.10.7.4).
enum Source {
    Could,
    /// It came in the moment in which that changed.
    Open,
    /// It must not, and why.
    MustNot(&'static str),
}

/// The rule for `wrong`, which the application of the end `reader` read.
///
/// `events` is the capture and `ports` are the connection's, the reader's
/// first. Only segments count that were delivered by then, on the connection
/// and with a right checksum. `wrong-octet` is broken by the reader: no
/// segment it could take the octet from carried it at its sequence number.
/// The other two are notes: `wrong-octet-sent` on the other end, whose segment
/// did carry it, and `wrong-octet-unsettled` where the capture leaves it open.
#[must_use]
pub fn judge(
    events: &[Event],
    reader: Direction,
    ports: (u16, u16),
    wrong: &WrongOctet,
) -> Violation {
    let log = log(events, reader, ports, wrong.time_us);
    let WrongOctet { offset, octet, .. } = *wrong;
    let said = |rule, who, detail| Violation::new(rule, who, wrong.time_us, detail);

    let syns = log
        .iter()
        .filter(|s| !s.is_sent && s.segment.has(flag::SYN));
    let mut starts: Vec<u32> = syns.map(|s| s.segment.seq).collect();
    starts.dedup();
    let [start] = starts[..] else {
        let detail = format!(
            "read {octet:#04x} at offset {offset}: {} SYNs with different numbers were delivered",
            starts.len()
        );
        return said("wrong-octet-unsettled", reader, detail);
    };
    let seq = start.wrapping_add(1).wrapping_add(offset as u32);
    let place = format!("offset {offset}, sequence number {seq}");

    let mut open = None;
    let mut must_not = "no segment delivered carried it there".to_owned();
    for (at, seen) in log.iter().enumerate() {
        if seen.octet(seq) != Some(octet) {
            continue;
        }
        let taken = seen.name(octet);
        match source(&log, at, seq, wrong.time_us) {
            Source::Could => {
                let mut carried = log.iter().filter_map(|s| Some((s, s.octet(seq)?)));
                let other = carried.find(|(_, o)| *o != octet);
                let other = other.map_or(String::new(), |(s, o)| format!(", {}", s.name(o)));
                let detail = format!("at {place}: {taken}{other}");
                return said("wrong-octet-sent", reader.reversed(), detail);
            }
            Source::Open => open = Some(taken),
            Source::MustNot(why) => must_not = format!("{taken}, {why}"),
        }
    }
    let read = format!("read {octet:#04x} at {place}");
    if let Some(taken) = open {
        let detail = format!("{read}: {taken}, and the order within that moment is not known");
        return said("wrong-octet-unsettled", reader, detail);
    }
    said("wrong-octet", reader, format!("{read}: {must_not}"))
}

/// Whether the reader could take the octet at `seq`, which its application
/// read at `read_us`, from the segment at `at` in `log`.
fn source(log: &[Seen], at: usize, seq: u32, read_us: i64) -> Source {
    let shift = window_shift(log);
    let covers = |s: &Seen| {
        let t = &s.segment;
        let shift = if t.has(flag::SYN) { 0 } else { shift };
        seq_lt(seq, t.ack.wrapping_add(u32::from(t.window) << shift))
    };
    let passes = |s: &Seen| seq_lt(seq, s.segment.ack);
    let now = log[at].time_us;
    let acks = |s: &&Seen| s.is_sent && s.segment.has(flag::ACK);
    let before = || log[..at].iter().filter(acks);
    let after = || {
        log[at..]
            .iter()
            .filter(acks)
            .take_while(|s| s.time_us == now)
    };

    if before().any(passes) {
        return Source::MustNot("after its acknowledgment");
    }
    if !before().any(covers) {
        return if before().next().is_none() || after().any(covers) {
            Source::Open
        } else {
            Source::MustNot("past the window offered")
        };
    }
    // Only what came before can have been acknowledged or read before.
    let is_repeated = log[..at].iter().any(|s| s.octet(seq).is_some());
    if is_repeated && (now == read_us || after().any(passes)) {
        return Source::Open;
    }
    Source::Could
}

/// How far the reader's windows are shifted (RFC 7323 2.2: only if both SYNs
/// offer it).
fn window_shift(log: &[Seen]) -> u8 {
    let offered = |is_sent| {
        let mut syns = log.iter().filter(|s| s.is_sent == is_sent);
        syns.find(|s| s.segment.has(flag::SYN))?
            .segment
            .options
            .wscale
    };
    match (offered(true), offered(false)) {
        (Some(own), Some(_)) => own.min(14),
        _ => 0,
    }
}

/// The connection's segments that the reader sent, and those delivered to it
/// by `until_us`, in order.
fn log(events: &[Event], reader: Direction, (own, other): (u16, u16), until_us: i64) -> Vec<Seen> {
    let seen = events
        .iter()
        .filter(|e| e.sent == (e.direction == reader) && e.time_us <= until_us);
    let whole = reassemble::segments(seen.cloned().collect());
    let segments = whole.iter().filter_map(|e| {
        let (dport, sport) = if e.sent { (other, own) } else { (own, other) };
        let segment = segment(&e.frame)?;
        ((segment.dport, segment.sport) == (dport, sport)).then_some(Seen {
            is_sent: e.sent,
            time_us: e.time_us,
            segment,
        })
    });
    segments.collect()
}

/// The TCP segment in `frame`, if its checksums are right.
fn segment(frame: &[u8]) -> Option<Tcp> {
    let Packet::Ip(ip) = wire::parse(frame)?.packet else {
        return None;
    };
    match ip.transport {
        Transport::Tcp(t) if ip.header_ok && t.checksum_ok => Some(t),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::{Segment, build_tcp4};

    /// What is said of 7 read at offset 2, at 100 us, after a handshake with
    /// numbers from 1000 and a window of `window`, and then `segments`: when,
    /// and the segment. The reader's have its port, 2000.
    fn offered(window: u16, segments: Vec<(i64, Segment)>) -> &'static str {
        let syn = Segment {
            seq: 1000,
            flags: flag::SYN,
            payload: Vec::new(),
            ..text(0)
        };
        let syn_ack = Segment {
            flags: flag::SYN | flag::ACK,
            window,
            ..ack(1001)
        };
        let events: Vec<Event> = [(0, syn), (1, syn_ack)]
            .into_iter()
            .chain(segments)
            .map(|(time_us, s)| Event {
                time_us,
                direction: if s.sport == 2000 {
                    Direction::In
                } else {
                    Direction::Out
                },
                sent: s.sport == 2000,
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

    fn rule(segments: Vec<(i64, Segment)>) -> &'static str {
        offered(4, segments)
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

    /// The reader's acknowledgment of `ack`, with a window of 4.
    fn ack(ack: u32) -> Segment {
        Segment {
            sport: 2000,
            dport: 1000,
            ack,
            flags: flag::ACK,
            window: 4,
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

    #[test]
    fn an_acknowledged_octet_is_not_written_over() {
        let came = |rest: Vec<(i64, Segment)>| {
            let mut all = vec![(50, text(8))];
            all.extend(rest);
            rule(all)
        };
        let acked = (60, ack(1005));
        assert_eq!(came(vec![acked.clone(), (70, text(7))]), "wrong-octet");
        assert_eq!(
            came(vec![(60, ack(1001)), (70, text(7))]),
            "wrong-octet-sent"
        );
        assert_eq!(came(vec![(59, text(7)), acked.clone()]), "wrong-octet-sent");
        // Which of the two went first is not known.
        assert_eq!(came(vec![(60, text(7)), acked]), "wrong-octet-unsettled");
        assert_eq!(came(vec![(100, text(7))]), "wrong-octet-unsettled");
    }

    #[test]
    fn an_octet_past_the_window_is_not_taken() {
        let came = (50, text(7));
        assert_eq!(offered(2, vec![came.clone()]), "wrong-octet");
        let opened = |at| (at, ack(1001));
        let rule = offered(2, vec![opened(40), came.clone()]);
        assert_eq!(rule, "wrong-octet-sent");
        let rule = offered(2, vec![came.clone(), opened(50)]);
        assert_eq!(rule, "wrong-octet-unsettled");
        assert_eq!(offered(2, vec![came, opened(60)]), "wrong-octet");
    }
}
