//! What the program under a probe read, beside what its host acknowledged.

use fictionet_difftest_guest::{fill, mismatch};

use crate::wire::{Segment, Tcp, flag};

/// Of the stream's octets ([`fill`]).
const SEED: u64 = 1;

/// The `len` octets of the harness's stream from the sequence number `at`:
/// each is drawn from its own number, so one that goes again is the same, and
/// one in the wrong place is seen.
pub fn octets(at: u32, len: usize) -> Vec<u8> {
    let mut text = vec![0; len];
    fill(SEED, at.into(), &mut text);
    text
}

/// The harness's stream on a probe's connection.
pub struct Stream {
    /// The sequence number of its first octet.
    first: u32,
    /// The sequence numbers of its SYNs.
    syns: Vec<u32>,
    /// The sequence numbers of the FINs it sent.
    fins: Vec<u32>,
    /// Where the text of each of its segments began and ended.
    texts: Vec<(u32, u32)>,
    /// How many of its octets the host acknowledged.
    acknowledged: u32,
}

impl Stream {
    /// The stream that begins after the SYN at `isn`.
    pub const fn new(isn: u32) -> Self {
        Self {
            first: isn.wrapping_add(1),
            syns: Vec::new(),
            fins: Vec::new(),
            texts: Vec::new(),
            acknowledged: 0,
        }
    }

    pub fn sent(&mut self, segment: &Segment) {
        let syn = u32::from(segment.flags & flag::SYN != 0);
        if syn != 0 {
            self.syns.push(segment.seq);
        }
        let text = segment.payload.len() as u32;
        let begin = segment.seq.wrapping_add(syn);
        let end = begin.wrapping_add(text);
        self.texts.push((begin, end));
        if segment.flags & flag::FIN != 0 {
            self.fins.push(end);
        }
    }

    /// The host's `answer`. A reset acknowledges nothing it took.
    pub fn heard(&mut self, answer: &[Tcp]) {
        for t in answer {
            if t.has(flag::ACK) && !t.has(flag::RST) {
                let last = t.ack.wrapping_sub(1);
                // A connection that carried nothing made way for the next.
                if t.has(flag::SYN) && self.acknowledged == 0 && self.syns.contains(&last) {
                    self.first = t.ack;
                }
                let end = if self.fins.contains(&last) {
                    last
                } else {
                    t.ack
                };
                self.acknowledged = self.acknowledged.max(self.octets_to(end));
            }
        }
    }

    /// How many octets lie before the sequence number `end`.
    fn octets_to(&self, end: u32) -> u32 {
        (end.wrapping_sub(self.first) as i32).max(0) as u32
    }

    /// How many octets were sent with no gap before them.
    fn sent_in_order(&self) -> u32 {
        let mut texts: Vec<_> = (self.texts.iter())
            .map(|(begin, end)| (self.octets_to(*begin), self.octets_to(*end)))
            .collect();
        texts.sort_unstable();
        texts.into_iter().fold(
            0,
            |sent, (begin, end)| {
                if begin <= sent { sent.max(end) } else { sent }
            },
        )
    }

    /// RFC 9293 3.10.3: "When the TCP endpoint takes responsibility for
    /// delivering data to the user, that fact must be communicated to the
    /// sender via an acknowledgment." The sender then forgets the octets, so
    /// the program must have `read` all that were acknowledged, and none that
    /// was never sent.
    pub fn problem(&self, read: &[u8]) -> Option<String> {
        let sent = self.sent_in_order();
        if read.len() > sent as usize {
            return Some(format!(
                "the program was given {} octets, and {sent} were sent in order",
                read.len()
            ));
        }
        if let Some(at) = mismatch(SEED, self.first.into(), read) {
            return Some(format!(
                "the program was given a wrong octet at offset {at}"
            ));
        }
        (read.len() < self.acknowledged as usize).then(|| {
            format!(
                "{} octets were acknowledged, and the program was given {} (RFC 9293 3.10.3)",
                self.acknowledged,
                read.len()
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probe::{Ctx, frame_of, tcp_to};

    /// The problem when the harness sent ten octets and a FIN, the host
    /// answered `ack` with `flags`, and the program read `read`.
    fn problem(flags: u8, ack: u32, read: &[u8]) -> Option<String> {
        let c = Ctx {
            snd_nxt: 1,
            ..Ctx::default()
        };
        let mut stream = Stream::new(0);
        stream.sent(&c.seg(flag::ACK | flag::FIN, 1, 0, 10));
        let answer = tcp_to(&frame_of(&c.seg(flags, 0, ack, 0)), 0);
        stream.heard(&[answer.expect("a TCP segment")]);
        stream.problem(read)
    }

    #[test]
    fn what_is_acknowledged_is_read() {
        let text = octets(1, 10);
        assert_eq!(problem(flag::ACK, 11, &text), None);
        // The FIN has a sequence number and no octet.
        assert_eq!(problem(flag::ACK, 12, &text), None);
        assert!(problem(flag::ACK, 12, &text[..9]).is_some());
        assert!(problem(flag::ACK, 11, &[]).is_some());
        // Read, and not acknowledged yet.
        assert_eq!(problem(flag::ACK, 1, &text), None);
        // A reset answers a segment's numbers and takes nothing.
        assert_eq!(problem(flag::ACK | flag::RST, 11, &[]), None);
    }

    #[test]
    fn a_second_connection_has_a_stream_of_its_own() {
        let c = Ctx::default();
        let answer = |flags, ack| tcp_to(&frame_of(&c.seg(flags, 0, ack, 0)), 0).into_iter();
        let mut stream = Stream::new(0);
        stream.sent(&c.seg(flag::SYN, 50_000, 0, 0));
        stream.sent(&c.seg(flag::ACK, 50_001, 0, 2));
        stream.heard(&answer(flag::SYN | flag::ACK, 50_001).collect::<Vec<_>>());
        assert_eq!(stream.problem(&[]), None);
        stream.heard(&answer(flag::ACK, 50_003).collect::<Vec<_>>());
        assert!(stream.problem(&octets(50_001, 1)).is_some());
        assert_eq!(stream.problem(&octets(50_001, 2)), None);
    }

    #[test]
    fn octets_never_sent_are_found() {
        let text = octets(1, 11);
        assert!(problem(flag::ACK, 12, &text).is_some_and(|p| p.contains("10 were sent")));
        // Nor are octets past a gap.
        let c = Ctx::default();
        let mut stream = Stream::new(0);
        stream.sent(&c.seg(flag::ACK, 21, 0, 10));
        stream.sent(&c.seg(flag::ACK, 1, 0, 10));
        assert_eq!(stream.problem(&octets(1, 10)), None);
        assert!(stream.problem(&octets(1, 11)).is_some());
    }

    #[test]
    fn a_run_given_twice_is_found() {
        let c = Ctx::default();
        let mut stream = Stream::new(0);
        stream.sent(&c.seg(flag::ACK, 1, 0, 1000));
        for run in 1..=500 {
            let mut text = octets(1, 1000);
            text.copy_within(..run, run);
            assert!(stream.problem(&text).is_some(), "{run} octets twice");
        }
    }

    #[test]
    fn a_wrong_octet_is_found() {
        let mut text = octets(1, 10);
        text.swap(3, 4);
        assert!(problem(flag::ACK, 1, &text).is_some_and(|p| p.contains("offset 3")));
    }
}
