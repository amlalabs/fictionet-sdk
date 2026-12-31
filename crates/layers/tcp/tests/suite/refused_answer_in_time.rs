//! When the ACK goes that answers a segment refused by its timestamp
//! (RFC 7323 section 5.3, R1; RFC 9293 section 3.8.6.3, MUST-40), under
//! random calls of the layer. TCP is asked for a segment whenever it wants to
//! be; the layer below takes the segment, puts it off, or refuses it.

use super::call_answers::Tally;
use crate::common::{
    B_TO_A, F_ACK, F_FIN, F_RST, F_SYN, Host, Opts, ack_of, drain, fix, flags_of, header_len, pair,
    row_send, seq_of, text_at, text_len,
};
use fictionet_core::layer::Layer;
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_streams::tcp::{TcpHostCall, TcpName, TcpState};
use fictionet_layer_tcp::Syns;

/// The most an ACK may be late (RFC 9293 section 3.8.6.3).
const LATE: u64 = 500;
/// The pace of answers to empty segments (`rfc/tcp/DEVIATIONS.md`).
const PACE: u64 = 500;

fn below(draw: &mut u64, n: u64) -> u64 {
    *draw ^= *draw << 13;
    *draw ^= *draw >> 7;
    *draw ^= *draw << 17;
    *draw % n
}

fn stamp_at(seg: &[u8]) -> usize {
    let mut i = 20;
    while i < header_len(seg) {
        match seg[i] {
            1 => i += 1,
            8 => return i + 2,
            _ => i += seg[i + 1] as usize,
        }
    }
    panic!("a segment without Timestamps")
}

/// A refused segment with no answer yet.
#[derive(Debug)]
struct Waits {
    at: u64,
    /// The layer below put a segment of the connection off at these times.
    put_off: Vec<u64>,
    /// It refused one as too large.
    too_large: bool,
}

struct Run {
    a: Host,
    now: u64,
    draw: u64,
    like: Vec<u8>,
    /// RCV.NXT, TS.Recent and what the peer may acknowledge.
    next: u32,
    recent: u32,
    sent_to: u32,
    /// Last.ACK.sent (RFC 7323 section 4.3).
    acked: u32,
    paced: Option<u64>,
    waits: Vec<Waits>,
    /// The layer below said "later" at this time and not yet that it goes on.
    held: Option<u64>,
    /// The last time it said "later".
    last_off: Option<u64>,
    over: bool,
    n: Tally,
    /// What was done, for a run that breaks the rule.
    did: Vec<String>,
}

impl Run {
    fn new(seed: u64) -> Self {
        let opts = Opts {
            ts: true,
            ..Opts::PLAIN
        };
        let (mut a, mut b) = pair(opts, seed as u32);
        assert_eq!(row_send(&mut b, 0, &[1]), Ok(1));
        let like = drain(&mut b, 1).remove(0);
        let _ = a.take(&B_TO_A, &like, Syns::Taken, 0, 1, 0);
        let acked = drain(&mut a, 301);
        let last = acked.last().expect("the ACK of the first octet");
        let at = stamp_at(&like);
        Self {
            now: 301,
            draw: seed * 0x9e37_79b9 + 1,
            next: seq_of(&like).wrapping_add(1),
            recent: u32::from_be_bytes([like[at], like[at + 1], like[at + 2], like[at + 3]]),
            sent_to: seq_of(last),
            acked: ack_of(last),
            paced: None,
            waits: Vec::new(),
            held: None,
            last_off: None,
            over: false,
            n: Tally::new(),
            did: Vec::new(),
            a,
            like,
        }
    }

    fn count(&mut self, what: &str) {
        *self.n.entry(what.to_owned()).or_default() += 1;
    }

    /// A segment of the peer with the timestamp `value`.
    fn peer(&mut self, seq: u32, text: &[u8], flags: u8, value: u32) {
        let mut s = text_at(&B_TO_A, &self.like, seq, text);
        let at = stamp_at(&s);
        s[at..at + 4].copy_from_slice(&value.to_be_bytes());
        s[8..12].copy_from_slice(&self.sent_to.to_be_bytes());
        s[13] = flags;
        fix(&B_TO_A, &mut s);
        let _ = self.a.take(&B_TO_A, &s, Syns::Taken, 0, self.now, 0);
        self.did.push(format!(
            "{} took {seq} {flags:#x} {} octets, TSval {value}, now {:?}",
            self.now,
            text.len(),
            self.a.row_state(0)
        ));
        self.ended();
    }

    /// An empty segment at RCV.NXT with a newer timestamp. TS.Recent takes it
    /// if SEG.SEQ <= Last.ACK.sent (RFC 7323 section 4.3, (2)).
    fn newer(&mut self, flags: u8) {
        let value = self.recent.wrapping_add(1);
        self.peer(self.next, &[], flags, value);
        if self.next == self.acked {
            self.recent = value;
        } else {
            self.count("TS.Recent stays: the ACK is still to go");
        }
    }

    /// The answers that are due are over with the connection.
    fn ended(&mut self) {
        if self.over || self.a.row_state(0).is_some() {
            return;
        }
        self.over = true;
        for w in std::mem::take(&mut self.waits) {
            self.in_time(&w, "ended");
        }
    }

    /// The rule: less than 500 ms, unless the layer below put it off then.
    fn in_time(&mut self, w: &Waits, what: &str) {
        let late = self.now - w.at;
        let excused = w.put_off.iter().any(|t| *t < w.at + LATE);
        assert!(
            late < LATE || excused,
            "{what} after {late} ms: {w:?}: {:#?}",
            &self.did[self.did.len().saturating_sub(30)..]
        );
        let how = match (w.put_off.is_empty(), late < LATE) {
            (true, _) => "never put off",
            (false, true) => "put off, still in time",
            (false, false) => "put off, 500 ms or more late",
        };
        let large = if w.too_large {
            ", refused as too large first"
        } else {
            ""
        };
        self.count(&format!("{what}, {how}{large}"));
    }

    /// TCP is asked for one segment; whether it had one that went.
    fn ask(&mut self) -> bool {
        let Some(header) = self.a.prepare(self.now) else {
            self.ended();
            // The kept fact: an answer due goes with the next segment asked
            // for, except while the layer below holds the connection back.
            assert!(
                self.waits.is_empty() || self.held == Some(self.now),
                "nothing to send at {}, but {:?}: {:#?}",
                self.now,
                self.waits,
                &self.did[self.did.len().saturating_sub(30)..]
            );
            if !self.waits.is_empty() {
                self.count("asked while it is held back: nothing goes");
            }
            return false;
        };
        self.held = None;
        match below(&mut self.draw, 10) {
            0..=2 => {
                self.a.deferred(self.now);
                self.did.push(format!("{} put off", self.now));
                self.held = Some(self.now);
                self.last_off = self.held;
                let now = self.now;
                for w in &mut self.waits {
                    w.put_off.push(now);
                }
                if below(&mut self.draw, 3) == 0 {
                    self.a.unblocked();
                    self.did.push(format!("{} goes on", self.now));
                    self.held = None;
                    self.count("the layer below goes on at once");
                }
                return true;
            }
            3 if header.len > 600 => {
                self.a.unsent(self.now, SendRefusal::TooLarge(556));
                self.did
                    .push(format!("{} too large: {}", self.now, header.len));
                for w in &mut self.waits {
                    w.too_large = true;
                }
                return true;
            }
            _ => {}
        }
        self.went(header.len);
        self.ended();
        true
    }

    /// The segment TCP had goes.
    fn went(&mut self, len: usize) {
        let mut s = vec![0u8; len];
        self.a.emit(self.now, &mut s);
        self.did.push(format!(
            "{} sent {} {:#x} {} octets, ACK {}",
            self.now,
            seq_of(&s),
            flags_of(&s),
            text_len(&s),
            ack_of(&s)
        ));
        let end = seq_of(&s)
            .wrapping_add(text_len(&s) as u32)
            .wrapping_add(u32::from(flags_of(&s) & (F_SYN | F_FIN) != 0));
        if (end.wrapping_sub(self.sent_to) as i32) > 0 {
            self.sent_to = end;
        }
        if flags_of(&s) & (F_ACK | F_RST) == F_ACK {
            let kind = if text_len(&s) > 0 {
                "answered by text"
            } else {
                "answered by an ACK"
            };
            assert_eq!(ack_of(&s), self.next, "all octets received in order");
            self.acked = ack_of(&s);
            for w in std::mem::take(&mut self.waits) {
                self.in_time(&w, kind);
            }
        }
    }

    /// Time moves on to `to`; TCP is asked when it wants to be.
    fn until(&mut self, to: u64) {
        loop {
            let wake = self.a.wake().max(self.now);
            if wake > to {
                break;
            }
            self.now = wake;
            while self.ask() {}
            if self.a.wake() <= self.now {
                if self.now == to {
                    break;
                }
                self.now += 1;
            }
        }
        self.now = to;
        self.did
            .push(format!("{to} waited, wake {}", self.a.wake()));
    }

    fn refused(&mut self) {
        let old = self
            .recent
            .wrapping_sub([1, 700, (1 << 31) - 1][below(&mut self.draw, 3) as usize]);
        let (seq, text): (u32, &[u8]) = match below(&mut self.draw, 4) {
            0 => (self.next, &[7]),
            1 => (self.next, &[]),
            2 => (self.next.wrapping_sub(1), &[]),
            _ => (self.next.wrapping_add(1 << 20), &[7]),
        };
        let state = self.a.row_state(0);
        let held = text.is_empty() && self.paced.is_some_and(|t| self.now - t < PACE);
        self.peer(seq, text, F_ACK, old);
        assert_eq!(
            self.a.row_state(0),
            state,
            "a refused segment changes nothing"
        );
        self.count(&format!("refused in {:?}", state.expect("a connection")));
        if held {
            self.count("paced");
            return;
        }
        if text.is_empty() {
            self.paced = Some(self.now);
        }
        if self.a.wake() > self.now {
            let what = if self.held == Some(self.now) {
                "an answer is due, and wake names a later time: held back"
            } else {
                assert_eq!(
                    self.last_off,
                    Some(self.now),
                    "an answer is due and wake is late"
                );
                "an answer is due, and wake names a later time: a segment went since"
            };
            self.count(what);
        }
        self.waits.push(Waits {
            at: self.now,
            // Put off earlier in this millisecond counts too.
            put_off: self
                .last_off
                .filter(|t| *t == self.now)
                .into_iter()
                .collect(),
            too_large: false,
        });
    }

    fn step(&mut self) {
        match below(&mut self.draw, 20) {
            0..=6 => self.refused(),
            7..=11 => {
                let more = [0, 1, 40, 200, 499, 500, 1_000][below(&mut self.draw, 7) as usize];
                self.until(self.now + more);
            }
            12..=14 => {
                let count = [1, 400, 1_400][below(&mut self.draw, 3) as usize];
                let _ = row_send(&mut self.a, 0, &vec![5; count]);
            }
            15..=16 => {
                self.newer(F_ACK);
            }
            17 => {
                self.a.unblocked();
                self.did.push(format!("{} goes on", self.now));
                self.held = None;
            }
            18 if below(&mut self.draw, 8) == 0 => {
                let name = TcpName {
                    row: 0,
                    generation: self.a.rows[0].generation,
                };
                let _ = self.a.host_call(self.now, TcpHostCall::Close { name });
                self.ended();
            }
            19 if below(&mut self.draw, 40) == 0 => {
                self.peer(self.next, &[], F_RST | F_ACK, self.recent);
            }
            19 if below(&mut self.draw, 10) == 0 => {
                let peer_open = matches!(
                    self.a.row_state(0),
                    Some(TcpState::Established | TcpState::FinWait1 | TcpState::FinWait2)
                );
                if peer_open {
                    self.newer(F_FIN | F_ACK);
                    self.next = self.next.wrapping_add(1);
                }
            }
            _ => while self.ask() {},
        }
    }
}

const ARMS: [&str; 12] = [
    "paced",
    "answered by an ACK, never put off",
    "answered by text, never put off",
    "answered by an ACK, put off, still in time",
    "answered by an ACK, put off, 500 ms or more late",
    "answered by text, never put off, refused as too large first",
    "ended, never put off",
    "ended, put off, still in time",
    "asked while it is held back: nothing goes",
    "the layer below goes on at once",
    "refused in Established",
    "refused in TimeWait",
];

#[test]
fn an_answer_goes_with_the_next_segment_the_layer_below_lets_go() {
    let mut tally = Tally::new();
    for seed in 1..=3_000u64 {
        let mut run = Run::new(seed);
        for _ in 0..300 {
            run.step();
            if run.over {
                break;
            }
        }
        for (what, count) in run.n {
            *tally.entry(what).or_default() += count;
        }
    }
    for (what, count) in &tally {
        println!("{count:>8} {what}");
    }
    for arm in ARMS {
        assert!(tally.contains_key(arm), "no run reached {arm:?}");
    }
}

/// ACKs owed at different RCV.NXT are all answered by the one segment that
/// goes next, an ACK or our text (RFC 9293 section 3.10.7.4, MUST-58).
#[test]
fn one_segment_answers_every_ack_owed() {
    for ours in [false, true] {
        let mut run = Run::new(1);
        let mut owed = Vec::new();
        for text in [&[7; 100][..], &[8; 300], &[9; 1]] {
            run.peer(run.next, &[7], F_ACK, run.recent.wrapping_sub(1));
            owed.push(run.next);
            run.peer(run.next, text, F_ACK, run.recent);
            run.next = run.next.wrapping_add(text.len() as u32);
            owed.push(run.next);
        }
        assert_eq!(owed.len(), 6);
        assert!(
            owed.first() != owed.last(),
            "RCV.NXT moved while ACKs were owed"
        );
        if ours {
            assert_eq!(row_send(&mut run.a, 0, &[5; 40]), Ok(40));
        }
        let sent = drain(&mut run.a, run.now);
        assert_eq!(sent.len(), 1, "one segment, our text: {ours}");
        assert_eq!(text_len(&sent[0]) > 0, ours);
        assert_eq!(flags_of(&sent[0]) & (F_ACK | F_RST), F_ACK);
        for n in owed {
            let past = ack_of(&sent[0]).wrapping_sub(n) as i32;
            assert!(
                past >= 0,
                "the ACK owed at {n} is not answered by {}",
                ack_of(&sent[0])
            );
        }
        assert_eq!(ack_of(&sent[0]), run.next);
    }
}
