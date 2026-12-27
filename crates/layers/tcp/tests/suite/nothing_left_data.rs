//! Data that may go (RFC 9293 section 3.8.6.2.1) has gone once `prepare` answers
//! none, or waits for the layer below, or is one of the cases of [`Left`]. One host
//! is driven at random through the calls a stack makes. The peer is written by
//! hand, and what the rules read (SND.UNA, SND.NXT, SND.WND, the queued octets)
//! comes from the segments alone.

use super::nothing_left::{PEER_ISS, arrive, arrive_bytes, dial};
use crate::common::{
    B_TO_A, F_ACK, F_ECE, F_FIN, F_SYN, Host, Opens as _, bytes_of, checksum, flags_of, made,
    prepare, pull, seq_of, text_len,
};
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState};
use fictionet_layer_tcp::Bound;
use fictionet_proto_tcp::segment::{Outgoing, Summary, Timestamps};

/// The octets of the send buffer.
const BYTES: usize = 1 << 16;

/// Why data that may go by one of the three rules is still there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Left {
    /// The layer below put the segment off.
    PutOff,
    /// No right edge the peer offered is ahead of SND.UNA: an older segment acknowledged data
    /// and left SND.WND as it was, and "the initial transmission MUST be within the window
    /// announced by the most recent <ACK>" (RFC 7323 section 2.4).
    OlderAck,
    /// RFC 3168 section 6.1.2: after an ECN-Echo at a congestion window of one
    /// segment, new data waits for the retransmission timer.
    EcnHold,
    /// RFC 7323 section 5.4: under 2^31 octets in one millisecond with Timestamps.
    StampLimit,
}

const CASES: [Left; 4] = [
    Left::PutOff,
    Left::OlderAck,
    Left::EcnHold,
    Left::StampLimit,
];

pub(super) struct Run {
    pub(super) a: Host,
    pub(super) name: TcpName,
    pub(super) now: u64,
    pub(super) draw: u64,
    pub(super) options: Summary,
    /// The MSS option of the peer.
    pub(super) mss: u64,
    pub(super) shift: u8,
    pub(super) una: u32,
    pub(super) next: u32,
    pub(super) queued: u64,
    /// SND.WND of RFC 9293 section 3.10.7.4.
    pub(super) window: u64,
    /// The octets from SND.UNA to the highest right edge the peer offered.
    pub(super) ahead: u64,
    pub(super) most: u64,
    pub(super) wl1: u32,
    pub(super) wl2: u32,
    /// An ECN-Echo came, and no new data went since.
    pub(super) echoed: bool,
    /// The octets sent at `now`.
    pub(super) at_once: u64,
}

impl Run {
    /// A number below `n` (xorshift64).
    pub(super) const fn below(&mut self, n: u64) -> u64 {
        self.draw ^= self.draw << 13;
        self.draw ^= self.draw >> 7;
        self.draw ^= self.draw << 17;
        self.draw % n
    }

    /// The dialled connection `name` before its SYN.
    const fn idle(a: Host, name: TcpName) -> Self {
        Self {
            a,
            name,
            now: 1,
            draw: 1,
            options: Summary::absent(),
            mss: 536,
            shift: 0,
            una: 0,
            next: 0,
            queued: 0,
            window: 0,
            ahead: 0,
            most: 0,
            wl1: PEER_ISS,
            wl2: 0,
            echoed: false,
            at_once: 0,
        }
    }

    /// The handshake, its options and its window by `seed`.
    pub(super) fn new(seed: u32, stamps: bool, shift: u8, window: Option<u16>) -> Self {
        let mut a = made(BYTES, seed);
        let name = dial(&mut a, 1);
        let mut run = Self::idle(a, name);
        run.draw = u64::from(seed) * 0x9e37_79b9 + 0x5851_f42d;
        run.shift = shift;
        if stamps {
            run.options.timestamps = Some(Timestamps { value: 1, echo: 0 });
        }
        let cubic = run.below(2) == 0;
        let nagle = run.below(2) == 0;
        for setting in [
            TcpSetting::Ecn(true),
            TcpSetting::Timestamps(stamps),
            TcpSetting::Cubic(cubic),
            TcpSetting::Nagle(nagle),
        ] {
            let set = TcpHostCall::Set { name, setting };
            assert_eq!(run.a.host_call(1, set), TcpHostAnswer::Taken);
        }
        run.pull().expect("the SYN");
        run.una = run.next;
        run.wl2 = run.next;
        let mut syn = run.options;
        if shift > 0 {
            syn.window_scale = Some(shift);
        }
        if run.below(3) > 0 {
            let mss = [100, 536, 1460][run.below(3) as usize];
            syn.mss = Some(mss);
            run.mss = u64::from(mss);
        }
        let window = window.unwrap_or_else(|| run.some_window());
        let out = Self::segment(PEER_ISS, run.next, F_SYN | F_ECE, window, syn);
        arrive(&mut run.a, run.now, &out, &[]);
        run.window = u64::from(window);
        run.ahead = run.window;
        run.most = run.window;
        run
    }

    const fn segment(seq: u32, ack: u32, flags: u8, window: u16, options: Summary) -> Outgoing {
        Outgoing {
            source_port: 80,
            destination_port: 10_000,
            sequence: seq,
            acknowledgment: ack,
            flags: flags | F_ACK,
            window,
            urgent: 0,
            options,
        }
    }

    const fn some_window(&mut self) -> u16 {
        match self.below(5) {
            0 => 0,
            1 => self.below(600) as u16,
            2 => self.below(3_000) as u16,
            _ => 60_000,
        }
    }

    /// An ACK of the peer. One with `ahead` has a later sequence number, so the ones
    /// after it bring no newer window (RFC 9293 section 3.10.7.4).
    pub(super) fn acked(&mut self, ack: u32, ahead: bool, echo: bool, window: u16) {
        let seq = PEER_ISS + 1 + if ahead { 50 } else { 0 };
        let flags = if echo { F_ECE } else { 0 };
        let out = Self::segment(seq, ack, flags, window, self.options);
        arrive(&mut self.a, self.now, &out, &[]);
        let took = u64::from(ack.wrapping_sub(self.una));
        let newer = seq > self.wl1 || (seq == self.wl1 && ack.wrapping_sub(self.wl2) < 1 << 31);
        if newer {
            self.window = u64::from(window) << self.shift;
            (self.wl1, self.wl2) = (seq, ack);
        }
        let offered = u64::from(window) << self.shift;
        self.ahead = self.ahead.saturating_sub(took).max(offered);
        // The largest window counts one that is not taken for SND.WND too.
        self.most = self.most.max(offered);
        self.una = ack;
        self.echoed |= echo;
    }

    pub(super) fn send(&mut self, count: u64) {
        let count =
            count.min(BYTES as u64 - self.queued - u64::from(self.next.wrapping_sub(self.una)));
        let send = TcpHostCall::SendWritten {
            name: self.name,
            count: count as usize,
            urgent: false,
        };
        assert_eq!(self.a.host_call(self.now, send), TcpHostAnswer::Taken);
        self.queued += count;
    }

    /// The next segment the host sends.
    pub(super) fn pull(&mut self) -> Option<()> {
        let mut out = [0u8; 2048];
        let (len, _) = pull(&mut self.a, &mut out, self.now)?;
        let out = &out[..len];
        let text = text_len(out) as u32;
        let mark = u32::from(flags_of(out) & (F_SYN | F_FIN) != 0);
        let end = seq_of(out).wrapping_add(text).wrapping_add(mark);
        self.at_once += u64::from(text);
        let new = end.wrapping_sub(self.next);
        if self.next == 0 || (0 < new && new < 1 << 31) {
            if text > 0 {
                let sent = u64::from(end.wrapping_sub(self.una));
                assert!(
                    sent <= self.ahead || (sent == 1 && self.ahead == 0),
                    "{sent} octets past SND.UNA, the highest edge is {} ahead",
                    self.ahead
                );
                self.queued -= u64::from(new.saturating_sub(mark));
                self.echoed = false;
            }
            self.next = end;
        }
        Some(())
    }

    /// Pulls until `prepare` answers none; the layer below puts off one in `one_in`.
    fn poll(&mut self, one_in: u64) {
        loop {
            if self.below(one_in) == 0 {
                if prepare(&mut self.a, self.now).is_none() {
                    return;
                }
                Layer::deferred(&mut self.a, self.now);
            } else if self.pull().is_none() {
                return;
            }
        }
    }

    pub(super) fn later(&mut self, now: u64) {
        self.now = now;
        self.at_once = 0;
    }

    /// The rules of RFC 9293 section 3.8.6.2.1 that let data go with the window
    /// `window`, when nothing is in flight. Into a window of zero nothing may go at once
    /// (section 3.8.6.1).
    pub(super) fn rules(&self, window: u64) -> [bool; 3] {
        let least = self.queued.min(window);
        let waits = window > 0 && self.queued > 0 && self.una == self.next;
        [
            waits && self.mss <= least,
            waits && self.queued <= window,
            waits && self.most <= 2 * least,
        ]
    }

    /// After a `prepare` with no segment: why data that may go is still there.
    fn left(&self) -> Option<Left> {
        if !self.rules(self.window).contains(&true) {
            return None;
        }
        Some(if self.a.waits_below() {
            Left::PutOff
        } else if self.ahead == 0 {
            Left::OlderAck
        } else if self.echoed {
            Left::EcnHold
        } else if self.options.timestamps.is_some() && self.at_once == (1 << 31) - 1 {
            Left::StampLimit
        } else {
            panic!(
                "data that may go is left at {}: {} octets, window {}",
                self.now, self.queued, self.window
            )
        })
    }

    fn open(&self) -> bool {
        self.a.status(self.name).map(|s| s.state) == Some(TcpState::Established)
    }

    pub(super) fn step(&mut self) {
        match self.below(8) {
            0..=2 => {
                let most = if self.below(3) == 0 { 6_000 } else { 120 };
                let count = self.below(most);
                self.send(count);
            }
            3..=5 => {
                let sent = u64::from(self.next.wrapping_sub(self.una));
                let part = if self.below(3) == 0 {
                    self.below(sent + 1)
                } else {
                    sent
                };
                let ahead = self.below(6) == 0;
                let echo = self.below(3) == 0;
                let window = self.some_window();
                self.acked(self.una.wrapping_add(part as u32), ahead, echo, window);
            }
            6 => {
                let by = [1, 50, 1_000][self.below(3) as usize];
                self.later(self.now + by);
            }
            _ => {
                let wake = Layer::wake(&self.a);
                if self.now < wake && wake < self.now + 100_000 {
                    self.later(wake);
                }
            }
        }
    }
}

/// Each rule lets data go, and each case of [`Left`] is met.
#[test]
fn data_that_may_go_goes_or_has_a_named_reason() {
    let mut met = [0; CASES.len()];
    let mut went = [0; 3];
    for seed in 1..=3_000 {
        let shift = (seed % 4) as u8;
        let mut run = Run::new(seed, seed % 2 == 0, shift, None);
        for _ in 0..100 {
            run.poll(10);
            if !run.open() {
                break;
            }
            if let Some(why) = run.left() {
                met[CASES.iter().position(|c| *c == why).expect("a case")] += 1;
            }
            run.step();
            // The data a call lets go is asked for before the next one.
            for (n, rule) in went.iter_mut().zip(run.rules(run.window)) {
                *n += usize::from(rule && run.ahead > 0);
            }
        }
    }
    let mut run = Run::new(1, true, 8, Some(60_000));
    while run.at_once < (1 << 31) - 1 {
        run.send(BYTES as u64);
        run.poll(u64::MAX);
        run.acked(run.next, false, false, 60_000);
    }
    run.send(500);
    run.poll(u64::MAX);
    assert_eq!(run.left(), Some(Left::StampLimit));
    met[3] += 1;
    println!("{met:?} {went:?}");
    assert!(met.iter().chain(&went).all(|n| *n > 0), "{met:?} {went:?}");
}

/// A SYN of the peer with `flags` and the options `options`, which are written
/// here since an encoder never repeats one.
fn syn_with(ack: u32, flags: u8, window: u16, options: &[u8]) -> Vec<u8> {
    let out = Outgoing {
        source_port: 80,
        destination_port: 10_000,
        sequence: PEER_ISS,
        acknowledgment: ack,
        flags: F_SYN | flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let mut bytes = bytes_of(&B_TO_A, &out, &[]);
    bytes.extend_from_slice(options);
    bytes[12] = ((bytes.len() / 4) as u8) << 4;
    bytes[16..18].fill(0);
    let sum = checksum(&B_TO_A, &bytes);
    bytes[16..18].copy_from_slice(&sum.to_be_bytes());
    bytes
}

/// The host dials, `syns` answer it, 700 octets are sent with a window field of
/// 600 after one of 2,000, and `prepare` answers none. Gives the octets left.
fn left_after(syns: &[(u8, &[u8])]) -> u64 {
    let mut a = made(BYTES, 7);
    let name = dial(&mut a, 1);
    let mut run = Run::idle(a, name);
    run.pull().expect("the SYN");
    for (flags, options) in syns {
        let ack = if flags & F_ACK == 0 { 0 } else { run.next };
        arrive_bytes(&mut run.a, 1, &syn_with(ack, *flags, 2_000, options));
        run.poll(u64::MAX);
    }
    run.una = run.next;
    run.ahead = 2_000;
    run.acked(run.next, false, false, 600);
    assert!(run.open());
    run.send(700);
    run.poll(u64::MAX);
    assert!(!run.a.waits_below());
    run.queued
}

/// The RFCs do not say which of two values counts when the peer gives both in its
/// SYNs, and the host takes one. By the other, a rule lets the 700 octets go: an
/// MSS of 500 fits the window of 600, and a scaled window holds them all.
#[test]
fn data_that_only_the_other_value_of_the_peer_lets_go_is_left() {
    const MSS: [&[u8]; 2] = [&[2, 4, 3, 232, 2, 4, 1, 244], &[2, 4, 1, 244, 2, 4, 3, 232]];
    const SCALE: [&[u8]; 2] = [
        &[2, 4, 3, 232, 3, 3, 0, 3, 3, 8, 1, 1],
        &[2, 4, 3, 232, 3, 3, 8, 3, 3, 0, 1, 1],
    ];
    for options in [MSS, SCALE] {
        let left = options.map(|both| left_after(&[(F_ACK, both)]));
        println!("{left:?}");
        assert!(left.contains(&700), "{left:?}");
    }
    // Crossed SYNs: the first has a scale of 0, the SYN,ACK one of 8.
    let first: &[u8] = &[2, 4, 3, 232, 3, 3, 0, 1];
    let second: &[u8] = &[2, 4, 3, 232, 3, 3, 8, 1];
    let left = [[first, second], [second, first]].map(|[x, y]| left_after(&[(0, x), (F_ACK, y)]));
    println!("{left:?}");
    assert!(left.contains(&700), "{left:?}");
}

/// The octets of RFC 7323 section 5.4 are counted for each millisecond, so data asked
/// for in a full millisecond goes at the first poll of a later one.
#[test]
fn data_goes_in_the_millisecond_after_a_full_one() {
    let mut run = Run::new(1, true, 8, Some(60_000));
    while run.at_once < (1 << 31) - 1 {
        run.send(((1 << 31) - 1 - run.at_once).min(BYTES as u64));
        run.poll(u64::MAX);
        run.acked(run.next, false, false, 60_000);
    }
    run.send(500);
    run.later(run.now + 5);
    run.poll(u64::MAX);
    println!(
        "at {}: {} octets left, wake {}",
        run.now,
        run.queued,
        Layer::wake(&run.a)
    );
    assert_ne!(run.una, run.next, "nothing went");
}

/// An old segment acknowledges what is in flight and leaves SND.WND as it was (RFC 9293
/// section 3.10.7.4). The peer offered a higher edge before, so data goes with SND.WND.
#[test]
fn data_goes_with_the_window_an_old_ack_leaves() {
    let mut run = Run::new(1, false, 0, Some(60_000));
    run.poll(u64::MAX);
    run.later(20);
    run.send(1_072);
    run.poll(u64::MAX);
    assert_eq!(run.queued, 0);
    run.acked(run.una, true, false, 1_300);
    run.acked(run.next, false, false, 1_300);
    run.send(1_000);
    run.poll(u64::MAX);
    assert_ne!(run.una, run.next, "nothing went");
}

/// The window of the peer's SYN offers no right edge to a passive open: SND.UNA is not chosen yet.
/// Data past the edge its ACKs offered waits (RFC 7323 section 2.4), and a wide SYN changes nothing.
#[test]
fn the_window_of_a_syn_offers_no_edge_before_our_iss() {
    // Its ISS is 15,225, below the window of the SYN.
    let mut a = made(BYTES, 40_292);
    let name = a.listen(0, 10_000, Bound::Any).expect("a free place");
    let syn = Outgoing {
        flags: F_SYN,
        ..Run::segment(PEER_ISS, 0, 0, 60_000, Summary::absent())
    };
    arrive(&mut a, 1, &syn, &[]);
    let mut run = Run::idle(a, name);
    run.pull().expect("the SYN,ACK");
    assert_eq!(run.next, 15_226);
    run.una = run.next;
    run.acked(run.next, false, false, 536);
    assert!(run.open());
    run.send(536);
    run.poll(u64::MAX);
    assert_eq!(run.queued, 0);
    run.acked(run.una, true, false, 536);
    run.acked(run.next, false, false, 0);
    assert_eq!(run.ahead, 0);
    run.send(536);
    run.poll(u64::MAX);
    assert_eq!(run.queued, 536);
}

/// A connection whose SYNs agree on a segment of 536 octets, with `segments` of them in flight in
/// a window of `window` octets. The next ACKs without `ahead` bring no newer window.
fn in_flight(segments: u32, window: u16) -> Run {
    let mut run = (1..1000)
        .map(|seed| Run::new(seed, false, 0, Some(536)))
        .find(|run| run.mss == 536)
        .expect("a seed");
    run.poll(u64::MAX);
    run.later(20);
    run.acked(run.next, true, false, window);
    run.send(u64::from(segments) * 536);
    run.poll(u64::MAX);
    assert_eq!(run.next.wrapping_sub(run.una), segments * 536);
    run
}

/// New text goes up to SND.UNA + SND.WND (RFC 9293 section 3.10.7.4) and up to the highest right
/// edge offered (RFC 7323 section 2.4), whichever is nearer: the last octet before it goes, and
/// none after it. An old segment acknowledges two or three of the three segments in flight and
/// offers 0 to 5 more.
#[test]
fn new_text_goes_up_to_the_window_and_the_highest_edge_and_no_further() {
    for acked in [2, 3] {
        for offered in 0..=5 {
            let mut run = in_flight(3, 3 * 536);
            let ack = run.una + acked * 536;
            run.acked(ack, false, false, offered * 536);
            let edge = u32::from(offered).max(3 - acked);
            run.send(20 * 536);
            run.poll(u64::MAX);
            assert_eq!(
                run.next.wrapping_sub(run.una),
                edge.min(3) * 536,
                "acknowledged {acked}, offered {offered}"
            );
        }
    }
}

/// A shortened usable window cannot release a short segment while text is unacknowledged.
#[test]
fn nagle_holds_text_when_the_right_edge_cannot_fit_a_segment() {
    let mut run = (1..1000)
        .map(|seed| Run::new(seed, false, 0, Some(1_000)))
        .find(|run| run.mss == 536)
        .expect("a connection with the default MSS");
    let setting = TcpHostCall::Set {
        name: run.name,
        setting: TcpSetting::Nagle(true),
    };
    assert_eq!(run.a.host_call(run.now, setting), TcpHostAnswer::Taken);
    run.poll(u64::MAX);
    run.later(20);
    let start = run.next;
    run.acked(start, true, false, 1_000);
    run.send(500);
    run.poll(u64::MAX);
    assert_eq!(run.next.wrapping_sub(start), 500);

    // This older ACK acknowledges 400 octets without moving the right edge.
    run.acked(start.wrapping_add(400), false, false, 0);
    let next = run.next;
    run.send(536);
    run.poll(u64::MAX);
    assert_eq!(
        run.next, next,
        "the right edge leaves room for only 500 octets"
    );
    assert_eq!(run.queued, 536);

    run.acked(next, true, false, 1_000);
    run.poll(u64::MAX);
    assert_eq!(run.next.wrapping_sub(next), 536);
    assert_eq!(run.queued, 0);
}

/// Text sent before goes again only by what is left of the last window taken: the peer took its
/// right edge back to 636 octets, and an old segment acknowledges 536 of them.
#[test]
fn text_goes_again_up_to_what_is_left_of_the_last_window() {
    let mut run = in_flight(3, 3 * 536);
    run.acked(run.una, true, false, 636);
    run.acked(run.una + 536, false, false, 0);
    run.poll(u64::MAX);
    run.later(Layer::wake(&run.a));
    let mut again = Vec::new();
    let mut out = [0u8; 2048];
    while let Some((len, _)) = pull(&mut run.a, &mut out, run.now) {
        again.push((
            seq_of(&out[..len]).wrapping_sub(run.una),
            text_len(&out[..len]),
        ));
    }
    assert_eq!(again, [(0, 100)]);
}
