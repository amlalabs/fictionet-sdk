//! Whose fault a wrong octet is, by the segments that were delivered.

use std::collections::BTreeMap;

use fictionet_difftest::app::Mode;
use fictionet_difftest::link::Direction;
use fictionet_difftest::run::{self, Outcome, SimPeer};
use fictionet_difftest::scenarios::{self, Scenario, peer_host, subject_host};
use fictionet_difftest::suite::{Pairing, cell, closing};
use fictionet_difftest::wire::{Segment, Tcp, build_tcp4, flag};

use super::last_line::{broken_by, options};
use super::planted::{Fault, Planted, Sound, tcp};

/// Changes the first octets of a segment's text. The checksum stays right:
/// two of the words it sums change places.
fn spoil(frame: &mut [u8]) {
    if let Some(t) = tcp(frame).filter(|t| t.payload.len() >= 4) {
        let text = frame.len() - t.payload.len();
        frame[text..text + 4].rotate_left(2);
    }
}

/// Takes other octets than came.
struct HearsWrong;

impl Fault for HearsWrong {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        spoil(frame);
    }
}

/// Sends a spoiled copy ahead of each segment.
struct SaysTwice;

impl Fault for SaysTwice {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in std::mem::take(sent) {
            let mut first = frame.clone();
            spoil(&mut first);
            sent.extend([first, frame]);
        }
    }
}

/// Sends, once, eight octets 0 at `ahead` past the start of the text: with
/// the first text, or (`is_late`) when the first text is acknowledged.
struct SaysZeros {
    ahead: u32,
    is_late: bool,
    first: Option<(Vec<u8>, Tcp)>,
    is_acked: bool,
}

impl SaysZeros {
    const fn new(ahead: u32, is_late: bool) -> Self {
        Self {
            ahead,
            is_late,
            first: None,
            is_acked: false,
        }
    }
}

impl Fault for SaysZeros {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        if let (Some(heard), Some((_, first))) = (tcp(frame), &self.first) {
            self.is_acked |= heard.ack.wrapping_sub(first.seq) as usize >= first.payload.len();
        }
    }
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        if self.first.is_none() {
            let mut texts = sent.iter().filter_map(|f| Some((f.clone(), tcp(f)?)));
            self.first = texts.find(|(_, t)| !t.payload.is_empty());
        }
        if let Some((frame, t)) = self.first.take_if(|_| self.is_acked || !self.is_late) {
            let six = |at: usize| frame[at..at + 6].try_into().unwrap();
            let four = |at: usize| frame[at..at + 4].try_into().unwrap();
            let zeros = Segment {
                sport: t.sport,
                dport: t.dport,
                seq: t.seq.wrapping_add(self.ahead),
                ack: t.ack,
                flags: flag::ACK,
                window: t.window,
                payload: vec![0; 8],
                ..Segment::default()
            };
            sent.push(build_tcp4((six(6), six(0)), four(26), four(30), &zeros));
        }
    }
}

/// Takes every segment, whatever its window and what it acknowledged, and
/// hands on for each number the first octet that came, or the last.
struct TakesAll {
    is_first_kept: bool,
    octets: BTreeMap<u32, u8>,
    next: u32,
}

impl TakesAll {
    const fn new(is_first_kept: bool) -> Self {
        Self {
            is_first_kept,
            octets: BTreeMap::new(),
            next: 0,
        }
    }
}

impl Fault for TakesAll {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        let Some(t) = tcp(frame) else { return };
        if t.has(flag::SYN) {
            self.next = t.seq.wrapping_add(1);
        }
        for (k, octet) in (0..).zip(t.payload) {
            let kept = self.octets.entry(t.seq.wrapping_add(k)).or_insert(octet);
            if !self.is_first_kept {
                *kept = octet;
            }
        }
    }
    fn hands(&mut self, octets: &mut [u8]) {
        for octet in octets {
            *octet = self.octets[&self.next];
            self.next = self.next.wrapping_add(1);
        }
    }
}

fn scenario(name: &str) -> Scenario {
    let mut all = scenarios::all().into_iter();
    all.find(|s| s.name == name).unwrap()
}

/// Runs `scenario` to `limit_ms`, the stack under test with `subject` planted
/// and the peer with `peer`. The peer's application expects the octets of its
/// seed plus `seed`.
fn ran(
    scenario: &Scenario,
    pairing: Pairing,
    (limit_ms, seed): (u64, u64),
    subject: impl Fault,
    peer: impl Fault + 'static,
) -> Outcome {
    let turns = options(1).turns;
    let mut subject = Planted {
        stack: pairing.subject().make(&subject_host(1), &turns),
        fault: subject,
    };
    let mut peer = SimPeer::new(Box::new(Planted {
        stack: pairing.peer().make(&peer_host(1), &turns),
        fault: peer,
    }));
    let mut plan = scenario.plan_round(0, 1, 0);
    plan.limit_ms = limit_ms;
    plan.peer.seed += seed;
    run::run(&plan, &mut subject, &mut peer)
}

/// The whole run, and one that ends at its limit.
const LIMITS_MS: [u64; 2] = [20_000, 5];

#[test]
fn an_octet_that_no_segment_carried_is_fictionets_whatever_the_other_stack_broke() {
    let bulk = scenario("bulk-out");
    for limit_ms in LIMITS_MS {
        let mut outcome = ran(&bulk, Pairing::SmolOurs, (limit_ms, 0), Sound, HearsWrong);
        let broken = broken_by(&[Direction::Out]).violations;
        outcome.violations.extend(broken);
        let c = cell(&bulk, Pairing::SmolOurs, &outcome, &options(1));
        assert!(!closing(std::slice::from_ref(&c), &[]).1, "{limit_ms} ms");
        assert!(c.peer_violations.iter().any(|v| v.rule == "wrong-octet"));
        assert_eq!(c.unsettled, [""; 0]);
    }
}

/// smoltcp sends other octets than Fictionet's application expects.
#[test]
fn a_wrong_octet_that_a_segment_carried_is_not_fictionets() {
    let bulk = scenario("bulk-out");
    for limit_ms in LIMITS_MS {
        let outcome = ran(&bulk, Pairing::SmolOurs, (limit_ms, 1), Sound, Sound);
        let c = cell(&bulk, Pairing::SmolOurs, &outcome, &options(1));
        assert!(closing(std::slice::from_ref(&c), &[]).1, "{limit_ms} ms");
        assert!(c.violations.iter().any(|v| v.rule == "wrong-octet-sent"));
        let read = "peer read a wrong octet at offset 0";
        assert!(!c.unsettled.iter().any(|u| u == read));
    }
}

#[test]
fn two_segments_with_different_octets_under_one_number_are_both_named() {
    let bulk = scenario("bulk-in");
    let outcome = ran(&bulk, Pairing::OursSmol, (20_000, 0), Sound, SaysTwice);
    let mut said = outcome.violations.iter();
    let said = said.find(|v| v.rule == "wrong-octet-sent").unwrap();
    assert_eq!(said.sender, Direction::In);
    assert_eq!(said.detail.matches("segment").count(), 2, "{}", said.detail);
}

/// smoltcp also sends `zeros`, which a stack must not take (RFC 9293
/// 3.10.7.4). Fictionet does not, and with `fault` planted it does and is red.
fn red_only_if_taken(scenario: &Scenario, zeros: fn() -> SaysZeros, fault: TakesAll) {
    let (pairing, limits) = (Pairing::SmolOurs, (20_000, 0));
    let outcome = ran(scenario, pairing, limits, zeros(), Sound);
    let mut wrong = outcome.violations.iter();
    assert!(!wrong.any(|v| v.rule.starts_with("wrong-octet")));
    let outcome = ran(scenario, pairing, limits, zeros(), fault);
    let c = cell(scenario, pairing, &outcome, &options(1));
    assert!(c.peer_violations.iter().any(|v| v.rule == "wrong-octet"));
    assert!(!closing(&[c], &[]).1);
}

#[test]
fn an_octet_taken_past_the_window_is_fictionets() {
    let mut bulk = scenario("bulk-out");
    bulk.peer_tcp.rx_bytes = 8192;
    red_only_if_taken(&bulk, || SaysZeros::new(40_000, false), TakesAll::new(true));
}

#[test]
fn an_octet_written_over_after_its_acknowledgment_is_fictionets() {
    let mut bulk = scenario("bulk-out");
    bulk.peer_mode = Mode::Hold(500);
    red_only_if_taken(&bulk, || SaysZeros::new(0, true), TakesAll::new(false));
}
