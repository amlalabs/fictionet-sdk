//! Whose fault a wrong octet is, by the segments that were delivered.

use fictionet_difftest::link::Direction;
use fictionet_difftest::run::{self, Outcome, SimPeer};
use fictionet_difftest::scenarios::{self, Scenario, peer_host, subject_host};
use fictionet_difftest::suite::{Pairing, cell, closing};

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
