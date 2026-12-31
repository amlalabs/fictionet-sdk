//! Whose fault a wrong octet is, by the segments that were delivered.

use std::time::Duration;

use fictionet_difftest::app::{Report, WrongOctet};
use fictionet_difftest::link::Direction;
use fictionet_difftest::run::{self, Outcome, Peer, PeerSpec, SimPeer};
use fictionet_difftest::scenarios::{self, Scenario, peer_host, subject_host};
use fictionet_difftest::suite::{Pairing, cell, closing};
use fictionet_difftest::wire::{Packet, Transport, parse};

use super::last_line::{broken_by, options};

/// Changes the first octets of a segment's text. The checksum stays right:
/// two of the words it sums change places.
fn spoil(frame: &mut [u8]) {
    let Some(Packet::Ip(ip)) = parse(frame).map(|f| f.packet) else {
        return;
    };
    if let Transport::Tcp(t) = ip.transport
        && t.payload.len() >= 4
    {
        let text = frame.len() - t.payload.len();
        frame[text..text + 4].rotate_left(2);
    }
}

/// A peer with a fault planted in it.
struct Planted {
    inner: SimPeer,
    /// Spoils what is delivered to it, after the capture has it.
    hears_wrong: bool,
    /// Sends a spoiled copy ahead of each segment.
    says_twice: bool,
}

impl Peer for Planted {
    fn start(&mut self, spec: &PeerSpec) -> Result<(), String> {
        self.inner.start(spec)
    }
    fn deliver(&mut self, frame: &[u8], now_us: i64) {
        let mut frame = frame.to_vec();
        if self.hears_wrong {
            spoil(&mut frame);
        }
        self.inner.deliver(&frame, now_us);
    }
    fn advance(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        let mut sent = Vec::new();
        self.inner.advance(now_us, &mut sent);
        for frame in sent {
            if self.says_twice {
                let mut first = frame.clone();
                spoil(&mut first);
                out.push(first);
            }
            out.push(frame);
        }
    }
    fn wake_at(&mut self, now_us: i64) -> Option<i64> {
        self.inner.wake_at(now_us)
    }
    fn report(&mut self) -> Option<Report> {
        self.inner.report()
    }
    fn send_queue(&self) -> Option<usize> {
        self.inner.send_queue()
    }
    fn wrong_octet(&self) -> Option<WrongOctet> {
        self.inner.wrong_octet()
    }
    fn ended(&self) -> bool {
        self.inner.ended()
    }
    fn wait(&mut self, wait: Duration) {
        self.inner.wait(wait);
    }
    fn real_time(&self) -> bool {
        self.inner.real_time()
    }
}

fn scenario(name: &str) -> Scenario {
    let mut all = scenarios::all().into_iter();
    all.find(|s| s.name == name).unwrap()
}

/// Runs `scenario` to `limit_ms`; the peer reads or sends wrong octets as
/// `plant` says.
fn ran(
    scenario: &Scenario,
    pairing: Pairing,
    limit_ms: u64,
    plant: impl FnOnce(&mut run::Plan, &mut Planted),
) -> Outcome {
    let turns = options(1).turns;
    let mut subject = pairing.subject().make(&subject_host(1), &turns);
    let mut peer = Planted {
        inner: SimPeer::new(pairing.peer().make(&peer_host(1), &turns)),
        hears_wrong: false,
        says_twice: false,
    };
    let mut plan = scenario.plan_round(0, 1, 0);
    plan.limit_ms = limit_ms;
    plant(&mut plan, &mut peer);
    run::run(&plan, subject.as_mut(), &mut peer)
}

/// The whole run, and one that ends at its limit.
const LIMITS_MS: [u64; 2] = [20_000, 5];

#[test]
fn an_octet_that_no_segment_carried_is_fictionets_whatever_the_other_stack_broke() {
    let bulk = scenario("bulk-out");
    for limit_ms in LIMITS_MS {
        let mut outcome = ran(&bulk, Pairing::SmolOurs, limit_ms, |_, peer| {
            peer.hears_wrong = true;
        });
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
        let outcome = ran(&bulk, Pairing::SmolOurs, limit_ms, |plan, _| {
            plan.peer.seed += 1;
        });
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
    let outcome = ran(&bulk, Pairing::OursSmol, 20_000, |_, peer| {
        peer.says_twice = true;
    });
    let mut said = outcome.violations.iter();
    let said = said.find(|v| v.rule == "wrong-octet-sent").unwrap();
    assert_eq!(said.sender, Direction::In);
    assert_eq!(said.detail.matches("segment").count(), 2, "{}", said.detail);
}
