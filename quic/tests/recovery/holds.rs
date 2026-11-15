//! What holds on every run, whichever controller decides the window.

use std::collections::BTreeMap;

use fictionet_core::{Fork, Mem};
use fictionet_quic::recovery::{Bbr, Controller, Cubic, Input, NewReno, Packet, Role, Space};

use crate::schedule::{Event, Run, Told, events, index};

const DATAGRAM: u16 = 1200;

/// The test's own account of the packets sent and not yet told of.
#[derive(Default)]
struct Books {
    /// By space and number: the packet, and whether an ACK frame named it.
    out: BTreeMap<(usize, u64), (Packet, bool)>,
    /// Every packet ever sent.
    sent: BTreeMap<(usize, u64), Packet>,
    blocked: bool,
}

impl Books {
    fn in_flight(&self) -> u64 {
        self.out
            .values()
            .filter(|(packet, _)| packet.in_flight)
            .map(|(packet, _)| u64::from(packet.bytes))
            .sum()
    }

    /// True when an ack-eliciting packet is in flight in `space`.
    fn eliciting(&self, space: Space) -> bool {
        self.out
            .values()
            .any(|(packet, _)| packet.space == space && packet.ack_eliciting && packet.in_flight)
    }
}

fn check<C: Controller>(seed: u64, controller: C) {
    let role = if seed.is_multiple_of(2) {
        Role::Server
    } else {
        Role::Client
    };
    let mut run = Run::new(role, controller);
    let mut books = Books::default();
    for (at, event) in events(seed, 600).iter().enumerate() {
        let output = run.play(event).expect("the run has only valid inputs");
        match event {
            Event::Send(packet) => {
                let key = (index(packet.space), packet.number);
                books.out.insert(key, (*packet, false));
                books.sent.insert(key, *packet);
            }
            Event::Ack { space, ranges, .. } => {
                for &(first, last) in ranges {
                    let (low, high) = ((index(*space), first), (index(*space), last));
                    for (_, (_, named)) in books.out.range_mut(low..=high) {
                        *named = true;
                    }
                }
            }
            Event::Discard(space) => books.out.retain(|key, _| key.0 != index(*space)),
            Event::Blocked(blocked) => books.blocked = *blocked,
            _ => {}
        }

        // Each packet is told of once, and only if it was sent. A packet
        // told as acknowledged was named by an ACK frame.
        let told = run.drain();
        for told in &told {
            match *told {
                Told::Acked(space, number) => {
                    let (_, named) = books
                        .out
                        .remove(&(space, number))
                        .unwrap_or_else(|| panic!("seed {seed} event {at}: {told:?} is not out"));
                    assert!(named, "seed {seed} event {at}: {told:?} was never named");
                }
                Told::Lost(space, number) => {
                    assert!(
                        books.out.remove(&(space, number)).is_some(),
                        "seed {seed} event {at}: {told:?} is not out"
                    );
                }
                Told::Probe(_) => {}
            }
        }
        // Within a space, packets are told lowest number first.
        for space in 0..3 {
            let numbers: Vec<u64> = told
                .iter()
                .filter_map(|told| match *told {
                    Told::Acked(s, number) | Told::Lost(s, number) if s == space => Some(number),
                    _ => None,
                })
                .collect();
            assert!(numbers.is_sorted(), "seed {seed} event {at}: {told:?}");
        }
        // Once every ACK frame is ended, no packet that was named is
        // still out.
        assert!(
            books.out.values().all(|(_, named)| !named),
            "seed {seed} event {at}: a named packet is still out"
        );

        // Bytes in flight are the bytes of the in-flight packets that are
        // out.
        let after = run.last.expect("stepped");
        assert_eq!(after.in_flight, books.in_flight(), "seed {seed} event {at}");
        // The window never goes under two datagrams (RFC 9002 section
        // 7.2).
        assert!(
            output.window >= 2 * u64::from(DATAGRAM),
            "seed {seed} event {at}: window {}",
            output.window
        );
        // An ack-eliciting Initial or Handshake packet in flight always
        // has a timer, unless the server is blocked (section 6.2.1).
        if !books.blocked && (books.eliciting(Space::Initial) || books.eliciting(Space::Handshake))
        {
            assert!(after.deadline.is_some(), "seed {seed} event {at}: no timer");
        }
        // With nothing out at all there is no loss to wait for: only a
        // client that may still have to unblock the server keeps a timer.
        if books.out.is_empty() && role == Role::Server {
            assert_eq!(after.deadline, None, "seed {seed} event {at}");
        }
    }
}

#[test]
fn new_reno_keeps_the_books() {
    for seed in 0..1000 {
        check(seed, NewReno::new(DATAGRAM));
    }
}

#[test]
fn cubic_keeps_the_books() {
    for seed in 0..1000 {
        check(seed, Cubic::new(DATAGRAM));
    }
}

#[test]
fn bbr_keeps_the_books() {
    for seed in 0..1000 {
        check(seed, Bbr::new(DATAGRAM, seed));
    }
}

/// A fork goes on exactly as the machine it was forked from.
fn forks<C: Controller + Fork>(seed: u64, controller: C) {
    let run_events = events(seed, 400);
    let mut run = Run::new(Role::Client, controller);
    let (before, rest) = run_events.split_at(200);
    for event in before {
        run.play(event).expect("valid");
        // Leave some of what there is to tell untold, so the fork carries
        // it.
        if seed.is_multiple_of(3) {
            run.drain();
        } else {
            run.step(Input::Pull).expect("valid");
        }
    }
    let mem = Mem::heap(0);
    let (_memory, machine) = mem.fork(&run.machine);
    let mut fork = Run {
        machine,
        now: run.now,
        last: run.last,
    };
    for (at, event) in rest.iter().enumerate() {
        assert_eq!(run.play(event), fork.play(event), "seed {seed} event {at}");
        assert_eq!(run.drain(), fork.drain(), "seed {seed} event {at}");
    }
}

#[test]
fn a_fork_goes_on_as_the_original() {
    for seed in 0..200 {
        forks(seed, NewReno::new(DATAGRAM));
        forks(seed, Cubic::new(DATAGRAM));
        forks(seed, Bbr::new(DATAGRAM, seed));
    }
}
