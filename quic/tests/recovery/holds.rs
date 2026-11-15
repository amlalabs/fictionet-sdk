//! What holds on every run, whichever controller decides the window.

use std::collections::BTreeMap;

use fictionet_core::{Mem, Time};
use fictionet_quic::recovery::{
    Bbr, Controller, Cubic, Error, Gave, Input, NewReno, Packet, Recovery, Role, Space,
};

use crate::schedule::{Event, Run, events, index};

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
                Gave::Acked { space, number } => {
                    let (_, named) = books
                        .out
                        .remove(&(index(space), number))
                        .unwrap_or_else(|| panic!("seed {seed} event {at}: {told:?} is not out"));
                    assert!(named, "seed {seed} event {at}: {told:?} was never named");
                }
                Gave::Lost { space, number } => {
                    assert!(
                        books.out.remove(&(index(space), number)).is_some(),
                        "seed {seed} event {at}: {told:?} is not out"
                    );
                }
                Gave::Nothing => assert_ne!(*told, Gave::Nothing, "an empty notification"),
                Gave::Probe(_) => {}
            }
        }
        // Within a space, packets are told lowest number first.
        for space in 0..3 {
            let numbers: Vec<u64> = told
                .iter()
                .filter_map(|told| match *told {
                    Gave::Acked { space: s, number } | Gave::Lost { space: s, number }
                        if index(s) == space =>
                    {
                        Some(number)
                    }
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

fn spaces(mut mem: Mem) -> Result<(), Error> {
    let root = mem.root();
    let empty = mem.open(root, 0, 0).ok_or(Error::Memory)?;
    let account = mem.open(root, 0, usize::MAX).ok_or(Error::Memory)?;
    let mut refused = Recovery::new(empty, Role::Server, Bbr::new(DATAGRAM, 1));
    let mut machine = Recovery::new(account, Role::Server, Bbr::new(DATAGRAM, 1));
    let now = Time(0);
    let untouched = refused.step(&mut mem, now, Input::Pull)?;
    for space in Space::ALL {
        for (ack_eliciting, in_flight) in [(false, false), (false, true), (true, true)] {
            let packet = Packet {
                space,
                number: 0,
                bytes: DATAGRAM,
                ack_eliciting,
                in_flight,
            };
            let before = mem.used(root);
            assert!(matches!(
                refused.step(&mut mem, now, Input::Sent(packet)),
                Err(Error::Memory)
            ));
            assert_eq!(refused.step(&mut mem, now, Input::Pull)?, untouched);
            assert_eq!(mem.used(root), before);
            assert!(matches!(
                refused.step(
                    &mut mem,
                    now,
                    Input::AckRange {
                        space,
                        first: 0,
                        last: 0
                    }
                ),
                Err(Error::Unsent)
            ));
        }
        let before = mem.used(account);
        machine.step(
            &mut mem,
            now,
            Input::Sent(Packet {
                space,
                number: 0,
                bytes: DATAGRAM,
                ack_eliciting: true,
                in_flight: true,
            }),
        )?;
        assert!(mem.used(account) > before);
    }
    for space in [Space::Initial, Space::Handshake] {
        let before = mem.used(account);
        machine.step(&mut mem, now, Input::Discard(space))?;
        assert!(mem.used(account) < before);
        assert!(mem.audit().is_ok());
    }
    let charged = mem.used(account);
    assert!(charged > 0);
    assert_eq!(mem.close(account), charged);
    assert_eq!(mem.used(root), mem.used(empty));
    assert!(mem.audit().is_ok());
    Ok(())
}

#[test]
fn every_space_is_charged_and_discard_returns_its_storage() -> Result<(), Error> {
    spaces(Mem::heap(4096))
}
