//! What holds on every run, whichever controller decides the window.

use std::collections::BTreeMap;

use fictionet_core::{Backing, Fork, Mem, Time};
use fictionet_quic::recovery::{
    Bbr, Controller, Cubic, Error, Gave, Input, NewReno, Packet, Recovery, Role, Space,
};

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
    let (mem, machine) = run.mem.fork(&run.machine);
    let mut fork = Run {
        machine,
        mem,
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

fn storage<B: Backing, C: Controller + Fork>(
    mut mem: Mem<B>,
    controller: C,
    parent_limit: usize,
    limit: usize,
    ack_eliciting: bool,
    in_flight: bool,
) -> Result<(), Error> {
    let root = mem.root();
    let before = mem.used(root);
    let parent = mem.open(root, parent_limit).ok_or(Error::Memory)?;
    let account = mem.open(parent, limit).ok_or(Error::Memory)?;
    let mut machine = Recovery::new(account, Role::Server, controller);
    let now = Time(1_000_000);
    machine.step(&mut mem, now, Input::Confirmed)?;
    let packet = |number| Packet {
        space: Space::Application,
        number,
        bytes: DATAGRAM,
        ack_eliciting,
        in_flight,
    };
    let mut accepted = 0u64;
    for number in 0..4096 {
        match machine.step(&mut mem, now, Input::Sent(packet(number))) {
            Ok(_) => accepted = accepted.saturating_add(1),
            Err(Error::Memory) => break,
            Err(error) => return Err(error),
        }
    }
    assert!(accepted > 0);
    let charged = mem.used(account);
    assert!(charged > 0);
    assert!(charged <= limit && charged <= parent_limit);
    assert_eq!(mem.used(parent), charged);
    assert_eq!(mem.used(root).saturating_sub(before), charged);

    // Refusal must preserve an open ACK frame as well as the controller,
    // timer, packet numbers, pending fates, and allocator ledger.
    let first_range = Input::AckRange {
        space: Space::Application,
        first: 0,
        last: 0,
    };
    machine.step(&mut mem, now, first_range)?;
    let (mut copy_mem, mut copy) = mem.fork(&machine);
    assert!(matches!(
        machine.step(&mut mem, Time(u64::MAX), Input::Sent(packet(accepted))),
        Err(Error::Memory)
    ));
    assert_eq!(mem.used(account), copy_mem.used(account));
    assert_eq!(mem.room(root), copy_mem.room(root));

    // A full account can keep a constant number of packets in flight by
    // retiring and reusing slots, through repeated turns of the ring.
    for number in 0..accepted.saturating_mul(4) {
        let range = Input::AckRange {
            space: Space::Application,
            first: number,
            last: number,
        };
        let ack = Input::Ack {
            space: Space::Application,
            delay: 0,
            ce: None,
        };
        for input in [range, ack, Input::Pull] {
            let output = machine.step(&mut mem, now, input)?;
            assert_eq!(output, copy.step(&mut copy_mem, now, input)?);
            if input == Input::Pull {
                assert!(matches!(output.gave, Gave::Acked { number: told, .. } if told == number));
            }
        }
        let send = Input::Sent(packet(number.saturating_add(accepted)));
        assert_eq!(
            machine.step(&mut mem, now, send)?,
            copy.step(&mut copy_mem, now, send)?
        );
        assert_eq!(mem.used(account), charged);
        assert_eq!(mem.used(root), copy_mem.used(root));
        assert!(mem.audit().is_ok());
        assert!(copy_mem.audit().is_ok());
    }
    let reclaimed = mem.close(parent);
    assert_eq!(reclaimed, charged);
    assert_eq!(mem.used(root), before);
    assert!(matches!(
        machine.step(
            &mut mem,
            now,
            Input::Sent(packet(accepted.saturating_mul(5)))
        ),
        Err(Error::Memory)
    ));
    assert!(mem.audit().is_ok());
    // Closing one world leaves the other world's charge intact.
    assert_eq!(copy_mem.used(account), charged);
    assert_eq!(copy_mem.close(account), charged);
    assert_eq!(copy_mem.used(root), before);
    assert!(copy_mem.audit().is_ok());
    Ok(())
}

#[test]
fn sent_storage_is_limited_reused_forked_and_reclaimed() -> Result<(), Error> {
    for (parent_limit, limit) in [
        (512, usize::MAX),
        (usize::MAX, 512),
        (usize::MAX, usize::MAX),
    ] {
        for (eliciting, flight) in [(false, false), (false, true), (true, true)] {
            storage(
                Mem::heap(4096),
                NewReno::new(DATAGRAM),
                parent_limit,
                limit,
                eliciting,
                flight,
            )?;
            storage(
                Mem::heap(4096),
                Cubic::new(DATAGRAM),
                parent_limit,
                limit,
                eliciting,
                flight,
            )?;
            storage(
                Mem::heap(4096),
                Bbr::new(DATAGRAM, 1),
                parent_limit,
                limit,
                eliciting,
                flight,
            )?;
            storage(
                Mem::fixed(vec![0; 4096].into_boxed_slice()),
                NewReno::new(DATAGRAM),
                parent_limit,
                limit,
                eliciting,
                flight,
            )?;
            storage(
                Mem::fixed(vec![0; 4096].into_boxed_slice()),
                Cubic::new(DATAGRAM),
                parent_limit,
                limit,
                eliciting,
                flight,
            )?;
            storage(
                Mem::fixed(vec![0; 4096].into_boxed_slice()),
                Bbr::new(DATAGRAM, 1),
                parent_limit,
                limit,
                eliciting,
                flight,
            )?;
        }
    }
    Ok(())
}

fn spaces<B: Backing>(mut mem: Mem<B>) -> Result<(), Error> {
    let root = mem.root();
    let empty = mem.open(root, 0).ok_or(Error::Memory)?;
    let account = mem.open(root, usize::MAX).ok_or(Error::Memory)?;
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
    spaces(Mem::heap(4096))?;
    spaces(Mem::fixed(vec![0; 4096].into_boxed_slice()))
}
