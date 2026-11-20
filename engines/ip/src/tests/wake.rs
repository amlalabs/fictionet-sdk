//! Properties of `Ip::deadline` and `Ip::credit_due` (`wake.rs`): the
//! deadline is the first moment a tick does more than move the clock, and a
//! clock that was not moved before it is not seen.

use super::*;
use fictionet_core::Time;

/// What a tick can change besides the clock and the two error credits:
/// the storage and the length of every list a tick writes.
fn held(e: &Engine) -> (u64, usize, usize, usize, usize, usize) {
    (
        e.storage(),
        e.recent.len(),
        e.sent.len(),
        e.slots.len(),
        e.received.len(),
        e.icmp.len(),
    )
}

/// `held`, the clock, the credits and both deadlines.
fn shown(e: &Engine) -> impl PartialEq + core::fmt::Debug {
    (
        held(e),
        e.now(),
        e.error_credit,
        e.error_send_credit,
        e.deadline(),
        e.credit_due(),
    )
}

fn datagram(rng: &mut Rng, destination: [u8; 4], dont_fragment: bool, n: usize) -> Send<Buf> {
    let payload = rng.bytes(n);
    Send {
        source: Address::V4(u32::from_be_bytes(HOST4)),
        destination: Address::V4(u32::from_be_bytes(destination)),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        dont_fragment,
        options: empty(),
        payload: Held {
            buf: buf(payload),
            span: fictionet_codec::parse::Span { start: 0, end: n },
        },
        receiver_limit: Some(1500),
        initializing: false,
    }
}

fn drain(e: &mut Engine) {
    while e.emit_icmp() {}
    while e.take_transmitted().is_some() {}
    while e.take_received().is_some() {}
}

/// An engine after a random run that leaves, as the seed has it, started
/// reassemblies, Identifications in use, sent packets and lowered Path MTU
/// estimates, taken at different moments. Its queues are empty. The same
/// seed gives the same engine.
fn mixed(seed: u64) -> Engine {
    let mut rng = Rng(seed);
    let mut cfg = config();
    cfg.discover4 = true;
    cfg.mdl_beyond_minute = rng.below(100_000) as u32;
    // RFC 1122 3.3.2: from 60 to 120 seconds, and no more than the MDL.
    let longest = cfg.mdl().min(120_000);
    cfg.timeout4 = 60_000 + rng.below(longest - 60_000 + 1) as u32;
    cfg.pmtu_age = if rng.below(4) == 0 {
        None
    } else {
        Some(300_000 + rng.below(1_700_000) as u32)
    };
    let mut now = rng.below(1_000_000);
    let mut e: Engine = match Ip::new(cfg, now) {
        Some(e) => e,
        None => panic!("a valid configuration is refused"),
    };
    for _ in 0..rng.below(14) {
        // Mostly short waits, now and then one past every lifetime.
        now += rng.below(3) * rng.below(40_000) + rng.below(6) / 5 * rng.below(900_000);
        assert!(e.step(Message::Tick(now)));
        match rng.below(4) {
            0 => {
                let payload = rng.sized(100, 1000);
                let source = remote4(&mut rng);
                let id = rng.next() as u16;
                let parts = fragments(&mut rng, id, source, &payload);
                if parts.len() >= 2 {
                    assert!(e.step(Message::Packet4(buf(parts[0].clone()), LinkCast::Unicast)));
                }
            }
            1 => {
                let n = rng.below(900) as usize;
                let destination = [192, 0, 2, 2 + rng.below(200) as u8];
                let _ = e.step(Message::Send(datagram(&mut rng, destination, false, n)));
            }
            2 => {
                let destination = [192, 0, 2, 2 + rng.below(200) as u8];
                let _ = e.step(Message::Send(datagram(&mut rng, destination, true, 1000)));
                // A send past the path's estimate goes back up, not out.
                if let Some(frame) = e.take_transmitted() {
                    let sent = frame_bytes(&frame);
                    let reported = 600 + rng.below(600) as u16;
                    let packet = too_big4(GATEWAY4, &sent[..28], reported);
                    assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
                }
            }
            _ => {}
        }
        drain(&mut e);
    }
    e
}

/// With every queue empty and room for whatever a tick queues, the clock is
/// behind the deadline, a tick to any moment before the deadline changes
/// only the clock and the credits and leaves the deadline where it was, and
/// the tick to the deadline changes something else.
#[test]
fn the_deadline_is_the_first_moment_a_tick_does_more() {
    let mut rng = Rng(0xdead_0000_0000_0001);
    let mut with_deadline = 0;
    let mut without = 0;
    // How often each kind of held state was the one whose moment came first.
    let mut first = [0usize; 4];
    for _ in 0..600 {
        let seed = rng.next() | 1;
        let mut early = mixed(seed);
        let mut on_time = mixed(seed);
        let before = held(&early);
        let now = early.now();
        match early.deadline() {
            Some(Time(d)) => {
                with_deadline += 1;
                assert!(now < d);
                // Any moment before the deadline, the last one most often.
                let t = if rng.below(2) == 0 {
                    d - 1
                } else {
                    now + rng.below(d - now)
                };
                assert!(early.step(Message::Tick(t)));
                assert_eq!(held(&early), before);
                assert_eq!(early.deadline(), Some(Time(d)));
                assert!(on_time.step(Message::Tick(d)));
                let after = held(&on_time);
                assert_ne!(after, before);
                first[0] += (after.1 < before.1) as usize;
                first[1] += (after.2 < before.2) as usize;
                first[2] += (after.3 < before.3) as usize;
                first[3] += (after.4 > before.4) as usize;
            }
            None => {
                without += 1;
                let t = now + (rng.next() >> 1);
                assert!(early.step(Message::Tick(t)));
                assert_eq!(held(&early), before);
                assert_eq!(early.deadline(), None);
            }
        }
    }
    // Both cases were met, and each kind came first in some run: an
    // Identification, a sent packet, a reassembly, an aging notice.
    assert!(with_deadline > 0);
    assert!(without > 0);
    assert!(first.iter().all(|&n| n > 0), "{first:?}");
}

/// One engine is ticked at moments before its deadline and then to a later
/// moment; its twin is ticked to that moment only. They hold the same, with
/// the same credits and the same deadlines after.
#[test]
fn a_clock_left_behind_before_the_deadline_is_not_seen() {
    let mut rng = Rng(0xdead_0000_0000_0002);
    for _ in 0..600 {
        let seed = rng.next() | 1;
        let mut moved = mixed(seed);
        let mut left = mixed(seed);
        let now = moved.now();
        let d = match moved.deadline() {
            Some(Time(d)) => d,
            None => now + 1 + rng.below(1_000_000),
        };
        let mut t = now;
        for _ in 0..rng.below(5) {
            t += rng.below(d - t);
            assert!(moved.step(Message::Tick(t)));
        }
        let end = d - 1 + rng.below(3) * rng.below(200_000);
        assert!(moved.step(Message::Tick(end)));
        assert!(left.step(Message::Tick(end)));
        assert_eq!(shown(&moved), shown(&left));
    }
}

/// The deadline follows what the engine holds: each kind of held state
/// gives one, and it goes when that state goes.
#[test]
fn each_kind_of_held_state_has_a_deadline() {
    let mut rng = Rng(0xdead_0000_0000_0003);
    for _ in 0..100 {
        // A started reassembly.
        let mut e = engine();
        assert_eq!(e.deadline(), None);
        let payload = rng.sized(100, 1000);
        let source = remote4(&mut rng);
        let parts = fragments(&mut rng, 7, source, &payload);
        if parts.len() >= 2 {
            assert!(e.step(Message::Packet4(buf(parts[0].clone()), LinkCast::Unicast)));
            let d = match e.deadline() {
                Some(Time(d)) => d,
                None => panic!("a started reassembly has no deadline"),
            };
            assert!(e.step(Message::Tick(d)));
            assert!(e.slots.is_empty());
            assert_eq!(e.deadline(), None);
        }
        // A sent packet, with an Identification when it may be fragmented.
        let mut e = engine();
        let fragmentable = rng.below(2) == 0;
        assert!(e.step(Message::Send(datagram(
            &mut rng,
            [192, 0, 2, 9],
            !fragmentable,
            100
        ))));
        assert_eq!(e.recent.len(), fragmentable as usize);
        // The Identification goes after one MDL and the kept packet, when
        // one is kept, after two: one tick each.
        let releases = e.recent.len() + e.sent.len();
        let mut ticks = 0;
        while let Some(Time(d)) = e.deadline() {
            assert!(e.step(Message::Tick(d)));
            ticks += 1;
        }
        assert_eq!(ticks, releases);
        assert_eq!(e.recent.len(), 0);
        assert_eq!(e.sent.len(), 0);
    }
}

/// An ICMPv6 error that waits for send credit goes at `credit_due` and not
/// one tick before; a message that does not wait for credit has none.
#[test]
fn an_ipv6_error_waits_until_its_credit_is_due() {
    let mut rng = Rng(0xdead_0000_0000_0004);
    let mut waited = 0;
    for _ in 0..200 {
        let seed = rng.next() | 1;
        let build = |seed: u64| {
            let mut rng = Rng(seed);
            let mut cfg = config();
            cfg.error_rate = 1 + rng.below(40) as u32;
            cfg.error_burst = 1 + rng.below(4) as u32;
            let mut e: Engine = match Ip::new(cfg, rng.below(1000)) {
                Some(e) => e,
                None => panic!("a valid configuration is refused"),
            };
            // Errors are made in two rounds with the buckets refilled between
            // them and are sent only at the end, so more can wait than one
            // bucket sends. Next Header 253 is no protocol of this host:
            // Parameter Problem.
            for round in 0..2 {
                for _ in 0..rng.below(6) {
                    let mut source = HOST6;
                    source[15] = 2 + rng.below(200) as u8;
                    let packet = ipv6_packet(source, IpNumber(253), &rng.bytes(16));
                    assert!(e.step(Message::Packet6(buf(packet), false)));
                }
                if round == 0 {
                    let later = e.now() + rng.below(2000);
                    assert!(e.step(Message::Tick(later)));
                }
            }
            while e.emit_icmp() {
                assert!(e.take_transmitted().is_some());
            }
            e
        };
        let mut early = build(seed);
        let mut on_time = build(seed);
        if early.icmp.is_empty() {
            assert_eq!(early.credit_due(), None);
            continue;
        }
        waited += 1;
        let now = early.now();
        let due = match early.credit_due() {
            Some(Time(due)) => due,
            None => panic!("an error that did not go has no moment to go at"),
        };
        assert!(now < due);
        assert!(early.step(Message::Tick(due - 1)));
        assert!(!early.emit_icmp());
        assert!(on_time.step(Message::Tick(due)));
        assert!(on_time.emit_icmp());
    }
    assert!(waited > 0);
}
