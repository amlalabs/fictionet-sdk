//! What goes when every place is taken.

use super::ethernet::{HOST, settled, tells_its_address};
use super::*;

/// The lengths of the packets that waited for `HOST` on port 1, once it
/// answers.
fn kept(r: &mut Rig, now: u64) -> Vec<usize> {
    let sent = r.give(now, 1, &tells_its_address(1));
    assert!(sent.iter().all(|(at, f)| *at == 1 && f[..6] == HOST));
    sent.iter().map(|(_, f)| f.len() - 14).collect()
}

#[test]
fn a_port_alone_gives_up_its_oldest_packets() {
    let mut r = rig(&[IP, ETHERNET], vec![]);
    let now = settled(&mut r);
    for n in 0..10 {
        r.give(now, 0, &packet4(A, B, 100 + n, 0, 64));
    }
    assert_eq!(kept(&mut r, now), (102..110).collect::<Vec<_>>());
    assert_eq!(r.router.counts(0).unwrap().full, 2);
}

#[test]
fn a_flood_from_one_port_leaves_the_packets_of_the_others() {
    let mut r = rig(&[IP, ETHERNET, IP], vec![]);
    let now = settled(&mut r);
    let other = [10, 0, 2, 9];
    for n in 0..3 {
        r.give(now, 2, &packet4(other, B, 200 + n, 0, 64));
    }
    for n in 0..20 {
        r.give(now, 0, &packet4(A, B, 100 + n, 0, 64));
    }
    assert_eq!(r.router.counts(2).unwrap().full, 0);
    assert_eq!(kept(&mut r, now), [200, 201, 202, 115, 116, 117, 118, 119]);
}

#[test]
fn the_port_with_the_most_makes_room_for_another() {
    let mut r = rig(&[IP, ETHERNET, IP], vec![]);
    let now = settled(&mut r);
    for n in 0..8 {
        r.give(now, 0, &packet4(A, B, 100 + n, 0, 64));
    }
    r.give(now, 2, &packet4([10, 0, 2, 9], B, 200, 0, 64));
    assert_eq!(kept(&mut r, now), [101, 102, 103, 104, 105, 106, 107, 200]);
}

#[test]
fn more_frames_than_places_are_all_taken_in() {
    let mut r = rig(&[IP, IP], vec![]);
    let p = packet4(A, B, 60, 0, 64);
    for _ in 0..50 {
        r.wire(0).received.push_back(p.clone());
    }
    assert_eq!(r.poll(0).len(), 50);
}

#[test]
fn at_the_last_moment_there_is_a_packet_that_waits_asks_for_no_poll() {
    let mut r = rig(&[IP, IP], vec![]);
    r.wire(1).room = 0;
    r.wire(0).received.push_back(packet4(A, B, 60, 0, 9));
    let last = Time::LAST;
    r.router.poll(last);
    assert_eq!(r.router.poll_at(last), None);
}

#[test]
fn a_packet_that_can_go_takes_no_place_from_one_that_waits() {
    let mut r = rig(&[IP, ETHERNET, IP], vec![]);
    let now = settled(&mut r);
    for n in 0..8 {
        r.give(now, 0, &packet4(A, B, 100 + n, 0, 64));
    }
    let sent = r.give(now, 0, &packet4(A, [10, 0, 2, 9], 200, 0, 64));
    assert_eq!(sent, [(2, packet4(A, [10, 0, 2, 9], 200, 0, 63))]);
    assert_eq!(kept(&mut r, now), (100..108).collect::<Vec<_>>());
}

/// Packets from the machine on port 1 to that on port 0.
fn back(lengths: std::ops::Range<usize>) -> impl Iterator<Item = Vec<u8>> {
    lengths.map(|n| packet4(B, A, n, 0, 64))
}

#[test]
fn packets_of_one_poll_go_after_those_that_waited() {
    let mut r = rig(&[ETHERNET, IP], vec![]);
    let now = settled(&mut r);
    for p in back(100..103) {
        r.give(now, 1, &p);
    }
    r.wire(1).received.extend(back(103..130));
    let sent = r.give(now, 0, &tells_its_address(0));
    let lengths: Vec<_> = sent.iter().map(|(_, f)| f.len() - 14).collect();
    assert_eq!(lengths, (100..130).collect::<Vec<_>>());
}

#[test]
fn a_device_that_takes_frames_again_gets_the_oldest_first() {
    let mut r = rig(&[IP, IP], vec![]);
    r.wire(0).room = 0;
    for p in back(100..103) {
        r.give(0, 1, &p);
    }
    r.wire(0).room = usize::MAX;
    r.wire(1).received.extend(back(103..130));
    let lengths: Vec<_> = r.poll(0).iter().map(|(_, f)| f.len()).collect();
    assert_eq!(lengths, (100..130).collect::<Vec<_>>());
}

/// A program that polls exactly when `poll_at` says finds the work due, on a clock between two whole
/// milliseconds as well.
#[test]
fn each_moment_poll_at_names_has_work() {
    for part in [0, 1, 999] {
        let mut r = rig(&[IP, ETHERNET], vec![]);
        r.wire(0)
            .received
            .push_back(packet4(A, [10, 0, 1, 9], 100, 0, 64));
        let mut now = Time::from_micros(7_000_000 + part);
        r.router.poll(now);
        let mut wakes = 0;
        while let Some(at) = r.router.poll_at(now) {
            wakes += 1;
            assert!(wakes < 20, "{part}: it asks for ever");
            r.wire(1).sent.clear();
            r.wire(0).sent.clear();
            assert!(at > now, "{part}: {at:?} is named twice");
            r.router.poll(Time::from_micros(at.as_micros() - 1));
            assert!(r.wire(1).sent.is_empty() && r.wire(0).sent.is_empty());
            now = at;
            r.router.poll(now);
        }
        assert!(wakes >= 3, "{part}: it asks three times for the neighbor");
    }
}
