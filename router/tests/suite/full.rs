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
    let last = Instant::from_micros(i64::MAX);
    r.router.poll(last);
    assert_eq!(r.router.poll_at(last), None);
}
