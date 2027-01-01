//! A call at `now = u64::MAX` (the deadline that never comes) runs at
//! `u64::MAX - 1`, as the framework's `callTime` reads it: no time the link
//! records (its clock, when an entry was learned or asked for) equals the
//! never-deadline.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Layer, Takes};
use fictionet_interface_frames::Wire;
use fictionet_layer_link::BROADCAST;

use super::{ME, OURS, PEER, YOU, arp, link, padded};

const FAR: u64 = u64::MAX;

#[test]
fn the_clock_advanced_to_far_reads_far_minus_one() {
    let mut l = link();
    l.advance(FAR);
    assert_eq!(l.now, FAR - 1);
}

#[test]
fn a_frame_at_far_moves_the_clock_to_far_minus_one() {
    let mut l = link();
    let req = padded(BROADCAST, PEER, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
    let _ = l.arrive(FAR, Wire { bytes: &req });
    assert_eq!(l.now, FAR - 1);
}

#[test]
fn an_arp_sender_learned_at_far_is_recorded_at_far_minus_one() {
    let mut l = link();
    let req = padded(BROADCAST, PEER, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
    let _ = l.arrive(FAR, Wire { bytes: &req });
    assert_eq!(l.now, FAR - 1);
    assert_eq!(
        l.lookup(YOU, l.now),
        Some(PEER),
        "learned at the link's time"
    );
}

#[test]
fn a_prepare_at_far_reads_the_clock_at_far_minus_one() {
    let mut l = link();
    let _ = l.prepare(FAR);
    assert_eq!(l.now, FAR - 1);
}

/// The one-second lock (call 7) runs from the time of the last update, also
/// when the entry's timeout lies past the clock's end: within the second
/// another link address does not replace it, and from the second on it does.
#[test]
fn near_the_clock_end_a_learned_link_address_is_locked_for_a_second() {
    let mut l = link();
    let at = FAR - 2_000;
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    let _ = l.arrive(at, Wire { bytes: &reply });
    let other = [2, 0, 0, 0, 0, 7];
    let late = padded(OURS, other, 0x0806, &arp(2, other, YOU, OURS, ME));
    let _ = l.arrive(at + 999, Wire { bytes: &late });
    assert_eq!(
        l.lookup(YOU, at + 999),
        Some(PEER),
        "replaced within the second"
    );
    let _ = l.arrive(at + 1_000, Wire { bytes: &late });
    assert_eq!(
        l.lookup(YOU, at + 1_000),
        Some(other),
        "kept past the second"
    );
}
