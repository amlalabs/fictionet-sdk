//! A call at `now = u64::MAX` (the deadline that never comes) runs at
//! `u64::MAX - 1`, as the framework's `callTime` reads it: no time the link
//! records (its clock, when an entry was learned or asked for) equals the
//! never-deadline.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Layer, Takes};
use fictionet_interface_frames::Wire;
use fictionet_layer_link::{BROADCAST, Config, Link, MIN_FRAME, Medium, OwnedLink};
use std::alloc::Global;

const FAR: u64 = u64::MAX;

/// A link on arrays of the default sizes.
fn made(medium: Medium, address: [u8; 6], seed: u64) -> Link<OwnedLink<Global>> {
    Link::new(
        &Config::DEFAULT,
        super::arenas(),
        medium,
        address,
        super::link_sources(seed),
        fictionet_layer_link::MTU,
    )
    .expect("the default layout")
}

const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER: [u8; 6] = [2, 0, 0, 0, 0, 2];
const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;

fn link() -> Link<OwnedLink<Global>> {
    let mut l = made(Medium::Ethernet, OURS, 1);
    l.addresses[0] = ME;
    l.addresses_len = 1;
    l
}

fn frame(to: [u8; 6], from: [u8; 6], kind: u16, payload: &[u8]) -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&to);
    f.extend_from_slice(&from);
    f.extend_from_slice(&kind.to_be_bytes());
    f.extend_from_slice(payload);
    f
}

/// `frame` padded with zero octets to Ethernet's minimum of 60 (RFC 894).
fn padded(to: [u8; 6], from: [u8; 6], kind: u16, payload: &[u8]) -> Vec<u8> {
    let mut f = frame(to, from, kind, payload);
    if f.len() < MIN_FRAME {
        f.resize(MIN_FRAME, 0);
    }
    f
}

fn arp(op: u16, sender_link: [u8; 6], sender: u32, target_link: [u8; 6], target: u32) -> Vec<u8> {
    let mut p = vec![0, 1, 8, 0, 6, 4];
    p.extend_from_slice(&op.to_be_bytes());
    p.extend_from_slice(&sender_link);
    p.extend_from_slice(&sender.to_be_bytes());
    p.extend_from_slice(&target_link);
    p.extend_from_slice(&target.to_be_bytes());
    p
}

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
