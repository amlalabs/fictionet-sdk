//! `Machines.Calls.NoHangs` (`crates/base/core/verification/proofs/LayerNoHangs.lean`)
//! against the link layer: the calls it counts at one time, with the layer
//! below answering "later" (`deferred`) for the frame `prepare` offers. A
//! frame deferred at a time is not offered again at that time.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_packets::{AddressRequest, Frame};
use fictionet_layer_link::{Config, Link, Medium, OwnedLink};
use std::alloc::Global;

#[test]
fn a_frame_the_layer_below_defers_is_not_offered_again_at_that_time() {
    let mut l: Link<OwnedLink<Global>> = Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ethernet,
        [2, 0, 0, 0, 0, 1],
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .expect("the default layout");
    l.addresses[0] = 0x0a00_0001;
    l.addresses_len = 1;
    l.want(
        10,
        &Frame {
            next_hop: Address::v4(0x0a00_0002),
            bytes: 40,
            tos: 0,
        },
    );
    let mut silent = 0;
    for _ in 0..10_000 {
        let Some(_) = l.prepare(10) else { break };
        l.deferred(10);
        silent += 1;
    }
    println!(
        "link at now=10: {silent} silent prepare/deferred steps in a row; wake {}",
        l.wake()
    );
    assert!(
        silent < 10_000,
        "the link offers a deferred frame again at the same time for ever"
    );
}

fn ethernet(seed: u64) -> Link<OwnedLink<Global>> {
    Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ethernet,
        [2, 0, 0, 0, 0, 1],
        super::link_sources(seed),
        fictionet_layer_link::MTU,
    )
    .expect("the default layout")
}

/// One round at `now` of a layer below that answers every frame the link
/// offers with `answer`: the link was due, sends nothing, and rests with
/// its next wake, which this returns.
fn round(
    l: &mut Link<OwnedLink<Global>>,
    now: u64,
    answer: fn(&mut Link<OwnedLink<Global>>, u64),
) -> u64 {
    assert!(l.wake() <= now, "due at {now}");
    let mut offered = 0;
    while l.prepare(now).is_some() {
        answer(l, now);
        offered += 1;
        assert!(offered < 100, "no end at {now}");
    }
    assert!(offered > 0, "a frame offered at {now}");
    assert!(
        matches!(l.pull(now), Pulled::Nothing),
        "nothing handed up at {now}"
    );
    let w = l.wake();
    assert!(
        w > now && w != u64::MAX,
        "rests with a later wake {w} at {now}"
    );
    w
}

/// `NoHangs.wakes` as typed before (`Silent` runs, deferrals included) is
/// false for the link: a layer below that answers "later" at every time
/// makes a due link send nothing and rest with the next time as its wake,
/// for as long as it defers, so no rank can fall each time.
#[test]
fn a_layer_below_that_defers_at_every_time_keeps_the_link_waking() {
    let mut l = ethernet(1);
    l.addresses[0] = 0x0a00_0001;
    l.addresses_len = 1;
    l.want(
        10,
        &Frame {
            next_hop: Address::v4(0x0a00_0002),
            bytes: 40,
            tos: 0,
        },
    );
    let mut now = 10;
    for _ in 0..100_000 {
        let w = round(&mut l, now, |l, now| l.deferred(now));
        assert_eq!(w, now + 1);
        now = w;
    }
}

/// The same for a layer below that refuses ("never", `unsent`) every
/// Neighbor Solicitation of the test of a tentative address: a refused one
/// is not counted (RFC 4862 section 5.4.2 asks for `DupAddrDetectTransmits`
/// sent), so the link tries again `RetransTimer` later, for as long as the
/// layer below refuses, and the address stays tentative.
#[test]
fn a_layer_below_that_refuses_every_dad_probe_keeps_the_link_waking() {
    let mut l = ethernet(2);
    l.request(
        0,
        AddressRequest::Install {
            address: 0xfe80_0000_0000_0000_0000_0000_0000_0001,
            anycast: false,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    let mut now = l.wake();
    for _ in 0..10_000 {
        let w = round(&mut l, now, |l, now| l.unsent(now, SendRefusal::NoRoute));
        now = w;
    }
    assert_eq!(l.nd.own_len, 1);
    assert!(
        l.nd.own_in(
            0xfe80_0000_0000_0000_0000_0000_0000_0001,
            fictionet_layer_link::nd::OwnState::Tentative
        ),
        "still tentative"
    );
}
