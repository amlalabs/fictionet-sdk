//! `Machines.Calls.NoHangs` (`base/core/verification/LayerNoHangs.lean`)
//! against the link layer: the calls it counts at one time, with the layer
//! below answering "later" (`deferred`) for the frame `prepare` offers. A
//! frame deferred at a time is not offered again at that time.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_packets::Frame;
use fictionet_layer_link::{Arenas, Arrays, Config, Link, Medium};

#[test]
fn a_frame_the_layer_below_defers_is_not_offered_again_at_that_time() {
    let mut l: Link<Arrays> = Link::new(
        &Config::DEFAULT,
        Arenas::arrays(),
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
