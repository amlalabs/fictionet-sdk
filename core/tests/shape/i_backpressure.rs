//! (i) Backpressure.

use fictionet_core::{Driver, Mem, Over, Size, Time, lab};

use crate::far::ADDR;
use crate::machines::{Counter, Source, Stall};
use crate::stack::{CAP, Reorder, Wire};
use crate::{T0, step};

const TICK: u64 = 100;

/// A lower machine with many items ready, under an upper machine that
/// takes one per tick. What is not taken stays in the lower machine,
/// charged to its account, and the two machines together hold every item:
/// nothing between them holds one. While the upper machine takes nothing,
/// the lower machine's acknowledgements still go down.
#[test]
fn what_is_not_taken_stays_in_the_machine_that_made_it() {
    let mut driver = Driver::new(
        Over::new(Counter::new(TICK), Source::default()),
        Mem::heap(1 << 16),
    );
    let sent: Vec<Vec<u8>> = (0u8..10).map(|n| vec![n, 0xAB]).collect();
    let (acks, next) = step(&mut driver, T0, &sent);
    let acked: Vec<u8> = acks.iter().map(|ack| ack[1]).collect();
    let firsts: Vec<u8> = sent.iter().map(|frame| frame[0]).collect();
    assert_eq!(
        acked, firsts,
        "every frame was acknowledged in the turn it arrived"
    );

    let (taken, waiting) = (driver.root.upper.order.len(), driver.root.lower.line());
    assert_eq!(taken, 1, "the upper machine took one");
    assert_eq!(
        taken + waiting,
        sent.len(),
        "and the lower machine has all the rest"
    );
    let root = driver.mem.root();
    assert_eq!(driver.mem.held(root), waiting * Size::Small.bytes());
    assert_eq!(driver.mem.used(root), driver.mem.held(root));
    assert_eq!(next, Some(Time(T0.0 + TICK)));

    // One more each tick, in order, until the line is empty.
    for tick in 1..sent.len() as u64 {
        let now = Time(T0.0 + tick * TICK);
        lab(&mut driver, now, now, |_, _| {});
        assert_eq!(
            driver.root.upper.order.len() + driver.root.lower.line(),
            sent.len()
        );
        assert_eq!(driver.root.upper.order.len() as u64, tick + 1);
    }
    assert_eq!(driver.root.upper.order, firsts);
    assert_eq!(driver.mem.used(root), 0);
}

/// Under a stream that takes nothing, the machine that turns datagrams
/// into a stream fills, and then stops taking. The datagrams beneath it
/// are then given back to the memory and counted, not held: the world
/// holds a fixed number of buffers however many frames arrive.
#[test]
fn under_a_stalled_stream_datagrams_are_dropped_and_counted() {
    let root = Over::new(Stall, Over::new(Reorder::default(), Wire::default()));
    let mut driver = Driver::new(root, Mem::heap(1 << 16));
    let frames = |from: u32, count: u32| -> Vec<Vec<u8>> {
        (from..from + count)
            .map(|n| [&[ADDR][..], &n.to_be_bytes(), b"bytes"].concat())
            .collect()
    };
    step(&mut driver, T0, &frames(0, 30));
    let held = |driver: &Driver<'_, _>| driver.mem.held(driver.mem.root()) / Size::Small.bytes();
    let (reorder, wire) = (&driver.root.lower.upper, &driver.root.lower.lower);
    assert_eq!(
        reorder.ready(),
        CAP,
        "the stream machine filled and stopped taking"
    );
    assert_eq!(
        held(&driver) as u64 + wire.dropped,
        30,
        "every frame is held or counted"
    );
    let before = held(&driver);
    assert!(
        before <= CAP + 1,
        "one more than the stream machine's own line, at most"
    );

    step(&mut driver, T0, &frames(30, 500));
    assert_eq!(
        held(&driver),
        before,
        "more frames do not grow what is held"
    );
    assert_eq!(held(&driver) as u64 + driver.root.lower.lower.dropped, 530);
    assert_eq!(driver.root.lower.upper.ready(), CAP);
}
