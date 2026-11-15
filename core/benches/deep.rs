//! The deepest stack of the shape tests, measured: an echo of messages
//! over a framer, over a stream made of datagrams, tunnelled inside
//! another stream made of datagrams, over frames. Six machines up and six
//! down for every message.

#[path = "../tests/shape/far.rs"]
mod far;
#[path = "../tests/shape/stack.rs"]
mod stack;

use divan::counter::{BytesCount, ItemsCount};
use divan::{AllocProfiler, Bencher};
use fictionet_core::{Driver, Mem, Over, Time};

use far::Far;
use stack::{Framer, Reorder, Reply, Tunnel, Wire};

#[global_allocator]
static ALLOCATIONS: AllocProfiler = AllocProfiler::system();

type Deep = Over<Reply, Over<Framer, Over<Reorder, Over<Tunnel, Over<Reorder, Wire>>>>>;

/// The messages of one sample, and the bytes of each.
const MESSAGES: usize = 1_000;
const LENGTH: usize = 64;

fn main() {
    divan::main();
}

fn world() -> Driver<Deep> {
    let root = Over::new(
        Reply::default(),
        Over::new(
            Framer::default(),
            Over::new(
                Reorder::default(),
                Over::new(
                    Tunnel::default(),
                    Over::new(Reorder::default(), Wire::default()),
                ),
            ),
        ),
    );
    Driver::new(root, Mem::heap(1 << 20))
}

/// One frame for each message: the far end puts a whole message in one
/// datagram at each layer.
fn frames() -> Vec<Vec<u8>> {
    let mut far = Far::new(2, 1_024);
    (0..MESSAGES)
        .flat_map(|n| far.send(&[n as u8; LENGTH]))
        .collect()
}

/// Every message goes up through the six machines, is echoed, and comes
/// down through them again as one frame. One driver step for each.
#[divan::bench]
fn echo_through_six_machines(bencher: Bencher) {
    bencher
        .counter(BytesCount::new(MESSAGES * LENGTH))
        .counter(ItemsCount::new(MESSAGES))
        .with_inputs(|| (world(), frames()))
        .bench_local_values(|(mut driver, frames)| {
            let mut out = 0usize;
            for frame in &frames {
                driver.step(Time(0), [frame.as_slice()], |sent| out += sent.len());
            }
            divan::black_box(out);
            driver
        });
}

/// The measured run does what it is meant to: every message is answered
/// once, in order, by one frame, no machine dropped or copied anything,
/// and the world then holds nothing.
#[divan::bench(sample_count = 1, sample_size = 1)]
fn the_measured_run_is_an_echo() {
    let (mut driver, frames) = (world(), frames());
    let mut far = Far::new(2, 1_024);
    let mut back = Vec::new();
    let mut sent = 0;
    for frame in &frames {
        driver.step(Time(0), [frame.as_slice()], |frame| {
            sent += 1;
            back.extend(far.receive(frame));
        });
    }
    let expected: Vec<Vec<u8>> = (0..MESSAGES).map(|n| vec![n as u8; LENGTH]).collect();
    assert_eq!(back, expected);
    assert_eq!(sent, MESSAGES, "one frame out for each message");
    assert_eq!(driver.root.upper.seen as usize, MESSAGES);
    let framer = &driver.root.lower.upper;
    let tunnel = &driver.root.lower.lower.lower.upper;
    assert_eq!((framer.lengths.joined, tunnel.lengths.joined), (0, 0));
    for reorder in [
        &driver.root.lower.lower.upper,
        &driver.root.lower.lower.lower.lower.upper,
    ] {
        assert_eq!((reorder.repeats, reorder.dropped), (0, 0));
    }
    assert_eq!(driver.root.lower.lower.lower.lower.lower.dropped, 0);
    assert_eq!(driver.dropped, 0);
    assert_eq!(driver.mem.used(driver.mem.root()), 0);
    assert_eq!(driver.mem.audit(), Ok(()));
}
