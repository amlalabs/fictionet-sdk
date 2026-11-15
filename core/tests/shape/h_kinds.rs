//! (h) Kinds. One framer, written against a stream, composed unchanged
//! over two different machines that give a stream. A machine that turns
//! datagrams into a stream. And the recursion: a tunnel that turns a
//! stream back into datagrams, with the same machines stacked on it
//! again.

use fictionet_core::{Driver, Heap, Machine, Mem, Over, frames};

use crate::far::Far;
use crate::machines::Carry;
use crate::stack::{Framer, Reorder, Reply, Tunnel, Wire};
use crate::{T0, run};

/// The framer over frames in arrival order.
type OverCarry = Over<Reply, Over<Framer, Carry>>;
/// The same framer over datagrams put back in order.
type OverReorder = Over<Reply, Over<Framer, Over<Reorder, Wire>>>;
/// The recursion: a stream, tunnelled as datagrams inside another stream.
pub type Deep = Over<Reply, Over<Framer, Over<Reorder, Over<Tunnel, Over<Reorder, Wire>>>>>;

/// Some messages of different lengths, the empty one among them.
pub fn messages(count: usize) -> Vec<Vec<u8>> {
    (0..count)
        .map(|n| (0..(n * 7) % 60).map(|at| (n * 31 + at) as u8).collect())
        .collect()
}

/// Sends every message through the far end, with the frames of each
/// batch out of order and some of them twice, and checks that the echo at
/// the top answered each message once, in order.
pub fn echoes_each_message_once_in_order<
    R: Machine<FromBelow = frames::Up<<R as Machine>::Fact>, ToBelow = frames::Down>,
>(
    root: R,
    layers: usize,
    piece: usize,
    count: usize,
) -> Driver<R, Heap> {
    let mut driver = Driver::new(root, Mem::heap(1 << 20));
    let mut far = Far::new(layers, piece);
    let sent = messages(count);
    let mut back = Vec::new();
    for message in &sent {
        let frames = far.send(message);
        for batch in frames.chunks(4) {
            let mut mixed = batch.to_vec();
            mixed.reverse();
            mixed.push(batch[0].clone());
            mixed.insert(1, batch[batch.len() - 1].clone());
            for frame in run(&mut driver, T0, &mixed) {
                back.extend(far.receive(&frame));
            }
        }
    }
    assert_eq!(back, sent);
    driver
}

#[test]
fn the_framer_over_frames_in_order() {
    let mut driver = Driver::new(
        OverCarry::new(
            Reply::default(),
            Over::new(Framer::default(), Carry::default()),
        ),
        Mem::heap(1 << 16),
    );
    let sent = messages(20);
    let mut stream = Vec::new();
    for message in &sent {
        stream.extend((message.len() as u16).to_be_bytes());
        stream.extend(message);
    }
    let frames: Vec<Vec<u8>> = stream.chunks(11).map(<[u8]>::to_vec).collect();
    let mut back = Vec::new();
    for frame in &frames {
        back.extend(run(&mut driver, T0, std::slice::from_ref(frame)).concat());
    }
    assert_eq!(
        back, stream,
        "the echo of every whole message is the stream itself"
    );
    assert_eq!(driver.root.upper.seen as usize, sent.len());
}

#[test]
fn the_same_framer_over_datagrams_out_of_order_and_repeated() {
    let root = OverReorder::new(
        Reply::default(),
        Over::new(
            Framer::default(),
            Over::new(Reorder::default(), Wire::default()),
        ),
    );
    let driver = echoes_each_message_once_in_order(root, 1, 5, 40);
    let reorder = &driver.root.lower.lower.upper;
    assert!(
        reorder.repeats > 0,
        "the repeats reached it and it dropped them"
    );
    assert_eq!(reorder.dropped, 0);
}

pub fn deep() -> Deep {
    Over::new(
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
    )
}

#[test]
fn the_recursion_a_stream_inside_a_stream() {
    let driver = echoes_each_message_once_in_order(deep(), 2, 9, 40);
    assert_eq!(driver.root.upper.seen, 40);
}

/// The same stack with two more tunnels in it: ten machines deep. It
/// compiles from the types alone, and it passes.
type Ten = Over<
    Reply,
    Over<
        Framer,
        Over<
            Reorder,
            Over<
                Tunnel,
                Over<Reorder, Over<Tunnel, Over<Reorder, Over<Tunnel, Over<Reorder, Wire>>>>>,
            >,
        >,
    >,
>;

#[test]
fn ten_machines_deep() {
    let root: Ten = Over::new(
        Reply::default(),
        Over::new(
            Framer::default(),
            Over::new(
                Reorder::default(),
                Over::new(
                    Tunnel::default(),
                    Over::new(
                        Reorder::default(),
                        Over::new(
                            Tunnel::default(),
                            Over::new(
                                Reorder::default(),
                                Over::new(
                                    Tunnel::default(),
                                    Over::new(Reorder::default(), Wire::default()),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let driver = echoes_each_message_once_in_order(root, 4, 40, 12);
    assert_eq!(driver.root.upper.seen, 12);
}
