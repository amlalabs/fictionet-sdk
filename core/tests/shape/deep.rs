//! Six machines deep: an echo of messages over a framer, over a stream
//! made of datagrams, tunnelled inside another stream made of datagrams,
//! over frames. The far end is plain code that shares nothing with them.

use fictionet_core::{Driver, Mem, Over};

use crate::far::Far;
use crate::send;
use crate::stack::{Framer, Reorder, Reply, Tunnel, Wire};

pub type Deep = Over<Reply, Over<Framer, Over<Reorder, Over<Tunnel, Over<Reorder, Wire>>>>>;

pub fn deep(memory: usize) -> Driver<Deep> {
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
    Driver::new(root, Mem::heap(memory))
}

fn messages() -> Vec<Vec<u8>> {
    (0..40usize)
        .map(|n| vec![n as u8; 1 + (n * 37) % 300])
        .collect()
}

/// Sends every frame and returns the messages the far end reads back.
fn echoed(world: &mut Driver<Deep>, far: &mut Far, frames: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut back = Vec::new();
    for frame in frames {
        for sent in send(world, std::slice::from_ref(frame)) {
            back.extend(far.receive(&sent));
        }
    }
    back
}

#[test]
fn every_message_comes_back_once_and_in_order() {
    for piece in [1_024, 40, 7] {
        let (mut world, mut far) = (deep(1 << 20), Far::new(2, piece));
        let messages = messages();
        let frames: Vec<Vec<u8>> = messages.iter().flat_map(|m| far.send(m)).collect();
        assert_eq!(echoed(&mut world, &mut far, &frames), messages);
        assert_eq!(world.root.upper.seen as usize, messages.len());
        assert_eq!(world.dropped, 0);
        assert_eq!(world.mem.used(world.mem.root()), 0, "nothing is kept");
        assert_eq!(world.mem.audit(), Ok(()));
    }
}

#[test]
fn a_message_that_arrives_whole_is_never_copied() {
    let (mut world, mut far) = (deep(1 << 20), Far::new(2, 1_024));
    let messages = messages();
    let frames: Vec<Vec<u8>> = messages.iter().flat_map(|m| far.send(m)).collect();
    assert_eq!(frames.len(), messages.len(), "one frame for each message");
    assert_eq!(echoed(&mut world, &mut far, &frames), messages);
    let framer = &world.root.lower.upper;
    let tunnel = &world.root.lower.lower.lower.upper;
    assert_eq!((framer.lengths.joined, tunnel.lengths.joined), (0, 0));
}

#[test]
fn datagrams_out_of_order_and_repeated_change_nothing() {
    let (mut world, mut far) = (deep(1 << 20), Far::new(2, 40));
    let messages = messages();
    let mut frames: Vec<Vec<u8>> = messages.iter().flat_map(|m| far.send(m)).collect();
    for pair in frames.chunks_mut(2) {
        pair.reverse();
    }
    let repeated: Vec<Vec<u8>> = frames
        .iter()
        .enumerate()
        .flat_map(|(n, frame)| vec![frame.clone(); 1 + n % 2])
        .collect();
    assert_eq!(echoed(&mut world, &mut far, &repeated), messages);
    let bottom = &world.root.lower.lower.lower.lower.upper;
    assert!(
        bottom.repeats > 0,
        "the repeats were seen and not passed on"
    );
    assert_eq!(world.mem.used(world.mem.root()), 0);
    assert_eq!(world.mem.audit(), Ok(()));
}
