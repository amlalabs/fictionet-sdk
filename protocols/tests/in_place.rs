//! A value written into a block of its proc: one proc of a plain world
//! owns its blocks, writes frames into them through a layer's `Env`, and
//! gives every block back.

use std::task::Poll;

use fictionet_layer::{Blocks, Env};
use fictionet_protocols::codec::{Lcg, Wire, write_piece};
use fictionet_protocols::modbus::{Error, Frame};
use fictionet_world::world::{self, Edge, Step, World, lab};

/// What the proc saw, for the test to read.
#[derive(Default)]
struct Seen {
    /// Frames written into a block that read back as themselves.
    written: usize,
    /// Frames the writer refused, with nothing left held.
    unwritable: usize,
    /// Takes the proc's budget had no room for.
    refused: usize,
}

/// Writes each frame into a block, reads it back, and gives the block
/// back.
struct Writer {
    blocks: Blocks,
    frames: Vec<Frame>,
}

impl Step<Seen, Writer> for Writer {
    type Output = ();

    fn step(&mut self, env: &mut world::Env<'_, Seen, Writer>) -> Poll<()> {
        let mut seen = Seen::default();
        for frame in &self.frames {
            let held = self.blocks.out();
            let mut layers = Env::new(&mut self.blocks, env.room());
            match write_piece(&mut layers, frame) {
                Ok(Ok(piece)) => {
                    assert_eq!(Frame::parse(layers.bytes(&piece)).as_ref(), Ok(frame));
                    assert_eq!(piece.len(), frame.to_bytes().unwrap().len());
                    layers.give(piece);
                    seen.written += 1;
                }
                Ok(Err(refused)) => {
                    assert!(refused.need > 0);
                    seen.refused += 1;
                }
                Err(error) => {
                    assert_eq!(frame.to_bytes(), Err(error));
                    seen.unwritable += 1;
                }
            }
            assert_eq!(self.blocks.out(), held, "a write left a block out");
        }
        let state = env.state();
        state.written += seen.written;
        state.unwritable += seen.unwritable;
        state.refused += seen.refused;
        std::mem::take(&mut self.blocks).retire(&mut env.room());
        Poll::Ready(())
    }
}

/// Frames of every size, some empty and some too long to write.
fn frames() -> Vec<Frame> {
    let mut rng = Lcg::new(17);
    (0..200)
        .map(|round| Frame {
            transaction: rng.next() as u16,
            unit: rng.next() as u8,
            pdu: match round % 10 {
                0 => Vec::new(),
                1 => vec![7; 300],
                _ => rng.bytes(250),
            },
        })
        .collect()
}

fn run(limit: usize) -> World<Seen, Writer> {
    let mut world = World::new(Seen::default());
    let node = world.budget(limit);
    world.spawn_in(
        node,
        Writer {
            blocks: Blocks::new(),
            frames: frames(),
        },
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    world
}

fn held(world: &World<Seen, Writer>) -> usize {
    world.view().nodes().map(|node| node.used).sum()
}

#[test]
fn a_frame_written_into_a_block_reads_back_and_the_block_goes_back() {
    let world = run(usize::MAX);
    let seen = world.state();
    assert_eq!(seen.refused, 0);
    assert!(seen.written > 0 && seen.unwritable > 0);
    assert_eq!(seen.written + seen.unwritable, frames().len());
    assert!(frames().iter().all(|frame| frame.to_bytes().is_ok()
        || matches!(frame.to_bytes(), Err(Error::EmptyPdu | Error::TooLong))));
    assert_eq!(held(&world), 0);
}

#[test]
fn a_proc_with_no_room_is_refused_and_holds_nothing() {
    let world = run(0);
    let seen = world.state();
    assert_eq!(seen.written, 0);
    assert!(seen.refused > 0);
    assert_eq!(seen.refused + seen.unwritable, frames().len());
    assert_eq!(held(&world), 0);
}
