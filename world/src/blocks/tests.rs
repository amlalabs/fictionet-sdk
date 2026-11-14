use std::task::Poll;

use fictionet_buf::Fork;

use super::*;
use crate::time::Instant;
use crate::world::{BudgetId, Env, ProcId, Step, Turn, World};

/// The procs of these tests' worlds.
enum Proc {
    /// Waits for nothing: the owner enters it to use a `Blocks` it keeps
    /// outside the world.
    Idle,
    /// Takes one block of `len` bytes, and is done once it has it.
    Wants { blocks: Blocks, len: usize },
}

impl Step<(), Proc> for Proc {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, (), Proc>) -> Poll<()> {
        match self {
            Proc::Idle => Poll::Pending,
            Proc::Wants { blocks, len } => match blocks.take(&mut env.room(), *len) {
                Ok(piece) => {
                    blocks.give(piece);
                    Poll::Ready(())
                }
                Err(Refused { .. }) => Poll::Pending,
            },
        }
    }
}

/// A world with one node of `limit` bytes and one idle proc in it.
fn world(limit: usize) -> (World<(), Proc>, BudgetId, ProcId) {
    let mut world = World::new(());
    let node = world.budget(limit);
    let proc = world.spawn_in(node, Proc::Idle);
    (world, node, proc)
}

/// What `node` holds.
fn used(world: &World<(), Proc>, node: BudgetId) -> usize {
    world
        .view()
        .nodes()
        .find(|at| at.id == node)
        .expect("the node has not retired")
        .used
}

/// Runs `body` with the room of `proc`, as a step of it.
fn with<T>(world: &mut World<(), Proc>, proc: ProcId, body: impl FnOnce(&mut Room<'_>) -> T) -> T {
    world
        .enter(proc, |env| body(&mut env.room()))
        .expect("the proc has not retired")
}

/// Walks `blocks` through every call, with lengths of several classes,
/// and checks after each that the node holds exactly what the blocks are
/// charged, and that a refusal changed nothing.
fn the_ledger_holds<S: Source>(mut blocks: Blocks<S>) {
    let (mut world, node, proc) = world(1 << 20);
    let mut pieces = Vec::new();
    // A fixed walk over every call, with lengths of several classes.
    for round in 0..200usize {
        let len = (round * 37) % 700;
        with(&mut world, proc, |room| match round % 7 {
            0..=2 => {
                let before = (blocks.out(), blocks.spare());
                match blocks.take(room, len) {
                    Ok(piece) => pieces.push(piece),
                    // The node has room, so only the source refuses: it
                    // took back the free blocks to look for room, and
                    // nothing handed out changed.
                    Err(Refused { .. }) => {
                        assert_eq!(blocks.out(), before.0);
                        assert!(blocks.spare() <= before.1);
                    }
                }
            }
            3 => {
                if let Some(piece) = pieces.last() {
                    let half = piece.len() / 2;
                    let shared = blocks.share(piece, 0..half).expect("within the piece");
                    pieces.push(shared);
                }
            }
            4 => {
                if let Some(piece) = pieces.last_mut() {
                    let at = piece.len() / 3;
                    let rest = blocks.split(piece, at).expect("within the piece");
                    pieces.push(rest);
                }
            }
            5 => {
                if !pieces.is_empty() {
                    let piece = pieces.swap_remove(len % pieces.len());
                    blocks.give(piece);
                }
            }
            _ => blocks.shrink(room),
        });
        assert_eq!(used(&world, node), blocks.charged());
        assert_eq!(blocks.charged(), blocks.out() + blocks.spare());
    }
    for piece in pieces.drain(..) {
        blocks.give(piece);
    }
    assert_eq!(blocks.out(), 0);
    with(&mut world, proc, |room| blocks.shrink(room));
    assert_eq!(used(&world, node), 0);
}

#[test]
fn the_node_holds_exactly_what_blocks_from_the_heap_are_charged() {
    the_ledger_holds(Blocks::new());
}

#[test]
fn the_node_holds_exactly_what_blocks_from_a_region_are_charged() {
    // A region small enough that it refuses some takes of the walk.
    the_ledger_holds(Blocks::over(Region::new(8 << 10)));
}

#[test]
fn a_region_with_no_room_refuses_and_the_charge_is_as_it_was() {
    let (mut world, node, proc) = world(1 << 20);
    let mut blocks = Blocks::over(Region::new(1024));
    let kept = with(&mut world, proc, |room| blocks.take(room, 600)).unwrap();
    let charged = used(&world, node);
    assert!(with(&mut world, proc, |room| blocks.take(room, 600)).is_err());
    assert_eq!(used(&world, node), charged);
    assert_eq!(blocks.charged(), charged);
    // Once the first block is back, the region has the room.
    blocks.give(kept);
    let again = with(&mut world, proc, |room| blocks.take(room, 600)).unwrap();
    assert_eq!(used(&world, node), charged);
    blocks.give(again);
}

#[test]
fn free_blocks_of_one_size_make_room_in_a_region_for_another() {
    let (mut world, _, proc) = world(1 << 20);
    let mut blocks = Blocks::over(Region::new(1024));
    // Fill the region with small blocks, and give them all back: they
    // wait in the free lists, and the region itself has nothing left.
    let small: Vec<Piece> = (0..16)
        .map(|_| with(&mut world, proc, |room| blocks.take(room, 64)).unwrap())
        .collect();
    assert_eq!(blocks.source().free(), 0);
    for piece in small {
        blocks.give(piece);
    }
    let large = with(&mut world, proc, |room| blocks.take(room, 1000)).unwrap();
    assert_eq!(large.len(), 1000);
    blocks.give(large);
}

#[test]
fn a_block_given_back_is_used_again_with_no_change_to_the_charge() {
    let (mut world, node, proc) = world(1 << 20);
    let mut blocks = Blocks::new();
    let first = with(&mut world, proc, |room| blocks.take(room, 300)).unwrap();
    let charged = blocks.charged();
    blocks.give(first);
    assert_eq!(blocks.charged(), charged);
    assert_eq!(blocks.spare(), charged);
    let again = with(&mut world, proc, |room| blocks.take(room, 290)).unwrap();
    assert_eq!(blocks.charged(), charged);
    assert_eq!(blocks.spare(), 0);
    assert_eq!(used(&world, node), charged);
    // A block used again reads as a new one does.
    assert!(blocks.bytes(&again).iter().all(|byte| *byte == 0));
    blocks.give(again);
    with(&mut world, proc, |room| blocks.retire(room));
    assert_eq!(used(&world, node), 0);
}

#[test]
fn a_refused_take_changes_nothing() {
    let (mut world, node, proc) = world(1000);
    let mut blocks = Blocks::new();
    let held = with(&mut world, proc, |room| blocks.take(room, 500)).unwrap();
    let before = (blocks.charged(), used(&world, node));
    let refused = with(&mut world, proc, |room| blocks.take(room, 500));
    assert!(matches!(refused, Err(Refused { need }) if need > 500));
    assert_eq!((blocks.charged(), used(&world, node)), before);
    assert!(blocks.bytes(&held).len() == 500);
    blocks.give(held);
    with(&mut world, proc, |room| blocks.retire(room));
}

#[test]
fn a_proc_refused_a_block_waits_and_takes_it_when_room_comes() {
    let (mut world, node, holder) = world(1000);
    let mut theirs = Blocks::new();
    let held = with(&mut world, holder, |room| theirs.take(room, 500)).unwrap();
    world.spawn_in(
        node,
        Proc::Wants {
            blocks: Blocks::new(),
            len: 500,
        },
    );
    // No room: the proc is stepped, refused, and waits.
    assert_eq!(world.step(Instant::ZERO), Ok(Turn::Settled));
    assert_eq!(world.live(), 2);
    // Room comes: the world readies it, and it takes its block and ends.
    theirs.give(held);
    with(&mut world, holder, |room| theirs.shrink(room));
    assert_eq!(world.step(Instant::ZERO), Ok(Turn::Settled));
    assert_eq!(world.live(), 1);
    assert_eq!(used(&world, node), 0);
}

#[test]
fn bytes_that_arrive_with_their_charge_become_a_block_and_leave_as_one() {
    let (mut world, node, proc) = world(1 << 20);
    let mut blocks = Blocks::new();
    let arrived: Box<[u8]> = (0..=255u8).collect();
    // What a packet read with its charge brings: its bytes, and a charge
    // on the reader's node that is not the block's cost.
    for paid in [arrived.len() / 2, arrived.len() + 4 * BLOCK_COST] {
        let piece = with(&mut world, proc, |room| {
            let paid = room.charge(paid).expect("the node has room");
            blocks.adopt(room, arrived.clone(), paid)
        })
        .expect("the node has room for the block");
        assert_eq!(blocks.bytes(&piece), &arrived[..]);
        assert_eq!(used(&world, node), blocks.charged());
        let left = with(&mut world, proc, |room| blocks.part_with(room, piece))
            .expect("the sole piece of the whole block parts with it");
        assert_eq!(left, arrived);
        assert_eq!(blocks.charged(), 0);
        assert_eq!(used(&world, node), 0);
    }
}

#[test]
fn bytes_refused_for_room_come_back_with_their_charge_as_it_was() {
    let (mut world, node, proc) = world(300);
    let mut blocks = Blocks::new();
    let arrived: Box<[u8]> = vec![7; 280].into();
    let refused = with(&mut world, proc, |room| {
        let paid = room.charge(100).expect("the node has room");
        blocks.adopt(room, arrived.clone(), paid)
    });
    let (bytes, paid) = refused.expect_err("the node has no room for the block");
    assert_eq!(bytes, arrived);
    assert_eq!(paid.bytes(), 100);
    assert_eq!(used(&world, node), 100);
    assert_eq!(blocks.charged(), 0);
    with(&mut world, proc, |room| room.release(paid));
    assert_eq!(used(&world, node), 0);
}

#[test]
fn only_a_sole_piece_is_written_and_only_a_whole_block_leaves() {
    let (mut world, _, proc) = world(1 << 20);
    let mut blocks = Blocks::new();
    let mut piece = with(&mut world, proc, |room| {
        blocks.copy_of(room, b"hello world")
    })
    .unwrap();
    let tail = blocks.split(&mut piece, 5).unwrap();
    assert_eq!(blocks.bytes(&piece), b"hello");
    assert_eq!(blocks.bytes(&tail), b" world");
    assert!(blocks.bytes_mut(&mut piece).is_none());
    let piece = with(&mut world, proc, |room| blocks.part_with(room, piece))
        .expect_err("a shared block does not leave");
    blocks.give(tail);
    // The last piece writes again, and it still does not cover the block.
    let mut piece = piece;
    blocks.bytes_mut(&mut piece).unwrap().fill(b'x');
    assert_eq!(blocks.bytes(&piece), b"xxxxx");
    let piece = with(&mut world, proc, |room| blocks.part_with(room, piece))
        .expect_err("part of a block does not leave");
    blocks.give(piece);
    with(&mut world, proc, |room| blocks.retire(room));
}

#[test]
fn a_piece_of_a_block_that_has_gone_names_nothing() {
    let (mut world, _, proc) = world(1 << 20);
    let mut blocks = Blocks::new();
    let piece = with(&mut world, proc, |room| blocks.copy_of(room, b"first")).unwrap();
    let stale = piece.fork();
    blocks.give(piece);
    // The same place holds the next block.
    let next = with(&mut world, proc, |room| blocks.copy_of(room, b"second")).unwrap();
    let mut stale = stale;
    assert!(blocks.bytes(&stale).is_empty());
    assert!(blocks.bytes_mut(&mut stale).is_none());
    assert!(blocks.share(&stale, 0..1).is_none());
    let charged = blocks.charged();
    blocks.give(stale);
    assert_eq!(blocks.charged(), charged);
    assert_eq!(blocks.bytes(&next), b"second");
    blocks.give(next);
    with(&mut world, proc, |room| blocks.retire(room));
}

#[test]
fn a_fork_reads_the_same_bytes_and_writes_its_own() {
    let (mut world, _, proc) = world(1 << 20);
    let mut blocks = Blocks::new();
    let mut piece = with(&mut world, proc, |room| {
        blocks.copy_of(room, b"shared so far")
    })
    .unwrap();
    let mut fork = blocks.fork();
    let mut theirs = piece.fork();
    assert_eq!(fork.bytes(&theirs), blocks.bytes(&piece));
    assert_eq!(fork.charged(), blocks.charged());
    fork.bytes_mut(&mut theirs).unwrap().fill(b'f');
    assert_eq!(blocks.bytes(&piece), b"shared so far");
    blocks.bytes_mut(&mut piece).unwrap().fill(b'o');
    assert!(fork.bytes(&theirs).iter().all(|byte| *byte == b'f'));
    blocks.give(piece);
    with(&mut world, proc, |room| blocks.retire(room));
}
