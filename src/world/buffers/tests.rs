//! Tests of the buffer table: who pays for a block, when payment moves,
//! and what retiring, windows and pools do.

use std::task::Poll;

use fictionet_buf::{Bytes, Fork, Kept};

use crate::world::{BudgetId, Env, Handed, ProcId, Step, Turn, World};

/// A proc that does nothing of its own: the tests make its moves for it
/// ([`World::enter`]). It counts the times it was stepped, which is how a
/// test sees that it was rung.
#[derive(Fork, Default)]
struct Holder {
    stepped: u32,
}

impl Step<(), Holder> for Holder {
    type Output = ();

    fn step(&mut self, _: &mut Env<'_, (), Holder>) -> Poll<()> {
        self.stepped += 1;
        Poll::Pending
    }
}

/// A world of two holders, each in a node of its own with `limit` bytes.
fn two(limit: usize) -> (World<(), Holder>, [ProcId; 2], [BudgetId; 2]) {
    let mut world = World::new(());
    let nodes = [world.budget(limit), world.budget(limit)];
    let procs = nodes.map(|node| world.spawn_in(node, Holder::default()));
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    (world, procs, nodes)
}

/// A world of two holders, each in a node of its own with one of
/// `limits`, under one node with `limit` bytes, which a third holder is
/// in: the third holder, the two, the node above, and the two nodes.
fn siblings(
    limit: usize,
    limits: [usize; 2],
) -> (World<(), Holder>, ProcId, [ProcId; 2], BudgetId, [BudgetId; 2]) {
    let mut world = World::new(());
    let above = world.budget(limit);
    let top = world.spawn_in(above, Holder::default());
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    let (procs, nodes) = as_proc(&mut world, top, |env| {
        let nodes = limits.map(|limit| env.child_budget(limit));
        (nodes.map(|node| env.spawn_in(node, Holder::default())), nodes)
    });
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    (world, top, procs, above, nodes)
}

/// The bytes `node` holds.
fn used(world: &World<(), Holder>, node: BudgetId) -> usize {
    world
        .view()
        .nodes()
        .find(|view| view.id == node)
        .map_or(0, |view| view.used)
}

/// The node `proc` charges: its own, under the node it was spawned into.
fn own(world: &World<(), Holder>, proc: ProcId) -> BudgetId {
    let view = world.view().procs().find(|view| view.id == proc);
    view.expect("the proc is live").budget
}

/// Makes `proc`'s moves.
fn as_proc<T>(
    world: &mut World<(), Holder>,
    proc: ProcId,
    body: impl FnOnce(&mut Env<'_, (), Holder>) -> T,
) -> T {
    world.enter(proc, body).expect("the proc is live")
}

#[test]
fn a_block_is_paid_for_whole_until_its_last_piece_goes() {
    let (mut world, [a, _], [node, _]) = two(100);
    let mut kept = as_proc(&mut world, a, |env| env.room().block(8, 64)).unwrap();
    assert_eq!(
        (used(&world, node), kept.capacity(), kept.len()),
        (64, 64, 0)
    );
    kept.extend_within(b"hello world").unwrap();
    kept.prepend(2).unwrap().copy_from_slice(b"> ");
    assert_eq!(&*kept, b"> hello world");
    let front = as_proc(&mut world, a, |env| env.room().split(&mut kept, 7));
    assert_eq!((&*front, &*kept), (&b"> hello"[..], &b" world"[..]));
    let buffer = world.view().buffers().next().unwrap();
    assert_eq!((buffer.pieces, buffer.node), (2, Some(own(&world, a))));
    as_proc(&mut world, a, |env| env.room().let_go(front));
    assert_eq!(used(&world, node), 64);
    as_proc(&mut world, a, |env| env.room().let_go(kept));
    assert_eq!(used(&world, node), 0);
    assert!(world.view().no_buffers());
}

#[test]
fn a_block_that_does_not_fit_is_not_made_and_its_proc_waits_for_room() {
    let (mut world, [a, _], [node, _]) = two(100);
    let first = as_proc(&mut world, a, |env| env.room().block(0, 60)).unwrap();
    assert!(as_proc(&mut world, a, |env| env.room().block(0, 60)).is_none());
    assert!(as_proc(&mut world, a, |env| env.room().copy_of(&[7; 41])).is_none());
    assert_eq!(used(&world, node), 60);
    assert_eq!(world.view().buffers().count(), 1);
    let waits = world.view().procs().find(|proc| proc.id == a).unwrap().room;
    assert_eq!(waits, Some(41));
    as_proc(&mut world, a, |env| env.room().let_go(first));
    assert_eq!(used(&world, node), 0);
}

#[test]
fn admitting_the_only_piece_moves_its_charge_to_the_new_payer() {
    let (mut world, [a, b], [from, to]) = two(100);
    let kept = as_proc(&mut world, a, |env| env.room().copy_of(&[1; 70])).unwrap();
    // The receiver's node is too full: nothing moves, and nothing is lost.
    let filler = as_proc(&mut world, b, |env| env.room().block(0, 40)).unwrap();
    let kept = as_proc(&mut world, b, |env| env.room().admit(kept)).unwrap_err();
    assert_eq!((used(&world, from), used(&world, to)), (70, 40));
    as_proc(&mut world, b, |env| env.room().let_go(filler));
    let kept = as_proc(&mut world, b, |env| env.room().admit(kept)).unwrap();
    assert_eq!((used(&world, from), used(&world, to)), (0, 70));
    assert_eq!(
        world.view().buffers().next().unwrap().node,
        Some(own(&world, b))
    );
    // Its own node pays already: nothing moves.
    let kept = as_proc(&mut world, b, |env| env.room().admit(kept)).unwrap();
    assert_eq!((used(&world, from), used(&world, to)), (0, 70));
    // Whoever holds the last piece lets it go, and the payer is given it back.
    as_proc(&mut world, a, |env| env.room().let_go(kept));
    assert_eq!((used(&world, from), used(&world, to)), (0, 0));
}

#[test]
fn admitting_a_shared_piece_copies_it_and_leaves_the_rest_with_their_payer() {
    let (mut world, [a, b], [from, to]) = two(100);
    let mut whole = as_proc(&mut world, a, |env| env.room().copy_of(&[3; 50])).unwrap();
    let part = as_proc(&mut world, a, |env| env.room().split(&mut whole, 10));
    let part = as_proc(&mut world, b, |env| env.room().admit(part)).unwrap();
    // The copy is of the piece's bytes alone, and the old buffer keeps
    // its one payer and its other piece.
    assert_eq!((used(&world, from), used(&world, to)), (50, 10));
    assert_eq!((part.capacity(), &*part), (10, &[3; 10][..]));
    assert!(!part.bytes().shares(whole.bytes()));
    let pieces: Vec<u32> = world.view().buffers().map(|buffer| buffer.pieces).collect();
    assert_eq!(pieces, [1, 1]);
    as_proc(&mut world, a, |env| env.room().let_go(whole));
    as_proc(&mut world, b, |env| env.room().let_go(part));
    assert_eq!((used(&world, from), used(&world, to)), (0, 0));
    assert!(world.view().no_buffers());
}

#[test]
fn retiring_the_payer_takes_its_buffers_out_and_their_pieces_name_nothing() {
    let (mut world, [a, b], [from, to]) = two(100);
    let mut kept = as_proc(&mut world, a, |env| env.room().copy_of(&[9; 30])).unwrap();
    let other = as_proc(&mut world, a, |env| env.room().split(&mut kept, 5));
    world.cancel(a);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    assert_eq!(used(&world, from), 0);
    assert!(world.view().no_buffers());
    // Letting go of a piece of a buffer that is gone does nothing.
    as_proc(&mut world, b, |env| env.room().let_go(other));
    assert_eq!((used(&world, from), used(&world, to)), (0, 0));
    // A holder that keeps such a piece pays for its block afresh.
    let kept = as_proc(&mut world, b, |env| env.room().admit(kept)).unwrap();
    assert_eq!(used(&world, to), 30);
    as_proc(&mut world, b, |env| env.room().let_go(kept));
    assert_eq!(used(&world, to), 0);
}

#[test]
fn a_window_pays_once_and_its_credit_returns_at_the_last_release() {
    let (mut world, [a, b], [receiver, handler]) = two(100);
    let window = as_proc(&mut world, a, |env| env.room().window(40)).unwrap();
    assert_eq!(used(&world, receiver), 40);
    let kept = as_proc(&mut world, a, |env| env.room().copy_in(window, &[5; 30])).unwrap();
    // Nothing more is charged, and the window has ten bytes left.
    assert_eq!(used(&world, receiver), 40);
    assert!(as_proc(&mut world, a, |env| env.room().copy_in(window, &[5; 11])).is_none());
    // The handler takes the bytes over: its node pays, the window has its
    // room again, and no credit has returned.
    let kept = as_proc(&mut world, b, |env| env.room().admit(kept)).unwrap();
    assert_eq!((used(&world, receiver), used(&world, handler)), (40, 30));
    assert_eq!(world.view().windows().next().unwrap().used, 0);
    assert_eq!(as_proc(&mut world, a, |env| env.room().credit(window)), 0);
    let before = world.part(a).unwrap().stepped;
    as_proc(&mut world, b, |env| env.room().let_go(kept));
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    // The owner was rung, and takes the credit once.
    assert!(world.part(a).unwrap().stepped > before);
    assert_eq!(as_proc(&mut world, a, |env| env.room().credit(window)), 30);
    assert_eq!(as_proc(&mut world, a, |env| env.room().credit(window)), 0);
    as_proc(&mut world, a, |env| env.room().close_window(window));
    assert_eq!((used(&world, receiver), used(&world, handler)), (0, 0));
    assert!(world.view().no_buffers());
}

#[test]
fn credit_a_buffer_owes_returns_when_its_payer_retires() {
    let (mut world, [a, b], [receiver, handler]) = two(100);
    let window = as_proc(&mut world, a, |env| env.room().window(40)).unwrap();
    let kept = as_proc(&mut world, a, |env| env.room().copy_in(window, &[5; 30])).unwrap();
    let kept = as_proc(&mut world, b, |env| env.room().admit(kept)).unwrap();
    // The handler ends in the middle of things, and its piece is dropped.
    world.cancel(b);
    drop(kept);
    let before = world.part(a).unwrap().stepped;
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    assert_eq!((used(&world, receiver), used(&world, handler)), (40, 0));
    assert!(world.part(a).unwrap().stepped > before);
    assert_eq!(as_proc(&mut world, a, |env| env.room().credit(window)), 30);
}

#[test]
fn a_closed_window_pays_until_the_last_buffer_in_it_goes() {
    let (mut world, [a, b], [receiver, _]) = two(100);
    let window = as_proc(&mut world, a, |env| env.room().window(40)).unwrap();
    let kept = as_proc(&mut world, a, |env| env.room().copy_in(window, &[5; 30])).unwrap();
    as_proc(&mut world, a, |env| env.room().close_window(window));
    assert_eq!(used(&world, receiver), 40);
    assert!(as_proc(&mut world, a, |env| env.room().copy_in(window, &[5; 1])).is_none());
    as_proc(&mut world, b, |env| env.room().let_go(kept));
    assert_eq!(used(&world, receiver), 0);
    assert!(world.view().no_buffers());
}

#[test]
fn bytes_put_in_a_window_are_paid_for_by_it_and_by_nothing_else() {
    let (mut world, [a, b], [receiver, sender]) = two(100);
    let window = as_proc(&mut world, a, |env| env.room().window(40)).unwrap();
    let kept = as_proc(&mut world, b, |env| env.room().block(4, 64)).unwrap();
    let mut kept = kept;
    kept.extend_within(&[8; 20]).unwrap();
    let kept = as_proc(&mut world, a, |env| env.room().admit_in(window, kept)).unwrap();
    // The window pays for the bytes and no spare room.
    assert_eq!((used(&world, receiver), used(&world, sender)), (40, 0));
    assert_eq!((kept.capacity(), &*kept), (20, &[8; 20][..]));
    assert_eq!(world.view().windows().next().unwrap().used, 20);
    as_proc(&mut world, a, |env| env.room().let_go(kept));
    assert_eq!(as_proc(&mut world, a, |env| env.room().credit(window)), 20);
}

#[test]
fn a_pooled_block_goes_back_to_its_pool_and_one_node_pays_for_it_throughout() {
    let (mut world, [a, b], [owner, taker]) = two(100);
    let pool = as_proc(&mut world, a, |env| env.room().pool(32, 1));
    assert_eq!(used(&world, owner), 0);
    let kept = as_proc(&mut world, b, |env| env.room().take(pool, 4)).unwrap();
    let block = kept.bytes().as_ptr() as usize - 4;
    assert_eq!((used(&world, owner), used(&world, taker)), (0, 32));
    as_proc(&mut world, b, |env| env.room().let_go(kept));
    // The pool keeps the block, and its node pays for it now.
    assert_eq!((used(&world, owner), used(&world, taker)), (32, 0));
    assert_eq!(world.view().pools().next().unwrap().idle, 1);
    let again = as_proc(&mut world, b, |env| env.room().take(pool, 0)).unwrap();
    assert_eq!(again.bytes().as_ptr() as usize, block);
    assert_eq!((used(&world, owner), used(&world, taker)), (0, 32));
    // A second block while the first is out is a new one, and the pool
    // keeps only as many as it was made to.
    let second = as_proc(&mut world, b, |env| env.room().take(pool, 0)).unwrap();
    assert_eq!(used(&world, taker), 64);
    as_proc(&mut world, b, |env| env.room().let_go(again));
    as_proc(&mut world, b, |env| env.room().let_go(second));
    assert_eq!((used(&world, owner), used(&world, taker)), (32, 0));
    as_proc(&mut world, a, |env| env.room().close_pool(pool));
    assert_eq!(used(&world, owner), 0);
    assert!(world.view().no_buffers());
}

#[test]
fn a_pool_serves_its_own_full_node_with_the_charge_it_holds() {
    let (mut world, [a, _], [node, _]) = two(32);
    let pool = as_proc(&mut world, a, |env| env.room().pool(32, 2));
    let kept = as_proc(&mut world, a, |env| env.room().take(pool, 0)).unwrap();
    // The node is full. The block goes back and comes out again with
    // nothing charged and nothing given back between.
    as_proc(&mut world, a, |env| env.room().let_go(kept));
    assert_eq!(used(&world, node), 32);
    let kept = as_proc(&mut world, a, |env| env.room().take(pool, 0)).unwrap();
    assert_eq!(used(&world, node), 32);
    as_proc(&mut world, a, |env| env.room().let_go(kept));
    as_proc(&mut world, a, |env| env.room().close_pool(pool));
    assert_eq!(used(&world, node), 0);
}

#[test]
fn a_block_another_view_shares_is_not_written_and_not_pooled() {
    let (mut world, [a, _], [node, _]) = two(100);
    let pool = as_proc(&mut world, a, |env| env.room().pool(16, 1));
    let mut kept = as_proc(&mut world, a, |env| env.room().take(pool, 0)).unwrap();
    kept.extend_within(b"abc").unwrap();
    let reader: Bytes = kept.bytes().clone();
    assert!(kept.get_mut().is_none());
    assert_eq!(kept.extend_within(b"d"), Err(0));
    // Writing copies first, into a block the node pays for, and lets the
    // shared one go.
    as_proc(&mut world, a, |env| {
        env.room().make_mut(&mut kept).unwrap()[0] = b'x';
    });
    assert_eq!((&*kept, &*reader), (&b"xbc"[..], &b"abc"[..]));
    // The reader still views the pooled block, so the pool did not take
    // it back: it was freed of its payment, and the pool pays for nothing.
    assert_eq!(world.view().pools().next().unwrap().idle, 0);
    assert_eq!(used(&world, node), 3);
    as_proc(&mut world, a, |env| env.room().let_go(kept));
    assert_eq!(used(&world, node), 0);
}

#[test]
fn a_fork_has_its_own_table_and_shares_no_writable_bytes() {
    let (mut world, [a, _], [node, _]) = two(100);
    let mut kept = as_proc(&mut world, a, |env| env.room().block(0, 16)).unwrap();
    kept.extend_within(b"one").unwrap();
    let mut fork = world.fork();
    let mut forked: Kept = kept.fork();
    // Neither world writes bytes the other can see.
    assert!(kept.get_mut().is_none() && forked.get_mut().is_none());
    as_proc(&mut fork, a, |env| {
        env.room()
            .make_mut(&mut forked)
            .unwrap()
            .copy_from_slice(b"two");
    });
    assert_eq!((&*kept, &*forked), (&b"one"[..], &b"two"[..]));
    // The fork let its piece of the shared block go and pays for its copy.
    // The original pays as before.
    assert_eq!((used(&world, node), used(&fork, node)), (16, 3));
    as_proc(&mut fork, a, |env| env.room().let_go(forked));
    assert_eq!((used(&world, node), used(&fork, node)), (16, 0));
    assert!(fork.view().no_buffers() && !world.view().no_buffers());
    as_proc(&mut world, a, |env| env.room().let_go(kept));
    assert!(world.view().no_buffers());
}

#[test]
fn a_child_node_bounds_its_own_buffers_and_retiring_it_gives_everything_back() {
    let (mut world, [a, _], [node, _]) = two(100);
    let child = as_proc(&mut world, a, |env| env.room().child_budget(10));
    let mut kept = as_proc(&mut world, a, |env| env.room().within(child).block(0, 8)).unwrap();
    kept.extend_within(&[4; 8]).unwrap();
    // The child's bytes count in the connection's node too, and the
    // child's own limit refuses what the connection's would take.
    assert_eq!(used(&world, node), 8);
    assert!(
        as_proc(&mut world, a, |env| env
            .room()
            .within(child)
            .copy_of(&[1; 3]))
        .is_none()
    );
    let beside = as_proc(&mut world, a, |env| env.room().copy_of(&[1; 3])).unwrap();
    assert_eq!(used(&world, node), 11);
    // A window and a pool made through the child's view are the child's.
    let window = as_proc(&mut world, a, |env| env.room().within(child).window(2)).unwrap();
    assert_eq!(world.view().windows().next().unwrap().node, child);
    // A buffer the connection pays for moves to the child at admit.
    as_proc(&mut world, a, |env| {
        env.room().within(child).close_window(window)
    });
    let part = as_proc(&mut world, a, |env| env.room().split(&mut kept, 6));
    as_proc(&mut world, a, |env| env.room().let_go(part));
    as_proc(&mut world, a, |env| env.room().let_go(kept));
    let beside = as_proc(&mut world, a, |env| env.room().within(child).admit(beside)).unwrap();
    assert_eq!(world.view().buffers().next().unwrap().node, Some(child));
    let more = as_proc(&mut world, a, |env| env.room().within(child).block(0, 7)).unwrap();
    assert_eq!(used(&world, node), 10);
    // One call ends the child: nothing of it is walked.
    as_proc(&mut world, a, |env| env.room().retire(child));
    assert_eq!(used(&world, node), 0);
    assert!(world.view().no_buffers());
    as_proc(&mut world, a, |env| {
        env.room().let_go(beside);
        env.room().let_go(more);
        assert!(env.room().within(child).block(0, 1).is_none());
    });
    assert_eq!(used(&world, node), 0);
    assert!(world.next_misstep().is_none());
}

#[test]
fn a_bare_charge_is_admitted_as_a_piece_is() {
    let (mut world, [a, b], [from, to]) = two(100);
    let charge = as_proc(&mut world, a, |env| env.charge(70)).unwrap();
    let filler = as_proc(&mut world, b, |env| env.charge(40)).unwrap();
    // No room: the charge comes back as it was, and its payer still pays.
    let charge = as_proc(&mut world, b, |env| env.room().admit_charge(charge)).unwrap_err();
    assert_eq!((used(&world, from), used(&world, to)), (70, 40));
    as_proc(&mut world, b, |env| env.release(filler));
    let charge = as_proc(&mut world, b, |env| env.room().admit_charge(charge)).unwrap();
    assert_eq!((used(&world, from), used(&world, to)), (0, 70));
    // It is the receiver's own now: it admits it again for nothing, and
    // gives it back itself.
    as_proc(&mut world, b, |env| {
        let charge = env.room().admit_charge(charge).unwrap();
        env.release(charge);
    });
    assert_eq!((used(&world, from), used(&world, to)), (0, 0));
    assert!(world.next_misstep().is_none());
}

#[test]
fn a_charge_whose_payer_retired_is_paid_for_afresh() {
    let (mut world, [a, b], [from, to]) = two(100);
    let charge = as_proc(&mut world, a, |env| env.charge(20)).unwrap();
    world.cancel(a);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    let charge = as_proc(&mut world, b, |env| env.room().admit_charge(charge)).unwrap();
    assert_eq!((used(&world, from), used(&world, to)), (0, 20));
    as_proc(&mut world, b, |env| env.release(charge));
    assert_eq!(used(&world, to), 0);
    assert!(world.next_misstep().is_none());
}

#[test]
fn two_procs_under_one_full_node_hand_bytes_to_each_other() {
    let (mut world, _, [a, b], above, [from, to]) = siblings(100, [100, 100]);
    let charge = as_proc(&mut world, a, |env| env.charge(60)).unwrap();
    let kept = as_proc(&mut world, a, |env| env.room().copy_of(&[7; 40])).unwrap();
    // The node above both is full, and stays exactly full: what moves
    // under it takes no room in it.
    assert_eq!(used(&world, above), 100);
    let charge = as_proc(&mut world, b, |env| env.room().admit_charge(charge)).unwrap();
    assert_eq!(
        (used(&world, above), used(&world, from), used(&world, to)),
        (100, 40, 60)
    );
    let kept = as_proc(&mut world, b, |env| env.room().admit(kept)).unwrap();
    assert_eq!(
        (used(&world, above), used(&world, from), used(&world, to)),
        (100, 0, 100)
    );
    assert_eq!(charge.node(), own(&world, b));
    // A charge made anew still needs room all the way up.
    assert!(as_proc(&mut world, a, |env| env.charge(1)).is_none());
    as_proc(&mut world, b, |env| {
        env.release(charge);
        env.room().let_go(kept);
    });
    assert_eq!(used(&world, above), 0);
    assert!(world.view().no_buffers());
    assert!(world.next_misstep().is_none());
}

#[test]
fn a_group_is_admitted_whole_or_not_at_all() {
    let (mut world, top, [a, b], above, [from, to]) = siblings(80, [100, 70]);
    let (charge, kept, mut shared) = as_proc(&mut world, a, |env| {
        let charge = env.charge(20).unwrap();
        let kept = env.room().copy_of(&[1; 20]).unwrap();
        (charge, kept, env.room().copy_of(&[2; 20]).unwrap())
    });
    let part = as_proc(&mut world, a, |env| env.room().split(&mut shared, 5));
    let filler = as_proc(&mut world, b, |env| env.charge(20)).unwrap();
    assert_eq!(
        (used(&world, above), used(&world, from), used(&world, to)),
        (80, 60, 20)
    );
    // The receiver's node has room for the charge and for the piece, and
    // not for the copy of the shared piece with them: nothing moves.
    let mut group = [
        Handed::Charge(charge),
        Handed::Kept(kept),
        Handed::Kept(part),
    ];
    let buffers = |world: &World<(), Holder>| -> Vec<(Option<BudgetId>, u32)> {
        world
            .view()
            .buffers()
            .map(|buffer| (buffer.node, buffer.pieces))
            .collect()
    };
    let before = buffers(&world);
    assert!(!as_proc(&mut world, b, |env| env.room().admit_all(&mut group)));
    assert_eq!(
        (used(&world, above), used(&world, from), used(&world, to)),
        (80, 60, 20)
    );
    assert_eq!(buffers(&world), before);
    let [Handed::Charge(charge), _, _] = &group else {
        unreachable!()
    };
    assert_eq!(charge.node(), own(&world, a));
    // The receiver waits for room in its own node, the one that refused.
    // The node above is full, and the group needs only five bytes of it.
    let stepped = world.part(b).unwrap().stepped;
    as_proc(&mut world, top, |env| env.release(filler));
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    assert!(world.part(b).unwrap().stepped > stepped);
    assert!(as_proc(&mut world, b, |env| env.room().admit_all(&mut group)));
    assert_eq!(
        (used(&world, above), used(&world, from), used(&world, to)),
        (65, 20, 45)
    );
    let [Handed::Charge(charge), Handed::Kept(kept), Handed::Kept(part)] = group else {
        unreachable!()
    };
    assert_eq!(charge.node(), own(&world, b));
    assert_eq!((&*part, part.capacity()), (&[2; 5][..], 5));
    assert!(!part.bytes().shares(shared.bytes()));
    as_proc(&mut world, b, |env| {
        env.release(charge);
        env.room().let_go(kept);
        env.room().let_go(part);
    });
    as_proc(&mut world, a, |env| env.room().let_go(shared));
    assert_eq!(used(&world, above), 0);
    assert!(world.view().no_buffers());
    assert!(world.next_misstep().is_none());
}

#[test]
fn a_node_above_both_refuses_only_what_a_group_newly_counts_in_it() {
    let (mut world, _, [a, b], above, [from, to]) = siblings(50, [100, 100]);
    let charge = as_proc(&mut world, a, |env| env.charge(30)).unwrap();
    let mut shared = as_proc(&mut world, a, |env| env.room().copy_of(&[3; 20])).unwrap();
    let part = as_proc(&mut world, a, |env| env.room().split(&mut shared, 10));
    // The charge moves under the full node. The copy of the shared piece
    // is ten bytes the node above has no room for, and it refuses those.
    let mut group = [Handed::Charge(charge), Handed::Kept(part)];
    assert!(!as_proc(&mut world, b, |env| env.room().admit_all(&mut group)));
    assert_eq!(
        (used(&world, above), used(&world, from), used(&world, to)),
        (50, 50, 0)
    );
    let room = world.view().rooms().find(|room| room.by == b).unwrap();
    assert_eq!((room.through, room.need, room.goes), (above, 10, false));
    let [Handed::Charge(charge), Handed::Kept(part)] = group else {
        unreachable!()
    };
    let charge = as_proc(&mut world, b, |env| env.room().admit_charge(charge)).unwrap();
    assert_eq!(
        (used(&world, above), used(&world, from), used(&world, to)),
        (50, 20, 30)
    );
    as_proc(&mut world, b, |env| env.release(charge));
    as_proc(&mut world, a, |env| {
        env.room().let_go(part);
        env.room().let_go(shared);
    });
    assert_eq!(used(&world, above), 0);
    assert!(world.next_misstep().is_none());
}

#[test]
fn a_pooled_block_moves_between_two_nodes_under_one_full_node() {
    let (mut world, _, [a, b], above, [owner, taker]) = siblings(32, [100, 100]);
    let pool = as_proc(&mut world, a, |env| env.room().pool(32, 1));
    let kept = as_proc(&mut world, b, |env| env.room().take(pool, 0)).unwrap();
    assert_eq!(
        (used(&world, above), used(&world, owner), used(&world, taker)),
        (32, 0, 32)
    );
    // The block goes back to the pool and out again while the node above
    // both holds exactly the block throughout.
    as_proc(&mut world, b, |env| env.room().let_go(kept));
    assert_eq!(
        (used(&world, above), used(&world, owner), used(&world, taker)),
        (32, 32, 0)
    );
    assert_eq!(world.view().pools().next().unwrap().idle, 1);
    let kept = as_proc(&mut world, b, |env| env.room().take(pool, 0)).unwrap();
    assert_eq!(
        (used(&world, above), used(&world, owner), used(&world, taker)),
        (32, 0, 32)
    );
    as_proc(&mut world, b, |env| env.room().let_go(kept));
    as_proc(&mut world, a, |env| env.room().close_pool(pool));
    assert_eq!(used(&world, above), 0);
    assert!(world.next_misstep().is_none());
}
