//! The world's buffer table, explored over every order of its calls.
//!
//! The world has two budget nodes with a holder proc in each. The first
//! node has room for a receive window of [`WINDOW`] bytes and two blocks
//! of [`BLOCK`] bytes, and the second for one block. The first holder
//! owns the window and a pool that keeps one block. At each choice one
//! holder makes one of the table's calls on the real [`World`]: it keeps
//! a block, takes one from the pool, takes in a byte the peer sent (into
//! the window, or into its node and then the window), splits a piece,
//! hands a piece to the other holder, which admits it or, refused, lets
//! it go, lets a piece go, writes a piece's bytes in place, takes the
//! window's returned credit, closes the window or the pool, or retires,
//! which drops what it holds as a proc that ends in the middle of
//! anything does. Once, the world is forked, and the fork is left alone.
//! All holders together take at most [`Buffers::steps`] steps.
//!
//! These properties are checked on every state, through the world's
//! [`View`]:
//!
//! - **WithinLimit.** No node holds more than its limit.
//! - **OnePayer.** Each node holds exactly what the table says it pays
//!   for: the capacity of each buffer it pays for, each window's bytes,
//!   and each block its pool keeps. And each piece a holder holds is of a
//!   buffer its own node or a window pays for.
//! - **Paid.** A holder holds no bytes that nothing pays for.
//! - **Tracks.** The table counts as many pieces of each buffer as the
//!   holders hold, and each piece held names a buffer in the table. A
//!   window pays for exactly the buffers that name it, within its bytes.
//! - **CreditOnce.** While the window is there, the bytes the peer may
//!   still send, the credit the live buffers owe, and the credit returned
//!   and not taken add up to the window's bytes.
//! - **NoSharedWrite.** Nothing a holder does changes the fork: its nodes
//!   and its table read as they did when it was made, and so do the bytes
//!   of its pieces.
//! - **Empties.** Once nothing is held and the window and the pool are
//!   closed, the table is empty and every node holds nothing.
//!
//! Each [`Wrong`] but [`Wrong::None`] is a control: a holder written
//! wrongly against the same table, which must break exactly the property
//! it names.

use std::task::Poll;

use fictionet::time::Instant;
use fictionet::world::{
    Basis, BudgetId, BufferView, Env, PoolId, ProcId, Rebase, Step, Turn, View, WindowId, World,
};
use fictionet_buf::{BufferId, Bytes, Fork, Kept};

use crate::world::Snapshot;
use crate::{Model, StateKey};

/// The bytes of each block a holder keeps or takes from the pool.
pub const BLOCK: usize = 2;
/// The bytes of the receive window.
pub const WINDOW: usize = 2;
/// The limits of the two nodes: the window and two blocks, and one block.
pub const LIMITS: [usize; 2] = [WINDOW + 2 * BLOCK, BLOCK];
/// The most things the two holders hold at once.
pub const HELD: usize = 3;

/// How the holders are written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wrong {
    /// As the table asks: every property must hold.
    None,
    /// A holder that takes a piece handed to it by letting the old piece
    /// go first and paying for a copy after. When its node has no room
    /// for the copy, it holds bytes that nothing pays for: Paid.
    ReleasesFirst,
    /// A holder that keeps a piece handed to it without admitting it, so
    /// the other holder's node pays for what it holds: OnePayer.
    KeepsUnadmitted,
    /// A window owner that tells its peer the credit of a piece is back
    /// when it hands the piece on, and again when the table returns it:
    /// CreditOnce.
    CreditTwice,
}

/// The buffer table under two holders, written as [`Wrong`] says.
#[derive(Clone, Copy, Debug)]
pub struct Buffers {
    /// How the holders are written.
    pub wrong: Wrong,
    /// The steps the holders take together.
    pub steps: u8,
}

/// A holder's proc: it makes no move of its own. The lab makes its moves
/// ([`World::enter`]).
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Holder;

impl Step<(), Holder> for Holder {
    type Output = ();

    fn step(&mut self, _: &mut Env<'_, (), Holder>) -> Poll<()> {
        Poll::Pending
    }
}

impl Rebase for Holder {
    fn rebase(&mut self, _: &mut Basis) {}
}

/// What a holder holds.
pub enum Held {
    /// A piece of a buffer.
    Piece(Kept),
    /// Bytes it kept a view of with no piece: only a wrong holder has one.
    Unpaid(Bytes),
}

impl Held {
    fn bytes(&self) -> &Bytes {
        match self {
            Held::Piece(kept) => kept.bytes(),
            Held::Unpaid(bytes) => bytes,
        }
    }
}

impl Fork for Held {
    fn fork(&self) -> Held {
        match self {
            Held::Piece(kept) => Held::Piece(kept.fork()),
            Held::Unpaid(bytes) => Held::Unpaid(bytes.fork()),
        }
    }
}

impl Rebase for Held {
    fn rebase(&mut self, basis: &mut Basis) {
        if let Held::Piece(kept) = self {
            kept.rebase(basis);
        }
    }
}

/// What a held thing reads as in a key: whether it is a piece and of
/// which buffer, its bytes, the room around them, and whether it is the
/// one view of its block, which decides whether a write copies.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct HeldKey {
    buffer: Option<BufferId>,
    bytes: Vec<u8>,
    headroom: usize,
    capacity: usize,
    alone: bool,
}

fn held_keys(held: &[Vec<Held>; 2], rebased: [Vec<Held>; 2]) -> [Vec<HeldKey>; 2] {
    let mut at = 0;
    rebased.map(|things| {
        let real = &held[at];
        at += 1;
        things
            .iter()
            .zip(real)
            .map(|(thing, real)| HeldKey {
                buffer: match thing {
                    Held::Piece(kept) => Some(kept.buffer()),
                    Held::Unpaid(_) => None,
                },
                bytes: thing.bytes().to_vec(),
                headroom: thing.bytes().headroom(),
                capacity: thing.bytes().capacity(),
                alone: real.bytes().alone(),
            })
            .collect()
    })
}

/// A fork of the world, left alone, with what it read as when it was
/// made.
struct Twin {
    world: World<(), Holder>,
    held: [Vec<Held>; 2],
    read: Reading,
}

/// What a world and its holders read as from outside.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Reading {
    nodes: Vec<usize>,
    buffers: Vec<(usize, u32)>,
    bytes: [Vec<Vec<u8>>; 2],
}

fn reading(world: &World<(), Holder>, held: &[Vec<Held>; 2]) -> Reading {
    let view = world.view();
    Reading {
        nodes: view.nodes().map(|node| node.used).collect(),
        buffers: view
            .buffers()
            .map(|buffer| (buffer.capacity, buffer.pieces))
            .collect(),
        bytes: [0, 1].map(|at| {
            held[at]
                .iter()
                .map(|thing| thing.bytes().to_vec())
                .collect()
        }),
    }
}

/// The world between two of the explorer's choices.
pub struct Lab {
    world: World<(), Holder>,
    /// The two holders' procs, each until it retires.
    procs: [Option<ProcId>; 2],
    /// The two nodes with a limit.
    nodes: [BudgetId; 2],
    /// Each holder's own node, under its node with a limit.
    own: [BudgetId; 2],
    held: [Vec<Held>; 2],
    /// The first holder's window and pool, each until it is closed.
    window: Option<WindowId>,
    pool: Option<PoolId>,
    /// The bytes the peer may still send into the window, as the window's
    /// owner has told it.
    peer: usize,
    /// The steps left.
    steps: u8,
    twin: Option<Twin>,
    /// A refusal the table should not have made, which the check reports.
    refused: bool,
}

/// One call of one holder, or the lab's fork.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The holder keeps a block of its own.
    Keep(usize),
    /// The holder takes a block from the pool.
    Take(usize),
    /// A byte the peer sent arrives, and the window's owner copies it
    /// into the window.
    Arrive,
    /// A byte the peer sent arrives, and the window's owner takes it into
    /// its node and then moves it into the window.
    ArriveMoved,
    /// The holder splits its piece at this place in two.
    Split(usize, usize),
    /// The holder hands its piece at this place to the other holder.
    Give(usize, usize),
    /// The holder lets go of its piece at this place.
    LetGo(usize, usize),
    /// The holder writes the bytes of its piece at this place.
    Write(usize, usize),
    /// The window's owner takes the credit returned, and tells the peer.
    Credit,
    /// The window's owner closes it.
    CloseWindow,
    /// The pool's owner closes it.
    ClosePool,
    /// The holder retires, and what it holds is dropped.
    Retire(usize),
    /// The world is forked, and the fork left alone.
    Fork,
}

/// A property of the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// No node holds more than its limit.
    WithinLimit,
    /// Each node holds exactly what the table says it pays for, and each
    /// piece held is paid for by its holder's node or a window.
    OnePayer,
    /// No holder holds bytes that nothing pays for.
    Paid,
    /// The table's count of pieces is the pieces held, and a window pays
    /// for exactly the buffers that name it.
    Tracks,
    /// Credit is neither lost nor returned twice.
    CreditOnce,
    /// Nothing changes the fork.
    NoSharedWrite,
    /// Once nothing is held, nothing is paid for.
    Empties,
}

/// Why a state is wrong.
#[derive(Debug)]
pub struct Broken {
    /// The property it breaks.
    pub property: Property,
    /// What was found.
    pub found: String,
}

fn broken(property: Property, found: String) -> Result<(), Broken> {
    Err(Broken { property, found })
}

/// A state's key: the world and what the lab tracks of it, read by one
/// basis.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    world: Snapshot<(), Holder>,
    procs: [Option<ProcId>; 2],
    held: [Vec<HeldKey>; 2],
    window: Option<WindowId>,
    pool: Option<PoolId>,
    peer: usize,
    steps: u8,
    twin: Option<(Snapshot<(), Holder>, [Vec<HeldKey>; 2], Reading)>,
    refused: bool,
}

impl StateKey for Lab {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let alone = &self.held;
        let (world, (procs, held, window, pool)) = Snapshot::with(
            &self.world,
            (self.procs, self.held.fork(), self.window, self.pool),
        );
        let twin = self.twin.as_ref().map(|twin| {
            let (world, held) = Snapshot::with(&twin.world, twin.held.fork());
            (world, held_keys(&twin.held, held), twin.read.clone())
        });
        Key {
            world,
            procs,
            held: held_keys(alone, held),
            window,
            pool,
            peer: self.peer,
            steps: self.steps,
            twin,
            refused: self.refused,
        }
    }

    fn clock(&self) -> Instant {
        self.world.now()
    }
}

impl Lab {
    /// Makes holder `at`'s moves.
    fn enter<T>(&mut self, at: usize, body: impl FnOnce(&mut Env<'_, (), Holder>) -> T) -> T {
        let proc = self.procs[at].expect("a choice names a live holder");
        self.world.enter(proc, body).expect("the holder is live")
    }

    /// Runs the procs the last call readied, such as the window's owner
    /// rung for credit.
    fn settle(&mut self) {
        let now = self.world.now();
        assert_eq!(self.world.step(now), Ok(Turn::Settled));
    }

    /// The things both holders hold.
    fn holding(&self) -> usize {
        self.held[0].len() + self.held[1].len()
    }

    /// Holder `to` takes `kept` from the other holder, as `wrong` says.
    fn hand(&mut self, wrong: Wrong, to: usize, kept: Kept) {
        match wrong {
            Wrong::KeepsUnadmitted => self.held[to].push(Held::Piece(kept)),
            Wrong::ReleasesFirst => {
                let bytes = kept.bytes().clone();
                let copy = self.enter(to, |env| {
                    env.room().let_go(kept);
                    env.room().copy_of(&bytes)
                });
                self.held[to].push(match copy {
                    Some(copy) => Held::Piece(copy),
                    None => Held::Unpaid(bytes),
                });
            }
            Wrong::None | Wrong::CreditTwice => {
                // Admitted, or dropped as a packet with no room is.
                let kept = self.enter(to, |env| match env.room().admit(kept) {
                    Ok(kept) => Some(kept),
                    Err(kept) => {
                        env.room().let_go(kept);
                        None
                    }
                });
                self.held[to].extend(kept.map(Held::Piece));
            }
        }
    }
}

impl Model for Buffers {
    type State = Lab;
    type Choice = Choice;
    type Violation = Broken;

    fn start(&self) -> Lab {
        let mut world: World<(), Holder> = World::new(());
        let nodes = LIMITS.map(|limit| world.budget(limit));
        let procs = nodes.map(|node| world.spawn_in(node, Holder));
        let now = world.now();
        assert_eq!(world.step(now), Ok(Turn::Settled));
        let budget = |world: &World<(), Holder>, proc| {
            let view = world.view().procs().find(|view| view.id == proc);
            view.expect("just spawned").budget
        };
        let own = procs.map(|proc| budget(&world, proc));
        let (window, pool) = world
            .enter(procs[0], |env| {
                let window = env.room().window(WINDOW).expect("the node has room");
                (window, env.room().pool(BLOCK, 1))
            })
            .expect("just spawned");
        Lab {
            world,
            procs: procs.map(Some),
            nodes,
            own,
            held: [Vec::new(), Vec::new()],
            window: Some(window),
            pool: Some(pool),
            peer: WINDOW,
            steps: self.steps,
            twin: None,
            refused: false,
        }
    }

    fn choices(&self, lab: &Lab, out: &mut Vec<Choice>) {
        if lab.steps == 0 {
            return;
        }
        let room = lab.holding() < HELD;
        for at in 0..2 {
            if lab.procs[at].is_none() {
                continue;
            }
            if room {
                out.push(Choice::Keep(at));
                if lab.pool.is_some() {
                    out.push(Choice::Take(at));
                }
            }
            for (place, thing) in lab.held[at].iter().enumerate() {
                let Held::Piece(kept) = thing else {
                    continue;
                };
                if kept.len() >= 2 && room {
                    out.push(Choice::Split(at, place));
                }
                if lab.procs[1 - at].is_some() {
                    out.push(Choice::Give(at, place));
                }
                out.push(Choice::LetGo(at, place));
                if !kept.is_empty() {
                    out.push(Choice::Write(at, place));
                }
            }
            out.push(Choice::Retire(at));
        }
        if lab.procs[0].is_some() {
            if lab.window.is_some() {
                if lab.peer > 0 && room {
                    out.push(Choice::Arrive);
                    out.push(Choice::ArriveMoved);
                }
                out.push(Choice::Credit);
                out.push(Choice::CloseWindow);
            }
            if lab.pool.is_some() {
                out.push(Choice::ClosePool);
            }
        }
        if lab.twin.is_none() {
            out.push(Choice::Fork);
        }
    }

    fn apply(&self, lab: &mut Lab, choice: Choice) {
        lab.steps -= 1;
        match choice {
            Choice::Keep(at) => {
                let kept = lab.enter(at, |env| env.room().copy_of(&[at as u8 + 1; BLOCK]));
                lab.held[at].extend(kept.map(Held::Piece));
            }
            Choice::Take(at) => {
                let pool = lab.pool.expect("offered while the pool is there");
                let kept = lab.enter(at, |env| {
                    let mut kept = env.room().take(pool, 0)?;
                    kept.extend_within(&[at as u8 + 5; BLOCK])
                        .expect("a block just taken has its room");
                    Some(kept)
                });
                lab.held[at].extend(kept.map(Held::Piece));
            }
            Choice::Arrive => {
                let window = lab.window.expect("offered while the window is there");
                lab.peer -= 1;
                match lab.enter(0, |env| env.room().copy_in(window, &[9])) {
                    Some(kept) => lab.held[0].push(Held::Piece(kept)),
                    // The peer sent within what it was told it may.
                    None => lab.refused = true,
                }
            }
            Choice::ArriveMoved => {
                let window = lab.window.expect("offered while the window is there");
                let kept = lab.enter(0, |env| {
                    let kept = env.room().copy_of(&[9])?;
                    Some(env.room().admit_in(window, kept))
                });
                match kept {
                    // No room in the node to take it in: the byte is
                    // dropped, and the peer's credit is as it was.
                    None => {}
                    Some(Ok(kept)) => {
                        lab.peer -= 1;
                        lab.held[0].push(Held::Piece(kept));
                    }
                    Some(Err(kept)) => {
                        lab.refused = true;
                        lab.held[0].push(Held::Piece(kept));
                    }
                }
            }
            Choice::Split(at, place) => {
                let Held::Piece(mut kept) = lab.held[at].remove(place) else {
                    unreachable!("offered for a piece")
                };
                let front = lab.enter(at, |env| env.room().split(&mut kept, 1));
                lab.held[at].insert(place, Held::Piece(kept));
                lab.held[at].insert(place, Held::Piece(front));
            }
            Choice::Give(at, place) => {
                let Held::Piece(kept) = lab.held[at].remove(place) else {
                    unreachable!("offered for a piece")
                };
                if self.wrong == Wrong::CreditTwice && at == 0 {
                    let owed = lab.world.view().buffers().find_map(|buffer| {
                        (buffer.id == kept.buffer()).then_some(buffer.credit?.1)
                    });
                    lab.peer += owed.unwrap_or(0);
                }
                lab.hand(self.wrong, 1 - at, kept);
            }
            Choice::LetGo(at, place) => {
                let Held::Piece(kept) = lab.held[at].remove(place) else {
                    unreachable!("offered for a piece")
                };
                lab.enter(at, |env| env.room().let_go(kept));
            }
            Choice::Write(at, place) => {
                let Held::Piece(mut kept) = lab.held[at].remove(place) else {
                    unreachable!("offered for a piece")
                };
                lab.enter(at, |env| {
                    // With no room for a copy, nothing is written.
                    if let Some(bytes) = env.room().make_mut(&mut kept) {
                        bytes[0] = bytes[0].wrapping_add(16);
                    }
                });
                lab.held[at].insert(place, Held::Piece(kept));
            }
            Choice::Credit => {
                let window = lab.window.expect("offered while the window is there");
                lab.peer += lab.enter(0, |env| env.room().credit(window));
            }
            Choice::CloseWindow => {
                let window = lab.window.take().expect("offered while it is there");
                lab.enter(0, |env| env.room().close_window(window));
            }
            Choice::ClosePool => {
                let pool = lab.pool.take().expect("offered while it is there");
                lab.enter(0, |env| env.room().close_pool(pool));
            }
            Choice::Retire(at) => {
                let proc = lab.procs[at].take().expect("offered for a live holder");
                lab.world.cancel(proc);
                lab.held[at].clear();
                if at == 0 {
                    lab.window = None;
                    lab.pool = None;
                }
            }
            Choice::Fork => {
                let (world, held) = (lab.world.fork(), lab.held.fork());
                let read = reading(&world, &held);
                lab.twin = Some(Twin { world, held, read });
            }
        }
        lab.settle();
    }

    fn check(&self, lab: &Lab) -> Result<(), Broken> {
        let view = lab.world.view();
        if lab.refused {
            return broken(
                Property::CreditOnce,
                "the window refused a byte the peer was told it may send".into(),
            );
        }
        within_limit(&view)?;
        one_payer(lab, &view)?;
        tracks(lab, &view)?;
        credit_once(lab, &view)?;
        if let Some(twin) = &lab.twin {
            let now = reading(&twin.world, &twin.held);
            if now != twin.read {
                return broken(
                    Property::NoSharedWrite,
                    format!("the fork read {:?} and now reads {now:?}", twin.read),
                );
            }
        }
        if lab.holding() == 0
            && lab.window.is_none()
            && lab.pool.is_none()
            && (!view.no_buffers() || view.nodes().any(|node| node.used != 0))
        {
            return broken(
                Property::Empties,
                format!(
                    "nothing is held, and the table has {:?}",
                    view.buffers().collect::<Vec<BufferView>>()
                ),
            );
        }
        Ok(())
    }

    fn settled(&self, _: &Lab) -> bool {
        true
    }
}

fn within_limit(view: &View<'_>) -> Result<(), Broken> {
    match view.nodes().find(|node| node.used > node.limit) {
        Some(node) => broken(Property::WithinLimit, format!("{node:?}")),
        None => Ok(()),
    }
}

/// OnePayer and Paid: what each node holds is what the table says it pays
/// for, and what each holder holds its own node or a window pays for.
fn one_payer(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    for at in 0..2 {
        let own = lab.own[at];
        let buffers: usize = view
            .buffers()
            .filter(|buffer| buffer.node == Some(own))
            .map(|buffer| buffer.capacity)
            .sum();
        let windows: usize = view
            .windows()
            .filter(|window| window.node == own)
            .map(|window| window.size)
            .sum();
        let pools: usize = view
            .pools()
            .filter(|pool| pool.node == own)
            .map(|pool| pool.paid)
            .sum();
        let used = view
            .nodes()
            .find(|node| node.id == lab.nodes[at])
            .map_or(0, |node| node.used);
        if used != buffers + windows + pools {
            return broken(
                Property::OnePayer,
                format!(
                    "node {at} holds {used}, and pays for {buffers} of buffers, {windows} of windows and {pools} of pooled blocks"
                ),
            );
        }
    }
    if let Some(buffer) = view
        .buffers()
        .find(|buffer| buffer.node.is_some_and(|node| !lab.own.contains(&node)))
    {
        return broken(
            Property::OnePayer,
            format!("{buffer:?} has no holder's node"),
        );
    }
    for at in 0..2 {
        for thing in &lab.held[at] {
            let kept = match thing {
                Held::Piece(kept) => kept,
                Held::Unpaid(bytes) => {
                    return broken(
                        Property::Paid,
                        format!("holder {at} holds {bytes:?}, which nothing pays for"),
                    );
                }
            };
            let buffer = view.buffers().find(|buffer| buffer.id == kept.buffer());
            if let Some(buffer) = buffer
                && buffer.window.is_none()
                && buffer.node != Some(lab.own[at])
            {
                return broken(
                    Property::OnePayer,
                    format!("holder {at} holds a piece of {buffer:?}, which another node pays for"),
                );
            }
        }
    }
    Ok(())
}

/// Tracks: the table's pieces are the pieces held, and each window pays
/// for the buffers that name it.
fn tracks(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    let pieces = || {
        lab.held.iter().flatten().filter_map(|thing| match thing {
            Held::Piece(kept) => Some(kept.buffer()),
            Held::Unpaid(_) => None,
        })
    };
    for buffer in view.buffers() {
        let held = pieces().filter(|&id| id == buffer.id).count();
        if held != buffer.pieces as usize {
            return broken(
                Property::Tracks,
                format!("{buffer:?} has {held} pieces held"),
            );
        }
    }
    if let Some(stale) = pieces().find(|&id| view.buffers().all(|buffer| buffer.id != id)) {
        return broken(
            Property::Tracks,
            format!("a piece held names {stale:?}, which is no buffer"),
        );
    }
    for window in view.windows() {
        let pays: usize = view
            .buffers()
            .filter(|buffer| buffer.window == Some(window.id))
            .map(|buffer| buffer.capacity)
            .sum();
        if pays != window.used || window.used > window.size {
            return broken(
                Property::Tracks,
                format!("{window:?} pays for {pays} bytes of buffers"),
            );
        }
    }
    Ok(())
}

/// CreditOnce: what the peer may send, what the live buffers owe and what
/// has returned untaken are the window's bytes.
fn credit_once(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    let Some(window) = lab.window else {
        return Ok(());
    };
    let Some(window) = view.windows().find(|view| view.id == window) else {
        return broken(Property::Tracks, "the open window is gone".into());
    };
    let owed: usize = view
        .buffers()
        .filter_map(|buffer| buffer.credit)
        .filter(|&(to, _)| to == window.id)
        .map(|(_, bytes)| bytes)
        .sum();
    if lab.peer + owed + window.returned != WINDOW {
        return broken(
            Property::CreditOnce,
            format!(
                "the peer may send {}, {owed} is owed and {} is returned, of a window of {WINDOW}",
                lab.peer, window.returned
            ),
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    const BOUNDS: Bounds = Bounds {
        states: 200_000,
        depth: 64,
    };

    /// The table holds its properties in a search small enough for a
    /// test, and each wrong holder breaks the one it names.
    #[test]
    fn the_table_holds_and_each_wrong_holder_breaks_its_property() {
        let report = explore(
            &Buffers {
                wrong: Wrong::None,
                steps: 4,
            },
            BOUNDS,
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        for (wrong, property) in [
            (Wrong::ReleasesFirst, Property::Paid),
            (Wrong::KeepsUnadmitted, Property::OnePayer),
            (Wrong::CreditTwice, Property::CreditOnce),
        ] {
            let report = explore(&Buffers { wrong, steps: 5 }, BOUNDS);
            assert!(
                matches!(&report.verdict, Verdict::Violated { violation, .. } if violation.property == property),
                "{wrong:?}: {report}"
            );
        }
    }
}
