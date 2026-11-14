//! The work a layer issues: its lifetime, and the table its runner steps
//! it in.
//!
//! A layer never runs its work. It hands each piece out in
//! [`take_work`](super::Layer::take_work), and whatever runs the stack
//! keeps it in a [`Works`] table in its own proc, steps it with the proc's
//! [`Env`], and gives each result back through
//! [`on_done`](super::Layer::on_done). A piece of work is a [`Step`] of
//! the world it runs in, and a [`LayerWork`], which says whether the part
//! of the layer that asked for it has ended.

use std::convert::Infallible;
use std::mem::size_of;
use std::sync::Arc;
use std::task::Poll;

use fictionet::stdlib::layer::{Audit, ChildId, ChildWork, FIRST_PLACES, Held, Side};
use fictionet::world::{Charge, Env, Step};
use fictionet_buf::Fork;
use std::sync::atomic::{AtomicBool, Ordering};

/// Work a layer hands its runner ([`Layer::Work`](super::Layer::Work)):
/// a step of the world the runner's proc is in, whose output the runner
/// gives back to the layer ([`Layer::on_done`](super::Layer::on_done)).
///
/// The runner cancels a piece whose part of the layer has ended
/// ([`ended`](Self::ended)) before it steps it again, with
/// [`Step::cancel`], which gives back what it holds. So work that a reset
/// stream or a closed child asked for stops with them, and the rest goes
/// on.
pub trait LayerWork<S, P>: Step<S, P> + Audit {
    /// Whether the part of the layer that asked for this work has ended.
    /// Ended work is cancelled and never stepped again.
    fn ended(&self) -> bool {
        false
    }
}

/// How many pieces of new work a runner takes from its stack in one call:
/// the rest waits with the stack for the next, so a stack that makes work
/// as fast as it is taken still lets its runner step the work it has.
const INTAKE: usize = 8;

/// The work a stack handed its runner that has not finished, in the order
/// it was handed over, kept in the runner's proc.
///
/// Its places are charged to the proc's node before the work that goes in
/// them is taken from the stack: a place the node refuses leaves the work
/// with the stack, and the proc waits for room. It grows by doubling, each
/// growth resizing the same charge, and when it is empty it gives back all but
/// its first places, so work that comes and goes one piece at a time
/// neither grows nor shrinks it.
pub struct Works<W> {
    running: Vec<W>,
    /// The places charged for, which `running` has room for.
    places: usize,
    /// The one reservation for the table's places.
    charge: Option<Charge>,
}

impl<W> Default for Works<W> {
    fn default() -> Works<W> {
        Works::new()
    }
}

impl<W> Works<W> {
    /// No work, and no places yet.
    pub const fn new() -> Works<W> {
        Works {
            running: Vec::new(),
            places: 0,
            charge: None,
        }
    }

    /// How many pieces of work are running.
    pub fn len(&self) -> usize {
        self.running.len()
    }

    /// Whether no work is running.
    pub fn is_empty(&self) -> bool {
        self.running.is_empty()
    }

    /// The pieces of work running, oldest first.
    pub fn iter(&self) -> impl Iterator<Item = &W> {
        self.running.iter()
    }

    /// Takes new work from `next`, a place for each charged first: work
    /// taken from a stack cannot go back. Stops when `next` has none, when
    /// the node has no room for more places, which leaves the proc waiting
    /// for room, or after a few pieces. Returns whether it took any.
    pub fn take<S, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        mut next: impl FnMut(&mut Env<'_, S, P>) -> Option<W>,
    ) -> bool {
        let mut took = false;
        for _ in 0..INTAKE {
            if self.running.len() == self.places && !self.grow(env) {
                break;
            }
            let Some(work) = next(env) else {
                break;
            };
            self.running.push(work);
            took = true;
        }
        took
    }

    /// Charges for as many places again as there are, or for the first
    /// ones, and makes room for them. `false`, with nothing changed, when
    /// the node refuses: the proc waits for room.
    fn grow<S, P>(&mut self, env: &mut Env<'_, S, P>) -> bool {
        let places = self.places.saturating_add(self.places.max(FIRST_PLACES));
        let bytes = places.saturating_mul(size_of::<W>());
        match &mut self.charge {
            Some(charge) => {
                if !env.resize(charge, bytes) {
                    return false;
                }
            }
            None => {
                let Some(charge) = env.charge(bytes) else {
                    return false;
                };
                self.charge = Some(charge);
            }
        }
        self.places = places;
        self.running.reserve_exact(self.places - self.running.len());
        true
    }

    /// Steps each piece of work once, oldest first, and hands each output
    /// to `done` as it comes, with the proc's `Env`. Work whose part of the
    /// layer has ended is cancelled first and never stepped. Returns
    /// whether any finished or was cancelled. An error from `done` stops
    /// the round there, and the work after it waits for the next.
    pub fn step<S, P, E>(
        &mut self,
        env: &mut Env<'_, S, P>,
        mut done: impl FnMut(&mut Env<'_, S, P>, W::Output) -> Result<(), E>,
    ) -> Result<bool, E>
    where
        W: LayerWork<S, P>,
    {
        let mut finished = false;
        let mut i = 0;
        while i < self.running.len() {
            if self.running[i].ended() {
                self.running.remove(i).cancel(env);
                finished = true;
                continue;
            }
            match self.running[i].step(env) {
                Poll::Pending => i += 1,
                Poll::Ready(output) => {
                    drop(self.running.remove(i));
                    finished = true;
                    let given = done(env, output);
                    if given.is_err() {
                        self.settle(env);
                        return given.map(|()| finished);
                    }
                }
            }
        }
        self.settle(env);
        Ok(finished)
    }

    /// Cancels every piece of work, oldest first, and gives back every
    /// place: for a stack that has ended, or a proc that goes.
    pub fn cancel<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        W: Step<S, P>,
    {
        for work in self.running.drain(..) {
            work.cancel(env);
        }
        if let Some(charge) = self.charge.take() {
            env.release(charge);
        }
        self.places = 0;
        self.running = Vec::new();
    }

    /// Gives back every place past the first ones once no work is left.
    fn settle<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        if !self.running.is_empty() || self.places <= FIRST_PLACES {
            return;
        }
        let charge = self.charge.as_mut().expect("the table has places");
        assert!(env.resize(charge, FIRST_PLACES.saturating_mul(size_of::<W>())));
        self.places = FIRST_PLACES;
        self.running.shrink_to(FIRST_PLACES);
    }
}

/// What the work holds of a stack's budget is part of the stack's audit.
/// The places are core charges, which the core counts.
impl<W: Audit> Audit for Works<W> {
    fn audit(&self, held: &mut Held) {
        self.running.audit(held);
    }
}

/// A fork's work is a fork of each piece, in places of its own charged
/// with the forked world's counts.
impl<W: Fork> Fork for Works<W> {
    fn fork(&self) -> Works<W> {
        let mut running = Vec::with_capacity(self.places);
        running.extend(self.running.iter().map(Fork::fork));
        Works {
            running,
            places: self.places,
            charge: self.charge.as_ref().map(Fork::fork),
        }
    }

    /// Each piece forks into `budget`, the forked holder's.
    fn fork_into(&self, budget: &fictionet_buf::Budget) -> Works<W> {
        let mut running = Vec::with_capacity(self.places);
        running.extend(self.running.iter().map(|work| work.fork_into(budget)));
        Works {
            running,
            places: self.places,
            charge: self.charge.as_ref().map(Fork::fork),
        }
    }
}

/// Two works go on the same when they run the same pieces, in order, in
/// the same places, held by the same charges.
impl<W: PartialEq> PartialEq for Works<W> {
    fn eq(&self, other: &Works<W>) -> bool {
        self.running == other.running && self.places == other.places && self.charge == other.charge
    }
}

impl<W: Eq> Eq for Works<W> {}

impl<W: std::hash::Hash> std::hash::Hash for Works<W> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.running.hash(state);
        self.places.hash(state);
        self.charge.hash(state);
    }
}

/// Each piece's own times and ids, and each charge's node, go to the
/// basis.
impl<W: crate::world::Rebase> crate::world::Rebase for Works<W> {
    fn rebase(&mut self, basis: &mut crate::world::Basis) {
        self.running.rebase(basis);
        self.charge.rebase(basis);
    }
}

/// The work of a layer that asks for none.
impl<S, P> Step<S, P> for () {
    type Output = ();

    fn step(&mut self, _: &mut Env<'_, S, P>) -> Poll<()> {
        Poll::Ready(())
    }
}

impl<S, P> LayerWork<S, P> for () {}

/// Work that cannot exist.
impl<S, P> LayerWork<S, P> for Infallible {}

/// A composed layer's work: whichever part asked for it does it.
impl<S, P, A: Step<S, P>, B: Step<S, P>> Step<S, P> for Side<A, B> {
    type Output = Side<A::Output, B::Output>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        match self {
            Side::Lower(a) => a.step(env).map(Side::Lower),
            Side::Upper(b) => b.step(env).map(Side::Upper),
        }
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        match self {
            Side::Lower(a) => a.cancel(env),
            Side::Upper(b) => b.cancel(env),
        }
    }
}

impl<S, P, A: LayerWork<S, P>, B: LayerWork<S, P>> LayerWork<S, P> for Side<A, B> {
    fn ended(&self) -> bool {
        match self {
            Side::Lower(a) => a.ended(),
            Side::Upper(b) => b.ended(),
        }
    }
}

impl<S, P, W: Step<S, P>> Step<S, P> for OwnedWork<W> {
    type Output = W::Output;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<W::Output> {
        self.work.step(env)
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.work.cancel(env);
    }
}

impl<S, P, W: LayerWork<S, P>> LayerWork<S, P> for OwnedWork<W> {
    fn ended(&self) -> bool {
        self.cancelled() || self.work.ended()
    }
}

/// A child's work goes back to the child, which is visited each time its
/// work is stepped and does not finish, so a layer that shares state with
/// its work sees it move.
impl<S, P, W: Step<S, P>> Step<S, P> for ChildWork<W> {
    type Output = (ChildId, W::Output);

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let work = self
            .work
            .as_mut()
            .expect("cancelled work is not stepped again");
        match work.step(env) {
            Poll::Ready(done) => {
                self.finished = true;
                Poll::Ready((self.id(), done))
            }
            Poll::Pending => {
                self.wake.notify();
                Poll::Pending
            }
        }
    }

    /// The child is visited when its work goes without a result: dropping
    /// unfinished work queues it.
    fn cancel(mut self, env: &mut Env<'_, S, P>) {
        if let Some(work) = self.work.take() {
            work.cancel(env);
        }
    }
}

impl<S, P, W: LayerWork<S, P>> LayerWork<S, P> for ChildWork<W> {
    fn ended(&self) -> bool {
        self.work.as_ref().is_none_or(LayerWork::ended)
    }
}

impl<S, P, W: Step<S, P>> Step<S, P> for (ChildId, W) {
    type Output = (ChildId, W::Output);

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let id = self.0;
        self.1.step(env).map(|done| (id, done))
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.1.cancel(env);
    }
}

impl<S, P, W: LayerWork<S, P>> LayerWork<S, P> for (ChildId, W) {
    fn ended(&self) -> bool {
        self.1.ended()
    }
}

/// Work kept behind a box, as a large piece is.
impl<S, P, W: Step<S, P>> Step<S, P> for Box<W> {
    type Output = W::Output;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<W::Output> {
        (**self).step(env)
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        (*self).cancel(env);
    }
}

impl<S, P, W: LayerWork<S, P>> LayerWork<S, P> for Box<W> {
    fn ended(&self) -> bool {
        (**self).ended()
    }
}

/// The lifetime of work issued by a layer. Dropping or cancelling it makes
/// every outstanding lease invalid; the runner drops the work before polling.
#[derive(Audit)]
pub struct WorkOwner {
    live: Arc<AtomicBool>,
}

impl WorkOwner {
    /// Captures an owner with no outstanding opaque work. A pending lease
    /// needs a key shared with the runner and cannot be omitted.
    #[cfg(feature = "explore")]
    pub fn exploration_key(&self) -> bool {
        assert_eq!(
            Arc::strong_count(&self.live),
            1,
            "outstanding work needs a shared exploration key"
        );
        self.live.load(Ordering::Acquire)
    }

    /// Captures an owner whose work may be out: whether its lifetime is
    /// live, and how many pieces of its work are still out. The caller
    /// keys the work itself where it holds it.
    #[cfg(feature = "explore")]
    pub fn exploration_lifetime(&self) -> (bool, usize) {
        (
            self.live.load(Ordering::Acquire),
            Arc::strong_count(&self.live) - 1,
        )
    }

    /// A new live owner.
    pub fn new() -> Self {
        Self {
            live: Arc::new(AtomicBool::new(true)),
        }
    }

    /// Associate work with this lifetime.
    pub fn own<W>(&self, work: W) -> OwnedWork<W> {
        OwnedWork {
            work,
            live: self.live.clone(),
        }
    }

    /// Invalidate all outstanding work, without waiting for its tasks.
    pub fn cancel(&self) {
        self.live.store(false, Ordering::Release);
    }

    /// Makes this a new live owner, as [`new`](Self::new) makes one, for
    /// an owner that issues work for one lifetime after another. Its old
    /// lifetime ends. When no work of it is still out, its place is used
    /// again and nothing is allocated; otherwise that work keeps it,
    /// cancelled, and the new lifetime gets a place of its own.
    pub fn renew(&mut self) {
        match Arc::get_mut(&mut self.live) {
            Some(live) => *live.get_mut() = true,
            None => {
                self.cancel();
                self.live = Arc::new(AtomicBool::new(true));
            }
        }
    }
}

impl Drop for WorkOwner {
    fn drop(&mut self) {
        self.cancel();
    }
}

/// Work carrying the lifetime of the layer that issued it.
#[derive(Audit)]
pub struct OwnedWork<W> {
    pub(crate) work: W,
    live: Arc<AtomicBool>,
}

impl<W> OwnedWork<W> {
    /// Whether the issuing lifetime has ended.
    pub fn cancelled(&self) -> bool {
        !self.live.load(Ordering::Acquire)
    }
}

impl Default for WorkOwner {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A renewed owner's new work is live, and work of its old lifetime
    /// stays cancelled however the owner is renewed: with that work still
    /// out, or after it was dropped.
    #[test]
    fn work_of_a_renewed_owners_old_lifetime_stays_cancelled() {
        let mut owner = WorkOwner::new();
        let old = owner.own(());
        owner.cancel();
        owner.renew();
        assert!(old.cancelled(), "work still out keeps the old lifetime");
        let new = owner.own(());
        assert!(!new.cancelled());
        owner.renew();
        assert!(new.cancelled(), "renewing ends the lifetime before");
        drop((old, new));
        owner.cancel();
        owner.renew();
        let newer = owner.own(());
        assert!(!newer.cancelled(), "a place nothing holds is live again");
    }

    use std::collections::VecDeque;

    use fictionet::time::{Duration, Instant};
    use fictionet::world::{Turn, World};

    fn at(ms: u64) -> Instant {
        Instant::from_since_start(Duration::from_millis(ms))
    }

    /// What the tests read of the world: what the taker's work gave back
    /// and what was cancelled, by id, in order, and the taker's counts at
    /// its last step.
    #[derive(Default)]
    struct Seen {
        done: Vec<u32>,
        cancelled: Vec<u32>,
        queued: usize,
        running: usize,
        places: usize,
    }

    /// Work that is done at `until`, with `id` as its output.
    #[derive(fictionet_buf::Audit)]
    struct Nap {
        id: u32,
        until: Instant,
    }

    impl Step<Seen, Part> for Nap {
        type Output = u32;

        fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<u32> {
            if env.now() >= self.until {
                return Poll::Ready(self.id);
            }
            env.wake_at(self.until).expect("a nap ends later");
            Poll::Pending
        }

        fn cancel(self, env: &mut Env<'_, Seen, Part>) {
            env.state().cancelled.push(self.id);
        }
    }

    impl LayerWork<Seen, Part> for Nap {}

    /// A runner of work: `queue` stands for the stack, whose work waits
    /// there until the table takes it. At `end_at` the owner ends, which
    /// ends the work it owns.
    struct Taker {
        owner: WorkOwner,
        queue: VecDeque<OwnedWork<Nap>>,
        works: Works<OwnedWork<Nap>>,
        end_at: Option<Instant>,
    }

    impl Taker {
        fn new(naps: &[(u32, u64)], end_at: Option<u64>) -> Taker {
            let owner = WorkOwner::new();
            let queue = (naps.iter())
                .map(|&(id, until)| {
                    owner.own(Nap {
                        id,
                        until: at(until),
                    })
                })
                .collect();
            Taker {
                owner,
                queue,
                works: Works::new(),
                end_at: end_at.map(at),
            }
        }
    }

    enum Part {
        /// Makes a node of `limit` bytes, spawns its parts into it, and
        /// waits, so that they go on.
        Parent(Option<(usize, Vec<Part>)>),
        /// Holds `bytes` of its node until `until`.
        Hog {
            bytes: usize,
            until: Instant,
            held: Option<Charge>,
        },
        Taker(Taker),
    }

    impl Step<Seen, Part> for Part {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
            match self {
                Part::Parent(parts) => {
                    if let Some((limit, parts)) = parts.take() {
                        let node = env.child_budget(limit);
                        for part in parts {
                            env.spawn_in(node, part);
                        }
                    }
                    // Its children live while it does.
                    env.wake_at(at(1000)).expect("later than the test runs");
                    Poll::Pending
                }
                Part::Hog { bytes, until, held } => {
                    if env.now() >= *until {
                        if let Some(charge) = held.take() {
                            env.release(charge);
                        }
                        return Poll::Ready(());
                    }
                    if held.is_none() {
                        *held = Some(env.charge(*bytes).expect("the hog charges first"));
                    }
                    env.wake_at(*until).expect("the hog lets go later");
                    Poll::Pending
                }
                Part::Taker(t) => {
                    if t.end_at.is_some_and(|end| env.now() >= end) {
                        t.owner.cancel();
                    }
                    let queue = &mut t.queue;
                    t.works.take(env, |_| queue.pop_front());
                    let stepped = t.works.step(env, |env, id| {
                        env.state().done.push(id);
                        Ok::<_, Infallible>(())
                    });
                    let Ok(_) = stepped;
                    let (queued, running, places) = (t.queue.len(), t.works.len(), t.works.places);
                    let seen = env.state();
                    seen.queued = queued;
                    seen.running = running;
                    seen.places = places;
                    if queued == 0 && running == 0 {
                        t.works.cancel(env);
                        return Poll::Ready(());
                    }
                    if let Some(end) = t.end_at.filter(|end| *end > env.now()) {
                        env.wake_at(end).expect("the end is later");
                    }
                    Poll::Pending
                }
            }
        }
    }

    fn place() -> usize {
        size_of::<OwnedWork<Nap>>()
    }

    /// Each piece of work is stepped in the runner's proc, and its output
    /// is handed back as it comes, the earliest done first.
    #[test]
    fn work_is_stepped_in_the_proc_and_each_result_goes_back() {
        let mut world: World<Seen, Part> = World::new(Seen::default());
        world.spawn(None, Part::Taker(Taker::new(&[(1, 10), (2, 5)], None)));
        assert_eq!(world.step(at(0)).unwrap(), Turn::Settled);
        assert_eq!(world.state().running, 2, "both pieces were taken");
        assert!(world.state().done.is_empty());
        assert_eq!(world.step(at(5)).unwrap(), Turn::Settled);
        assert_eq!(world.state().done, [2]);
        assert_eq!(world.step(at(10)).unwrap(), Turn::Settled);
        assert_eq!(world.state().done, [2, 1]);
        assert_eq!(world.live(), 0, "the taker ends with its work");
        assert!(world.state().cancelled.is_empty());
    }

    /// A place is charged before the work that goes in it is taken. With
    /// no room for the first places the work stays with the stack and the
    /// proc waits; once room frees the work is taken and done.
    #[test]
    fn a_refused_place_leaves_the_work_with_the_stack_until_room_frees() {
        let limit = FIRST_PLACES * place();
        let mut world: World<Seen, Part> = World::new(Seen::default());
        world.spawn(
            None,
            Part::Parent(Some((
                limit,
                vec![
                    Part::Hog {
                        bytes: limit,
                        until: at(10),
                        held: None,
                    },
                    Part::Taker(Taker::new(&[(1, 20)], None)),
                ],
            ))),
        );
        assert_eq!(world.step(at(0)).unwrap(), Turn::Settled);
        assert_eq!(world.state().queued, 1, "the work waits with the stack");
        assert_eq!(world.state().running, 0);
        assert_eq!(world.step(at(10)).unwrap(), Turn::Settled);
        assert_eq!(world.state().queued, 0, "taken once the hog let go");
        assert_eq!(world.state().running, 1);
        assert_eq!(world.step(at(20)).unwrap(), Turn::Settled);
        assert_eq!(world.state().done, [1]);
        assert_eq!(world.live(), 1, "only the parent is left");
    }

    /// Work whose owner ended is cancelled, which gives back what it holds,
    /// and its result never comes; work already done is not touched.
    #[test]
    fn ended_work_is_cancelled_and_gives_no_result() {
        let mut world: World<Seen, Part> = World::new(Seen::default());
        world.spawn(
            None,
            Part::Taker(Taker::new(&[(1, 5), (2, 50), (3, 60)], Some(10))),
        );
        assert_eq!(world.step(at(0)).unwrap(), Turn::Settled);
        assert_eq!(world.step(at(5)).unwrap(), Turn::Settled);
        assert_eq!(world.state().done, [1]);
        assert_eq!(world.step(at(10)).unwrap(), Turn::Settled);
        assert_eq!(world.state().cancelled, [2, 3], "oldest first");
        assert_eq!(world.state().done, [1], "no result from ended work");
        assert_eq!(world.live(), 0);
    }

    /// More work than the first places grows the table, and once it is
    /// empty again it gives back all but its first places.
    #[test]
    fn the_table_grows_for_more_work_and_gives_back_when_empty() {
        let naps: Vec<(u32, u64)> = (0..u32::try_from(FIRST_PLACES * 2).unwrap())
            .map(|id| (id, 5))
            .collect();
        let mut world: World<Seen, Part> = World::new(Seen::default());
        world.spawn(None, Part::Taker(Taker::new(&naps, None)));
        assert_eq!(world.step(at(0)).unwrap(), Turn::Settled);
        assert_eq!(world.state().running, naps.len().min(INTAKE));
        assert!(world.state().places >= naps.len(), "the table grew");
        assert_eq!(world.step(at(5)).unwrap(), Turn::Settled);
        assert_eq!(world.state().done.len(), naps.len());
        assert_eq!(
            world.state().places,
            FIRST_PLACES,
            "all but the first went back"
        );
        assert_eq!(world.live(), 0);
    }
}
