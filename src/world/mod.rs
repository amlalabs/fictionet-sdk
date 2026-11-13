//! The world core: one value that holds a whole world, stepped by the
//! loop that runs it.
//!
//! A [`World`] holds procs, each a [`Step`] that waits by telling its
//! [`Env`] what it waits for, and the links, budgets, attachments, states
//! and entropy they share. [`World::step`] is the only function that runs
//! procs. A loop calls it with the time, between feeding the world its
//! inputs and pulling its outputs: [`lab`] on a clock that jumps to the
//! next deadline, and [`Real`] on the host's clock.
//!
//! # Kinds
//!
//! A world is [`Opaque`], made with [`World::new`], or [`Forks`], made
//! with [`World::forking`]. A forking world has [`World::fork`], and takes
//! only parts and values that are [`Fork`](fictionet_buf::Fork): adding
//! anything else fails to compile at the line that adds it. The kind is a
//! parameter of [`Step`] and [`Env`] too, since a step that spawns
//! another proc adds a part to its world. A step that works in any world
//! implements `Step<K>` for every `K: Kind`, as the primitives here do.
//!
//! ```
//! use std::task::Poll;
//! use fictionet::Seed;
//! use fictionet::world::{Env, Kind, Step, World};
//! use fictionet_buf::{Audit, Fork};
//!
//! /// Counts its steps, and is done after three.
//! #[derive(Audit, Fork)]
//! struct Count(u32);
//!
//! impl<K: Kind> Step<K> for Count {
//!     type Output = ();
//!
//!     fn step(&mut self, env: &mut Env<'_, K>) -> Poll<()> {
//!         self.0 += 1;
//!         if self.0 == 3 {
//!             return Poll::Ready(());
//!         }
//!         env.wake_at(env.now() + fictionet::time::ms(1)).unwrap();
//!         Poll::Pending
//!     }
//! }
//!
//! let mut world = World::forking(Seed::from_u64(1));
//! world.spawn(None, Count(0));
//! world.step(world.now()).unwrap();
//! let fork = world.fork();
//! fictionet::world::lab(&mut world, &mut Default::default()).unwrap();
//! assert_eq!((world.live(), fork.live()), (0, 1));
//! ```
//!
//! A step that is not [`Fork`](fictionet_buf::Fork) runs in an opaque
//! world, and a forking world refuses it at the line that adds it:
//!
//! ```compile_fail,E0277
//! # use std::task::Poll;
//! # use fictionet::Seed;
//! # use fictionet::world::{Env, Kind, Step, World};
//! # use fictionet_buf::Audit;
//! #[derive(Audit)]
//! struct Count(u32);
//! # impl<K: Kind> Step<K> for Count {
//! #     type Output = ();
//! #     fn step(&mut self, _: &mut Env<'_, K>) -> Poll<()> { Poll::Ready(()) }
//! # }
//!
//! World::new(Seed::from_u64(1)).spawn(None, Count(0));
//! World::forking(Seed::from_u64(1)).spawn(None, Count(0));
//! ```
//!
//! So does a step in a forking world that spawns one:
//!
//! ```compile_fail,E0277
//! # use std::task::Poll;
//! # use fictionet::world::{Env, Forks, Kind, Step};
//! # use fictionet_buf::Audit;
//! #[derive(Audit)]
//! struct Count(u32);
//! # impl<K: Kind> Step<K> for Count {
//! #     type Output = ();
//! #     fn step(&mut self, _: &mut Env<'_, K>) -> Poll<()> { Poll::Ready(()) }
//! # }
//!
//! struct Parent;
//! # impl fictionet_buf::Audit for Parent { fn audit(&self, _: &mut fictionet_buf::Held) {} }
//!
//! impl Step<Forks> for Parent {
//!     type Output = ();
//!
//!     fn step(&mut self, env: &mut Env<'_, Forks>) -> Poll<()> {
//!         env.spawn(Count(0));
//!         Poll::Ready(())
//!     }
//! }
//! ```
//!
//! # Steps and time
//!
//! [`World::step`] moves the world's clock to `now`, readies every proc
//! whose wake time has come, in time and then arming order, and steps
//! ready procs, in the order they became ready, until none is. Procs
//! spawned in a step become ready after it, in spawn order. Time stands
//! still in a step.
//!
//! When `step` returns `Ok`, no proc is ready, and
//! [`deadline`](World::deadline) is `None` or later than `now`. It holds
//! by construction: a wake time must be later than now
//! ([`Env::wake_at`]), firing a wake takes it out of the set, a proc has
//! at most one wake in the set, and a retired proc has none. `step`
//! asserts it before it returns, in every build. A step that never lets
//! the ready queue empty, such as two procs that send each other packets
//! with no delay, never returns: that is a program that does not halt.
//!
//! # Ingress and egress
//!
//! A sandbox reaches the world as an attachment ([`World::attach`]). The
//! loop keeps a bounded ingress lane and a bounded egress lane for each
//! ([`Lane`], [`Edge`]). It offers the front of each ingress lane to
//! [`World::input`], leaves a refused frame at the front and skips that
//! attachment until [`World::wants`] it again, and pulls frames out with
//! [`World::egress`] only while the egress lane has room. A full lane
//! holds its device back.

mod ask;
mod attach;
mod budget;
mod core;
mod env;
mod kind;
mod lab;
mod lane;
mod link;
#[cfg(not(target_arch = "wasm32"))]
#[allow(unsafe_code, reason = "the real loop's epoll wait and eventfd bell")]
mod poll;
mod primitives;
mod real;
mod step;

use std::collections::{BTreeMap, VecDeque};
use std::task::Poll;

use fictionet_buf::{Arena, Audit, Held, Id};

pub use self::ask::{Ask, AskId};
pub use self::attach::{AttachId, Frame, Input};
pub use self::budget::BudgetId;
pub use self::core::ProcId;
pub use self::env::{Env, NotAfterNow};
pub use self::kind::{Data, Erased, Forks, Kind, Opaque, Part, Shelved};
pub use self::lab::{LabError, lab};
pub use self::lane::{Edge, LANE, Lane, Popped, Pushed, TURN};
pub use self::link::{Closed, LinkEnd};
pub use self::primitives::{Recv, SendPacket, Sleep, recv, send, sleep};
#[cfg(not(target_arch = "wasm32"))]
pub use self::real::{Bell, Real, RealError};
pub use self::real::{RealClock, turn};
pub use self::step::Step;

use self::ask::Queue;
use self::core::Core;
use self::env::Typed;
use crate::time::Instant;
use crate::{AttachError, Seed};

/// A whole world in one value: its procs, and the [core](self) they share.
///
/// `K` is its kind: [`Opaque`], which any part may join, or [`Forks`],
/// which only parts that fork may join, and which can be forked.
pub struct World<K: Kind = Opaque> {
    core: Core,
    /// Each proc's part, by id. A proc's other state is in the core.
    parts: BTreeMap<ProcId, Box<dyn Erased<K>>>,
    typed: Typed<K>,
}

/// Why [`World::step`] refused a time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorldError {
    /// The time is earlier than the last step's: a world's clock never
    /// moves back.
    Backwards {
        /// The last step's time.
        last: Instant,
        /// The time refused.
        now: Instant,
    },
}

impl std::fmt::Display for WorldError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WorldError::Backwards { last, now } => write!(
                f,
                "a world step at {:?} is earlier than the last one, at {:?}",
                now.since_start(),
                last.since_start()
            ),
        }
    }
}

impl std::error::Error for WorldError {}

impl World<Opaque> {
    /// An empty opaque world, its clock at zero, its random stream started
    /// from `seed`.
    pub fn new(seed: Seed) -> World<Opaque> {
        World::empty(seed)
    }

    /// The next ask of type `A` the world's procs have made and the outside
    /// has not taken, in the order they were made. An ask whose proc has
    /// retired is skipped.
    pub fn ask<A: Ask>(&mut self) -> Option<(AskId<A>, A)> {
        let queue = self.typed.shelf.get_mut::<Queue<A>>()?;
        while let Some((number, ask)) = queue.waiting.pop_front() {
            if self.core.asks.contains_key(&number) {
                return Some((AskId::new(number), ask));
            }
        }
        None
    }

    /// Gives the reply to ask `id`, and readies its proc if it waits for
    /// it. A reply to an ask whose proc has retired, or whose reply came
    /// already, is dropped.
    pub fn answer<A: Ask>(&mut self, id: AskId<A>, reply: A::Reply) {
        if !self.core.answered(id.number) {
            return;
        }
        let queue = self
            .typed
            .shelf
            .get_or_make::<Queue<A>>(|| Box::new(Queue::<A>::new()));
        // Replies to asks of procs that retired before reading them go.
        queue
            .replies
            .retain(|number, _| self.core.asks.contains_key(number));
        queue.replies.insert(id.number, reply);
    }
}

impl World<Forks> {
    /// An empty forking world, its clock at zero, its random stream started
    /// from `seed`.
    pub fn forking(seed: Seed) -> World<Forks> {
        World::empty(seed)
    }

    /// A copy of the world that goes its own way: a step in one changes
    /// nothing in the other.
    ///
    /// Every proc, link, queued packet, state, event, wake and ready
    /// proc is forked, with the same ids, and the random stream with its
    /// place, so the fork and the original draw the same bytes next. Until
    /// the ledger's merge, the budget counts are not: the fork's budget
    /// nodes start with nothing counted, and its packets are unpaid copies.
    /// [`BudgetId`] says why.
    pub fn fork(&self) -> World<Forks> {
        World {
            core: fictionet_buf::Fork::fork(&self.core),
            parts: self
                .parts
                .iter()
                .map(|(&id, part)| (id, part.fork(())))
                .collect(),
            typed: Typed {
                shelf: self.typed.shelf.fork(()),
                spawned: Vec::new(),
            },
        }
    }
}

impl<K: Kind> World<K> {
    fn empty(seed: Seed) -> World<K> {
        World {
            core: Core::new(seed),
            parts: BTreeMap::new(),
            typed: Typed::new(),
        }
    }

    /// Adds `part` as a proc, under `parent` if given, and returns its id.
    /// It is ready: the next step steps it. A proc with a parent is
    /// cancelled when its parent retires, if it has not finished first.
    ///
    /// A forking world takes only a part that is
    /// [`Fork`](fictionet_buf::Fork): `Part<Forks>` has no implementation
    /// for any other, so the call does not compile.
    ///
    /// # Panics
    ///
    /// If `parent` names a proc that has retired.
    pub fn spawn(&mut self, parent: Option<ProcId>, part: impl Part<K>) -> ProcId {
        let id = self.core.add_proc(parent, None);
        self.parts.insert(id, part.erase());
        self.core.ready(id);
        id
    }

    /// A new link between two ends, each of whose queues holds at most
    /// `limit` bytes if there is a limit, counting each packet's capacity
    /// and [`PACKET_COST`](crate::PACKET_COST). [`LinkEnd`] says how a link
    /// behaves.
    pub fn link(&mut self, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        self.core.link(limit, None)
    }

    /// Attaches a sandbox called `name`, whose largest packet is `mtu`
    /// bytes. World code reads its frames from, and sends its frames to,
    /// [`end`](Self::end). Its frames are paid for by the world's root
    /// budget, which never refuses, until a proc calls
    /// [`Env::pay_from`].
    ///
    /// Fails with [`AttachError::Taken`] if an attachment with that name is
    /// attached, and with [`AttachError::BadName`] if the name is empty or
    /// longer than 255 bytes.
    pub fn attach(&mut self, name: &str, mtu: u16) -> Result<AttachId, AttachError> {
        self.core.attach(name, mtu)
    }

    /// Detaches `id`: its frames still queued for the outside are lost,
    /// and world code reads the frames that came in before, then
    /// [`Closed`]. Its name is free to attach again.
    pub fn detach(&mut self, id: AttachId) {
        self.core.detach(id);
    }

    /// The end world code uses for attachment `id`.
    pub fn end(&self, id: AttachId) -> Option<LinkEnd> {
        self.core.end(id)
    }

    /// The largest packet attachment `id` takes, as given to
    /// [`attach`](Self::attach).
    pub fn mtu(&self, id: AttachId) -> Option<u16> {
        self.core.mtu(id)
    }

    /// Offers the world an input. A refusal hands it back: a frame the
    /// budget that pays for its attachment has no room for. Once a frame
    /// is refused, its attachment's frames are refused until
    /// [`wants`](Self::wants) is true. A frame for an attachment that is
    /// not there is dropped.
    pub fn input(&mut self, input: Input) -> Result<(), Input> {
        self.core.input(input)
    }

    /// Whether the world takes frames from attachment `id` now: false once
    /// it refused one, until the budget that pays for them has room for
    /// that frame again, and for an attachment that is not there.
    pub fn wants(&self, id: AttachId) -> bool {
        self.core.wants(id)
    }

    /// The next frame for attachment `id`, if any. Pull one only when the
    /// device has room for it: until then it waits in the world. Taking it
    /// gives back its charge, and a proc waiting for that room is readied.
    pub fn egress(&mut self, id: AttachId) -> Option<Frame> {
        self.core.egress(id)
    }

    /// Whether the world holds a frame for attachment `id`.
    pub fn has_egress(&self, id: AttachId) -> bool {
        self.core.has_egress(id)
    }

    /// Runs the world at `now`: readies the procs whose wake time has
    /// come, then steps ready procs until none is ready. See the
    /// [module](self) for the order, and the guarantee that holds when it
    /// returns `Ok`.
    ///
    /// Refuses a `now` earlier than the last step's.
    pub fn step(&mut self, now: Instant) -> Result<(), WorldError> {
        if now < self.core.now {
            return Err(WorldError::Backwards {
                last: self.core.now,
                now,
            });
        }
        self.core.now = now;
        self.core.fire(now);
        self.core.poll_rooms();
        while let Some(id) = self.core.next_ready() {
            self.core.clear_waits(id);
            let mut part = self
                .parts
                .remove(&id)
                .expect("a proc that has not retired has its part");
            let mut env = Env::new(&mut self.core, &mut self.typed, id, false);
            let poll = part.step(&mut env);
            let declared = env.finish();
            debug_assert!(
                !declared.again || declared.worked,
                "{} called again() in a step in which it took no packet or reply, \
                 handed the world nothing, and took or gave back no charge",
                part.name()
            );
            self.place_spawned();
            match poll {
                Poll::Pending => {
                    self.parts.insert(id, part);
                    self.core.install(id, declared);
                }
                Poll::Ready(()) => {
                    drop(part);
                    self.retire(id);
                }
            }
            self.core.poll_rooms();
        }
        assert!(
            self.core.ready.is_empty(),
            "a world step ended with procs ready"
        );
        assert!(
            self.deadline().is_none_or(|at| at > now),
            "a world step ended with a deadline that is not later than its time"
        );
        Ok(())
    }

    /// When the world next has work: now, if a proc is ready or the room
    /// one waits for has freed, otherwise its earliest wake time, and
    /// `None` if nothing will happen until an input comes.
    pub fn deadline(&self) -> Option<Instant> {
        if !self.core.ready.is_empty() || self.core.room_now() {
            return Some(self.core.now);
        }
        self.core.first_wake()
    }

    /// The time of the last step, or zero before the first.
    pub fn now(&self) -> Instant {
        self.core.now
    }

    /// How many procs have not retired.
    pub fn live(&self) -> usize {
        self.core.live()
    }

    /// The next event of type `E` the world's procs emitted, oldest first.
    pub fn event<E: 'static>(&mut self) -> Option<E> {
        self.typed.shelf.get_mut::<VecDeque<E>>()?.pop_front()
    }

    /// Adds `value` to the world's states, for its procs to reach with
    /// [`Env::state`], and returns its id.
    pub fn add_state<T: Data<K>>(&mut self, value: T) -> Id<T> {
        self.typed
            .shelf
            .get_or_make::<Arena<T>>(|| T::states(Arena::new()))
            .insert(value)
    }

    /// The state `id` names, if this world made it.
    pub fn state<T: 'static>(&self, id: Id<T>) -> Option<&T> {
        self.typed.shelf.get::<Arena<T>>()?.get(id)
    }

    /// Puts the procs the last step spawned in place, ready, in spawn
    /// order.
    fn place_spawned(&mut self) {
        for (id, part) in self.typed.spawned.drain(..) {
            self.parts.insert(id, part);
            self.core.ready(id);
        }
    }

    /// Retires `id`, whose part is done: cancels its children first, then
    /// takes out its wake, closes its link ends and retires its budget
    /// node.
    fn retire(&mut self, id: ProcId) {
        for child in self.children(id) {
            self.cancel(child);
        }
        self.core.retire_proc(id);
    }

    /// Cancels `id` and retires it: its children first, then its part's
    /// [`cancel`](Step::cancel).
    fn cancel(&mut self, id: ProcId) {
        for child in self.children(id) {
            self.cancel(child);
        }
        if let Some(part) = self.parts.remove(&id) {
            let mut env = Env::new(&mut self.core, &mut self.typed, id, true);
            part.cancel(&mut env);
            // A proc being retired waits for nothing.
            drop(env.finish());
        }
        self.core.retire_proc(id);
    }

    fn children(&self, id: ProcId) -> Vec<ProcId> {
        self.core
            .children(id)
            .map(<[_]>::to_vec)
            .unwrap_or_default()
    }
}

/// A world holds what its procs, queued packets, states, events and asks
/// hold.
impl<K: Kind> Audit for World<K> {
    fn audit(&self, held: &mut Held) {
        for part in self.parts.values() {
            part.audit(held);
        }
        self.core.audit(held);
        self.typed.shelf.audit(held);
    }
}

impl<K: Kind> std::fmt::Debug for World<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("World")
            .field("now", &self.core.now)
            .field("live", &self.core.live())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests;
