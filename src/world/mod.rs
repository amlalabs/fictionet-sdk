//! The world core: one value that holds a whole world, stepped by the
//! loop that runs it.
//!
//! A [`World<S, P>`](World) holds its state, one value of the author's
//! type `S`, and its procs, each a value of type `P` that is a [`Step`]
//! and waits by telling its [`Env`] what it waits for. Beside them is the
//! core they share: the clock, the links, the budget nodes, the
//! attachments and the asks in flight, which is plain ids, integers and
//! packets. [`World::step`] runs the procs. A loop calls it with the
//! time, between feeding the world its inputs and pulling its outputs:
//! [`lab`] on a clock that jumps to the next deadline, and [`Real`] on the
//! host's clock.
//!
//! # State and procs
//!
//! A proc reaches the state with [`Env::state`], and the world's owner
//! with [`World::state`] and [`World::state_mut`]. What a proc has for
//! the owner, such as an event or a request of the outside, it puts in
//! the state for the owner to take.
//!
//! `P` is the type of every proc the world runs: for a world of several
//! kinds of proc, an enum with an arm for each, whose step steps the arm.
//! [`World::spawn`] and [`Env::spawn`] take anything that converts into
//! it. A step that works in any world, as the primitives here do,
//! implements `Step<S, P>` for every `S` and `P`, and a proc of a
//! concrete world runs it inside its own step.
//!
//! A world forks when its state and its procs do: [`World::fork`] exists
//! for a world whose `S` and `P` are [`Fork`]. A fork has the same asks in
//! flight as its original ([`World::asks_in_flight`]), and the owner
//! answers each in each world that goes on.
//!
//! ```
//! use std::task::Poll;
//! use fictionet::world::{Edge, Env, Step, World, lab};
//! use fictionet_buf::Fork;
//!
//! /// How many steps the procs took.
//! #[derive(Default, Fork)]
//! struct Tally {
//!     steps: u32,
//! }
//!
//! /// Counts its steps in the state, and is done after three.
//! #[derive(Fork)]
//! struct Count(u32);
//!
//! impl Step<Tally, Count> for Count {
//!     type Output = ();
//!
//!     fn step(&mut self, env: &mut Env<'_, Tally, Count>) -> Poll<()> {
//!         self.0 += 1;
//!         env.state().steps += 1;
//!         if self.0 == 3 {
//!             return Poll::Ready(());
//!         }
//!         env.wake_at(env.now() + fictionet::time::ms(1)).unwrap();
//!         Poll::Pending
//!     }
//! }
//!
//! let mut world: World<Tally, Count> = World::new(Tally::default());
//! world.spawn(None, Count(0));
//! world.step(world.now()).unwrap();
//! let fork = world.fork();
//! lab(&mut world, &mut Edge::new()).unwrap();
//! assert_eq!((world.state().steps, fork.state().steps), (3, 1));
//! assert_eq!((world.live(), fork.live()), (0, 1));
//! ```
//!
//! A world whose procs do not fork has no `fork`:
//!
//! ```compile_fail,E0599
//! # use std::task::Poll;
//! # use fictionet::world::{Env, Step, World};
//! /// Not `Fork`.
//! struct Count(u32);
//! # impl Step<(), Count> for Count {
//! #     type Output = ();
//! #     fn step(&mut self, _: &mut Env<'_, (), Count>) -> Poll<()> { Poll::Ready(()) }
//! # }
//!
//! let world: World<(), Count> = World::new(());
//! world.fork();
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
//! When `step` returns `Ok(`[`Turn::Settled`]`)`, no proc is ready, and
//! [`deadline`](World::deadline) is `None` or later than `now`. It holds
//! by construction: a wake time must be later than now
//! ([`Env::wake_at`]), firing a wake takes it out, a proc has one wake at
//! most, kept in its slot, and a retired proc has no slot. `step` asserts
//! it before it returns, in every build. A step that never lets the
//! ready queue empty, such as two procs that send each other packets with
//! no delay, or a proc that calls [`Env::again`] every time it is stepped,
//! never returns: that is a program that does not halt.
//!
//! A proc that breaks a rule of its calls on the [`Env`], such as using
//! an end that belongs to another proc, is ended, as [`World::cancel`]
//! ends it, and `step` returns at once with it and the [`Misstep`] that
//! names the rule in [`Turn::Ended`], which the caller must handle;
//! stepping again at the same time goes on with the turn. The call that
//! broke the rule changes nothing. Of the loops on `step`, [`lab`] stops
//! with [`LabError::Misstep`], the real loop ([`Real::run`]) hands the
//! misstep to its caller and goes on, and the async runtime panics, since
//! its tasks cannot misstep. A misstep in a proc's [`Step::cancel`] is
//! reported the same way, by the next [`World::step`], though its proc
//! was retiring already.
//!
//! # Maxima
//!
//! A world numbers the waits it arms, for wakes, for room and to post, to
//! order them: it arms at most `u64::MAX` over its life. Its procs, links,
//! asks and budget nodes are each kept in an arena of at most `u32::MAX`
//! slots ([`Arena`]). A step that would arm a wait past the first maximum,
//! or make a value in a full arena, is ended with
//! [`Misstep::ArmingMaximum`] or [`Misstep::ArenaFull`], and its call
//! makes nothing: a wait is not armed, and a call that returns an id
//! returns one that names nothing in the world.
//!
//! [`World::advance`] and [`World::step_one`] are the two halves of
//! `step`, for a checker that looks at the world between one proc's step
//! and the next, such as the explorer, which reads the core through
//! [`World::view`].
//!
//! # Combinators
//!
//! A step that waits for several things in turn is written from the
//! primitives with the [combinators](then), each a small struct over its
//! parts, or with [`steps!`](steps), which writes one from a script, as
//! a plain enum with a variant for each wait.
//!
//! # Budgets
//!
//! Memory is counted in a tree of [budget nodes](BudgetId), plain
//! integers in the core. A proc charges its node with [`Env::charge`], or
//! with the [`charge`] step, which waits until the bytes fit; a charge is
//! a node and a byte count, given back with [`Env::release`]. A charge
//! that fits goes through, and one that does not waits alone, as a packet
//! sent on a link whose paying node is full does; a release readies the
//! waits that now fit, oldest first, and a wait passed over
//! [`ROOM_SKIP_BOUND`] times holds its node's reservation. The
//! queues of an attachment count their frames against the node that pays
//! for it, so the world holds no more of a sandbox's frames than that
//! node has room for. A fork of a world forks the tree with its counts.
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

/// Whether `$core`, a [`Core`](self::core::Core), runs without the rule
/// that [`Mutation::$rule`](Mutation) takes out: only ever in a build with
/// the `explore` feature, and false in every other build.
#[cfg(feature = "explore")]
macro_rules! without {
    ($core:expr, $rule:ident) => {
        $core.mutation() == $crate::world::Mutation::$rule
    };
}

#[cfg(not(feature = "explore"))]
macro_rules! without {
    ($core:expr, $rule:ident) => {
        false
    };
}

mod ask;
mod attach;
mod basis;
mod budget;
mod buffers;
mod combinators;
mod core;
mod env;
mod held;
mod lab;
mod lane;
mod link;
#[cfg(feature = "explore")]
mod mutation;
#[cfg(not(target_arch = "wasm32"))]
#[allow(unsafe_code, reason = "the real loop's epoll wait and eventfd bell")]
mod poll;
mod primitives;
mod real;
mod step;
mod view;

use fictionet_buf::{Fifo, Fork, Seq};

pub use self::ask::AskId;
pub use self::attach::{AttachId, Frame, Input};
pub use self::basis::Basis;
pub use self::budget::{BudgetId, Charge};
pub use self::buffers::{BufferView, PoolId, PoolView, WindowId, WindowView};
pub use self::combinators::{
    Done, Elapsed, Join, Map, Repeat, Select, Selected, Then, Timeout, done, join, map, repeat,
    select, then, timeout,
};
pub use self::core::ProcId;
pub use self::env::{Env, NotAfterNow, Room};
pub use self::held::{GiveBack, Rebase};
pub use self::lab::{LabError, lab};
pub use self::lane::{Edge, LANE, Lane, Popped, Pushed, TURN};
pub use self::link::{Closed, LinkEnd};
#[cfg(feature = "explore")]
pub use self::mutation::Mutation;
pub use self::primitives::{Charging, Recv, SendPacket, Sleep, charge, recv, send, sleep};
#[cfg(not(target_arch = "wasm32"))]
pub use self::real::{Bell, Real, RealError};
pub use self::real::{RealClock, turn};
pub use self::step::Step;
pub use self::view::{AskView, EndView, LinkView, NodeView, PostView, ProcView, RoomView, View};
pub use fictionet_derive::steps;

use self::core::{Core, Declared, PROCS};
use crate::AttachError;
use crate::time::Instant;

#[cfg(all(verus_keep_ghost, verus_world))]
use vstd::prelude::*;

/// A whole world in one value: its state `S`, its procs, each a `P`, and
/// the [core](self) they share.
///
/// Two worlds are equal, and hash alike, when their states, their procs,
/// their cores and the missteps they have yet to report are, so a checker
/// can take the world itself as the key of a state.
#[derive(Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub struct World<S, P> {
    core: Core,
    state: S,
    /// Each proc's part, at its id's index: `None` where the proc in that
    /// slot has retired.
    parts: Seq<Option<P>, PROCS>,
    /// The missteps made in procs' cancels, oldest first, which
    /// [`step`](Self::step) has yet to report.
    missteps: Fifo<(ProcId, Misstep), PROCS>,
}

impl<S: PartialEq, P: PartialEq> PartialEq for World<S, P> {
    fn eq(&self, other: &World<S, P>) -> bool {
        self.core == other.core
            && self.state == other.state
            && self.parts == other.parts
            && self.missteps == other.missteps
    }
}

impl<S: Eq, P: Eq> Eq for World<S, P> {}

impl<S: std::hash::Hash, P: std::hash::Hash> std::hash::Hash for World<S, P> {
    fn hash<H: std::hash::Hasher>(&self, hasher: &mut H) {
        self.core.hash(hasher);
        self.state.hash(hasher);
        self.parts.hash(hasher);
        self.missteps.hash(hasher);
    }
}

/// Why [`World::step`] refused a time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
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

/// How a [`World::step`] ended.
#[must_use = "a turn ended for a misstep is not settled: handle the misstep, then step again"]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub enum Turn {
    /// No proc is ready, and the world's deadline is none or later than
    /// the step's time.
    Settled,
    /// The proc misstepped, and the world ended it. Procs may still be
    /// ready: a step at the same time goes on with the turn.
    Ended(ProcId, Misstep),
}

/// The proc a [`World::step_one`] stepped, and the misstep it made, if it
/// made one and the world ended it.
#[must_use = "a proc the world ended for a misstep is reported here"]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub struct Stepped {
    /// The proc stepped.
    pub id: ProcId,
    /// Why the world ended it, if it did for a misstep.
    pub misstep: Option<Misstep>,
}

/// Why the world ended a proc that broke a rule of its steps, or that
/// asked for more than the world has, which [`World::step`] reports in
/// [`Turn::Ended`].
///
/// The call that breaks the rule changes nothing in the world and
/// returns a neutral value, which each call's documentation names, so
/// the step goes on to its end. Then the world ends the proc, as
/// [`World::cancel`] ends it, and reports the first misstep the step
/// made. A misstep in a proc's [`cancel`](Step::cancel) changes nothing
/// either: the proc retires as it would have, and the next
/// [`World::step`] reports it, or [`World::next_misstep`] gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub enum Misstep {
    /// It used, handed on, let go of or took an end that belongs to
    /// another proc.
    ForeignEnd(LinkEnd),
    /// It took the post end of an inbox, which belongs to no proc: any
    /// proc sends through it, and it closes with the read end.
    PostEndTaken(LinkEnd),
    /// It named a budget node that is neither its own nor under its own,
    /// to pay for a link or an inbox, to spawn into, or to retire.
    NodeOutsideTree(BudgetId),
    /// It cancelled a live proc that is not under it.
    CancelOutsideTree(ProcId),
    /// It retired a budget node that a live proc still charges: one
    /// spawned into it, or into a node under it.
    RetiredCharged(BudgetId),
    /// Its cancel spawned a proc: a proc being retired starts nothing.
    SpawnWhileCancelling,
    /// It gave back a charge that a node no longer holds: given back
    /// already, or made in another world.
    ForeignCharge,
    /// It would have armed a wait, for room, to post, or to wake, after
    /// the world had armed the most it numbers: `u64::MAX` of them.
    ArmingMaximum,
    /// It would have made a proc, a link, an ask, a budget node or an
    /// attachment in an arena that holds the most it can.
    ArenaFull(Arena),
}

/// One of the arenas a world keeps. Each has at most `u32::MAX` slots,
/// and a slot is used up once its generation reaches `u32::MAX`, so each
/// holds at most `u32::MAX` values at once, fewer once slots are used up
/// ([`Misstep::ArenaFull`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub enum Arena {
    /// The procs.
    Procs,
    /// The links, inboxes included.
    Links,
    /// The asks in flight.
    Asks,
    /// The budget nodes, one of which each proc has.
    BudgetNodes,
    /// The charges not given back.
    Charges,
    /// The attached sandboxes.
    Attachments,
    /// The buffers, windows and pools of the buffer table.
    Buffers,
}

impl std::fmt::Display for Misstep {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Misstep::ForeignEnd(end) => {
                write!(f, "a proc used {end:?}, which belongs to another proc")
            }
            Misstep::PostEndTaken(end) => {
                write!(f, "a proc took {end:?}, the post end of an inbox")
            }
            Misstep::NodeOutsideTree(node) => write!(
                f,
                "a proc named {node:?}, which is neither its own budget node nor under it"
            ),
            Misstep::CancelOutsideTree(proc) => {
                write!(f, "a proc cancelled {proc:?}, which is not under it")
            }
            Misstep::RetiredCharged(node) => write!(
                f,
                "a proc retired {node:?}, which a live proc still charges"
            ),
            Misstep::SpawnWhileCancelling => f.write_str("a proc spawned in its cancel"),
            Misstep::ForeignCharge => {
                f.write_str("a proc gave back a charge its node no longer holds")
            }
            Misstep::ArmingMaximum => {
                f.write_str("a proc armed a wait after the world had armed the most it numbers")
            }
            Misstep::ArenaFull(arena) => {
                write!(
                    f,
                    "a proc made a value in the {arena:?} arena, which is full"
                )
            }
        }
    }
}

impl std::error::Error for Misstep {}

/// How many charges may pass the oldest wait for room in a node before
/// that wait holds the node's reservation ([`Env::charge`]).
pub const ROOM_SKIP_BOUND: usize = 4;

impl<S, P> World<S, P> {
    /// An empty world with state `state`, and its clock at zero.
    pub fn new(state: S) -> World<S, P> {
        World {
            core: Core::new(Instant::ZERO, ROOM_SKIP_BOUND),
            state,
            parts: Seq::new(),
            missteps: Fifo::new(),
        }
    }

    /// The world, whose waits for room hold their reservation after
    /// `skips` passes in place of [`ROOM_SKIP_BOUND`]: for the checks of
    /// the reservation, which run it at bounds small enough to reach. A
    /// world a program runs has the one bound.
    #[cfg(any(test, feature = "explore"))]
    pub fn with_room_skip_bound(mut self, skips: usize) -> World<S, P> {
        self.core.budgets.set_skips(skips);
        self
    }

    /// The world's state.
    pub fn state(&self) -> &S {
        &self.state
    }

    /// The part of a proc that has not retired, read only.
    pub fn part(&self, id: ProcId) -> Option<&P> {
        self.core
            .is_live(id)
            .then(|| self.parts.get(id.index()))??
            .as_ref()
    }

    /// The world's state, to change. A proc learns of the change when it
    /// is next stepped: [`ring`](Self::ring) the proc the change is for.
    /// An answer to an ask is given with [`answer`](Self::answer), which
    /// readies the proc that asked.
    pub fn state_mut(&mut self) -> &mut S {
        &mut self.state
    }

    /// Rings proc `proc`, as [`Env::ring`] does: the next step steps it,
    /// whatever it waits for. A proc that has retired hears nothing.
    pub fn ring(&mut self, proc: ProcId) {
        self.core.ready(proc);
    }

    /// A new link between two ends, each of whose queues holds at most
    /// `limit` bytes if there is a limit, counting each packet's capacity
    /// and [`PACKET_COST`](crate::PACKET_COST). What its queues hold counts
    /// against the world's root, which refuses a packet only when the packet
    /// and the bytes the whole world holds would together pass `usize::MAX`.
    /// [`LinkEnd`] says how a
    /// link behaves. Its ends belong to no proc, and no proc uses them, until
    /// they are handed to one with [`give`](Self::give).
    pub fn link(&mut self, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        self.core.link(limit, None)
    }

    /// Hands `end` to proc `to`, from the proc it belongs to if any: it
    /// closes when `to` retires. An end handed to a proc that has retired
    /// closes.
    pub fn give(&mut self, end: LinkEnd, to: ProcId) {
        self.core.give(end, to);
    }

    /// Closes `end`, and the link with it, whichever proc it belongs to, as
    /// [`Env::close`] does: for an end held by something outside the procs'
    /// steps when that goes away.
    pub fn close(&mut self, end: LinkEnd) {
        self.core.close(end);
    }

    /// A new budget node under the world's root, of at most `limit`
    /// bytes, such as the one that pays for an attachment.
    pub fn budget(&mut self, limit: usize) -> BudgetId {
        self.core.add_budget(None, limit)
    }

    /// Attaches a sandbox called `name`, whose largest packet is `mtu`
    /// bytes, paid for by budget node `payer`. World code reads its frames
    /// from, and sends its frames to, [`end`](Self::end). The frames
    /// waiting in the world either way count against `payer`: a frame in
    /// is refused, and a send out waits, while it has no room. If `payer`
    /// retires, the world's root pays from then on.
    ///
    /// Fails with [`AttachError::Taken`] if an attachment with that name is
    /// attached, with [`AttachError::BadName`] if the name is empty or
    /// longer than 255 bytes, and with [`AttachError::ArenaFull`] if the
    /// links' or the attachments' arena is full.
    ///
    /// # Panics
    ///
    /// If `payer` has retired.
    pub fn attach(
        &mut self,
        name: &str,
        mtu: u16,
        payer: BudgetId,
    ) -> Result<AttachId, AttachError> {
        self.core.attach(name, mtu, payer)
    }

    /// Detaches `id`: its frames still queued for the outside are lost,
    /// and world code reads the frames that came in before, then
    /// [`Closed`]. Its name is free to attach again.
    pub fn detach(&mut self, id: AttachId) {
        self.core.detach(id);
    }

    /// The end world code uses for attachment `id`. It belongs to no proc
    /// until it is handed to one with [`give`](Self::give).
    pub fn end(&self, id: AttachId) -> Option<LinkEnd> {
        self.core.end(id)
    }

    /// The largest packet attachment `id` takes, as given to
    /// [`attach`](Self::attach).
    pub fn mtu(&self, id: AttachId) -> Option<u16> {
        self.core.mtu(id)
    }

    /// How many frames attachment `id` sent in that were larger than the
    /// whole limit of the node that pays for its frames, and so could
    /// never fit: [`input`](Self::input) drops such a frame and counts it,
    /// and the frames behind it go on.
    pub fn dropped(&self, id: AttachId) -> Option<u64> {
        self.core.dropped(id)
    }

    /// Whether attachment `id`'s world end is open: false once world code
    /// closed it, and for an attachment that is not there.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    pub(crate) fn attachment_open(&self, id: AttachId) -> bool {
        self.core.end(id).is_some_and(|end| self.core.is_open(end))
    }

    /// Whether `end` is open: false once it closed, and for an end of no
    /// link.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    pub(crate) fn end_open(&self, end: LinkEnd) -> bool {
        self.core.is_open(end)
    }

    /// Retires `node`, a node made under the root for an attachment, and
    /// every node under it, as [`Env::retire`] does for a proc's own. A
    /// node that has retired already is passed over.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    pub(crate) fn retire_budget(&mut self, node: BudgetId) {
        if self.core.budgets.contains(node) {
            self.core.retire_budget(node);
        }
    }

    /// The asks whose answers have not come. A fork of the world has the
    /// same asks in flight, and its owner answers each in each world that
    /// goes on: a proc whose ask is never answered waits for good.
    pub fn asks_in_flight(&self) -> impl Iterator<Item = AskId> + '_ {
        self.core.asks_in_flight()
    }

    /// Offers the world an input. A refusal hands it back: a frame the
    /// budget node that pays for its attachment has no room for, or one
    /// for an attachment whose world end has closed. Once a frame is
    /// refused, its attachment's frames are refused until
    /// [`wants`](Self::wants) is true. A frame for an attachment that is
    /// not there is dropped.
    pub fn input(&mut self, input: Input) -> Result<(), Input> {
        self.core.input(input)
    }

    /// Whether the world takes frames from attachment `id` now: false once
    /// it refused one, until the node that pays for them has room for
    /// that frame again, and for good once the attachment's world end has
    /// closed or the attachment is not there.
    pub fn wants(&self, id: AttachId) -> bool {
        self.core.wants(id)
    }

    /// The next frame for attachment `id`, if any. Pull one only when the
    /// device has room for it: until then it waits in the world. Taking it
    /// frees the room it took, and a proc waiting for that room is
    /// readied.
    pub fn egress(&mut self, id: AttachId) -> Option<Frame> {
        self.core.egress(id)
    }

    /// Whether the world holds a frame for attachment `id`.
    fn has_egress(&self, id: AttachId) -> bool {
        self.core.has_egress(id)
    }

    /// Notes that the outside has answered ask `id`, whose answer the
    /// owner has put in the state, and readies the proc that asked if it
    /// waits for it. An ask whose proc has retired, or that was answered
    /// already, is passed over.
    pub fn answer(&mut self, id: AskId) {
        self.core.answer(id);
    }

    /// Forgets ask `id`, answered or not, whichever proc made it, as
    /// [`Env::forget`] does: for an ask kept by something outside the
    /// procs' steps when that goes away. An answer to it that comes later
    /// is dropped. An ask the core no longer keeps is passed over.
    pub fn forget(&mut self, id: AskId) {
        self.core.forget_kept(id);
    }

    /// When the world next has work: now, if a proc is ready, otherwise
    /// its earliest wake time, and `None` if nothing will happen until an
    /// input comes.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        requires self.kept(),
        ensures result == self.deadline_spec(),
    ))]
    pub fn deadline(&self) -> Option<Instant> {
        if !self.core.ready.is_empty() && !without!(self.core, DeadlineIgnoresReady) {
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

    /// The oldest misstep made in a proc's [`cancel`](Step::cancel) that
    /// the world has not reported yet, with its proc, which has retired.
    /// [`step`](Self::step) reports each in a [`Turn::Ended`]; a loop
    /// built on [`step_one`](Self::step_one) takes them here.
    pub fn next_misstep(&mut self) -> Option<(ProcId, Misstep)> {
        self.missteps.pop_front()
    }

    /// Runs the world from now on without the rule `mutation` takes out,
    /// or with every rule for [`Mutation::None`].
    #[cfg(feature = "explore")]
    pub fn set_mutation(&mut self, mutation: Mutation) {
        self.core.budgets.mutation = mutation;
    }
}

impl<S, P: Step<S, P, Output = ()>> World<S, P> {
    /// Adds `part` as a proc, under `parent` if given, and returns its id.
    /// It is ready: the next step steps it. A proc with a parent is
    /// cancelled when its parent retires, if it has not finished first.
    ///
    /// # Panics
    ///
    /// If `parent` names a proc that has retired.
    pub fn spawn(&mut self, parent: Option<ProcId>, part: impl Into<P>) -> ProcId {
        let id = self.core.add_proc(parent, None);
        self.place(id, part.into());
        id
    }

    /// Adds `part` as a proc under no proc, whose own node is under
    /// `budget`, a node the world's owner made ([`budget`](Self::budget)),
    /// so its charges count against `budget` too: what a sandbox's procs
    /// share. Returns its id. It is ready: the next step steps it.
    ///
    /// # Panics
    ///
    /// If `budget` names a node that has retired.
    pub fn spawn_in(&mut self, budget: BudgetId, part: impl Into<P>) -> ProcId {
        assert!(
            self.core.budgets.contains(budget),
            "a proc is spawned into a node that has not retired"
        );
        let id = self.core.add_proc(None, Some(budget));
        self.place(id, part.into());
        id
    }

    /// Runs the world at `now`: readies the procs whose wake time has
    /// come, then steps ready procs until none is ready, and returns
    /// [`Turn::Settled`]. See the [module](self) for the order, and the
    /// guarantee that holds then.
    ///
    /// A proc that missteps is ended, as [`cancel`](Self::cancel) ends it,
    /// and the step returns [`Turn::Ended`] with it at once, the turn not
    /// settled: procs may still be ready. Stepping again at the same time
    /// goes on with the turn.
    ///
    /// Refuses a `now` earlier than the last step's.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::external)]
    pub fn step(&mut self, now: Instant) -> Result<Turn, WorldError> {
        self.advance(now)?;
        // The one loop not bounded by a length: a world whose procs keep
        // readying each other at one time never ends its step.
        loop {
            if let Some((id, misstep)) = self.next_misstep() {
                return Ok(Turn::Ended(id, misstep));
            }
            let Some(stepped) = self.step_one() else {
                break;
            };
            if let Some(misstep) = stepped.misstep {
                return Ok(Turn::Ended(stepped.id, misstep));
            }
        }
        assert!(
            self.core.ready.is_empty(),
            "a world step ended with procs ready"
        );
        assert!(
            self.deadline().is_none_or(|at| at > now),
            "a world step ended with a deadline that is not later than its time"
        );
        Ok(Turn::Settled)
    }

    /// The first half of [`step`](Self::step): moves the world's clock to
    /// `now` and readies every proc whose wake time has come, taking each
    /// wake out. Refuses a `now` earlier than the last.
    ///
    /// `step` is this, then [`step_one`](Self::step_one) until no proc is
    /// ready. The two halves are for a checker that looks at the world
    /// between one proc's step and the next, such as the explorer. A loop
    /// built on them keeps the guarantee `step` asserts only if it calls
    /// `advance` again once no proc is ready, and not before: time stands
    /// still while procs are ready.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        requires old(self).kept(),
        ensures final(self).kept(),
    ))]
    pub fn advance(&mut self, now: Instant) -> Result<(), WorldError> {
        if now < self.core.now && !without!(self.core, MovesBack) {
            return Err(WorldError::Backwards {
                last: self.core.now,
                now,
            });
        }
        self.core.now = now;
        self.core.fire(now);
        Ok(())
    }

    /// Steps the proc at the front of the ready queue at the world's time,
    /// and returns its id with any misstep it made, or `None` if no proc
    /// is ready. Its waits and its wake are registered, or it retires if
    /// it is done, or it is ended for its misstep, before this returns,
    /// and the procs it spawned are ready behind the others.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::external)]
    pub fn step_one(&mut self) -> Option<Stepped> {
        let id = self.core.next_ready()?;
        let ((), misstep) = self.stepped(id, |parts, env| {
            let part = parts
                .get_mut(id.index())
                .and_then(Option::as_mut)
                .expect("a proc that has not retired has its part");
            ((), part.step(env).is_ready())
        });
        Some(Stepped { id, misstep })
    }

    /// Lends proc `proc` a step whose moves `body` makes, and returns what
    /// `body` gives, or `None`, with `body` not called, if the proc has
    /// retired. It is how the world's owner does, between turns, what only
    /// a step can: the owner keeps a proc for what it holds in the world,
    /// one whose own step waits for nothing, and enters it.
    ///
    /// Inside `body` the [`Env`] is `proc`'s, as in any step of it:
    /// [`Env::id`] is `proc`. A charge counts against `proc`'s node, and
    /// only `proc`, in a step of its own or one lent to it, gives it back.
    /// An end made or taken is `proc`'s, a proc spawned is its child, and
    /// an ask is its ask. Every wait `body` declares is `proc`'s wait: when
    /// it comes, `proc` is readied and its own step runs. And as in any
    /// step, what `proc` waited for before is forgotten: `body` declares
    /// what it waits for from here on. None of it is the caller's.
    ///
    /// A rule of the env that `body` breaks ends `proc`, and the next
    /// [`step`](Self::step) reports the misstep.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::external)]
    pub fn enter<T>(
        &mut self,
        proc: ProcId,
        body: impl FnOnce(&mut Env<'_, S, P>) -> T,
    ) -> Option<T> {
        if !self.core.is_live(proc) {
            return None;
        }
        let (out, misstep) = self.stepped(proc, |_, env| (body(env), false));
        if let Some(misstep) = misstep {
            self.missteps.push_back((proc, misstep));
        }
        Some(out)
    }

    /// A step of `id`, a live proc, whose moves `body` makes with the
    /// procs' parts and the step's env: `body` gives its output and
    /// whether the proc is done. What the step waits for and its wake are
    /// registered, or the proc retires if it is done, or it is ended for
    /// the misstep it made, which is returned, and the procs it spawned
    /// are ready behind the others.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::external)]
    fn stepped<T>(
        &mut self,
        id: ProcId,
        body: impl FnOnce(&mut Seq<Option<P>, PROCS>, &mut Env<'_, S, P>) -> (T, bool),
    ) -> (T, Option<Misstep>) {
        self.core.clear_waits(id);
        let mut spawned = Fifo::new();
        let mut declared = Declared::default();
        let mut env = Env::new(
            &mut self.core,
            &mut self.state,
            &mut spawned,
            &mut declared,
            id,
            false,
        );
        let (out, done) = body(&mut self.parts, &mut env);
        let noted = declared.misstep;
        for _ in 0..spawned.len() {
            let (child, part) = spawned.pop_front().expect("within the length");
            self.place(child, part);
        }
        for at in 0..declared.ended.len() {
            let ended = *declared.ended.get(at).expect("within the length");
            self.cancel(ended);
        }
        // Without its rule, ending a proc under this one ends the rest of
        // this one's children with it.
        if !declared.ended.is_empty() && without!(self.core, CancelsSiblings) {
            self.cancel_children(id);
        }
        let misstep = if done {
            // A proc that is done retires as it would have, and a rule it
            // broke on the way is still reported.
            self.retire(id);
            noted
        } else {
            let misstep = match noted {
                Some(misstep) => Some(misstep),
                None if !self.core.install(id, declared.wake, declared.again) => {
                    Some(Misstep::ArmingMaximum)
                }
                None => None,
            };
            if misstep.is_some() {
                self.cancel(id);
            }
            misstep
        };
        // In the tests, every step leaves each proc's count of its ends
        // equal to what the owner index finds.
        #[cfg(test)]
        debug_assert!(self.core.owners_hold(), "each proc counts the ends it owns");
        (out, misstep)
    }

    /// Puts `part` in `id`'s slot, ready.
    fn place(&mut self, id: ProcId, part: P) {
        let index = id.index();
        for _ in self.parts.len()..=index {
            self.parts.push(None);
        }
        *self.parts.get_mut(index).expect("placed above") = Some(part);
        self.core.ready(id);
    }

    /// Retires `id`, whose part is done: cancels its children first, then
    /// takes out its part and its slot, which closes its link ends and
    /// retires its budget node.
    fn retire(&mut self, id: ProcId) {
        if !without!(self.core, RetireLeavesChildren) {
            self.cancel_children(id);
        }
        if let Some(part) = self.parts.get_mut(id.index()) {
            *part = None;
        }
        self.core.retire_proc(id);
    }

    /// Cancels `id` and retires it: its children first, then its part's
    /// [`cancel`](Step::cancel). A proc that has retired already is passed
    /// over.
    pub fn cancel(&mut self, id: ProcId) {
        let parent_first = without!(self.core, ParentFirst);
        if !parent_first {
            self.cancel_children(id);
        }
        if let Some(part) = self.parts.get_mut(id.index()).and_then(Option::take)
            && !without!(self.core, DropsCancelled)
        {
            let mut spawned = Fifo::new();
            let mut declared = Declared::default();
            let mut env = Env::new(
                &mut self.core,
                &mut self.state,
                &mut spawned,
                &mut declared,
                id,
                true,
            );
            part.cancel(&mut env);
            // What a proc being retired declares, retiring it forgets, but
            // for a rule it broke, which the world reports.
            if let Some(misstep) = declared.misstep {
                self.missteps.push_back((id, misstep));
            }
        }
        if parent_first {
            self.cancel_children(id);
        }
        self.core.retire_proc(id);
    }

    /// Cancels each of `id`'s children.
    fn cancel_children(&mut self, id: ProcId) {
        let children = self.core.children(id);
        for at in 0..children.len() {
            self.cancel(*children.get(at).expect("within the length"));
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../../verification/world/kani/core.rs"]
mod proofs;

#[cfg(all(verus_keep_ghost, verus_world))]
#[path = "../../verification/verus/world/world.rs"]
mod verus_proofs;
