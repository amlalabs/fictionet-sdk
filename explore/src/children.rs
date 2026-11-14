//! The real `Children` over a mux, explored.
//!
//! [`Children`] puts one layer on each child of a multiplexed connection.
//! Here it runs in a real [`Driver`] over a mux written in this module,
//! which keeps its children in the real [`Slots`] and applies every command
//! `Children` issues to the child whose id it names, through them. Each
//! child's layer is a [`Kid`]: a tiny scripted layer that takes the events
//! it is offered, unless it is stuck, holds what it took when it retains
//! payload, hands over the writes it is given, and reports work when it is
//! given some. The explorer is the environment: the mux opens children,
//! sends their events within the credit `Children` granted (or past it),
//! grants credit for their commands, closes them as a peer reset does, and
//! takes `Children`'s commands; the layer above sends a control command
//! and the peer connection traffic; a result arrives late for any id ever
//! handed out; memory on a child's budget is taken and given back; and a
//! runtime takes the children's work, runs it and polls it. Every move of
//! the environment is followed by the runner's: it runs the stack, offers
//! an event `Children` handed back again, and takes what is ready for it.
//!
//! These properties are checked on every state ([`Model::check`]):
//!
//! - **NoStaleDelivery.** A command for a child that is gone never reaches
//!   the child that has its slot now, and a work result never reaches a
//!   child it was not meant for.
//! - **EventCredit.** `Children` never takes more of a child's events than
//!   the credit it granted for them, and never grants more than the
//!   child's window and what its layer let go of. So a child that stops
//!   reading holds at most its window.
//! - **MuxEventCredit.** With a mux that keeps to its credit, the mux's
//!   credit for a child, with the grants still on their way to it and an
//!   event handed back, is what `Children` granted less what it took.
//! - **CommandCredit.** No child sends the mux more than the mux granted.
//! - **SendsLeaveReserve.** The children's commands in `Children`'s queue
//!   never take the places it keeps for connection control and credit:
//!   at most [`SEND_PLACES`] of them at any time the mux reads the queue.
//! - **BoundedItems.** A child holds at most [`PLACE`] events in its place,
//!   however small, and one completion.
//! - **MuxNeverHeld.** Where memory never runs out, `Children` never hands
//!   a child's event back to the mux.
//! - **BoundedJobs** and **NoCancelledPoll.** The runtime runs at most its
//!   limit of jobs, and polls no work of a child that has closed, by the
//!   cancellation `Children` gives it ([`ChildWork::cancelled`]).
//! - **InOrder.** A child's layer takes its events in the order the mux
//!   sent them, a completion apart. The explorer's account of what a
//!   child's place holds rests on it, and is checked by it.
//! - **RunEnds.** A run of the stack ends with nothing moving.
//!
//! On the graph, with every move of the environment bounded, these hold
//! where the setup calls for them ([`Setup`]), and [`Model::settled`] is
//! that each is met:
//!
//! - **ControlProgress.** A control command from above is taken.
//! - **ConnectionProgress.** The peer's connection traffic is read.
//! - **CommandsGo.** A live child's commands reach the mux.
//! - **CompletionProgress.** A completion reaches its live child.
//! - **CancelledWorkLeaves.** A closed child's work leaves the runtime.
//! - **CreditReturns.** Credit a live child's layer let go of goes back to
//!   the mux.
//!
//! # The key
//!
//! Most of `Children`'s state is private, so a state's key is built from
//! what can be read: the mux, the scripts of the children's layers, the
//! runtime, the budgets' counts, and the explorer's account of each child
//! (what `Children` took, granted and issued for it, and what its place
//! holds). After a move that ends with a full run, with no open child's
//! budget pressed, so that no child can be waiting for memory, nothing
//! woken, and the commands taken off `Children`'s queue, `Children` holds no child in its ready or work lists and nothing
//! in its queues, and each child's inbox, credit and debts follow from
//! that account; the key is then that record alone. Anywhere else the key
//! is the record at the last such state with the moves made since, which
//! pins the state, since the code is repeatable. Where the mux lags behind
//! `Children`'s queue ([`Setup::Queue`]) no state is such a state, and the
//! key is the whole path.
//!
//! # The controls
//!
//! Each [`Variant`] but [`Variant::Holds`] is a wrong part written against
//! the public traits, from a `Children_without_*` configuration of the
//! TLA+ model this replaces, and must break the property it names:
//!
//! | Configuration | Wrong part | Breaks |
//! | --- | --- | --- |
//! | `muxchecksgeneration` | [`Variant::GenerationBlindMux`] | NoStaleDelivery |
//! | `keybywholeid` | [`Variant::SlotKeyedResults`] | NoStaleDelivery |
//! | `checkcommandcredit` | [`Variant::FreeWrites`] | CommandCredit |
//! | `checkoverrun` | [`Variant::FreeData`] | EventCredit |
//! | `wakeoncredit` | [`Variant::DeafToCredit`] | CommandsGo, as a deadlock |
//! | `keepwaiting` | [`Variant::DeafToRoom`] | CommandsGo, as a deadlock |
//! | `wakeonrelease` | [`Variant::DeafToReleases`] | CreditReturns, as a deadlock |
//! | `urgent` | [`Variant::UnmarkedCompletions`] | CompletionProgress, as a deadlock |
//! | `workownership` | [`Variant::PollsCancelled`] | NoCancelledPoll |
//! | `joblimit` | [`Variant::ForgetsCancelledJobs`] | BoundedJobs |
//! | `isolate` | [`Variant::MemoryHeldForGood`] | ConnectionProgress, as a deadlock |
//!
//! `reserveforcontrol` has no control. The reserve is a constant inside
//! `Children`, and a child's command reaches the queue only through
//! `Children`'s own visit, which keeps it: nothing outside can put a
//! child's command in a place kept for control. With the real reserve the
//! control command is taken while a child's commands fill every place
//! they may ([`Setup::Queue`]).
//!
//! `isolate`'s statement is inside `Children` too: a full place gets its
//! child one visit and then the child is refused. Its control is the one
//! wait the design keeps: an event the child's own budget cannot pay for
//! goes back to the mux, and what the mux has behind it waits with it. A
//! holder that takes that budget's room for good and a child that never
//! reads hold up the connection's traffic, and ConnectionProgress breaks.

use std::collections::{BTreeMap, VecDeque};
use std::convert::Infallible;
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::Waker;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Charge, ChildId, ChildWork, Children, Chunk, CreditLease, Credited,
    Driver, DriverError, Env, Layer, MessageCommand, MessageEvent, Messages, MuxCommand, MuxEvent,
    MuxOp, Port, ScopeSource, Slots, StreamCommand, StreamEvent, Top,
};
use fictionet::time::Instant;
use fictionet::{Seed, Stream};

use crate::{Model, StateKey};

#[cfg(test)]
mod tests;

/// The places of `Children`'s command queue that its children's commands
/// may fill: its 64, less the 8 it keeps for connection control and
/// credit.
pub const SEND_PLACES: usize = 56;

/// The events a child's place holds, however small.
pub const PLACE: usize = 64;

/// What each child's budget may hold.
const CHILD_BYTES: usize = 1 << 16;

/// What the stack's budget may hold: the router's queues and places.
const STACK_BYTES: usize = 1 << 24;

/// How many runs in a row may use their whole allowance before a run of
/// the stack is taken not to end.
const RUNS: usize = 16;

/// The port above `Children`: the connection's control messages.
type Control = Messages<u8, u8>;

/// The stack: `Children` with a [`Kid`] on each child.
type Router = Children<Kid, Control, Opening>;

/// The port each child speaks: a byte stream whose events the mux labels.
pub struct Wire;

impl Port for Wire {
    type Event = Up;
    type Command = Down;

    /// A completion is urgent, as on a byte stream, unless the mux sends it
    /// unmarked ([`Label::Plain`]).
    fn urgent(up: &Up) -> bool {
        up.label != Label::Plain && <ByteStream as Port>::urgent(&up.event)
    }
}

/// How the mux labels an event for a child.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Label {
    /// As it is.
    True,
    /// Data that says it costs no credit.
    Free,
    /// A completion not marked urgent.
    Plain,
}

/// An event for a child: a byte-stream event and how the mux labelled it.
pub struct Up {
    event: StreamEvent,
    label: Label,
}

impl Credited for Up {
    fn credit(&self) -> u64 {
        match self.label {
            Label::Free => 0,
            Label::True | Label::Plain => self.event.credit(),
        }
    }

    fn receive_bytes(window: u64) -> Option<usize> {
        StreamEvent::<Infallible>::receive_bytes(window)
    }

    fn reserve_receive(&mut self, budget: &Budget, window: &Arc<Charge>) -> bool {
        self.event.reserve_receive(budget, window)
    }

    fn reserve(&mut self, budget: &Budget) -> bool {
        self.event.reserve(budget)
    }

    fn retain_lease(&mut self, lease: CreditLease) -> Option<CreditLease> {
        self.event.retain_lease(lease)
    }

    fn terminal_reset(&self) -> bool {
        self.event.terminal_reset()
    }
}

/// A child's write, and whether it says what credit it costs.
pub struct Down {
    command: StreamCommand,
    honest: bool,
}

impl Credited for Down {
    /// A write that is not honest says it costs nothing.
    fn credit(&self) -> u64 {
        if self.honest {
            self.command.credit()
        } else {
            0
        }
    }

    /// An honest write splits at the credit, as a byte stream's does; one
    /// that is not says the whole of it fits.
    fn admit_credit(self, units: u64) -> Result<(Down, Option<Down>), Down> {
        let honest = self.honest;
        if !honest {
            return Ok((self, None));
        }
        let down = |command| Down { command, honest };
        match self.command.admit_credit(units) {
            Ok((prefix, rest)) => Ok((down(prefix), rest.map(down))),
            Err(command) => Err(down(command)),
        }
    }

    fn reserve(&mut self, budget: &Budget) -> bool {
        self.command.reserve(budget)
    }

    fn splittable(&self) -> bool {
        self.command.splittable()
    }
}

/// What the mux sends a child, as the explorer counts it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// One byte of data, which costs one unit of credit.
    Data,
    /// Data of no bytes, which costs nothing and still takes a place.
    Empty,
    /// A completion of the child's writes.
    Written,
}

/// How a child's layer behaves, fixed when it opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Plan {
    /// It never takes an event.
    stuck: bool,
    /// It keeps the payload it takes until the explorer lets it go, and
    /// takes no data while a write of its waits for its completion.
    retains: bool,
    /// Its writes say what credit they cost.
    honest: bool,
}

/// What the mux opens a child with: its budget and its layer's plan.
pub struct Opening {
    budget: Budget,
    plan: Plan,
}

/// A work result: the child it is meant for, and whether the layer fails
/// on it.
#[derive(Clone, Copy, Debug)]
pub struct Done {
    target: ChildId,
    fails: bool,
}

/// Why a child's layer gave up.
#[derive(Debug)]
pub struct Failure;

/// A child's layer's state and what it did, shared with the explorer.
struct Script {
    plan: Plan,
    /// Writes to hand over, by size.
    wants: VecDeque<u64>,
    /// Bytes of writes handed over.
    handed: u64,
    /// A write of its waits for its completion.
    waiting: bool,
    /// Payload it took and keeps.
    held: Vec<Chunk>,
    /// Bytes of payload it let go of.
    consumed: u64,
    /// Work to hand over.
    work: bool,
    /// What it took since the explorer last read it, in order.
    took: Vec<Kind>,
    /// A result reached it that was meant for another child.
    misdelivered: bool,
    /// Results that reached it.
    results: u8,
    /// `Children` dropped the layer.
    gone: bool,
    /// Its waker, from its first call.
    waker: Option<Waker>,
}

impl Script {
    fn new(plan: Plan, wants: u64) -> Script {
        Script {
            plan,
            wants: std::iter::repeat_n(1, wants as usize).collect(),
            handed: 0,
            waiting: false,
            held: Vec::new(),
            consumed: 0,
            work: false,
            took: Vec::new(),
            misdelivered: false,
            results: 0,
            gone: false,
            waker: None,
        }
    }

    fn offered(&mut self, up: Up) -> Admit<Up> {
        if self.plan.stuck {
            return Admit::Blocked(up);
        }
        let Up { event, label } = up;
        match event {
            StreamEvent::Written(_) => {
                self.waiting = false;
                self.took.push(Kind::Written);
            }
            StreamEvent::Data(chunk) if self.waiting => {
                return Admit::Blocked(Up {
                    event: StreamEvent::Data(chunk),
                    label,
                });
            }
            StreamEvent::Data(chunk) if chunk.is_empty() => self.took.push(Kind::Empty),
            StreamEvent::Data(chunk) => {
                self.took.push(Kind::Data);
                if self.plan.retains {
                    self.held.push(chunk);
                } else {
                    self.consumed += chunk.len() as u64;
                }
            }
            StreamEvent::Ended
            | StreamEvent::Reset
            | StreamEvent::ReceiveReset(_)
            | StreamEvent::SendStopped(_) => {}
        }
        Admit::Taken
    }

    fn next_write(&mut self) -> Option<Down> {
        let bytes = self.wants.pop_front()?;
        self.handed += bytes;
        if self.plan.retains {
            self.waiting = true;
        }
        Some(Down {
            command: StreamCommand::Write(Chunk::unpaid(vec![b'w'; bytes as usize])),
            honest: self.plan.honest,
        })
    }

    /// What of it the key reads.
    fn key(&self) -> ScriptKey {
        ScriptKey {
            wants: self.wants.clone(),
            handed: self.handed,
            waiting: self.waiting,
            held: self.held.len(),
            consumed: self.consumed,
            work: self.work,
            misdelivered: self.misdelivered,
            results: self.results,
            gone: self.gone,
        }
    }
}

/// A [`Script`] as the key reads it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ScriptKey {
    wants: VecDeque<u64>,
    handed: u64,
    waiting: bool,
    held: usize,
    consumed: u64,
    work: bool,
    misdelivered: bool,
    results: u8,
    gone: bool,
}

/// What the children's layers and the explorer share.
#[derive(Default)]
struct Shared {
    scripts: BTreeMap<ChildId, Script>,
}

fn lock(shared: &Mutex<Shared>) -> MutexGuard<'_, Shared> {
    shared
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// A child's layer: it does what its [`Script`] says.
pub struct Kid {
    id: ChildId,
    shared: Arc<Mutex<Shared>>,
}

impl Kid {
    fn with<R>(&self, f: impl FnOnce(&mut Script) -> R) -> R {
        let mut shared = lock(&self.shared);
        f(shared
            .scripts
            .get_mut(&self.id)
            .expect("a child's script is made with its layer"))
    }
}

impl Drop for Kid {
    fn drop(&mut self) {
        self.with(|script| script.gone = true);
    }
}

impl Layer for Kid {
    type Lower = Wire;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = Done;
    type Error = Failure;

    fn on_event(&mut self, _: &mut Env<'_, ()>, up: Up) -> Result<Admit<Up>, Failure> {
        Ok(self.with(|script| script.offered(up)))
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Failure> {
        match command {}
    }

    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Failure> {
        self.with(|script| {
            if script.waker.is_none() {
                script.waker = Some(env.waker());
            }
        });
        Ok(false)
    }

    fn on_done(&mut self, _: &mut Env<'_, ()>, done: Done) -> Result<(), Failure> {
        let id = self.id;
        self.with(|script| {
            script.results += 1;
            script.misdelivered |= done.target != id;
        });
        if done.fails { Err(Failure) } else { Ok(()) }
    }

    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<Down> {
        self.with(Script::next_write)
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Infallible> {
        None
    }

    fn take_work(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<()> {
        self.with(|script| std::mem::take(&mut script.work).then_some(()))
    }
}

/// The explorations, each the situation of one or more configurations of
/// the TLA+ model this replaces, with every move of its environment
/// bounded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Setup {
    /// Two slots each used twice, two children at once, a window of one,
    /// writes of one byte under one unit of the mux's credit, late
    /// results that may fail their child, a control command, and peer
    /// resets (`Children_base`).
    Ids,
    /// The same with room for one child, so a second opening is
    /// prohibited, and a mux that may send past its credit
    /// (`Children_refuse_base`).
    Refuse,
    /// [`Setup::Ids`] with the children's budgets taken and given back
    /// (`Children_budget`).
    Budget,
    /// Two children that never take an event, writing under two units of
    /// credit, and a control command, which must be taken
    /// (`Children_stalled_base`).
    Stalled,
    /// [`Setup::Stalled`] with the children's budgets taken and given back
    /// (`Children_budget_stalled`).
    BudgetStalled,
    /// One child that never takes an event, with writes of one and two
    /// bytes under a peer that keeps two units of credit out, which must
    /// reach the mux (`Children_commands_base`).
    Commands,
    /// The same under one unit of credit, so a write of two bytes goes in
    /// two (`Children_large_command`).
    LargeCommand,
    /// One child, opened twice, that keeps its payload until it lets it
    /// go and waits for its writes' completions, with work run by a
    /// runtime that runs one job at a time (`Children_readiness`).
    Readiness,
    /// One child that never takes an event, sent more events than its
    /// place holds, with work running (`Children_refuse_full`).
    RefuseFull,
    /// Two children, the first of which never takes an event, each sent
    /// more events than its place holds, and connection traffic, which
    /// must be read (`Children_isolation`).
    Isolation,
    /// One child with a write for each place of the queue and one more,
    /// credit for all of them, a mux that reads the queue only now and
    /// then, and a control command, which must be taken.
    Queue,
}

impl Setup {
    /// Every exploration that must hold.
    pub const ALL: [Setup; 11] = [
        Setup::Ids,
        Setup::Refuse,
        Setup::Budget,
        Setup::Stalled,
        Setup::BudgetStalled,
        Setup::Commands,
        Setup::LargeCommand,
        Setup::Readiness,
        Setup::RefuseFull,
        Setup::Isolation,
        Setup::Queue,
    ];

    fn config(self) -> Config {
        let ids = Config {
            slots: 2,
            limit: 2,
            window: 1,
            max_credit: 1,
            costs: &[1],
            bulk: 0,
            stuck: Stuck::None,
            retains: false,
            honest: true,
            reading: false,
            lags: false,
            never_held: false,
            relieves: true,
            jobs: 1,
            live: &[],
            left: Left {
                opens: 3,
                data: 1,
                credits: 1,
                closes: 2,
                wants: 1,
                results: 1,
                controls: 1,
                ..Left::default()
            },
        };
        let stalled = Config {
            max_credit: 2,
            stuck: Stuck::All,
            live: &[Property::ControlProgress],
            left: Left {
                opens: 2,
                data: 2,
                credits: 3,
                closes: 1,
                wants: 2,
                controls: 1,
                ..Left::default()
            },
            ..ids
        };
        let commands = Config {
            slots: 1,
            limit: 1,
            max_credit: 2,
            costs: &[1, 2],
            stuck: Stuck::All,
            reading: true,
            live: &[Property::CommandsGo],
            left: Left {
                opens: 2,
                closes: 1,
                wants: 2,
                ..Left::default()
            },
            ..ids
        };
        match self {
            Setup::Ids => ids,
            Setup::Refuse => Config {
                limit: 1,
                honest: false,
                left: Left {
                    opens: 3,
                    data: 2,
                    credits: 1,
                    closes: 1,
                    wants: 1,
                    results: 1,
                    ..Left::default()
                },
                ..ids
            },
            Setup::Budget => Config {
                left: Left {
                    opens: 3,
                    data: 1,
                    credits: 1,
                    closes: 1,
                    wants: 1,
                    pressure: 1,
                    ..Left::default()
                },
                ..ids
            },
            Setup::Stalled => stalled,
            Setup::BudgetStalled => Config {
                left: Left {
                    opens: 2,
                    data: 1,
                    credits: 2,
                    wants: 1,
                    controls: 1,
                    pressure: 1,
                    ..Left::default()
                },
                ..stalled
            },
            Setup::Commands => commands,
            Setup::LargeCommand => Config {
                max_credit: 1,
                ..commands
            },
            Setup::Readiness => Config {
                stuck: Stuck::None,
                retains: true,
                live: &[
                    Property::CommandsGo,
                    Property::CompletionProgress,
                    Property::CancelledWorkLeaves,
                    Property::CreditReturns,
                ],
                left: Left {
                    opens: 2,
                    data: 1,
                    empties: 1,
                    closes: 1,
                    wants: 1,
                    work: 2,
                    ..Left::default()
                },
                ..commands
            },
            Setup::RefuseFull => Config {
                never_held: true,
                reading: false,
                live: &[Property::CancelledWorkLeaves],
                left: Left {
                    opens: 2,
                    floods: 1,
                    closes: 1,
                    work: 1,
                    ..Left::default()
                },
                ..commands
            },
            Setup::Isolation => Config {
                stuck: Stuck::First,
                never_held: true,
                relieves: false,
                live: &[Property::ConnectionProgress],
                left: Left {
                    opens: 2,
                    data: 2,
                    floods: 2,
                    traffic: 1,
                    ..Left::default()
                },
                ..ids
            },
            Setup::Queue => Config {
                slots: 1,
                limit: 1,
                bulk: SEND_PLACES as u64 + 1,
                lags: true,
                live: &[Property::ControlProgress, Property::CommandsGo],
                left: Left {
                    opens: 1,
                    credits: 1,
                    controls: 1,
                    ..Left::default()
                },
                ..ids
            },
        }
    }
}

/// Which children never take an event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stuck {
    None,
    /// The child in the first place.
    First,
    All,
}

/// A setup: the sizes, as the configurations' constants were, and the
/// moves the environment may still make.
#[derive(Clone, Copy, Debug)]
struct Config {
    /// The mux's slots.
    slots: usize,
    /// `Children::new`'s limit.
    limit: usize,
    /// `Children::new`'s window.
    window: u64,
    /// The most command credit the mux has out for a child.
    max_credit: u64,
    /// The sizes of the writes a child may be given.
    costs: &'static [u64],
    /// With more than nothing: each child starts with this many writes of
    /// one byte, and the mux grants this much credit at once.
    bulk: u64,
    stuck: Stuck,
    retains: bool,
    /// The mux sends events only within credit.
    honest: bool,
    /// The peer keeps the mux's credit for each child topped up, as one
    /// that keeps reading does.
    reading: bool,
    /// The mux reads `Children`'s queue only when the explorer says, all
    /// of it at once.
    lags: bool,
    /// MuxNeverHeld is in force.
    never_held: bool,
    /// The holder that takes a child's budget gives it back.
    relieves: bool,
    /// The jobs the runtime runs at once.
    jobs: usize,
    /// The liveness properties in force.
    live: &'static [Property],
    left: Left,
}

/// The moves the environment may still make.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Left {
    opens: u8,
    data: u8,
    empties: u8,
    floods: u8,
    credits: u8,
    closes: u8,
    wants: u8,
    results: u8,
    controls: u8,
    traffic: u8,
    work: u8,
    pressure: u8,
}

/// The setup as it holds, or with one wrong part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    /// Everything as described: every property must hold.
    Holds,
    /// A mux that finds a child by its slot alone, ignoring the generation
    /// of the id: a close for a child already gone reaches the one that
    /// has its slot now. NoStaleDelivery.
    GenerationBlindMux,
    /// A runner that hands a late result to whichever child has the slot
    /// of the child it is for. NoStaleDelivery.
    SlotKeyedResults,
    /// Writes that say they cost no credit, so `Children` sends them with
    /// none. CommandCredit.
    FreeWrites,
    /// A mux that sends past its credit, with data that says it costs
    /// nothing. EventCredit.
    FreeData,
    /// A runner that does not run the stack after the mux grants a child
    /// credit. CommandsGo, as a deadlock.
    DeafToCredit,
    /// A runner that does not run the stack after the mux reads its
    /// queue, so a child that waits for room there is never visited.
    /// CommandsGo, as a deadlock.
    DeafToRoom,
    /// A runner that does not run the stack when payload a child let go of
    /// wakes it. CreditReturns, as a deadlock.
    DeafToReleases,
    /// A mux that sends completions unmarked, so they wait behind data the
    /// child refuses until they come. CompletionProgress, as a deadlock.
    UnmarkedCompletions,
    /// A runtime that polls work without asking whether it was
    /// cancelled. NoCancelledPoll.
    PollsCancelled,
    /// A runtime that counts only the jobs not cancelled against its
    /// limit, though cancelled ones run until it polls them. BoundedJobs.
    ForgetsCancelledJobs,
    /// A holder that takes the room left in a child's budget and never
    /// gives it back, beside a child that never reads: the child's next
    /// event goes back to the mux, and the connection's traffic waits
    /// behind it. ConnectionProgress, as a deadlock.
    MemoryHeldForGood,
}

/// The explorations of `Children` over a mux.
#[derive(Clone, Copy, Debug)]
pub struct ChildrenOverMux {
    /// The situation.
    pub setup: Setup,
    /// As it holds, or a control.
    pub variant: Variant,
}

impl ChildrenOverMux {
    /// `setup` as it holds.
    pub fn holds(setup: Setup) -> ChildrenOverMux {
        ChildrenOverMux {
            setup,
            variant: Variant::Holds,
        }
    }

    /// The control `variant`, in the setup its configuration had.
    pub fn control(variant: Variant) -> ChildrenOverMux {
        let setup = match variant {
            Variant::Holds
            | Variant::GenerationBlindMux
            | Variant::SlotKeyedResults
            | Variant::FreeWrites => Setup::Ids,
            Variant::FreeData => Setup::Refuse,
            Variant::DeafToCredit => Setup::Commands,
            Variant::DeafToRoom => Setup::Queue,
            Variant::DeafToReleases
            | Variant::UnmarkedCompletions
            | Variant::PollsCancelled
            | Variant::ForgetsCancelledJobs => Setup::Readiness,
            Variant::MemoryHeldForGood => Setup::Isolation,
        };
        ChildrenOverMux { setup, variant }
    }

    fn config(&self) -> Config {
        let mut config = self.setup.config();
        if self.variant == Variant::MemoryHeldForGood {
            config.left.pressure = 1;
            config.never_held = false;
        }
        config
    }

    /// The liveness properties in force that `state` has not met.
    pub fn unmet(&self, state: &Connection) -> Vec<Property> {
        let config = self.config();
        config
            .live
            .iter()
            .copied()
            .filter(|&property| !state.meets(property, &config))
            .collect()
    }
}

/// What a property is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Property {
    /// See the module.
    NoStaleDelivery,
    /// See the module.
    EventCredit,
    /// See the module.
    MuxEventCredit,
    /// See the module.
    CommandCredit,
    /// See the module.
    SendsLeaveReserve,
    /// See the module.
    BoundedItems,
    /// See the module.
    MuxNeverHeld,
    /// See the module.
    BoundedJobs,
    /// See the module.
    NoCancelledPoll,
    /// See the module.
    InOrder,
    /// See the module.
    RunEnds,
    /// See the module.
    ControlProgress,
    /// See the module.
    ConnectionProgress,
    /// See the module.
    CommandsGo,
    /// See the module.
    CompletionProgress,
    /// See the module.
    CancelledWorkLeaves,
    /// See the module.
    CreditReturns,
}

/// Why a state is wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Broken {
    /// The mux applied a command for `id` to the child `reached`.
    StaleCommand {
        /// The child the command was for.
        id: ChildId,
        /// The child it reached.
        reached: ChildId,
    },
    /// A result meant for another child reached `child`.
    StaleResult {
        /// The child it reached.
        child: ChildId,
    },
    /// `Children` took more of a child's events than it granted credit
    /// for, or granted more than its window and what it let go of.
    EventCredit {
        /// The child.
        id: ChildId,
        /// Credit of the events `Children` took.
        accepted: u64,
        /// Credit `Children` granted.
        granted: u64,
        /// Credit the child's layer let go of.
        consumed: u64,
    },
    /// The mux's credit for a child, with grants on their way and an event
    /// handed back, is not what `Children` granted less what it took.
    MuxEventCredit {
        /// The child.
        id: ChildId,
        /// The mux's side.
        mux: u64,
        /// `Children`'s side.
        children: u64,
    },
    /// A child sent more than the mux granted.
    CommandCredit {
        /// The child.
        id: ChildId,
        /// Bytes it sent.
        sent: u64,
        /// Credit the mux granted.
        credit: u64,
    },
    /// The mux read more of the children's commands at once than
    /// [`SEND_PLACES`].
    SendsLeaveReserve {
        /// How many.
        sends: usize,
    },
    /// A child's place held more than [`PLACE`] events.
    BoundedItems {
        /// The child.
        id: ChildId,
        /// How many.
        held: usize,
    },
    /// `Children` handed a child's event back to the mux.
    MuxHeld,
    /// The runtime runs more jobs than its limit.
    BoundedJobs {
        /// How many.
        running: usize,
    },
    /// The runtime polled work of a child that has closed.
    CancelledPoll {
        /// The child.
        id: ChildId,
    },
    /// A child's layer took an event out of the order the mux sent it in.
    OutOfOrder {
        /// The child.
        id: ChildId,
        /// What was first in its place, by the mux's order.
        expected: Option<Kind>,
        /// What it took.
        took: Kind,
    },
    /// A run of the stack kept moving through every run allowed.
    RunEnds,
}

impl Broken {
    /// The property it breaks.
    pub fn property(&self) -> Property {
        match self {
            Broken::StaleCommand { .. } | Broken::StaleResult { .. } => Property::NoStaleDelivery,
            Broken::EventCredit { .. } => Property::EventCredit,
            Broken::MuxEventCredit { .. } => Property::MuxEventCredit,
            Broken::CommandCredit { .. } => Property::CommandCredit,
            Broken::SendsLeaveReserve { .. } => Property::SendsLeaveReserve,
            Broken::BoundedItems { .. } => Property::BoundedItems,
            Broken::MuxHeld => Property::MuxNeverHeld,
            Broken::BoundedJobs { .. } => Property::BoundedJobs,
            Broken::CancelledPoll { .. } => Property::NoCancelledPoll,
            Broken::OutOfOrder { .. } => Property::InOrder,
            Broken::RunEnds => Property::RunEnds,
        }
    }
}

/// One thing the environment may do. After each, the runner runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// The mux opens a child in a free slot.
    Open,
    /// The mux sends a child an event.
    Send(ChildId, Kind),
    /// The mux sends a child more events of no bytes than its place
    /// holds, one after another, whatever its place holds, until one is
    /// handed back.
    Flood(ChildId),
    /// The mux grants a child credit for its commands.
    Credit(ChildId),
    /// The peer resets a child: the mux removes it and says it closed.
    Reset(ChildId),
    /// The mux applies the next command it read from `Children`.
    Take,
    /// The mux reads every command `Children` has for it, and applies
    /// them.
    TakeAll,
    /// A child's layer is given a write of this many bytes.
    Want(ChildId, u64),
    /// A work result arrives for a child, which its layer may fail on.
    Result {
        /// The child it is for.
        target: ChildId,
        /// Whether the layer fails on it.
        fails: bool,
    },
    /// The layer above has a control command for the mux.
    Control,
    /// The peer sends the mux connection traffic.
    Traffic,
    /// A child's layer lets go of payload it kept.
    Release(ChildId),
    /// A child's layer has work to hand over.
    Work(ChildId),
    /// A running job finishes, and its result goes back.
    Finish(ChildId),
    /// The runtime polls the job of a child that has closed.
    Poll(ChildId),
    /// Another holder takes all the room left in a child's budget.
    Press(ChildId),
    /// It gives it back.
    Relieve(ChildId),
}

/// A command `Children` issued, as the mux reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    /// Bytes of a child's write.
    Send {
        /// The child.
        id: ChildId,
        /// How many.
        bytes: u64,
    },
    /// Credit for a child's events.
    Grant {
        /// The child.
        id: ChildId,
        /// How many units.
        units: u64,
    },
    /// Close a child.
    Close {
        /// The child.
        id: ChildId,
    },
    /// A connection control command.
    Control,
}

/// What the mux sent `Children`, as the explorer counts it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Sent {
    Opened(ChildId),
    Child(ChildId, Kind, Label),
    Credit(ChildId, u64),
    Closed,
    Control,
}

/// The mux's side of one child.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Line {
    /// Credit `Children` granted for its events, not yet used.
    events: u64,
    /// Credit the mux granted for its commands, not yet used.
    commands: u64,
    /// Bytes of its writes not yet completed.
    unwritten: u64,
}

/// An event `Children` handed back, and what it was.
struct Held {
    event: MuxEvent<Wire, Control, Opening>,
    sent: Sent,
}

/// The mux.
struct MuxSide {
    slots: Slots<Line>,
    /// The child in each place, kept by the explorer: the slot a mux that
    /// ignores generations, or a runner that keys results by slot, finds.
    places: Vec<Option<ChildId>>,
    /// Every id handed out, with its place.
    handed: Vec<(ChildId, usize)>,
    /// Every child removed, in order: with `handed`, it pins which slot
    /// and generation the next child gets.
    removed: Vec<ChildId>,
    /// Commands read from `Children` and not yet applied.
    inbound: VecDeque<Op>,
    held: Option<Held>,
    /// Connection traffic from the peer, not yet read.
    traffic: bool,
    /// `Children` may have commands the mux has not read.
    unread: bool,
    /// `Children` found the mux sent past its credit: the connection is
    /// over.
    overrun: bool,
}

/// The explorer's account of one child, from what the mux sent and what
/// `Children` answered and issued.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Book {
    /// `Children` holds it.
    open: bool,
    /// Credit of the events `Children` took for it, as the events are.
    accepted: u64,
    /// Credit `Children` granted for its events.
    granted: u64,
    /// Credit the mux granted for its commands that `Children` took.
    commands: u64,
    /// Bytes of its writes `Children` issued.
    sent: u64,
    /// Its place, in the order the mux sent.
    inbox: VecDeque<Kind>,
    /// A completion waits in its urgent place.
    urgent: bool,
}

/// What the runner does after a move of the environment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Turn {
    /// It runs the stack.
    Run,
    /// It does not, though the move may have readied a child: a wrong
    /// runner.
    Skip,
    /// Nothing woke the stack, so there is nothing to run.
    Idle,
}

/// A piece of work in the runtime.
struct Job {
    id: ChildId,
    work: ChildWork<()>,
    running: bool,
}

/// The stack, the mux, the children's layers, the layer above and the
/// runtime, between two of the explorer's choices.
pub struct Connection {
    world: fictionet::stdlib::layer::LayerWorld,
    driver: Driver<Router>,
    shared: Arc<Mutex<Shared>>,
    mux: MuxSide,
    books: BTreeMap<ChildId, Book>,
    budgets: BTreeMap<ChildId, Budget>,
    pressed: BTreeMap<ChildId, Charge>,
    jobs: Vec<Job>,
    /// A control command waits to be taken.
    control: bool,
    left: Left,
    broken: Option<Broken>,
    /// The last move ended with a run of the stack after everything that
    /// could get a child visited.
    ran: bool,
    /// The record at the last state whose record pins it, and the choices
    /// since.
    anchor: Option<Record>,
    since: Vec<Choice>,
}

/// What can be read of a connection.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Record {
    children: Vec<ChildId>,
    lines: Vec<(ChildId, Line)>,
    places: Vec<Option<ChildId>>,
    handed: Vec<(ChildId, usize)>,
    removed: Vec<ChildId>,
    inbound: VecDeque<Op>,
    held: Option<Sent>,
    traffic: bool,
    unread: bool,
    overrun: bool,
    books: Vec<(ChildId, Book)>,
    scripts: Vec<(ChildId, ScriptKey)>,
    used: Vec<(ChildId, usize, bool)>,
    stack_used: usize,
    jobs: Vec<(ChildId, bool, bool)>,
    control: bool,
    left: Left,
    broken: Option<Broken>,
}

/// A state's key: its record where that pins it, or the record at the last
/// state where it did and the choices since.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    world: fictionet::stdlib::layer::LayerWorld,
    anchor: Option<Record>,
    since: Vec<Choice>,
}

impl StateKey for Connection {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        Key {
            world: fictionet_buf::Fork::fork(&self.world),
            anchor: self.anchor.clone(),
            since: self.since.clone(),
        }
    }

    /// No child has a timer, so the clock never moves.
    fn clock(&self) -> Instant {
        self.driver.now()
    }
}

impl Connection {
    fn record(&self) -> Record {
        let shared = lock(&self.shared);
        Record {
            children: self.driver.layer().ids().collect(),
            lines: self
                .mux
                .slots
                .ids()
                .filter_map(|id| Some((id, *self.mux.slots.get(id)?)))
                .collect(),
            places: self.mux.places.clone(),
            handed: self.mux.handed.clone(),
            removed: self.mux.removed.clone(),
            inbound: self.mux.inbound.clone(),
            held: self.mux.held.as_ref().map(|held| held.sent),
            traffic: self.mux.traffic,
            unread: self.mux.unread,
            overrun: self.mux.overrun,
            books: self
                .books
                .iter()
                .filter(|(_, book)| book.open)
                .map(|(id, book)| (*id, book.clone()))
                .collect(),
            scripts: shared
                .scripts
                .iter()
                .filter(|(_, script)| !script.gone)
                .map(|(id, script)| (*id, script.key()))
                .collect(),
            used: self
                .budgets
                .iter()
                .filter(|(id, _)| self.books.get(id).is_some_and(|book| book.open))
                .map(|(id, b)| (*id, b.used(), self.pressed.contains_key(id)))
                .collect(),
            stack_used: self.driver.budget().used(),
            jobs: self
                .jobs
                .iter()
                .map(|job| (job.id, job.running, job.work.cancelled()))
                .collect(),
            control: self.control,
            left: self.left,
            broken: self.broken,
        }
    }

    /// Whether the record pins the state: the last move ended with a full
    /// run, nothing woke the stack since, no open child's budget is
    /// pressed, and the mux read `Children`'s queue. A child's budget
    /// refuses only under pressure, and a refused child waits on its own
    /// budget, which the record does not show.
    fn pinned(&self, config: &Config) -> bool {
        self.ran
            && !config.lags
            && !self.driver.exhausted()
            && !self.driver.woken()
            && !self.pressed.keys().any(|id| self.is_open(*id))
    }

    fn broke(&mut self, broken: Broken) {
        self.broken.get_or_insert(broken);
    }

    fn script<R>(&self, id: ChildId, f: impl FnOnce(&mut Script) -> R) -> Option<R> {
        lock(&self.shared).scripts.get_mut(&id).map(f)
    }

    fn is_open(&self, id: ChildId) -> bool {
        self.driver.layer().child(id).is_some()
    }

    /// Reads what the children's layers took, in order, and which children
    /// `Children` let go of, and takes the control events it has for the
    /// layer above.
    fn collect(&mut self) {
        let took: Vec<(ChildId, Vec<Kind>)> = lock(&self.shared)
            .scripts
            .iter_mut()
            .filter(|(_, script)| !script.took.is_empty())
            .map(|(id, script)| (*id, std::mem::take(&mut script.took)))
            .collect();
        for (id, kinds) in took {
            for kind in kinds {
                self.took(id, kind);
            }
        }
        let open: Vec<ChildId> = self
            .books
            .iter()
            .filter(|(_, book)| book.open)
            .map(|(id, _)| *id)
            .collect();
        for id in open {
            if !self.is_open(id) {
                let book = self.books.get_mut(&id).expect("listed");
                book.open = false;
                book.inbox.clear();
                book.urgent = false;
            }
        }
        while self
            .world
            .enter(self.driver.now(), |room| {
                self.driver
                    .with_layer(room, |layer, env| layer.take_event(env))
            })
            .is_some()
        {}
    }

    /// Child `id`'s layer took an event of `kind`.
    fn took(&mut self, id: ChildId, kind: Kind) {
        let book = self
            .books
            .get_mut(&id)
            .expect("a child's book is made when it opens");
        if kind == Kind::Written && book.urgent {
            book.urgent = false;
            return;
        }
        let expected = book.inbox.pop_front();
        if expected != Some(kind) {
            self.broke(Broken::OutOfOrder {
                id,
                expected,
                took: kind,
            });
        }
    }

    /// Offers `event` to the stack, as the mux sends it.
    fn deliver(&mut self, event: MuxEvent<Wire, Control, Opening>, sent: Sent) {
        let answer = self
            .world
            .enter(self.driver.now(), |room| self.driver.deliver(room, event));
        self.mux.unread = true;
        self.collect();
        match answer {
            Err(_) => self.mux.overrun = true,
            Ok(Admit::Taken | Admit::Closed(_)) => self.accepted(sent),
            Ok(Admit::Blocked(event) | Admit::Partial(event)) => {
                self.mux.held = Some(Held { event, sent });
            }
        }
    }

    /// `Children` took what the mux sent.
    fn accepted(&mut self, sent: Sent) {
        match sent {
            Sent::Opened(id) => {
                let open = self.is_open(id);
                self.books.entry(id).or_default().open = open;
            }
            Sent::Child(id, kind, label) => {
                let urgent = Wire::urgent(&up(kind, label, 0));
                let Some(book) = self.books.get_mut(&id).filter(|book| book.open) else {
                    return;
                };
                if kind == Kind::Data {
                    book.accepted += 1;
                }
                if urgent {
                    book.urgent = true;
                } else {
                    book.inbox.push_back(kind);
                    let held = book.inbox.len();
                    if held > PLACE {
                        self.broke(Broken::BoundedItems { id, held });
                    }
                }
            }
            Sent::Credit(id, units) => {
                if let Some(book) = self.books.get_mut(&id).filter(|book| book.open) {
                    book.commands += units;
                }
            }
            Sent::Closed => {}
            Sent::Control => self.mux.traffic = false,
        }
    }

    /// Runs the stack until a run ends with nothing moving.
    fn run(&mut self) {
        for _ in 0..RUNS {
            match self
                .world
                .enter(self.driver.now(), |room| self.driver.run(room))
            {
                Ok(moved) => self.mux.unread |= moved,
                Err(DriverError::Layer(_)) => {
                    self.mux.overrun = true;
                    return;
                }
                Err(DriverError::Timer { layer, refused }) => {
                    panic!("no child has a timer, yet {layer} armed {refused}")
                }
                Err(DriverError::Unmoved { layer }) => {
                    panic!("{layer} reported a change with nothing moved")
                }
            }
            if !self.driver.exhausted() {
                self.collect();
                return;
            }
        }
        self.collect();
        self.broke(Broken::RunEnds);
    }

    /// Reads `Children`'s commands, as the mux takes them off its queue.
    fn read(&mut self) -> Vec<Op> {
        let mut batch = Vec::new();
        while let Some(command) = self
            .world
            .enter(self.driver.now(), |room| self.driver.take_command(room))
        {
            batch.push(op(command));
        }
        let sends = batch
            .iter()
            .filter(|op| matches!(op, Op::Send { .. }))
            .count();
        if sends > SEND_PLACES {
            self.broke(Broken::SendsLeaveReserve { sends });
        }
        for op in &batch {
            match *op {
                Op::Send { id, bytes } => {
                    let book = self
                        .books
                        .get_mut(&id)
                        .expect("a child's book is made when it opens");
                    book.sent += bytes;
                    if book.sent > book.commands {
                        let (sent, credit) = (book.sent, book.commands);
                        self.broke(Broken::CommandCredit { id, sent, credit });
                    }
                }
                Op::Grant { id, units } => {
                    self.books
                        .get_mut(&id)
                        .expect("a child's book is made when it opens")
                        .granted += units;
                }
                Op::Close { .. } | Op::Control => {}
            }
        }
        self.mux.unread = false;
        batch
    }

    /// The child the mux finds for `id`, and its line: by the whole id, or
    /// by its slot alone.
    fn line(&mut self, id: ChildId, blind: bool) -> Option<(ChildId, &mut Line)> {
        let found = if blind {
            let place = self.mux.handed.iter().find(|(h, _)| *h == id)?.1;
            self.mux.places[place]?
        } else {
            id
        };
        Some((found, self.mux.slots.get_mut(found)?))
    }

    /// The mux applies `op`.
    fn apply_op(&mut self, op: Op, blind: bool) {
        let id = match op {
            Op::Send { id, .. } | Op::Grant { id, .. } | Op::Close { id } => id,
            Op::Control => return,
        };
        let Some((reached, line)) = self.line(id, blind) else {
            return;
        };
        let overspent = match op {
            Op::Send { bytes, .. } => {
                let over = (bytes > line.commands).then_some((bytes, line.commands));
                line.commands = line.commands.saturating_sub(bytes);
                line.unwritten += bytes;
                over
            }
            Op::Grant { units, .. } => {
                line.events += units;
                None
            }
            Op::Close { .. } | Op::Control => None,
        };
        if matches!(op, Op::Close { .. }) {
            self.remove(reached);
        }
        if reached != id {
            self.broke(Broken::StaleCommand { id, reached });
        }
        if let Some((sent, credit)) = overspent {
            self.broke(Broken::CommandCredit { id, sent, credit });
        }
    }

    /// The mux removes child `id`.
    fn remove(&mut self, id: ChildId) {
        if self.mux.slots.remove(id).is_some() {
            for place in self.mux.places.iter_mut() {
                if *place == Some(id) {
                    *place = None;
                }
            }
            self.mux.removed.push(id);
        }
    }

    /// The layer above offers its control command.
    fn offer_control(&mut self) {
        if !self.control {
            return;
        }
        match self.world.enter(self.driver.now(), |room| {
            self.driver.command(room, MessageCommand::Send(0))
        }) {
            Ok(Admit::Taken) => {
                self.control = false;
                self.mux.unread = true;
            }
            Ok(_) => {}
            Err(_) => self.mux.overrun = true,
        }
    }

    /// The runtime takes the children's work. Returns whether it took any.
    fn take_work(&mut self) -> bool {
        let mut took = false;
        while let Some(work) = self
            .world
            .enter(self.driver.now(), |room| self.driver.take_work(room))
        {
            self.jobs.push(Job {
                id: work.id(),
                work,
                running: false,
            });
            took = true;
        }
        took
    }

    /// The runtime starts the jobs it has room for, polling each.
    fn launch(&mut self, config: &Config, variant: Variant) {
        let mut at = 0;
        while at < self.jobs.len() {
            let busy = self
                .jobs
                .iter()
                .filter(|job| {
                    job.running
                        && !(variant == Variant::ForgetsCancelledJobs && job.work.cancelled())
                })
                .count();
            if self.jobs[at].running || busy >= config.jobs {
                at += 1;
                continue;
            }
            // A job is polled when it starts.
            if self.poll(at, variant) {
                self.jobs[at].running = true;
                at += 1;
            }
        }
        let running = self.jobs.iter().filter(|job| job.running).count();
        if running > config.jobs {
            self.broke(Broken::BoundedJobs { running });
        }
    }

    /// The runtime polls job `at`. A runtime that asks first lets a
    /// cancelled job go without polling it. Returns whether the job stays;
    /// a job of a child that has closed goes.
    fn poll(&mut self, at: usize, variant: Variant) -> bool {
        let job = &self.jobs[at];
        let (id, cancelled) = (job.id, job.work.cancelled());
        let open = self.is_open(id);
        if (variant == Variant::PollsCancelled || !cancelled) && !open {
            self.broke(Broken::CancelledPoll { id });
        }
        if open && !cancelled {
            return true;
        }
        self.jobs.remove(at);
        false
    }

    /// What the runner does after `choice`.
    fn turn_after(&self, choice: Choice, variant: Variant) -> Turn {
        match choice {
            Choice::Credit(_) if variant == Variant::DeafToCredit => Turn::Skip,
            Choice::TakeAll if variant == Variant::DeafToRoom => Turn::Skip,
            Choice::Release(_) if variant == Variant::DeafToReleases => Turn::Skip,
            // What only wakes the stack has it run when it did.
            Choice::Release(_)
            | Choice::Want(..)
            | Choice::Work(_)
            | Choice::Relieve(_)
            | Choice::Press(_)
            | Choice::Poll(_)
                if !self.driver.woken() =>
            {
                Turn::Idle
            }
            _ => Turn::Run,
        }
    }

    /// The runner's turn: it runs the stack, offers an event handed back
    /// again, offers the control command, reads the peer's traffic and
    /// `Children`'s queue, takes the work, and does it again while
    /// something it did may have readied a child.
    fn settle(&mut self, turn: Turn, config: &Config, variant: Variant) {
        let runs = turn == Turn::Run;
        match turn {
            Turn::Run => self.ran = true,
            Turn::Skip => self.ran = false,
            Turn::Idle => {}
        }
        loop {
            if runs {
                self.run();
            }
            let mut again = false;
            if runs && let Some(held) = self.mux.held.take() {
                self.deliver(held.event, held.sent);
                again |= self.mux.held.is_none();
            }
            self.offer_control();
            if self.mux.traffic && self.mux.held.is_none() && !self.mux.overrun {
                self.deliver(MuxEvent::Control(MessageEvent::Message(0)), Sent::Control);
            }
            if !config.lags {
                let batch = self.read();
                self.mux.inbound.extend(batch);
            }
            let took = self.take_work();
            again |= took;
            if took && !runs {
                // Taking work readied its child, and nothing runs it.
                self.ran = false;
            }
            self.launch(config, variant);
            if !again || !runs || self.mux.overrun {
                break;
            }
        }
        if config.never_held && self.mux.held.is_some() {
            self.broke(Broken::MuxHeld);
        }
    }

    /// Whether `property`, a liveness property, is met here.
    fn meets(&self, property: Property, config: &Config) -> bool {
        if self.mux.overrun {
            return true;
        }
        let shared = lock(&self.shared);
        let open = || {
            self.books
                .iter()
                .filter(|(_, book)| book.open)
                .map(|(id, book)| (id, book, shared.scripts.get(id)))
        };
        match property {
            Property::ControlProgress => !self.control,
            Property::ConnectionProgress => !self.mux.traffic,
            Property::CommandsGo => open().all(|(_, book, script)| {
                script.is_none_or(|s| s.wants.is_empty() && s.handed == book.sent)
            }),
            Property::CompletionProgress => {
                open().all(|(_, book, _)| !book.urgent && !book.inbox.contains(&Kind::Written))
            }
            Property::CancelledWorkLeaves => self.jobs.iter().all(|job| self.is_open(job.id)),
            Property::CreditReturns => open().all(|(_, book, script)| {
                script.is_none_or(|s| book.granted == config.window + s.consumed)
            }),
            _ => true,
        }
    }
}

/// An event of `kind` for a child, labelled.
fn up(kind: Kind, label: Label, written: u64) -> Up {
    let event = match kind {
        Kind::Data => StreamEvent::Data(Chunk::unpaid(vec![b'd'])),
        Kind::Empty => StreamEvent::Data(Chunk::unpaid(Vec::new())),
        Kind::Written => StreamEvent::Written(written),
    };
    Up { event, label }
}

/// A command `Children` issued, as the mux reads it.
fn op(command: MuxCommand<Wire, Control>) -> Op {
    match command.into_op() {
        MuxOp::Child(id, down) => Op::Send {
            id,
            bytes: down.command.credit(),
        },
        MuxOp::Credit(id, units) | MuxOp::Window(id, units, _) => Op::Grant { id, units },
        MuxOp::Close(id, _) => Op::Close { id },
        MuxOp::Control(_) => Op::Control,
    }
}

impl Model for ChildrenOverMux {
    type State = Connection;
    type Choice = Choice;
    type Violation = Broken;

    fn start(&self) -> Connection {
        let config = self.config();
        let shared = Arc::new(Mutex::new(Shared::default()));
        let bulk = config.bulk;
        let make = {
            let shared = shared.clone();
            move |id: ChildId, opening: Opening, _: &Budget| {
                lock(&shared)
                    .scripts
                    .insert(id, Script::new(opening.plan, bulk));
                Some(Kid {
                    id,
                    shared: shared.clone(),
                })
            }
        };
        let router: Router = Children::new(config.limit, config.window, make)
            .budgets(|_, opening: &Opening, _| opening.budget.clone());
        let mut driver = Driver::new(
            router,
            Stream::new(Seed::from_u64(0)),
            Budget::new(STACK_BYTES),
            Instant::ZERO,
        );
        driver.keep_observations(0);
        let scopes = ScopeSource::default();
        let mut connection = Connection {
            world: fictionet::stdlib::layer::LayerWorld::new(1 << 24),
            driver,
            shared,
            mux: MuxSide {
                slots: Slots::new(&scopes, config.slots),
                places: vec![None; config.slots],
                handed: Vec::new(),
                removed: Vec::new(),
                inbound: VecDeque::new(),
                held: None,
                traffic: false,
                unread: false,
                overrun: false,
            },
            books: BTreeMap::new(),
            budgets: BTreeMap::new(),
            pressed: BTreeMap::new(),
            jobs: Vec::new(),
            control: false,
            left: config.left,
            broken: None,
            ran: true,
            anchor: None,
            since: Vec::new(),
        };
        connection.anchor = Some(connection.record());
        connection
    }

    fn choices(&self, c: &Connection, out: &mut Vec<Choice>) {
        let config = self.config();
        if c.mux.overrun || c.broken.is_some() {
            return;
        }
        let left = c.left;
        let free = c.mux.places.iter().any(Option::is_none);
        if c.mux.held.is_none() {
            if left.opens > 0 && free {
                out.push(Choice::Open);
            }
            for id in c.mux.slots.ids() {
                let line = c.mux.slots.get(id).expect("listed");
                let honest = config.honest && self.variant != Variant::FreeData;
                if left.data > 0 && (line.events >= 1 || !honest) {
                    out.push(Choice::Send(id, Kind::Data));
                }
                if left.empties > 0 {
                    out.push(Choice::Send(id, Kind::Empty));
                }
                if config.retains && line.unwritten > 0 {
                    out.push(Choice::Send(id, Kind::Written));
                }
                if left.floods > 0 {
                    out.push(Choice::Flood(id));
                }
                if line.commands < config.max_credit.max(config.bulk)
                    && (config.reading || left.credits > 0)
                {
                    out.push(Choice::Credit(id));
                }
                if left.closes > 0 {
                    out.push(Choice::Reset(id));
                }
            }
        }
        // The peer sends traffic whether or not the mux reads it.
        if left.traffic > 0 && !c.mux.traffic {
            out.push(Choice::Traffic);
        }
        if !c.mux.inbound.is_empty() {
            out.push(Choice::Take);
        }
        if config.lags && c.mux.unread {
            out.push(Choice::TakeAll);
        }
        let shared = lock(&c.shared);
        for (id, book) in &c.books {
            let Some(script) = shared.scripts.get(id).filter(|_| book.open) else {
                continue;
            };
            if left.wants > 0 {
                for &cost in config.costs {
                    out.push(Choice::Want(*id, cost));
                }
            }
            if !script.held.is_empty() {
                out.push(Choice::Release(*id));
            }
            if left.work > 0 && !script.work {
                out.push(Choice::Work(*id));
            }
            if left.pressure > 0 && !c.pressed.contains_key(id) {
                out.push(Choice::Press(*id));
            }
        }
        drop(shared);
        if config.relieves {
            out.extend(
                c.pressed
                    .keys()
                    .filter(|id| c.books.get(id).is_some_and(|book| book.open))
                    .map(|id| Choice::Relieve(*id)),
            );
        }
        if left.results > 0 {
            for &(target, _) in &c.mux.handed {
                out.push(Choice::Result {
                    target,
                    fails: false,
                });
                out.push(Choice::Result {
                    target,
                    fails: true,
                });
            }
        }
        if left.controls > 0 && !c.control {
            out.push(Choice::Control);
        }
        for job in c.jobs.iter().filter(|job| job.running) {
            if c.is_open(job.id) {
                if !job.work.cancelled() {
                    out.push(Choice::Finish(job.id));
                }
            } else {
                out.push(Choice::Poll(job.id));
            }
        }
    }

    fn apply(&self, c: &mut Connection, choice: Choice) {
        let config = self.config();
        let variant = self.variant;
        let blind = variant == Variant::GenerationBlindMux;
        match choice {
            Choice::Open => {
                c.left.opens -= 1;
                let place = c
                    .mux
                    .places
                    .iter()
                    .position(Option::is_none)
                    .expect("a free place");
                let stuck = match config.stuck {
                    Stuck::None => false,
                    Stuck::First => place == 0,
                    Stuck::All => true,
                };
                let plan = Plan {
                    stuck,
                    retains: config.retains,
                    honest: variant != Variant::FreeWrites,
                };
                let child = c
                    .mux
                    .slots
                    .insert(Line {
                        events: 0,
                        commands: 0,
                        unwritten: 0,
                    })
                    .unwrap_or_else(|_| panic!("the mux has a free slot"));
                let id = child.id();
                c.mux.places[place] = Some(id);
                c.mux.handed.push((id, place));
                let budget = Budget::new(CHILD_BYTES);
                c.budgets.insert(id, budget.clone());
                c.books.insert(id, Book::default());
                c.deliver(
                    MuxEvent::Opened(child, Opening { budget, plan }, 2),
                    Sent::Opened(id),
                );
            }
            Choice::Send(id, kind) => {
                let label = match (kind, variant) {
                    (Kind::Data, Variant::FreeData) => Label::Free,
                    (Kind::Written, Variant::UnmarkedCompletions) => Label::Plain,
                    _ => Label::True,
                };
                let line = c.mux.slots.get_mut(id).expect("the mux holds the child");
                let written = match kind {
                    Kind::Data => {
                        c.left.data -= 1;
                        line.events = line.events.saturating_sub(1);
                        0
                    }
                    Kind::Empty => {
                        c.left.empties -= 1;
                        0
                    }
                    Kind::Written => std::mem::take(&mut line.unwritten),
                };
                c.deliver(
                    MuxEvent::Child(id, up(kind, label, written)),
                    Sent::Child(id, kind, label),
                );
            }
            Choice::Flood(id) => {
                c.left.floods -= 1;
                for _ in 0..=PLACE {
                    if c.mux.held.is_some() || c.mux.overrun {
                        break;
                    }
                    c.deliver(
                        MuxEvent::Child(id, up(Kind::Empty, Label::True, 0)),
                        Sent::Child(id, Kind::Empty, Label::True),
                    );
                }
            }
            Choice::Credit(id) => {
                if !config.reading {
                    c.left.credits -= 1;
                }
                let line = c.mux.slots.get_mut(id).expect("the mux holds the child");
                let units = if config.bulk > 0 { config.bulk } else { 1 };
                line.commands += units;
                c.deliver(MuxEvent::Credit(id, units), Sent::Credit(id, units));
            }
            Choice::Reset(id) => {
                c.left.closes -= 1;
                c.remove(id);
                c.deliver(MuxEvent::Closed(id), Sent::Closed);
            }
            Choice::Take => {
                let op = c.mux.inbound.pop_front().expect("offered with one");
                c.apply_op(op, blind);
            }
            Choice::TakeAll => {
                for op in c.read() {
                    c.apply_op(op, blind);
                }
            }
            Choice::Want(id, cost) => {
                c.left.wants -= 1;
                let waker = c
                    .script(id, |script| {
                        script.wants.push_back(cost);
                        script.waker.clone()
                    })
                    .flatten();
                if let Some(waker) = waker {
                    waker.wake();
                }
            }
            Choice::Result { target, fails } => {
                c.left.results -= 1;
                let routed = if variant == Variant::SlotKeyedResults {
                    let place = c
                        .mux
                        .handed
                        .iter()
                        .find(|(h, _)| *h == target)
                        .expect("handed out")
                        .1;
                    c.mux.places[place].unwrap_or(target)
                } else {
                    target
                };
                let _ = c.world.enter(c.driver.now(), |room| {
                    c.driver.complete(room, (routed, Done { target, fails }))
                });
                c.collect();
            }
            Choice::Control => {
                c.left.controls -= 1;
                c.control = true;
            }
            Choice::Traffic => {
                c.left.traffic -= 1;
                c.mux.traffic = true;
            }
            Choice::Release(id) => {
                let chunk = c.script(id, |script| {
                    let chunk = script.held.pop();
                    script.consumed += chunk.as_ref().map_or(0, |c| c.len() as u64);
                    chunk
                });
                drop(chunk);
            }
            Choice::Work(id) => {
                c.left.work -= 1;
                let waker = c
                    .script(id, |script| {
                        script.work = true;
                        script.waker.clone()
                    })
                    .flatten();
                if let Some(waker) = waker {
                    waker.wake();
                }
            }
            Choice::Finish(id) => {
                let at = c
                    .jobs
                    .iter()
                    .position(|job| job.id == id && job.running)
                    .expect("offered for a running job");
                let job = c.jobs.remove(at);
                let _ = c.world.enter(c.driver.now(), |room| {
                    c.driver.complete(
                        room,
                        (
                            id,
                            Done {
                                target: id,
                                fails: false,
                            },
                        ),
                    )
                });
                drop(job);
                c.collect();
            }
            Choice::Poll(id) => {
                let at = c
                    .jobs
                    .iter()
                    .position(|job| job.id == id && job.running)
                    .expect("offered for a running job");
                c.poll(at, variant);
            }
            Choice::Press(id) => {
                c.left.pressure -= 1;
                let budget = &c.budgets[&id];
                let room = budget.limit() - budget.used();
                if let Some(charge) = budget.charge(room) {
                    c.pressed.insert(id, charge);
                }
            }
            Choice::Relieve(id) => {
                c.pressed.remove(&id);
            }
        }
        let turn = c.turn_after(choice, variant);
        c.settle(turn, &config, variant);
        if c.pinned(&config) {
            c.anchor = Some(c.record());
            c.since.clear();
        } else {
            c.since.push(choice);
        }
    }

    fn check(&self, c: &Connection) -> Result<(), Broken> {
        if let Some(broken) = c.broken {
            return Err(broken);
        }
        let config = self.config();
        let window = config.window;
        let shared = lock(&c.shared);
        for (&id, book) in c.books.iter().filter(|(_, book)| book.open) {
            let consumed = shared.scripts.get(&id).map_or(0, |s| s.consumed);
            if book.accepted > book.granted || book.granted > window + consumed {
                return Err(Broken::EventCredit {
                    id,
                    accepted: book.accepted,
                    granted: book.granted,
                    consumed,
                });
            }
            if config.honest
                && self.variant != Variant::FreeData
                && let Some(line) = c.mux.slots.get(id)
            {
                let inflight: u64 = c
                    .mux
                    .inbound
                    .iter()
                    .map(|op| match *op {
                        Op::Grant { id: to, units } if to == id => units,
                        _ => 0,
                    })
                    .sum();
                let held = match c.mux.held.as_ref().map(|held| held.sent) {
                    Some(Sent::Child(to, Kind::Data, _)) if to == id => 1,
                    _ => 0,
                };
                let mux = line.events + inflight + held;
                let children = book.granted - book.accepted;
                if mux != children {
                    return Err(Broken::MuxEventCredit { id, mux, children });
                }
            }
        }
        for (&child, script) in shared.scripts.iter() {
            if script.misdelivered {
                return Err(Broken::StaleResult { child });
            }
        }
        Ok(())
    }

    fn settled(&self, c: &Connection) -> bool {
        self.unmet(c).is_empty()
    }
}
