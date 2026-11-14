//! [`Async`]: a task of a run, as a proc of the run's world, and
//! [`AsyncState`], the state of that world.

use std::collections::BTreeMap;
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Wake, Waker};

use super::fabric::RunListener;
use super::region::{Join, RegionId, Regions};
use super::{Inbox, RunProc, RunShared};
use crate::JoinError;
use crate::cx::is_cancel;
use crate::stdlib::layer::{ByteStream, Datagrams, Top};
use crate::stdlib::network::TaskWaker;
use crate::stdlib::network::net::Programs;
use crate::stdlib::network::{
    ConnectionWake, Listened, Listeners, MachineId, NetState, Network, Port,
};
use crate::stdlib::proc::Procs;
use crate::time::Instant;
use crate::world::{AskId, Env, LinkEnd, ProcId, Step};
use crate::Stream;
use fictionet_buf::{StackWake, Table, TaskHold};
use std::net::SocketAddr;

/// The future of a task.
pub(crate) type BoxFuture = Pin<Box<dyn Future<Output = crate::Result> + Send>>;

/// The state of the world that [`run`](crate::run) and [`lab`](crate::lab)
/// run their tasks in, a `World<AsyncState, Proc<AsyncProcs>>`. A step that a task
/// runs with [`Cx::run`](crate::Cx::run) is a [`RunStep`](crate::RunStep),
/// as every step written for any world is, and a caller bounds it by that
/// name. A step that needs a part of the state names it as a bound, and
/// the part is a field here.
///
/// It holds what the run keeps of its tasks: each task's ask and waker,
/// the regions, the joins, and the waits for the run to go idle. And it
/// holds the stdlib's network state, so stdlib steps bounded by
/// [`Network`] run in it.
#[derive(Default)]
pub struct AsyncState {
    pub(super) tasks: Tasks,
    pub(crate) regions: Regions,
    /// The joins of tasks whose [`Task`](crate::Task) is held, by the
    /// task's place in spawn order.
    pub(crate) joins: BTreeMap<u64, Join>,
    /// Waits for the run to go idle, by key.
    pub(crate) idle: BTreeMap<u64, Waker>,
    pub(crate) next_idle: u64,
    /// A region was cancelled: every task is polled once more in the next
    /// turn, so that every wait sees it.
    pub(crate) wake_all: bool,
    /// The stdlib's network state, which its steps reach through
    /// [`Network`].
    network: NetState<Option<super::fabric::AcceptedConnection>>,
    pub(crate) transport_connections:
        BTreeMap<ProcId, crate::stdlib::network::tcp::ConnectionRecord>,
    /// The run's shared part, which a step that is not a task reaches to
    /// start a job's task ([`Spawn`](super::Spawn)). Set when the run
    /// starts.
    pub(crate) run: Weak<RunShared>,
    /// Where a job started with no region given goes while a runner steps
    /// its work ([`TaskWorks`](super::TaskWorks)): the runner's region, not
    /// that of the task that polls the runner.
    pub(crate) job_parent: Option<super::JobRegion>,
    /// The listeners of the run's machines, by port.
    listeners: Table<Port, Listened<RunListener>>,
    /// The seed of each machine of the run's ([`fabric::machine`](super::fabric::machine)),
    /// which its random stream starts from when a fabric opens it.
    pub(super) machines: BTreeMap<MachineId, super::fabric::MachineState>,
    pub(super) machine_commands: BTreeMap<MachineId, super::fabric::WeakMachine>,
    /// What the run's fabrics open as their own elements, each under the
    /// key a task rang it in with ([`fabric::open`](super::fabric::open)),
    /// until the fabric takes it.
    pub(crate) opening:
        BTreeMap<crate::stdlib::network::ElementKey, crate::stdlib::world::net::WorldElem>,
    /// The outside work steps handed the run ([`Outside`](super::Outside)),
    /// until the run takes it at the start of its next turn.
    pub(crate) outside: super::outside::Asked,
    /// The run's own fabric, which [`fabric::add`](super::fabric::add)
    /// puts elements in, once the first is put in.
    pub(crate) fabric: Option<crate::stdlib::network::net::FabricId>,
}

impl Network for AsyncState {
    type Connection = Option<super::fabric::AcceptedConnection>;
    fn tcp_settings(&mut self, machine: MachineId) -> crate::stdlib::network::tcp::Settings {
        self.machine_commands
            .get(&machine)
            .and_then(super::fabric::WeakMachine::upgrade)
            .map_or_else(Default::default, |handle| handle.transport_settings())
    }

    fn isolated_peer(&mut self, machine: MachineId, peer: std::net::IpAddr) -> bool {
        self.machine_commands
            .get(&machine)
            .and_then(super::fabric::WeakMachine::upgrade)
            .is_some_and(|handle| handle.peer_is_isolated(peer))
    }

    fn port_refused(&mut self, port: Port, peer: SocketAddr, local: SocketAddr) {
        if let Some(handle) = self
            .machine_commands
            .get(&port.machine)
            .and_then(super::fabric::WeakMachine::upgrade)
        {
            handle.refused(port.protocol, peer, local);
        }
    }

    fn port_released(&mut self, port: Port) {
        self.listeners.remove(&port);
        if let Some(handle) = self
            .machine_commands
            .get(&port.machine)
            .and_then(super::fabric::WeakMachine::upgrade)
        {
            handle.release(port.protocol, port.number);
        }
    }

    fn network(&mut self) -> &mut NetState<Self::Connection> {
        &mut self.network
    }

    fn connection_changed(
        &mut self,
        flow: crate::stdlib::network::Flow,
        proc: ProcId,
        change: crate::stdlib::network::tcp::ConnectionChange,
        handshake: Option<&crate::stdlib::network::tcp::Handshake>,
    ) {
        use crate::stdlib::network::tcp::ConnectionChange;
        if !self.transport_connections.contains_key(&proc)
            && let Some(Some(connection)) = self.network.pending_connection(&flow)
            && let Some(record) = connection.record()
        {
            record.registered(proc, flow.port.machine);
            self.transport_connections.insert(proc, record);
        }
        if let Some(record) = self.transport_connections.get(&proc) {
            record.changed(change, handshake);
        }
        if matches!(change, ConnectionChange::Connected)
            && self
                .network
                .pending_connection(&flow)
                .is_some_and(|connection| {
                    matches!(
                        connection,
                        Some(super::fabric::AcceptedConnection(
                            super::fabric::AcceptedKind::Application(_)
                        ))
                    )
                })
        {
            self.network.take_connection(&flow);
        }
        if matches!(change, ConnectionChange::Retired) {
            self.transport_connections.remove(&proc);
        }
    }
}

impl Listeners<RunListener> for AsyncState {
    fn listeners(&mut self) -> &mut Table<Port, Listened<RunListener>> {
        &mut self.listeners
    }
}

/// A run's machine has no programs for the world to start: its programs
/// are the run's tasks, which listen on it from outside ([`fabric::listen`](super::fabric::listen)).
/// Starting it gives its random stream.
impl Programs<RunProc> for AsyncState {
    fn start(env: &mut Env<'_, AsyncState, RunProc>, machine: MachineId) -> Option<Stream> {
        env.state()
            .machines
            .get(&machine)
            .map(|machine| Stream::new(machine.seed))
    }

    fn run(
        env: &mut Env<'_, AsyncState, RunProc>,
        machine: MachineId,
        node: crate::world::BudgetId,
        post: LinkEnd,
        entropy: &mut Stream,
    ) {
        if let Some(handle) = env
            .state()
            .machine_commands
            .get(&machine)
            .and_then(super::fabric::WeakMachine::upgrade)
        {
            handle.run(env, machine, node, post, entropy);
        }
    }
}

impl crate::stdlib::world::net::Openings for AsyncState {
    fn openings(
        &mut self,
    ) -> &mut BTreeMap<crate::stdlib::network::ElementKey, crate::stdlib::world::net::WorldElem>
    {
        &mut self.opening
    }
}

/// What gets a connection proc of the run stepped again when a layer it
/// runs is woken: an ask the proc keeps ([`Env::ask_again`]), a waker that
/// has the run answer it, and the proc's hold on that waker, which the
/// layers' environment wakes. For a connection a task takes through a
/// bridge ([`fabric::accepting`](super::fabric::accepting)), it also holds
/// the task's end of the bridge until the handshake is done.
pub struct RunWake {
    hold: TaskHold,
    stack: Arc<StackWake>,
    /// The ask, once the first step made it.
    ask: Option<AskId>,
}

impl Default for RunWake {
    fn default() -> RunWake {
        let hold = TaskHold::new();
        let stack = Arc::new(StackWake::new(&hold));
        RunWake {
            hold,
            stack,
            ask: None,
        }
    }
}

impl<P> ConnectionWake<AsyncState, P> for RunWake {
    /// Takes an answer that came, and waits for the next. The first time,
    /// and if the core no longer keeps the ask, it asks anew, with a waker
    /// from [`Waking::answering`](super::Waking::answering).
    fn arm(&mut self, env: &mut Env<'_, AsyncState, P>) {
        if let Some(ask) = self.ask
            && env.ask_again(ask).is_some()
        {
            return;
        }
        let ask = env.ask();
        // A new ask has no answer: this declares the wait for its first.
        let kept = env.ask_again(ask);
        debug_assert_eq!(kept, Some(false), "a new ask has no answer");
        let waker = super::Waking::answering(env.state(), ask);
        self.hold.set(&waker);
        self.ask = Some(ask);
    }

    fn stack(&self) -> Option<&Arc<StackWake>> {
        Some(&self.stack)
    }

    fn forget(&mut self, env: &mut Env<'_, AsyncState, P>) {
        if let Some(ask) = self.ask.take() {
            env.forget(ask);
        }
    }
}

/// The run's tasks, as its state keeps them.
#[derive(Default)]
pub(super) struct Tasks {
    /// Each task that has not ended, by its place in spawn order.
    pub(super) live: BTreeMap<u64, Entry>,
    /// Tasks spawned since the last turn, which the next turn makes procs.
    pub(super) incoming: Vec<NewTask>,
    /// The place in spawn order of the next task.
    pub(super) next: u64,
    /// The task being polled now.
    pub(super) current: Option<u64>,
    /// The last name given to a timer.
    pub(super) next_timer: u64,
    /// The run's turns so far, raised at the start of each.
    pub(super) turn: u64,
}

/// The most times the run polls one task in one turn when the world
/// readies it, as a packet sent to it does. A task is polled in the turn
/// the world readies it, so a packet crosses a chain of tasks in one turn.
/// Two tasks that echo to each other would then never end the turn, and a
/// run reads its clock and applies cancels from outside only between
/// turns: past this many polls, the task waits for the next turn. It is
/// the same 64 as the stdlib's tasks, which yield after 64 packets in a
/// row.
pub(super) const POLLS_PER_TURN: u32 = crate::world::TURN as u32;

/// What the state keeps of one task.
pub(super) struct Entry {
    /// Its proc, once the turn after its spawn has placed it.
    pub(super) proc: Option<ProcId>,
    /// Its waker, once placed: what a connection that waits outside the
    /// world's core keeps ([`TaskWaker::task_waker`]).
    pub(super) waker: Option<Waker>,
    /// The turn it was last polled in, and how many times it was polled
    /// in that turn.
    pub(super) polled: (u64, u32),
    /// The ask its waker answers, once it has been polled.
    pub(super) ask: Option<AskId>,
    pub(super) region: RegionId,
    /// Wakers that steps it ran with [`Cx::run`](crate::Cx::run) waited
    /// under while it was polled, other than its own: the task wakes them
    /// at the start of its next step, so whatever polls those steps polls
    /// them again and they wait afresh.
    pub(super) strays: Vec<Waker>,
    /// The deadlines its [`Timer`](crate::Timer)s were polled for, by
    /// timer, each with the waker it was polled with. Each lasts until it
    /// comes, its timer is polled for another, or its timer goes: the task
    /// asks the world to step it at the earliest, each time it is stepped,
    /// and wakes the waker of each that has come.
    pub(super) timers: BTreeMap<u64, (Instant, Waker)>,
    /// The pair ends it has taken. A pair's end moves with its handle
    /// from task to task, so a task holds one only while it uses it: for
    /// the rest of the step it took it in, or until a packet comes while
    /// it waits there to receive.
    held: Vec<LinkEnd>,
}

/// A task spawned and not yet placed.
pub(super) struct NewTask {
    pub(super) seq: u64,
    pub(super) future: BoxFuture,
}

impl AsyncState {
    pub(crate) fn poll_region_done(&mut self, id: RegionId, waker: &Waker) -> bool {
        let inside = self
            .tasks
            .current
            .and_then(|seq| self.tasks.live.get(&seq))
            .is_some_and(|entry| entry.region == id);
        self.regions.poll_done(id, usize::from(inside), waker)
    }

    /// Admits a task to `region` and gives it its place in spawn order,
    /// with a join kept for it. `None` if the region has completed: the
    /// future is dropped.
    pub(crate) fn admit(&mut self, region: RegionId, future: BoxFuture) -> Option<u64> {
        if !self.regions.try_start_task(region) {
            drop(future);
            return None;
        }
        let seq = self.tasks.next;
        self.tasks.next += 1;
        self.tasks.live.insert(
            seq,
            Entry {
                proc: None,
                waker: None,
                polled: (0, 0),
                ask: None,
                region,
                strays: Vec::new(),
                timers: BTreeMap::new(),
                held: Vec::new(),
            },
        );
        self.joins.insert(seq, Join::default());
        self.tasks.incoming.push(NewTask { seq, future });
        Some(seq)
    }

    /// Leaves `waker` with the task being polled now, to be woken at the
    /// start of its next step. A waker left already is left once.
    pub(crate) fn leave_stray(&mut self, waker: &Waker) {
        let Some(entry) = self
            .tasks
            .current
            .and_then(|seq| self.tasks.live.get_mut(&seq))
        else {
            return;
        };
        if !entry.strays.iter().any(|left| left.will_wake(waker)) {
            entry.strays.push(waker.clone());
        }
    }

    /// Sets timer `timer`'s deadline to `at`, with `waker` to wake then, in
    /// the task being polled now, taking it out of the task `was` in if
    /// that is another. Returns the task it is in now.
    pub(crate) fn set_timer(
        &mut self,
        timer: u64,
        was: Option<u64>,
        at: Instant,
        waker: &Waker,
    ) -> Option<u64> {
        let seq = self.tasks.current?;
        if let Some(was) = was.filter(|&was| was != seq) {
            self.clear_timer(timer, was);
        }
        let entry = self.tasks.live.get_mut(&seq)?;
        match entry.timers.get_mut(&timer) {
            Some((left_at, left)) => {
                *left_at = at;
                if !left.will_wake(waker) {
                    *left = waker.clone();
                }
            }
            None => {
                entry.timers.insert(timer, (at, waker.clone()));
            }
        }
        Some(seq)
    }

    /// Takes timer `timer`'s deadline out of task `seq`.
    pub(crate) fn clear_timer(&mut self, timer: u64, seq: u64) {
        if let Some(entry) = self.tasks.live.get_mut(&seq) {
            let gone = entry.timers.remove(&timer);
            drop(gone);
        }
    }

    /// When timer `timer` wakes task `seq`, if it is set there.
    #[cfg(feature = "explore")]
    pub(crate) fn timer_at(&self, timer: u64, seq: u64) -> Option<Instant> {
        let entry = self.tasks.live.get(&seq)?;
        entry.timers.get(&timer).map(|&(at, _)| at)
    }

    /// A fresh name for a timer.
    pub(crate) fn timer_id(&mut self) -> u64 {
        self.tasks.next_timer += 1;
        self.tasks.next_timer
    }

    /// Makes `end` the stepped task's to use until its poll ends, if it is
    /// not already, taking it over from the task that held it last. False
    /// when no task is stepped, as when a task's future is dropped: the
    /// end is then the proc's until the caller lets it go.
    pub(crate) fn hold(env: &mut Env<'_, AsyncState, RunProc>, end: LinkEnd) -> bool {
        if env.holds(end) {
            return env.state().tasks.current.is_some();
        }
        AsyncState::take_over(env, end)
    }

    /// Holds `end` as [`hold`](Self::hold) does, to receive or send on it.
    ///
    /// # Panics
    ///
    /// If another task waits to receive at `end`: an [`End`](crate::End)
    /// shared between two tasks would take the end from the one that waits,
    /// which would then never be woken.
    pub(crate) fn hold_to_use(env: &mut Env<'_, AsyncState, RunProc>, end: LinkEnd) -> bool {
        if env.holds(end) {
            return env.state().tasks.current.is_some();
        }
        if let Some(waiter) = env.recv_waiter(end) {
            let tasks = &env.state().tasks;
            let waiting = tasks
                .live
                .iter()
                .find(|(_, entry)| entry.proc == Some(waiter))
                .map(|(&seq, _)| seq);
            // Tasks are named by their place in spawn order.
            let name = |seq: Option<u64>| {
                seq.map_or_else(
                    || "code outside a task".to_owned(),
                    |seq| format!("task {seq}"),
                )
            };
            panic!(
                "an End is used by {} while {} waits to receive on it: an End belongs \
                 to one task at a time, so give it to one task and pass packets to it \
                 instead of sharing the End",
                name(tasks.current),
                name(waiting),
            );
        }
        AsyncState::take_over(env, end)
    }

    /// Takes `end` over for the stepped task, if one is.
    fn take_over(env: &mut Env<'_, AsyncState, RunProc>, end: LinkEnd) -> bool {
        env.take_over(end);
        match env.state().stepped() {
            Some(entry) => {
                entry.held.push(end);
                true
            }
            None => false,
        }
    }

    /// Lets go of `end` if this proc still holds it: another task may have
    /// taken it over since.
    fn let_go_if_held(env: &mut Env<'_, AsyncState, RunProc>, end: LinkEnd) {
        if env.holds(end) {
            env.let_go(end);
        }
    }

    /// Lets go of `end` now, if the stepped task holds it: a wait the core
    /// noted there, for a packet or for room, would ready the task in this
    /// same step if the task itself sent or took at the other end. The
    /// task's waker waits instead.
    pub(crate) fn let_go(env: &mut Env<'_, AsyncState, RunProc>, end: LinkEnd) {
        if let Some(entry) = env.state().stepped()
            && let Some(at) = entry.held.iter().position(|&left| left == end)
        {
            entry.held.swap_remove(at);
        }
        env.let_go(end);
    }

    /// Lets go of the ends the stepped task holds and does not wait at to
    /// receive: its poll has ended. With `all`, of every end it holds.
    fn let_go_after(env: &mut Env<'_, AsyncState, RunProc>, all: bool) {
        let Some(entry) = env.state().stepped() else {
            return;
        };
        let mut held = std::mem::take(&mut entry.held);
        held.retain(|&end| {
            if !env.holds(end) {
                return false;
            }
            let waits = !all && env.recv_waiter(end).is_some();
            if !waits {
                env.let_go(end);
            }
            waits
        });
        if let Some(entry) = env.state().stepped() {
            entry.held = held;
        }
    }

    /// The task being stepped, if one is: a pair's end dropped with its
    /// task's future is closed with none.
    fn stepped(&mut self) -> Option<&mut Entry> {
        let seq = self.tasks.current?;
        self.tasks.live.get_mut(&seq)
    }

    /// Takes task `seq` out of the live tasks once it has ended or is
    /// dropped, and lets go of the pair ends it holds, before its future,
    /// and the handles in it, go.
    fn remove(env: &mut Env<'_, AsyncState, RunProc>, seq: u64) -> Option<Entry> {
        let mut entry = env.state().tasks.live.remove(&seq)?;
        for end in entry.held.drain(..) {
            AsyncState::let_go_if_held(env, end);
        }
        Some(entry)
    }

    /// Cancels `region`, and has every task polled once more.
    pub(crate) fn cancel_region(&mut self, region: RegionId, stop: bool) {
        let cancelled = if stop {
            self.regions.stop(region)
        } else {
            self.regions.cancel(region)
        };
        if cancelled {
            self.wake_everyone();
        }
    }

    /// Has every task polled once more, so that every wait sees a cancel.
    pub(crate) fn wake_everyone(&mut self) {
        self.wake_all = true;
    }
}

impl TaskWaker<RunProc> for AsyncState {
    fn task_waker(&mut self) -> Waker {
        let tasks = &self.tasks;
        tasks
            .current
            .and_then(|seq| tasks.live.get(&seq)?.waker.clone())
            .unwrap_or_else(|| panic!("{}", super::OUTSIDE))
    }
}

impl Env<'_, AsyncState, RunProc> {
    /// The waker of the task being stepped: for a connection or socket of
    /// a run whose bytes come from outside the world's core, such as a
    /// socket of the host or a pipe shared between tasks. It keeps the
    /// waker while it waits, and wakes it when it can move on, which
    /// readies the task.
    ///
    /// # Panics
    ///
    /// Where no task of the run is being stepped, such as in a proc of the
    /// run's world that is not a task.
    pub fn task_waker(&mut self) -> Waker {
        TaskWaker::task_waker(self.state())
    }
}

/// A task of a run: a future, polled as a proc of the run's world. A
/// caller bounds the steps it runs with [`Cx::run`](crate::Cx::run) by
/// [`RunStep`](crate::RunStep), not by this proc type.
///
/// When the world steps it, it polls its future once with its own waker,
/// and lends the future the step's [`Env`] for the length of that poll:
/// the steps the future runs with [`Cx::run`](crate::Cx::run), and the
/// interfaces, regions and joins of [`Cx`](crate::Cx), reach the world
/// through it. Each poll that leaves the task pending waits for the
/// answer to an ask, and its waker has the run answer that ask, which
/// readies it: a wake from anywhere reaches the world as an answer from
/// outside. Its timers are wakes of its own proc. It is not
/// [`Fork`](fictionet_buf::Fork): a run does not fork.
pub struct Async {
    /// The future, until it ends.
    future: Option<BoxFuture>,
    /// Its place in spawn order.
    seq: u64,
    wakeup: Arc<Wakeup>,
    waker: Waker,
    run: Arc<RunShared>,
}

impl Async {
    /// The task `seq`th in spawn order of run `run`.
    pub(super) fn new(run: &Arc<RunShared>, seq: u64, future: BoxFuture) -> Async {
        let wakeup = Arc::new(Wakeup {
            seq,
            queued: AtomicBool::new(true),
            queue: run.queue.clone(),
        });
        Async {
            future: Some(future),
            seq,
            waker: Waker::from(wakeup.clone()),
            wakeup,
            run: run.clone(),
        }
    }

    /// Its waker, which readies it in the run's next turn.
    pub(super) fn waker(&self) -> &Waker {
        &self.waker
    }

    /// Ends the task with `result`. The order matters, because each step
    /// can wake code that cancels, and a cancel discards later errors.
    fn end(&mut self, env: &mut Env<'_, AsyncState, RunProc>, result: crate::Result) {
        let entry = AsyncState::remove(env, self.seq).expect("a task that has not ended is live");
        let region = entry.region;
        // 1. The region takes the error before anything else runs. A
        //    cancel is not a failure: it is noted, not kept.
        let (joined, failed) = match result {
            Ok(()) => (Ok(()), false),
            Err(e) if is_cancel(&*e) => {
                env.state().regions.ended_by_cancel(region);
                (Err(JoinError::Cancelled), false)
            }
            Err(e) => {
                env.state().regions.record_error(region, e.clone());
                (Err(JoinError::Failed(e)), true)
            }
        };
        // 2. Drop the work, so its interfaces close before a joiner or the
        //    region sees it as ended. It may reach the world as it goes.
        let future = self.future.take();
        self.run.lend.lend(env, &self.waker, || drop(future));
        // 3. The joiner's result, before the failure cancels the region
        //    the joiner may be waiting in.
        if let Some(join) = env.state().joins.get_mut(&self.seq) {
            join.result = Some(joined);
            if let Some(waiter) = join.waiter.take() {
                waiter.wake();
            }
        }
        // 4. The region counts the task as ended, and a failure cancels
        //    it.
        let state = env.state();
        if state.regions.task_done(region, failed) {
            state.wake_everyone();
        }
    }
}

impl Step<AsyncState, RunProc> for Async {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<()> {
        let seq = self.seq;
        // The ask the waker answers: the last one, whose answer, if it
        // came, is taken, and which this waits for again; or, the first
        // time, a fresh one.
        let last = env.state().tasks.live.get(&seq).and_then(|entry| entry.ask);
        let (ask, woken) = match last.and_then(|ask| Some((ask, env.ask_again(ask)?))) {
            Some(again) => again,
            None => {
                let ask = env.ask();
                let answered = env.answered(ask);
                debug_assert!(!answered, "a new ask has no answer");
                (ask, true)
            }
        };
        let now = env.now();
        let tasks = &mut env.state().tasks;
        let turn = tasks.turn;
        let entry = tasks
            .live
            .get_mut(&seq)
            .expect("a task that has not ended is live");
        entry.ask = Some(ask);
        if entry.polled.0 != turn {
            entry.polled = (turn, 0);
        }
        let next = entry.timers.values().map(|&(at, _)| at).min();
        if !woken && next.is_none_or(|at| at > now) && entry.polled.1 >= POLLS_PER_TURN {
            // The core readied it, at a link or for room, and neither its
            // waker nor a timer did, and it has been polled as often as a
            // turn allows. It wakes its own waker now and is polled in the
            // next turn. The core forgot its waits when it readied it, so
            // it lets go its ends.
            let held = std::mem::take(&mut entry.held);
            self.waker.wake_by_ref();
            for end in held {
                AsyncState::let_go_if_held(env, end);
            }
            if let Some(at) = next {
                env.wake_at(at)
                    .expect("a timer not yet due is later than the clock");
            }
            return Poll::Pending;
        }
        let state = env.state();
        state.tasks.current = Some(seq);
        let entry = state
            .tasks
            .live
            .get_mut(&seq)
            .expect("a task that has not ended is live");
        entry.polled.1 += 1;
        // The wakers its steps waited under last time, other than its own,
        // are woken, so that what polls those steps polls them again, and
        // so are the wakers of the timers whose deadlines have come, which
        // go. Its own waker, woken by them, is passed over: it is about to
        // be polled.
        let strays = std::mem::take(&mut entry.strays);
        let mut due = Vec::new();
        entry.timers.retain(|_, (at, waker)| {
            let come = *at <= now;
            if come {
                due.push(waker.clone());
            }
            !come
        });
        self.wakeup.queued.store(true, Ordering::Release);
        for waker in strays.into_iter().chain(due) {
            waker.wake();
        }
        // A wake from here on, during the poll too, polls the task again.
        self.wakeup.queued.store(false, Ordering::Release);
        let future = self
            .future
            .as_mut()
            .expect("a task is not stepped after it ends");
        let waker = &self.waker;
        let polled = self.run.lend.lend(env, waker, || {
            future.as_mut().poll(&mut Context::from_waker(waker))
        });
        AsyncState::let_go_after(env, polled.is_ready());
        env.state().tasks.current = None;
        match polled {
            Poll::Pending => {
                // Stepped again at its earliest timer's deadline.
                let next = env
                    .state()
                    .tasks
                    .live
                    .get(&seq)
                    .and_then(|entry| entry.timers.values().map(|&(at, _)| at).min());
                if let Some(at) = next {
                    env.wake_at(at).expect(
                        "a timer is set only for a deadline later than the clock, \
                         which is not earlier than the step's time",
                    );
                }
                Poll::Pending
            }
            Poll::Ready(result) => {
                self.end(env, result);
                Poll::Ready(())
            }
        }
    }

    /// Drops the task with its run.
    fn cancel(mut self, env: &mut Env<'_, AsyncState, RunProc>) {
        AsyncState::remove(env, self.seq);
        let future = self.future.take();
        self.run.lend.lend(env, &self.waker, || drop(future));
    }
}

/// The open types of the run's [`Proc`](crate::stdlib::Proc): its own
/// procs are its tasks, and the stack above each of its connections is
/// [`Boxed`], since a run holds connections with many different stacks.
pub struct AsyncProcs;

impl Procs for AsyncProcs {
    type Own = RunOwn;
    /// A run's connections run any stack, whose work runs in the run's
    /// tasks.
    type Stack = super::RunBoxed<ByteStream, Top>;
    type Segments = crate::stdlib::network::tcp::Answered;
    type Wake = RunWake;
    /// A run's sockets run any stack that asks the world for no work, as
    /// its connections do.
    type Socket = super::RunBoxed<Datagrams<SocketAddr>>;
    type Transport = crate::stdlib::network::tcp::Stack;
    type Factory = crate::stdlib::network::tcp::Factory;
    type Element = crate::stdlib::world::net::WorldElem;
    /// A run's machines are the stdlib's, whose programs are the run's
    /// tasks.
    type Machine = super::fabric::RunHost;
}

/// A run task or work whose lifetime follows a connection handle.
pub enum RunOwn {
    /// A future polled at the runtime boundary.
    Task(Async),
    /// Work owned independently of the task holding its connection.
    Work(super::RunPickStep<()>),
}

impl Step<AsyncState, RunProc> for RunOwn {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<()> {
        match self {
            Self::Task(task) => task.step(env),
            Self::Work(work) => work.step(env),
        }
    }

    fn cancel(self, env: &mut Env<'_, AsyncState, RunProc>) {
        match self {
            Self::Task(task) => task.cancel(env),
            Self::Work(work) => work.cancel(env),
        }
    }
}

impl From<RunOwn> for RunProc {
    fn from(own: RunOwn) -> RunProc {
        RunProc::Own(own)
    }
}

impl From<Async> for RunProc {
    fn from(task: Async) -> RunProc {
        RunProc::Own(RunOwn::Task(task))
    }
}

/// The waker of a task: has the run answer the task's ask.
pub(super) struct Wakeup {
    seq: u64,
    /// The task's ask is to be answered already, or the task is about to
    /// be polled.
    queued: AtomicBool,
    /// The run's queue, for the next turn.
    queue: Arc<Inbox>,
}

impl Wake for Wakeup {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref()
    }

    fn wake_by_ref(self: &Arc<Self>) {
        if !self.queued.swap(true, Ordering::AcqRel) {
            self.queue.schedule(self.seq);
        }
    }
}
