//! What the layer runtime wakes: a stack, a child of a stack, or a task.
//!
//! A budget's [`Waiter`](crate::Waiter) names one of these as a
//! [`WakeTarget`], and so do the runtime's own wake records. None of them
//! is a std [`Waker`] until something hands it to the task system: a
//! layer's `Env::waker`, made with [`WakeTarget::waker`]. None of them
//! owns a std waker either: a task's waker, which comes from outside, is
//! owned by the runner that keeps it ([`TaskHold`]), and a wake only
//! reaches it ([`TaskWake`]).
//!
//! The types live here, beside the budget, because the budget wakes them
//! and cannot name Fictionet's types. The stack runner and the router of
//! children build on them.

use std::mem::ManuallyDrop;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Wake, Waker};

use std::sync::MutexGuard;

use crate::store::Seq;
use crate::sync::Mutex;

/// The deepest a composition of layers goes, erased layers included. A
/// child's wake holds one visit for each router it runs inside, so it
/// holds at most this many.
pub const MAX_DEPTH: usize = 32;

/// What waking a waiter wakes. Closed: these are the runtime's only
/// kinds of wake.
///
/// Each kind is a type of its own and not a std [`Waker`], and none owns
/// one, so a budget that holds waiters, and drops them, never drops a
/// waker. A waker drops through a function pointer, and a proof checker
/// resolves that pointer to every function of its signature, among them
/// the drop of every waker made of the runtime's own types, some of which
/// own a budget: a budget whose waiters owned a waker would drop itself
/// without bound in a proof. A std waker is made from a target only at
/// the edge ([`waker`](Self::waker)).
#[derive(Clone)]
pub enum WakeTarget {
    /// A stack: noted as woken, and the task that runs it woken.
    Stack(Arc<StackWake>),
    /// A child of a stack: queued to be visited by each router around it,
    /// innermost first, and then its stack woken.
    Child(Arc<ChildWake>),
    /// A task that waits on a budget itself: the waker its context gave
    /// it, which its [`TaskHold`] owns.
    Task(Arc<TaskWake>),
}

impl WakeTarget {
    /// Wakes it.
    pub fn wake(&self) {
        match self {
            WakeTarget::Stack(stack) => StackWake::wake(stack),
            WakeTarget::Child(child) => ChildWake::wake(child),
            WakeTarget::Task(task) => TaskWake::wake(task),
        }
    }

    /// A std waker that wakes it, for the task system. Made from the same
    /// target, it is the same waker ([`Waker::will_wake`]).
    pub fn waker(&self) -> Waker {
        match self {
            WakeTarget::Stack(stack) => Waker::from(stack.clone()),
            WakeTarget::Child(child) => Waker::from(child.clone()),
            WakeTarget::Task(task) => Waker::from(task.clone()),
        }
    }
}

/// Where a wake finds the waker of a task: the task that runs a stack, or
/// a task that waits on a budget itself. Its [`TaskHold`] sets the waker.
///
/// It holds the waker without owning it, so dropping it never drops a
/// waker. The hold owns it: it drops the waker it set when it sets
/// another and when it is dropped, so the waker lives as long as the
/// runner that keeps the hold, and a wake that comes later finds none.
///
/// The other ways to let a wake reach a waker it does not own were worse.
/// A weak reference to the runner's waker has to be upgraded to be used,
/// which retries a compare-and-swap that a proof cannot bound. A note
/// that the runner reads after a wake changes nothing for a runner that
/// sleeps: a release on another task has to wake it.
pub struct TaskWake {
    /// The waker its hold last set, which the hold owns.
    task: Mutex<Option<ManuallyDrop<Waker>>>,
}

impl TaskWake {
    /// With no waker: it wakes nothing. Only a [`TaskHold`] sets one.
    pub fn new() -> TaskWake {
        TaskWake {
            task: Mutex::new(None),
        }
    }

    /// Wakes the waker its hold last set, if any.
    pub fn wake(&self) {
        let task = self.task.lock().as_deref().cloned();
        if let Some(task) = task {
            task.wake();
        }
    }
}

impl Default for TaskWake {
    fn default() -> TaskWake {
        TaskWake::new()
    }
}

/// Made into a std waker at the edge, as a task's target.
impl Wake for TaskWake {
    fn wake(self: Arc<Self>) {
        TaskWake::wake(&self);
    }

    fn wake_by_ref(self: &Arc<Self>) {
        TaskWake::wake(self);
    }
}

/// A runner's own hold on the waker of the task it runs in: it owns the
/// waker that its [`TaskWake`] holds, and keeps a copy of its own to tell
/// whether a waker is the one it set without taking the lock.
pub struct TaskHold {
    wake: Arc<TaskWake>,
    /// The waker in `wake`, as last set.
    task: Option<Waker>,
}

impl TaskHold {
    /// A hold with no waker set.
    pub fn new() -> TaskHold {
        TaskHold {
            wake: Arc::new(TaskWake::new()),
            task: None,
        }
    }

    /// What wakes the waker it holds.
    pub fn wake(&self) -> &Arc<TaskWake> {
        &self.wake
    }

    /// Whether the waker it holds wakes the same task as `task`.
    pub fn holds(&self, task: &Waker) -> bool {
        self.task.as_ref().is_some_and(|own| own.will_wake(task))
    }

    /// `task` is the task to wake from now on. A runner says so on every
    /// poll, nearly always with the same task, so a waker that wakes the
    /// one it holds changes nothing and takes no lock.
    pub fn set(&mut self, task: &Waker) {
        if self.holds(task) {
            return;
        }
        let old = self
            .wake
            .task
            .lock()
            .replace(ManuallyDrop::new(task.clone()));
        self.task = Some(task.clone());
        drop(old.map(ManuallyDrop::into_inner));
    }
}

impl Default for TaskHold {
    fn default() -> TaskHold {
        TaskHold::new()
    }
}

/// The hold drops the waker it set, which its [`TaskWake`] gives up first.
impl Drop for TaskHold {
    fn drop(&mut self) {
        let old = self.wake.task.lock().take();
        drop(old.map(ManuallyDrop::into_inner));
    }
}

/// A stack's wake: it notes that the stack should run, and wakes the task
/// that runs it, once its runner has set that task in its hold.
pub struct StackWake {
    /// Woken since the runner last [cleared](Self::clear) it.
    woken: AtomicBool,
    /// The task that runs the stack, as the runner's hold last set it.
    task: Arc<TaskWake>,
}

impl StackWake {
    /// Not woken, waking the task that `task`, the runner's hold, sets.
    pub fn new(task: &TaskHold) -> StackWake {
        StackWake {
            woken: AtomicBool::new(false),
            task: task.wake().clone(),
        }
    }

    /// Notes the stack as woken and wakes its task.
    pub fn wake(&self) {
        self.woken.store(true, Ordering::Release);
        TaskWake::wake(&self.task);
    }

    /// Whether it was woken since it was last cleared.
    pub fn woken(&self) -> bool {
        self.woken.load(Ordering::Acquire)
    }

    /// Clears the note, at the start of a run that serves every wake
    /// before it. Most runs follow no wake, and reading the flag is cheaper
    /// than clearing it; a wake that the read misses leaves it set, and the
    /// runner runs again.
    pub fn clear(&self) {
        if self.woken.load(Ordering::Relaxed) {
            self.woken.swap(false, Ordering::AcqRel);
        }
    }
}

/// Made into a std waker at the edge: a layer's `Env::waker`.
impl Wake for StackWake {
    fn wake(self: Arc<Self>) {
        StackWake::wake(&self);
    }

    fn wake_by_ref(self: &Arc<Self>) {
        StackWake::wake(self);
    }
}

/// A child's wake: its visit, and the visits of the children it runs
/// inside, innermost first, then the stack around them all, if it runs in
/// one. Flat rather than nested, so that waking or dropping it never
/// recurses.
pub struct ChildWake {
    /// Its visit, then those of the children around it, innermost first:
    /// one for each router it runs inside, at most [`MAX_DEPTH`]. A
    /// [`Seq`] of [`VISIT_PLACES`] places under Kani.
    visits: Seq<Arc<Visit>, VISIT_PLACES>,
    stack: Option<Arc<StackWake>>,
}

/// A child's wake's proof size: no harness builds children, so one place, the child's own visit; a harness that nests children fails loudly on a full sequence and raises this to the depth it builds.
pub(crate) const VISIT_PLACES: usize = 1;

impl ChildWake {
    /// The wake of a child at `visit` whose router is the top of a stack
    /// that `stack` wakes, or of no stack, outside a runner.
    pub fn new(visit: Arc<Visit>, stack: Option<Arc<StackWake>>) -> ChildWake {
        let mut visits = Seq::with_capacity(1);
        visits.push(visit);
        ChildWake { visits, stack }
    }

    /// The wake of a child at `visit` whose router runs as the child that
    /// `around` wakes.
    pub fn within(visit: Arc<Visit>, around: &ChildWake) -> ChildWake {
        let mut visits = Seq::with_capacity(around.visits.len() + 1);
        visits.push(visit);
        for outer in around.visits.iter() {
            visits.push(outer.clone());
        }
        ChildWake {
            visits,
            stack: around.stack.clone(),
        }
    }

    /// Queues the child, then each child around it, then wakes the stack.
    pub fn wake(&self) {
        for visit in self.visits.iter() {
            visit.notify();
        }
        if let Some(stack) = &self.stack {
            StackWake::wake(stack);
        }
    }
}

/// Made into a std waker at the edge: a child's `Env::waker`.
impl Wake for ChildWake {
    fn wake(self: Arc<Self>) {
        ChildWake::wake(&self);
    }

    fn wake_by_ref(self: &Arc<Self>) {
        ChildWake::wake(self);
    }
}

/// A router's queue of the children woken from outside its calls, by key,
/// each once until the router takes them. Taking them costs what was
/// woken, not every open child. A child leaves the queue when it closes,
/// so the queue never holds more keys than there are open children, and a
/// key in it is never a later child's at the same place.
pub struct Visits {
    /// Something is queued: a router with nothing woken skips the lock.
    any: AtomicBool,
    /// Their keys.
    keys: Mutex<Vec<usize>>,
}

impl Visits {
    /// Empty, with no room allocated.
    pub fn new() -> Visits {
        Visits {
            any: AtomicBool::new(false),
            keys: Mutex::new(Vec::new()),
        }
    }

    /// The keys queued since the last take, locked for the router to order
    /// and drain, or `None` if none was.
    pub fn take(&self) -> Option<MutexGuard<'_, Vec<usize>>> {
        if !self.any.load(Ordering::Relaxed) || !self.any.swap(false, Ordering::Acquire) {
            return None;
        }
        Some(self.keys.lock())
    }

    /// Room for `count` keys in all, so queueing allocates nothing while
    /// fewer children are open.
    pub fn reserve(&self, count: usize) {
        let mut keys = self.keys.lock();
        let queued = keys.len();
        keys.reserve_exact(count.saturating_sub(queued));
    }

    /// Moves the queue, which must be empty, to an allocation of room for
    /// `count` keys.
    pub fn reset(&self, count: usize) {
        let mut keys = self.keys.lock();
        debug_assert!(keys.is_empty(), "children left the queue as they closed");
        *keys = Vec::with_capacity(count);
    }

    /// Whether a child was queued since the last take.
    pub fn woken(&self) -> bool {
        self.any.load(Ordering::Acquire)
    }

    /// Whether no key is queued.
    pub fn is_empty(&self) -> bool {
        self.keys.lock().is_empty()
    }

    /// How many keys the queue has room for.
    pub fn capacity(&self) -> usize {
        self.keys.lock().capacity()
    }
}

impl Default for Visits {
    fn default() -> Visits {
        Visits::new()
    }
}

/// One child's place in its router's [`Visits`].
pub struct Visit {
    /// The child's key in its router, its own while it is open.
    key: usize,
    /// The child waits in the queue, or is being readied from it. A closed
    /// child's stays set.
    woken: AtomicBool,
    /// The child closed, so a wake queues nothing. Changed and read with
    /// the queue locked.
    closed: AtomicBool,
    /// Where the child waits once woken.
    queue: Arc<Visits>,
}

impl Visit {
    /// The place of the child at `key` in `queue`, not queued.
    pub fn new(key: usize, queue: Arc<Visits>) -> Visit {
        Visit {
            key,
            woken: AtomicBool::new(false),
            closed: AtomicBool::new(false),
            queue,
        }
    }

    /// Made the place of a new child at `key` in the same queue, as
    /// [`new`](Self::new) makes one.
    pub fn renew(&mut self, key: usize) {
        self.key = key;
        *self.woken.get_mut() = false;
        *self.closed.get_mut() = false;
    }

    /// Queues the child, unless it waits in the queue already or closed.
    /// Taking it ([`taken`](Self::taken)) clears `woken` before the visit,
    /// so a wake after that queues it again.
    pub fn notify(&self) {
        if self.woken.swap(true, Ordering::AcqRel) {
            return;
        }
        let mut keys = self.queue.keys.lock();
        if !self.closed.load(Ordering::Relaxed) {
            keys.push(self.key);
            self.queue.any.store(true, Ordering::Release);
        }
    }

    /// The router took the child from the queue: reads the wake that
    /// queued it, and whatever came before it, and lets the next wake
    /// queue it again.
    pub fn taken(&self) {
        self.woken.swap(false, Ordering::Acquire);
    }

    /// The child closed: it leaves the queue, and later wakes queue nothing.
    /// A wake that set `woken` before this either queued the child before
    /// the lock was taken here, and is taken out, or finds it closed.
    pub fn close(&self) {
        let mut keys = self.queue.keys.lock();
        self.closed.store(true, Ordering::Relaxed);
        if self.woken.load(Ordering::Relaxed) {
            keys.retain(|&key| key != self.key);
        }
    }
}

#[cfg(feature = "explore")]
impl Visits {
    /// Whether anything is queued, the queued keys in the order they came,
    /// and the room the queue holds: what decides its future, for an
    /// exploration's key.
    pub fn exploration_key(&self) -> (bool, Vec<usize>, usize) {
        let keys = self.keys.lock();
        (
            self.any.load(Ordering::Acquire),
            keys.clone(),
            keys.capacity(),
        )
    }
}

#[cfg(feature = "explore")]
impl Visit {
    /// Whether the child waits in its queue, and whether it closed, for an
    /// exploration's key. `queue` must be the router's queue, and `place`
    /// the child's place in it while it is open; a spare's place is given
    /// anew when it is renewed, so it has none.
    pub fn exploration_key(&self, queue: &Arc<Visits>, place: Option<usize>) -> (bool, bool) {
        assert!(
            Arc::ptr_eq(&self.queue, queue),
            "a visit is keyed by its own router"
        );
        if let Some(place) = place {
            assert_eq!(self.key, place, "a visit is keyed at its own place");
        }
        (
            self.woken.load(Ordering::Acquire),
            self.closed.load(Ordering::Acquire),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    /// A task's waker that counts its wakes and, at each, notes whether
    /// `queue` had a child queued.
    struct Task {
        woken: AtomicUsize,
        queued_at_wake: AtomicBool,
        queue: Arc<Visits>,
    }

    impl Wake for Task {
        fn wake(self: Arc<Self>) {
            self.wake_by_ref();
        }

        fn wake_by_ref(self: &Arc<Self>) {
            self.woken.fetch_add(1, Ordering::Relaxed);
            self.queued_at_wake
                .store(!self.queue.is_empty(), Ordering::Relaxed);
        }
    }

    /// The keys queued since the last take, taken as a router takes them.
    fn drained(queue: &Visits) -> Option<Vec<usize>> {
        queue.take().map(|mut keys| keys.drain(..).collect())
    }

    fn task(queue: &Arc<Visits>) -> Arc<Task> {
        Arc::new(Task {
            woken: AtomicUsize::new(0),
            queued_at_wake: AtomicBool::new(false),
            queue: queue.clone(),
        })
    }

    /// A stack's wake is noted before any task is set, and wakes the task
    /// once one is; clearing the note leaves the task as it was.
    #[test]
    fn a_stack_wake_notes_the_stack_and_wakes_its_task() {
        let queue = Arc::new(Visits::new());
        let runner = task(&queue);
        let mut hold = TaskHold::new();
        let stack = Arc::new(StackWake::new(&hold));
        WakeTarget::Stack(stack.clone()).wake();
        assert!(stack.woken());
        stack.clear();
        assert!(!stack.woken());
        hold.set(&Waker::from(runner.clone()));
        WakeTarget::Stack(stack.clone()).wake();
        assert!(stack.woken());
        assert_eq!(runner.woken.load(Ordering::Relaxed), 1);
    }

    /// A child's wake queues the child before it wakes the stack, so the
    /// task that runs the stack finds the child queued when it runs.
    #[test]
    fn a_child_wake_queues_the_child_and_then_wakes_its_stack() {
        let queue = Arc::new(Visits::new());
        let runner = task(&queue);
        let mut hold = TaskHold::new();
        let stack = Arc::new(StackWake::new(&hold));
        hold.set(&Waker::from(runner.clone()));
        let visit = Arc::new(Visit::new(3, queue.clone()));
        let child = WakeTarget::Child(Arc::new(ChildWake::new(visit.clone(), Some(stack.clone()))));
        child.wake();
        assert!(stack.woken());
        assert_eq!(runner.woken.load(Ordering::Relaxed), 1);
        assert!(runner.queued_at_wake.load(Ordering::Relaxed));
        // Queued once, however often it is woken before it is taken.
        child.wake();
        assert_eq!(runner.woken.load(Ordering::Relaxed), 2);
        assert_eq!(drained(&queue), Some(vec![3]));
        visit.taken();
        child.waker().wake_by_ref();
        assert_eq!(drained(&queue), Some(vec![3]));
    }

    /// A child inside another child queues itself in its own router, then
    /// its router in the router around it, then wakes the stack.
    #[test]
    fn a_nested_child_wake_queues_each_router_innermost_first() {
        let (inner, outer) = (Arc::new(Visits::new()), Arc::new(Visits::new()));
        let runner = task(&outer);
        let mut hold = TaskHold::new();
        let stack = Arc::new(StackWake::new(&hold));
        hold.set(&Waker::from(runner.clone()));
        let router = ChildWake::new(Arc::new(Visit::new(1, outer.clone())), Some(stack));
        let child = ChildWake::within(Arc::new(Visit::new(5, inner.clone())), &router);
        child.wake();
        assert!(runner.queued_at_wake.load(Ordering::Relaxed));
        assert_eq!(drained(&inner), Some(vec![5]));
        assert_eq!(drained(&outer), Some(vec![1]));
    }

    /// A closed child leaves its queue and later wakes queue nothing, but
    /// the stack is still woken.
    #[test]
    fn a_closed_child_is_not_queued() {
        let queue = Arc::new(Visits::new());
        let runner = task(&queue);
        let mut hold = TaskHold::new();
        let stack = Arc::new(StackWake::new(&hold));
        hold.set(&Waker::from(runner.clone()));
        let visit = Arc::new(Visit::new(0, queue.clone()));
        let child = ChildWake::new(visit.clone(), Some(stack));
        child.wake();
        visit.close();
        assert!(queue.is_empty());
        visit.taken();
        child.wake();
        assert!(queue.is_empty());
        assert_eq!(runner.woken.load(Ordering::Relaxed), 2);
    }

    /// A task's waker lives as long as its hold: a new task replaces it,
    /// and once the hold is dropped, the wake that outlives it wakes
    /// nothing and keeps no waker alive.
    #[test]
    fn a_tasks_waker_lives_as_long_as_its_hold() {
        let queue = Arc::new(Visits::new());
        let (first, second) = (task(&queue), task(&queue));
        let mut hold = TaskHold::new();
        let target = WakeTarget::Task(hold.wake().clone());
        hold.set(&Waker::from(first.clone()));
        assert!(hold.holds(&Waker::from(first.clone())));
        hold.set(&Waker::from(second.clone()));
        assert!(!hold.holds(&Waker::from(first.clone())));
        assert_eq!(Arc::strong_count(&first), 1);
        target.wake();
        assert_eq!(first.woken.load(Ordering::Relaxed), 0);
        assert_eq!(second.woken.load(Ordering::Relaxed), 1);
        drop(hold);
        assert_eq!(Arc::strong_count(&second), 1);
        target.wake();
        assert_eq!(second.woken.load(Ordering::Relaxed), 1);
    }

    /// A target's std waker is the same waker each time it is made, so a
    /// task that keeps one sees it unchanged.
    #[test]
    fn a_targets_waker_is_the_same_each_time() {
        let stack = WakeTarget::Stack(Arc::new(StackWake::new(&TaskHold::new())));
        assert!(stack.waker().will_wake(&stack.waker()));
        let other = WakeTarget::Stack(Arc::new(StackWake::new(&TaskHold::new())));
        assert!(!stack.waker().will_wake(&other.waker()));
    }
}
