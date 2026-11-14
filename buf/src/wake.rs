//! What the layer runtime wakes: a stack, a child of a stack, or a task.
//!
//! A budget's [`Waiter`](crate::Waiter) names one of these as a
//! [`WakeTarget`], and so do the runtime's own wake records. None of them
//! is a std [`Waker`] until something hands it to the task system: a
//! layer's `Env::waker`, made with [`WakeTarget::waker`]. The only std
//! wakers they hold are the tasks' own, which come from outside.
//!
//! The types live here, beside the budget, because the budget wakes them
//! and cannot name Fictionet's types. The stack runner and the router of
//! children build on them.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Wake, Waker};

use std::sync::MutexGuard;

use crate::sync::Mutex;

/// What waking a waiter wakes. Closed: these are the runtime's only
/// kinds of wake.
///
/// Each kind is a type of its own and not a std [`Waker`], so a budget
/// that holds waiters, and drops them, never drops a waker through its
/// function table. A waker drops through a function pointer, and a proof
/// checker resolves that pointer to every function of its signature: a
/// waker that held wakers made of the runtime's own types would drop
/// itself without bound in a proof. A std waker is made from a target only
/// at the edge ([`waker`](Self::waker)), and a task's own waker, which the
/// task system made, is the one std waker a target holds.
#[derive(Clone)]
pub enum WakeTarget {
    /// A stack: noted as woken, and the task that runs it woken.
    Stack(Arc<StackWake>),
    /// A child of a stack: queued to be visited by each router around it,
    /// innermost first, and then its stack woken.
    Child(Arc<ChildWake>),
    /// A task that waits on a budget itself, with the waker its context
    /// gave it.
    Task(Waker),
}

impl WakeTarget {
    /// Wakes it.
    pub fn wake(&self) {
        match self {
            WakeTarget::Stack(stack) => StackWake::wake(stack),
            WakeTarget::Child(child) => ChildWake::wake(child),
            WakeTarget::Task(task) => task.wake_by_ref(),
        }
    }

    /// A std waker that wakes it, for the task system. Made from the same
    /// target, it is the same waker ([`Waker::will_wake`]).
    pub fn waker(&self) -> Waker {
        match self {
            WakeTarget::Stack(stack) => Waker::from(stack.clone()),
            WakeTarget::Child(child) => Waker::from(child.clone()),
            WakeTarget::Task(task) => task.clone(),
        }
    }
}

/// A stack's wake: it notes that the stack should run, and wakes the task
/// that runs it, once a runner has said which task that is.
pub struct StackWake {
    /// Woken since the runner last [cleared](Self::clear) it.
    woken: AtomicBool,
    /// The task that runs the stack, as its runner last said.
    task: Mutex<Option<Waker>>,
}

impl StackWake {
    /// Not woken, with no task yet.
    pub fn new() -> StackWake {
        StackWake {
            woken: AtomicBool::new(false),
            task: Mutex::new(None),
        }
    }

    /// Notes the stack as woken and wakes its task.
    pub fn wake(&self) {
        self.woken.store(true, Ordering::Release);
        let task = self.task.lock().clone();
        if let Some(task) = task {
            task.wake();
        }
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

    /// `task` runs the stack from now on.
    pub fn set_task(&self, task: &Waker) {
        *self.task.lock() = Some(task.clone());
    }
}

/// Made into a std waker at the edge: a layer's `Env::waker`.
impl Default for StackWake {
    fn default() -> StackWake {
        StackWake::new()
    }
}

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
    visits: Box<[Arc<Visit>]>,
    stack: Option<Arc<StackWake>>,
}

impl ChildWake {
    /// The wake of a child at `visit` whose router is the top of a stack
    /// that `stack` wakes, or of no stack, outside a runner.
    pub fn new(visit: Arc<Visit>, stack: Option<Arc<StackWake>>) -> ChildWake {
        ChildWake {
            visits: Box::new([visit]),
            stack,
        }
    }

    /// The wake of a child at `visit` whose router runs as the child that
    /// `around` wakes.
    pub fn within(visit: Arc<Visit>, around: &ChildWake) -> ChildWake {
        let visits = std::iter::once(visit)
            .chain(around.visits.iter().cloned())
            .collect();
        ChildWake {
            visits,
            stack: around.stack.clone(),
        }
    }

    /// Queues the child, then each child around it, then wakes the stack.
    pub fn wake(&self) {
        for visit in &self.visits {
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
        let stack = Arc::new(StackWake::new());
        WakeTarget::Stack(stack.clone()).wake();
        assert!(stack.woken());
        stack.clear();
        assert!(!stack.woken());
        stack.set_task(&Waker::from(runner.clone()));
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
        let stack = Arc::new(StackWake::new());
        stack.set_task(&Waker::from(runner.clone()));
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
        let stack = Arc::new(StackWake::new());
        stack.set_task(&Waker::from(runner.clone()));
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
        let stack = Arc::new(StackWake::new());
        stack.set_task(&Waker::from(runner.clone()));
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

    /// A target's std waker is the same waker each time it is made, so a
    /// task that keeps one sees it unchanged.
    #[test]
    fn a_targets_waker_is_the_same_each_time() {
        let stack = WakeTarget::Stack(Arc::new(StackWake::new()));
        assert!(stack.waker().will_wake(&stack.waker()));
        let other = WakeTarget::Stack(Arc::new(StackWake::new()));
        assert!(!stack.waker().will_wake(&other.waker()));
    }
}
