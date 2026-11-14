use super::carrier::CreditLease;
use super::charged::charge_places;
use super::env::Wakes;
use std::cell::OnceCell;
use std::collections::VecDeque;
use std::sync::{
    Arc,
    atomic::{AtomicBool, AtomicU64, Ordering},
};
use std::task::Wake;

use fictionet::stdlib::layer::{
    Admit, Audit, Budget, Charge, ChargedDeque, Child, ChildId, Closing, CommandOf, Credited, Env,
    EventOf, Held, Layer, Mux, MuxCommand, MuxEvent, Nest, NotAfterNow, OwnedWork, Port, Refusals,
    Refused, Top, Waiter, WakeTarget, WorkOwner,
};
use fictionet_buf::{ChildWake, Visit, Visits};
use slab::Slab;

/// How many commands wait for the mux, and how many of those places only
/// connection control and credit may use.
const QUEUE: usize = 64;
const RESERVE: usize = 8;
const MAX_CHILDREN: usize = 4096;
/// The child places a router reserves with its queues and keeps once no
/// child is open.
const FLOOR: usize = 4;
type ChildFactory<B, O> = dyn FnMut(ChildId, O, &Budget) -> Option<B> + Send;
type ChildBudget<O> = dyn FnMut(ChildId, &O, &Budget) -> Budget + Send;

/// One `B` on each child of a multiplexed connection, with the
/// connection's control port `K` passed up.
///
/// Put it on a mux with a [`Chain`](super::Chain): gRPC with its
/// application on each HTTP/2 stream is
/// `Chain<Http2, Children<Chain<Grpc, App>, Control>>`. A layer that needs
/// a child's port cannot be put on a bare byte stream, because `Children`
/// needs a [`Mux`] below it:
///
/// ```compile_fail,E0271
/// # use fictionet::stdlib::layer::*;
/// # use core::marker::PhantomData;
/// # struct Probe<L, U>(PhantomData<(L, U)>);
/// # impl<L: Port, U: Port> Layer for Probe<L, U> {
/// #     type Lower = L; type Upper = U; type Report = (); type Timer = ();
/// #     type Work = (); type Done = (); type Error = ();
/// #     fn on_event(&mut self, _: &mut Env<'_, ()>, e: EventOf<L>) -> Result<Admit<EventOf<L>>, ()> { Ok(Admit::Blocked(e)) }
/// #     fn on_command(&mut self, _: &mut Env<'_, ()>, c: CommandOf<U>) -> Result<Admit<CommandOf<U>>, ()> { Ok(Admit::Blocked(c)) }
/// #     fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<CommandOf<L>> { None }
/// #     fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<U>> { None }
/// # }
/// # struct Call; struct Reply;
/// type Calls = Messages<Call, Reply>;
/// // An application on each child, put on a byte stream instead of a mux.
/// type Wrong = Chain<Probe<Top, ByteStream>, Children<Probe<Calls, Top>, Top>>;
/// fn build(stack: Wrong) {}
/// ```
///
/// On a mux whose children carry that port, it compiles:
///
/// ```
/// # use fictionet::stdlib::layer::*;
/// # use core::marker::PhantomData;
/// # struct Probe<L, U>(PhantomData<(L, U)>);
/// # impl<L: Port, U: Port> Layer for Probe<L, U> {
/// #     type Lower = L; type Upper = U; type Report = (); type Timer = ();
/// #     type Work = (); type Done = (); type Error = ();
/// #     fn on_event(&mut self, _: &mut Env<'_, ()>, e: EventOf<L>) -> Result<Admit<EventOf<L>>, ()> { Ok(Admit::Blocked(e)) }
/// #     fn on_command(&mut self, _: &mut Env<'_, ()>, c: CommandOf<U>) -> Result<Admit<CommandOf<U>>, ()> { Ok(Admit::Blocked(c)) }
/// #     fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<CommandOf<L>> { None }
/// #     fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<U>> { None }
/// # }
/// # struct Call; struct Reply;
/// type Calls = Messages<Call, Reply>;
/// type Right = Chain<Probe<Top, Mux<Calls, Top>>, Children<Probe<Calls, Top>, Top>>;
/// fn build(stack: Right) {}
/// ```
///
/// Each child's layer is made when the child opens and dropped, with its
/// timers and work, when the child closes. Its timers and work are keyed by
/// its [`ChildId`], so a result for a closed child reaches nothing, even if
/// a new child has its slot. A child that fails is closed and reported
/// ([`ChildReport::Failed`]), as is a child that arms a timer for a time
/// not later than now ([`ChildReport::Timer`]). Its siblings go on. A
/// child's timers are the stack's, named by its id ([`Nest`]), and are
/// disarmed when it closes.
///
/// Every child gets `window` credit units for its events. A child that stops
/// reading holds at most `window` units plus bounded item and completion
/// slots. A child's commands wait in a place of their own until the mux
/// grants credit for them, so a child the peer does
/// not read holds up nothing but itself.
///
/// A child's layer changes only when `Children` calls it, so the router
/// keeps three queues of children instead of looking at every child. A
/// child waits in the ready queue once it got an event, credit, a timer, a
/// work result or a wake from its work, or once its released payload
/// returned credit, and goes back to the end while its visits move or find
/// the mux's queue full. An advance visits the children ready when it
/// starts, in queue order, at most 64 of them. A child that was called
/// waits in the work queue until its layer has no work to hand over. At
/// most 4096 children can be configured. Byte
/// receive credit returns when its backing is released; atomic message
/// credit returns on admission, independently of memory.
///
/// The router's queues and its first few child places are charged to the
/// budget from its first step. Further places and each child's inbox are
/// charged as they grow, the places up to the limit and each inbox up to
/// its bound, and the further places go once no child is left. An opening
/// whose place or window the budget cannot hold now is refused for want of
/// memory ([`ChildReport::Refused`] with [`Closing::ResourceShortage`]),
/// and its siblings go on. Once open, a child is never closed for memory
/// (rule 9): each child asks through a [view](Budget::view) of its budget,
/// and when that refuses, a command waits in the child's outbox, and an
/// event goes back to the mux, until the budget frees and the child is
/// visited again. A charge larger than the child's whole limit waits the
/// same way: no release meets it, and the connection's idle limit ends
/// it.
///
/// The mux never waits for a child's reading. Credit bounds a child's
/// bytes, but not how many events it holds: many small pieces, completions
/// and ends cost nothing. Each child holds at most 64 events and one urgent
/// event. When an event finds its child's place full, the child is visited
/// at once to take what waits. A child that still takes nothing is
/// overloaded: it alone is refused and closed, its work cancelled, and the
/// event is dropped with it. So any child, however it reads, holds up
/// neither its siblings nor the connection's own traffic below and above.
/// Memory is the one wait: an event its budget cannot pay for now goes
/// back to the mux, and what the mux has behind it waits too, until that
/// budget frees.
#[derive(Audit)]
pub struct Children<B, K, O = ()>
where
    B: Layer<Upper = Top>,
    EventOf<B::Lower>: Credited,
    CommandOf<B::Lower>: Credited,
    K: Port,
{
    #[audit(skip)]
    make: Box<ChildFactory<B, O>>,
    #[audit(skip)]
    budget_for: Option<Box<ChildBudget<O>>>,
    close_finished: bool,
    /// Children to visit, linked through their own `links`.
    ready: List,
    /// Children whose layers may have work to hand over.
    work: List,
    limit: usize,
    window: u64,
    /// The children and the router's queues, with what pays for them.
    places: Places<B, K>,
    /// The rule an exploration broke, if any.
    #[cfg(feature = "explore")]
    #[audit(skip)]
    control: ChildrenControl,
}

/// One rule of [`Children`] broken, or none. Only builds with the
/// `explore` feature have it; every other build runs the rules as they are.
///
/// Each variant names the rule it breaks in the production code itself, at
/// the place the rule is kept. An exploration selects one with
/// [`Children::exploration_control`] and must then find the property the
/// rule keeps broken.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ChildrenControl {
    /// Every rule as it is.
    #[default]
    Correct,
    /// A terminal event, the mux's word that a child's carrier is over,
    /// goes to the child as any other event, and the child stays open.
    HandsClosedOn,
    /// A child closed by its mux is dropped without its work cancelled.
    KeepsWorkOfClosed,
    /// Reports an admission refusal with a different cause from its close.
    ChangesRefusalCause,
    /// Closes a live child when its memory cannot be admitted yet.
    ClosesOnMemory,
    /// Shares the selected budget's refusal record instead of a child view.
    SharesRefusalView,
    /// Forgets to register a visit's refused allocation for a release wake.
    ForgetsVisitWait,
    /// Forgets to register a refused incoming event for a release wake.
    ForgetsEventWait,
}

/// Synchronous router state. Child places are identified by their child ids,
/// so the slab's vacant places do not introduce allocation-history states.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ChildrenKey<F, B, T, E, C, D, U> {
    factory: F,
    close_finished: bool,
    ready: Vec<ChildId>,
    work: Vec<ChildId>,
    limit: usize,
    window: u64,
    kids: Vec<KidKey<B, T, E, C>>,
    order: Vec<ChildId>,
    woken_any: bool,
    woken: Vec<ChildId>,
    down: Vec<D>,
    up: Vec<U>,
    spares: Vec<SpareKey>,
    count: usize,
    capacities: [usize; 6],
    charge: Option<fictionet_buf::ChargeKey>,
    control: ChildrenControl,
}

#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct KidKey<B, T, E, C> {
    /// Its waker was made: it wraps the runner's, which the runner keys.
    waiter: bool,
    id: ChildId,
    handle: ChildId,
    owner: (bool, usize),
    urgent: Option<E>,
    layer: B,
    budget: fictionet_buf::BudgetKey,
    inbox: super::ChargedDequeKey<(E, bool)>,
    wake: WakeKey,
    timers: Vec<T>,
    window: fictionet_buf::ChargeKey,
    window_owners: usize,
    window_borrowers: usize,
    lent: bool,
    max_command: u64,
    granted: u64,
    owed: u64,
    credit: u64,
    outbox: Option<C>,
}
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct WakeKey {
    released: u64,
    calling: bool,
    woken: bool,
    closed: bool,
    /// Who holds the wake and its visit: a spare is renewed only when
    /// nothing else does.
    owners: usize,
    visit_owners: usize,
}

#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct SpareKey {
    wake: WakeKey,
    budget: fictionet_buf::BudgetKey,
    owner: (bool, usize),
    window: Option<(fictionet_buf::ChargeKey, usize, usize)>,
}

/// `wake`, of the child at `place` in `queue`, or of a spare with none.
#[cfg(feature = "explore")]
fn wake_key(wake: &Arc<ChildReach>, queue: &Arc<Visits>, place: Option<usize>) -> WakeKey {
    let (woken, closed) = wake.visit.exploration_key(queue, place);
    WakeKey {
        released: wake.released.load(Ordering::Acquire),
        calling: wake.calling.load(Ordering::Acquire),
        woken,
        closed,
        owners: Arc::strong_count(wake),
        visit_owners: Arc::strong_count(&wake.visit),
    }
}

#[cfg(feature = "explore")]
impl<B, K, O> Children<B, K, O>
where
    B: Layer<Upper = Top>,
    EventOf<B::Lower>: Credited,
    CommandOf<B::Lower>: Credited,
    K: Port,
{
    /// Captures a synchronous router and its factory's supplied semantic key.
    /// Custom budget factories and external task or memory wakers need a runner
    /// key and are rejected. Item projections share the caller's storage graph.
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    pub fn exploration_key<F, BK, T, E, C, D, U>(
        &self,
        storage: &mut fictionet_buf::Exploration,
        factory: F,
        mut layer: impl FnMut(&B, &mut fictionet_buf::Exploration) -> BK,
        mut timer: impl FnMut(&B::Timer) -> T,
        mut event: impl FnMut(&EventOf<B::Lower>, &mut fictionet_buf::Exploration) -> E,
        mut command: impl FnMut(&CommandOf<B::Lower>, &mut fictionet_buf::Exploration) -> C,
        mut down: impl FnMut(&MuxCommand<B::Lower, K>, &mut fictionet_buf::Exploration) -> D,
        mut up: impl FnMut(&EventOf<K>, &mut fictionet_buf::Exploration) -> U,
    ) -> ChildrenKey<F, BK, T, E, C, D, U> {
        assert!(
            self.budget_for.is_none(),
            "custom budget factories need a key"
        );
        let places = &self.places;
        let id = |key: usize| places.kids[key].id;
        let list = |list: &List| {
            let mut result = Vec::new();
            let mut next = list.head;
            while let Some(key) = next {
                result.push(id(key));
                next = places.kids[key].links[list.which].next;
            }
            assert_eq!(result.len(), list.len);
            assert_eq!(result.last().copied(), list.tail.map(id));
            result
        };
        let (woken_any, woken, woken_room) = places.woken.exploration_key();
        let mut kids: Vec<_> = places.kids.iter().collect();
        kids.sort_by_key(|(_, kid)| kid.id);
        ChildrenKey {
            factory,
            close_finished: self.close_finished,
            ready: list(&self.ready),
            work: list(&self.work),
            limit: self.limit,
            window: self.window,
            kids: kids
                .into_iter()
                .map(|(key, kid)| {
                    assert!(Arc::ptr_eq(&kid.waiter.child, &kid.wake));
                    KidKey {
                        waiter: kid.waiter.made.get().is_some(),
                        id: kid.id,
                        handle: kid.handle.id(),
                        owner: kid.owner.exploration_lifetime(),
                        urgent: kid.urgent.as_ref().map(|value| event(value, storage)),
                        layer: layer(&kid.layer, storage),
                        budget: storage.budget(&kid.budget),
                        inbox: kid
                            .inbox
                            .exploration_key(storage, |(value, credit), storage| {
                                (event(value, storage), *credit)
                            }),
                        wake: wake_key(&kid.wake, &places.woken, Some(key)),
                        timers: kid.timers.iter().map(&mut timer).collect(),
                        window: storage.charge(&kid.window),
                        window_owners: Arc::strong_count(&kid.window),
                        window_borrowers: Arc::weak_count(&kid.window),
                        lent: kid.lent,
                        max_command: kid.max_command,
                        granted: kid.granted,
                        owed: kid.owed,
                        credit: kid.credit,
                        outbox: kid.outbox.as_ref().map(|value| command(value, storage)),
                    }
                })
                .collect(),
            order: places.order.iter().map(|(id, _)| *id).collect(),
            woken_any,
            woken: woken.into_iter().map(id).collect(),
            down: places
                .down
                .iter()
                .map(|value| down(value, storage))
                .collect(),
            up: places.up.iter().map(|value| up(value, storage)).collect(),
            spares: places
                .spares
                .iter()
                .map(|spare| SpareKey {
                    wake: wake_key(&spare.wake, &places.woken, None),
                    budget: storage.budget(&spare.budget),
                    owner: spare.owner.exploration_lifetime(),
                    window: spare.window.as_ref().map(|window| {
                        (
                            storage.charge(window),
                            Arc::strong_count(window),
                            Arc::weak_count(window),
                        )
                    }),
                })
                .collect(),
            count: places.count,
            capacities: [
                places.kids.capacity(),
                places.order.capacity(),
                woken_room,
                places.down.capacity(),
                places.up.capacity(),
                places.spares.capacity(),
            ],
            charge: places.charge.as_ref().map(|charge| storage.charge(charge)),
            control: self.control,
        }
    }
}

/// The router's storage, paid for as one: its two queues, and for each
/// child place a place in every table, which are the children, their ids
/// in order, the wake queue, a closing place in the
/// command queue, and what a closed child leaves for the next ([`Spare`]).
/// The places grow only here, every table together or none: the growth is
/// charged first, as a charged queue grows, by doubling when the budget
/// has room and by as many places as it has room for when not. They go
/// back together too.
struct Places<B: Layer, K: Port> {
    /// The open children, each at a key that stays its own while it is open.
    kids: Slab<Kid<B>>,
    /// Their ids and keys, in id order.
    order: Vec<(ChildId, usize)>,
    /// The children something outside a call reached ([`ChildReach`]).
    woken: Arc<Visits>,
    /// Commands for the mux: [`QUEUE`] places, and one more for each child
    /// place, for the child's closing.
    down: VecDeque<MuxCommand<B::Lower, K>>,
    /// Control events for above.
    up: VecDeque<EventOf<K>>,
    /// What closed children left, at most one for each place no child
    /// fills, taken by the next children opened.
    spares: Vec<Spare>,
    /// The child places paid for, which every table holds.
    count: usize,
    /// What pays for the queues and the places: `None` until the first
    /// step paid for the queues and the first [`FLOOR`] places. Last, so
    /// it outlives everything it pays for.
    charge: Option<Charge>,
}

impl<B: Layer + Audit, K: Port> Audit for Places<B, K>
where
    EventOf<B::Lower>: Audit,
    CommandOf<B::Lower>: Audit,
    EventOf<K>: Audit,
    CommandOf<K>: Audit,
{
    fn audit(&self, held: &mut Held) {
        for (_, kid) in &self.kids {
            kid.audit(held);
        }
        self.woken.audit(held);
        self.down.audit(held);
        self.up.audit(held);
        self.spares.audit(held);
        self.charge.audit(held);
    }
}

impl<B: Layer, K: Port> Places<B, K> {
    /// Nothing paid for and nothing allocated.
    fn new() -> Self {
        Places {
            kids: Slab::new(),
            order: Vec::new(),
            woken: Arc::new(Visits::new()),
            down: VecDeque::new(),
            up: VecDeque::new(),
            spares: Vec::new(),
            count: 0,
            charge: None,
        }
    }

    /// The two queues' [`QUEUE`] places.
    fn queue_bytes() -> usize {
        QUEUE * (size_of::<MuxCommand<B::Lower, K>>() + size_of::<EventOf<K>>())
    }

    /// One child place: the child itself, a vacant place's next key
    /// included, its wake state and its visit, each with its two counts,
    /// its place in the wake queue, its id in order, its closing place in
    /// the command queue, and its place among the spares with what a
    /// child's other parts hold behind their counts: its budget's record,
    /// its work's lifetime and its receive window's charge.
    fn place_bytes() -> usize {
        let counted = |bytes: usize| 2 * size_of::<usize>() + bytes;
        size_of::<Kid<B>>()
            + size_of::<usize>()
            + counted(size_of::<ChildReach>())
            + counted(size_of::<Visit>())
            + size_of::<usize>()
            + size_of::<(ChildId, usize)>()
            + size_of::<MuxCommand<B::Lower, K>>()
            + size_of::<Spare>()
            + Budget::VIEW_BYTES
            + counted(size_of::<AtomicBool>())
            + counted(size_of::<Charge>())
    }

    /// Keeps what a closed child left for the next child opened, while a
    /// place no child fills has room for it. Within the places paid for,
    /// so nothing grows.
    fn keep(&mut self, spare: Spare) {
        if self.spares.len() < self.count - self.kids.len() {
            self.spares.push(spare);
        }
    }

    /// Pays for the queues and the first [`FLOOR`] places the first time
    /// anything arrives, then allocates them. Returns whether they are
    /// paid for. A refusal changes nothing: what arrived waits for memory
    /// (rule 9), and the refusal is the runner's to see, through `budget`.
    fn reserve(&mut self, budget: &Budget) -> bool {
        if self.charge.is_some() {
            return true;
        }
        let Some(charge) = budget.charge(Self::place_bytes() * FLOOR + Self::queue_bytes()) else {
            return false;
        };
        self.charge = Some(charge);
        self.up = VecDeque::with_capacity(QUEUE);
        self.grow_to(FLOOR);
        true
    }

    /// Makes a place for one more child, at most `limit`. Returns whether
    /// there is one.
    fn make_room(&mut self, limit: usize) -> bool {
        if self.kids.len() < self.count {
            return true;
        }
        let Some(charge) = &mut self.charge else {
            return false;
        };
        let wanted = self.kids.len() + 1;
        // Each table moves to a larger allocation, one at a time, its old
        // one live beside the new until it has: at most what the places
        // are charged now, charged again for that moment.
        let moving = charge.bytes();
        let Some((more, moving)) = charge_places(
            charge,
            self.count,
            wanted,
            limit,
            Self::place_bytes(),
            moving,
        ) else {
            return false;
        };
        self.grow_to(self.count + more);
        drop(moving);
        true
    }

    /// Every table holds `count` places, which are paid for.
    fn grow_to(&mut self, count: usize) {
        self.kids.reserve_exact(count - self.kids.len());
        self.order.reserve_exact(count - self.order.len());
        // Only open children wait in the wake queue, fewer than `count`.
        self.woken.reserve(count);
        self.down.reserve_exact(QUEUE + count - self.down.len());
        self.spares.reserve_exact(count - self.spares.len());
        self.count = count;
    }

    /// With no children, the places past the first [`FLOOR`] go, so an
    /// idle connection holds the same whatever it held before: its queues
    /// and those places, so one with a few children at a time never gives
    /// places back to take them again. Closing commands still queued keep
    /// their places until the mux takes them. The tables move to smaller
    /// allocations, so this waits for a moment the budget has room for
    /// both.
    fn release(&mut self) {
        let count = FLOOR.max(self.down.len().saturating_sub(QUEUE));
        if !self.kids.is_empty() || count >= self.count {
            return;
        }
        let Some(charge) = &mut self.charge else {
            return;
        };
        // Each table is made anew before the old one goes, and the command
        // queue and the spares move to smaller allocations: the new tables
        // are charged for that moment, and with no room for them now, the
        // places stay.
        let Some(moving) = charge
            .budget()
            .try_charge(Self::queue_bytes() + count * Self::place_bytes())
        else {
            return;
        };
        self.kids = Slab::with_capacity(count);
        self.order = Vec::with_capacity(count);
        // Closed children left the wake queue, so it is empty.
        self.woken.reset(count);
        self.down.shrink_to(QUEUE + count);
        let mut spares = Vec::with_capacity(count);
        spares.extend(self.spares.drain(..).take(count));
        self.spares = spares;
        self.count = count;
        charge.shrink_to(Self::queue_bytes() + count * Self::place_bytes());
        drop(moving);
    }
}

/// A child's place in one of the router's lists.
#[derive(Clone, Copy, Default, Audit)]
struct Link {
    prev: Option<usize>,
    next: Option<usize>,
    linked: bool,
}

/// A first-in, first-out list of children, linked through the children:
/// `ready` through their first link, `work` through their second.
#[derive(Audit)]
struct List {
    which: usize,
    head: Option<usize>,
    tail: Option<usize>,
    len: usize,
}

impl List {
    const READY: usize = 0;
    const WORK: usize = 1;

    fn new(which: usize) -> List {
        List {
            which,
            head: None,
            tail: None,
            len: 0,
        }
    }

    /// Puts child `key` at the end, unless it is in the list.
    fn push<B: Layer>(&mut self, kids: &mut Slab<Kid<B>>, key: usize) {
        if kids[key].links[self.which].linked {
            return;
        }
        kids[key].links[self.which] = Link {
            prev: self.tail,
            next: None,
            linked: true,
        };
        match self.tail {
            Some(tail) => kids[tail].links[self.which].next = Some(key),
            None => self.head = Some(key),
        }
        self.tail = Some(key);
        self.len += 1;
    }

    /// Takes child `key` out, if it is in the list.
    fn unlink<B: Layer>(&mut self, kids: &mut Slab<Kid<B>>, key: usize) {
        let link = kids[key].links[self.which];
        if !link.linked {
            return;
        }
        match link.prev {
            Some(prev) => kids[prev].links[self.which].next = link.next,
            None => self.head = link.next,
        }
        match link.next {
            Some(next) => kids[next].links[self.which].prev = link.prev,
            None => self.tail = link.prev,
        }
        kids[key].links[self.which] = Link::default();
        self.len -= 1;
    }

    fn pop<B: Layer>(&mut self, kids: &mut Slab<Kid<B>>) -> Option<usize> {
        let key = self.head?;
        self.unlink(kids, key);
        Some(key)
    }
}

#[derive(Audit)]
struct Kid<B: Layer> {
    id: ChildId,
    handle: Child,
    owner: WorkOwner,
    urgent: Option<EventOf<B::Lower>>,
    layer: B,
    budget: Budget,
    /// Events the mux sent within credit that the layer has not taken.
    inbox: ChargedDeque<(EventOf<B::Lower>, bool)>,
    wake: Arc<ChildReach>,
    /// Its waker ([`within`]): what its calls get, and what waits on its
    /// budget after a charge of its was refused.
    waiter: ChildWaker,
    /// Its places in the ready and work lists.
    links: [Link; 2],
    /// The names of the timers it asked to arm and has not disarmed, or
    /// seen fire: what closing it disarms. Names are fixed protocol
    /// identifiers, a handful per layer, and hold no charge.
    #[audit(skip)]
    timers: Vec<B::Timer>,
    /// What pays for the memory of the bytes in its receive window, shared
    /// by every chunk that waits in it.
    window: Arc<Charge>,
    /// The window went to the mux with the first credit.
    lent: bool,
    max_command: u64,
    /// Credit the mux may still use for this child's events.
    granted: u64,
    /// Credit of events the layer took, not yet granted again.
    owed: u64,
    /// Credit the mux granted for this child's commands.
    credit: u64,
    /// A command of the layer's that waits for credit.
    outbox: Option<CommandOf<B::Lower>>,
}

/// What a closed child leaves for the next child opened, so that opening
/// a child allocates nothing once children have come and gone: the state
/// its wakes go through, its budget's record of refusals, its work's
/// lifetime, and the place of its receive window. The next child uses
/// each part again only if nothing else holds it then: a part something
/// still holds (a waker the closed child's work kept, a lease of its
/// credit, a charge made through its view) stays that holder's, and the
/// new child gets a new one, so nothing of a closed child's reaches the
/// next. None of it holds memory of the budget's, so an idle router holds
/// what it held before its first child.
#[derive(Audit)]
struct Spare {
    wake: Arc<ChildReach>,
    /// The closed child's view of its budget.
    budget: Budget,
    /// Cancelled when its child closed.
    owner: WorkOwner,
    /// Kept only if nothing else held it when its child closed, its charge
    /// given back then: a window holds its child's bytes until the last
    /// chunk made in it goes, as ever, and never while it waits here.
    window: Option<Arc<Charge>>,
}

impl<B: Layer> Kid<B> {
    /// The child closed: its work's lifetime ends, and what can serve the
    /// next child is kept, a kept window holding a charge of nothing on
    /// `idle`, the router's own budget, in place of the child's. Only an
    /// exploration that breaks the rule passes `cancel` false.
    fn retire(self, idle: &Budget, cancel: bool) -> (Child, Spare) {
        let Kid {
            id: _,
            handle,
            owner,
            urgent,
            layer,
            budget,
            inbox,
            wake,
            waiter,
            links: _,
            timers: _,
            mut window,
            lent: _,
            max_command: _,
            granted: _,
            owed: _,
            credit: _,
            outbox,
        } = self;
        if cancel {
            owner.cancel();
        }
        // The rest of the child goes first, its layer and its chunks among
        // them, so a window nothing else holds after is the router's alone.
        drop((urgent, layer, inbox, waiter, outbox));
        let kept = match Arc::get_mut(&mut window) {
            Some(charge) => {
                *charge = Charge::nothing(idle);
                true
            }
            None => false,
        };
        let spare = Spare {
            wake,
            budget,
            owner,
            window: kept.then_some(window),
        };
        (handle, spare)
    }

    /// After calls into the child that began with its budget's refusals at
    /// `since`: if a charge was refused meanwhile, the child is visited
    /// again once its budget has room for it (rule 9). The child asks
    /// through a view of its own, which the runner above does not read,
    /// so the router waits on it for the child, with the waiter made from
    /// `around`, what the child runs in.
    fn wake_when_freed(&mut self, since: Refusals, around: Wakes<'_>) {
        if self.budget.refused_since(since) {
            let waiter = self.waiter.waiter(&around);
            self.budget.wake_when_freed(waiter, since);
        }
    }
}

/// What reaches a child from outside `Children`'s calls into it: receive
/// credit returned by payload released elsewhere, wakes from its work,
/// which may share state with its layer (a tunnel's connection does), and
/// wakes of the [`Env::waker`] its calls get. Each gets the child visited
/// at the next advance.
#[derive(Audit)]
pub(crate) struct ChildReach {
    released: AtomicU64,
    /// `Children` is calling the child and collects what it releases.
    calling: AtomicBool,
    /// The child's place in `Children`'s queue of children to visit.
    visit: Arc<Visit>,
}

impl ChildReach {
    fn new(key: usize, queue: Arc<Visits>) -> ChildReach {
        ChildReach {
            released: AtomicU64::new(0),
            calling: AtomicBool::new(false),
            visit: Arc::new(Visit::new(key, queue)),
        }
    }

    /// `this`, a closed child's, made the wake state of a new child at
    /// `key`, as [`new`](Self::new) makes one, when nothing else holds it
    /// or its visit: no waker the closed child's work kept, no lease of its
    /// credit, no waiter of its budget. `None` while something holds it,
    /// which keeps it, so nothing of the closed child's ever reaches the
    /// new one.
    fn renewed(mut this: Arc<Self>, key: usize) -> Option<Arc<Self>> {
        let wake = Arc::get_mut(&mut this)?;
        Arc::get_mut(&mut wake.visit)?.renew(key);
        *wake.released.get_mut() = 0;
        *wake.calling.get_mut() = false;
        Some(this)
    }

    // A release is never lost. Every call ends by clearing `calling` and is
    // followed by a visit, which clears it before taking `released` with a
    // read-modify-write. A release whose add comes after that take reads
    // from it, so it sees `calling` cleared, or set again by a later visit
    // whose own take collects it; an add before the take is collected by it.
    // Outside those calls the release queues the child and wakes what it
    // runs in, so the credit is collected on the next run.

    /// Payload holding `units` of receive credit was released. `around` is
    /// what the child runs in, if anything.
    pub(crate) fn release(self: &Arc<Self>, units: u64, around: Option<&WakeTarget>) {
        self.released.fetch_add(units, Ordering::AcqRel);
        if !self.calling.load(Ordering::Acquire) {
            self.wake_by_ref();
            if let Some(around) = around {
                around.wake();
            }
        }
    }

    /// Queues the child, unless it waits in the queue already or closed.
    pub(super) fn notify(&self) {
        self.visit.notify();
    }

    /// The child closed: it leaves the queue, and later wakes queue nothing.
    fn close(&self) {
        self.visit.close();
    }

    /// `Children` starts calling the child: credit released meanwhile is
    /// collected after the calls instead of waking it.
    fn enter(&self) {
        self.calling.store(true, Ordering::Relaxed);
    }

    fn leave(&self) {
        self.calling.store(false, Ordering::Release);
    }

    /// Brackets one call into the child. A visit follows it.
    fn call<T>(&self, call: impl FnOnce() -> T) -> T {
        self.enter();
        let result = call();
        self.leave();
        result
    }

    /// Ends a visit's calls and takes the credit released since the last
    /// visit.
    fn take_released(&self) -> u64 {
        self.leave();
        self.released.swap(0, Ordering::AcqRel)
    }
}

impl Wake for ChildReach {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.notify();
    }
}

/// A child's [`Env::waker`], and what its budget wakes when memory frees
/// after a charge of the child's was refused, one target for both: it
/// queues the child, then wakes what the child runs in. It is made the
/// first time a call asks for the waker or the child waits for memory, so
/// a child that does neither costs nothing for it, and then kept, so every
/// call gets the same waker and the budget sees a child that waits again
/// as the same waiter. It changes nothing in the child's wake, so it stays
/// good while the child is open.
#[derive(Audit)]
pub(super) struct ChildWaker {
    child: Arc<ChildReach>,
    made: OnceCell<Made>,
}

/// A child's wake target, and the budget's waiter for it.
#[derive(Audit)]
struct Made {
    wake: Arc<ChildWake>,
    waiter: Waiter,
}

impl ChildWaker {
    fn new(child: Arc<ChildReach>) -> ChildWaker {
        ChildWaker {
            child,
            made: OnceCell::new(),
        }
    }

    /// The child's wake, made now to wake what `around` wakes after the
    /// child if there is none yet.
    pub(super) fn wake(&self, around: &Wakes<'_>) -> &Arc<ChildWake> {
        &self.made(around).wake
    }

    /// The budget's waiter for the child's wake, made now as
    /// [`wake`](Self::wake) makes it.
    pub(super) fn waiter(&self, around: &Wakes<'_>) -> &Waiter {
        &self.made(around).waiter
    }

    fn made(&self, around: &Wakes<'_>) -> &Made {
        self.made.get_or_init(|| {
            let visit = self.child.visit.clone();
            let wake = Arc::new(match *around {
                Wakes::Stack(stack) => ChildWake::new(visit, stack.cloned()),
                Wakes::Child(outer, outer_around) => {
                    ChildWake::within(visit, outer.wake(outer_around))
                }
            });
            Made {
                waiter: Waiter::new(WakeTarget::Child(wake.clone())),
                wake,
            }
        })
    }
}

/// A child's work: its result goes back to the child, and a wake from it,
/// or its end without a result, gets the child visited.
#[derive(Audit)]
pub struct ChildWork<W> {
    id: ChildId,
    /// The work, until it is cancelled.
    pub(crate) work: Option<OwnedWork<W>>,
    pub(crate) wake: Arc<ChildReach>,
    pub(crate) finished: bool,
}

impl<W> ChildWork<W> {
    /// The child the work is for.
    pub fn id(&self) -> ChildId {
        self.id
    }

    /// Whether the child has closed.
    pub fn cancelled(&self) -> bool {
        self.work.as_ref().is_none_or(OwnedWork::cancelled)
    }
}

impl<W> Drop for ChildWork<W> {
    fn drop(&mut self) {
        if !self.finished {
            self.wake.notify();
        }
    }
}

/// What [`Children`] reports.
#[derive(Debug, PartialEq, Eq, Audit)]
pub enum ChildReport<E, X> {
    /// A child's layer reported this.
    Event(ChildId, E),
    /// A child's layer failed. The child was closed; its siblings go on.
    Failed(ChildId, #[audit(skip)] X),
    /// A child was not taken, or broke its limits once taken, and was
    /// closed at once for the cause given, the one its close carried.
    Refused(ChildId, Closing),
    /// A child's layer, or a part of it, armed a timer for a time not
    /// later than now ([`Env::arm`]). The child was closed as failed; its
    /// siblings go on.
    Timer {
        /// The child.
        id: ChildId,
        /// The type name of the layer that armed it.
        layer: &'static str,
        /// The time it asked for, and the time of its call.
        #[audit(skip)]
        refused: NotAfterNow,
    },
}

/// A child's timers among its router's: named by the child's id.
impl<Q> Nest<(ChildId, Q), Q> for ChildId {
    fn wrap(&self, timer: Q) -> (ChildId, Q) {
        (*self, timer)
    }

    fn unwrap<'t>(&self, (id, timer): &'t (ChildId, Q)) -> Option<&'t Q> {
        (id == self).then_some(timer)
    }
}

/// A child's place among its router's timers: named by the child's id,
/// keeping the names the child arms, so closing the child disarms them
/// without a look through every timer of the stack.
struct Named<'k, Q> {
    id: ChildId,
    names: &'k mut Vec<Q>,
}

impl<'k, Q> Named<'k, Q> {
    fn new(id: ChildId, names: &'k mut Vec<Q>) -> Named<'k, Q> {
        Named { id, names }
    }
}

impl<Q: Copy + Eq> Nest<(ChildId, Q), Q> for Named<'_, Q> {
    fn wrap(&self, timer: Q) -> (ChildId, Q) {
        (self.id, timer)
    }

    fn unwrap<'t>(&self, (id, timer): &'t (ChildId, Q)) -> Option<&'t Q> {
        (*id == self.id).then_some(timer)
    }

    fn armed(&mut self, timer: &Q) {
        if !self.names.contains(timer) {
            self.names.push(*timer);
        }
    }

    fn disarmed(&mut self, timer: &Q) {
        self.names.retain(|name| name != timer);
    }
}

/// The router's environment: its reports and its children's timers.
type RouterEnv<'e, B> =
    Env<'e, ChildReport<<B as Layer>::Report, <B as Layer>::Error>, (ChildId, <B as Layer>::Timer)>;

/// The mux sent a child more than the credit granted for it: a broken mux,
/// so the whole connection stops. Memory never stops it: what the budget
/// cannot hold now waits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Audit)]
pub enum Overrun {
    /// The mux exceeded granted carrier credit.
    Credit(ChildId),
}

impl core::fmt::Display for Overrun {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Credit(_) => "the mux sent a child more than its credit",
        })
    }
}

impl core::error::Error for Overrun {}

impl<B, K, O> Children<B, K, O>
where
    B: Layer<Upper = Top>,
    EventOf<B::Lower>: Credited,
    CommandOf<B::Lower>: Credited,
    K: Port,
{
    /// At most `limit` children at once, each with `window` credit units for
    /// its events and a layer from `make`. Returning `None` refuses this child.
    pub fn new(
        limit: usize,
        window: u64,
        make: impl FnMut(ChildId, O, &Budget) -> Option<B> + Send + 'static,
    ) -> Self {
        assert!(
            limit <= MAX_CHILDREN,
            "child limit exceeds the bounded router capacity"
        );
        Children {
            make: Box::new(make),
            budget_for: None,
            close_finished: false,
            ready: List::new(List::READY),
            work: List::new(List::WORK),
            limit,
            window,
            places: Places::new(),
            #[cfg(feature = "explore")]
            control: ChildrenControl::Correct,
        }
    }

    /// Breaks one rule of the router, for an exploration that must then
    /// find the property the rule keeps broken.
    #[cfg(feature = "explore")]
    pub fn exploration_control(&mut self, control: ChildrenControl) {
        self.control = control;
    }

    /// The credit the mux granted child `id` for its commands and the
    /// child has not used, while the child is open.
    #[cfg(feature = "explore")]
    pub fn exploration_command_credit(&self, id: ChildId) -> Option<u64> {
        Some(self.places.kids[self.key(id)?].credit)
    }

    /// Releases a child handle when its application is terminal and every
    /// command has drained. Enable this when the mux owns transport retirement
    /// independently of application lifetime. By default, the mux controls
    /// closure; finishing an application does not imply a reset of its carrier.
    pub fn close_finished(mut self) -> Self {
        self.close_finished = true;
        self
    }

    /// Chooses a child's budget before allocating its receive window or
    /// invoking its application factory. Siblings may share a budget (for
    /// example, one sandbox's connections) without sharing a lifetime.
    pub fn budgets(
        mut self,
        select: impl FnMut(ChildId, &O, &Budget) -> Budget + Send + 'static,
    ) -> Self {
        self.budget_for = Some(Box::new(select));
        self
    }

    /// The key of child `id`, while it is open.
    fn key(&self, id: ChildId) -> Option<usize> {
        let at = self
            .places
            .order
            .binary_search_by_key(&id, |(key, _)| *key)
            .ok()?;
        Some(self.places.order[at].1)
    }

    /// Takes child `id` out, with its timers.
    fn remove(&mut self, env: &mut RouterEnv<'_, B>, id: ChildId) -> Option<Kid<B>> {
        let at = self
            .places
            .order
            .binary_search_by_key(&id, |(key, _)| *key)
            .ok()?;
        let key = self.places.order.remove(at).1;
        self.ready.unlink(&mut self.places.kids, key);
        self.work.unlink(&mut self.places.kids, key);
        let mut kid = self.places.kids.remove(key);
        for name in kid.timers.drain(..) {
            env.disarm(&(id, name));
        }
        kid.wake.close();
        Some(kid)
    }

    /// Keeps what `kid`, which [`remove`](Self::remove) took out, leaves
    /// for the next child, and hands back its handle for its close. Its
    /// work is cancelled, unless `cancel` is false, which only an
    /// exploration that breaks the rule passes.
    fn retire(&mut self, kid: Kid<B>, cancel: bool) -> Child {
        let idle = self
            .places
            .charge
            .as_ref()
            .expect("a child was opened, so the places are paid for")
            .budget()
            .clone();
        let (handle, spare) = kid.retire(&idle, cancel);
        self.places.keep(spare);
        handle
    }

    /// Takes child `id` out and retires it, handing back its handle.
    fn close(&mut self, env: &mut RouterEnv<'_, B>, id: ChildId) -> Option<Child> {
        let key = self.key(id)?;
        let kid = &mut self.places.kids[key];
        env.scoped_child(
            &kid.budget,
            &kid.waiter,
            &mut kid.layer,
            move |e| ChildReport::Event(id, e),
            Named::new(id, &mut kid.timers),
            |layer, env| layer.cancel(env),
        );
        let kid = self.remove(env, id)?;
        Some(self.retire(kid, true))
    }

    /// Child `key` was called: its layer may have work, and with `ready` it
    /// needs a visit.
    fn called(&mut self, key: usize, ready: bool) {
        if ready {
            self.ready.push(&mut self.places.kids, key);
        }
        self.work.push(&mut self.places.kids, key);
    }

    /// After a call into child `id`, at `key`, that began with its budget's
    /// refusals at `since` and ended with `result`, and in which `refused`
    /// was the timer it armed for a time not later than now, if any: a
    /// child that failed or armed such a timer is closed and reported, and
    /// any other is readied, to be woken when memory frees if a charge of
    /// its was refused.
    fn after_call(
        &mut self,
        env: &mut RouterEnv<'_, B>,
        (id, key): (ChildId, usize),
        since: Refusals,
        result: Result<(), B::Error>,
        refused: Option<Refused>,
    ) {
        if let Err(e) = result {
            self.fail(env, id, ChildReport::Failed(id, e));
        } else if let Some(Refused { layer, refused }) = refused {
            self.fail(env, id, ChildReport::Timer { id, layer, refused });
        } else {
            self.places.kids[key].wake_when_freed(since, env.wakes());
            self.called(key, true);
        }
    }

    /// Readies the children something reached from outside a call, in id
    /// order, whatever order their wakes came in.
    fn collect_wakes(&mut self) {
        let Some(mut keys) = self.places.woken.take() else {
            return;
        };
        let kids = &mut self.places.kids;
        keys.sort_unstable_by_key(|&key| kids[key].id);
        for key in keys.drain(..) {
            // Reads the wake that queued it, and whatever came before it.
            kids[key].wake.visit.taken();
            self.ready.push(kids, key);
            self.work.push(kids, key);
        }
    }

    /// The layer of child `id`, while it is open.
    pub fn child(&self, id: ChildId) -> Option<&B> {
        self.key(id).map(|key| &self.places.kids[key].layer)
    }

    /// The open children, in order.
    pub fn ids(&self) -> impl Iterator<Item = ChildId> + '_ {
        self.places.order.iter().map(|(id, _)| *id)
    }

    /// Closes a failed child and reports `why`: its error, or the part of
    /// it that asked for a timer at a time not later than now.
    fn fail(
        &mut self,
        env: &mut RouterEnv<'_, B>,
        id: ChildId,
        why: ChildReport<B::Report, B::Error>,
    ) {
        if let Some(handle) = self.close(env, id) {
            // Closing is bounded by the mux's own limit on children: the
            // mux keeps the slot until it takes this command.
            self.places.down.push_back(handle.close(Closing::Failed));
            env.made_output();
            env.report(why);
        }
    }

    /// Closes a child that broke its limits, for the cause `why`, and
    /// reports it with that cause. Dropping it cancels its work.
    fn refuse(&mut self, env: &mut RouterEnv<'_, B>, id: ChildId, why: Closing) {
        if let Some(handle) = self.close(env, id) {
            self.places.down.push_back(handle.close(why));
            env.made_output();
            env.report(ChildReport::Refused(id, why));
        }
    }

    /// Whether child `id`'s place is full: its urgent place, or its inbox.
    fn full(&self, id: ChildId, urgent: bool) -> bool {
        self.key(id).is_some_and(|key| {
            let kid = &self.places.kids[key];
            if urgent {
                kid.urgent.is_some()
            } else {
                kid.inbox.len() >= QUEUE
            }
        })
    }

    /// One visit to child `key`: its internal work, one event in, one
    /// command out, and credit granted again. Returns whether anything
    /// moved. The child stays ready if something moved or if the mux's
    /// queue had no room for what it has to send, and returns that too.
    fn visit(&mut self, env: &mut RouterEnv<'_, B>, key: usize) -> (bool, bool) {
        self.ready.unlink(&mut self.places.kids, key);
        let since = self.places.kids[key].budget.refusals();
        let id = self.places.kids[key].id;
        // A timer the child arms for a time not later than now ends the
        // child, not the stack.
        let (visited, refused) = env.noted(|env| self.visit_kid(env, key));
        let Some((moved, waiting)) = visited else {
            return (true, false);
        };
        if let Some(Refused { layer, refused }) = refused {
            self.fail(env, id, ChildReport::Timer { id, layer, refused });
            return (true, false);
        }
        #[cfg(feature = "explore")]
        if self.control == ChildrenControl::ClosesOnMemory
            && self.places.kids[key].budget.refused_since(since)
        {
            self.refuse(env, id, Closing::Failed);
            return (true, false);
        }
        #[cfg(feature = "explore")]
        let register = self.control != ChildrenControl::ForgetsVisitWait;
        #[cfg(not(feature = "explore"))]
        let register = true;
        if register {
            self.places.kids[key].wake_when_freed(since, env.wakes());
        }
        self.called(key, moved || waiting);
        (moved, moved || waiting)
    }

    /// The visit itself: whether anything moved and whether the child waits
    /// for room in the mux's queue, or `None` if the child was closed.
    fn visit_kid(&mut self, env: &mut RouterEnv<'_, B>, key: usize) -> Option<(bool, bool)> {
        let kid = &mut self.places.kids[key];
        let id = kid.id;
        let report = move |e| ChildReport::Event(id, e);
        // Until `take_released` below. A closed child takes nothing more.
        kid.wake.enter();
        let mut moved = match env.scoped_child(
            &kid.budget,
            &kid.waiter,
            &mut kid.layer,
            report,
            Named::new(id, &mut kid.timers),
            |layer, env| layer.advance(env),
        ) {
            Ok(moved) => moved,
            Err(e) => {
                self.fail(env, id, ChildReport::Failed(id, e));
                return None;
            }
        };
        if let Some(event) = kid.urgent.take() {
            match env.scoped_child(
                &kid.budget,
                &kid.waiter,
                &mut kid.layer,
                report,
                Named::new(id, &mut kid.timers),
                |layer, env| layer.on_event(env, event),
            ) {
                Ok(Admit::Taken | Admit::Closed(_)) => {
                    env.took_input();
                    moved = true;
                }
                Ok(Admit::Blocked(event) | Admit::Partial(event)) => kid.urgent = Some(event),
                Err(e) => {
                    self.fail(env, id, ChildReport::Failed(id, e));
                    return None;
                }
            }
        }
        if let Some((event, retained)) = kid.inbox.pop_front() {
            let cost = event.credit();
            match env.scoped_child(
                &kid.budget,
                &kid.waiter,
                &mut kid.layer,
                report,
                Named::new(id, &mut kid.timers),
                |layer, env| layer.on_event(env, event),
            ) {
                Ok(Admit::Taken | Admit::Closed(_)) => {
                    if !retained {
                        kid.owed += cost;
                    }
                    env.took_input();
                    moved = true;
                }
                Ok(Admit::Partial(rest)) => {
                    if !retained {
                        kid.owed += cost - rest.credit().min(cost);
                    }
                    assert!(kid.inbox.push_front((rest, retained)).is_ok());
                    env.took_input();
                    moved = true;
                }
                Ok(Admit::Blocked(event)) => {
                    assert!(kid.inbox.push_front((event, retained)).is_ok());
                }
                Err(e) => {
                    self.fail(env, id, ChildReport::Failed(id, e));
                    return None;
                }
            }
        }
        if kid.outbox.is_none() {
            kid.outbox = env.scoped_child(
                &kid.budget,
                &kid.waiter,
                &mut kid.layer,
                report,
                Named::new(id, &mut kid.timers),
                |layer, env| layer.take_command(env),
            );
            if kid.outbox.is_some() {
                env.took_input();
                moved = true;
            }
        }
        let output_idle = kid.outbox.is_none();
        let mut waiting = false;
        if let Some(mut command) = kid.outbox.take() {
            if !command.splittable() && command.credit() > kid.max_command {
                self.refuse(env, id, Closing::Failed);
                return None;
            }
            if !command.reserve(&kid.budget) {
                // Its budget cannot pay for the command now: the command
                // waits in the outbox, and the child for memory
                // (`wake_when_freed`, after the visit).
                kid.outbox = Some(command);
            } else if self.places.down.len() < QUEUE - RESERVE {
                match command.admit_credit(kid.credit) {
                    Ok((prefix, rest)) => {
                        // A carrier that admits more than the credit it was
                        // given breaks its own type's contract, in every
                        // build: no peer input can cause it.
                        kid.credit = kid.credit.checked_sub(prefix.credit()).expect(
                            "Credited::admit_credit admitted a prefix larger than its units",
                        );
                        self.places.down.push_back(kid.handle.send(prefix));
                        kid.outbox = rest;
                        env.made_output();
                        moved = true;
                    }
                    // Credit from the mux gets the child visited again.
                    Err(command) => kid.outbox = Some(command),
                }
            } else {
                kid.outbox = Some(command);
                waiting = true;
            }
        }
        kid.owed += kid.wake.take_released();
        if kid.owed > 0 {
            if self.places.down.len() < QUEUE {
                // The first credit lends the mux the window that pays for
                // every byte it lets come up, so the mux can make them in
                // it.
                let grant = if kid.lent {
                    kid.handle.grant(kid.owed)
                } else {
                    kid.lent = true;
                    kid.handle.lend_window(kid.owed, &kid.window)
                };
                self.places.down.push_back(grant);
                kid.granted += kid.owed;
                kid.owed = 0;
                env.made_output();
                moved = true;
            } else {
                waiting = true;
            }
        }
        if self.close_finished && output_idle && kid.layer.is_terminal() {
            if self.places.down.len() < QUEUE {
                let handle = self.close(env, id).expect("visited child");
                self.places.down.push_back(handle.close(Closing::Done));
                env.made_output();
                return None;
            }
            waiting = true;
        }
        Some((moved, waiting))
    }
}

impl<B, K, O> Layer for Children<B, K, O>
where
    B: Layer<Upper = Top>,
    EventOf<B::Lower>: Credited,
    CommandOf<B::Lower>: Credited,
    K: Port,
{
    type Lower = Mux<B::Lower, K, O>;
    type Upper = K;
    type Report = ChildReport<B::Report, B::Error>;
    type Timer = (ChildId, B::Timer);
    type Work = ChildWork<B::Work>;
    type Done = (ChildId, B::Done);
    type Error = Overrun;

    fn on_event(
        &mut self,
        env: &mut RouterEnv<'_, B>,
        event: MuxEvent<B::Lower, K, O>,
    ) -> Result<Admit<MuxEvent<B::Lower, K, O>>, Overrun> {
        if !self.places.reserve(env.budget()) {
            return Ok(Admit::Blocked(event));
        }
        match event {
            MuxEvent::Opened(child, opening, max_command) => {
                let id = child.id();
                if self.places.down.len() >= QUEUE {
                    return Ok(Admit::Blocked(MuxEvent::Opened(
                        child,
                        opening,
                        max_command,
                    )));
                }
                // A child past the limit, or one the application says no
                // to, is prohibited; one whose place or window the budget
                // cannot hold now is refused for want of memory. Either is
                // closed at once, its siblings and the connection
                // untouched.
                // The child asks through a view of its own, so what its
                // budget refuses is its own record, not a sibling's. What
                // a closed child left serves it where nothing else holds
                // it ([`Spare`]).
                let selected = match &mut self.budget_for {
                    Some(select) => select(id, &opening, env.budget()),
                    None => env.budget().clone(),
                };
                let (budget, kept_wake, owner, kept_window) = match self.places.spares.pop() {
                    Some(Spare {
                        wake,
                        budget,
                        owner,
                        window,
                    }) => (selected.view_in(budget), Some(wake), owner, window),
                    None => (selected.view(), None, WorkOwner::new(), None),
                };
                #[cfg(feature = "explore")]
                let budget = if self.control == ChildrenControl::SharesRefusalView {
                    selected.clone()
                } else {
                    budget
                };
                let reserved = if self.places.kids.len() >= self.limit {
                    Err(Closing::Prohibited)
                } else if !self.places.make_room(self.limit) {
                    Err(Closing::ResourceShortage)
                } else {
                    EventOf::<B::Lower>::receive_bytes(self.window)
                        .and_then(|bytes| budget.charge(bytes))
                        .ok_or(Closing::ResourceShortage)
                };
                let made = reserved.and_then(|window| {
                    let layer = (self.make)(id, opening, &budget).ok_or(Closing::Prohibited)?;
                    Ok((window, layer))
                });
                let (window, layer) = match made {
                    Ok(made) => made,
                    Err(why) => {
                        // Nothing of it went to a child, so it is kept as
                        // it was, for the next.
                        if let Some(wake) = kept_wake {
                            self.places.keep(Spare {
                                wake,
                                budget,
                                owner,
                                window: kept_window,
                            });
                        }
                        self.places.down.push_back(child.close(why));
                        #[cfg(feature = "explore")]
                        let why = if self.control == ChildrenControl::ChangesRefusalCause {
                            Closing::Prohibited
                        } else {
                            why
                        };
                        env.report(ChildReport::Refused(id, why));
                        return Ok(Admit::Taken);
                    }
                };
                // A kept window is the router's alone: no one could reach
                // it since its child closed.
                let window = match kept_window {
                    Some(mut kept) => match Arc::get_mut(&mut kept) {
                        Some(place) => {
                            *place = window;
                            kept
                        }
                        None => Arc::new(window),
                    },
                    None => Arc::new(window),
                };
                let mut owner = owner;
                owner.renew();
                assert!(env.fits_below(&layer), "composition is too deep");
                let place = self.places.kids.vacant_entry();
                let key = place.key();
                let wake = kept_wake
                    .and_then(|wake| ChildReach::renewed(wake, key))
                    .unwrap_or_else(|| Arc::new(ChildReach::new(key, self.places.woken.clone())));
                let waiter = ChildWaker::new(wake.clone());
                place.insert(Kid {
                    id,
                    handle: child,
                    links: [Link::default(); 2],
                    timers: Vec::new(),
                    layer,
                    inbox: ChargedDeque::new(&budget, QUEUE),
                    budget,
                    owner,
                    urgent: None,
                    wake,
                    waiter,
                    window,
                    max_command,
                    lent: false,
                    granted: 0,
                    owed: self.window,
                    credit: 0,
                    outbox: None,
                });
                let at = self
                    .places
                    .order
                    .binary_search_by_key(&id, |(key, _)| *key)
                    .unwrap_err();
                self.places.order.insert(at, (id, key));
                self.ready.push(&mut self.places.kids, key);
                self.work.push(&mut self.places.kids, key);
            }
            MuxEvent::Child(id, mut event) => {
                // Reset ends this lifetime immediately. Notify the child, then
                // discard its refused input, output, credit and work together.
                let terminal = event.terminal_reset();
                #[cfg(feature = "explore")]
                let terminal = terminal && self.control != ChildrenControl::HandsClosedOn;
                if terminal {
                    if let Some(mut kid) = self.remove(env, id) {
                        #[cfg(feature = "explore")]
                        let cancel = self.control != ChildrenControl::KeepsWorkOfClosed;
                        #[cfg(not(feature = "explore"))]
                        let cancel = true;
                        if cancel {
                            kid.owner.cancel();
                        }
                        // The child is gone: what it arms in its last call
                        // goes with it, and a timer it asks for at a time
                        // not later than now ends nothing else.
                        let (heard, _) = env.noted(|env| {
                            env.scoped_child(
                                &kid.budget,
                                &kid.waiter,
                                &mut kid.layer,
                                |event| ChildReport::Event(id, event),
                                Named::new(id, &mut kid.timers),
                                |layer, env| {
                                    let heard = layer.on_event(env, event);
                                    if cancel {
                                        layer.cancel(env);
                                    }
                                    heard
                                },
                            )
                        });
                        for name in kid.timers.drain(..) {
                            env.disarm(&(id, name));
                        }
                        if let Err(error) = heard {
                            env.report(ChildReport::Failed(id, error));
                        }
                        let handle = self.retire(kid, cancel);
                        self.places.down.push_back(handle.close(Closing::Done));
                    }
                    return Ok(Admit::Taken);
                }
                // A child already gone has nothing to deliver to.
                let Some(key) = self.key(id) else {
                    return Ok(Admit::Taken);
                };
                let cost = event.credit();
                if cost > self.places.kids[key].granted {
                    return Err(Overrun::Credit(id));
                }
                // A full place gets the child one visit to make room. A
                // child that makes none is overloaded and goes alone: the
                // event is never handed back to block the mux.
                let urgent = B::Lower::urgent(&event);
                if self.full(id, urgent) {
                    self.visit(env, key);
                    if self.full(id, urgent) {
                        self.refuse(env, id, Closing::Failed);
                    }
                }
                if let Some(key) = self.key(id) {
                    let kid = &mut self.places.kids[key];
                    if urgent {
                        kid.urgent = Some(event);
                    } else {
                        // Its place in the inbox and its payload are paid
                        // for first, both refusals changing nothing. The
                        // inbox has room for it, so only memory refuses:
                        // the event goes back to the mux and waits, the
                        // child with it, until its budget frees (rule 9).
                        let since = kid.budget.refusals();
                        if !kid.inbox.reserve(1) || !event.reserve_receive(&kid.budget, &kid.window)
                        {
                            #[cfg(feature = "explore")]
                            let register = self.control != ChildrenControl::ForgetsEventWait;
                            #[cfg(not(feature = "explore"))]
                            let register = true;
                            if register {
                                kid.wake_when_freed(since, env.wakes());
                            }
                            return Ok(Admit::Blocked(MuxEvent::Child(id, event)));
                        }
                        kid.granted -= cost;
                        // Credit the payload does not hold goes back when
                        // the child takes the event (`visit`).
                        let retained = cost > 0
                            && match event.retain_lease(CreditLease::new(
                                kid.wake.clone(),
                                env.wakes().target(),
                                cost,
                            )) {
                                Some(lease) => {
                                    lease.disarm();
                                    false
                                }
                                None => true,
                            };
                        assert!(
                            kid.inbox.push_back((event, retained)).is_ok(),
                            "the place was reserved"
                        );
                    }
                    self.ready.push(&mut self.places.kids, key);
                }
            }
            MuxEvent::Credit(id, units) => {
                if let Some(key) = self.key(id) {
                    let kid = &mut self.places.kids[key];
                    kid.credit = kid.credit.saturating_add(units);
                    self.ready.push(&mut self.places.kids, key);
                }
            }
            MuxEvent::Closed(id) => {
                // The mux closed it: its handle has nothing left to say.
                self.close(env, id);
            }
            MuxEvent::Control(event) => {
                if self.places.up.len() >= QUEUE {
                    return Ok(Admit::Blocked(MuxEvent::Control(event)));
                }
                self.places.up.push_back(event);
            }
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        env: &mut RouterEnv<'_, B>,
        command: CommandOf<K>,
    ) -> Result<Admit<CommandOf<K>>, Overrun> {
        if !self.places.reserve(env.budget()) || self.places.down.len() >= QUEUE {
            return Ok(Admit::Blocked(command));
        }
        self.places.down.push_back(MuxCommand::control(command));
        Ok(Admit::Taken)
    }

    /// The timer goes to the child that armed it. A child that has closed
    /// has none: its timers went with it.
    fn on_timer(
        &mut self,
        env: &mut RouterEnv<'_, B>,
        (id, timer): Self::Timer,
    ) -> Result<(), Overrun> {
        let Some(key) = self.key(id) else {
            return Ok(());
        };
        let kid = &mut self.places.kids[key];
        // The driver took the timer out to fire it.
        kid.timers.retain(|armed| *armed != timer);
        let since = kid.budget.refusals();
        // A timer the child arms for a time not later than now ends the
        // child, not the stack.
        let (result, refused) = env.noted(|env| {
            kid.wake.call(|| {
                env.scoped_child(
                    &kid.budget,
                    &kid.waiter,
                    &mut kid.layer,
                    move |e| ChildReport::Event(id, e),
                    Named::new(id, &mut kid.timers),
                    |layer, env| layer.on_timer(env, timer),
                )
            })
        });
        self.after_call(env, (id, key), since, result, refused);
        Ok(())
    }

    fn on_done(
        &mut self,
        env: &mut RouterEnv<'_, B>,
        (id, done): Self::Done,
    ) -> Result<(), Overrun> {
        let Some(key) = self.key(id) else {
            return Ok(());
        };
        let kid = &mut self.places.kids[key];
        let since = kid.budget.refusals();
        let (result, refused) = env.noted(|env| {
            kid.wake.call(|| {
                env.scoped_child(
                    &kid.budget,
                    &kid.waiter,
                    &mut kid.layer,
                    move |e| ChildReport::Event(id, e),
                    Named::new(id, &mut kid.timers),
                    |layer, env| layer.on_done(env, done),
                )
            })
        });
        self.after_call(env, (id, key), since, result, refused);
        Ok(())
    }

    fn advance(&mut self, env: &mut RouterEnv<'_, B>) -> Result<bool, Overrun> {
        // The queues are the router's fixed state: an idle connection holds
        // them from its first step. Until they are paid for, no child is
        // open, so nothing can move.
        if !self.places.reserve(env.budget()) {
            return Ok(false);
        }
        self.collect_wakes();
        // The children ready now, in list order, each once, until QUEUE of
        // them stayed ready. One that stays ready goes to the end and waits
        // for the next advance. A visit that leaves the child no longer
        // ready does not count, so a sweep with nothing moved stops only
        // at children that wait for room in the mux's queue, which output
        // taken below frees, and the advance reports a change only when a
        // child moved.
        let mut stayed = 0;
        let mut moved = false;
        for _ in 0..self.ready.len {
            if stayed == QUEUE {
                break;
            }
            let Some(key) = self.ready.head else {
                break;
            };
            let (visit_moved, stays) = self.visit(env, key);
            moved |= visit_moved;
            stayed += usize::from(stays);
        }
        self.places.release();
        Ok(moved)
    }

    fn cancel(&mut self, env: &mut RouterEnv<'_, B>) {
        while let Some((id, _)) = self.places.order.first().copied() {
            self.close(env, id);
        }
        self.places.down.clear();
        self.places.up.clear();
        self.places.release();
    }

    fn take_command(&mut self, _: &mut RouterEnv<'_, B>) -> Option<MuxCommand<B::Lower, K>> {
        self.places.down.pop_front()
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<K>> {
        self.places.up.pop_front()
    }

    fn take_work(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Self::Work> {
        while let Some(key) = self.work.pop(&mut self.places.kids) {
            let kid = &mut self.places.kids[key];
            let id = kid.id;
            let Some(work) = kid.wake.call(|| {
                env.scoped_child(
                    &kid.budget,
                    &kid.waiter,
                    &mut kid.layer,
                    move |e| ChildReport::Event(id, e),
                    Named::new(id, &mut kid.timers),
                    |layer, env| layer.take_work(env),
                )
            }) else {
                continue;
            };
            let work = ChildWork {
                id: kid.id,
                work: Some(kid.owner.own(work)),
                wake: kid.wake.clone(),
                finished: false,
            };
            // Handing work over can change the layer, as a session's idle
            // timer stops while its work runs. The child goes to the end of
            // the work list, behind its siblings.
            self.called(key, true);
            return Some(work);
        }
        None
    }

    fn report_bytes(report: &Self::Report) -> Option<usize> {
        match report {
            ChildReport::Event(_, event) => B::report_bytes(event),
            ChildReport::Refused(..) | ChildReport::Timer { .. } => Some(0),
            ChildReport::Failed(_, _) => None,
        }
    }

    fn depth(&self) -> usize {
        1 + self
            .places
            .kids
            .iter()
            .map(|(_, kid)| kid.layer.depth())
            .max()
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Seed;
    use crate::stdlib::layer::{
        ByteStream, Chunk, Direction, Driver, ObservedEvent, ObservedStream, Slots, StreamCommand,
        StreamEvent,
    };
    use bytes::Bytes;
    use fictionet::stdlib::layer::ScopeSource;
    use fictionet::sync::Mutex;
    use fictionet::time::Instant;
    use std::convert::Infallible;
    use std::task::Waker;

    #[derive(Default)]
    struct Reader {
        held: Option<Chunk>,
        writes: VecDeque<StreamCommand>,
        waiting: bool,
        ended: bool,
        completions: u64,
        work: bool,
        productive: bool,
        timer: bool,
        armed: bool,
        fired: Vec<Instant>,
        terminal: bool,
    }

    impl Layer for Reader {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn is_terminal(&self) -> bool {
            self.terminal
        }
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            match event {
                StreamEvent::Data(_) if self.waiting || self.held.is_some() => {
                    return Ok(Admit::Blocked(event));
                }
                StreamEvent::Data(chunk) => self.held = Some(chunk),
                StreamEvent::Written(n) => {
                    self.waiting = false;
                    self.completions += n;
                }
                StreamEvent::Ended => self.ended = true,
                StreamEvent::Reset => self.held = None,
            }
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            self.writes.pop_front().or_else(|| {
                self.productive
                    .then(|| StreamCommand::Write(Chunk::unpaid(vec![1])))
            })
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
            self.work.then_some(())
        }
        /// With `timer`, arms a timer a millisecond on whenever it has none.
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            if self.timer && !self.armed {
                self.armed = env
                    .arm((), env.now() + std::time::Duration::from_millis(1))
                    .is_ok();
            }
            Ok(false)
        }
        fn on_timer(&mut self, env: &mut Env<'_, ()>, (): ()) -> Result<(), Infallible> {
            self.fired.push(env.now());
            self.armed = false;
            Ok(())
        }
    }

    fn driver(
        mut make: impl FnMut(ChildId, &'static str, &Budget) -> Reader + Send + 'static,
    ) -> Driver<Children<Reader, Top, &'static str>> {
        Driver::new(
            Children::new(3, 8, move |id, opening, budget| {
                Some(make(id, opening, budget))
            }),
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::new(100_000),
            Instant::ZERO,
        )
    }

    /// A child that counts the observed bytes it takes.
    #[derive(Default)]
    struct Observe(usize);

    impl Layer for Observe {
        type Lower = ObservedStream;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            event: ObservedEvent,
        ) -> Result<Admit<ObservedEvent>, Infallible> {
            if let ObservedEvent::Data { bytes, .. } = event {
                self.0 += bytes.len();
            }
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<Infallible> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    fn observed_byte() -> ObservedEvent {
        ObservedEvent::Data {
            direction: Direction::Forward,
            bytes: Chunk::unpaid(vec![1]),
            sequence: 0,
            source: None,
        }
    }

    #[test]
    fn credit_returned_at_delivery_wakes_nothing_when_admitted() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = Driver::new(
            Children::<Observe, Top, ()>::new(1, 8, |_, (), _| Some(Observe::default())),
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let child = Slots::new(&ScopeSource::default(), 1).insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 0))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        // Observed data does not hold its credit: the mux returns it when
        // the child takes the event, so admitting it wakes nothing.
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Child(id, observed_byte()))
            })
            .unwrap();
        assert!(!driver.layer().places.woken.woken());
        assert!(driver.layer().places.woken.is_empty());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(driver.layer().child(id).unwrap().0, 1);
        assert!(matches!(
            world.enter(driver.now(), |room| driver.take_command(room)).unwrap().into_op(),
            super::super::MuxOp::Credit(found, 1) if found == id
        ));
    }

    /// An event whose payload the child's budget cannot pay for now goes
    /// back to the mux unchanged, and the child stays open: nothing is
    /// closed or reported. The release that makes room wakes the task, and
    /// the event, offered again, is taken once.
    #[test]
    fn an_uncharged_payload_that_does_not_fit_waits_with_its_child_open() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let budget = Budget::new(4096);
        let child_budget = budget.clone();
        let children = Children::<Observe, Top, ()>::new(2, 8, |_, (), _| Some(Observe::default()))
            .budgets(move |_, _, _| child_budget.clone());
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let task = Arc::new(Task::default());
        driver.set_waker(&Waker::from(task.clone()));
        let mut slots = Slots::new(&ScopeSource::default(), 2);
        let mut ids = Vec::new();
        for _ in 0..2 {
            let child = slots.insert(()).unwrap();
            ids.push(child.id());
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, (), 0))
                })
                .unwrap();
        }
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let payload = observed_byte;
        for id in &ids {
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Child(*id, payload()))
                })
                .unwrap();
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
        }
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        let taken = driver.layer().child(ids[0]).unwrap().0;
        let rest = budget.charge(budget.limit() - budget.used()).unwrap();
        let Ok(Admit::Blocked(back)) = world.enter(driver.now(), |room| {
            driver.deliver(room, MuxEvent::Child(ids[0], payload()))
        }) else {
            panic!("a payload its budget refuses goes back to the mux")
        };
        assert!(
            matches!(&back, MuxEvent::Child(id, ObservedEvent::Data { bytes, .. })
                if *id == ids[0] && bytes.len() == 1),
            "unchanged"
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(
            driver.layer().child(ids[0]).is_some(),
            "the child stays open"
        );
        assert!(
            std::iter::from_fn(|| world.enter(driver.now(), |room| driver.take_command(room)))
                .all(|command| !matches!(command.into_op(), super::super::MuxOp::Close(..))),
            "nothing is closed"
        );
        assert!(
            driver
                .observations()
                .drain()
                .all(|report| !matches!(report, ChildReport::Refused(..))),
            "nothing is refused"
        );
        assert_eq!(task.0.load(Ordering::Acquire), 0, "no memory freed yet");
        drop(rest);
        assert!(
            task.0.load(Ordering::Acquire) > 0,
            "the release wakes the task"
        );
        assert!(matches!(
            world.enter(driver.now(), |room| driver.deliver(room, back)),
            Ok(Admit::Taken)
        ));
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(driver.layer().child(ids[0]).unwrap().0, taken + 1);
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Child(ids[1], payload()))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(driver.layer().child(ids[1]).unwrap().0, 2);
    }

    /// Children closed or refused, each with its cause.
    type Causes = Vec<(ChildId, Closing)>;

    /// The closes a stack of children sent down, and the refusals it
    /// reported.
    fn closes_and_refusals(
        world: &mut crate::stdlib::layer::LayerWorld,
        driver: &mut Driver<Children<Observe, Top, ()>>,
    ) -> (Causes, Causes) {
        let closed =
            std::iter::from_fn(|| world.enter(driver.now(), |room| driver.take_command(room)))
                .filter_map(|command| match command.into_op() {
                    super::super::MuxOp::Close(id, why) => Some((id, why)),
                    _ => None,
                })
                .collect();
        let refused = driver
            .observations()
            .drain()
            .filter_map(|report| match report {
                ChildReport::Refused(id, why) => Some((id, why)),
                _ => None,
            })
            .collect();
        (closed, refused)
    }

    /// An event larger than its child's whole limit waits as any event
    /// the child cannot pay for now does: it goes back to the mux, the
    /// child stays open, and nothing is closed or reported. Its sibling
    /// goes on.
    #[test]
    fn an_event_past_its_childs_limit_waits_with_the_mux() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let budget = Budget::new(4096);
        let child_budget = budget.clone();
        // Credit for the event, so only memory stands in its way.
        let window = 4 * budget.limit() as u64;
        let children =
            Children::<Observe, Top, ()>::new(2, window, |_, (), _| Some(Observe::default()))
                .budgets(move |_, _, _| child_budget.clone());
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(94)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 2);
        let ids: Vec<_> = (0..2)
            .map(|_| {
                let child = slots.insert(()).unwrap();
                let id = child.id();
                let _ = world
                    .enter(driver.now(), |room| {
                        driver.deliver(room, MuxEvent::Opened(child, (), 0))
                    })
                    .unwrap();
                id
            })
            .collect();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let _ = closes_and_refusals(&mut world, &mut driver);
        let past = ObservedEvent::Data {
            direction: Direction::Forward,
            bytes: Chunk::unpaid(vec![1; 2 * budget.limit()]),
            sequence: 0,
            source: None,
        };
        assert!(
            matches!(
                world.enter(driver.now(), |room| driver.deliver(room, MuxEvent::Child(ids[0], past))),
                Ok(Admit::Blocked(MuxEvent::Child(id, _))) if id == ids[0]
            ),
            "the event waits with the mux"
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(
            driver.layer().child(ids[0]).map(|child| child.0),
            Some(0),
            "the child stays open and has taken nothing"
        );
        let (closed, refused) = closes_and_refusals(&mut world, &mut driver);
        assert!(closed.is_empty() && refused.is_empty());
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Child(ids[1], observed_byte()))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(driver.layer().child(ids[1]).unwrap().0, 1);
    }

    /// A command larger than its child's whole limit waits in the outbox
    /// as any command the child cannot pay for now does: the child stays
    /// open, nothing of the command goes down, nothing is closed or
    /// reported, and a sibling opens.
    #[test]
    fn a_command_past_its_childs_limit_waits_in_the_outbox() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let budget = Budget::new(4096);
        let child_budget = budget.clone();
        let limit = budget.limit();
        let mut driver = Driver::new(
            Children::<Reader, Top, ()>::new(2, 8, move |_, (), _| {
                Some(Reader {
                    writes: [StreamCommand::Write(Chunk::unpaid(vec![7; 2 * limit]))].into(),
                    ..Reader::default()
                })
            })
            .budgets(move |_, _, _| child_budget.clone()),
            fictionet::Stream::new(Seed::from_u64(95)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 2);
        let first = slots.insert(()).unwrap();
        let id = first.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(first, (), 64))
            })
            .unwrap();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Credit(id, 64))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(driver.layer().child(id).is_some(), "the child stays open");
        while let Some(command) = world.enter(driver.now(), |room| driver.take_command(room)) {
            match command.into_op() {
                super::super::MuxOp::Child(_, StreamCommand::Write(_)) => {
                    panic!("nothing unpaid goes down")
                }
                super::super::MuxOp::Close(gone, why) => {
                    panic!("{gone:?} is closed: {why:?}")
                }
                _ => {}
            }
        }
        assert!(
            !driver
                .observations()
                .drain()
                .any(|report| matches!(report, ChildReport::Refused(..))),
            "nothing is refused"
        );
        let second = slots.insert(()).unwrap();
        let sibling = second.id();
        assert!(matches!(
            world.enter(driver.now(), |room| driver
                .deliver(room, MuxEvent::Opened(second, (), 64))),
            Ok(Admit::Taken)
        ));
        assert!(driver.layer().child(sibling).is_some(), "a sibling opens");
    }

    #[test]
    fn terminal_children_drain_every_command_before_closing() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, _, _| Reader {
            terminal: true,
            writes: [
                StreamCommand::Write(Chunk::unpaid(b"first".to_vec())),
                StreamCommand::Write(Chunk::unpaid(b"last".to_vec())),
                StreamCommand::End,
            ]
            .into(),
            ..Reader::default()
        });
        driver.layer_mut().close_finished = true;
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Opened(child, "stream", 9)))
                .unwrap()
                .moved()
        );
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Credit(id, 9)))
                .unwrap()
                .moved()
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let mut bytes = Vec::new();
        let mut ended = false;
        let mut closed = false;
        world.enter(driver.now(), |room| {
            driver.send_below(room, |command| {
                match command.into_op() {
                    super::super::MuxOp::Child(_, StreamCommand::Write(chunk)) => {
                        assert!(!ended && !closed);
                        bytes.extend_from_slice(&chunk);
                    }
                    super::super::MuxOp::Child(_, StreamCommand::End) => ended = true,
                    super::super::MuxOp::Close(_, why) => {
                        assert_eq!(why, Closing::Done, "a finished child is done");
                        assert!(ended);
                        closed = true;
                    }
                    _ => {}
                }
                Admit::Taken
            })
        });
        assert_eq!(bytes, b"firstlast");
        assert!(closed);
    }

    #[test]
    fn child_budgets_are_selected_before_allocation_and_do_not_refuse_siblings() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let denied = Budget::new(0);
        let allowed = Budget::new(4096);
        let (empty, room) = (denied.clone(), allowed.clone());
        let children = Children::<Reader, Top, bool>::new(2, 8, |_, allowed, budget| {
            assert!(
                allowed,
                "a refused child must not construct its application"
            );
            assert!(
                budget.used() > 0,
                "receive storage is reserved before construction"
            );
            Some(Reader::default())
        })
        .budgets(move |_, allowed, _| {
            if *allowed {
                room.clone()
            } else {
                empty.clone()
            }
        });
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 2);
        let refused = slots.insert(()).unwrap();
        let accepted = slots.insert(()).unwrap();
        let (refused_id, accepted_id) = (refused.id(), accepted.id());
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Opened(refused, false, 8)))
                .unwrap()
                .moved()
        );
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Opened(accepted, true, 8)))
                .unwrap()
                .moved()
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(driver.layer().child(refused_id).is_none());
        assert!(driver.layer().child(accepted_id).is_some());
        assert_eq!(denied.used(), 0);
        assert!(allowed.used() > 0);
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Closed(accepted_id)))
                .unwrap()
                .moved()
        );
        assert_eq!(allowed.used(), 0);
    }

    #[test]
    fn stream_output_drains_through_a_smaller_credit_window() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, name, _| {
            assert_eq!(name, "stream");
            Reader {
                writes: VecDeque::from([StreamCommand::Write(Chunk::unpaid(Bytes::from_static(
                    b"abcdefgh",
                )))]),
                ..Reader::default()
            }
        });
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Opened(child, "stream", 1)))
                .unwrap()
                .moved()
        );
        let mut delivered = Vec::new();
        for _ in 0..8 {
            assert!(
                world
                    .enter(driver.now(), |room| driver
                        .deliver(room, MuxEvent::Credit(id, 1)))
                    .unwrap()
                    .moved()
            );
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            while let Some(command) = world.enter(driver.now(), |room| driver.take_command(room)) {
                if let super::super::MuxOp::Child(actual, StreamCommand::Write(bytes)) =
                    command.into_op()
                {
                    assert_eq!(actual, id);
                    assert_eq!(bytes.len(), 1);
                    delivered.extend_from_slice(&bytes);
                }
            }
        }
        assert_eq!(delivered, b"abcdefgh");
    }

    #[test]
    fn completion_passes_refused_data_but_eof_does_not() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, _, _| Reader {
            waiting: true,
            ..Reader::default()
        });
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, "stream", 8))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(
                    room,
                    MuxEvent::Child(
                        id,
                        StreamEvent::Data(Chunk::unpaid(Bytes::from_static(b"abc"))),
                    ),
                )
            })
            .unwrap();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Child(id, StreamEvent::Ended))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(!driver.layer().child(id).unwrap().ended);
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Child(id, StreamEvent::Written(3)))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let kid = driver.layer().child(id).unwrap();
        assert_eq!(kid.completions, 3);
        assert_eq!(kid.held.as_deref(), Some(&b"abc"[..]));
        assert!(kid.ended);
    }

    #[test]
    fn retained_input_holds_receive_credit_until_its_backing_is_released() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, _, _| Reader::default());
        let runner = Arc::new(Task::default());
        driver.set_waker(&Waker::from(runner.clone()));
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, "stream", 8))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(
                    room,
                    MuxEvent::Child(
                        id,
                        StreamEvent::Data(Chunk::unpaid(Bytes::from_static(b"abc"))),
                    ),
                )
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(
            world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_none()
        );
        let chunk = driver.layer_mut().places.kids[0].layer.held.take().unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(
            world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_none()
        );
        let before = runner.0.load(Ordering::Acquire);
        std::thread::spawn(move || drop(chunk)).join().unwrap();
        assert!(
            runner.0.load(Ordering::Acquire) > before,
            "returned credit must wake the runner"
        );
        assert!(driver.woken());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(matches!(
            world
                .enter(driver.now(), |room| driver.take_command(room))
                .unwrap()
                .into_op(),
            super::super::MuxOp::Credit(_, 3)
        ));
    }

    #[test]
    fn credit_released_during_a_call_is_collected_without_waking() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = Driver::new(
            Children::<Probe, Top, ()>::new(1, 8, |_, (), _| {
                Some(Probe {
                    refuse: false,
                    taken: 0,
                })
            }),
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let runner = Arc::new(Task::default());
        driver.set_waker(&Waker::from(runner.clone()));
        let child = Slots::new(&ScopeSource::default(), 1).insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 8))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        let before = runner.0.load(Ordering::Acquire);
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(
                    room,
                    MuxEvent::Child(id, StreamEvent::Data(Chunk::unpaid(vec![1]))),
                )
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(runner.0.load(Ordering::Acquire), before);
        assert!(!driver.woken());
        assert!(driver.layer().child(id).unwrap().taken > 0);
        assert!(matches!(
            world.enter(driver.now(), |room| driver.take_command(room)).unwrap().into_op(),
            super::super::MuxOp::Credit(found, 1) if found == id
        ));
    }

    #[test]
    fn editing_retained_input_returns_credit_only_after_the_last_piece() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        for shared in [false, true] {
            let mut driver = driver(|_, _, _| Reader::default());
            let mut slots = Slots::new(&ScopeSource::default(), 1);
            let child = slots.insert(()).unwrap();
            let id = child.id();
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, "stream", 8))
                })
                .unwrap();
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            while world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_some()
            {}
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(
                        room,
                        MuxEvent::Child(id, StreamEvent::Data(Chunk::unpaid(vec![1, 2, 3]))),
                    )
                })
                .unwrap();
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            let chunk = driver.layer_mut().places.kids[0].layer.held.take().unwrap();
            let mut original = Some(chunk);
            let mut edit = if shared {
                original.as_mut().unwrap().split_to(1)
            } else {
                original.take().unwrap()
            };
            let budget = Budget::new(16);
            edit.make_mut(&budget).unwrap()[0] = 9;
            if shared {
                drop(original.take());
            }
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            assert!(
                world
                    .enter(driver.now(), |room| driver.take_command(room))
                    .is_none()
            );
            drop(edit);
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            assert!(
                matches!(world.enter(driver.now(), |room| driver.take_command(room)).unwrap().into_op(),
                super::super::MuxOp::Credit(found, 3) if found == id)
            );
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            assert!(
                world
                    .enter(driver.now(), |room| driver.take_command(room))
                    .is_none()
            );
            assert_eq!(budget.used(), 0);
        }
    }

    /// Opens a child on `driver` that holds one piece of data, taken out of
    /// its layer and returned, with the commands its opening made taken.
    fn holding(
        world: &mut crate::stdlib::layer::LayerWorld,
        driver: &mut Driver<Children<Reader, Top, &'static str>>,
        slots: &mut Slots<()>,
    ) -> (ChildId, Chunk) {
        let child = slots.insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, "stream", 8))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(
                    room,
                    MuxEvent::Child(id, StreamEvent::Data(Chunk::unpaid(vec![1]))),
                )
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(
            world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_none()
        );
        let layer = driver.layer_mut();
        let key = layer.key(id).unwrap();
        (id, layer.places.kids[key].layer.held.take().unwrap())
    }

    /// A child whose state changes outside its calls: it keeps the waker
    /// its calls get, and writes once `go` is set.
    struct Waits {
        go: Arc<AtomicBool>,
        kept: Arc<Mutex<Option<Waker>>>,
        wrote: bool,
    }

    impl Layer for Waits {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            self.kept.lock().get_or_insert_with(|| env.waker());
            Ok(false)
        }
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            _: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<StreamCommand> {
            (self.go.load(Ordering::Acquire) && !self.wrote).then(|| {
                self.wrote = true;
                StreamCommand::Write(Chunk::unpaid(vec![1]))
            })
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// Counts the wakes of the task that runs the stack.
    #[derive(Default)]
    struct Task(AtomicU64);

    impl Wake for Task {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::AcqRel);
        }
    }

    #[test]
    fn a_child_woken_from_outside_its_calls_wakes_the_runner_and_is_visited() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let go = Arc::new(AtomicBool::new(false));
        let kept = Arc::new(Mutex::new(None));
        let (child_go, child_kept) = (go.clone(), kept.clone());
        let mut driver = Driver::new(
            Children::<Waits, Top, ()>::new(1, 8, move |_, (), _| {
                Some(Waits {
                    go: child_go.clone(),
                    kept: child_kept.clone(),
                    wrote: false,
                })
            }),
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let task = Arc::new(Task::default());
        driver.set_waker(&Waker::from(task.clone()));
        let child = Slots::new(&ScopeSource::default(), 1).insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 8))
            })
            .unwrap();
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Credit(id, 8)))
                .unwrap()
                .moved()
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(
            world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_none()
        );
        assert!(!driver.woken());
        // Another thread changes the child's state and wakes it.
        go.store(true, Ordering::Release);
        let waker = kept.lock().clone().expect("the child kept its waker");
        std::thread::spawn(move || waker.wake()).join().unwrap();
        assert_eq!(task.0.load(Ordering::Acquire), 1);
        assert!(driver.woken());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(!driver.woken());
        assert!(matches!(
            world.enter(driver.now(), |room| driver.take_command(room)).unwrap().into_op(),
            super::super::MuxOp::Child(found, StreamCommand::Write(_)) if found == id
        ));
    }

    /// A child that asks its budget for `want` bytes on each advance until
    /// it gets them (rule 9), and keeps the waker of each call.
    struct Hungry {
        want: usize,
        held: Option<Charge>,
        tries: usize,
        wakers: Vec<Waker>,
    }

    impl Layer for Hungry {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            self.wakers.push(env.waker());
            if self.held.is_some() {
                return Ok(false);
            }
            self.tries += 1;
            self.held = env.budget().charge(self.want);
            // A charge alone is no change.
            Ok(false)
        }
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            _: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<StreamCommand> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// A child charges a budget of its own, not the stack's, which the
    /// runner above waits on. When that budget refuses it, the router waits
    /// on it for the child, with the one waker the child has: the release
    /// that leaves room wakes the runner and gets the child visited, with
    /// no other event.
    #[test]
    fn a_child_refused_by_its_own_budget_is_visited_when_that_budget_frees() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let sandbox = Budget::new(4096);
        let child_budget = sandbox.clone();
        let want = 1024;
        let mut driver = Driver::new(
            Children::<Hungry, Top, ()>::new(1, 8, move |_, (), _| {
                Some(Hungry {
                    want,
                    held: None,
                    tries: 0,
                    wakers: Vec::new(),
                })
            })
            .budgets(move |_, _, _| child_budget.clone()),
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::unlimited(),
            Instant::ZERO,
        );
        let task = Arc::new(Task::default());
        driver.set_waker(&Waker::from(task.clone()));
        let woken = || task.0.load(Ordering::Acquire);
        let child = Slots::new(&ScopeSource::default(), 1).insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 8))
            })
            .unwrap();
        // The sandbox has less room than the child wants.
        let hog = sandbox
            .charge(sandbox.limit() - sandbox.used() - want + 1)
            .unwrap();
        // Rounds as a runner makes them, until nothing moves.
        let quiet = driver.refusals();
        for _ in 0..4 {
            let since = driver.refusals();
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            while world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_some()
            {}
            driver.wake_when_freed(since);
        }
        let tries = driver.layer().child(id).unwrap().tries;
        assert!(tries > 0 && driver.layer().child(id).unwrap().held.is_none());
        // The runner's own view saw no refusal: the child's wait is the
        // router's to wake.
        assert!(!driver.budget().refused_since(quiet));
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(
            driver.layer().child(id).unwrap().tries,
            tries,
            "a refused child waits"
        );
        assert_eq!(woken(), 0, "no memory freed yet");

        // Memory frees on the child's budget, not the stack's.
        drop(hog);
        assert_eq!(woken(), 1, "the release wakes the runner once");
        assert!(driver.woken());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let child = driver.layer().child(id).unwrap();
        assert!(child.tries > tries, "the child is visited again");
        assert!(child.held.is_some(), "and gets its memory");
        let first = &child.wakers[0];
        assert!(
            child.wakers.iter().all(|w| w.will_wake(first)),
            "every call gets the child's one waker"
        );
    }

    /// A command whose payload the child's budget cannot pay for now stays
    /// in the child's outbox, and the child stays open: nothing is closed
    /// or reported. The release that makes room wakes the task with no
    /// other event, and the command goes down once, unchanged.
    #[test]
    fn a_command_its_budget_refuses_waits_in_the_outbox_and_goes_once_memory_frees() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let sandbox = Budget::new(4096);
        let child_budget = sandbox.clone();
        let payload = b"waits for memory";
        let mut driver = Driver::new(
            Children::<Reader, Top, ()>::new(1, 8, move |_, (), _| {
                Some(Reader {
                    writes: [StreamCommand::Write(Chunk::unpaid(payload.to_vec()))].into(),
                    ..Reader::default()
                })
            })
            .budgets(move |_, _, _| child_budget.clone()),
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::unlimited(),
            Instant::ZERO,
        );
        let task = Arc::new(Task::default());
        driver.set_waker(&Waker::from(task.clone()));
        let woken = || task.0.load(Ordering::Acquire);
        let child = Slots::new(&ScopeSource::default(), 1).insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 64))
            })
            .unwrap();
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Credit(id, 64)))
                .unwrap()
                .moved()
        );
        let hog = sandbox.charge(sandbox.limit() - sandbox.used()).unwrap();
        /// Runs the stack and takes what it sends down: the bytes written.
        fn down(
            world: &mut crate::stdlib::layer::LayerWorld,
            driver: &mut Driver<Children<Reader, Top, ()>>,
            written: &mut Vec<u8>,
        ) {
            for _ in 0..4 {
                world.enter(driver.now(), |room| driver.run(room)).unwrap();
                while let Some(command) =
                    world.enter(driver.now(), |room| driver.take_command(room))
                {
                    match command.into_op() {
                        super::super::MuxOp::Child(_, StreamCommand::Write(chunk)) => {
                            written.extend_from_slice(&chunk)
                        }
                        super::super::MuxOp::Close(..) => panic!("the child was closed"),
                        _ => {}
                    }
                }
            }
        }
        let mut written = Vec::new();
        down(&mut world, &mut driver, &mut written);
        let layer = driver.layer();
        let key = layer.key(id).expect("the child stays open");
        assert!(layer.places.kids[key].outbox.is_some(), "the command waits");
        assert!(written.is_empty(), "nothing unpaid goes down");
        assert!(
            driver
                .observations()
                .drain()
                .all(|report| !matches!(report, ChildReport::Refused(..))),
            "nothing is refused"
        );
        assert_eq!(woken(), 0, "no memory freed yet");
        drop(hog);
        assert!(woken() > 0, "the release wakes the task");
        assert!(driver.woken());
        down(&mut world, &mut driver, &mut written);
        assert_eq!(written, payload, "the command goes down once, unchanged");
        let layer = driver.layer();
        assert!(layer.places.kids[layer.key(id).unwrap()].outbox.is_none());
    }

    #[test]
    fn children_woken_together_are_visited_in_id_order() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, _, _| Reader::default());
        let mut slots = Slots::new(&ScopeSource::default(), 3);
        let held: Vec<_> = (0..3)
            .map(|_| holding(&mut world, &mut driver, &mut slots))
            .collect();
        let ids: Vec<_> = held.iter().map(|(id, _)| *id).collect();
        // Released last child first, so their wakes come in reverse order.
        for (_, chunk) in held.into_iter().rev() {
            drop(chunk);
        }
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let mut credited = Vec::new();
        while let Some(command) = world.enter(driver.now(), |room| driver.take_command(room)) {
            if let super::super::MuxOp::Credit(id, 1) = command.into_op() {
                credited.push(id);
            }
        }
        assert_eq!(credited, ids);
    }

    #[test]
    fn a_closed_child_leaves_the_wake_queue_and_its_wakes_reach_no_later_child() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, _, _| Reader::default());
        let mut slots = Slots::new(&ScopeSource::default(), 3);
        // Woken, then closed before it was collected.
        let (queued, chunk) = holding(&mut world, &mut driver, &mut slots);
        drop(chunk);
        assert!(!driver.layer().places.woken.is_empty());
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Closed(queued))
            })
            .unwrap();
        assert!(driver.layer().places.woken.is_empty());
        // Closed, then woken: a later child has its place by then.
        let (closed, chunk) = holding(&mut world, &mut driver, &mut slots);
        let place = driver.layer().key(closed);
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Closed(closed))
            })
            .unwrap();
        let (later, later_chunk) = holding(&mut world, &mut driver, &mut slots);
        assert_eq!(driver.layer().key(later), place);
        drop(chunk);
        assert!(driver.layer().places.woken.is_empty());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(
            world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_none()
        );
        // The later child's own wake still reaches it.
        drop(later_chunk);
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(
            matches!(world.enter(driver.now(), |room| driver.take_command(room)).unwrap().into_op(),
            super::super::MuxOp::Credit(found, 1) if found == later)
        );
    }

    #[test]
    fn a_factory_refusal_returns_the_child_and_its_storage() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let budget = Budget::new(4096);
        let held = budget.clone();
        let children =
            Children::<Reader, Top, bool>::new(2, 8, |_, allowed, _| allowed.then(Reader::default))
                .budgets(move |_, _, _| held.clone());
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(91)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 2);
        let refused = slots.insert(()).unwrap();
        let id = refused.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(refused, false, 8))
            })
            .unwrap();
        assert!(driver.layer().child(id).is_none());
        assert_eq!(budget.used(), 0);
        assert!(
            matches!(world.enter(driver.now(), |room| driver.take_command(room)).unwrap().into_op(),
            super::super::MuxOp::Close(found, Closing::Prohibited) if found == id)
        );
        let accepted = slots.insert(()).unwrap();
        let id = accepted.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(accepted, true, 8))
            })
            .unwrap();
        assert!(driver.layer().child(id).is_some());
    }

    /// Opens [`FLOOR`] children, so the places are full, lets `squeeze`
    /// hold what it wants of the stack's budget and the children's, and
    /// opens one more, which the application allows or not. Returns the
    /// cause its close carried and the cause its report gave.
    fn refused_opening(
        limit: usize,
        allowed: bool,
        squeeze: impl FnOnce(&Budget, &Budget) -> Option<Charge>,
    ) -> (Closing, Closing) {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let kids = Budget::new(100_000);
        let held = kids.clone();
        let children = Children::<Reader, Top, bool>::new(limit, 8, |_, allowed, _| {
            allowed.then(Reader::default)
        })
        .budgets(move |_, _, _| held.clone());
        let stack = Budget::new(100_000);
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(97)),
            stack.clone(),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), FLOOR + 1);
        for _ in 0..FLOOR {
            let child = slots.insert(()).unwrap();
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, true, 8))
                })
                .unwrap();
        }
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        assert_eq!(driver.layer().ids().count(), FLOOR);
        let _held = squeeze(&stack, &kids);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        assert!(matches!(
            world.enter(driver.now(), |room| driver
                .deliver(room, MuxEvent::Opened(child, allowed, 8))),
            Ok(Admit::Taken)
        ));
        assert!(
            driver.layer().child(id).is_none(),
            "the opening was refused"
        );
        let closed =
            std::iter::from_fn(|| world.enter(driver.now(), |room| driver.take_command(room)))
                .find_map(|command| match command.into_op() {
                    super::super::MuxOp::Close(found, why) if found == id => Some(why),
                    _ => None,
                })
                .expect("the refused child is closed");
        let reported = driver
            .observations()
            .drain()
            .find_map(|report| match report {
                ChildReport::Refused(found, why) if found == id => Some(why),
                _ => None,
            })
            .expect("the refused child is reported");
        (closed, reported)
    }

    /// Each opening Children refuses reports the cause its close carries:
    /// one past the limit on children, or one the application says no to,
    /// is prohibited; one whose window or place the budget cannot hold now
    /// is refused for want of memory.
    #[test]
    fn a_refused_opening_reports_the_cause_its_close_carries() {
        let fill = |budget: &Budget| budget.charge(budget.limit() - budget.used());
        let cases = [
            (
                "count",
                refused_opening(FLOOR, true, |_, _| None),
                Closing::Prohibited,
            ),
            (
                "factory",
                refused_opening(8, false, |_, _| None),
                Closing::Prohibited,
            ),
            (
                "window",
                refused_opening(8, true, |_, kids| fill(kids)),
                Closing::ResourceShortage,
            ),
            (
                "places",
                refused_opening(8, true, |stack, _| fill(stack)),
                Closing::ResourceShortage,
            ),
        ];
        for (case, (closed, reported), cause) in cases {
            assert_eq!(
                closed, reported,
                "{case}: the report gives the close's cause"
            );
            assert_eq!(closed, cause, "{case}");
        }
    }

    #[test]
    fn empty_data_is_bounded_and_child_work_rotates_and_cancels() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, _, _| Reader {
            waiting: true,
            work: true,
            ..Reader::default()
        });
        let mut slots = Slots::new(&ScopeSource::default(), 2);
        let first = slots.insert(()).unwrap();
        let a = first.id();
        let second = slots.insert(()).unwrap();
        let b = second.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(first, "a", 8))
            })
            .unwrap();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(second, "b", 8))
            })
            .unwrap();
        for _ in 0..QUEUE {
            assert!(
                world
                    .enter(driver.now(), |room| driver.deliver(
                        room,
                        MuxEvent::Child(a, StreamEvent::Data(Chunk::unpaid(Bytes::new())))
                    ))
                    .unwrap()
                    .moved()
            );
        }
        // Empty data costs no credit, but holds one of the bounded places.
        assert_eq!(driver.layer().places.kids[0].inbox.len(), QUEUE);
        let work = world
            .enter(driver.now(), |room| {
                driver.with_layer(room, |layer, env| layer.take_work(env))
            })
            .unwrap();
        let first = work.id();
        let second = world
            .enter(driver.now(), |room| {
                driver.with_layer(room, |layer, env| layer.take_work(env))
            })
            .unwrap()
            .id();
        assert_ne!(first, second);
        assert_eq!([first, second], [a, b]);
        assert!(!work.cancelled());
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Child(a, StreamEvent::Reset))
            })
            .unwrap();
        assert!(work.cancelled());
        assert_eq!(
            world
                .enter(driver.now(), |room| driver
                    .with_layer(room, |layer, env| layer.take_work(env)))
                .unwrap()
                .id(),
            b
        );
    }
    #[test]
    fn refusing_a_full_inbox_keeps_siblings_and_cancels_its_work() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, _, _| Reader {
            waiting: true,
            work: true,
            ..Reader::default()
        });
        let mut slots = Slots::new(&ScopeSource::default(), 2);
        let first = slots.insert(()).unwrap();
        let a = first.id();
        let second = slots.insert(()).unwrap();
        let b = second.id();
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Opened(first, "a", 8)))
                .unwrap()
                .moved()
        );
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Opened(second, "b", 8)))
                .unwrap()
                .moved()
        );
        let work = world
            .enter(driver.now(), |room| {
                driver.with_layer(room, |layer, env| layer.take_work(env))
            })
            .unwrap();
        let owner = work.id();
        assert_eq!(owner, a);
        for _ in 0..=QUEUE {
            assert!(
                world
                    .enter(driver.now(), |room| driver.deliver(
                        room,
                        MuxEvent::Child(a, StreamEvent::Data(Chunk::unpaid(Vec::new())))
                    ))
                    .unwrap()
                    .moved()
            );
        }
        assert!(work.cancelled());
        assert_eq!(driver.layer_mut().places.kids.len(), 1);
        assert_eq!(
            world
                .enter(driver.now(), |room| driver
                    .with_layer(room, |layer, env| layer.take_work(env)))
                .unwrap()
                .id(),
            b
        );
        assert!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, MuxEvent::Child(b, StreamEvent::Written(9))))
                .unwrap()
                .moved()
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(driver.layer().child(b).unwrap().completions, 9);
    }

    /// A child that takes every event, or, with `refuse`, never takes one.
    struct Probe {
        refuse: bool,
        taken: usize,
    }

    impl Layer for Probe {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            if self.refuse {
                return Ok(Admit::Blocked(event));
            }
            self.taken += 1;
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    #[test]
    fn a_child_that_refuses_everything_holds_up_neither_siblings_nor_control() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        use crate::stdlib::layer::{MessageEvent, Messages, MuxOp};
        let children: Children<Probe, Messages<u8>, bool> =
            Children::new(3, 8, |_, refuse, _| Some(Probe { refuse, taken: 0 }));
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(97)),
            Budget::new(1 << 20),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 3);
        let mut ids = Vec::new();
        for refuse in [true, true, false] {
            let child = slots.insert(()).unwrap();
            ids.push(child.id());
            assert!(
                world
                    .enter(driver.now(), |room| driver
                        .deliver(room, MuxEvent::Opened(child, refuse, 8)))
                    .unwrap()
                    .moved()
            );
        }
        let [stuck, stuck_urgent, ready] = ids[..] else {
            unreachable!()
        };
        // The driver never runs in between: only the visits Children makes
        // when a place is full move anything.
        let rounds = 4 * QUEUE;
        for round in 0..rounds {
            for event in [
                MuxEvent::Child(stuck, StreamEvent::Data(Chunk::unpaid(Bytes::new()))),
                MuxEvent::Child(stuck_urgent, StreamEvent::Written(1)),
                MuxEvent::Child(ready, StreamEvent::Data(Chunk::unpaid(Bytes::new()))),
                MuxEvent::Child(ready, StreamEvent::Written(1)),
                MuxEvent::Control(MessageEvent::Message(round as u8)),
            ] {
                assert!(matches!(
                    world.enter(driver.now(), |room| driver.deliver(room, event)),
                    Ok(Admit::Taken)
                ));
            }
            assert!(matches!(
                world.enter(driver.now(), |room| driver.with_layer(room, |layer, env| layer.take_event(env))),
                Some(MessageEvent::Message(n)) if n == round as u8
            ));
        }
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(driver.layer().child(stuck).is_none());
        assert!(driver.layer().child(stuck_urgent).is_none());
        assert_eq!(driver.layer().child(ready).unwrap().taken, 2 * rounds);
        let mut closed = Vec::new();
        while let Some(command) = world.enter(driver.now(), |room| driver.take_command(room)) {
            if let MuxOp::Close(id, why) = command.into_op() {
                assert_eq!(why, Closing::Failed, "an overloaded child failed");
                closed.push(id);
            }
        }
        closed.sort();
        assert_eq!(closed, [stuck, stuck_urgent]);
        let refused: Vec<_> = driver
            .observations()
            .drain()
            .filter_map(|report| match report {
                ChildReport::Refused(id, why) => {
                    assert_eq!(why, Closing::Failed);
                    Some(id)
                }
                _ => None,
            })
            .collect();
        assert!(refused.contains(&stuck) && refused.contains(&stuck_urgent));
        assert!(!refused.contains(&ready));
    }

    #[test]
    fn continuously_ready_children_rotate_across_bounded_sweeps() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let children: Children<Reader, Top> = Children::new(70, 8, |_, (), _| {
            Some(Reader {
                productive: true,
                ..Reader::default()
            })
        });
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(94)),
            Budget::new(16 << 20),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 70);
        for _ in 0..70 {
            let child = slots.insert(()).unwrap();
            let id = child.id();
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, (), 1))
                })
                .unwrap();
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Credit(id, 1000))
                })
                .unwrap();
        }
        let mut sent = std::collections::BTreeSet::new();
        for _ in 0..70 {
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            while let Some(command) = world.enter(driver.now(), |room| driver.take_command(room)) {
                if let super::super::MuxOp::Child(id, StreamCommand::Write(_)) = command.into_op() {
                    sent.insert(id);
                }
            }
        }
        assert_eq!(
            sent.len(),
            70,
            "every productive child gets output capacity"
        );
    }

    fn ms(n: u64) -> Instant {
        Instant::ZERO + std::time::Duration::from_millis(n)
    }

    /// What an [`Alarm`] does when its timer fires.
    #[derive(Clone, Copy)]
    enum Fire {
        /// Notes the time and arms its next one.
        Acts,
        /// Asks for its timer again at the time that has come, which is
        /// refused: it would be due for ever.
        Stalls,
        /// Does nothing: its timers' purpose has gone, and it drops them.
        Ignores,
    }

    /// A child that arms its timer at each of `times` in turn and does
    /// what `fire` says when one fires, noting when it acted. A `busy` one
    /// has work on every visit, so it is visited in every advance.
    struct Alarm {
        times: VecDeque<Instant>,
        fired: Arc<std::sync::Mutex<Vec<(usize, Instant)>>>,
        name: usize,
        fire: Fire,
        armed: bool,
        busy: bool,
        /// The byte a busy alarm wrote, until the router takes it.
        out: Option<StreamCommand>,
    }

    impl Alarm {
        fn new(
            name: usize,
            times: impl IntoIterator<Item = Instant>,
            fire: Fire,
            fired: &Arc<std::sync::Mutex<Vec<(usize, Instant)>>>,
        ) -> Alarm {
            Alarm {
                times: times.into_iter().collect(),
                fired: fired.clone(),
                name,
                fire,
                armed: false,
                busy: false,
                out: None,
            }
        }
    }

    impl Layer for Alarm {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            _: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            self.out.take()
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            if !self.armed
                && let Some(&at) = self.times.front()
            {
                self.armed = env.arm((), at).is_ok();
            }
            // A busy alarm writes a byte whenever its last one was taken.
            let busy = self.busy && self.out.is_none();
            if busy {
                self.out = Some(StreamCommand::Write(Chunk::unpaid(vec![0])));
                env.made_output();
            }
            Ok(busy)
        }
        fn on_timer(&mut self, env: &mut Env<'_, ()>, (): ()) -> Result<(), Infallible> {
            self.armed = false;
            match self.fire {
                Fire::Acts => {
                    let at = self.times.pop_front().expect("an armed timer");
                    assert!(env.now() >= at, "a timer fired early");
                    self.fired.lock().unwrap().push((self.name, at));
                    if let Some(&next) = self.times.front() {
                        self.armed = env.arm((), next).is_ok();
                    }
                }
                Fire::Stalls => {
                    let _ = env.arm((), env.now());
                }
                Fire::Ignores => self.times.clear(),
            }
            Ok(())
        }
    }

    /// A router over alarms, one opened for each of `plans`, named by its
    /// place there, with the driver run once.
    fn alarms(
        world: &mut crate::stdlib::layer::LayerWorld,
        plans: Vec<(Vec<u64>, Fire)>,
        fired: &Arc<std::sync::Mutex<Vec<(usize, Instant)>>>,
    ) -> (Driver<Children<Alarm, Top, usize>>, Vec<ChildId>) {
        let count = plans.len();
        let record = fired.clone();
        let children: Children<Alarm, Top, usize> =
            Children::new(8, 8, move |_, name: usize, _| {
                let (times, fire) = &plans[name];
                Some(Alarm::new(
                    name,
                    times.iter().map(|n| ms(*n)),
                    *fire,
                    &record,
                ))
            });
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(95)),
            Budget::new(1 << 20),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 8);
        let mut ids = Vec::new();
        for name in 0..count {
            let child = slots.insert(()).unwrap();
            ids.push(child.id());
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, name, 8))
                })
                .unwrap();
        }
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        (driver, ids)
    }

    /// Every timer of an open child fires once, at its time, in time order
    /// across the children, as they arm their next ones; a child that
    /// closes takes its timers with it.
    #[test]
    fn child_timers_fire_in_time_order_as_children_rearm_and_close() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let fired = Arc::new(std::sync::Mutex::new(Vec::new()));
        // Interleaved times, some shared between children.
        let plans: Vec<Vec<u64>> = vec![
            vec![5, 40, 41],
            vec![3, 9, 90],
            vec![7, 20, 60],
            vec![1, 50],
            vec![9, 10, 11, 12],
            vec![30],
        ];
        let (mut driver, ids) = alarms(
            &mut world,
            plans
                .iter()
                .map(|plan| (plan.clone(), Fire::Acts))
                .collect(),
            &fired,
        );
        // Children 2 and 5 close at 25 ms, with timers still armed.
        for now in 0..=100 {
            driver.set_now(ms(now));
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            if now == 25 {
                for gone in [ids[2], ids[5]] {
                    let _ = world
                        .enter(driver.now(), |room| {
                            driver.deliver(room, MuxEvent::Closed(gone))
                        })
                        .unwrap();
                }
                world.enter(driver.now(), |room| driver.run(room)).unwrap();
            }
        }
        assert_eq!(driver.deadline(), None);
        let fired = fired.lock().unwrap();
        assert!(fired.windows(2).all(|w| w[0].1 <= w[1].1));
        for (name, plan) in plans.iter().enumerate() {
            let times: Vec<_> = fired
                .iter()
                .filter(|(k, _)| *k == name)
                .map(|(_, at)| *at)
                .collect();
            let due: Vec<_> = plan
                .iter()
                .map(|n| ms(*n))
                .filter(|at| ![2, 5].contains(&name) || *at <= ms(25))
                .collect();
            assert_eq!(times, due, "child {name}");
        }
    }

    /// A child that asks for its timer at a time that has come is closed as
    /// failed and reported with its layer named. Its siblings' timers fire
    /// at their times, the one due with it and the one due later.
    #[test]
    fn a_child_stuck_on_its_timer_fails_alone() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let fired = Arc::new(std::sync::Mutex::new(Vec::new()));
        let plans = vec![
            (vec![1], Fire::Stalls),
            (vec![1], Fire::Acts),
            (vec![5], Fire::Acts),
        ];
        let (mut driver, ids) = alarms(&mut world, plans, &fired);
        let mut closes = Vec::new();
        for now in 0..=100 {
            driver.set_now(ms(now));
            world
                .enter(driver.now(), |room| driver.run(room))
                .expect("a stuck child ends only itself");
            while let Some(command) = world.enter(driver.now(), |room| driver.take_command(room)) {
                if let super::super::MuxOp::Close(id, why) = command.into_op() {
                    closes.push((id, why));
                }
            }
        }
        assert_eq!(closes, [(ids[0], Closing::Failed)]);
        let reports: Vec<_> = driver.observations().drain().collect();
        assert!(matches!(
            reports.as_slice(),
            [ChildReport::Timer { id, layer, refused }]
                if *id == ids[0] && layer.ends_with("::Alarm") && refused.at == ms(1)
        ));
        assert_eq!(*fired.lock().unwrap(), [(1, ms(1)), (2, ms(5))]);
        assert_eq!(driver.deadline(), None);
    }

    /// A child that does nothing for its timer holds up no sibling: its
    /// timer is gone once it fired, and the others fire at their times.
    #[test]
    fn a_child_that_ignores_its_timer_holds_up_no_sibling() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let fired = Arc::new(std::sync::Mutex::new(Vec::new()));
        let plans = vec![
            (vec![1], Fire::Ignores),
            (vec![2], Fire::Acts),
            (vec![9], Fire::Acts),
        ];
        let (mut driver, _) = alarms(&mut world, plans, &fired);
        driver.set_now(ms(5));
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(*fired.lock().unwrap(), [(1, ms(2))]);
        assert_eq!(driver.deadline(), Some(ms(9)));
        assert!(driver.observations().drain().next().is_none());
    }

    /// A byte-stream layer with one timer, armed in its first advance for
    /// `at`, that asks for it again at the time that has come when it
    /// fires if it `stalls`, and does nothing else.
    struct Beat {
        at: Option<Instant>,
        stalls: bool,
        fired: bool,
    }

    impl Layer for Beat {
        type Lower = ByteStream;
        type Upper = ByteStream;
        type Report = ();
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            Ok(Admit::Blocked(event))
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            command: StreamCommand,
        ) -> Result<Admit<StreamCommand>, Infallible> {
            Ok(Admit::Blocked(command))
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<StreamEvent> {
            None
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            if let Some(at) = self.at.take() {
                let _ = env.arm((), at);
            }
            Ok(false)
        }
        fn on_timer(&mut self, env: &mut Env<'_, ()>, (): ()) -> Result<(), Infallible> {
            self.fired = true;
            if self.stalls {
                let _ = env.arm((), env.now());
            }
            Ok(())
        }
    }

    type BeatPart = crate::stdlib::layer::Chain<Beat, Alarm>;
    type Kids = Children<BeatPart, Top, usize>;
    /// A child's plan: the time of its beat and whether it stalls, if it
    /// has one, and the times its alarm acts.
    type Plan = (Option<(u64, bool)>, Vec<u64>);

    /// A layer of two parts side by side, a chain and a router, each
    /// called through its own scoped environment, its timers by side.
    struct Both {
        part: BeatPart,
        kids: Kids,
    }

    type BothEnv<'e> = Env<
        'e,
        crate::stdlib::layer::Side<(), <Kids as Layer>::Report>,
        crate::stdlib::layer::Side<<BeatPart as Layer>::Timer, <Kids as Layer>::Timer>,
    >;

    impl Layer for Both {
        type Lower = <Kids as Layer>::Lower;
        type Upper = Top;
        type Report = crate::stdlib::layer::Side<(), <Kids as Layer>::Report>;
        type Timer = crate::stdlib::layer::Side<<BeatPart as Layer>::Timer, <Kids as Layer>::Timer>;
        type Work = <Kids as Layer>::Work;
        type Done = <Kids as Layer>::Done;
        type Error = Overrun;
        fn report_bytes(report: &Self::Report) -> Option<usize> {
            use crate::stdlib::layer::Side;
            match report {
                Side::Lower(()) => Some(0),
                Side::Upper(report) => Kids::report_bytes(report),
            }
        }
        fn depth(&self) -> usize {
            1 + self.part.depth().max(self.kids.depth())
        }
        fn on_event(
            &mut self,
            env: &mut BothEnv<'_>,
            event: EventOf<Self::Lower>,
        ) -> Result<Admit<EventOf<Self::Lower>>, Overrun> {
            use crate::stdlib::layer::{Side, Upper};
            env.scoped(&mut self.kids, Side::Upper, Upper, |kids, env| {
                kids.on_event(env, event)
            })
        }
        fn on_command(
            &mut self,
            _: &mut BothEnv<'_>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Overrun> {
            match command {}
        }
        fn take_command(&mut self, env: &mut BothEnv<'_>) -> Option<CommandOf<Self::Lower>> {
            use crate::stdlib::layer::{Side, Upper};
            env.scoped(&mut self.kids, Side::Upper, Upper, |kids, env| {
                kids.take_command(env)
            })
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
        fn take_work(
            &mut self,
            env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Self::Work> {
            self.kids.take_work(env)
        }
        fn on_done(&mut self, env: &mut BothEnv<'_>, done: Self::Done) -> Result<(), Overrun> {
            use crate::stdlib::layer::{Side, Upper};
            env.scoped(&mut self.kids, Side::Upper, Upper, |kids, env| {
                kids.on_done(env, done)
            })
        }
        /// The part first, then the router.
        fn advance(&mut self, env: &mut BothEnv<'_>) -> Result<bool, Overrun> {
            use crate::stdlib::layer::{Lower, Side, Upper};
            let part = env
                .scoped(
                    &mut self.part,
                    |_| Side::Lower(()),
                    Lower,
                    |part, env| part.advance(env),
                )
                .unwrap_or_else(|e| match e {
                    Side::Lower(e) => match e {},
                    Side::Upper(e) => match e {},
                });
            let kids = env.scoped(&mut self.kids, Side::Upper, Upper, |kids, env| {
                kids.advance(env)
            })?;
            Ok(part | kids)
        }
        fn on_timer(&mut self, env: &mut BothEnv<'_>, timer: Self::Timer) -> Result<(), Overrun> {
            use crate::stdlib::layer::{Lower, Side, Upper};
            match timer {
                Side::Lower(timer) => env
                    .scoped(
                        &mut self.part,
                        |_| Side::Lower(()),
                        Lower,
                        |part, env| part.on_timer(env, timer),
                    )
                    .unwrap_or_else(|e| match e {
                        Side::Lower(e) => match e {},
                        Side::Upper(e) => match e {},
                    }),
                Side::Upper(timer) => {
                    env.scoped(&mut self.kids, Side::Upper, Upper, |kids, env| {
                        kids.on_timer(env, timer)
                    })?
                }
            }
            Ok(())
        }
    }

    /// A driver over a [`Both`] whose part is a [`Beat`] at `beat_ms`,
    /// stalling if `stalls`, below an [`Alarm`] with no timer, and whose
    /// router has a child for each of `plans`, opened. Each child is a chain
    /// too: a [`Beat`] when the plan gives one, below an [`Alarm`] that
    /// acts at each of the plan's times, notes when it does in `fired`, and
    /// is busy on every visit when `busy`.
    fn both(
        world: &mut crate::stdlib::layer::LayerWorld,
        stalls: bool,
        beat_ms: u64,
        plans: Vec<Plan>,
        busy: bool,
        fired: &Arc<std::sync::Mutex<Vec<(usize, Instant)>>>,
    ) -> (Driver<Both>, Vec<ChildId>) {
        let record = fired.clone();
        let count = plans.len();
        let kids: Kids = Children::new(8, 8, move |_, name: usize, _| {
            let (beat, times) = &plans[name];
            let mut alarm = Alarm::new(name, times.iter().map(|n| ms(*n)), Fire::Acts, &record);
            alarm.busy = busy;
            Some(crate::stdlib::layer::Chain::new(
                Beat {
                    at: beat.map(|(at, _)| ms(at)),
                    stalls: beat.is_some_and(|(_, stalls)| stalls),
                    fired: false,
                },
                alarm,
            ))
        });
        let part = crate::stdlib::layer::Chain::new(
            Beat {
                at: Some(ms(beat_ms)),
                stalls,
                fired: false,
            },
            Alarm::new(usize::MAX, [], Fire::Acts, &Arc::default()),
        );
        let mut driver = Driver::new(
            Both { part, kids },
            fictionet::Stream::new(Seed::from_u64(93)),
            Budget::new(1 << 20),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 8);
        let mut ids = Vec::new();
        for name in 0..count {
            let child = slots.insert(()).unwrap();
            let id = child.id();
            ids.push(id);
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, name, 8))
                })
                .unwrap();
            // Room for the bytes a busy child writes.
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Credit(id, 1 << 16))
                })
                .unwrap();
        }
        (driver, ids)
    }

    /// Runs `driver` at each millisecond to 10 ms, or until it ends the
    /// stack, noting the children it closes in `closes`.
    fn run_to_10ms(
        world: &mut crate::stdlib::layer::LayerWorld,
        driver: &mut Driver<Both>,
        closes: &mut Vec<(ChildId, Closing)>,
    ) -> Result<(), crate::stdlib::layer::DriverError<Overrun>> {
        for now in 0..=10 {
            driver.set_now(ms(now));
            let ran = world.enter(driver.now(), |room| driver.run(room));
            while let Some(command) = world.enter(driver.now(), |room| driver.take_command(room)) {
                if let super::super::MuxOp::Close(id, why) = command.into_op() {
                    closes.push((id, why));
                }
            }
            ran?;
        }
        Ok(())
    }

    /// A layer whose part asks for its timer at a time that has come, and
    /// whose router then, in the same run, visits a busy child: the router
    /// closes nothing, since the refusal was the other part's. The driver
    /// ends the stack, naming the chain's part.
    #[test]
    fn a_fault_in_another_part_is_not_blamed_on_a_child() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        use crate::stdlib::layer::{DriverError, Side};
        let fired = Arc::new(std::sync::Mutex::new(Vec::new()));
        let plans = vec![(None, vec![5]), (None, vec![]), (None, vec![])];
        let (mut driver, _) = both(&mut world, true, 3, plans, true, &fired);
        let mut closes = Vec::new();
        match run_to_10ms(&mut world, &mut driver, &mut closes) {
            Err(DriverError::Timer { layer, refused }) => {
                assert!(layer.ends_with("::Beat"), "{layer}");
                assert_eq!(refused.at, ms(3));
            }
            other => panic!("the stuck part must end the stack: {other:?}"),
        }
        assert_eq!(driver.now(), ms(3));
        assert!(closes.is_empty(), "{closes:?}");
        let reports: Vec<_> = driver.observations().drain().collect();
        assert!(
            !reports.iter().any(|report| matches!(
                report,
                Side::Upper(ChildReport::Timer { .. } | ChildReport::Failed(..))
            )),
            "no child is blamed"
        );
        assert!(fired.lock().unwrap().is_empty());
    }

    /// A router under a layer that calls it through a scoped environment,
    /// beside another part, closes a child whose part asks for its timer at
    /// a time that has come, and only that child, naming the part. The
    /// stack goes on, and the other part and the child's siblings act at
    /// their times.
    #[test]
    fn a_stuck_child_under_a_scoped_router_fails_alone() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        use crate::stdlib::layer::Side;
        let fired = Arc::new(std::sync::Mutex::new(Vec::new()));
        let plans = vec![(Some((3, true)), vec![]), (None, vec![3]), (None, vec![5])];
        let (mut driver, ids) = both(&mut world, false, 2, plans, false, &fired);
        let mut closes = Vec::new();
        let ended = run_to_10ms(&mut world, &mut driver, &mut closes);
        assert!(ended.is_ok(), "a stuck child ends only itself: {ended:?}");
        assert_eq!(closes, [(ids[0], Closing::Failed)]);
        let reports: Vec<_> = driver.observations().drain().collect();
        assert!(
            matches!(
                reports.as_slice(),
                [Side::Upper(ChildReport::Timer { id, layer, refused })]
                    if *id == ids[0] && layer.ends_with("::Beat") && refused.at == ms(3)
            ),
            "{reports:?}"
        );
        assert_eq!(*fired.lock().unwrap(), [(1, ms(3)), (2, ms(5))]);
        assert!(driver.layer().part.lower().fired, "the beat acted");
        assert_eq!(driver.deadline(), None);
    }

    /// Children whose timers are due together fire in the order they were
    /// armed, each once at each time, and arm again for the next.
    #[test]
    fn equally_due_child_timers_fire_once_each_in_arming_order() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = driver(|_, _, _| Reader {
            timer: true,
            ..Reader::default()
        });
        let mut slots = Slots::new(&ScopeSource::default(), 3);
        let mut ids = Vec::new();
        for _ in 0..3 {
            let child = slots.insert(()).unwrap();
            ids.push(child.id());
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, "timer", 8))
                })
                .unwrap();
        }
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        for now in 1..=3 {
            driver.set_now(ms(now));
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            assert!(!driver.exhausted());
        }
        for id in ids {
            assert_eq!(
                driver.layer().child(id).unwrap().fired,
                [ms(1), ms(2), ms(3)]
            );
        }
        assert_eq!(driver.deadline(), Some(ms(4)));
    }

    /// A command whose carrier breaks [`Credited::admit_credit`]'s
    /// contract: it admits itself whole whatever credit it is given.
    #[derive(Debug)]
    struct Greedy(u64);

    impl Credited for Greedy {
        fn credit(&self) -> u64 {
            self.0
        }
        fn admit_credit(self, _units: u64) -> Result<(Self, Option<Self>), Self> {
            Ok((self, None))
        }
    }

    impl Audit for Greedy {
        fn audit(&self, _: &mut Held) {}
    }

    /// A port whose commands are [`Greedy`].
    struct GreedyPort;
    impl Port for GreedyPort {
        type Event = StreamEvent;
        type Command = Greedy;
    }

    /// A child that has one greedy command of five units to send, within
    /// the largest command its opening allows.
    struct Sends(Option<Greedy>);
    impl Layer for Sends {
        type Lower = GreedyPort;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            _: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<Greedy> {
            self.0.take()
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// A carrier that admits more credit than its child was granted breaks
    /// its type's contract, and the router stops on it in every build
    /// rather than let the child's credit wrap.
    #[test]
    fn a_carrier_that_admits_more_than_its_credit_is_stopped() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let mut driver = Driver::new(
            Children::<Sends, Top>::new(1, 8, |_, (), _| Some(Sends(Some(Greedy(5))))),
            fictionet::Stream::new(Seed::from_u64(3)),
            Budget::new(1 << 20),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 8))
            })
            .unwrap();
        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            world.enter(driver.now(), |room| driver.run(room))
        }));
        assert!(ran.is_err(), "the broken contract went unnoticed");
    }

    #[test]
    fn a_child_the_budget_cannot_hold_is_refused_and_its_siblings_go_on() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let made = Arc::new(AtomicU64::new(0));
        let count = made.clone();
        let children: Children<Reader, Top, ()> = Children::new(8, 8, move |_, (), _| {
            count.fetch_add(1, Ordering::Relaxed);
            Some(Reader::default())
        });
        let budget = Budget::new(100_000);
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(96)),
            budget.clone(),
            Instant::ZERO,
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let idle = budget.used();
        let mut slots = Slots::new(&ScopeSource::default(), 8);
        let first = slots.insert(()).unwrap();
        let a = first.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(first, (), 8))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        // Nothing is left for a second child's places.
        let other = budget.charge(budget.limit() - budget.used()).unwrap();
        let second = slots.insert(()).unwrap();
        let b = second.id();
        assert!(matches!(
            world.enter(driver.now(), |room| driver
                .deliver(room, MuxEvent::Opened(second, (), 8))),
            Ok(Admit::Taken)
        ));
        assert!(driver.layer().child(b).is_none());
        assert!(
            matches!(world.enter(driver.now(), |room| driver.take_command(room)).unwrap().into_op(), crate::stdlib::layer::MuxOp::Close(id, Closing::ResourceShortage) if id == b)
        );
        assert_eq!(made.load(Ordering::Relaxed), 1);
        drop(other);
        // The first child still takes its events.
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(
                    room,
                    MuxEvent::Child(
                        a,
                        StreamEvent::Data(Chunk::unpaid(Bytes::from_static(b"ab"))),
                    ),
                )
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(
            driver.layer().child(a).unwrap().held.as_deref(),
            Some(&b"ab"[..])
        );
        // With no children, the router holds what it held idle.
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Closed(a))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        assert_eq!(budget.used(), idle);
    }

    /// Full places grow every table together, and when the budget has no
    /// room to double them, by the places it has room for: a child that
    /// fits is not refused for places it does not need. What the places
    /// are charged is what every table holds, and with no children left
    /// they shrink back together.
    #[test]
    fn full_places_grow_every_table_by_the_places_that_fit() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let children: Children<Reader, Top, ()> =
            Children::new(8, 8, |_, (), _| Some(Reader::default()));
        let budget = Budget::new(100_000);
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(96)),
            budget.clone(),
            Instant::ZERO,
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let idle = budget.used();
        let place = Places::<Reader, Top>::place_bytes();
        let held = |driver: &Driver<Children<Reader, Top, ()>>| {
            let places = &driver.layer().places;
            let count = places.count;
            assert!(places.kids.capacity() >= count);
            assert!(places.order.capacity() >= count);
            assert!(places.woken.capacity() >= count);
            assert!(places.down.capacity() >= QUEUE + count);
            assert_eq!(
                places.charge.as_ref().unwrap().bytes(),
                Places::<Reader, Top>::queue_bytes() + count * place,
                "charged what the tables hold"
            );
            count
        };
        let mut slots = Slots::new(&ScopeSource::default(), 8);
        let mut open = Vec::new();
        for _ in 0..FLOOR {
            let child = slots.insert(()).unwrap();
            open.push(child.id());
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, (), 8))
                })
                .unwrap();
        }
        assert_eq!(held(&driver), FLOOR);
        // Room for one more place, the tables again while they move to
        // larger allocations, and the child's window, not for twice the
        // places.
        let window = <StreamEvent as Credited>::receive_bytes(8).unwrap();
        let moving = Places::<Reader, Top>::queue_bytes() + FLOOR * place;
        let other = budget
            .charge(budget.limit() - budget.used() - place - moving - window)
            .unwrap();
        let child = slots.insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 8))
            })
            .unwrap();
        assert!(
            driver.layer().child(id).is_some(),
            "the child that fits opens"
        );
        assert_eq!(held(&driver), FLOOR + 1);
        drop(other);
        open.push(id);
        for id in open {
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Closed(id))
                })
                .unwrap();
        }
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        while world
            .enter(driver.now(), |room| driver.take_command(room))
            .is_some()
        {}
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(held(&driver), FLOOR);
        assert_eq!(budget.used(), idle);
    }

    /// The first credit lends the mux the child's receive window, and
    /// bytes the mux makes in it are taken in with nothing charged or
    /// given back. The window stays the router's: once the child closes,
    /// what the mux kept of it no longer reaches it.
    #[test]
    fn the_first_credit_lends_the_window_and_bytes_made_in_it_move_no_charge() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let budget = Budget::new(100_000);
        let child_budget = budget.clone();
        let mut driver = Driver::new(
            Children::<Reader, Top, ()>::new(1, 8, |_, (), _| Some(Reader::default()))
                .budgets(move |_, _, _| child_budget.clone()),
            fictionet::Stream::new(Seed::from_u64(96)),
            Budget::unlimited(),
            Instant::ZERO,
        );
        let child = Slots::new(&ScopeSource::default(), 1).insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 8))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let mut lent = None;
        while let Some(command) = world.enter(driver.now(), |room| driver.take_command(room)) {
            match command.into_op() {
                super::super::MuxOp::Window(found, units, window) if found == id => {
                    lent = Some((units, window));
                }
                super::super::MuxOp::Credit(found, _) if found == id => {
                    panic!("the first credit lends the window");
                }
                _ => {}
            }
        }
        let (units, kept) = lent.expect("the first credit went to the mux");
        assert_eq!(units, 8);
        let window = kept.upgrade().expect("the child keeps its window");
        assert_eq!(
            window.bytes(),
            <StreamEvent as Credited>::receive_bytes(8).unwrap()
        );

        let used = budget.used();
        let bytes = Chunk::in_window(vec![1; 8], window.clone());
        drop(window);
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Child(id, StreamEvent::Data(bytes)))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        let layer = driver.layer();
        let inbox = layer.places.kids[layer.key(id).unwrap()].inbox.charged();
        assert_eq!(
            budget.used(),
            used + inbox,
            "the bytes charged or gave back nothing; the inbox paid for its places"
        );
        assert_eq!(layer.child(id).unwrap().held.as_deref(), Some(&[1; 8][..]));

        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Closed(id))
            })
            .unwrap();
        assert!(
            kept.upgrade().is_none(),
            "the window went back with the child"
        );
    }

    /// A child that puts the bytes it takes where the test can keep them
    /// after the child has closed.
    struct Keeper(Arc<std::sync::Mutex<Vec<Chunk>>>);

    impl Layer for Keeper {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            if let StreamEvent::Data(chunk) = event {
                self.0.lock().unwrap().push(chunk);
            }
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// What a closed child left that something still holds never serves
    /// the next child: bytes it took, kept past its close with their
    /// credit lease and their window, give that credit back to no one,
    /// and the next child, opened in the same place, gets credit only
    /// for itself. Once nothing holds them, children that come and go
    /// share nothing either: each gets exactly its own window's credit.
    #[test]
    fn a_closed_childs_parts_still_held_never_reach_the_next_child() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let kept = Arc::new(std::sync::Mutex::new(Vec::new()));
        let stash = kept.clone();
        let mut driver = Driver::new(
            Children::<Keeper, Top, ()>::new(1, 8, move |_, (), _| Some(Keeper(stash.clone()))),
            fictionet::Stream::new(Seed::from_u64(98)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        // Every credit the router gives child `id`.
        let credit = |world: &mut crate::stdlib::layer::LayerWorld,
                      driver: &mut Driver<Children<Keeper, Top, ()>>,
                      id: ChildId| {
            std::iter::from_fn(|| world.enter(driver.now(), |room| driver.take_command(room)))
                .map(|command| match command.into_op() {
                    super::super::MuxOp::Window(found, units, _)
                    | super::super::MuxOp::Credit(found, units) => {
                        assert_eq!(found, id, "credit for a child that is open");
                        units
                    }
                    _ => 0,
                })
                .sum::<u64>()
        };
        let open = |world: &mut crate::stdlib::layer::LayerWorld,
                    driver: &mut Driver<Children<Keeper, Top, ()>>,
                    slots: &mut Slots<()>| {
            let child = slots.insert(()).unwrap();
            let id = child.id();
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Opened(child, (), 8))
                })
                .unwrap();
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            (id, credit(world, driver, id))
        };
        let close = |world: &mut crate::stdlib::layer::LayerWorld,
                     driver: &mut Driver<Children<Keeper, Top, ()>>,
                     slots: &mut Slots<()>,
                     id: ChildId| {
            let _ = world
                .enter(driver.now(), |room| {
                    driver.deliver(room, MuxEvent::Closed(id))
                })
                .unwrap();
            slots.remove(id);
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            while world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_some()
            {}
        };
        let (first, granted) = open(&mut world, &mut driver, &mut slots);
        assert_eq!(granted, 8);
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(
                    room,
                    MuxEvent::Child(first, StreamEvent::Data(Chunk::unpaid(vec![1; 4]))),
                )
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(kept.lock().unwrap().len(), 1, "the child took the bytes");
        close(&mut world, &mut driver, &mut slots, first);
        let (second, granted) = open(&mut world, &mut driver, &mut slots);
        assert_eq!(granted, 8, "the next child's own window");
        // The first child's bytes go now: their credit is the first
        // child's, which is closed.
        kept.lock().unwrap().clear();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(
            credit(&mut world, &mut driver, second),
            0,
            "no credit the child did not free"
        );
        // With nothing held, each child that comes and goes gets its own
        // window's credit and no more.
        let mut open_now = second;
        for _ in 0..4 {
            close(&mut world, &mut driver, &mut slots, open_now);
            let (next, granted) = open(&mut world, &mut driver, &mut slots);
            assert_eq!(granted, 8);
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            assert_eq!(credit(&mut world, &mut driver, next), 0);
            open_now = next;
        }
    }

    #[test]
    fn a_refused_reservation_never_constructs_a_child() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        let called = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let flag = called.clone();
        let children: Children<Reader, Top, ()> = Children::new(1, 8, move |_, (), _| {
            flag.store(true, Ordering::Relaxed);
            Some(Reader::default())
        });
        let budget = Budget::new(100_000);
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(92)),
            budget.clone(),
            Instant::ZERO,
        );
        let hog = budget.charge(budget.limit()).unwrap();
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        // With no room for the router's queues, the opening waits for
        // memory: it goes back to the mux, and the connection goes on.
        let Ok(Admit::Blocked(opening)) = world.enter(driver.now(), |room| {
            driver.deliver(room, MuxEvent::Opened(child, (), 8))
        }) else {
            panic!("an opening the router cannot pay for goes back to the mux")
        };
        assert!(matches!(&opening, MuxEvent::Opened(child, ..) if child.id() == id));
        assert!(!called.load(Ordering::Relaxed));
        assert!(
            world
                .enter(driver.now(), |room| driver.take_command(room))
                .is_none(),
            "nothing is closed"
        );
        drop(hog);
        assert_eq!(budget.used(), 0);
        assert!(matches!(
            world.enter(driver.now(), |room| driver.deliver(room, opening)),
            Ok(Admit::Taken)
        ));
        assert!(called.load(Ordering::Relaxed));
        assert!(driver.layer().child(id).is_some());
    }

    #[test]
    fn an_atomic_command_larger_than_the_declared_limit_closes_the_child() {
        let mut world = crate::stdlib::layer::LayerWorld::new(1 << 24);
        use crate::stdlib::layer::{MessageCommand, MessageEvent, Messages, MuxOp};
        struct Atomic(bool);
        impl Layer for Atomic {
            type Lower = Messages<u8>;
            type Upper = Top;
            type Report = ();
            type Timer = ();
            type Work = Infallible;
            type Done = ();
            type Error = Infallible;
            fn on_event(
                &mut self,
                _: &mut Env<'_, ()>,
                _: MessageEvent<u8>,
            ) -> Result<Admit<MessageEvent<u8>>, Infallible> {
                Ok(Admit::Taken)
            }
            fn on_command(
                &mut self,
                _: &mut Env<'_, ()>,
                c: Infallible,
            ) -> Result<Admit<Infallible>, Infallible> {
                match c {}
            }
            fn take_command(
                &mut self,
                _: &mut Env<'_, Self::Report>,
            ) -> Option<MessageCommand<u8>> {
                std::mem::take(&mut self.0).then_some(MessageCommand::Send(7))
            }
            fn take_event(
                &mut self,
                _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
            ) -> Option<Infallible> {
                None
            }
        }
        let children: Children<Atomic, Top> = Children::new(1, 1, |_, (), _| Some(Atomic(true)));
        let mut driver = Driver::new(
            children,
            fictionet::Stream::new(Seed::from_u64(93)),
            Budget::new(100_000),
            Instant::ZERO,
        );
        let mut slots = Slots::new(&ScopeSource::default(), 1);
        let child = slots.insert(()).unwrap();
        let id = child.id();
        let _ = world
            .enter(driver.now(), |room| {
                driver.deliver(room, MuxEvent::Opened(child, (), 0))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(driver.layer().child(id).is_none());
        assert!(
            matches!(world.enter(driver.now(), |room| driver.take_command(room)).unwrap().into_op(), MuxOp::Close(actual, Closing::Failed) if actual == id)
        );
    }
}

#[cfg(test)]
mod http_children {
    use super::*;
    use crate::TaskWorks;
    use crate::stdlib::layer::{
        Chunk, Driver, MessageEvent, Messages, MuxOp, ScopeSource, Slots, StreamCommand,
        StreamEvent, Worker,
    };
    use crate::stdlib::web::httpd::{Body, Exchange, Handler, Http1, Reply};
    use crate::{Seed, block_on, lab};
    use std::sync::atomic::AtomicBool;

    struct Dropped(Arc<AtomicBool>);
    impl Drop for Dropped {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }
    struct Answer {
        name: &'static str,
        dropped: Arc<AtomicBool>,
    }
    impl Handler for Answer {
        fn call(&self, _: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
            let name = self.name;
            let dropped = self.dropped.clone();
            Reply::Later(Box::new(move |_| {
                Box::pin(async move {
                    if name == "reset" {
                        let _guard = Dropped(dropped);
                        std::future::pending::<()>().await;
                    }
                    Ok(fictionet::stdlib::web::Response::new(Body::from(name)))
                })
            }))
        }
    }

    #[test]
    fn async_http_children_cancel_without_blocking_siblings_or_control() {
        fn transition<L: Layer, R>(
            worker: &mut impl Worker<L>,
            driver: &mut Driver<L>,
            call: impl FnOnce(&mut Driver<L>, fictionet::world::Room<'_>) -> R,
        ) -> R
        where
            L::Error: std::fmt::Debug,
        {
            let mut call = Some(call);
            let mut result = None;
            worker
                .drive(driver, &mut |driver, room| {
                    result = Some(call.take().expect("one layer transition")(driver, room));
                    Ok(false)
                })
                .expect("the fixture's work completes without error");
            result.expect("the worker called the layer")
        }

        block_on(lab(Seed::from_u64(38), |fcx| async move {
            let dropped = Arc::new(AtomicBool::new(false));
            let flag = dropped.clone();
            let children: Children<Http1, Messages<u8>, &'static str> =
                Children::new(3, 4096, move |_, name, _| {
                    Some(Http1::new(Answer {
                        name,
                        dropped: flag.clone(),
                    }))
                });
            let mut driver = Driver::new(
                children,
                fcx.stream(fictionet::Label::Named("stack test")),
                Budget::new(8 << 20),
                fcx.now(),
            );
            let mut worker = TaskWorks::new(&fcx);
            let mut slots = Slots::new(&ScopeSource::default(), 3);
            let mut ids = Vec::new();
            for name in ["stalled", "reset", "ready"] {
                let child = slots.insert(()).unwrap();
                ids.push(child.id());
                let _ = transition(&mut worker, &mut driver, |driver, room| {
                    driver.deliver(room, MuxEvent::Opened(child, name, 4096))
                })
                .unwrap();
            }
            transition(&mut worker, &mut driver, |driver, room| driver.run(room)).unwrap();
            while transition(&mut worker, &mut driver, |driver, room| {
                driver.take_command(room)
            })
            .is_some()
            {}
            for id in &ids {
                let _ = transition(&mut worker, &mut driver, |driver, room| {
                    driver.deliver(
                        room,
                        MuxEvent::Child(
                            *id,
                            StreamEvent::Data(Chunk::unpaid(
                                b"GET / HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n"
                                    .to_vec(),
                            )),
                        ),
                    )
                })
                .unwrap();
            }
            let _ = transition(&mut worker, &mut driver, |driver, room| {
                driver.deliver(room, MuxEvent::Credit(ids[2], 4096))
            })
            .unwrap();
            // The stack runs until the ready child's answer is all written.
            // When nothing moves, the handlers' code runs.
            let mut response = Vec::new();
            let parsed = loop {
                if let Ok(parsed) =
                    crate::stdlib::protocols::http1::Response::parse_for(&response, "GET")
                {
                    break parsed;
                }
                let mut moved =
                    transition(&mut worker, &mut driver, |driver, room| driver.run(room)).unwrap();
                moved |= worker.drive(&mut driver, &mut |_, _| Ok(false)).unwrap();
                while let Some(command) = transition(&mut worker, &mut driver, |driver, room| {
                    driver.take_command(room)
                }) {
                    moved = true;
                    if let MuxOp::Child(id, StreamCommand::Write(bytes)) = command.into_op() {
                        assert_eq!(id, ids[2]);
                        response.extend_from_slice(&bytes);
                        let _ = transition(&mut worker, &mut driver, |driver, room| {
                            driver.deliver(
                                room,
                                MuxEvent::Child(id, StreamEvent::Written(bytes.len() as u64)),
                            )
                        })
                        .unwrap();
                    }
                }
                if !moved {
                    fcx.idle().await?;
                }
            };
            assert_eq!(parsed.body, b"ready");
            assert!(!dropped.load(Ordering::Relaxed));
            let _ = transition(&mut worker, &mut driver, |driver, room| {
                driver.deliver(room, MuxEvent::Closed(ids[1]))
            })
            .unwrap();
            let _ = transition(&mut worker, &mut driver, |driver, room| {
                driver.deliver(room, MuxEvent::Control(MessageEvent::Message(23)))
            })
            .unwrap();
            // The reset child's work is cancelled, which drops its code.
            while !dropped.load(Ordering::Relaxed) {
                let moved = transition(&mut worker, &mut driver, |driver, room| driver.run(room))
                    .unwrap()
                    | worker.drive(&mut driver, &mut |_, _| Ok(false)).unwrap();
                if !moved {
                    fcx.idle().await?;
                }
            }
            assert!(matches!(
                transition(&mut worker, &mut driver, |driver, room| driver
                    .with_layer(room, |layer, env| layer.take_event(env))),
                Some(MessageEvent::Message(23))
            ));
            assert!(driver.layer().child(ids[0]).is_some());
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}
