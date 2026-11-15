//! One machine per key.

use core::cmp::Ordering;
use core::fmt::Debug;

use fictionet_buf::Fork;

use crate::kind::{Held, Keyed, Kind, Lossy, Messages, Rise, Told};
use crate::machine::{
    Cx, Down, FromAbove, FromBelow, Gave, Gives, In, Input, Machine, Never, Next, NextOf, Out,
    Output, Side, TURN, Takes, Time, Up,
};
use crate::mem::{AccountId, Mem};

const NONE: u32 = u32::MAX;

/// Below said this key's line has something.
const BELOW: u8 = 1;
/// Above said this key's line has something.
const ABOVE: u8 = 2;
/// Below was told this child has something to send down.
const SAID_DOWN: u8 = 4;
/// Above was told this child has something to pass up.
const SAID_UP: u8 = 8;

/// The lines a child can stand in. A child stands in a line exactly while
/// the line's condition holds for it, so the head of a line is always a
/// child to act on.
#[derive(Clone, Copy)]
enum Which {
    /// Has work left over, or has spent its turn.
    Run,
    /// Has something to send down that below was not told of.
    Down,
    /// Has something to pass up that above was not told of.
    Up,
    /// Takes from below, and below has something for it.
    Below,
    /// Takes from above, and above has something for it.
    Above,
}

impl Which {
    const ALL: [Which; 5] = [
        Which::Run,
        Which::Down,
        Which::Up,
        Which::Below,
        Which::Above,
    ];

    const fn bit(self) -> u8 {
        match self {
            Which::Run => 1,
            Which::Down => 2,
            Which::Up => 4,
            Which::Below => 8,
            Which::Above => 16,
        }
    }
}

/// One value for each line.
#[derive(Clone, Copy, Fork)]
struct PerLine<T> {
    run: T,
    down: T,
    up: T,
    below: T,
    above: T,
}

impl<T: Copy> PerLine<T> {
    const fn all(value: T) -> Self {
        PerLine {
            run: value,
            down: value,
            up: value,
            below: value,
            above: value,
        }
    }

    fn of(&self, which: Which) -> T {
        match which {
            Which::Run => self.run,
            Which::Down => self.down,
            Which::Up => self.up,
            Which::Below => self.below,
            Which::Above => self.above,
        }
    }

    fn of_mut(&mut self, which: Which) -> &mut T {
        match which {
            Which::Run => &mut self.run,
            Which::Down => &mut self.down,
            Which::Up => &mut self.up,
            Which::Below => &mut self.below,
            Which::Above => &mut self.above,
        }
    }
}

/// A line's two ends, or a child's two neighbors in a line.
#[derive(Clone, Copy, Fork)]
struct Link {
    prev: u32,
    next: u32,
}

const LOOSE: Link = Link {
    prev: NONE,
    next: NONE,
};

/// One child and what the `Each` keeps about it.
#[derive(Fork)]
struct Seat<K, C: Machine> {
    key: K,
    child: C,
    next: NextOf<C>,
    account: AccountId,
    /// Its place in the timer heap, or `NONE`.
    heap_at: u32,
    links: PerLine<Link>,
    lines: u8,
    told: u8,
    /// The turn `spent` counts, and the work spent in it.
    turn: u64,
    spent: u32,
    /// The last pass of `tick` that stepped it.
    ticked: u64,
}

#[derive(Fork)]
enum Slot<K, C: Machine> {
    Vacant { next: u32 },
    Full(Seat<K, C>),
}

/// How an [`Each`] makes a child for a new key.
pub trait Maker<K, C> {
    /// True when children talk to each other through the `Each`.
    const AMONG: bool;
    /// A child for `key`, or nothing to decline it. `cx` already names the
    /// child's own account and path.
    fn make(&mut self, key: &K, cx: &mut Cx<'_, '_>) -> Option<C>;
}

/// For an [`Each`] on a side that may lose things: `route` reads the key
/// from what arrives, and `make` makes a child for a new key. What a child
/// does not take, or its account has no room for, is given back to the
/// memory and counted.
#[derive(Clone, Copy, Debug)]
pub struct By<R, M> {
    /// The key of something from below, or nothing to drop it.
    pub route: R,
    /// A child for a new key, or nothing to decline it.
    pub make: M,
}

/// For an [`Each`] on a keyed side: the machine below names the key of
/// everything it gives and keeps a line per key. A child that takes
/// nothing leaves its line in that machine, and the other children carry
/// on.
#[derive(Clone, Copy, Debug)]
pub struct Keys<M>(pub M);

/// For an [`Each`] on a keyed side whose children also talk to each other.
/// Each child's upper side is keyed by the same keys. A child that says a
/// key is ready opens that child, and the `Each` carries each message by
/// pulling it from the one child and stepping the other with it, when the
/// other takes.
#[derive(Clone, Copy, Debug)]
pub struct Among<M>(pub M);

/// The functions of a maker are code, and a fork gets a clone of them.
impl<R: Clone, M: Clone> Fork for By<R, M> {
    fn fork(&self) -> Self {
        self.clone()
    }
}

impl<M: Clone> Fork for Keys<M> {
    fn fork(&self) -> Self {
        self.clone()
    }
}

impl<M: Clone> Fork for Among<M> {
    fn fork(&self) -> Self {
        self.clone()
    }
}

impl<K, C, R, M: FnMut(&K, &mut Cx<'_, '_>) -> Option<C>> Maker<K, C> for By<R, M> {
    const AMONG: bool = false;
    fn make(&mut self, key: &K, cx: &mut Cx<'_, '_>) -> Option<C> {
        (self.make)(key, cx)
    }
}

impl<K, C, M: FnMut(&K, &mut Cx<'_, '_>) -> Option<C>> Maker<K, C> for Keys<M> {
    const AMONG: bool = false;
    fn make(&mut self, key: &K, cx: &mut Cx<'_, '_>) -> Option<C> {
        (self.0)(key, cx)
    }
}

impl<K, C, M: FnMut(&K, &mut Cx<'_, '_>) -> Option<C>> Maker<K, C> for Among<M> {
    const AMONG: bool = true;
    fn make(&mut self, key: &K, cx: &mut Cx<'_, '_>) -> Option<C> {
        (self.0)(key, cx)
    }
}

/// A table of children, one per key, found or made by a function.
///
/// The `Each` has an account of its own under the account it is stepped
/// with, and every child has an account under that. The table, its index
/// and the timer heap are charged to the `Each`'s account as they grow. A
/// child that says it is finished is removed and its account closed, which
/// gives back everything it held.
///
/// In one turn each child gets at most [`TURN`] units of work. A child
/// with work left over is stepped again in the next turn, and the `Each`
/// says so with [`Next::more`].
#[derive(Fork)]
pub struct Each<K, Make, C: Machine> {
    make: Make,
    /// The table.
    slots: Vec<Slot<K, C>>,
    /// The places of the children, in key order.
    index: Vec<u32>,
    /// The places of the children that want the time, soonest first.
    heap: Vec<u32>,
    free: u32,
    lines: PerLine<Link>,
    account: Option<AccountId>,
    limit: usize,
    child_limit: usize,
    lent_down: u32,
    lent_up: u32,
    ticks: u64,
    /// True when a turn ran out with a message between children still to
    /// carry.
    left: bool,
    /// What arrived and was given back to the memory or left untaken,
    /// because no child took it.
    pub dropped: u64,
    /// The keys no child was made for.
    pub refused: u64,
}

impl<K, Make, C: Machine> Each<K, Make, C> {
    /// An empty table.
    pub fn new(make: Make) -> Self {
        Each {
            make,
            slots: Vec::new(),
            index: Vec::new(),
            heap: Vec::new(),
            free: NONE,
            lines: PerLine::all(LOOSE),
            account: None,
            limit: usize::MAX,
            child_limit: usize::MAX,
            lent_down: NONE,
            lent_up: NONE,
            ticks: 0,
            left: false,
            dropped: 0,
            refused: 0,
        }
    }

    /// Sets the limit of the account that holds the table and every
    /// child's account.
    pub fn limit(mut self, bytes: usize) -> Self {
        self.limit = bytes;
        self
    }

    /// Sets the limit of each child's account.
    pub fn child_limit(mut self, bytes: usize) -> Self {
        self.child_limit = bytes;
        self
    }

    /// The account of the `Each`, once it has been stepped.
    pub fn account(&self) -> Option<AccountId> {
        self.account
    }

    /// The number of children.
    pub fn len(&self) -> usize {
        self.index.len()
    }

    /// True when there are no children.
    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    fn seat(&self, slot: u32) -> Option<&Seat<K, C>> {
        match self.slots.get(slot as usize)? {
            Slot::Full(seat) => Some(seat),
            Slot::Vacant { .. } => None,
        }
    }

    fn seat_mut(&mut self, slot: u32) -> Option<&mut Seat<K, C>> {
        match self.slots.get_mut(slot as usize)? {
            Slot::Full(seat) => Some(seat),
            Slot::Vacant { .. } => None,
        }
    }

    fn enter(&mut self, which: Which, slot: u32) {
        let tail = self.lines.of(which).prev;
        let Some(seat) = self.seat_mut(slot) else {
            return;
        };
        if seat.lines & which.bit() != 0 {
            return;
        }
        seat.lines |= which.bit();
        *seat.links.of_mut(which) = Link {
            prev: tail,
            next: NONE,
        };
        match self.seat_mut(tail) {
            Some(last) => last.links.of_mut(which).next = slot,
            None => self.lines.of_mut(which).next = slot,
        }
        self.lines.of_mut(which).prev = slot;
    }

    fn leave(&mut self, which: Which, slot: u32) {
        let Some(seat) = self.seat_mut(slot) else {
            return;
        };
        if seat.lines & which.bit() == 0 {
            return;
        }
        seat.lines &= !which.bit();
        let Link { prev, next } = seat.links.of(which);
        match self.seat_mut(prev) {
            Some(before) => before.links.of_mut(which).next = next,
            None => self.lines.of_mut(which).next = next,
        }
        match self.seat_mut(next) {
            Some(after) => after.links.of_mut(which).prev = prev,
            None => self.lines.of_mut(which).prev = prev,
        }
    }

    /// The first child in a line. A line's `next` is its head and its
    /// `prev` is its tail.
    fn head(&self, which: Which) -> Option<&Seat<K, C>> {
        self.seat(self.lines.of(which).next)
    }

    fn gives(&self, which: Which) -> Gives {
        match self.head(which) {
            Some(_) => Gives::Item,
            None => Gives::Nothing,
        }
    }

    fn when(&self, slot: u32) -> u64 {
        self.seat(slot)
            .and_then(|seat| seat.next.at)
            .map_or(u64::MAX, |at| at.0)
    }

    fn put(&mut self, at: usize, slot: u32) {
        if let Some(place) = self.heap.get_mut(at) {
            *place = slot;
        }
        if let (Some(seat), Ok(at)) = (self.seat_mut(slot), u32::try_from(at)) {
            seat.heap_at = at;
        }
    }

    /// Moves the child at one place of the heap up or down to where its
    /// time belongs.
    fn sift(&mut self, mut at: usize) {
        while at > 0 {
            let above = (at - 1) / 2;
            let (Some(&low), Some(&high)) = (self.heap.get(at), self.heap.get(above)) else {
                return;
            };
            if self.when(low) >= self.when(high) {
                break;
            }
            self.put(at, high);
            self.put(above, low);
            at = above;
        }
        loop {
            let mut least = at;
            for child in [
                at.saturating_mul(2).saturating_add(1),
                at.saturating_mul(2).saturating_add(2),
            ] {
                if let (Some(&one), Some(&other)) = (self.heap.get(child), self.heap.get(least))
                    && self.when(one) < self.when(other)
                {
                    least = child;
                }
            }
            let (Some(&high), Some(&low)) = (self.heap.get(at), self.heap.get(least)) else {
                return;
            };
            if least == at {
                return;
            }
            self.put(at, low);
            self.put(least, high);
            at = least;
        }
    }

    fn unschedule(&mut self, slot: u32) {
        let Some(seat) = self.seat_mut(slot) else {
            return;
        };
        if seat.heap_at == NONE {
            return;
        }
        let at = seat.heap_at as usize;
        seat.heap_at = NONE;
        let Some(last) = self.heap.pop() else {
            return;
        };
        if last != slot {
            self.put(at, last);
            self.sift(at);
        }
    }

    /// Puts a child where its next time belongs in the heap, or takes it
    /// out when it wants no time.
    fn schedule(&mut self, slot: u32) {
        let Some(seat) = self.seat(slot) else {
            return;
        };
        match (seat.next.at.is_some(), seat.heap_at) {
            (true, NONE) => {
                let at = self.heap.len();
                if at < self.heap.capacity() {
                    self.heap.push(slot);
                    self.put(at, slot);
                    self.sift(at);
                }
            }
            (true, at) => self.sift(at as usize),
            (false, _) => self.unschedule(slot),
        }
    }

    /// The soonest time a child wants.
    fn at(&self) -> Option<Time> {
        self.heap
            .first()
            .and_then(|&slot| self.seat(slot))
            .and_then(|seat| seat.next.at)
    }
}

impl<K: Copy + Ord, Make, C: Machine> Each<K, Make, C> {
    fn find(&self, key: &K) -> Result<usize, usize> {
        self.index.binary_search_by(|&slot| match self.seat(slot) {
            Some(seat) => seat.key.cmp(key),
            None => Ordering::Less,
        })
    }

    fn lookup(&self, key: &K) -> Option<u32> {
        self.find(key)
            .ok()
            .and_then(|at| self.index.get(at).copied())
    }

    /// The child of a key.
    pub fn get(&self, key: &K) -> Option<&C> {
        self.lookup(key)
            .and_then(|slot| self.seat(slot))
            .map(|seat| &seat.child)
    }

    /// The account of a key's child.
    pub fn account_of(&self, key: &K) -> Option<AccountId> {
        self.lookup(key)
            .and_then(|slot| self.seat(slot))
            .map(|seat| seat.account)
    }

    /// Ends a child where it stands: takes it out of the table and closes
    /// its account, which gives back every buffer it held. The child is
    /// not stepped. It is returned as it was.
    pub fn end(&mut self, key: &K, mem: &mut Mem<'_>) -> Option<C> {
        let slot = self.lookup(key)?;
        self.remove(slot, mem)
    }

    fn remove(&mut self, slot: u32, mem: &mut Mem<'_>) -> Option<C> {
        let key = self.seat(slot)?.key;
        for which in Which::ALL {
            self.leave(which, slot);
        }
        self.unschedule(slot);
        if let Ok(at) = self.find(&key) {
            self.index.remove(at);
        }
        if self.lent_down == slot {
            self.lent_down = NONE;
        }
        if self.lent_up == slot {
            self.lent_up = NONE;
        }
        let old = core::mem::replace(
            self.slots.get_mut(slot as usize)?,
            Slot::Vacant { next: self.free },
        );
        self.free = slot;
        match old {
            Slot::Full(seat) => {
                mem.close(seat.account);
                Some(seat.child)
            }
            Slot::Vacant { .. } => None,
        }
    }
}

impl<K: Copy + Ord, Make: Maker<K, C>, C: Machine> Each<K, Make, C> {
    /// After a child was stepped or told something: removes it if it is
    /// finished, and otherwise puts it in the heap and in exactly the
    /// lines whose conditions hold for it.
    fn note(&mut self, slot: u32, cx: &mut Cx<'_, '_>) {
        let Some(seat) = self.seat(slot) else {
            return;
        };
        let (next, told) = (seat.next, seat.told);
        let tired = seat.turn == cx.turn && seat.spent >= TURN;
        if next.done {
            self.remove(slot, cx.mem);
            return;
        }
        self.schedule(slot);
        let up = if Make::AMONG {
            next.above.gives != Gives::Nothing
        } else {
            next.above.gives == Gives::Fact
                || (next.above.gives == Gives::Item && told & SAID_UP == 0)
        };
        let above = if Make::AMONG {
            matches!(next.above.takes, Takes::Key(_))
        } else {
            told & ABOVE != 0 && next.above.takes == Takes::Next
        };
        for (which, stands) in [
            (Which::Run, next.more || tired),
            (
                Which::Down,
                next.below.gives != Gives::Nothing && told & SAID_DOWN == 0,
            ),
            (Which::Up, up),
            (
                Which::Below,
                !tired && told & BELOW != 0 && next.below.takes == Takes::Next,
            ),
            (Which::Above, !tired && above),
        ] {
            if stands {
                self.enter(which, slot);
            } else {
                self.leave(which, slot);
            }
        }
    }

    fn tell(&mut self, slot: u32, bit: u8, on: bool, cx: &mut Cx<'_, '_>) {
        if let Some(seat) = self.seat_mut(slot) {
            if on {
                seat.told |= bit;
            } else {
                seat.told &= !bit;
            }
        }
        self.note(slot, cx);
    }

    /// Counts one unit of a child's turn. False when its turn, or the turn
    /// of what contains the `Each`, is spent.
    fn spend(&mut self, slot: u32, cx: &mut Cx<'_, '_>) -> bool {
        let Some(seat) = self.seat_mut(slot) else {
            return false;
        };
        if seat.turn != cx.turn {
            seat.turn = cx.turn;
            seat.spent = 0;
        }
        if seat.spent >= TURN || cx.work == 0 {
            return false;
        }
        seat.spent += 1;
        cx.work -= 1;
        true
    }

    /// Steps one child, with its own account, its own path, and what is
    /// left of its turn. What goes into the child is charged to the
    /// child's account from here on, and what comes out of it to the
    /// account the `Each` was stepped with. So every buffer is charged to
    /// the account that holds it, and a child's account can be closed the
    /// moment the child is gone.
    fn run(&mut self, slot: u32, input: In<C>, cx: &mut Cx<'_, '_>) -> Out<C> {
        let Some(seat) = self.seat_mut(slot) else {
            return Output::of(Next::IDLE);
        };
        if seat.turn != cx.turn {
            seat.turn = cx.turn;
            seat.spent = 0;
        }
        if !cx.path.push(slot) {
            return Output::of(Next::IDLE);
        }
        let (outer_work, outer_account) = (cx.work, cx.account);
        let allowed = TURN.saturating_sub(seat.spent).min(outer_work);
        cx.work = allowed;
        cx.account = seat.account;
        match &input {
            Input::Below(item) => {
                item.hand(cx.mem, seat.account);
            }
            Input::Above(item) => {
                item.hand(cx.mem, seat.account);
            }
            _ => {}
        }
        let out = seat.child.step(cx, input);
        match &out.gave {
            Gave::Down(item) => {
                item.hand(cx.mem, outer_account);
            }
            Gave::Up(item) => {
                item.hand(cx.mem, outer_account);
            }
            Gave::Nothing => {}
        }
        let worked = allowed.saturating_sub(cx.work);
        seat.spent = seat.spent.saturating_add(worked);
        seat.next = out.next;
        cx.work = outer_work.saturating_sub(worked);
        cx.account = outer_account;
        cx.path.pop();
        self.note(slot, cx);
        out
    }

    /// Makes sure the table can hold one more child, charging its growth
    /// to the `Each`'s account. Returns that account.
    fn room(&mut self, cx: &mut Cx<'_, '_>) -> Option<AccountId> {
        let account = match self.account {
            Some(account) => account,
            None => {
                let account = cx.mem.open(cx.account, self.limit)?;
                self.account = Some(account);
                account
            }
        };
        if self.free == NONE && self.slots.len() == self.slots.capacity() {
            let more = self.slots.capacity().max(4);
            let each = size_of::<Slot<K, C>>().checked_add(2 * size_of::<u32>())?;
            let bytes = more.checked_mul(each)?;
            if !cx.mem.charge(account, bytes) {
                return None;
            }
            let grown = self.slots.try_reserve_exact(more).is_ok() && {
                let all = self.slots.capacity();
                self.index
                    .try_reserve_exact(all.saturating_sub(self.index.len()))
                    .is_ok()
                    && self
                        .heap
                        .try_reserve_exact(all.saturating_sub(self.heap.len()))
                        .is_ok()
            };
            if !grown {
                cx.mem.release(account, bytes);
                return None;
            }
        }
        Some(account)
    }

    /// The place of a key's child, making the child when the key is new.
    fn open(&mut self, key: K, cx: &mut Cx<'_, '_>) -> Option<u32> {
        let at = match self.find(&key) {
            Ok(at) => return self.index.get(at).copied(),
            Err(at) => at,
        };
        let made = self.make_at(key, at, cx);
        if made.is_none() {
            self.refused = self.refused.saturating_add(1);
        }
        made
    }

    fn make_at(&mut self, key: K, at: usize, cx: &mut Cx<'_, '_>) -> Option<u32> {
        let each = self.room(cx)?;
        let slot = if self.free == NONE {
            u32::try_from(self.slots.len())
                .ok()
                .filter(|&slot| slot != NONE)?
        } else {
            self.free
        };
        let account = cx.mem.open(each, self.child_limit)?;
        let outer = cx.account;
        cx.account = account;
        let child = if cx.path.push(slot) {
            let child = self.make.make(&key, cx);
            cx.path.pop();
            child
        } else {
            None
        };
        cx.account = outer;
        let Some(child) = child else {
            cx.mem.close(account);
            return None;
        };
        let seat = Slot::Full(Seat {
            key,
            child,
            next: Next::START,
            account,
            heap_at: NONE,
            links: PerLine::all(LOOSE),
            lines: 0,
            told: 0,
            turn: cx.turn,
            spent: 0,
            ticked: 0,
        });
        match self.slots.get_mut(slot as usize) {
            Some(old) => {
                if let Slot::Vacant { next } = old {
                    self.free = *next;
                }
                *old = seat;
            }
            None => self.slots.push(seat),
        }
        if at <= self.index.len() {
            self.index.insert(at, slot);
        }
        self.run(slot, Input::Time, cx);
        self.seat(slot).map(|_| slot)
    }

    /// Steps the children whose time has come, and then the children with
    /// work left over. Each is stepped at most once in each of the two
    /// passes.
    fn tick(&mut self, cx: &mut Cx<'_, '_>) {
        self.ticks = self.ticks.wrapping_add(1);
        let pass = self.ticks;
        while let Some(&slot) = self.heap.first() {
            let Some(seat) = self.seat_mut(slot) else {
                break;
            };
            if seat.ticked == pass || seat.next.at.is_none_or(|at| at > cx.now) {
                break;
            }
            seat.ticked = pass;
            self.run(slot, Input::Time, cx);
        }
        self.ticks = self.ticks.wrapping_add(1);
        let pass = self.ticks;
        loop {
            let slot = self.lines.of(Which::Run).next;
            let Some(seat) = self.seat_mut(slot) else {
                break;
            };
            if seat.ticked == pass {
                break;
            }
            seat.ticked = pass;
            let tired = seat.turn == cx.turn && seat.spent >= TURN;
            self.leave(Which::Run, slot);
            if tired {
                self.enter(Which::Run, slot);
            } else {
                self.run(slot, Input::Time, cx);
            }
        }
    }

    /// Sends "try again" one step further down the path in the context.
    fn retry(&mut self, cx: &mut Cx<'_, '_>) {
        let whole = cx.to;
        if let Some((&slot, rest)) = whole.split_first() {
            cx.to = rest;
            self.run(slot, Input::Retry, cx);
            cx.to = whole;
        }
    }

    /// Something from a keyed lower side.
    fn below_keyed(&mut self, told: Told<K, FromBelow<C>>, cx: &mut Cx<'_, '_>) -> usize {
        match told {
            Told::Ready(key) => {
                if let Some(slot) = self.open(key, cx) {
                    self.tell(slot, BELOW, true, cx);
                }
                0
            }
            Told::Item(key, item) => match self.lookup(&key) {
                Some(slot) => {
                    self.spend(slot, cx);
                    self.run(slot, Input::Below(item), cx).used
                }
                None => {
                    self.dropped = self.dropped.saturating_add(1);
                    0
                }
            },
            Told::Dry(key) => {
                if let Some(slot) = self.lookup(&key) {
                    self.tell(slot, BELOW, false, cx);
                }
                0
            }
        }
    }

    /// Something from the keyed upper side.
    fn above_keyed(&mut self, told: Told<K, FromAbove<C>>, cx: &mut Cx<'_, '_>) -> usize {
        match told {
            Told::Ready(key) => {
                if let Some(slot) = self.open(key, cx) {
                    self.tell(slot, ABOVE, true, cx);
                }
                0
            }
            Told::Item(key, item) => match self.lookup(&key) {
                Some(slot) => {
                    self.spend(slot, cx);
                    self.run(slot, Input::Above(item), cx).used
                }
                None => {
                    self.dropped = self.dropped.saturating_add(1);
                    0
                }
            },
            Told::Dry(key) => {
                if let Some(slot) = self.lookup(&key) {
                    self.tell(slot, ABOVE, false, cx);
                }
                0
            }
        }
    }

    /// A pull on a keyed lower side. Without a key: says which child has
    /// something. With a key: gives that child's next thing, or says its
    /// line is dry.
    fn pull_down_keyed(
        &mut self,
        pick: Option<K>,
        cx: &mut Cx<'_, '_>,
    ) -> Option<Told<K, Down<C>>> {
        let Some(key) = pick else {
            let slot = self.lines.of(Which::Down).next;
            let key = self.seat(slot)?.key;
            self.tell(slot, SAID_DOWN, true, cx);
            return Some(Told::Ready(key));
        };
        if let Some(slot) = self.lookup(&key) {
            if self.seat(slot)?.next.below.gives != Gives::Nothing {
                self.lent_down = slot;
                if let Gave::Down(item) = self.run(slot, Input::PullDown(None), cx).gave {
                    return Some(Told::Item(key, item));
                }
            }
            self.tell(slot, SAID_DOWN, false, cx);
        }
        Some(Told::Dry(key))
    }

    /// A pull on the keyed upper side. Without a key: gives a fact that is
    /// at the head of a child's line, or says which child has something.
    /// With a key: gives that child's next thing, or says its line is dry.
    fn pull_up_keyed(&mut self, pick: Option<K>, cx: &mut Cx<'_, '_>) -> Option<Told<K, Up<C>>> {
        let Some(key) = pick else {
            let slot = self.lines.of(Which::Up).next;
            let seat = self.seat(slot)?;
            let key = seat.key;
            if seat.next.above.gives == Gives::Fact {
                return match self.run(slot, Input::PullUp(None), cx).gave {
                    Gave::Up(fact) => Some(Told::Item(key, fact)),
                    _ => None,
                };
            }
            self.tell(slot, SAID_UP, true, cx);
            return Some(Told::Ready(key));
        };
        if let Some(slot) = self.lookup(&key) {
            if self.seat(slot)?.next.above.gives != Gives::Nothing {
                self.lent_up = slot;
                if let Gave::Up(item) = self.run(slot, Input::PullUp(None), cx).gave {
                    return Some(Told::Item(key, item));
                }
            }
            self.tell(slot, SAID_UP, false, cx);
        }
        Some(Told::Dry(key))
    }

    /// What a keyed lower side takes and gives.
    fn keyed_below(&self) -> Side<K> {
        Side {
            takes: match self.head(Which::Below) {
                Some(seat) => Takes::Key(seat.key),
                None => Takes::Next,
            },
            gives: self.gives(Which::Down),
        }
    }

    /// What the keyed upper side takes and gives.
    fn keyed_above(&self) -> Side<K> {
        Side {
            takes: match self.head(Which::Above) {
                Some(seat) => Takes::Key(seat.key),
                None => Takes::Next,
            },
            gives: self.gives(Which::Up),
        }
    }

    fn more(&self) -> bool {
        self.left || self.head(Which::Run).is_some()
    }
}

impl<K, R, M, C> Machine for Each<K, By<R, M>, C>
where
    K: Copy + Ord + Debug + Fork,
    C: Machine,
    C::Lower: Lossy,
    R: Fn(&Mem<'_>, &FromBelow<C>) -> Option<K>,
    M: FnMut(&K, &mut Cx<'_, '_>) -> Option<C>,
{
    type Lower = C::Lower;
    type Upper = Keyed<K, C::Upper>;
    type Fact = C::Fact;

    fn step(&mut self, cx: &mut Cx<'_, '_>, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(item) => {
                let slot = (self.make.route)(&*cx.mem, &item).and_then(|key| self.open(key, cx));
                let taker = slot.filter(|&slot| {
                    self.seat(slot).is_some_and(|seat| {
                        (seat.next.below.takes != Takes::Nothing
                            || <C::Lower as Kind>::fact(&item).is_some())
                            && item.hand(cx.mem, seat.account)
                    })
                });
                match taker {
                    Some(slot) => used = self.run(slot, Input::Below(item), cx).used,
                    None => {
                        self.dropped = self.dropped.saturating_add(1);
                        <C::Lower as Lossy>::discard(item, cx.mem);
                    }
                }
            }
            Input::Above(told) => used = self.above_keyed(told, cx),
            Input::Time => self.tick(cx),
            Input::Retry => self.retry(cx),
            Input::PullDown(pick) => {
                let slot = self.lines.of(Which::Down).next;
                self.leave(Which::Down, slot);
                self.lent_down = slot;
                if let Gave::Down(item) = self.run(slot, Input::PullDown(pick), cx).gave {
                    gave = Gave::Down(item);
                }
            }
            Input::PullUp(pick) => {
                if let Some(told) = self.pull_up_keyed(pick, cx) {
                    gave = Gave::Up(told);
                }
            }
            Input::UsedBelow(count) => {
                self.run(self.lent_down, Input::UsedBelow(count), cx);
            }
            Input::UsedAbove(count) => {
                self.run(self.lent_up, Input::UsedAbove(count), cx);
            }
        }
        Output {
            gave,
            used,
            next: Next {
                at: self.at(),
                more: self.more(),
                done: false,
                below: Side {
                    takes: Takes::Next,
                    gives: self.gives(Which::Down),
                },
                above: self.keyed_above(),
            },
        }
    }
}

impl<K, M, C> Machine for Each<K, Keys<M>, C>
where
    K: Copy + Ord + Debug + Fork,
    C: Machine,
    M: FnMut(&K, &mut Cx<'_, '_>) -> Option<C>,
{
    type Lower = Keyed<K, C::Lower>;
    type Upper = Keyed<K, C::Upper>;
    type Fact = C::Fact;

    fn step(&mut self, cx: &mut Cx<'_, '_>, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(told) => used = self.below_keyed(told, cx),
            Input::Above(told) => used = self.above_keyed(told, cx),
            Input::Time => self.tick(cx),
            Input::Retry => self.retry(cx),
            Input::PullDown(pick) => {
                if let Some(told) = self.pull_down_keyed(pick, cx) {
                    gave = Gave::Down(told);
                }
            }
            Input::PullUp(pick) => {
                if let Some(told) = self.pull_up_keyed(pick, cx) {
                    gave = Gave::Up(told);
                }
            }
            Input::UsedBelow(count) => {
                self.run(self.lent_down, Input::UsedBelow(count), cx);
            }
            Input::UsedAbove(count) => {
                self.run(self.lent_up, Input::UsedAbove(count), cx);
            }
        }
        Output {
            gave,
            used,
            next: Next {
                at: self.at(),
                more: self.more(),
                done: false,
                below: self.keyed_below(),
                above: self.keyed_above(),
            },
        }
    }
}

impl<K, M, C, T> Each<K, Among<M>, C>
where
    K: Copy + Ord + Debug + Fork,
    T: Held,
    C: Machine<Upper = Keyed<K, Messages<T, T>>>,
    M: FnMut(&K, &mut Cx<'_, '_>) -> Option<C>,
{
    /// Carries what children have for each other. A child that says a key
    /// is ready has that key's child told, and opened if it is new. A
    /// child that asks for a sibling's line by name is given the next
    /// message of that line, pulled from the sibling in the same breath,
    /// or told the line is dry. Each message costs the sender one unit of
    /// its turn, and asking a key with no child costs the asker one.
    fn carry(&mut self, cx: &mut Cx<'_, '_>) {
        loop {
            let (teller, asker) = (
                self.lines.of(Which::Up).next,
                self.lines.of(Which::Above).next,
            );
            if let Some(from) = self.seat(teller).map(|seat| seat.key) {
                if !self.spend(teller, cx) {
                    self.left = true;
                    return;
                }
                if let Gave::Up(Told::Ready(to)) = self.run(teller, Input::PullUp(None), cx).gave
                    && let Some(slot) = self.open(to, cx)
                {
                    self.run(slot, Input::Above(Told::Ready(from)), cx);
                }
            } else if let Some(seat) = self.seat(asker) {
                let to = seat.key;
                let Takes::Key(from) = seat.next.above.takes else {
                    self.leave(Which::Above, asker);
                    continue;
                };
                let sender = self.lookup(&from);
                if !self.spend(sender.unwrap_or(asker), cx) {
                    self.left = true;
                    return;
                }
                let mut answer = Told::Dry(from);
                if let Some(sender) = sender
                    && let Gave::Up(Told::Item(_, Rise::Item(message))) =
                        self.run(sender, Input::PullUp(Some(to)), cx).gave
                {
                    answer = Told::Item(from, message);
                }
                self.run(asker, Input::Above(answer), cx);
            } else {
                self.left = false;
                return;
            }
        }
    }
}

impl<K, M, C, T> Machine for Each<K, Among<M>, C>
where
    K: Copy + Ord + Debug + Fork,
    T: Held,
    C: Machine<Upper = Keyed<K, Messages<T, T>>>,
    M: FnMut(&K, &mut Cx<'_, '_>) -> Option<C>,
{
    type Lower = Keyed<K, C::Lower>;
    type Upper = Messages<Never, Never>;
    type Fact = C::Fact;

    fn step(&mut self, cx: &mut Cx<'_, '_>, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(told) => used = self.below_keyed(told, cx),
            Input::Above(never) => match never {},
            Input::Time => self.tick(cx),
            Input::Retry => self.retry(cx),
            Input::PullDown(pick) => {
                if let Some(told) = self.pull_down_keyed(pick, cx) {
                    gave = Gave::Down(told);
                }
            }
            Input::UsedBelow(count) => {
                self.run(self.lent_down, Input::UsedBelow(count), cx);
            }
            Input::PullUp(_) | Input::UsedAbove(_) => {}
        }
        self.carry(cx);
        Output {
            gave,
            used,
            next: Next {
                at: self.at(),
                more: self.more(),
                done: false,
                below: self.keyed_below(),
                above: Side::SHUT,
            },
        }
    }
}
