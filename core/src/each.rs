//! One machine per key.

use core::cmp::Ordering;
use core::fmt::Debug;

use fictionet_derive::Fork;

use crate::kind::{Held, Lossy, Rise, Tells, Told};
use crate::machine::{
    Cx, Gave, Gives, In, Input, Machine, Never, Next, NextOf, Out, Output, Side, TURN, Takes, Time,
};
use crate::mem::{AccountId, Backing, Mem, Table};

/// No place: the end of a line, or an empty free list.
const NONE: u32 = u32::MAX;

/// Below said this key's line has something.
const BELOW: u8 = 1;
/// Above said this key's line has something.
const ABOVE: u8 = 2;
/// Below was told this child has something to send down.
const SAID_DOWN: u8 = 4;
/// Above was told this child has something to pass up.
const SAID_UP: u8 = 8;
/// The child was told the time and asked for a time that has already
/// come. It is told the time again in the next turn.
const AGAIN: u8 = 16;

/// The lines a child can stand in. A child stands in a line exactly while
/// the line's condition holds for it, so the head of a line is always a
/// child to act on.
#[derive(Clone, Copy)]
enum Line {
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

impl Line {
    const ALL: [Line; 5] = [Line::Run, Line::Down, Line::Up, Line::Below, Line::Above];

    /// The line's bit in [`Seat::stands`].
    const fn bit(self) -> u8 {
        match self {
            Line::Run => 1,
            Line::Down => 2,
            Line::Up => 4,
            Line::Below => 8,
            Line::Above => 16,
        }
    }
}

/// A line's two ends, or a child's two neighbors in a line. A line's
/// `next` is its head and its `prev` is its tail.
#[derive(Clone, Copy)]
struct Link {
    prev: u32,
    next: u32,
}

const LOOSE: Link = Link {
    prev: NONE,
    next: NONE,
};

/// One link for each line.
#[derive(Clone, Copy)]
struct Links {
    run: Link,
    down: Link,
    up: Link,
    below: Link,
    above: Link,
}

impl Links {
    const LOOSE: Links = Links {
        run: LOOSE,
        down: LOOSE,
        up: LOOSE,
        below: LOOSE,
        above: LOOSE,
    };

    fn of(&self, line: Line) -> Link {
        match line {
            Line::Run => self.run,
            Line::Down => self.down,
            Line::Up => self.up,
            Line::Below => self.below,
            Line::Above => self.above,
        }
    }

    fn of_mut(&mut self, line: Line) -> &mut Link {
        match line {
            Line::Run => &mut self.run,
            Line::Down => &mut self.down,
            Line::Up => &mut self.up,
            Line::Below => &mut self.below,
            Line::Above => &mut self.above,
        }
    }
}

/// One child and what the `Each` keeps about it.
#[derive(Fork)]
struct Seat<K, C: Machine> {
    key: K,
    #[fork]
    child: C,
    /// What the child last said.
    next: NextOf<C>,
    account: AccountId,
    /// Its place in the timer heap.
    heap_at: u32,
    links: Links,
    /// The lines it stands in, one bit each.
    stands: u8,
    /// What it and its two sides were told, one bit each.
    told: u8,
    /// The turn `spent` counts, and the work spent in it.
    turn: u64,
    spent: u32,
    /// The last pass of `tick` that told it the time.
    ticked: u64,
}

impl<K, C: Machine> Seat<K, C> {
    /// The time the child stands in the heap by. A child that wants no
    /// time, or that is told the time again next turn anyway, sorts last.
    fn when(&self) -> Option<Time> {
        if self.told & AGAIN != 0 {
            return None;
        }
        self.next.at
    }
}

#[derive(Fork)]
enum Slot<K, C: Machine> {
    Vacant { next: u32 },
    Full(#[fork] Seat<K, C>),
}

/// The storage of an `Each`, drawn from the allocator.
#[derive(Fork)]
struct Rows<K, C: Machine> {
    /// The table: a child or a hole at each place.
    #[fork]
    slots: Table<Slot<K, C>>,
    /// The places of the children, in key order.
    index: Table<u32>,
    /// The places of the children, the soonest time first.
    heap: Table<u32>,
}

/// How an [`Each`] makes a child for a new key.
pub trait Maker<K, C> {
    /// True when children talk to each other through the `Each`.
    const AMONG: bool;
    /// A child for `key`, or nothing to decline it. `cx` names the child's
    /// own account and path. A child that needs memory takes it in its
    /// first step, which it is given at once.
    fn make(&mut self, key: &K, cx: &Cx) -> Option<C>;
}

/// How a [`By`] reads the key of what arrives from below. It is a trait
/// and not a function because it reads the memory, whatever that is
/// backed by.
pub trait Route<K, T> {
    /// The key of `item`, or nothing to drop it.
    fn route<B: Backing>(&self, mem: &Mem<B>, item: &T) -> Option<K>;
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

impl<K, C, R, M: FnMut(&K, &Cx) -> Option<C>> Maker<K, C> for By<R, M> {
    const AMONG: bool = false;
    fn make(&mut self, key: &K, cx: &Cx) -> Option<C> {
        (self.make)(key, cx)
    }
}

impl<K, C, M: FnMut(&K, &Cx) -> Option<C>> Maker<K, C> for Keys<M> {
    const AMONG: bool = false;
    fn make(&mut self, key: &K, cx: &Cx) -> Option<C> {
        (self.0)(key, cx)
    }
}

impl<K, C, M: FnMut(&K, &Cx) -> Option<C>> Maker<K, C> for Among<M> {
    const AMONG: bool = true;
    fn make(&mut self, key: &K, cx: &Cx) -> Option<C> {
        (self.0)(key, cx)
    }
}

/// A table of children, one per key, found or made by a function.
///
/// The `Each` has an account of its own under the account it is stepped
/// with, and every child has an account under that. The table, its index
/// and the timer heap take their storage from the allocator and are
/// charged to the `Each`'s account as they grow. A child that says it is
/// finished is removed and its account closed, which gives back everything
/// it held.
///
/// In one turn each child gets at most [`TURN`] units of work. A child
/// with work left over is stepped again in the next turn, and the `Each`
/// says so with [`Next::more`].
#[derive(Fork)]
pub struct Each<K, Make, C: Machine> {
    make: Make,
    /// Nothing until the first step, which opens the account.
    #[fork]
    rows: Option<Rows<K, C>>,
    /// The first hole in the table.
    free: u32,
    /// The two ends of each line.
    lines: Links,
    limit: usize,
    child_limit: usize,
    /// The child that last lent something down, and up.
    lent_down: u32,
    lent_up: u32,
    /// The number of the last pass of `tick`.
    pass: u64,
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
            rows: None,
            free: NONE,
            lines: Links::LOOSE,
            limit: usize::MAX,
            child_limit: usize::MAX,
            lent_down: NONE,
            lent_up: NONE,
            pass: 0,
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
        self.rows.as_ref().map(|rows| rows.slots.account())
    }

    /// The number of children.
    pub fn len(&self) -> usize {
        self.rows.as_ref().map_or(0, |rows| rows.index.len())
    }

    /// True when there are no children.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn seat(&self, slot: u32) -> Option<&Seat<K, C>> {
        match self.rows.as_ref()?.slots.as_slice().get(slot as usize)? {
            Slot::Full(seat) => Some(seat),
            Slot::Vacant { .. } => None,
        }
    }

    fn seat_mut(&mut self, slot: u32) -> Option<&mut Seat<K, C>> {
        match self
            .rows
            .as_mut()?
            .slots
            .as_mut_slice()
            .get_mut(slot as usize)?
        {
            Slot::Full(seat) => Some(seat),
            Slot::Vacant { .. } => None,
        }
    }

    /// Puts a child at the tail of a line, unless it stands there already.
    fn enter(&mut self, line: Line, slot: u32) {
        let tail = self.lines.of(line).prev;
        let Some(seat) = self.seat_mut(slot) else {
            return;
        };
        if seat.stands & line.bit() != 0 {
            return;
        }
        seat.stands |= line.bit();
        *seat.links.of_mut(line) = Link {
            prev: tail,
            next: NONE,
        };
        match self.seat_mut(tail) {
            Some(last) => last.links.of_mut(line).next = slot,
            None => self.lines.of_mut(line).next = slot,
        }
        self.lines.of_mut(line).prev = slot;
    }

    /// Takes a child out of a line, if it stands there.
    fn leave(&mut self, line: Line, slot: u32) {
        let Some(seat) = self.seat_mut(slot) else {
            return;
        };
        if seat.stands & line.bit() == 0 {
            return;
        }
        seat.stands &= !line.bit();
        let Link { prev, next } = seat.links.of(line);
        match self.seat_mut(prev) {
            Some(before) => before.links.of_mut(line).next = next,
            None => self.lines.of_mut(line).next = next,
        }
        match self.seat_mut(next) {
            Some(after) => after.links.of_mut(line).prev = prev,
            None => self.lines.of_mut(line).prev = prev,
        }
    }

    /// The first child in a line.
    fn head(&self, line: Line) -> Option<&Seat<K, C>> {
        self.seat(self.lines.of(line).next)
    }

    fn gives(&self, line: Line) -> Gives {
        match self.head(line) {
            Some(_) => Gives::Item,
            None => Gives::Nothing,
        }
    }

    /// The time the child at a place stands in the heap by.
    fn when(&self, slot: u32) -> Option<Time> {
        self.seat(slot)?.when()
    }

    /// True when the child at `a` belongs nearer the top of the heap than
    /// the child at `b`.
    fn sooner(&self, a: u32, b: u32) -> bool {
        match (self.when(a), self.when(b)) {
            (Some(a), Some(b)) => a < b,
            (Some(_), None) => true,
            (None, _) => false,
        }
    }

    fn heap_at(&self, at: usize) -> Option<u32> {
        self.rows.as_ref()?.heap.as_slice().get(at).copied()
    }

    /// Writes a child into one place of the heap, and the place into the
    /// child.
    fn place(&mut self, at: usize, slot: u32) {
        if let Some(rows) = self.rows.as_mut()
            && let Some(entry) = rows.heap.as_mut_slice().get_mut(at)
        {
            *entry = slot;
        }
        if let (Some(seat), Ok(at)) = (self.seat_mut(slot), u32::try_from(at)) {
            seat.heap_at = at;
        }
    }

    /// Moves the child at one place of the heap up or down to where its
    /// time belongs.
    fn sift(&mut self, mut at: usize) {
        while let Some(parent) = at.checked_sub(1).map(|above| above / 2) {
            let (Some(low), Some(high)) = (self.heap_at(at), self.heap_at(parent)) else {
                return;
            };
            if !self.sooner(low, high) {
                break;
            }
            self.place(at, high);
            self.place(parent, low);
            at = parent;
        }
        loop {
            let Some(here) = self.heap_at(at) else {
                return;
            };
            let left = at.saturating_mul(2).saturating_add(1);
            let mut least = (at, here);
            for under in [left, left.saturating_add(1)] {
                if let Some(slot) = self.heap_at(under)
                    && self.sooner(slot, least.1)
                {
                    least = (under, slot);
                }
            }
            if least.0 == at {
                return;
            }
            self.place(at, least.1);
            self.place(least.0, here);
            at = least.0;
        }
    }

    /// The soonest time a child wants.
    fn at(&self) -> Option<Time> {
        self.when(self.heap_at(0)?)
    }
}

impl<K: Copy + Ord, Make, C: Machine> Each<K, Make, C> {
    /// Where a key is in the index, or where it would go.
    fn find(&self, key: &K) -> Result<usize, usize> {
        let Some(rows) = self.rows.as_ref() else {
            return Err(0);
        };
        rows.index
            .as_slice()
            .binary_search_by(|&slot| match self.seat(slot) {
                Some(seat) => seat.key.cmp(key),
                None => Ordering::Less,
            })
    }

    /// The place in the table that the index names at `at`.
    fn indexed(&self, at: usize) -> Option<u32> {
        self.rows.as_ref()?.index.as_slice().get(at).copied()
    }

    fn lookup(&self, key: &K) -> Option<u32> {
        self.indexed(self.find(key).ok()?)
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
    pub fn end<B: Backing>(&mut self, key: &K, mem: &mut Mem<B>) -> Option<C> {
        let slot = self.lookup(key)?;
        self.remove(slot, mem)
    }

    /// Takes a child out of the lines, the heap, the index and the table,
    /// and closes its account.
    fn remove<B: Backing>(&mut self, slot: u32, mem: &mut Mem<B>) -> Option<C> {
        let seat = self.seat(slot)?;
        let (key, heap_at) = (seat.key, seat.heap_at as usize);
        for line in Line::ALL {
            self.leave(line, slot);
        }
        self.rows.as_mut()?.heap.swap_remove(heap_at);
        if let Some(moved) = self.heap_at(heap_at) {
            self.place(heap_at, moved);
            self.sift(heap_at);
        }
        if let Ok(at) = self.find(&key)
            && let Some(rows) = self.rows.as_mut()
        {
            if let Some(tail) = rows.index.as_mut_slice().get_mut(at..) {
                tail.rotate_left(1);
            }
            rows.index.pop();
        }
        if self.lent_down == slot {
            self.lent_down = NONE;
        }
        if self.lent_up == slot {
            self.lent_up = NONE;
        }
        let hole = Slot::Vacant { next: self.free };
        let place = self
            .rows
            .as_mut()?
            .slots
            .as_mut_slice()
            .get_mut(slot as usize)?;
        let old = core::mem::replace(place, hole);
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
    /// finished, and otherwise puts it in exactly the lines whose
    /// conditions hold for it.
    fn note<B: Backing>(&mut self, slot: u32, mem: &mut Mem<B>, cx: &mut Cx) {
        let Some(seat) = self.seat(slot) else {
            return;
        };
        let (next, told) = (seat.next, seat.told);
        let tired = seat.turn == cx.turn && seat.spent >= TURN;
        if next.done {
            self.remove(slot, mem);
            return;
        }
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
        for (line, stands) in [
            (Line::Run, next.more || tired || told & AGAIN != 0),
            (
                Line::Down,
                next.below.gives != Gives::Nothing && told & SAID_DOWN == 0,
            ),
            (Line::Up, up),
            (
                Line::Below,
                !tired && told & BELOW != 0 && next.below.takes == Takes::Next,
            ),
            (Line::Above, !tired && above),
        ] {
            if stands {
                self.enter(line, slot);
            } else {
                self.leave(line, slot);
            }
        }
    }

    /// Sets or clears one of the bits a child's sides were told.
    fn tell<B: Backing>(&mut self, slot: u32, bit: u8, on: bool, mem: &mut Mem<B>, cx: &mut Cx) {
        if let Some(seat) = self.seat_mut(slot) {
            if on {
                seat.told |= bit;
            } else {
                seat.told &= !bit;
            }
        }
        self.note(slot, mem, cx);
    }

    /// Counts one unit of a child's turn. False when its turn, or the turn
    /// of what contains the `Each`, is spent.
    fn spend(&mut self, slot: u32, cx: &mut Cx) -> bool {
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
    /// moment the child is gone. A child whose time changed is moved to
    /// where it now belongs in the heap.
    fn run<B: Backing>(
        &mut self,
        slot: u32,
        input: In<C>,
        mem: &mut Mem<B>,
        cx: &mut Cx,
    ) -> Out<C> {
        let Some(seat) = self.seat_mut(slot) else {
            return Output::of(Next::IDLE);
        };
        if !cx.path.push(slot) {
            return Output::of(Next::IDLE);
        }
        if seat.turn != cx.turn {
            seat.turn = cx.turn;
            seat.spent = 0;
        }
        let (outer_work, outer_account) = (cx.work, cx.account);
        let allowed = TURN.saturating_sub(seat.spent).min(outer_work);
        cx.work = allowed;
        cx.account = seat.account;
        let timed = matches!(input, Input::Time);
        let (was, heap_at) = (seat.when(), seat.heap_at);
        match &input {
            Input::Below(item) => {
                item.hand(mem, seat.account);
            }
            Input::Above(item) => {
                item.hand(mem, seat.account);
            }
            _ => {}
        }
        let out = seat.child.step(mem, cx, input);
        match &out.gave {
            Gave::Down(item) => {
                item.hand(mem, outer_account);
            }
            Gave::Up(item) => {
                item.hand(mem, outer_account);
            }
            Gave::Nothing => {}
        }
        let worked = allowed.saturating_sub(cx.work);
        seat.spent = seat.spent.saturating_add(worked);
        seat.next = out.next;
        if timed && out.next.at.is_some_and(|at| at <= cx.now) {
            seat.told |= AGAIN;
        } else {
            seat.told &= !AGAIN;
        }
        let moved = seat.when() != was;
        cx.work = outer_work.saturating_sub(worked);
        cx.account = outer_account;
        cx.path.pop();
        if moved {
            self.sift(heap_at as usize);
        }
        self.note(slot, mem, cx);
        out
    }

    /// The place of a key's child, making the child when the key is new.
    fn open<B: Backing>(&mut self, key: K, mem: &mut Mem<B>, cx: &mut Cx) -> Option<u32> {
        let at = match self.find(&key) {
            Ok(at) => return self.indexed(at),
            Err(at) => at,
        };
        let made = self.make_at(key, at, mem, cx);
        if made.is_none() {
            self.refused = self.refused.saturating_add(1);
        }
        made
    }

    /// Makes the child of a new key, whose place in the index is `at`.
    /// The room for it in the table, the index and the heap is taken
    /// first, so a child that exists always has its place in all three.
    fn make_at<B: Backing>(
        &mut self,
        key: K,
        at: usize,
        mem: &mut Mem<B>,
        cx: &mut Cx,
    ) -> Option<u32> {
        if self.rows.is_none() {
            let account = mem.open(cx.account, self.limit)?;
            self.rows = Some(Rows {
                slots: Table::new(account),
                index: Table::new(account),
                heap: Table::new(account),
            });
        }
        let rows = self.rows.as_mut()?;
        let fresh = self.free == NONE;
        let slot = if fresh {
            u32::try_from(rows.slots.len())
                .ok()
                .filter(|&slot| slot != NONE)?
        } else {
            self.free
        };
        let heap_at = u32::try_from(rows.heap.len()).ok()?;
        if rows.index.push(mem, slot).is_err() {
            return None;
        }
        if rows.heap.push(mem, slot).is_err() {
            rows.index.pop();
            return None;
        }
        if fresh && rows.slots.push(mem, Slot::Vacant { next: NONE }).is_err() {
            rows.heap.pop();
            rows.index.pop();
            return None;
        }
        let made = mem
            .open(rows.slots.account(), self.child_limit)
            .and_then(|account| {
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
                if child.is_none() {
                    mem.close(account);
                }
                child.map(|child| (account, child))
            });
        let Some((account, child)) = made else {
            if fresh {
                rows.slots.pop();
            }
            rows.heap.pop();
            rows.index.pop();
            return None;
        };
        let place = rows.slots.as_mut_slice().get_mut(slot as usize)?;
        if let Slot::Vacant { next } = place
            && !fresh
        {
            self.free = *next;
        }
        *place = Slot::Full(Seat {
            key,
            child,
            next: Next::START,
            account,
            heap_at,
            links: Links::LOOSE,
            stands: 0,
            told: 0,
            turn: cx.turn,
            spent: 0,
            ticked: 0,
        });
        if let Some(tail) = rows.index.as_mut_slice().get_mut(at..) {
            tail.rotate_right(1);
        }
        self.run(slot, Input::Time, mem, cx);
        self.seat(slot).map(|_| slot)
    }

    /// Tells the time to the children whose time has come, and then to
    /// the children with work left over. Each child is told at most once.
    fn tick<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx) {
        self.pass = self.pass.wrapping_add(1);
        let pass = self.pass;
        while let Some(slot) = self.heap_at(0) {
            if self.when(slot).is_none_or(|at| at > cx.now) {
                break;
            }
            self.leave(Line::Run, slot);
            if let Some(seat) = self.seat_mut(slot) {
                seat.ticked = pass;
            }
            self.run(slot, Input::Time, mem, cx);
        }
        loop {
            let slot = self.lines.of(Line::Run).next;
            let Some(seat) = self.seat_mut(slot) else {
                break;
            };
            if seat.ticked == pass {
                break;
            }
            seat.ticked = pass;
            let tired = seat.turn == cx.turn && seat.spent >= TURN;
            self.leave(Line::Run, slot);
            if tired {
                self.enter(Line::Run, slot);
            } else {
                self.run(slot, Input::Time, mem, cx);
            }
        }
    }

    /// Sends "try again" on to the child at the next place of the way to
    /// the machine that waited.
    fn retry<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx) {
        if let Some(&slot) = cx.to.keys().get(cx.path.keys().len()) {
            self.run(slot, Input::Retry, mem, cx);
        }
    }

    /// Something from a keyed side. `bit` is the bit for that side, and
    /// `input` makes a child's input of what the side carried. Returns the
    /// bytes the child used.
    fn keyed<T, B: Backing>(
        &mut self,
        told: Told<K, T>,
        bit: u8,
        input: impl FnOnce(T) -> In<C>,
        mem: &mut Mem<B>,
        cx: &mut Cx,
    ) -> usize {
        match told {
            Told::Ready(key) => {
                if let Some(slot) = self.open(key, mem, cx) {
                    self.tell(slot, bit, true, mem, cx);
                }
                0
            }
            Told::Item(key, item) => match self.lookup(&key) {
                Some(slot) => {
                    self.spend(slot, cx);
                    self.run(slot, input(item), mem, cx).used
                }
                None => {
                    self.dropped = self.dropped.saturating_add(1);
                    0
                }
            },
            Told::Dry(key) => {
                if let Some(slot) = self.lookup(&key) {
                    self.tell(slot, bit, false, mem, cx);
                }
                0
            }
        }
    }

    /// A pull on a keyed lower side. Without a key: says which child has
    /// something. With a key: gives that child's next thing, or says its
    /// line is dry.
    fn pull_down_keyed<B: Backing>(
        &mut self,
        pick: Option<K>,
        mem: &mut Mem<B>,
        cx: &mut Cx,
    ) -> Option<Told<K, C::ToBelow>> {
        let Some(key) = pick else {
            let slot = self.lines.of(Line::Down).next;
            let key = self.seat(slot)?.key;
            self.tell(slot, SAID_DOWN, true, mem, cx);
            return Some(Told::Ready(key));
        };
        if let Some(slot) = self.lookup(&key) {
            if self.seat(slot)?.next.below.gives != Gives::Nothing {
                self.lent_down = slot;
                if let Gave::Down(item) = self.run(slot, Input::PullDown(None), mem, cx).gave {
                    return Some(Told::Item(key, item));
                }
            }
            self.tell(slot, SAID_DOWN, false, mem, cx);
        }
        Some(Told::Dry(key))
    }

    /// A pull on the keyed upper side. Without a key: gives a fact that is
    /// at the head of a child's line, or says which child has something.
    /// With a key: gives that child's next thing, or says its line is dry.
    fn pull_up_keyed<B: Backing>(
        &mut self,
        pick: Option<K>,
        mem: &mut Mem<B>,
        cx: &mut Cx,
    ) -> Option<Told<K, C::ToAbove>> {
        let Some(key) = pick else {
            let slot = self.lines.of(Line::Up).next;
            let seat = self.seat(slot)?;
            let key = seat.key;
            if seat.next.above.gives == Gives::Fact {
                self.leave(Line::Up, slot);
                return match self.run(slot, Input::PullUp(None), mem, cx).gave {
                    Gave::Up(fact) => Some(Told::Item(key, fact)),
                    Gave::Down(_) | Gave::Nothing => None,
                };
            }
            self.tell(slot, SAID_UP, true, mem, cx);
            return Some(Told::Ready(key));
        };
        if let Some(slot) = self.lookup(&key) {
            if self.seat(slot)?.next.above.gives != Gives::Nothing {
                self.lent_up = slot;
                if let Gave::Up(item) = self.run(slot, Input::PullUp(None), mem, cx).gave {
                    return Some(Told::Item(key, item));
                }
            }
            self.tell(slot, SAID_UP, false, mem, cx);
        }
        Some(Told::Dry(key))
    }

    /// What a keyed side takes and gives. `takes` is the line of children
    /// that take from the side and `gives` the line of those with
    /// something for it.
    fn keyed_side(&self, takes: Line, gives: Line) -> Side<K> {
        Side {
            takes: match self.head(takes) {
                Some(seat) => Takes::Key(seat.key),
                None => Takes::Next,
            },
            gives: self.gives(gives),
        }
    }

    fn more(&self) -> bool {
        self.left || self.head(Line::Run).is_some()
    }
}

impl<K, R, M, C> Machine for Each<K, By<R, M>, C>
where
    K: Copy + Ord + Debug,
    C: Machine<LowerKey = Never>,
    C::FromBelow: Lossy + Tells<C::Fact>,
    R: Route<K, C::FromBelow>,
    M: FnMut(&K, &Cx) -> Option<C>,
{
    type FromBelow = C::FromBelow;
    type ToBelow = C::ToBelow;
    type FromAbove = Told<K, C::FromAbove>;
    type ToAbove = Told<K, C::ToAbove>;
    type LowerKey = Never;
    type UpperKey = K;
    type Fact = C::Fact;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(item) => {
                let slot = self
                    .make
                    .route
                    .route(&*mem, &item)
                    .and_then(|key| self.open(key, mem, cx));
                let taker = slot.filter(|&slot| {
                    self.seat(slot).is_some_and(|seat| {
                        (seat.next.below.takes != Takes::Nothing || item.fact().is_some())
                            && item.hand(mem, seat.account)
                    })
                });
                match taker {
                    Some(slot) => used = self.run(slot, Input::Below(item), mem, cx).used,
                    None => {
                        self.dropped = self.dropped.saturating_add(1);
                        item.discard(mem);
                    }
                }
            }
            Input::Above(told) => used = self.keyed(told, ABOVE, Input::Above, mem, cx),
            Input::Time => self.tick(mem, cx),
            Input::Retry => self.retry(mem, cx),
            Input::PullDown(_) => {
                // The child goes to the back of the line, so children with
                // something to send take turns.
                let slot = self.lines.of(Line::Down).next;
                self.leave(Line::Down, slot);
                self.lent_down = slot;
                if let Gave::Down(item) = self.run(slot, Input::PullDown(None), mem, cx).gave {
                    gave = Gave::Down(item);
                }
            }
            Input::PullUp(pick) => {
                if let Some(told) = self.pull_up_keyed(pick, mem, cx) {
                    gave = Gave::Up(told);
                }
            }
            Input::UsedBelow(count) => {
                self.run(self.lent_down, Input::UsedBelow(count), mem, cx);
            }
            Input::UsedAbove(count) => {
                self.run(self.lent_up, Input::UsedAbove(count), mem, cx);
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
                    gives: self.gives(Line::Down),
                },
                above: self.keyed_side(Line::Above, Line::Up),
            },
        }
    }
}

impl<K, M, C> Machine for Each<K, Keys<M>, C>
where
    K: Copy + Ord + Debug,
    C: Machine,
    M: FnMut(&K, &Cx) -> Option<C>,
{
    type FromBelow = Told<K, C::FromBelow>;
    type ToBelow = Told<K, C::ToBelow>;
    type FromAbove = Told<K, C::FromAbove>;
    type ToAbove = Told<K, C::ToAbove>;
    type LowerKey = K;
    type UpperKey = K;
    type Fact = C::Fact;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(told) => used = self.keyed(told, BELOW, Input::Below, mem, cx),
            Input::Above(told) => used = self.keyed(told, ABOVE, Input::Above, mem, cx),
            Input::Time => self.tick(mem, cx),
            Input::Retry => self.retry(mem, cx),
            Input::PullDown(pick) => {
                if let Some(told) = self.pull_down_keyed(pick, mem, cx) {
                    gave = Gave::Down(told);
                }
            }
            Input::PullUp(pick) => {
                if let Some(told) = self.pull_up_keyed(pick, mem, cx) {
                    gave = Gave::Up(told);
                }
            }
            Input::UsedBelow(count) => {
                self.run(self.lent_down, Input::UsedBelow(count), mem, cx);
            }
            Input::UsedAbove(count) => {
                self.run(self.lent_up, Input::UsedAbove(count), mem, cx);
            }
        }
        Output {
            gave,
            used,
            next: Next {
                at: self.at(),
                more: self.more(),
                done: false,
                below: self.keyed_side(Line::Below, Line::Down),
                above: self.keyed_side(Line::Above, Line::Up),
            },
        }
    }
}

impl<K, M, C, T, F> Each<K, Among<M>, C>
where
    K: Copy + Ord + Debug,
    T: Held,
    C: Machine<FromAbove = Told<K, T>, ToAbove = Told<K, Rise<T, F>>, UpperKey = K>,
    M: FnMut(&K, &Cx) -> Option<C>,
{
    /// Carries what children have for each other. A child that says a key
    /// is ready has that key's child told, and opened if it is new. A
    /// child that asks for a sibling's line by name is given the next
    /// message of that line, pulled from the sibling in the same breath,
    /// or told the line is dry. Each message costs the sender one unit of
    /// its turn, and asking a key with no child costs the asker one. A
    /// fact a child tells is for nothing above the `Each`, and is counted
    /// as dropped.
    fn carry<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx) {
        loop {
            let teller = self.lines.of(Line::Up).next;
            let asker = self.lines.of(Line::Above).next;
            if let Some(from) = self.seat(teller).map(|seat| seat.key) {
                if !self.spend(teller, cx) {
                    self.left = true;
                    return;
                }
                match self.run(teller, Input::PullUp(None), mem, cx).gave {
                    Gave::Up(Told::Ready(to)) => {
                        if let Some(slot) = self.open(to, mem, cx) {
                            self.run(slot, Input::Above(Told::Ready(from)), mem, cx);
                        }
                    }
                    Gave::Up(Told::Item(..)) => self.dropped = self.dropped.saturating_add(1),
                    Gave::Up(Told::Dry(_)) | Gave::Down(_) | Gave::Nothing => {}
                }
            } else if let Some(seat) = self.seat(asker) {
                let to = seat.key;
                let Takes::Key(from) = seat.next.above.takes else {
                    self.leave(Line::Above, asker);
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
                        self.run(sender, Input::PullUp(Some(to)), mem, cx).gave
                {
                    answer = Told::Item(from, message);
                }
                self.run(asker, Input::Above(answer), mem, cx);
            } else {
                self.left = false;
                return;
            }
        }
    }
}

impl<K, M, C, T, F> Machine for Each<K, Among<M>, C>
where
    K: Copy + Ord + Debug,
    T: Held,
    C: Machine<FromAbove = Told<K, T>, ToAbove = Told<K, Rise<T, F>>, UpperKey = K>,
    M: FnMut(&K, &Cx) -> Option<C>,
{
    type FromBelow = Told<K, C::FromBelow>;
    type ToBelow = Told<K, C::ToBelow>;
    type FromAbove = Never;
    type ToAbove = Rise<Never, C::Fact>;
    type LowerKey = K;
    type UpperKey = Never;
    type Fact = C::Fact;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(told) => used = self.keyed(told, BELOW, Input::Below, mem, cx),
            Input::Above(never) => match never {},
            Input::Time => self.tick(mem, cx),
            Input::Retry => self.retry(mem, cx),
            Input::PullDown(pick) => {
                if let Some(told) = self.pull_down_keyed(pick, mem, cx) {
                    gave = Gave::Down(told);
                }
            }
            Input::UsedBelow(count) => {
                self.run(self.lent_down, Input::UsedBelow(count), mem, cx);
            }
            Input::PullUp(_) | Input::UsedAbove(_) => {}
        }
        self.carry(mem, cx);
        Output {
            gave,
            used,
            next: Next {
                at: self.at(),
                more: self.more(),
                done: false,
                below: self.keyed_side(Line::Below, Line::Down),
                above: Side::SHUT,
            },
        }
    }
}
