//! One machine per key.

use core::cmp::Ordering;

use fictionet_derive::Fork;

use crate::kind::{Lossy, Told};
use crate::machine::{
    Cx, Gave, Gives, In, Input, Machine, Next, NextOf, Out, Output, Side, Takes, Time,
};
use crate::mem::{AccountId, Mem, Table};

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
/// When the child was last stepped it had more to do at that time.
const RUNS: u8 = 16;

/// The lines a child can stand in. A child stands in a line exactly while
/// the line's condition holds for it, so the head of a line is always a
/// child to act on. A child that is served leaves its line and joins it
/// again at the back, so the children of a line are served one after another.
#[derive(Clone, Copy)]
enum Line {
    /// Has more to do at this time.
    Run,
    /// Has something to send down that below was not told of.
    TellDown,
    /// Has something to send down.
    HasDown,
    /// Has a fact to pass up, or something to pass up that above was not
    /// told of.
    TellUp,
    /// Has something to pass up.
    HasUp,
    /// Takes from below, and below has something for it.
    Below,
    /// Takes from above, and above has something for it.
    Above,
}

/// How many lines there are.
const LINES: usize = 7;

impl Line {
    const ALL: [Line; LINES] = [
        Line::Run,
        Line::TellDown,
        Line::HasDown,
        Line::TellUp,
        Line::HasUp,
        Line::Below,
        Line::Above,
    ];

    /// The line's place among a child's links.
    const fn at(self) -> usize {
        match self {
            Line::Run => 0,
            Line::TellDown => 1,
            Line::HasDown => 2,
            Line::TellUp => 3,
            Line::HasUp => 4,
            Line::Below => 5,
            Line::Above => 6,
        }
    }

    /// The line's bit in [`Seat::stands`].
    const fn bit(self) -> u8 {
        1 << self.at()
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
struct Links([Link; LINES]);

impl Links {
    const LOOSE: Links = Links([LOOSE; LINES]);

    fn of(&self, line: Line) -> Link {
        self.0.get(line.at()).copied().unwrap_or(LOOSE)
    }

    fn set(&mut self, line: Line, link: Link) {
        if let Some(place) = self.0.get_mut(line.at()) {
            *place = link;
        }
    }

    fn set_next(&mut self, line: Line, next: u32) {
        let prev = self.of(line).prev;
        self.set(line, Link { prev, next });
    }

    fn set_prev(&mut self, line: Line, prev: u32) {
        let next = self.of(line).next;
        self.set(line, Link { prev, next });
    }
}

/// One of an `Each`'s two sides, as the side something is given on.
#[derive(Clone, Copy)]
enum Way {
    Down,
    Up,
}

impl Way {
    /// The line of children the side was not told of.
    const fn tell(self) -> Line {
        match self {
            Way::Down => Line::TellDown,
            Way::Up => Line::TellUp,
        }
    }

    /// The line of children with something for the side.
    const fn has(self) -> Line {
        match self {
            Way::Down => Line::HasDown,
            Way::Up => Line::HasUp,
        }
    }

    /// The bit that says the side was told of a child.
    const fn said(self) -> u8 {
        match self {
            Way::Down => SAID_DOWN,
            Way::Up => SAID_UP,
        }
    }

    /// What a child gives on the side.
    fn gives<L, U>(self, next: &Next<L, U>) -> Gives {
        match self {
            Way::Down => next.below.gives,
            Way::Up => next.above.gives,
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
}

impl<K, C: Machine> Seat<K, C> {
    /// The time the child stands in the heap by. A child that wants no
    /// time, or that stands in the line of children with more to do,
    /// sorts last.
    fn when(&self) -> Option<Time> {
        if self.told & RUNS != 0 {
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
    #[fork]
    index: Table<u32>,
    /// The places of the children, the soonest time first.
    #[fork]
    heap: Table<u32>,
}

/// A table of children, one per key, made by a function.
///
/// Both sides of an `Each` are keyed: everything that crosses them is a
/// [`Told`] that names its key, and the side of each child is the side
/// inside. The machine below names the key of what it gives, as IP names
/// an address and QUIC a stream. `make` builds the child of a new key, or
/// declines it. `cx` names the child's own account and place. A child
/// that needs memory takes it in its first step, which it is given at
/// once.
///
/// A child is made when a side names a key that has none. When a side
/// says [`Told::Ready`] for a key, the `Each` pulls that key by name
/// while the child takes. So a child that takes nothing leaves its line
/// in the machine that feeds it, and the other children carry on.
///
/// Frames and datagrams may be lost, and a machine that gives them keeps
/// no line per key. Over such a machine the `Each` is made
/// [`lossy`](Each::lossy): it then takes the next thing of any key from
/// below, with no `Ready` first.
///
/// A side that keeps to this hands over an [`Told::Item`] only for a key
/// the `Each` named, or when the item is a fact, and the child is stepped
/// with it. A lossy `Each` is handed things it did not name, so it steps
/// a child only when the child takes, and what a child does not take it
/// gives back to the memory and counts in [`Each::dropped`], as it does
/// an item whose key was declined. It cannot tell a fact from data, so
/// over a lossy `Each` a fact for a child that takes nothing is lost with
/// the data.
///
/// What the children have for a side is given two ways, and the taker
/// chooses with its pull. A taker of the next thing of any key
/// ([`Takes::Next`]) is given one child's next thing, and that child goes
/// to the back, so the children take turns. A taker by key
/// ([`Takes::Key`]) is told `Ready` once for each child that has
/// something, and is then given that child's things by name until it
/// hears [`Told::Dry`].
///
/// Children that talk to each other do it through a machine below or
/// above the `Each` that turns what one child gives into something for
/// another key.
///
/// The `Each` has an account of its own under the account it is stepped
/// with, and every child has an account under that, which the child is
/// stepped with. The memory set with [`Each::child_aside`] is set aside
/// for a child's account when the child is made, and a key whose child cannot have that memory is refused. The table, its index and the timer heap take their
/// storage from the allocator and are charged to the `Each`'s account as
/// they grow. A child that says it is finished is removed, and its
/// account is closed at the start of the `Each`'s next step, which gives
/// back everything charged to it. The wait is for what the child gave in
/// its last step: the machine that was handed it has by then been stepped
/// with it and has taken it onto its own account.
///
/// The `Each` moves no charge. What a child takes with its own account is
/// charged to the child. A buffer that crosses the child's edge stays
/// charged where it was until a machine moves it with [`Mem::adopt`]: a
/// child that keeps a buffer it was handed takes it onto its own account,
/// so that its limit counts the buffer and its end gives the buffer back,
/// and a machine outside that keeps a buffer a child made takes it onto
/// its own, so that the child's end does not take the buffer with it.
///
/// One step of an `Each` steps one child, once. With [`Input::Time`] that
/// is a child whose time has come, or else the child that has waited
/// longest among those with more to do, which then goes to the back.
/// While any child has more to do the `Each` says [`Next::more`]. So a
/// child that always has more is stepped once in each round and holds no
/// other child back, and nothing is counted.
#[derive(Fork)]
pub struct Each<K, C: Machine, M> {
    make: M,
    /// Nothing until the first child, which opens the account.
    #[fork]
    rows: Option<Rows<K, C>>,
    /// The first hole in the table.
    free: u32,
    /// The two ends of each line.
    lines: Links,
    /// Children whose last next state reports a memory wait.
    waiting: usize,
    limit: usize,
    child_limit: usize,
    child_aside: usize,
    /// True when it takes the next thing of any key from below.
    lossy: bool,
    /// The account of a child that finished in the last step. It is
    /// closed at the start of the next.
    ended: Option<AccountId>,
    /// What was given for a key and went back to the memory: the key was
    /// declined, or the child did not take.
    pub dropped: u64,
    /// The keys no child was made for.
    pub refused: u64,
}

impl<K, C: Machine, M> Each<K, C, M> {
    /// An empty table whose children `make` builds.
    pub fn new(make: M) -> Self {
        Each {
            make,
            rows: None,
            free: NONE,
            lines: Links::LOOSE,
            waiting: 0,
            limit: usize::MAX,
            child_limit: usize::MAX,
            child_aside: 0,
            lossy: false,
            ended: None,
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

    /// Sets the bytes set aside for each child when it is made. A key
    /// whose child cannot have them is refused.
    pub fn child_aside(mut self, bytes: usize) -> Self {
        self.child_aside = bytes;
        self
    }

    /// For an `Each` over a side that may lose things: it takes the next
    /// thing of any key from below, and what a child does not take is
    /// given back to the memory and counted.
    pub fn lossy(mut self) -> Self {
        self.lossy = true;
        self
    }

    /// The account of the `Each`, once it has a child.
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
        seat.links.set(
            line,
            Link {
                prev: tail,
                next: NONE,
            },
        );
        match self.seat_mut(tail) {
            Some(last) => last.links.set_next(line, slot),
            None => self.lines.set_next(line, slot),
        }
        self.lines.set_prev(line, slot);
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
            Some(before) => before.links.set_next(line, next),
            None => self.lines.set_next(line, next),
        }
        match self.seat_mut(next) {
            Some(after) => after.links.set_prev(line, prev),
            None => self.lines.set_prev(line, prev),
        }
    }

    /// The place of the first child in a line.
    fn first(&self, line: Line) -> u32 {
        self.lines.of(line).next
    }

    /// The first child in a line.
    fn head(&self, line: Line) -> Option<&Seat<K, C>> {
        self.seat(self.first(line))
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

    /// What one side takes and gives. `takes` is the line of children
    /// that take from the side, `any` is true when the side takes the
    /// next thing of any key, and `way` is the side as one that is given
    /// to.
    fn side(&self, takes: Line, any: bool, way: Way) -> Side<K>
    where
        K: Copy,
    {
        Side {
            takes: match self.head(takes) {
                Some(seat) => Takes::Key(seat.key),
                None if any => Takes::Next,
                None => Takes::Nothing,
            },
            gives: if self.head(way.tell()).is_some() {
                Gives::Fact
            } else if self.head(way.has()).is_some() {
                Gives::Item
            } else {
                Gives::Nothing
            },
        }
    }
}

impl<K: Copy + Ord, C: Machine, M> Each<K, C, M>
where
    C::LowerKey: Copy,
    C::UpperKey: Copy,
{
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

    /// The place of a key's child, looked for first at the head of a
    /// line: the child an `Each` named in what it takes is the head of
    /// its line.
    fn lookup_from(&self, line: Line, key: &K) -> Option<u32> {
        match self.head(line) {
            Some(seat) if seat.key == *key => Some(self.first(line)),
            _ => self.lookup(key),
        }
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
    pub fn end(&mut self, key: &K, mem: &mut Mem) -> Option<C> {
        let slot = self.lookup(key)?;
        let (child, account) = self.remove(slot)?;
        mem.close(account);
        Some(child)
    }

    /// Takes a child out of the lines, the heap, the index and the table.
    /// Returns it and its account, which is still open.
    fn remove(&mut self, slot: u32) -> Option<(C, AccountId)> {
        let seat = self.seat(slot)?;
        let (key, heap_at, waited) = (seat.key, seat.heap_at as usize, seat.next.wait);
        if waited {
            self.waiting = self.waiting.saturating_sub(1);
        }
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
            Slot::Full(seat) => Some((seat.child, seat.account)),
            Slot::Vacant { .. } => None,
        }
    }

    /// After a child was stepped or told something: removes it if it is
    /// finished, and otherwise puts it in exactly the lines whose
    /// conditions hold for it.
    fn note(&mut self, slot: u32, mem: &mut Mem) {
        let Some(seat) = self.seat(slot) else {
            return;
        };
        let (next, told) = (seat.next, seat.told);
        if next.done {
            if let Some((_, account)) = self.remove(slot)
                && let Some(earlier) = self.ended.replace(account)
            {
                mem.close(earlier);
            }
            return;
        }
        let stands = seat.stands;
        let down = next.below.gives != Gives::Nothing;
        let up = next.above.gives != Gives::Nothing;
        let mut wants = 0u8;
        for (line, holds) in [
            (Line::Run, told & RUNS != 0),
            (Line::TellDown, down && told & SAID_DOWN == 0),
            (Line::HasDown, down),
            (
                Line::TellUp,
                next.above.gives == Gives::Fact || (up && told & SAID_UP == 0),
            ),
            (Line::HasUp, up),
            (
                Line::Below,
                told & BELOW != 0 && matches!(next.below.takes, Takes::Next),
            ),
            (
                Line::Above,
                told & ABOVE != 0 && matches!(next.above.takes, Takes::Next),
            ),
        ] {
            if holds {
                wants |= line.bit();
            }
        }
        if wants == stands {
            return;
        }
        for line in Line::ALL {
            if (wants ^ stands) & line.bit() == 0 {
                continue;
            }
            if wants & line.bit() != 0 {
                self.enter(line, slot);
            } else {
                self.leave(line, slot);
            }
        }
    }

    /// Sets or clears one of the bits a child's sides were told.
    fn tell(&mut self, slot: u32, bit: u8, on: bool, mem: &mut Mem) {
        if let Some(seat) = self.seat_mut(slot) {
            if on {
                seat.told |= bit;
            } else {
                seat.told &= !bit;
            }
        }
        self.note(slot, mem);
    }

    /// Steps one child once, with its own account and context. A
    /// child whose time changed is moved to where it now belongs in the
    /// heap.
    fn run(&mut self, slot: u32, input: In<C>, mem: &mut Mem, cx: &mut Cx) -> Out<C> {
        let Some(seat) = self.seat_mut(slot) else {
            return Output::of(Next::IDLE);
        };
        let mut child_cx = Cx {
            now: cx.now,
            account: seat.account,
        };
        let (was, heap_at, waited) = (seat.when(), seat.heap_at, seat.next.wait);
        let out = seat.child.step(mem, &mut child_cx, input);
        seat.next = out.next;
        if out.next.due(cx.now) {
            seat.told |= RUNS;
        } else {
            seat.told &= !RUNS;
        }
        let moved = seat.when() != was;
        if out.next.wait != waited {
            if out.next.wait {
                self.waiting = self.waiting.saturating_add(1);
            } else {
                self.waiting = self.waiting.saturating_sub(1);
            }
        }
        if moved {
            self.sift(heap_at as usize);
        }
        self.note(slot, mem);
        out
    }

    /// One step for one child: a child whose time has come, or else the
    /// first of the children with more to do, which then stands at the
    /// back of them.
    fn tick(&mut self, mem: &mut Mem, cx: &mut Cx) {
        let slot = match self.heap_at(0) {
            Some(top) if self.when(top).is_some_and(|at| at <= cx.now) => top,
            _ => self.first(Line::Run),
        };
        self.leave(Line::Run, slot);
        self.run(slot, Input::Time, mem, cx);
    }

    /// Steps children whose last next state reports a memory wait.
    /// Slot positions remain stable when a child finishes.
    fn retry(&mut self, mem: &mut Mem, cx: &mut Cx) {
        let len = self.rows.as_ref().map_or(0, |rows| rows.slots.len());
        for at in 0..len {
            let Ok(slot) = u32::try_from(at) else {
                return;
            };
            if self
                .seat(slot)
                .is_some_and(|seat| seat.next.wait && !seat.next.done)
            {
                self.run(slot, Input::Retry, mem, cx);
            }
        }
    }

    /// A pull on one side. `data` steps a child with a pull for that
    /// side: one that takes the next thing when its flag is true, and
    /// only a fact when it is false.
    fn pulled<T>(
        &mut self,
        pick: Takes<K>,
        way: Way,
        mem: &mut Mem,
        cx: &mut Cx,
        data: impl FnOnce(&mut Self, u32, bool, &mut Mem, &mut Cx) -> Option<T>,
    ) -> Option<Told<K, T>> {
        match pick {
            Takes::Nothing => {
                let slot = self.first(way.tell());
                let seat = self.seat(slot)?;
                let key = seat.key;
                if way.gives(&seat.next) == Gives::Fact {
                    self.leave(way.tell(), slot);
                    return data(self, slot, false, mem, cx).map(|fact| Told::Item(key, fact));
                }
                self.tell(slot, way.said(), true, mem);
                Some(Told::Ready(key))
            }
            Takes::Next => {
                let slot = self.first(way.has());
                let key = self.seat(slot)?.key;
                self.leave(way.has(), slot);
                data(self, slot, true, mem, cx).map(|item| Told::Item(key, item))
            }
            Takes::Key(key) => {
                if let Some(slot) = self.lookup_from(way.has(), &key) {
                    let has = self
                        .seat(slot)
                        .is_some_and(|seat| way.gives(&seat.next) != Gives::Nothing);
                    if has {
                        self.leave(way.has(), slot);
                        if let Some(item) = data(self, slot, true, mem, cx) {
                            return Some(Told::Item(key, item));
                        }
                    }
                    self.tell(slot, way.said(), false, mem);
                }
                Some(Told::Dry(key))
            }
        }
    }
}

impl<K: Copy + Ord, C: Machine, M: FnMut(&K, &Cx) -> Option<C>> Each<K, C, M>
where
    C::LowerKey: Copy,
    C::UpperKey: Copy,
{
    /// The place of a key's child, making the child when the key is new.
    fn open(&mut self, key: K, mem: &mut Mem, cx: &mut Cx) -> Option<u32> {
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

    /// Makes the child of a new key, whose place in the index is `at`,
    /// and gives it its first step. The room for it in the table, the
    /// index and the heap is taken first, so a child that exists always
    /// has its place in all three.
    fn make_at(&mut self, key: K, at: usize, mem: &mut Mem, cx: &mut Cx) -> Option<u32> {
        if self.rows.is_none() {
            let account = mem.open(cx.account, 0, self.limit)?;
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
            .open(rows.slots.account(), self.child_aside, self.child_limit)
            .and_then(|account| {
                let child_cx = Cx {
                    now: cx.now,
                    account,
                };
                let child = (self.make)(&key, &child_cx);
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
        });
        if let Some(tail) = rows.index.as_mut_slice().get_mut(at..) {
            tail.rotate_right(1);
        }
        self.run(slot, Input::Time, mem, cx);
        self.seat(slot).map(|_| slot)
    }

    /// Something a side gave. `bit` is the bit that says the side has
    /// something for a child, `line` the line of children that take from
    /// the side, `any` is true when the side takes the next thing of any
    /// key, and `input` makes a child's input of what the side carried.
    #[allow(clippy::too_many_arguments)]
    fn told<T: Lossy>(
        &mut self,
        told: Told<K, T>,
        bit: u8,
        line: Line,
        any: bool,
        input: impl FnOnce(T) -> In<C>,
        mem: &mut Mem,
        cx: &mut Cx,
    ) {
        match told {
            Told::Ready(key) => {
                if let Some(slot) = self.open(key, mem, cx) {
                    self.tell(slot, bit, true, mem);
                }
            }
            Told::Item(key, item) => {
                let slot = match self.lookup_from(line, &key) {
                    Some(slot) => Some(slot),
                    None => self.open(key, mem, cx),
                };
                let taker = slot.filter(|&slot| {
                    !any || self.seat(slot).is_some_and(|seat| match line {
                        Line::Above => matches!(seat.next.above.takes, Takes::Next),
                        _ => matches!(seat.next.below.takes, Takes::Next),
                    })
                });
                match taker {
                    Some(slot) => {
                        self.leave(line, slot);
                        self.run(slot, input(item), mem, cx);
                    }
                    None => {
                        item.discard(mem);
                        self.dropped = self.dropped.saturating_add(1);
                    }
                }
            }
            Told::Dry(key) => {
                if let Some(slot) = self.lookup(&key) {
                    self.tell(slot, bit, false, mem);
                }
            }
        }
    }
}

/// The pull a child is stepped with: one that takes the next thing, or
/// one that takes only a fact.
fn pick<K>(data: bool) -> Takes<K> {
    if data { Takes::Next } else { Takes::Nothing }
}

impl<K, C, M> Machine for Each<K, C, M>
where
    K: Copy + Ord,
    C: Machine,
    C::LowerKey: Copy,
    C::UpperKey: Copy,
    C::FromBelow: Lossy,
    C::FromAbove: Lossy,
    M: FnMut(&K, &Cx) -> Option<C>,
{
    type FromBelow = Told<K, C::FromBelow>;
    type ToBelow = Told<K, C::ToBelow>;
    type FromAbove = Told<K, C::FromAbove>;
    type ToAbove = Told<K, C::ToAbove>;
    type LowerKey = K;
    type UpperKey = K;
    type Fact = C::Fact;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if let Some(account) = self.ended.take() {
            mem.close(account);
        }
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(told) => {
                let any = self.lossy;
                self.told(told, BELOW, Line::Below, any, Input::Below, mem, cx);
            }
            Input::Above(told) => {
                self.told(told, ABOVE, Line::Above, false, Input::Above, mem, cx);
            }
            Input::Time => self.tick(mem, cx),
            Input::Retry => self.retry(mem, cx),
            Input::PullDown(takes) => {
                let told =
                    self.pulled(
                        takes,
                        Way::Down,
                        mem,
                        cx,
                        |each, slot, data, mem, cx| match each
                            .run(slot, Input::PullDown(pick(data)), mem, cx)
                            .gave
                        {
                            Gave::Down(item) => Some(item),
                            Gave::Up(_) | Gave::Nothing => None,
                        },
                    );
                if let Some(told) = told {
                    gave = Gave::Down(told);
                }
            }
            Input::PullUp(takes) => {
                let told =
                    self.pulled(
                        takes,
                        Way::Up,
                        mem,
                        cx,
                        |each, slot, data, mem, cx| match each
                            .run(slot, Input::PullUp(pick(data)), mem, cx)
                            .gave
                        {
                            Gave::Up(item) => Some(item),
                            Gave::Down(_) | Gave::Nothing => None,
                        },
                    );
                if let Some(told) = told {
                    gave = Gave::Up(told);
                }
            }
        }
        Output {
            gave,
            next: Next {
                at: self.at(),
                more: self.head(Line::Run).is_some(),
                wait: self.waiting > 0,
                done: false,
                below: self.side(Line::Below, self.lossy, Way::Down),
                above: self.side(Line::Above, false, Way::Up),
            },
        }
    }
}
