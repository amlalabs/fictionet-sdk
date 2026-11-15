//! Every order of the allocator's calls, up to a depth, and the walk's
//! controls.
//!
//! A [`World`] is the allocator and what its caller believes about it: the
//! buffers the caller holds, with the bytes it wrote into each and the
//! span each should be charged, its plain counts, the accounts that are
//! open, and the requests it has waiting, oldest first. The belief is
//! kept by rules written here, apart from the allocator's: what each
//! account owes, with what is set aside for it, and so which request has
//! room, which waits, and which is refused for good.
//!
//! After every call the belief is compared with what the allocator says,
//! and the allocator audits its own ledger. Each step forks the memory,
//! so every state is also a fork.
//!
//! A [`Control`] is the same walk over an allocator that is broken in one
//! named way. Each must be caught, or the walk proves nothing.

use alloc::vec;
use alloc::vec::Vec;

use super::{AccountId, Buffer, Fault, Mem, Refused, Size};

const SLAB: usize = Size::Small.bytes();
/// The root's limit: three small slabs.
const LIMIT: usize = 3 * SLAB;
/// The limits of account A, under the root, and of account B, under A.
const LIMITS: [usize; 2] = [2 * SLAB, SLAB];
/// What is set aside for A when it opens. Nothing is set aside for B.
const ASIDE: usize = SLAB;
const PLAIN: usize = SLAB / 2;
/// The room a fresh buffer leaves in front, and the bytes written to it.
const FRONT: usize = 8;
const FILL: usize = 16;

const A: usize = 0;
const B: usize = 1;
const ROOT: usize = 2;

/// How deep the walk goes.
const DEPTH: u32 = 7;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    /// The machine of an account asks for a small buffer, and waits when
    /// there is no room.
    Alloc(usize),
    /// The machine of B asks for a large buffer, which no limit above it
    /// allows.
    Big,
    /// Gives back the oldest, or the newest, buffer the caller holds.
    Free(End),
    /// Cuts the newest buffer in two halves.
    Split,
    /// Shares the oldest buffer with the next account.
    Share,
    /// Moves the oldest buffer to the next account.
    Adopt,
    /// Writes the oldest buffer wherever the allocator lets it.
    Write,
    /// Charges B a plain count, or takes it back.
    Charge,
    Release,
    /// Closes an account, with everything under it.
    Close(usize),
    /// Opens the outermost account that is closed.
    Open,
    /// Takes the next ready waiter's path and asks again from there.
    Retry,
    /// Calls with a buffer that was given back.
    Stale,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Oldest,
    Newest,
}

const OPS: [Op; 17] = [
    Op::Alloc(A),
    Op::Alloc(B),
    Op::Alloc(ROOT),
    Op::Big,
    Op::Free(End::Oldest),
    Op::Free(End::Newest),
    Op::Split,
    Op::Share,
    Op::Adopt,
    Op::Write,
    Op::Charge,
    Op::Release,
    Op::Close(A),
    Op::Close(B),
    Op::Open,
    Op::Retry,
    Op::Stale,
];

/// One way to break the allocator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Control {
    /// The allocator as it is.
    None,
    /// A free that does not give the charge back.
    KeepCharge,
    /// The youngest waiter is readied first.
    YoungestFirst,
    /// Closing an account leaves one of its buffers behind.
    LeaveBehind,
    /// What is set aside for an account is not charged above it.
    AsideUncharged,
    /// A request no limit allows is put in the line.
    NeverQueued,
    /// A share is not kept with the buffer it was made from.
    ShareApart,
}

/// What the caller compares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Checks {
    /// What a caller can see from outside.
    Outside,
    /// The allocator's own audit.
    Audit,
    /// Both.
    Both,
}

/// What a check found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Broken {
    /// An account is not charged what the caller holds on it.
    Charges,
    /// A buffer does not read back the bytes written to it, or is not
    /// held as the caller believes.
    Contents,
    /// The line is not the caller's requests, oldest first, each with a
    /// buffer held exactly when there was room for it in that order.
    Line,
    /// A call that had to succeed did not, or one that had to fail did.
    Refused,
    /// A buffer could write bytes another buffer spans, or could not
    /// write bytes no other spans.
    Shares,
    /// Something of a closed account is still there.
    Closed,
    /// The allocator's audit failed.
    Audit(Fault),
}

/// A buffer the caller holds, and what the caller believes about it.
struct Piece {
    buffer: Buffer,
    who: usize,
    /// Which slab it is on, by the caller's own count of fresh buffers.
    slab: u32,
    /// Its span and where its bytes start, as the calls made on it say.
    lo: usize,
    hi: usize,
    off: usize,
    /// The bytes it should read back.
    bytes: Vec<u8>,
}

impl Piece {
    fn twin(&self) -> Piece {
        Piece {
            buffer: self.buffer.twin(),
            who: self.who,
            slab: self.slab,
            lo: self.lo,
            hi: self.hi,
            off: self.off,
            bytes: self.bytes.clone(),
        }
    }

    fn end(&self) -> usize {
        self.off + self.bytes.len()
    }
}

/// A request the caller has waiting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Wait {
    who: usize,
    /// True once there was room for it, so a buffer is held for it.
    held: bool,
}

struct World {
    mem: Mem,
    ids: [AccountId; 2],
    open: [bool; 2],
    plain: [usize; 2],
    pieces: Vec<Piece>,
    /// Buffers that were given back, by a free or by a close.
    dead: Vec<Buffer>,
    /// The caller's waiting requests, oldest first.
    waits: Vec<Wait>,
    /// How many fresh buffers the caller was given.
    fresh: u32,
    tag: u8,
}

impl World {
    fn start() -> Option<Self> {
        let mut mem = Mem::heap(LIMIT);
        let a = mem.open(mem.root(), ASIDE, LIMITS[A])?;
        let b = mem.open(a, 0, LIMITS[B])?;
        Some(World {
            mem,
            ids: [a, b],
            open: [true, true],
            plain: [0, 0],
            pieces: Vec::new(),
            dead: Vec::new(),
            waits: Vec::new(),
            fresh: 0,
            tag: 0,
        })
    }

    fn copy(&self) -> World {
        World {
            mem: self.mem.fork(&None::<Buffer>).0,
            ids: self.ids,
            open: self.open,
            plain: self.plain,
            pieces: self.pieces.iter().map(Piece::twin).collect(),
            dead: self.dead.iter().map(Buffer::twin).collect(),
            waits: self.waits.clone(),
            fresh: self.fresh,
            tag: self.tag,
        }
    }

    fn id(&self, who: usize) -> AccountId {
        self.ids.get(who).copied().unwrap_or(self.mem.root())
    }

    fn is_open(&self, who: usize) -> bool {
        self.open.get(who).copied().unwrap_or(true)
    }

    /// What account `who` holds itself, by the caller's rules: its
    /// buffers' spans, the buffers held for its waiters, and its plain
    /// count. `extra` is bytes more on one account.
    fn own(&self, who: usize, extra: (usize, usize)) -> usize {
        let pieces: usize = self
            .pieces
            .iter()
            .filter(|piece| piece.who == who)
            .map(|piece| piece.hi - piece.lo)
            .sum();
        let held = self
            .waits
            .iter()
            .filter(|wait| wait.who == who && wait.held)
            .count()
            * SLAB;
        let plain = self.plain.get(who).copied().unwrap_or(0);
        let more = if extra.0 == who { extra.1 } else { 0 };
        pieces + held + plain + more
    }

    /// What account `who` is charged: what it holds, and for the account
    /// under it what that one is charged or what is set aside for it,
    /// whichever is more.
    fn owed(&self, who: usize, extra: (usize, usize)) -> usize {
        let under = match who {
            ROOT if self.open[A] => self.owed(A, extra).max(ASIDE),
            A if self.open[B] => self.owed(B, extra),
            _ => 0,
        };
        self.own(who, extra) + under
    }

    /// True when no open account is charged more than its limit.
    fn within(&self, extra: (usize, usize)) -> bool {
        (!self.open[B] || self.owed(B, extra) <= LIMITS[B])
            && (!self.open[A] || self.owed(A, extra) <= LIMITS[A])
            && self.owed(ROOT, extra) <= LIMIT
    }

    /// True when account `who` is open and can be charged `bytes` more.
    fn fits(&self, who: usize, bytes: usize) -> bool {
        self.is_open(who) && self.within((who, bytes))
    }

    /// The caller's own rule for the line: oldest first, each waiter has
    /// a buffer held as soon as there is room for it.
    fn settle(&mut self) {
        for at in 0..self.waits.len() {
            let wait = self.waits[at];
            if !wait.held && self.fits(wait.who, SLAB) {
                self.waits[at].held = true;
            }
        }
    }

    /// The index of the piece an op works on.
    fn pick(&self, end: End) -> Option<usize> {
        match end {
            End::Oldest => (!self.pieces.is_empty()).then_some(0),
            End::Newest => self.pieces.len().checked_sub(1),
        }
    }

    /// True when the op does something in this state. The others are left
    /// out of the walk.
    fn applies(&self, op: Op) -> bool {
        match op {
            Op::Alloc(_) | Op::Big | Op::Close(_) | Op::Charge | Op::Release => true,
            Op::Free(_) | Op::Split | Op::Share | Op::Adopt | Op::Write => !self.pieces.is_empty(),
            Op::Open => self.open != [true, true],
            Op::Retry => self.mem.ready() > 0,
            Op::Stale => !self.dead.is_empty(),
        }
    }

    /// A fresh buffer the allocator gave: fills it and adds it to what
    /// the caller holds.
    fn take(&mut self, who: usize, mut buffer: Buffer) -> Option<Broken> {
        self.tag = self.tag.wrapping_add(1);
        let bytes = vec![self.tag; FILL];
        if !self.mem.leave_front(&mut buffer, FRONT) || self.mem.append(&mut buffer, &bytes) != FILL
        {
            return Some(Broken::Contents);
        }
        self.fresh += 1;
        self.pieces.push(Piece {
            buffer,
            who,
            slab: self.fresh,
            lo: 0,
            hi: SLAB,
            off: FRONT,
            bytes,
        });
        None
    }

    fn alloc(&mut self, who: usize) -> Option<Broken> {
        let waiting = self.waits.iter().position(|wait| wait.who == who);
        let room = self.fits(who, SLAB);
        let got = self.mem.alloc(self.id(who), Size::Small);
        match (got, waiting) {
            (Ok(buffer), Some(at)) if self.waits[at].held => {
                self.waits.remove(at);
                self.take(who, buffer)
            }
            (Ok(buffer), None) if room => self.take(who, buffer),
            (Err(Refused::Wait), Some(at)) if !self.waits[at].held => None,
            (Err(Refused::Wait), None) if !room && self.is_open(who) => {
                self.waits.push(Wait { who, held: false });
                None
            }
            (Err(Refused::Never), None) if !self.is_open(who) => None,
            _ => Some(Broken::Refused),
        }
    }

    fn free(&mut self, at: usize, control: Control) {
        let piece = self.pieces.remove(at);
        self.dead.push(piece.buffer.twin());
        let account = self.id(piece.who).index;
        self.mem.free(piece.buffer);
        if control == Control::KeepCharge {
            self.mem.add(account, piece.hi - piece.lo);
        }
    }

    fn split(&mut self, at: usize) -> Option<Broken> {
        let piece = &mut self.pieces[at];
        let half = piece.bytes.len() / 2;
        let Some(buffer) = self.mem.split(&mut piece.buffer, half) else {
            return Some(Broken::Refused);
        };
        let cut = piece.off + half;
        let rest = Piece {
            buffer,
            who: piece.who,
            slab: piece.slab,
            lo: cut,
            hi: piece.hi,
            off: cut,
            bytes: piece.bytes.split_off(half),
        };
        piece.hi = cut;
        self.pieces.push(rest);
        None
    }

    fn share(&mut self, at: usize, control: Control) -> Option<Broken> {
        let to = (self.pieces[at].who + 1) % 3;
        let room = self.fits(to, self.pieces[at].bytes.len());
        let piece = &self.pieces[at];
        match self.mem.share(&piece.buffer, self.id(to)) {
            Some(buffer) if room => {
                if control == Control::ShareApart {
                    self.mem.leave(buffer.record);
                }
                let share = Piece {
                    buffer,
                    who: to,
                    slab: piece.slab,
                    lo: piece.off,
                    hi: piece.end(),
                    off: piece.off,
                    bytes: piece.bytes.clone(),
                };
                self.pieces.push(share);
                None
            }
            None if !room => None,
            _ => Some(Broken::Refused),
        }
    }

    fn adopt(&mut self, at: usize) -> Option<Broken> {
        let from = self.pieces[at].who;
        let to = (from + 1) % 3;
        self.pieces[at].who = to;
        let room = self.is_open(to) && self.within((ROOT, 0));
        if !room {
            self.pieces[at].who = from;
        }
        let to = self.id(to);
        let moved = self.pieces[at].buffer.adopt(&mut self.mem, to);
        (moved != room).then_some(Broken::Refused)
    }

    /// The bytes in front of a piece, and behind it, that no other piece
    /// spans, by the caller's rule.
    fn free_room(&self, at: usize) -> (usize, usize) {
        let piece = &self.pieces[at];
        let (mut floor, mut roof) = (piece.lo, piece.hi);
        for (index, other) in self.pieces.iter().enumerate() {
            if index == at || other.slab != piece.slab {
                continue;
            }
            if other.lo < piece.off && other.hi > floor {
                floor = other.hi.min(piece.off);
            }
            if other.hi > piece.end() && other.lo < roof {
                roof = other.lo.max(piece.end());
            }
        }
        (piece.off - floor, roof - piece.end())
    }

    /// True when another piece spans one of this piece's bytes.
    fn spanned(&self, at: usize) -> bool {
        let piece = &self.pieces[at];
        self.pieces.iter().enumerate().any(|(index, other)| {
            index != at
                && other.slab == piece.slab
                && other.lo < piece.end()
                && piece.off < other.hi
        })
    }

    /// Writes a piece wherever the allocator lets it: over its bytes, in
    /// front of them, and behind them. The allocator must let it exactly
    /// where no other piece spans.
    fn write(&mut self, at: usize) -> Option<Broken> {
        self.tag = self.tag.wrapping_add(1);
        let tag = self.tag;
        let (front, back) = self.free_room(at);
        let spanned = self.spanned(at);
        let piece = &mut self.pieces[at];
        if self.mem.headroom(&piece.buffer) != front || self.mem.tailroom(&piece.buffer) != back {
            return Some(Broken::Shares);
        }
        match self.mem.bytes_mut(&piece.buffer) {
            Some(bytes) if !spanned || piece.bytes.is_empty() => {
                bytes.fill(tag);
                piece.bytes.fill(tag);
            }
            None if spanned => {}
            _ => return Some(Broken::Shares),
        }
        if front > 0 {
            if !self.mem.prepend(&mut piece.buffer, &[tag]) {
                return Some(Broken::Shares);
            }
            piece.bytes.insert(0, tag);
            piece.off -= 1;
        }
        if back > 0 {
            if self.mem.append(&mut piece.buffer, &[tag]) != 1 {
                return Some(Broken::Shares);
            }
            piece.bytes.push(tag);
        }
        None
    }

    fn close(&mut self, who: usize, control: Control) -> Option<Broken> {
        let owed = if self.is_open(who) {
            self.owed(who, (ROOT, 0))
        } else {
            0
        };
        if control == Control::LeaveBehind
            && self.is_open(who)
            && let Some(piece) = self.pieces.iter().find(|piece| piece.who == who)
        {
            self.mem.relist(piece.buffer.record, 0);
        }
        let given = self.mem.close(self.id(who));
        let gone = |account: usize| account == who || (who == A && account == B);
        let (dead, kept): (Vec<Piece>, Vec<Piece>) = core::mem::take(&mut self.pieces)
            .into_iter()
            .partition(|piece| gone(piece.who));
        self.pieces = kept;
        self.dead.extend(dead.into_iter().map(|piece| piece.buffer));
        self.waits.retain(|wait| !gone(wait.who));
        for account in [A, B] {
            if gone(account) {
                self.open[account] = false;
                self.plain[account] = 0;
            }
        }
        (given != owed).then_some(Broken::Refused)
    }

    fn open(&mut self, control: Control) -> Option<Broken> {
        if !self.open[A] {
            let room = self.fits(ROOT, ASIDE);
            let root = self.mem.root();
            match self.mem.open(root, ASIDE, LIMITS[A]) {
                Some(id) if room => {
                    if control == Control::AsideUncharged {
                        self.mem.sub(root.index, ASIDE);
                    }
                    self.ids[A] = id;
                    self.open[A] = true;
                    None
                }
                None if !room => None,
                _ => Some(Broken::Refused),
            }
        } else {
            match self.mem.open(self.ids[A], 0, LIMITS[B]) {
                Some(id) => {
                    self.ids[B] = id;
                    self.open[B] = true;
                    None
                }
                None => Some(Broken::Refused),
            }
        }
    }

    fn retry(&mut self) -> Option<Broken> {
        let Some(ready) = self.mem.next_ready() else {
            return Some(Broken::Line);
        };
        let who = self.ids.iter().position(|&id| id == ready).unwrap_or(ROOT);
        if self.id(who) != ready {
            return Some(Broken::Line);
        }
        self.alloc(who)
    }

    fn stale(&mut self) -> Option<Broken> {
        let dead = self.dead.first()?;
        let mut twin = dead.twin();
        let root = self.mem.root();
        let refused = self.mem.share(dead, root).is_none()
            && !dead.adopt(&mut self.mem, root)
            && self.mem.split(&mut twin, 0).is_none()
            && self.mem.bytes_mut(dead).is_none()
            && dead.copy(&mut self.mem).is_none();
        self.mem.free(twin);
        (!refused).then_some(Broken::Refused)
    }

    /// Makes one call, and says when the call itself went wrong.
    fn apply(&mut self, op: Op, control: Control) -> Option<Broken> {
        let reversed = control == Control::YoungestFirst
            && matches!(op, Op::Free(_) | Op::Adopt | Op::Release | Op::Close(_));
        if reversed {
            self.mem.line.reverse();
        }
        let broken = self.call(op, control);
        if reversed {
            self.mem.line.reverse();
        }
        self.settle();
        broken
    }

    fn call(&mut self, op: Op, control: Control) -> Option<Broken> {
        match op {
            Op::Alloc(who) => self.alloc(who),
            Op::Big => {
                let id = self.id(B);
                let got = self.mem.alloc(id, Size::Large);
                if control == Control::NeverQueued && self.is_open(B) {
                    self.mem.line.push(super::Waiter {
                        account: id,
                        size: Size::Large,
                        held: None,
                        told: false,
                    });
                    self.mem.unready += 1;
                }
                (got != Err(Refused::Never)).then_some(Broken::Refused)
            }
            Op::Free(end) => {
                let at = self.pick(end)?;
                self.free(at, control);
                None
            }
            Op::Split => self.split(self.pick(End::Newest)?),
            Op::Share => self.share(self.pick(End::Oldest)?, control),
            Op::Adopt => self.adopt(self.pick(End::Oldest)?),
            Op::Write => self.write(self.pick(End::Oldest)?),
            Op::Charge => {
                let room = self.fits(B, PLAIN);
                if room {
                    self.plain[B] += PLAIN;
                }
                (self.mem.charge(self.ids[B], PLAIN) != room).then_some(Broken::Refused)
            }
            Op::Release => {
                let has = self.open[B] && self.plain[B] >= PLAIN;
                if has {
                    self.plain[B] -= PLAIN;
                }
                (self.mem.release(self.ids[B], PLAIN) != has).then_some(Broken::Refused)
            }
            Op::Close(who) => self.close(who, control),
            Op::Open => self.open(control),
            Op::Retry => self.retry(),
            Op::Stale => self.stale(),
        }
    }

    fn check(&self, checks: Checks) -> Option<Broken> {
        let outside = || self.outside();
        let audit = || self.mem.audit().err().map(Broken::Audit);
        match checks {
            Checks::Outside => outside(),
            Checks::Audit => audit(),
            Checks::Both => outside().or_else(audit),
        }
    }

    /// Compares the caller's belief with what the allocator says.
    fn outside(&self) -> Option<Broken> {
        for who in [A, B, ROOT] {
            let id = self.id(who);
            if !self.is_open(who) {
                if self.mem.used(id) != 0 || self.mem.held(id) != 0 || self.mem.room(id) != 0 {
                    return Some(Broken::Closed);
                }
                continue;
            }
            let none = (ROOT, 0);
            let plain = self.plain.get(who).copied().unwrap_or(0);
            if self.mem.used(id) != self.owed(who, none)
                || self.mem.held(id) != self.own(who, none) - plain
            {
                return Some(Broken::Charges);
            }
            for bytes in [PLAIN, SLAB] {
                if (self.mem.room(id) >= bytes) != self.fits(who, bytes) {
                    return Some(Broken::Charges);
                }
            }
        }
        for piece in &self.pieces {
            if self.mem.bytes(&piece.buffer) != piece.bytes
                || self.mem.holder(&piece.buffer) != Some(self.id(piece.who))
                || self.mem.charged(&piece.buffer) != piece.hi - piece.lo
            {
                return Some(Broken::Contents);
            }
        }
        for dead in &self.dead {
            if self.mem.holder(dead).is_some() || !self.mem.bytes(dead).is_empty() {
                return Some(Broken::Closed);
            }
        }
        let line: Vec<Wait> = self
            .mem
            .line
            .iter()
            .map(|waiter| Wait {
                who: self
                    .ids
                    .iter()
                    .position(|&id| id == waiter.account)
                    .unwrap_or(ROOT),
                held: waiter.held.is_some(),
            })
            .collect();
        let unheld = self.waits.iter().filter(|wait| !wait.held).count();
        if line != self.waits || self.mem.waiting() != unheld {
            return Some(Broken::Line);
        }
        None
    }
}

struct Plan {
    control: Control,
    checks: Checks,
}

/// Walks every op from `world`, `left` deep. Returns the first thing a
/// check found, and counts the states it reached.
fn walk(world: &World, left: u32, plan: &Plan, walked: &mut u64) -> Option<Broken> {
    for op in OPS {
        if !world.applies(op) {
            continue;
        }
        let mut next = world.copy();
        let broken = next
            .apply(op, plan.control)
            .or_else(|| next.check(plan.checks));
        *walked += 1;
        if broken.is_some() {
            return broken;
        }
        if left > 1
            && let Some(broken) = walk(&next, left - 1, plan, walked)
        {
            return Some(broken);
        }
    }
    None
}

fn explore(control: Control, checks: Checks) -> (Option<Broken>, u64) {
    let world = World::start().expect("two accounts");
    let mut walked = 0;
    let broken = world
        .check(checks)
        .or_else(|| walk(&world, DEPTH, &Plan { control, checks }, &mut walked));
    (broken, walked)
}

#[test]
fn every_order_of_calls_keeps_the_ledger() {
    let (broken, walked) = explore(Control::None, Checks::Both);
    assert_eq!(broken, None);
    assert!(walked > u64::from(DEPTH), "the walk went somewhere");
}

#[test]
fn ancestry_requires_live_generations_at_both_ends() -> Result<(), &'static str> {
    let mut mem = Mem::heap(usize::MAX);
    let root = mem.root();
    let parent = mem.open(root, 0, LIMIT).ok_or("missing parent")?;
    let child = mem.open(parent, 0, LIMIT).ok_or("missing child")?;
    let sibling = mem.open(root, 0, LIMIT).ok_or("missing sibling")?;
    assert!(mem.contains(parent, parent));
    assert!(mem.contains(root, child));
    assert!(mem.contains(parent, child));
    assert!(!mem.contains(child, parent));
    assert!(!mem.contains(sibling, child));
    mem.close(parent);
    let replacement = mem.open(root, 0, LIMIT).ok_or("missing replacement")?;
    let descendant = mem
        .open(replacement, 0, LIMIT)
        .ok_or("missing descendant")?;
    assert!(!mem.contains(root, child));
    assert!(!mem.contains(parent, descendant));
    assert!(!mem.contains(replacement, child));
    assert!(mem.contains(replacement, descendant));
    assert!(mem.audit().is_ok());
    Ok(())
}

/// The walk over a broken allocator: what a caller sees from outside
/// finds it, and so does the allocator's own audit.
fn caught(control: Control) {
    let (outside, _) = explore(control, Checks::Outside);
    assert!(outside.is_some(), "{control:?} is not seen from outside");
    let (audit, _) = explore(control, Checks::Audit);
    assert!(
        matches!(audit, Some(Broken::Audit(_))),
        "{control:?} passes the audit: {audit:?}"
    );
}

#[test]
fn a_free_that_keeps_the_charge_is_caught() {
    caught(Control::KeepCharge);
}

#[test]
fn a_buffer_left_behind_by_a_close_is_caught() {
    caught(Control::LeaveBehind);
}

#[test]
fn memory_set_aside_and_not_charged_is_caught() {
    caught(Control::AsideUncharged);
}

#[test]
fn a_request_no_limit_allows_left_in_the_line_is_caught() {
    caught(Control::NeverQueued);
}

#[test]
fn a_share_not_kept_with_its_buffer_is_caught() {
    caught(Control::ShareApart);
}

/// The caller, who knows who asked first, sees a line served out of order.
#[test]
fn readying_the_youngest_waiter_first_is_caught() {
    let (outside, _) = explore(Control::YoungestFirst, Checks::Outside);
    assert!(outside.is_some(), "the wrong waiter is seen from outside");
}
