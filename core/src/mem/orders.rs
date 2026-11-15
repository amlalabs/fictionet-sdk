//! Every order of the allocator's calls, up to six, and the exploration's
//! controls.
//!
//! A [`World`] is the allocator and what its caller believes about it: the
//! buffers the caller holds, with the bytes it wrote into each and the
//! span it should be charged for each, its plain counts, and the requests
//! it has waiting, oldest first. After every call the caller's belief is
//! compared with what the allocator says, and the allocator audits its own
//! ledger.
//!
//! The walk tries every [`Op`] from every state it reaches, six deep, on
//! the heap and on fixed memory. Each step forks the memory, so every
//! state is also a fork.
//!
//! A [`Control`] is the same walk over an allocator that is broken in one
//! named way. Each must be caught, or the walk proves nothing.

use alloc::{vec, vec::Vec};

use super::{AccountId, Backing, Buffer, Fault, Fixed, Heap, Mem, Path, Size};

/// Two small slabs: the third buffer has to wait for a slab.
const BACKING: usize = 2 * SLAB;
const SLAB: usize = Size::Small.bytes();
/// The limits of account A, under the root, and of account B, under A.
/// B has room for one fresh buffer, and for none once it is charged a
/// plain count.
const LIMITS: [usize; 2] = [2 * SLAB, SLAB];
const PLAIN: usize = SLAB / 2;
/// The room a fresh buffer leaves in front, and the bytes written to it.
const FRONT: usize = 8;
const FILL: usize = 16;

const A: usize = 0;
const B: usize = 1;
const ROOT: usize = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    /// The machine of an account asks for a buffer, and waits when there
    /// is none.
    Alloc(usize),
    /// Gives back the oldest, or the newest, buffer the caller holds.
    Free(End),
    /// Cuts the newest buffer in two halves.
    Split,
    /// Shares the oldest buffer with another account.
    Share,
    /// Moves the oldest buffer to the next account.
    Adopt,
    /// Trims the oldest buffer at both ends and writes into the room.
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

const OPS: [Op; 15] = [
    Op::Alloc(A),
    Op::Alloc(B),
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
    /// A slab handed out while it is still on the free list, so it is
    /// handed out twice.
    SlabTwice,
    /// The youngest waiter is readied first.
    YoungestFirst,
    /// Closing an account leaves one of its buffers behind.
    LeaveBehind,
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
    /// A younger waiter was readied while an older one, whose request
    /// was possible, was left waiting.
    Order,
    /// Something of a closed account is still there.
    Closed,
    /// An account is not charged what the caller holds on it.
    Charges,
    /// A slab's count is not the number of buffers on it.
    Slabs,
    /// A buffer does not read back the bytes written to it.
    Contents,
    /// The line is not the caller's requests in the order they were made.
    Line,
    /// A call that had to succeed did not, or one that had to fail did.
    Refused,
    /// The allocator's audit failed.
    Audit(Fault),
}

/// A buffer the caller holds, and what the caller believes about it.
struct Piece {
    buffer: Buffer,
    who: usize,
    /// The bytes it should read back.
    bytes: Vec<u8>,
    /// Its span and where its bytes start, as the calls made on it say.
    lo: usize,
    hi: usize,
    off: usize,
    /// False once it or a buffer it was cut from was shared.
    pure: bool,
}

impl Piece {
    fn twin(&self) -> Piece {
        Piece {
            buffer: self.buffer.twin(),
            who: self.who,
            bytes: self.bytes.clone(),
            lo: self.lo,
            hi: self.hi,
            off: self.off,
            pure: self.pure,
        }
    }
}

/// A backing the walk can copy a memory onto again.
trait Again: Backing + Sized {
    fn again(mem: &Mem<Self>) -> Option<Mem<Self>>;
}

impl Again for Heap {
    fn again(mem: &Mem<Heap>) -> Option<Mem<Heap>> {
        Some(mem.on_heap())
    }
}

impl Again for Fixed {
    fn again(mem: &Mem<Fixed>) -> Option<Mem<Fixed>> {
        mem.onto(vec![0u8; BACKING].into_boxed_slice()).ok()
    }
}

struct World<B> {
    mem: Mem<B>,
    ids: [AccountId; 2],
    open: [bool; 2],
    plain: [usize; 2],
    pieces: Vec<Piece>,
    /// Buffers that were given back, by a free or by a close.
    dead: Vec<Buffer>,
    /// The accounts whose machine is waiting, oldest request first.
    waits: Vec<usize>,
    tag: u8,
}

impl<B: Again> World<B> {
    fn start(mut mem: Mem<B>) -> Option<Self> {
        let a = mem.open(mem.root(), LIMITS[A])?;
        let b = mem.open(a, LIMITS[B])?;
        Some(World {
            mem,
            ids: [a, b],
            open: [true, true],
            plain: [0, 0],
            pieces: Vec::new(),
            dead: Vec::new(),
            waits: Vec::new(),
            tag: 0,
        })
    }

    fn copy(&self) -> Option<World<B>> {
        Some(World {
            mem: B::again(&self.mem)?,
            ids: self.ids,
            open: self.open,
            plain: self.plain,
            pieces: self.pieces.iter().map(Piece::twin).collect(),
            dead: self.dead.iter().map(Buffer::twin).collect(),
            waits: self.waits.clone(),
            tag: self.tag,
        })
    }

    fn id(&self, who: usize) -> AccountId {
        self.ids.get(who).copied().unwrap_or(self.mem.root())
    }

    fn is_open(&self, who: usize) -> bool {
        self.open.get(who).copied().unwrap_or(true)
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
            Op::Alloc(_) | Op::Close(_) | Op::Charge | Op::Release => true,
            Op::Free(_) | Op::Split | Op::Share | Op::Adopt | Op::Write => !self.pieces.is_empty(),
            Op::Open => self.open != [true, true],
            Op::Retry => self.mem.ready() > 0,
            Op::Stale => !self.dead.is_empty(),
        }
    }

    /// The waiters in the line: whose they are, and whether a buffer is
    /// held for each.
    fn line(&self) -> Vec<(usize, bool)> {
        self.mem
            .line
            .iter()
            .map(|waiter| {
                let who = waiter.path.first().map_or(ROOT, |&who| who as usize);
                (who, waiter.held.is_some())
            })
            .collect()
    }

    /// What account `who` should be charged: what the caller holds on it,
    /// its plain count, the buffers held for its waiters, and the
    /// accounts under it.
    fn owed(&self, who: usize) -> usize {
        let pieces: usize = self
            .pieces
            .iter()
            .filter(|piece| piece.who == who)
            .map(|piece| piece.hi - piece.lo)
            .sum();
        let held = self
            .line()
            .iter()
            .filter(|&&(waiter, held)| waiter == who && held)
            .count()
            * SLAB;
        let plain = self.plain.get(who).copied().unwrap_or(0);
        let under = match who {
            ROOT if self.open[A] => self.owed(A),
            A if self.open[B] => self.owed(B),
            _ => 0,
        };
        pieces + held + plain + under
    }

    /// The accounts from `who` up to the root.
    fn chain(who: usize) -> &'static [usize] {
        match who {
            B => &[B, A, ROOT],
            A => &[A, ROOT],
            _ => &[ROOT],
        }
    }

    fn limit(who: usize) -> usize {
        LIMITS.get(who).copied().unwrap_or(BACKING)
    }

    /// Makes one call, and says when the call itself went wrong.
    fn apply(&mut self, op: Op, control: Control) -> Option<Broken> {
        let before = self.line();
        let reversed = control == Control::YoungestFirst
            && matches!(op, Op::Free(_) | Op::Adopt | Op::Release | Op::Close(_));
        if reversed {
            self.mem.line.make_contiguous().reverse();
        }
        let broken = self.call(op, control);
        if reversed {
            self.mem.line.make_contiguous().reverse();
        }
        broken.or_else(|| self.overtaken(&before))
    }

    /// The order rule. Every waiter is asked oldest first, so a waiter
    /// left waiting while a younger one was readied in the same call had
    /// to be short of room on one of its own accounts, even with the
    /// bytes just held for younger waiters given back.
    fn overtaken(&self, before: &[(usize, bool)]) -> Option<Broken> {
        let after = self.line();
        let fresh = |who: usize| before.contains(&(who, false)) && after.contains(&(who, true));
        for (at, &(waiter, held)) in after.iter().enumerate() {
            if held {
                continue;
            }
            let younger: Vec<usize> = after
                .iter()
                .skip(at + 1)
                .map(|&(who, _)| who)
                .filter(|&who| fresh(who))
                .collect();
            if younger.is_empty() {
                continue;
            }
            let short = Self::chain(waiter).iter().any(|&account| {
                let back = younger
                    .iter()
                    .filter(|&&who| Self::chain(who).contains(&account))
                    .count()
                    * SLAB;
                Self::limit(account) + back < self.mem.used(self.id(account)) + SLAB
            });
            if !short {
                return Some(Broken::Order);
            }
        }
        None
    }

    fn call(&mut self, op: Op, control: Control) -> Option<Broken> {
        match op {
            Op::Alloc(who) => self.alloc(who, control),
            Op::Free(end) => {
                let piece = self.pieces.remove(self.pick(end)?);
                self.mem.free(piece.buffer.twin());
                if control == Control::KeepCharge {
                    self.mem.add(self.id(piece.who).index, piece.hi - piece.lo);
                }
                self.dead.push(piece.buffer);
                None
            }
            Op::Split => {
                let piece = self.pieces.last_mut()?;
                let half = piece.bytes.len() / 2;
                let Some(rest) = self.mem.split(&mut piece.buffer, half) else {
                    return Some(Broken::Refused);
                };
                let cut = piece.off + half;
                let rest = Piece {
                    buffer: rest,
                    who: piece.who,
                    bytes: piece.bytes.split_off(half),
                    lo: cut,
                    hi: piece.hi,
                    off: cut,
                    pure: piece.pure,
                };
                piece.hi = cut;
                self.pieces.push(rest);
                None
            }
            Op::Share => {
                let to = match self.pieces.first()?.who {
                    A => B,
                    _ => A,
                };
                let id = self.id(to);
                let piece = self.pieces.first_mut()?;
                let shared = self.mem.share(&piece.buffer, id)?;
                piece.pure = false;
                let shared = Piece {
                    buffer: shared,
                    who: to,
                    bytes: piece.bytes.clone(),
                    lo: piece.off,
                    hi: piece.off + piece.bytes.len(),
                    off: piece.off,
                    pure: false,
                };
                self.pieces.push(shared);
                None
            }
            Op::Adopt => {
                let to = (self.pieces.first()?.who + 1) % 3;
                let id = self.id(to);
                let piece = self.pieces.first_mut()?;
                if self.mem.adopt(&piece.buffer, id) {
                    piece.who = to;
                }
                None
            }
            Op::Write => self.write(),
            Op::Charge => {
                if self.mem.charge(self.ids[B], PLAIN) {
                    self.plain[B] += PLAIN;
                }
                None
            }
            Op::Release => {
                let can = self.open[B] && self.plain[B] >= PLAIN;
                if self.mem.release(self.ids[B], PLAIN) != can {
                    return Some(Broken::Refused);
                }
                if can {
                    self.plain[B] -= PLAIN;
                }
                None
            }
            Op::Close(who) => self.close(who, control),
            Op::Open => {
                let (who, parent) = if self.open[A] {
                    (B, self.ids[A])
                } else {
                    (A, self.mem.root())
                };
                let Some(id) = self.mem.open(parent, Self::limit(who)) else {
                    return Some(Broken::Refused);
                };
                self.ids[who] = id;
                self.open[who] = true;
                None
            }
            Op::Retry => {
                let mut path = Path::new();
                if !self.mem.next_ready(&mut path) {
                    return Some(Broken::Refused);
                }
                let who = path.keys().first().map_or(ROOT, |&who| who as usize);
                match self.mem.alloc(self.id(who), Size::Small, &path) {
                    Some(buffer) => self.take(who, buffer),
                    None => Some(Broken::Refused),
                }
            }
            Op::Stale => {
                let stale = self.dead.last()?;
                let root = self.mem.root();
                self.mem.free(stale.twin());
                let moved = self.mem.adopt(stale, root);
                let cut = self.mem.split(&mut stale.twin(), 0).is_some();
                let shared = self.mem.share(stale, root).is_some();
                (moved || cut || shared).then_some(Broken::Refused)
            }
        }
    }

    fn alloc(&mut self, who: usize, control: Control) -> Option<Broken> {
        let mut path = Path::new();
        path.push(who as u32);
        let Some(buffer) = self.mem.alloc(self.id(who), Size::Small, &path) else {
            if self.is_open(who) && !self.waits.contains(&who) {
                self.waits.push(who);
            }
            return None;
        };
        if control == Control::SlabTwice
            && let Some(slab) = self.mem.records.get(buffer.record as usize).map(|r| r.slab)
        {
            self.mem.spare_slab(slab);
        }
        self.take(who, buffer)
    }

    /// The caller takes a fresh buffer and writes bytes only it knows.
    fn take(&mut self, who: usize, mut buffer: Buffer) -> Option<Broken> {
        self.waits.retain(|&waiter| waiter != who);
        self.tag = self.tag.wrapping_add(1);
        let bytes = vec![self.tag; FILL];
        if !self.mem.leave_front(&mut buffer, FRONT) || self.mem.append(&mut buffer, &bytes) != FILL
        {
            return Some(Broken::Refused);
        }
        self.pieces.push(Piece {
            buffer,
            who,
            bytes,
            lo: 0,
            hi: SLAB,
            off: FRONT,
            pure: true,
        });
        None
    }

    /// Trims two bytes at each end and writes two new ones into the room
    /// that leaves. A buffer that was never shared must take them.
    fn write(&mut self) -> Option<Broken> {
        self.tag = self.tag.wrapping_add(1);
        let new = [self.tag; 2];
        let piece = self.pieces.first_mut()?;
        let front = piece.bytes.len().min(2);
        piece.buffer.skip(front);
        piece.bytes.drain(..front);
        piece.off += front;
        let fits = self.mem.headroom(&piece.buffer) >= 2;
        if self.mem.prepend(&mut piece.buffer, &new) != fits || (piece.pure && !fits) {
            return Some(Broken::Refused);
        }
        if fits {
            piece.bytes.splice(..0, new);
            piece.off -= 2;
        }
        let back = piece.bytes.len().min(2);
        piece.buffer.chop(back);
        piece.bytes.truncate(piece.bytes.len() - back);
        let room = self.mem.tailroom(&piece.buffer).min(2);
        let wrote = self.mem.append(&mut piece.buffer, &new);
        if wrote != room || (piece.pure && wrote < back) {
            return Some(Broken::Refused);
        }
        piece.bytes.extend(new.iter().take(wrote));
        None
    }

    fn close(&mut self, who: usize, control: Control) -> Option<Broken> {
        let id = self.ids[who];
        let owed = if self.open[who] { self.owed(who) } else { 0 };
        if control == Control::LeaveBehind
            && let Some(first) = self.mem.account(id).map(|account| account.records)
        {
            self.mem.unlist(first);
        }
        if self.mem.close(id) != owed {
            return Some(Broken::Charges);
        }
        let closed: &[usize] = if who == A { &[A, B] } else { &[B] };
        for &who in closed {
            self.open[who] = false;
            self.plain[who] = 0;
            self.waits.retain(|&waiter| waiter != who);
        }
        let (gone, kept): (Vec<Piece>, Vec<Piece>) = self
            .pieces
            .drain(..)
            .partition(|piece| closed.contains(&piece.who));
        self.pieces = kept;
        self.dead.extend(gone.into_iter().map(|piece| piece.buffer));
        None
    }

    /// Compares what the caller believes with what the allocator says.
    fn check(&self, checks: Checks) -> Option<Broken> {
        if checks != Checks::Audit
            && let Some(broken) = self.outside()
        {
            return Some(broken);
        }
        if checks != Checks::Outside
            && let Err(fault) = self.mem.audit()
        {
            return Some(Broken::Audit(fault));
        }
        None
    }

    fn outside(&self) -> Option<Broken> {
        let line: Vec<usize> = self.line().iter().map(|&(who, _)| who).collect();
        if line != self.waits || self.mem.waiting() + self.mem.ready() > line.len() {
            return Some(Broken::Line);
        }
        for stale in &self.dead {
            if self.mem.holder(stale).is_some()
                || self.mem.charged(stale) != 0
                || !self.mem.bytes(stale).is_empty()
            {
                return Some(Broken::Closed);
            }
        }
        for who in [A, B] {
            if !self.open[who] && (self.mem.used(self.ids[who]) != 0 || line.contains(&who)) {
                return Some(Broken::Closed);
            }
        }
        for who in [A, B, ROOT] {
            if self.is_open(who) && self.mem.used(self.id(who)) != self.owed(who) {
                return Some(Broken::Charges);
            }
        }
        let held = self
            .mem
            .line
            .iter()
            .filter_map(|waiter| waiter.held.as_ref());
        let buffers: Vec<&Buffer> = self
            .pieces
            .iter()
            .map(|piece| &piece.buffer)
            .chain(held)
            .collect();
        for (index, slab) in self.mem.slabs.iter().enumerate() {
            let on = buffers
                .iter()
                .filter_map(|buffer| self.mem.records.get(buffer.record as usize))
                .filter(|record| record.slab as usize == index)
                .count();
            if slab.refs as usize != on {
                return Some(Broken::Slabs);
            }
        }
        for piece in &self.pieces {
            if self.mem.bytes(&piece.buffer) != piece.bytes
                || self.mem.charged(&piece.buffer) != piece.hi - piece.lo
                || self.mem.holder(&piece.buffer) != Some(self.id(piece.who))
            {
                return Some(Broken::Contents);
            }
        }
        None
    }
}

/// How a walk is run.
#[derive(Clone, Copy)]
struct Plan {
    control: Control,
    checks: Checks,
}

/// What a walk did: the calls on the way to where it stands, and how many
/// calls it made in all.
#[derive(Debug, Default)]
struct Walked {
    trail: Vec<Op>,
    calls: u64,
}

/// Tries every op from `world`, `left` deep. Returns the first thing a
/// check found, with the calls that led to it left in `walked`.
fn walk<B: Again>(world: &World<B>, left: u32, plan: Plan, walked: &mut Walked) -> Option<Broken> {
    for op in OPS {
        if !world.applies(op) {
            continue;
        }
        let mut next = world.copy()?;
        walked.trail.push(op);
        walked.calls += 1;
        let broken = next
            .apply(op, plan.control)
            .or_else(|| next.check(plan.checks))
            .or_else(|| {
                (left > 1)
                    .then(|| walk(&next, left - 1, plan, walked))
                    .flatten()
            });
        if broken.is_some() {
            return broken;
        }
        walked.trail.pop();
    }
    None
}

/// Walks six deep from `mem`, empty, with accounts A and B open.
fn start<B: Again>(mem: Mem<B>, plan: Plan, walked: &mut Walked) -> Option<Broken> {
    match World::start(mem) {
        Some(world) => walk(&world, 6, plan, walked),
        None => Some(Broken::Refused),
    }
}

/// Walks an allocator on the heap, or on fixed memory.
fn explore(control: Control, checks: Checks, fixed: bool) -> (Option<Broken>, Walked) {
    let mut walked = Walked::default();
    let plan = Plan { control, checks };
    let broken = if fixed {
        start(
            Mem::fixed(vec![0u8; BACKING].into_boxed_slice()),
            plan,
            &mut walked,
        )
    } else {
        start(Mem::heap(BACKING), plan, &mut walked)
    };
    std::println!(
        "{control:?}, {checks:?}, fixed memory {fixed}: {} calls",
        walked.calls
    );
    (broken, walked)
}

#[test]
fn every_order_of_six_calls_keeps_the_ledger_on_the_heap() {
    let (broken, walked) = explore(Control::None, Checks::Both, false);
    assert_eq!(broken, None, "after {walked:?}");
}

#[test]
fn every_order_of_six_calls_keeps_the_ledger_on_fixed_memory() {
    let (broken, walked) = explore(Control::None, Checks::Both, true);
    assert_eq!(broken, None, "after {walked:?}");
}

#[test]
fn a_free_that_keeps_the_charge_is_caught() {
    let (outside, walked) = explore(Control::KeepCharge, Checks::Outside, false);
    assert_eq!(outside, Some(Broken::Charges), "after {walked:?}");
    let (audit, walked) = explore(Control::KeepCharge, Checks::Audit, false);
    assert!(matches!(audit, Some(Broken::Audit(_))), "after {walked:?}");
}

#[test]
fn a_slab_handed_out_twice_is_caught() {
    let (outside, walked) = explore(Control::SlabTwice, Checks::Outside, false);
    assert_eq!(outside, Some(Broken::Contents), "after {walked:?}");
    let (audit, walked) = explore(Control::SlabTwice, Checks::Audit, false);
    assert!(matches!(audit, Some(Broken::Audit(_))), "after {walked:?}");
}

#[test]
fn readying_the_youngest_waiter_first_is_caught() {
    let (outside, walked) = explore(Control::YoungestFirst, Checks::Outside, false);
    assert_eq!(outside, Some(Broken::Order), "after {walked:?}");
}

#[test]
fn a_buffer_left_behind_by_a_close_is_caught() {
    let (outside, walked) = explore(Control::LeaveBehind, Checks::Outside, false);
    assert_eq!(outside, Some(Broken::Closed), "after {walked:?}");
    let (audit, walked) = explore(Control::LeaveBehind, Checks::Audit, false);
    assert!(matches!(audit, Some(Broken::Audit(_))), "after {walked:?}");
}
