//! The allocator: the accounts that pay, the buffers and the storage they
//! pay for, and the line of machines waiting for memory.
//!
//! The allocator is the one thing that is not a machine. It is passed by
//! reference into every step, and nothing else allocates what a world
//! holds. Its memory comes from the heap, and every byte it hands out is
//! charged to an account.
//!
//! # The contract
//!
//! **Accounts.** An account has a limit and sits under another, up to the
//! root. It is charged for what it holds and for the accounts under it,
//! and never more than its limit. [`Mem::open`] makes one.
//!
//! **Memory set aside.** [`Mem::open`] can open an account with bytes set
//! aside for it. The accounts above are charged those bytes at once, so
//! they are there whenever the account asks, for a buffer of any size or
//! for storage. An account that cannot have them set aside is not opened.
//! What the account holds beyond them is charged above as it is taken.
//! Closing the account gives all of it back.
//!
//! **What is held.** Every holding is one entry of the ledger with one
//! holder:
//! - a [`Buffer`] is a part of one slab, its span, and its holder pays
//!   for the span;
//! - the storage of a [`Table`] or of a [`Packet`]'s chain lies outside
//!   the slabs, and its holder pays for the room it has;
//! - a plain count ([`Mem::charge`]) pays for memory a vendored engine
//!   keeps inside itself.
//!
//! **Handing over.** [`Mem::adopt`] moves a buffer to another account,
//! and a packet moves whole, its chain's storage with its buffers, or not
//! at all. The charge always follows the holder.
//!
//! **Copies.** A buffer and a table are not `Clone`. [`Buffer::copy`] and
//! [`Table::copy`] make a second one and charge for it. A world is copied
//! with its memory by [`Mem::fork`], where every id means the same.
//!
//! **Shares.** [`Mem::share`] gives a second buffer over the same bytes.
//! The allocator keeps the buffers over the same bytes together, as a
//! count of who holds them. While more than one buffer spans a byte,
//! none of them writes it. When the others are freed, the one left
//! writes it again.
//!
//! **Requests.** [`Mem::grant`] gives a buffer now or nothing.
//! [`Mem::alloc`] gives a buffer, or says [`Refused::Wait`] and puts the
//! machine in the line, or says [`Refused::Never`] when the request is
//! larger than the account, or an account above it, may ever hold. A
//! request that can never be met is not put in the line.
//!
//! **Reclaim.** [`Mem::close`] gives back everything an account and the
//! accounts under it hold, and what was set aside for them.
//!
//! # The ledger
//!
//! [`Mem::audit`] counts it again from nothing:
//! - an account is charged the spans of what it holds, plus its plain
//!   count, plus, for each account under it, what that one is charged or
//!   what is set aside for it, whichever is more, and never more than its
//!   limit;
//! - a slab's count is the number of buffers that refer to it, and a slab
//!   is spare exactly when that count is zero;
//! - two buffers reach the same bytes only when they are kept together as
//!   shares, and a share writes no byte another of them spans;
//! - no waiter asks for what it can never have, and none is left waiting
//!   for what it can have now;
//! - after an account is closed, no holding and no waiter names it.
//!
//! # What the heap holds
//!
//! A slab is one piece of heap memory of one of the [`Size`]s. A slab
//! with a buffer on it is kept whole, also when the buffers on it cover
//! only a part. A slab with none is kept spare for the next request while
//! all the slabs together are within the root's limit, and goes back to
//! the heap otherwise. The allocator's own tables (one entry per holding,
//! per slab, per account and per waiter) are on the heap and are not
//! charged.

use alloc::vec;
use alloc::vec::Vec;

use crate::fork::{Fork, Forking};

mod packet;
mod table;

#[cfg(test)]
mod orders;

pub use packet::Packet;
pub use table::Table;

const NONE: u32 = u32::MAX;

/// The sizes slabs come in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Size {
    /// 128 bytes.
    Small,
    /// 512 bytes.
    Medium,
    /// 2048 bytes.
    Large,
}

impl Size {
    /// Every size, smallest first.
    pub const ALL: [Size; 3] = [Size::Small, Size::Medium, Size::Large];

    /// The bytes a slab of this size holds, and what a fresh buffer costs
    /// its account.
    #[inline]
    pub const fn bytes(self) -> usize {
        self.span() as usize
    }

    #[inline]
    const fn span(self) -> u32 {
        match self {
            Size::Small => 128,
            Size::Medium => 512,
            Size::Large => 2048,
        }
    }

    /// The smallest size that holds `len` bytes.
    pub const fn fitting(len: usize) -> Option<Size> {
        if len <= Size::Small.bytes() {
            Some(Size::Small)
        } else if len <= Size::Medium.bytes() {
            Some(Size::Medium)
        } else if len <= Size::Large.bytes() {
            Some(Size::Large)
        } else {
            None
        }
    }
}

/// One value for each size.
#[derive(Clone, Copy, Debug)]
struct PerSize<T> {
    small: T,
    medium: T,
    large: T,
}

impl<T: Copy> PerSize<T> {
    const fn all(value: T) -> Self {
        PerSize {
            small: value,
            medium: value,
            large: value,
        }
    }

    #[inline]
    fn of(&self, size: Size) -> T {
        match size {
            Size::Small => self.small,
            Size::Medium => self.medium,
            Size::Large => self.large,
        }
    }

    #[inline]
    fn set(&mut self, size: Size, value: T) {
        match size {
            Size::Small => self.small = value,
            Size::Medium => self.medium = value,
            Size::Large => self.large = value,
        }
    }
}

/// Who is charged. An account has a limit and may sit under another.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AccountId {
    index: u32,
    life: u32,
}

/// Why [`Mem::alloc`] gave no buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// There is no room now. The machine is in the line: when memory
    /// comes back, a buffer is held for it and it is told to ask again.
    Wait,
    /// The request will not be met and the machine is not in the line.
    /// The size is more than the account, or an account above it, may
    /// ever hold, or the account is closed, or the heap had no memory to
    /// note the wait.
    Never,
}

/// Some bytes of one slab: a small id with no pointer. The account that
/// holds it pays for its span. It is given back with [`Mem::free`], or
/// with everything else its account holds by [`Mem::close`].
///
/// Inside its span a buffer has its bytes, with room in front of them and
/// behind them. Trimming ([`Buffer::skip`], [`Buffer::chop`]) turns bytes
/// into room, and writing ([`Mem::prepend`], [`Mem::append`]) turns room
/// into bytes.
#[derive(Debug, PartialEq, Eq)]
pub struct Buffer {
    record: u32,
    life: u32,
    /// Where its bytes start, counted from the start of its slab.
    off: u32,
    len: u32,
}

impl Buffer {
    /// The bytes written and not trimmed.
    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    /// True when it holds no bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Trims `n` bytes from the front, or all of them when there are fewer.
    #[inline]
    pub fn skip(&mut self, n: usize) {
        let n = u32::try_from(n).unwrap_or(u32::MAX).min(self.len);
        self.off = self.off.saturating_add(n);
        self.len = self.len.saturating_sub(n);
    }

    /// Trims `n` bytes from the back, or all of them when there are fewer.
    #[inline]
    pub fn chop(&mut self, n: usize) {
        let n = u32::try_from(n).unwrap_or(u32::MAX).min(self.len);
        self.len = self.len.saturating_sub(n);
    }

    /// A view of its bytes, to lend.
    #[inline]
    pub fn view(&self) -> View {
        View {
            record: self.record,
            life: self.life,
            off: self.off,
            len: self.len,
        }
    }

    /// A second buffer with a copy of this one's bytes, in a whole slab
    /// of the same size, with the same room in front of them. The account
    /// that holds this buffer holds the copy and is charged for it.
    /// Nothing, with nothing changed, when that account has no room.
    #[inline]
    pub fn copy(&self, mem: &mut Mem) -> Option<Buffer> {
        mem.copy(self)
    }

    fn twin(&self) -> Buffer {
        Buffer {
            record: self.record,
            life: self.life,
            off: self.off,
            len: self.len,
        }
    }
}

/// A buffer is not `Clone`. Its one copy with the same id is the one a
/// copy of its world holds: in the copy of the memory ([`Mem::fork`])
/// that id names the copy of its bytes, held by the copy of its account.
impl Fork for Buffer {
    fn fork(&self, _: &Forking) -> Self {
        self.twin()
    }
}

/// The two things [`Mem::adopt`] moves: a [`Buffer`] and a [`Packet`]. It
/// is not exported, and is here only so that one `adopt` takes either.
pub trait Adopted {
    /// Moves this to `to`, whole or not at all.
    fn adopted(&self, mem: &mut Mem, to: AccountId) -> bool;
}

impl Adopted for Buffer {
    #[inline]
    fn adopted(&self, mem: &mut Mem, to: AccountId) -> bool {
        if !mem.shift(self.record, self.life, to) {
            return false;
        }
        mem.serve();
        true
    }
}

/// Bytes of a buffer someone else holds. It owns nothing. Once the buffer
/// is given back, the view reads as empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct View {
    record: u32,
    life: u32,
    off: u32,
    len: u32,
}

impl View {
    /// The bytes it shows.
    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    /// True when it shows no bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The view without its first `n` bytes.
    #[inline]
    pub fn skip(self, n: usize) -> View {
        let n = u32::try_from(n).unwrap_or(u32::MAX).min(self.len);
        View {
            off: self.off.saturating_add(n),
            len: self.len.saturating_sub(n),
            ..self
        }
    }

    /// The first `n` bytes of the view.
    #[inline]
    pub fn first(self, n: usize) -> View {
        let n = u32::try_from(n).unwrap_or(u32::MAX).min(self.len);
        View { len: n, ..self }
    }
}

/// Storage outside the slabs that an account pays for: the room of a
/// table or of a packet's chain. An id, like a buffer, and not `Clone`.
#[derive(Debug, PartialEq, Eq)]
struct Store {
    record: u32,
    life: u32,
}

/// Its one copy with the same id is the one a copy of its world holds.
impl Fork for Store {
    fn fork(&self, _: &Forking) -> Self {
        Store {
            record: self.record,
            life: self.life,
        }
    }
}

/// Where a machine sits: the place of each `Each` child on the way down to
/// it. Four bytes for each `Each` on the way.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Path {
    keys: Vec<u32>,
}

impl Path {
    /// The path of the outermost machine.
    pub fn new() -> Self {
        Path { keys: Vec::new() }
    }

    /// Goes one `Each` deeper. False when there is no memory for it.
    #[inline]
    pub fn push(&mut self, place: u32) -> bool {
        if self.keys.try_reserve(1).is_err() {
            return false;
        }
        self.keys.push(place);
        true
    }

    /// Comes back up one `Each`.
    #[inline]
    pub fn pop(&mut self) {
        self.keys.pop();
    }

    /// Back to the outermost machine.
    #[inline]
    pub fn clear(&mut self) {
        self.keys.clear();
    }

    /// The places, outermost first.
    #[inline]
    pub fn keys(&self) -> &[u32] {
        &self.keys
    }

    fn set(&mut self, keys: &[u32]) -> bool {
        self.keys.clear();
        if self.keys.try_reserve(keys.len()).is_err() {
            return false;
        }
        self.keys.extend_from_slice(keys);
        true
    }
}

/// What [`Mem::audit`] found wrong with the ledger.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// An account's charge is not the sum of what it holds.
    Charge,
    /// An account is charged more than its limit, or more is set aside
    /// for it than its limit.
    Limit,
    /// A slab's count is not the number of buffers that refer to it, or a
    /// slab is spare while a buffer refers to it, or not spare while none
    /// does, or the bytes kept are not the slabs' bytes.
    Slab,
    /// A holding's span does not lie inside its slab.
    Span,
    /// Two buffers reach the same bytes and are not kept together as
    /// shares, so one could write what the other reads.
    Overlap,
    /// A holding or a waiter names an account that is closed.
    Stale,
    /// One of the lists is broken.
    Links,
    /// A waiter's held buffer is not a whole fresh slab of its own, or a
    /// waiter is left waiting for a request that can be met now, or for
    /// one that can never be met.
    Waiting,
}

/// One piece of heap memory for buffers.
#[derive(Clone, Debug)]
struct Slab {
    /// Its bytes: as many as its size, or none once they went back to
    /// the heap.
    bytes: Vec<u8>,
    size: Size,
    /// The buffers that refer to it.
    refs: u32,
    /// The next spare slab of its size, or the next slab with no bytes.
    next: u32,
}

/// One holding: a buffer's part of a slab, or storage outside the slabs.
#[derive(Clone, Debug)]
struct Record {
    /// Its slab, or `NONE` for storage outside the slabs.
    slab: u32,
    life: u32,
    /// The account that holds it, or `NONE` when the record is free.
    account: u32,
    /// Its span, which its holder is charged for: a part of its slab, or
    /// from zero to the bytes of storage.
    lo: u32,
    hi: u32,
    /// The records of one account, or the free records.
    prev: u32,
    next: u32,
    /// The ring of buffers that may reach the same bytes. A record with
    /// no other names itself.
    kin_prev: u32,
    kin_next: u32,
}

impl Record {
    /// The bytes of its span.
    #[inline]
    fn span(&self) -> usize {
        self.hi.saturating_sub(self.lo) as usize
    }
}

#[derive(Clone, Debug)]
struct Account {
    parent: u32,
    limit: usize,
    /// The bytes set aside for it: its parent is charged at least these.
    aside: usize,
    /// The spans of what it holds, its plain count, and what the accounts
    /// under it charge it.
    used: usize,
    /// The plain count charged to it.
    plain: usize,
    /// The first record it holds.
    records: u32,
    /// The first account under it, and its neighbors under its parent.
    child: u32,
    prev: u32,
    next: u32,
    life: u32,
    open: bool,
}

impl Account {
    /// What it charges the account above: what it is charged, or what is
    /// set aside for it, whichever is more.
    #[inline]
    fn due(&self) -> usize {
        self.used.max(self.aside)
    }
}

/// A machine waiting for a buffer.
#[derive(Debug)]
struct Waiter {
    path: Vec<u32>,
    account: AccountId,
    size: Size,
    /// The buffer held for it, once there is one.
    held: Option<Buffer>,
    /// True once the driver was given its path.
    told: bool,
}

impl Waiter {
    fn twin(&self) -> Waiter {
        Waiter {
            path: self.path.clone(),
            account: self.account,
            size: self.size,
            held: self.held.as_ref().map(|buffer| buffer.twin()),
            told: self.told,
        }
    }
}

/// The allocator of one world, or of one sub-world that wants its own
/// memory.
#[derive(Debug)]
pub struct Mem {
    slabs: Vec<Slab>,
    /// The first spare slab of each size.
    spare: PerSize<u32>,
    /// The first slab whose bytes went back to the heap.
    vacant: u32,
    /// The bytes of all the slabs, spare ones too.
    kept: usize,
    records: Vec<Record>,
    free_record: u32,
    accounts: Vec<Account>,
    free_account: u32,
    /// The waiters, oldest first.
    line: Vec<Waiter>,
    /// The waiters with no buffer held for them yet.
    unready: usize,
    /// The waiters with a buffer held whose path the driver has not taken.
    untold: usize,
    /// Path storage of waiters that left the line, to use again.
    paths: Vec<Vec<u32>>,
}

impl Mem {
    /// An allocator whose accounts may hold up to `limit` bytes in all,
    /// taken from the heap as they are needed.
    pub fn heap(limit: usize) -> Self {
        let root = Account {
            parent: NONE,
            limit,
            aside: 0,
            used: 0,
            plain: 0,
            records: NONE,
            child: NONE,
            prev: NONE,
            next: NONE,
            life: 0,
            open: true,
        };
        Mem {
            slabs: Vec::new(),
            spare: PerSize::all(NONE),
            vacant: NONE,
            kept: 0,
            records: Vec::new(),
            free_record: NONE,
            accounts: vec![root],
            free_account: NONE,
            line: Vec::new(),
            unready: 0,
            untold: 0,
            paths: Vec::new(),
        }
    }

    /// The account everything sits under. Its limit is the allocator's.
    #[inline]
    pub fn root(&self) -> AccountId {
        AccountId { index: 0, life: 0 }
    }

    #[inline]
    fn account(&self, id: AccountId) -> Option<&Account> {
        self.accounts
            .get(id.index as usize)
            .filter(|account| account.open && account.life == id.life)
    }

    /// Opens an account under `parent` with `aside` bytes set aside for
    /// it, which may hold up to `limit` bytes. An account with nothing
    /// set aside is opened with `aside` zero.
    ///
    /// The accounts above are charged the bytes set aside from now until
    /// the account is closed, so the account can always be charged that
    /// much, for buffers of any size and for storage. Nothing, with
    /// nothing changed, when the accounts above have no room for them, or
    /// when they are more than `limit`.
    pub fn open(&mut self, parent: AccountId, aside: usize, limit: usize) -> Option<AccountId> {
        let first = self.account(parent)?.child;
        if aside > limit || !self.fits(parent.index, aside) {
            return None;
        }
        let fresh = Account {
            parent: parent.index,
            limit,
            aside,
            used: 0,
            plain: 0,
            records: NONE,
            child: NONE,
            prev: NONE,
            next: first,
            life: 0,
            open: true,
        };
        let index = if let Some(old) = self.accounts.get_mut(self.free_account as usize) {
            let index = self.free_account;
            self.free_account = old.next;
            *old = Account {
                life: old.life,
                ..fresh
            };
            index
        } else {
            let index = u32::try_from(self.accounts.len())
                .ok()
                .filter(|&index| index != NONE)?;
            self.accounts.try_reserve(1).ok()?;
            self.accounts.push(fresh);
            index
        };
        if let Some(sibling) = self.accounts.get_mut(first as usize) {
            sibling.prev = index;
        }
        if let Some(above) = self.accounts.get_mut(parent.index as usize) {
            above.child = index;
        }
        self.add(parent.index, aside);
        let life = self.accounts.get(index as usize)?.life;
        Some(AccountId { index, life })
    }

    /// The bytes charged to an account: the spans of what it holds, its
    /// plain count, and the accounts under it. Zero for a closed account.
    #[inline]
    pub fn used(&self, id: AccountId) -> usize {
        self.account(id).map_or(0, |account| account.used)
    }

    /// The bytes set aside for an account. Zero for a closed account.
    #[inline]
    pub fn aside(&self, id: AccountId) -> usize {
        self.account(id).map_or(0, |account| account.aside)
    }

    /// The spans of what an account itself holds, counted one by one.
    pub fn held(&self, id: AccountId) -> usize {
        let mut sum = 0usize;
        let mut at = self.account(id).map_or(NONE, |account| account.records);
        while let Some(record) = self.records.get(at as usize) {
            sum = sum.saturating_add(record.span());
            at = record.next;
        }
        sum
    }

    /// The bytes an account can still be charged before it or an account
    /// above it is at its limit. What is set aside for it counts as room.
    #[inline]
    pub fn room(&self, id: AccountId) -> usize {
        if self.account(id).is_none() {
            return 0;
        }
        // What the accounts below this one on the way take up without
        // charging it: the unused part of what is set aside for each.
        let (mut room, mut slack, mut at) = (usize::MAX, 0usize, id.index);
        loop {
            let Some(account) = self.accounts.get(at as usize) else {
                return room;
            };
            let here = account.limit.saturating_sub(account.used);
            room = room.min(here.saturating_add(slack));
            slack = slack.saturating_add(account.aside.saturating_sub(account.used));
            at = account.parent;
        }
    }

    /// The machines waiting for a buffer that is not yet held for them.
    #[inline]
    pub fn waiting(&self) -> usize {
        self.unready
    }

    /// The waiters whose buffer is held and whose path the driver has not
    /// taken yet.
    #[inline]
    pub fn ready(&self) -> usize {
        self.untold
    }

    /// True when the account and every account above it can be charged
    /// `bytes` more.
    #[inline]
    fn fits(&self, index: u32, bytes: usize) -> bool {
        let (mut at, mut more) = (index, bytes);
        while more > 0
            && let Some(account) = self.accounts.get(at as usize)
        {
            let Some(used) = account.used.checked_add(more) else {
                return false;
            };
            if used > account.limit {
                return false;
            }
            more = used.max(account.aside).saturating_sub(account.due());
            at = account.parent;
        }
        true
    }

    /// Charges an account, and each account above it what that adds to
    /// the one below.
    #[inline]
    fn add(&mut self, index: u32, bytes: usize) {
        let (mut at, mut more) = (index, bytes);
        while more > 0
            && let Some(account) = self.accounts.get_mut(at as usize)
        {
            let before = account.due();
            account.used = account.used.saturating_add(more);
            more = account.due().saturating_sub(before);
            at = account.parent;
        }
    }

    /// Takes a charge off an account, and off each account above it what
    /// that takes off the one below.
    #[inline]
    fn sub(&mut self, index: u32, bytes: usize) {
        let (mut at, mut less) = (index, bytes);
        while less > 0
            && let Some(account) = self.accounts.get_mut(at as usize)
        {
            let before = account.due();
            account.used = account.used.saturating_sub(less);
            less = before.saturating_sub(account.due());
            at = account.parent;
        }
    }

    /// Charges a plain count of bytes: memory kept outside the allocator,
    /// such as what a vendored engine keeps inside itself. False, with
    /// nothing changed, when a limit would be passed.
    #[inline]
    pub fn charge(&mut self, id: AccountId, bytes: usize) -> bool {
        if self.account(id).is_none() || !self.fits(id.index, bytes) {
            return false;
        }
        let Some(account) = self.accounts.get_mut(id.index as usize) else {
            return false;
        };
        let Some(plain) = account.plain.checked_add(bytes) else {
            return false;
        };
        account.plain = plain;
        self.add(id.index, bytes);
        true
    }

    /// Takes back part of an account's plain count. False, with nothing
    /// changed, when the account's plain count is smaller than `bytes`.
    #[inline]
    pub fn release(&mut self, id: AccountId, bytes: usize) -> bool {
        if self.account(id).is_none() {
            return false;
        }
        let Some(account) = self.accounts.get_mut(id.index as usize) else {
            return false;
        };
        let Some(plain) = account.plain.checked_sub(bytes) else {
            return false;
        };
        account.plain = plain;
        self.sub(id.index, bytes);
        self.serve();
        true
    }

    /// Gives a slab's bytes back to the heap. The slab must be off every
    /// list.
    #[inline]
    fn vacate(&mut self, index: u32) {
        if let Some(slab) = self.slabs.get_mut(index as usize) {
            self.kept = self.kept.saturating_sub(slab.bytes.len());
            slab.bytes = Vec::new();
            slab.next = self.vacant;
            self.vacant = index;
        }
    }

    /// Gives spare slabs of the other sizes back to the heap until a slab
    /// of `size` more keeps all the slabs within the root's limit, or no
    /// spare slab is left.
    fn make_way(&mut self, size: Size) {
        self.shed(Size::Small, size);
        self.shed(Size::Medium, size);
        self.shed(Size::Large, size);
    }

    /// The root's limit.
    #[inline]
    fn limit(&self) -> usize {
        match self.accounts.first() {
            Some(root) => root.limit,
            None => 0,
        }
    }

    /// Gives spare slabs of size `other` back to the heap until a slab of
    /// `size` more keeps the slabs within the root's limit, or none of
    /// them is left.
    fn shed(&mut self, other: Size, size: Size) {
        let limit = self.limit();
        while self.kept.saturating_add(size.bytes()) > limit {
            let head = self.spare.of(other);
            let Some(slab) = self.slabs.get(head as usize) else {
                break;
            };
            self.spare.set(other, slab.next);
            self.vacate(head);
        }
    }

    /// Takes a spare slab of `size` off its list, or takes one from the
    /// heap.
    #[inline]
    fn take_slab(&mut self, size: Size) -> Option<u32> {
        let head = self.spare.of(size);
        if let Some(slab) = self.slabs.get_mut(head as usize) {
            self.spare.set(size, slab.next);
            slab.next = NONE;
            return Some(head);
        }
        self.make_way(size);
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(size.bytes()).ok()?;
        bytes.resize(size.bytes(), 0);
        let fresh = Slab {
            bytes,
            size,
            refs: 0,
            next: NONE,
        };
        let index = if let Some(old) = self.slabs.get_mut(self.vacant as usize) {
            let index = self.vacant;
            self.vacant = old.next;
            *old = fresh;
            index
        } else {
            let index = u32::try_from(self.slabs.len())
                .ok()
                .filter(|&index| index != NONE)?;
            self.slabs.try_reserve(1).ok()?;
            self.slabs.push(fresh);
            index
        };
        self.kept = self.kept.saturating_add(size.bytes());
        Some(index)
    }

    /// Puts a slab no buffer refers to on its size's spare list, or gives
    /// its bytes back to the heap when the slabs together are over the
    /// root's limit.
    #[inline]
    fn spare_slab(&mut self, index: u32) {
        if self.kept > self.limit() {
            self.vacate(index);
        } else if let Some(slab) = self.slabs.get_mut(index as usize) {
            slab.next = self.spare.of(slab.size);
            self.spare.set(slab.size, index);
        }
    }

    /// Takes a free record off the list, or makes one.
    #[inline]
    fn take_record(&mut self) -> Option<u32> {
        let head = self.free_record;
        if let Some(record) = self.records.get_mut(head as usize) {
            self.free_record = record.next;
            return Some(head);
        }
        let index = u32::try_from(self.records.len())
            .ok()
            .filter(|&index| index != NONE)?;
        self.records.try_reserve(1).ok()?;
        self.records.push(Record {
            slab: NONE,
            life: 0,
            account: NONE,
            lo: 0,
            hi: 0,
            prev: NONE,
            next: NONE,
            kin_prev: index,
            kin_next: index,
        });
        Some(index)
    }

    /// Fills a record taken with [`Mem::take_record`], counts it on its
    /// slab when it has one, and puts it at the head of its account's
    /// list, in a ring of its own. Charges nothing. Returns the record's
    /// life.
    #[inline]
    fn hold(&mut self, index: u32, slab: u32, account: u32, span: (u32, u32)) -> Option<u32> {
        let first = self.accounts.get(account as usize)?.records;
        let life = self.records.get(index as usize)?.life;
        self.fill(
            index,
            Record {
                slab,
                life,
                account,
                lo: span.0,
                hi: span.1,
                prev: NONE,
                next: first,
                kin_prev: index,
                kin_next: index,
            },
        );
        Some(life)
    }

    /// Writes a record and puts it at the head of its account's list, and
    /// counts it on its slab when it has one.
    #[inline]
    fn fill(&mut self, index: u32, record: Record) {
        let (first, account, slab) = (record.next, record.account, record.slab);
        if let Some(place) = self.records.get_mut(index as usize) {
            *place = record;
        }
        if let Some(before) = self.records.get_mut(first as usize) {
            before.prev = index;
        }
        if let Some(holder) = self.accounts.get_mut(account as usize) {
            holder.records = index;
        }
        if let Some(slab) = self.slabs.get_mut(slab as usize) {
            slab.refs = slab.refs.saturating_add(1);
        }
    }

    /// Takes a record off its account's list. The record still names the
    /// account.
    #[inline]
    fn unlist(&mut self, index: u32) {
        let Some(record) = self.records.get(index as usize) else {
            return;
        };
        let (account, prev, next) = (record.account, record.prev, record.next);
        if let Some(before) = self.records.get_mut(prev as usize) {
            before.next = next;
        } else if let Some(holder) = self.accounts.get_mut(account as usize) {
            holder.records = next;
        }
        if let Some(after) = self.records.get_mut(next as usize) {
            after.prev = prev;
        }
    }

    /// Puts a record, with its charge already settled, at the head of
    /// another account's list.
    #[inline]
    fn relist(&mut self, index: u32, to: u32) {
        self.unlist(index);
        let first = self
            .accounts
            .get(to as usize)
            .map_or(NONE, |account| account.records);
        if let Some(before) = self.records.get_mut(first as usize) {
            before.prev = index;
        }
        if let Some(record) = self.records.get_mut(index as usize) {
            record.account = to;
            record.prev = NONE;
            record.next = first;
        }
        if let Some(holder) = self.accounts.get_mut(to as usize) {
            holder.records = index;
        }
    }

    /// True when no other buffer may reach this record's bytes.
    #[inline]
    fn alone(&self, index: u32) -> bool {
        self.records
            .get(index as usize)
            .is_none_or(|record| record.kin_next == index)
    }

    /// Puts a record that is alone into the ring of `with`.
    #[inline]
    fn join(&mut self, index: u32, with: u32) {
        let Some(after) = self
            .records
            .get(with as usize)
            .map(|record| record.kin_next)
        else {
            return;
        };
        if let Some(record) = self.records.get_mut(index as usize) {
            (record.kin_prev, record.kin_next) = (with, after);
        }
        if let Some(record) = self.records.get_mut(with as usize) {
            record.kin_next = index;
        }
        if let Some(record) = self.records.get_mut(after as usize) {
            record.kin_prev = index;
        }
    }

    /// Takes a record out of its ring. It is alone from here on.
    #[inline]
    fn leave(&mut self, index: u32) {
        let Some(record) = self.records.get_mut(index as usize) else {
            return;
        };
        let (prev, next) = (record.kin_prev, record.kin_next);
        (record.kin_prev, record.kin_next) = (index, index);
        if next == index {
            return;
        }
        if let Some(before) = self.records.get_mut(prev as usize) {
            before.kin_next = next;
        }
        if let Some(after) = self.records.get_mut(next as usize) {
            after.kin_prev = prev;
        }
    }

    /// The lowest place of a record's span from which it may write up to
    /// `off`: no other buffer of its ring spans any byte between the two.
    #[inline]
    fn floor(&self, index: u32, off: u32) -> u32 {
        let Some(record) = self.records.get(index as usize) else {
            return off;
        };
        let (mut floor, mut at, mut steps) = (record.lo.min(off), record.kin_next, 0usize);
        while at != index && steps <= self.records.len() {
            let Some(other) = self.records.get(at as usize) else {
                break;
            };
            if other.lo < off && other.hi > floor {
                floor = other.hi.min(off);
            }
            at = other.kin_next;
            steps = steps.saturating_add(1);
        }
        floor
    }

    /// The highest place of a record's span up to which it may write
    /// from `end`: no other buffer of its ring spans any byte between the
    /// two.
    #[inline]
    fn roof(&self, index: u32, end: u32) -> u32 {
        let Some(record) = self.records.get(index as usize) else {
            return end;
        };
        let (mut roof, mut at, mut steps) = (record.hi.max(end), record.kin_next, 0usize);
        while at != index && steps <= self.records.len() {
            let Some(other) = self.records.get(at as usize) else {
                break;
            };
            if other.hi > end && other.lo < roof {
                roof = other.lo.max(end);
            }
            at = other.kin_next;
            steps = steps.saturating_add(1);
        }
        roof
    }

    /// Ends a record: takes it out of its ring and off its account's
    /// list, takes its count off its slab, spares the slab when that was
    /// the last, and puts the record on the free list. Does not touch the
    /// charges. Returns its holder and the bytes of its span.
    #[inline]
    fn end(&mut self, index: u32) -> Option<(u32, usize)> {
        self.leave(index);
        self.unlist(index);
        let free = self.free_record;
        let record = self.records.get_mut(index as usize)?;
        let (account, slab) = (record.account, record.slab);
        let bytes = record.span();
        record.account = NONE;
        record.prev = NONE;
        // A record whose generation is spent is never reused, so no old
        // buffer can ever match a new one.
        if let Some(life) = record.life.checked_add(1) {
            record.life = life;
            record.next = free;
            self.free_record = index;
        } else {
            record.next = NONE;
        }
        let last = self.slabs.get_mut(slab as usize).is_some_and(|slab| {
            slab.refs = slab.refs.saturating_sub(1);
            slab.refs == 0
        });
        if last {
            self.spare_slab(slab);
        }
        Some((account, bytes))
    }

    /// A buffer for an account right now, or nothing. Leaves no waiter.
    #[inline]
    pub fn grant(&mut self, id: AccountId, size: Size) -> Option<Buffer> {
        self.account(id)?;
        if !self.fits(id.index, size.bytes()) {
            return None;
        }
        let slab = self.take_slab(size)?;
        let Some(record) = self.take_record() else {
            self.spare_slab(slab);
            return None;
        };
        let life = self.hold(record, slab, id.index, (0, size.span()))?;
        self.add(id.index, size.bytes());
        Some(Buffer {
            record,
            life,
            off: 0,
            len: 0,
        })
    }

    /// True when an account could hold a buffer of `size` if it and the
    /// accounts above it held nothing else: no limit on the way is
    /// smaller.
    #[inline]
    fn possible(&self, id: AccountId, size: Size) -> bool {
        if self.account(id).is_none() {
            return false;
        }
        let mut at = id.index;
        loop {
            let Some(account) = self.accounts.get(at as usize) else {
                return true;
            };
            if account.limit < size.bytes() {
                return false;
            }
            at = account.parent;
        }
    }

    /// A buffer for the machine at `who`, charged to `id`.
    ///
    /// When there is no room now, the machine joins the line and is told
    /// [`Refused::Wait`]. When memory comes back that makes its request
    /// possible, the allocator holds a buffer for it and
    /// [`Mem::next_ready`] gives its path. Asking again from the same
    /// place then gives the held buffer.
    ///
    /// When the request can never be met, the machine is told
    /// [`Refused::Never`] and does not join the line.
    #[inline]
    pub fn alloc(&mut self, id: AccountId, size: Size, who: &Path) -> Result<Buffer, Refused> {
        if let Some((at, held)) = self.waiter_at(id, size, who) {
            if !held {
                return Err(Refused::Wait);
            }
            let waiter = self.line.remove(at);
            if !waiter.told {
                self.untold = self.untold.saturating_sub(1);
            }
            self.keep(waiter.path);
            return waiter.held.ok_or(Refused::Wait);
        }
        if let Some(buffer) = self.grant(id, size) {
            return Ok(buffer);
        }
        if !self.possible(id, size) {
            return Err(Refused::Never);
        }
        let mut path = self.paths.pop().unwrap_or_default();
        path.clear();
        if path.try_reserve(who.keys.len()).is_err() || self.line.try_reserve(1).is_err() {
            return Err(Refused::Never);
        }
        path.extend_from_slice(&who.keys);
        self.line.push(Waiter {
            path,
            account: id,
            size,
            held: None,
            told: false,
        });
        self.unready = self.unready.saturating_add(1);
        Err(Refused::Wait)
    }

    /// The place in the line of the waiter that asked for this from this
    /// place, and whether a buffer is held for it.
    #[inline]
    fn waiter_at(&self, id: AccountId, size: Size, who: &Path) -> Option<(usize, bool)> {
        let mut at = 0usize;
        while let Some(waiter) = self.line.get(at) {
            if waiter.account == id && waiter.size == size && same(&waiter.path, &who.keys) {
                return Some((at, waiter.held.is_some()));
            }
            at = at.saturating_add(1);
        }
        None
    }

    /// Keeps a path's storage for the next waiter.
    #[inline]
    fn keep(&mut self, path: Vec<u32>) {
        if self.paths.try_reserve(1).is_ok() {
            self.paths.push(path);
        }
    }

    /// The path of the oldest waiter whose buffer is now held, for the
    /// driver to send "try again" down. False when there is none.
    #[inline]
    pub fn next_ready(&mut self, into: &mut Path) -> bool {
        if self.untold == 0 {
            return false;
        }
        let mut at = 0usize;
        while let Some(waiter) = self.line.get_mut(at) {
            if waiter.held.is_some() && !waiter.told {
                waiter.told = true;
                self.untold = self.untold.saturating_sub(1);
                return into.set(&waiter.path);
            }
            at = at.saturating_add(1);
        }
        false
    }

    /// Holds a buffer for each waiter whose request is now possible,
    /// oldest first. A waiter whose request is not possible holds no one
    /// back.
    #[inline]
    fn serve(&mut self) {
        if self.unready == 0 {
            return;
        }
        let mut at = 0usize;
        while let Some(waiter) = self.line.get(at) {
            let (account, size, waits) = (waiter.account, waiter.size, waiter.held.is_none());
            if waits
                && let Some(buffer) = self.grant(account, size)
                && let Some(waiter) = self.line.get_mut(at)
            {
                waiter.held = Some(buffer);
                self.unready = self.unready.saturating_sub(1);
                self.untold = self.untold.saturating_add(1);
            }
            at = at.saturating_add(1);
        }
    }

    /// The record of a holding that is still held.
    #[inline]
    fn record(&self, index: u32, life: u32) -> Option<&Record> {
        self.records
            .get(index as usize)
            .filter(|record| record.life == life && record.account != NONE)
    }

    /// The bytes of a holding's span. Nothing once it was given back.
    #[inline]
    fn span_of(&self, index: u32, life: u32) -> Option<usize> {
        let record = self.record(index, life)?;
        Some(record.span())
    }

    /// The account that holds a record.
    #[inline]
    fn holder_of(&self, index: u32, life: u32) -> Option<AccountId> {
        let index = self.record(index, life)?.account;
        let life = self.accounts.get(index as usize)?.life;
        Some(AccountId { index, life })
    }

    /// The account that holds a buffer. Nothing once it was given back.
    #[inline]
    pub fn holder(&self, buffer: &Buffer) -> Option<AccountId> {
        self.holder_of(buffer.record, buffer.life)
    }

    /// The bytes of a buffer's span: what its holder is charged for it.
    #[inline]
    pub fn charged(&self, buffer: &Buffer) -> usize {
        self.record(buffer.record, buffer.life)
            .map_or(0, |record| record.span())
    }

    /// Gives a buffer back. Its account is charged that much less, its
    /// slab is spare once no other buffer refers to it, and the oldest
    /// waiter this makes room for has a buffer held for it.
    #[inline]
    pub fn free(&mut self, buffer: Buffer) {
        self.give_back(buffer.record, buffer.life);
    }

    /// Gives a holding back, when it is still held.
    #[inline]
    fn give_back(&mut self, index: u32, life: u32) {
        if self.record(index, life).is_none() {
            return;
        }
        if let Some((account, bytes)) = self.end(index) {
            self.sub(account, bytes);
            self.serve();
        }
    }

    /// Moves a holding and its charge to another account. Serves no
    /// waiter. False, with nothing changed, when that account has no
    /// room.
    #[inline]
    fn shift(&mut self, index: u32, life: u32, to: AccountId) -> bool {
        let Some(record) = self.record(index, life) else {
            return false;
        };
        let (from, bytes) = (record.account, record.span());
        if from == to.index {
            return true;
        }
        if self.account(to).is_none() {
            return false;
        }
        self.sub(from, bytes);
        if !self.fits(to.index, bytes) {
            self.add(from, bytes);
            return false;
        }
        self.add(to.index, bytes);
        self.relist(index, to.index);
        true
    }

    /// Moves the charge of a [`Buffer`], or of a [`Packet`] with every
    /// buffer of its chain and the chain's storage, to the account that
    /// now holds it. False, with nothing changed, when that account has
    /// no room for all of it, or is closed, or a buffer was given back.
    #[inline]
    pub fn adopt<H: Adopted>(&mut self, held: &H, to: AccountId) -> bool {
        held.adopted(self, to)
    }

    /// Moves every one of some buffers, and the storage of the chain that
    /// names them, to one account, or none of them. False, with nothing
    /// changed, when the account has no room for them all or one of them
    /// was given back.
    fn hand_all(&mut self, buffers: &[Buffer], store: Option<&Store>, to: AccountId) -> bool {
        if self.account(to).is_none() {
            return false;
        }
        let (mut bytes, mut at) = (0usize, 0usize);
        while let Some(buffer) = buffers.get(at) {
            let Some(span) = self.span_of(buffer.record, buffer.life) else {
                return false;
            };
            bytes = bytes.saturating_add(span);
            at = at.saturating_add(1);
        }
        if let Some(store) = store {
            let Some(span) = self.span_of(store.record, store.life) else {
                return false;
            };
            bytes = bytes.saturating_add(span);
        }
        // Take every charge off its holder, and ask whether the recipient
        // has room for them all in the ledger that leaves.
        self.settle(buffers, store, false);
        if !self.fits(to.index, bytes) {
            self.settle(buffers, store, true);
            return false;
        }
        self.add(to.index, bytes);
        let mut at = 0usize;
        while let Some(buffer) = buffers.get(at) {
            self.relist(buffer.record, to.index);
            at = at.saturating_add(1);
        }
        if let Some(store) = store {
            self.relist(store.record, to.index);
        }
        self.serve();
        true
    }

    /// Takes the charge of each of some held buffers and of a chain's
    /// storage off its holder, or puts it back.
    fn settle(&mut self, buffers: &[Buffer], store: Option<&Store>, back: bool) {
        let mut at = 0usize;
        while let Some(buffer) = buffers.get(at) {
            self.settle_one(buffer.record, back);
            at = at.saturating_add(1);
        }
        if let Some(store) = store {
            self.settle_one(store.record, back);
        }
    }

    fn settle_one(&mut self, index: u32, back: bool) {
        let Some(record) = self.records.get(index as usize) else {
            return;
        };
        let (account, bytes) = (record.account, record.span());
        if back {
            self.add(account, bytes);
        } else {
            self.sub(account, bytes);
        }
    }

    /// Cuts a buffer in two after its first `at` bytes. The buffer keeps
    /// those bytes and the room in front of them. The buffer returned has
    /// the rest of the bytes and the room behind them, and is held by the
    /// same account. The two spans are disjoint and together are the span
    /// that was, so no charge changes. Nothing, with nothing changed, when
    /// the buffer has fewer than `at` bytes.
    pub fn split(&mut self, buffer: &mut Buffer, at: usize) -> Option<Buffer> {
        let at = u32::try_from(at).ok().filter(|&at| at <= buffer.len)?;
        let cut = buffer.off.checked_add(at)?;
        let old = self.record(buffer.record, buffer.life)?;
        if buffer.off < old.lo || buffer.off.checked_add(buffer.len)? > old.hi {
            return None;
        }
        let (slab, account, hi) = (old.slab, old.account, old.hi);
        self.slabs.get(slab as usize)?;
        let index = self.take_record()?;
        let life = self.hold(index, slab, account, (cut, hi))?;
        if let Some(first) = self.records.get_mut(buffer.record as usize) {
            first.hi = cut;
        }
        // Both halves stay with the buffers that reach the bytes that
        // were one span.
        if !self.alone(buffer.record) {
            self.join(index, buffer.record);
        }
        let rest = Buffer {
            record: index,
            life,
            off: cut,
            len: buffer.len.saturating_sub(at),
        };
        buffer.len = at;
        Some(rest)
    }

    /// A second buffer over the same bytes, held by `to` and charged to it
    /// for those bytes.
    ///
    /// The allocator keeps the buffers over the same bytes together.
    /// While there is more than one of them, none writes those bytes,
    /// even after trimming. When the others are freed, the one that is
    /// left writes them again. The first buffer keeps the room in front
    /// of the bytes and behind them. Nothing, with nothing changed, when
    /// `to` has no room.
    pub fn share(&mut self, buffer: &Buffer, to: AccountId) -> Option<Buffer> {
        let end = buffer.off.checked_add(buffer.len)?;
        let old = self.record(buffer.record, buffer.life)?;
        if buffer.off < old.lo || end > old.hi {
            return None;
        }
        let slab = old.slab;
        self.slabs.get(slab as usize)?;
        self.account(to)?;
        if !self.fits(to.index, buffer.len()) {
            return None;
        }
        let index = self.take_record()?;
        let span = (buffer.off, end);
        let life = self.hold(index, slab, to.index, span)?;
        self.add(to.index, buffer.len());
        if buffer.len > 0 {
            self.join(index, buffer.record);
        }
        Some(Buffer {
            record: index,
            life,
            off: buffer.off,
            len: buffer.len,
        })
    }

    /// A second buffer with a copy of a buffer's bytes: [`Buffer::copy`].
    fn copy(&mut self, buffer: &Buffer) -> Option<Buffer> {
        let from = self.range(buffer.record, buffer.life, buffer.off, buffer.len)?;
        let size = self.slabs.get(from.0 as usize)?.size;
        let holder = self.holder(buffer)?;
        let mut copy = self.grant(holder, size)?;
        let to = self.range(copy.record, copy.life, buffer.off, buffer.len);
        if !to.is_some_and(|to| self.carry(from, (to.0, to.1))) {
            self.free(copy);
            return None;
        }
        (copy.off, copy.len) = (buffer.off, buffer.len);
        Some(copy)
    }

    /// Closes an account: gives back every buffer, all storage and every
    /// charge it and the accounts under it hold, with what was set aside
    /// for them, and forgets their waiters. Returns the bytes that were
    /// charged to it.
    pub fn close(&mut self, id: AccountId) -> usize {
        if id.index == 0 {
            return 0;
        }
        let Some(account) = self.account(id) else {
            return 0;
        };
        let (given, due, parent) = (account.used, account.due(), account.parent);
        self.sub(parent, due);
        loop {
            let leaf = self.deepest(id.index);
            self.close_leaf(leaf);
            if leaf == id.index {
                break;
            }
        }
        self.serve();
        given
    }

    /// An account under `index` with no account under it, or `index`.
    fn deepest(&self, index: u32) -> u32 {
        let mut leaf = index;
        while let Some(account) = self.accounts.get(leaf as usize) {
            if account.child == NONE {
                break;
            }
            leaf = account.child;
        }
        leaf
    }

    fn close_leaf(&mut self, index: u32) {
        while let Some(account) = self.accounts.get(index as usize) {
            let first = account.records;
            if first == NONE || self.end(first).is_none() {
                break;
            }
        }
        let free_account = self.free_account;
        let Some(account) = self.accounts.get_mut(index as usize) else {
            return;
        };
        let (parent, prev, next, life) = (account.parent, account.prev, account.next, account.life);
        account.open = false;
        account.used = 0;
        account.aside = 0;
        account.plain = 0;
        account.records = NONE;
        // An account whose generation is spent is never reused.
        if let Some(life) = life.checked_add(1) {
            account.life = life;
            account.next = free_account;
            self.free_account = index;
        } else {
            account.next = NONE;
        }
        if let Some(before) = self.accounts.get_mut(prev as usize) {
            before.next = next;
        } else if let Some(above) = self.accounts.get_mut(parent as usize) {
            above.child = next;
        }
        if let Some(after) = self.accounts.get_mut(next as usize) {
            after.prev = prev;
        }
        self.forget(AccountId { index, life });
    }

    /// Takes the waiters of a closed account out of the line.
    fn forget(&mut self, closed: AccountId) {
        let mut at = 0usize;
        while let Some(waiter) = self.line.get(at) {
            if waiter.account != closed {
                at = at.saturating_add(1);
                continue;
            }
            let waiter = self.line.remove(at);
            if waiter.held.is_none() {
                self.unready = self.unready.saturating_sub(1);
            } else if !waiter.told {
                self.untold = self.untold.saturating_sub(1);
            }
            self.keep(waiter.path);
        }
    }

    /// Where a buffer's or a view's bytes lie: its slab, and the start
    /// and end in it. Nothing when the buffer was given back or the bytes
    /// are not in its span.
    #[inline]
    fn range(&self, index: u32, life: u32, off: u32, len: u32) -> Option<(u32, usize, usize)> {
        let record = self.record(index, life)?;
        let end = off.checked_add(len)?;
        if off < record.lo || end > record.hi {
            return None;
        }
        Some((record.slab, off as usize, end as usize))
    }

    /// The bytes of a slab from `start` to `end`.
    #[inline]
    fn slice(&self, (slab, start, end): (u32, usize, usize)) -> Option<&[u8]> {
        self.slabs.get(slab as usize)?.bytes.get(start..end)
    }

    /// The bytes of a slab from `start` to `end`, to write.
    #[inline]
    fn slice_mut(&mut self, (slab, start, end): (u32, usize, usize)) -> Option<&mut [u8]> {
        self.slabs.get_mut(slab as usize)?.bytes.get_mut(start..end)
    }

    /// Copies bytes of one slab to a place in a slab, the same one or
    /// another. False, with nothing written, when either lies outside its
    /// slab.
    #[inline]
    fn carry(&mut self, from: (u32, usize, usize), to: (u32, usize)) -> bool {
        let (source, start, end) = from;
        let (target, at) = to;
        let count = end.saturating_sub(start);
        let Some(stop) = at.checked_add(count) else {
            return false;
        };
        if source == target {
            let Some(slab) = self.slabs.get_mut(source as usize) else {
                return false;
            };
            if start > end || end > slab.bytes.len() || stop > slab.bytes.len() {
                return false;
            }
            slab.bytes.copy_within(start..end, at);
            return true;
        }
        // Two slabs: the source's bytes are taken out while the target is
        // written, and put back.
        let Some(slab) = self.slabs.get_mut(source as usize) else {
            return false;
        };
        let read = core::mem::take(&mut slab.bytes);
        let done = self.write(read.get(start..end), (target, at, stop));
        if let Some(slab) = self.slabs.get_mut(source as usize) {
            slab.bytes = read;
        }
        done
    }

    /// Writes bytes into a slab from `start` to `end`. False, with
    /// nothing written, when there are none or they do not fit there.
    #[inline]
    fn write(&mut self, bytes: Option<&[u8]>, to: (u32, usize, usize)) -> bool {
        let (Some(bytes), Some(room)) = (bytes, self.slice_mut(to)) else {
            return false;
        };
        if bytes.len() != room.len() {
            return false;
        }
        room.copy_from_slice(bytes);
        true
    }

    /// The bytes of a buffer.
    #[inline]
    pub fn bytes(&self, buffer: &Buffer) -> &[u8] {
        self.read(buffer.record, buffer.life, buffer.off, buffer.len)
    }

    /// The bytes of a held buffer from `off` on, or none.
    #[inline]
    fn read(&self, index: u32, life: u32, off: u32, len: u32) -> &[u8] {
        let Some(range) = self.range(index, life, off, len) else {
            return &[];
        };
        match self.slice(range) {
            Some(bytes) => bytes,
            None => &[],
        }
    }

    /// Lends a buffer's bytes writable. Nothing when the buffer was given
    /// back, or while another buffer reaches any of these bytes.
    #[inline]
    pub fn bytes_mut(&mut self, buffer: &Buffer) -> Option<&mut [u8]> {
        let range = self.range(buffer.record, buffer.life, buffer.off, buffer.len)?;
        let end = buffer.off.saturating_add(buffer.len);
        if self.floor(buffer.record, end) > buffer.off {
            return None;
        }
        self.slice_mut(range)
    }

    /// The bytes a view shows. Empty once the buffer was given back.
    #[inline]
    pub fn look(&self, view: View) -> &[u8] {
        self.read(view.record, view.life, view.off, view.len)
    }

    /// The headroom of a buffer: the bytes that can be written in front of
    /// it.
    #[inline]
    pub fn headroom(&self, buffer: &Buffer) -> usize {
        if self.record(buffer.record, buffer.life).is_none() {
            return 0;
        }
        let floor = self.floor(buffer.record, buffer.off);
        buffer.off.saturating_sub(floor) as usize
    }

    /// The tailroom of a buffer: the bytes that can be written behind it.
    #[inline]
    pub fn tailroom(&self, buffer: &Buffer) -> usize {
        if self.record(buffer.record, buffer.life).is_none() {
            return 0;
        }
        let end = buffer.off.saturating_add(buffer.len);
        let roof = self.roof(buffer.record, end);
        roof.saturating_sub(end) as usize
    }

    /// Writes bytes behind a buffer's bytes, into its tailroom, as many as
    /// fit. Returns how many.
    #[inline]
    pub fn append(&mut self, buffer: &mut Buffer, bytes: &[u8]) -> usize {
        let count = bytes.len().min(self.tailroom(buffer));
        let Ok(grown) = u32::try_from(count) else {
            return 0;
        };
        let Some((slab, _, end)) = self.range(buffer.record, buffer.life, buffer.off, buffer.len)
        else {
            return 0;
        };
        let Some(stop) = end.checked_add(count) else {
            return 0;
        };
        if !self.write(bytes.get(..count), (slab, end, stop)) {
            return 0;
        }
        buffer.len = buffer.len.saturating_add(grown);
        count
    }

    /// Turns the first `count` bytes of an empty buffer's tailroom into
    /// headroom, for headers a lower machine writes later with
    /// [`Mem::prepend`]. False when the buffer is not empty or has less
    /// tailroom.
    #[inline]
    pub fn leave_front(&self, buffer: &mut Buffer, count: usize) -> bool {
        match u32::try_from(count) {
            Ok(front) if buffer.len == 0 && count <= self.tailroom(buffer) => {
                buffer.off = buffer.off.saturating_add(front);
                true
            }
            _ => false,
        }
    }

    /// Writes bytes in front of a buffer's bytes, into its headroom.
    /// False, with nothing written, when they do not fit.
    #[inline]
    pub fn prepend(&mut self, buffer: &mut Buffer, bytes: &[u8]) -> bool {
        let Ok(count) = u32::try_from(bytes.len()) else {
            return false;
        };
        if bytes.len() > self.headroom(buffer) {
            return false;
        }
        let Some((slab, start, _)) = self.range(buffer.record, buffer.life, buffer.off, buffer.len)
        else {
            return false;
        };
        let Some(from) = start.checked_sub(bytes.len()) else {
            return false;
        };
        if !self.write(Some(bytes), (slab, from, start)) {
            return false;
        }
        buffer.off = buffer.off.saturating_sub(count);
        buffer.len = buffer.len.saturating_add(count);
        true
    }

    /// Copies the bytes a view shows behind a buffer's bytes, as many as
    /// fit. Returns how many. This is the copy a machine makes when it
    /// keeps bytes it was lent.
    #[inline]
    pub fn append_view(&mut self, buffer: &mut Buffer, view: View) -> usize {
        let count = view.len().min(self.tailroom(buffer));
        let Ok(grown) = u32::try_from(count) else {
            return 0;
        };
        let (Some((source, from, _)), Some((target, _, end))) = (
            self.range(view.record, view.life, view.off, view.len),
            self.range(buffer.record, buffer.life, buffer.off, buffer.len),
        ) else {
            return 0;
        };
        let Some(stop) = from.checked_add(count) else {
            return 0;
        };
        if !self.carry((source, from, stop), (target, end)) {
            return 0;
        }
        buffer.len = buffer.len.saturating_add(grown);
        count
    }

    /// Storage of `bytes` outside the slabs, held by an account and
    /// charged to it. Nothing, with nothing changed, when the account has
    /// no room.
    fn store(&mut self, id: AccountId, bytes: usize) -> Option<Store> {
        self.account(id)?;
        let span = u32::try_from(bytes).ok()?;
        if !self.fits(id.index, bytes) {
            return None;
        }
        let record = self.take_record()?;
        let life = self.hold(record, NONE, id.index, (0, span))?;
        self.add(id.index, bytes);
        Some(Store { record, life })
    }

    /// Makes storage `more` bytes larger and charges its holder for
    /// them. False, with nothing changed, when the holder has no room or
    /// the storage was given back.
    fn store_more(&mut self, store: &Store, more: usize) -> bool {
        let Some(record) = self.record(store.record, store.life) else {
            return false;
        };
        let account = record.account;
        let Some(hi) = u32::try_from(more)
            .ok()
            .and_then(|more| record.hi.checked_add(more))
        else {
            return false;
        };
        if !self.fits(account, more) {
            return false;
        }
        if let Some(record) = self.records.get_mut(store.record as usize) {
            record.hi = hi;
        }
        self.add(account, more);
        true
    }

    /// Makes storage `less` bytes smaller and charges its holder that
    /// much less. Nothing changes when the storage has fewer bytes or was
    /// given back.
    fn store_less(&mut self, store: &Store, less: usize) {
        let Some(record) = self.record(store.record, store.life) else {
            return;
        };
        let account = record.account;
        let Some(hi) = u32::try_from(less)
            .ok()
            .and_then(|less| record.hi.checked_sub(less))
        else {
            return;
        };
        if let Some(record) = self.records.get_mut(store.record as usize) {
            record.hi = hi;
        }
        self.sub(account, less);
        self.serve();
    }

    /// Gives storage back.
    fn store_free(&mut self, store: Store) {
        self.give_back(store.record, store.life);
    }

    /// A fork of a world: a copy of the memory, and the copy of `root`,
    /// the machines that live in it. Every buffer id and account id means
    /// the same in the copy.
    pub fn fork<R: Fork>(&self, root: &R) -> (Mem, R) {
        let mut line = Vec::new();
        let mut at = 0usize;
        while let Some(waiter) = self.line.get(at) {
            line.push(waiter.twin());
            at = at.saturating_add(1);
        }
        let copy = Mem {
            slabs: self.slabs.clone(),
            spare: self.spare,
            vacant: self.vacant,
            kept: self.kept,
            records: self.records.clone(),
            free_record: self.free_record,
            accounts: self.accounts.clone(),
            free_account: self.free_account,
            line,
            unready: self.unready,
            untold: self.untold,
            paths: Vec::new(),
        };
        (copy, root.fork(&Forking::new()))
    }

    /// Counts the ledger again from nothing and says what does not add
    /// up. A world that ran to its end and gave everything back passes
    /// with every account at zero.
    pub fn audit(&self) -> Result<(), Fault> {
        let mut tally = Tally {
            own: vec![0usize; self.accounts.len()],
            named: vec![0usize; self.accounts.len()],
            under: vec![0usize; self.accounts.len()],
            children: vec![0usize; self.accounts.len()],
            refs: vec![0u32; self.slabs.len()],
            spans: Vec::new(),
        };
        self.audit_records(&mut tally)?;
        self.audit_nesting(&mut tally)?;
        self.audit_accounts(&tally)?;
        self.audit_slabs(&tally.refs)?;
        tally.spans.sort_unstable();
        self.audit_overlaps(&tally.spans)?;
        self.audit_line()
    }

    /// Checks every held record and counts it for its account and its
    /// slab.
    fn audit_records(&self, tally: &mut Tally) -> Result<(), Fault> {
        let mut at = 0usize;
        while let Some(record) = self.records.get(at) {
            let Ok(index) = u32::try_from(at) else {
                return Err(Fault::Links);
            };
            at = at.saturating_add(1);
            if record.account == NONE {
                continue;
            }
            self.audit_record(index, record)?;
            let account = record.account as usize;
            let (Some(sum), Some(count)) =
                (tally.own.get_mut(account), tally.named.get_mut(account))
            else {
                return Err(Fault::Stale);
            };
            let Some(more) = sum.checked_add(record.span()) else {
                return Err(Fault::Charge);
            };
            *sum = more;
            *count = count.saturating_add(1);
            if let Some(seen) = tally.refs.get_mut(record.slab as usize) {
                *seen = seen.saturating_add(1);
                tally.spans.push((record.slab, record.lo, record.hi, index));
            }
        }
        Ok(())
    }

    /// One held record: its holder is open, its span lies in its slab,
    /// and its ring is sound.
    fn audit_record(&self, index: u32, record: &Record) -> Result<(), Fault> {
        match self.accounts.get(record.account as usize) {
            Some(account) if account.open => {}
            _ => return Err(Fault::Stale),
        }
        let whole = match self.slabs.get(record.slab as usize) {
            Some(slab) => slab.size.span(),
            None if record.slab == NONE && record.lo == 0 => record.hi,
            None => return Err(Fault::Slab),
        };
        if record.lo > record.hi || record.hi > whole {
            return Err(Fault::Span);
        }
        self.audit_ring(index, record)
    }

    /// A held record's ring: its neighbors are held, on the same slab,
    /// and name it back. Storage outside the slabs is always alone.
    fn audit_ring(&self, index: u32, record: &Record) -> Result<(), Fault> {
        let (Some(before), Some(after)) = (
            self.records.get(record.kin_prev as usize),
            self.records.get(record.kin_next as usize),
        ) else {
            return Err(Fault::Links);
        };
        let held = before.account != NONE
            && after.account != NONE
            && before.slab == record.slab
            && after.slab == record.slab;
        if !held || before.kin_next != index || after.kin_prev != index {
            return Err(Fault::Links);
        }
        if record.slab == NONE && record.kin_next != index {
            return Err(Fault::Links);
        }
        Ok(())
    }

    /// Counts for each open account the accounts under it and what they
    /// charge it.
    fn audit_nesting(&self, tally: &mut Tally) -> Result<(), Fault> {
        let mut at = 1usize;
        while let Some(account) = self.accounts.get(at) {
            at = at.saturating_add(1);
            if !account.open {
                continue;
            }
            match self.accounts.get(account.parent as usize) {
                Some(parent) if parent.open => {}
                _ => return Err(Fault::Stale),
            }
            let above = account.parent as usize;
            let (Some(sum), Some(count)) =
                (tally.under.get_mut(above), tally.children.get_mut(above))
            else {
                return Err(Fault::Stale);
            };
            let Some(more) = sum.checked_add(account.due()) else {
                return Err(Fault::Charge);
            };
            *sum = more;
            *count = count.saturating_add(1);
        }
        Ok(())
    }

    /// Every open account is charged what was counted for it, within its
    /// limit, and its lists are sound.
    fn audit_accounts(&self, tally: &Tally) -> Result<(), Fault> {
        let mut at = 0usize;
        while let Some(account) = self.accounts.get(at) {
            let Ok(index) = u32::try_from(at) else {
                return Err(Fault::Links);
            };
            let counted = (
                tally.own.get(at),
                tally.under.get(at),
                tally.named.get(at),
                tally.children.get(at),
            );
            at = at.saturating_add(1);
            if !account.open {
                continue;
            }
            let (Some(own), Some(under), Some(named), Some(children)) = counted else {
                return Err(Fault::Links);
            };
            let held = own.saturating_add(*under).saturating_add(account.plain);
            if held != account.used {
                return Err(Fault::Charge);
            }
            if account.used > account.limit || account.aside > account.limit {
                return Err(Fault::Limit);
            }
            if self.listed(index, account.records) != Some(*named) {
                return Err(Fault::Links);
            }
            if self.nested(index, account.child) != Some(*children) {
                return Err(Fault::Links);
            }
        }
        Ok(())
    }

    /// No two buffers reach the same bytes, except shares of one ring,
    /// which do not write what another of the ring spans. `spans` is
    /// each buffer's slab, span and record, sorted.
    fn audit_overlaps(&self, spans: &[(u32, u32, u32, u32)]) -> Result<(), Fault> {
        let mut at = 0usize;
        while at < spans.len() {
            self.audit_overlap(spans, at)?;
            at = at.saturating_add(1);
        }
        Ok(())
    }

    /// The span at `at` against every later span on its slab.
    fn audit_overlap(&self, spans: &[(u32, u32, u32, u32)], at: usize) -> Result<(), Fault> {
        let Some(one) = spans.get(at) else {
            return Ok(());
        };
        let mut next = at.saturating_add(1);
        while let Some(other) = spans.get(next) {
            if other.0 != one.0 {
                break;
            }
            let (lo, hi) = (one.1.max(other.1), one.2.min(other.2));
            if lo < hi && !self.kin(one.3, other.3) {
                return Err(Fault::Overlap);
            }
            next = next.saturating_add(1);
        }
        Ok(())
    }

    /// True when two records are in one ring.
    fn kin(&self, one: u32, other: u32) -> bool {
        let (mut at, mut steps) = (one, 0usize);
        loop {
            let Some(record) = self.records.get(at as usize) else {
                return false;
            };
            at = record.kin_next;
            steps = steps.saturating_add(1);
            if at == other {
                return true;
            }
            if at == one || steps > self.records.len() {
                return false;
            }
        }
    }

    /// The records on an account's list, when every one of them names the
    /// account and the list is sound.
    fn listed(&self, account: u32, first: u32) -> Option<usize> {
        let (mut at, mut prev, mut count) = (first, NONE, 0usize);
        while at != NONE {
            let record = self.records.get(at as usize)?;
            if record.account != account || record.prev != prev || count > self.records.len() {
                return None;
            }
            count = count.saturating_add(1);
            (prev, at) = (at, record.next);
        }
        Some(count)
    }

    /// The accounts on an account's list of children, when every one of
    /// them is open and under it and the list is sound.
    fn nested(&self, parent: u32, first: u32) -> Option<usize> {
        let (mut at, mut prev, mut count) = (first, NONE, 0usize);
        while at != NONE {
            let child = self.accounts.get(at as usize)?;
            if !child.open
                || child.parent != parent
                || child.prev != prev
                || count > self.accounts.len()
            {
                return None;
            }
            count = count.saturating_add(1);
            (prev, at) = (at, child.next);
        }
        Some(count)
    }

    /// Every slab's count is the buffers counted on it, the bytes kept
    /// are the slabs' bytes, and a slab with no buffer is on one list.
    fn audit_slabs(&self, refs: &[u32]) -> Result<(), Fault> {
        let (mut kept, mut unused, mut at) = (0usize, 0usize, 0usize);
        while let Some(slab) = self.slabs.get(at) {
            let (bytes, count) = (slab.bytes.len(), slab.refs);
            let counted = match refs.get(at) {
                Some(seen) => *seen,
                None => return Err(Fault::Slab),
            };
            if counted != count
                || (bytes != slab.size.bytes() && bytes != 0)
                || (count != 0 && bytes == 0)
            {
                return Err(Fault::Slab);
            }
            kept = kept.saturating_add(bytes);
            unused = unused.saturating_add(usize::from(count == 0));
            at = at.saturating_add(1);
        }
        if kept != self.kept {
            return Err(Fault::Slab);
        }
        let listed = self
            .spare_run(Size::Small)?
            .saturating_add(self.spare_run(Size::Medium)?)
            .saturating_add(self.spare_run(Size::Large)?)
            .saturating_add(self.vacant_run()?);
        if listed == unused {
            Ok(())
        } else {
            Err(Fault::Slab)
        }
    }

    /// The spare slabs of one size, when each is of that size, has its
    /// bytes, and has no buffer.
    fn spare_run(&self, size: Size) -> Result<usize, Fault> {
        let (mut at, mut count) = (self.spare.of(size), 0usize);
        while at != NONE {
            let Some(slab) = self.slabs.get(at as usize) else {
                return Err(Fault::Slab);
            };
            if slab.size != size
                || slab.refs != 0
                || slab.bytes.is_empty()
                || count > self.slabs.len()
            {
                return Err(Fault::Slab);
            }
            count = count.saturating_add(1);
            at = slab.next;
        }
        Ok(count)
    }

    /// The slabs whose bytes went back to the heap, when each has no
    /// bytes and no buffer.
    fn vacant_run(&self) -> Result<usize, Fault> {
        let (mut at, mut count) = (self.vacant, 0usize);
        while at != NONE {
            let Some(slab) = self.slabs.get(at as usize) else {
                return Err(Fault::Slab);
            };
            if slab.refs != 0 || !slab.bytes.is_empty() || count > self.slabs.len() {
                return Err(Fault::Slab);
            }
            count = count.saturating_add(1);
            at = slab.next;
        }
        Ok(count)
    }

    /// True when a waiter's held buffer is a whole fresh slab of its
    /// size, held by its account, with no other buffer on it.
    fn held_whole(&self, buffer: &Buffer, account: AccountId, size: Size) -> bool {
        let Some(record) = self.record(buffer.record, buffer.life) else {
            return false;
        };
        let Some(slab) = self.slabs.get(record.slab as usize) else {
            return false;
        };
        slab.size == size
            && slab.refs == 1
            && record.account == account.index
            && record.lo == 0
            && record.hi == size.span()
    }

    fn audit_line(&self) -> Result<(), Fault> {
        let (mut unready, mut untold, mut at) = (0usize, 0usize, 0usize);
        while let Some(waiter) = self.line.get(at) {
            at = at.saturating_add(1);
            if self.account(waiter.account).is_none() {
                return Err(Fault::Stale);
            }
            match &waiter.held {
                Some(buffer) => {
                    if !self.held_whole(buffer, waiter.account, waiter.size) {
                        return Err(Fault::Waiting);
                    }
                    if !waiter.told {
                        untold = untold.saturating_add(1);
                    }
                }
                None => {
                    if self.fits(waiter.account.index, waiter.size.bytes())
                        || !self.possible(waiter.account, waiter.size)
                    {
                        return Err(Fault::Waiting);
                    }
                    unready = unready.saturating_add(1);
                }
            }
        }
        if (unready, untold) == (self.unready, self.untold) {
            Ok(())
        } else {
            Err(Fault::Waiting)
        }
    }
}

/// What an audit counts on its way through the ledger.
struct Tally {
    /// For each account, the spans of what it holds.
    own: Vec<usize>,
    /// For each account, how many records name it.
    named: Vec<usize>,
    /// For each account, what the accounts under it charge it.
    under: Vec<usize>,
    /// For each account, how many accounts are under it.
    children: Vec<usize>,
    /// For each slab, how many buffers refer to it.
    refs: Vec<u32>,
    /// Each buffer's slab, span and record.
    spans: Vec<(u32, u32, u32, u32)>,
}

/// True when two paths are the same places in the same order.
fn same(one: &[u32], other: &[u32]) -> bool {
    if one.len() != other.len() {
        return false;
    }
    let mut at = 0usize;
    while let (Some(left), Some(right)) = (one.get(at), other.get(at)) {
        if left != right {
            return false;
        }
        at = at.saturating_add(1);
    }
    true
}
