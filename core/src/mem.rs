//! The allocator: slabs of a few sizes, the buffers cut from them, the
//! accounts that pay for them, and the line of machines waiting for memory.
//!
//! The allocator is the one thing that is not a machine. It is passed by
//! reference into every step, and nothing else allocates what a world
//! holds.
//!
//! A slab is one piece of the backing, of one of the [`Size`]s. A
//! [`Buffer`] is a part of one slab: its span. A fresh buffer's span is
//! the whole slab. [`Mem::split`] cuts a span in two, and [`Mem::share`]
//! makes a second buffer over bytes that from then on are only read. The
//! allocator keeps a record for every buffer: its slab, its span, and the
//! account that holds it.
//!
//! The ledger, which [`Mem::audit`] counts again from nothing:
//! - an account is charged the spans of the buffers it holds, plus its
//!   plain count, plus what the accounts under it are charged, and never
//!   more than its limit;
//! - a slab's count is the number of buffers that refer to it, and a slab
//!   is free exactly when that count is zero;
//! - no byte can be written through one buffer and reached through
//!   another, so the bytes buffers refer to are never more than the bytes
//!   charged for them;
//! - after an account is closed, no buffer and no waiter names it.

use alloc::boxed::Box;
use alloc::collections::VecDeque;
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
        self.len -= n;
    }

    /// Trims `n` bytes from the back, or all of them when there are fewer.
    #[inline]
    pub fn chop(&mut self, n: usize) {
        let n = u32::try_from(n).unwrap_or(u32::MAX).min(self.len);
        self.len -= n;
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
    /// Nothing, with nothing changed, when that account has no room or
    /// the memory has no slab.
    #[inline]
    pub fn copy<B: Backing>(&self, mem: &mut Mem<B>) -> Option<Buffer> {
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
            len: self.len - n,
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
    /// An account is charged more than its limit.
    Limit,
    /// A slab's count is not the number of buffers that refer to it, or a
    /// slab is on the free list while a buffer refers to it, or off it
    /// while none does.
    Slab,
    /// A buffer's span does not lie inside its slab.
    Span,
    /// Two buffers reach the same bytes and one of them can write there.
    Overlap,
    /// A buffer or a waiter names an account that is closed.
    Stale,
    /// One of the lists is broken.
    Links,
    /// A waiter's held buffer is not a whole fresh slab of its own, or a
    /// waiter is left waiting for a request that can be met.
    Waiting,
}

/// One piece of the backing.
#[derive(Clone, Debug)]
struct Slab {
    /// Where it starts in the backing.
    at: u32,
    size: Size,
    /// The buffers that refer to it.
    refs: u32,
    /// The next free slab of its size.
    next: u32,
}

/// What the allocator knows of one buffer: its slab, its span, and its
/// holder.
#[derive(Clone, Debug)]
struct Record {
    slab: u32,
    life: u32,
    /// The account that holds it, or `NONE` when the record is free.
    account: u32,
    /// Its span in the slab, which its holder is charged for.
    lo: u32,
    hi: u32,
    /// The part of the span that cannot be written while the slab has shares.
    /// Empty when the two are equal.
    flo: u32,
    fhi: u32,
    /// The records of one account, or the free records.
    prev: u32,
    next: u32,
}

impl Record {
    /// The bytes of its span.
    #[inline]
    fn span(&self) -> usize {
        self.hi.saturating_sub(self.lo) as usize
    }

    /// Keeps the shared part that lies between `lo` and `hi`.
    #[inline]
    fn clamp(&mut self, lo: u32, hi: u32) {
        let (flo, fhi) = (self.flo.max(lo), self.fhi.min(hi));
        (self.flo, self.fhi) = if flo < fhi { (flo, fhi) } else { (lo, lo) };
    }
}

#[derive(Clone, Debug)]
struct Account {
    parent: u32,
    limit: usize,
    /// Its buffers' spans, its plain count, and what the accounts under it
    /// are charged.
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
            held: self.held.as_ref().map(Buffer::twin),
            told: self.told,
        }
    }
}

/// Where an allocator's bytes come from: the heap ([`Heap`]) or memory
/// the caller hands over ([`Fixed`]). A machine is stepped with a
/// `Mem<B>` for any `B`, so it never names one.
pub trait Backing {
    /// The bytes that exist so far.
    fn all(&self) -> &[u8];

    /// The bytes that exist so far, to write.
    fn all_mut(&mut self) -> &mut [u8];

    /// The most bytes there can be.
    fn limit(&self) -> usize;

    /// Makes the bytes up to `end` exist. False when the backing is too
    /// small.
    fn reach(&mut self, end: usize) -> bool;
}

/// Bytes from the heap, taken as they are needed, up to a limit.
#[derive(Debug)]
pub struct Heap {
    bytes: Vec<u8>,
    limit: usize,
}

impl Backing for Heap {
    #[inline]
    fn all(&self) -> &[u8] {
        &self.bytes
    }

    #[inline]
    fn all_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    fn limit(&self) -> usize {
        self.limit
    }

    fn reach(&mut self, end: usize) -> bool {
        if end > self.limit {
            return false;
        }
        if end > self.bytes.len() {
            if self.bytes.try_reserve(end - self.bytes.len()).is_err() {
                return false;
            }
            self.bytes.resize(end, 0);
        }
        true
    }
}

/// Memory the caller handed over, all of it there from the start. The
/// allocator owns it until [`Mem::into_backing`] hands it back.
#[derive(Debug)]
pub struct Fixed {
    bytes: Box<[u8]>,
}

impl Fixed {
    /// The memory that was handed over.
    pub fn bytes(self) -> Box<[u8]> {
        self.bytes
    }
}

impl Backing for Fixed {
    #[inline]
    fn all(&self) -> &[u8] {
        &self.bytes
    }

    #[inline]
    fn all_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    fn limit(&self) -> usize {
        self.bytes.len()
    }

    fn reach(&mut self, end: usize) -> bool {
        end <= self.bytes.len()
    }
}

/// The allocator of one world, or of one sub-world that wants its own
/// memory.
#[derive(Debug)]
pub struct Mem<B> {
    backing: B,
    /// The bytes of the backing cut into slabs so far.
    carved: usize,
    slabs: Vec<Slab>,
    /// The first free slab of each size.
    spare: PerSize<u32>,
    records: Vec<Record>,
    free_record: u32,
    accounts: Vec<Account>,
    free_account: u32,
    /// The waiters, oldest first.
    line: VecDeque<Waiter>,
    /// The waiters with no buffer held for them yet.
    unready: usize,
    /// The waiters with a buffer held whose path the driver has not taken.
    untold: usize,
    /// Path storage of waiters that left the line, to use again.
    paths: Vec<Vec<u32>>,
}

impl Mem<Heap> {
    /// An allocator that takes up to `limit` bytes from the heap, as they
    /// are needed.
    pub fn heap(limit: usize) -> Self {
        Mem::over(Heap {
            bytes: Vec::new(),
            limit,
        })
    }
}

impl Mem<Fixed> {
    /// An allocator over memory the caller hands over. [`Mem::into_backing`] hands
    /// it back.
    pub fn fixed(bytes: Box<[u8]>) -> Self {
        Mem::over(Fixed { bytes })
    }
}

impl<B: Backing> Mem<B> {
    fn over(backing: B) -> Self {
        let root = Account {
            parent: NONE,
            limit: backing.limit(),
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
            backing,
            carved: 0,
            slabs: Vec::new(),
            spare: PerSize::all(NONE),
            records: Vec::new(),
            free_record: NONE,
            accounts: vec![root],
            free_account: NONE,
            line: VecDeque::new(),
            unready: 0,
            untold: 0,
            paths: Vec::new(),
        }
    }

    /// The account everything sits under. Its limit is the backing's size.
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

    /// Opens an account under `parent` that may hold up to `limit` bytes.
    pub fn open(&mut self, parent: AccountId, limit: usize) -> Option<AccountId> {
        let first = self.account(parent)?.child;
        let fresh = Account {
            parent: parent.index,
            limit,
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
        self.accounts.get_mut(parent.index as usize)?.child = index;
        let life = self.accounts.get(index as usize)?.life;
        Some(AccountId { index, life })
    }

    /// The bytes charged to an account: its buffers' spans, its plain
    /// count, and the accounts under it. Zero for a closed account.
    #[inline]
    pub fn used(&self, id: AccountId) -> usize {
        self.account(id).map_or(0, |account| account.used)
    }

    /// The spans of the buffers an account itself holds, counted one by
    /// one.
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
    /// above it is at its limit.
    #[inline]
    pub fn room(&self, id: AccountId) -> usize {
        let Some(mut account) = self.account(id) else {
            return 0;
        };
        let mut room = usize::MAX;
        loop {
            room = room.min(account.limit.saturating_sub(account.used));
            match self.accounts.get(account.parent as usize) {
                Some(parent) => account = parent,
                None => return room,
            }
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

    #[inline]
    fn fits(&self, index: u32, bytes: usize) -> bool {
        let mut at = index;
        while let Some(account) = self.accounts.get(at as usize) {
            if account.limit.saturating_sub(account.used) < bytes {
                return false;
            }
            at = account.parent;
        }
        true
    }

    #[inline]
    fn add(&mut self, index: u32, bytes: usize) {
        let mut at = index;
        while let Some(account) = self.accounts.get_mut(at as usize) {
            account.used = account.used.saturating_add(bytes);
            at = account.parent;
        }
    }

    #[inline]
    fn sub(&mut self, index: u32, bytes: usize) {
        let mut at = index;
        while let Some(account) = self.accounts.get_mut(at as usize) {
            account.used = account.used.saturating_sub(bytes);
            at = account.parent;
        }
    }

    /// Charges a plain count of bytes: memory kept outside the buffers,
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

    /// True when a slab of `size` can be had now: one is free, or the
    /// backing has room to cut one.
    #[inline]
    fn slab_ready(&self, size: Size) -> bool {
        self.spare.of(size) != NONE
            || self
                .carved
                .checked_add(size.bytes())
                .is_some_and(|end| end <= self.backing.limit() && u32::try_from(end).is_ok())
    }

    /// Takes a free slab of `size` off its list, or cuts one from the
    /// backing.
    #[inline]
    fn take_slab(&mut self, size: Size) -> Option<u32> {
        let head = self.spare.of(size);
        if let Some(slab) = self.slabs.get_mut(head as usize) {
            self.spare.set(size, slab.next);
            slab.next = NONE;
            return Some(head);
        }
        let at = u32::try_from(self.carved).ok()?;
        let end = self.carved.checked_add(size.bytes())?;
        u32::try_from(end).ok()?;
        let index = u32::try_from(self.slabs.len())
            .ok()
            .filter(|&index| index != NONE)?;
        self.slabs.try_reserve(1).ok()?;
        if !self.backing.reach(end) {
            return None;
        }
        self.carved = end;
        self.slabs.push(Slab {
            at,
            size,
            refs: 0,
            next: NONE,
        });
        Some(index)
    }

    /// Puts a slab no buffer refers to on its size's free list.
    #[inline]
    fn spare_slab(&mut self, index: u32) {
        if let Some(slab) = self.slabs.get_mut(index as usize) {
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
            flo: 0,
            fhi: 0,
            prev: NONE,
            next: NONE,
        });
        Some(index)
    }

    /// Fills a record taken with [`Mem::take_record`], counts it on its
    /// slab, and puts it at the head of its account's list. Charges
    /// nothing. Returns the record's life.
    #[inline]
    fn hold(
        &mut self,
        index: u32,
        slab: u32,
        account: u32,
        span: (u32, u32),
        shared: (u32, u32),
    ) -> Option<u32> {
        let first = self.accounts.get(account as usize)?.records;
        let record = self.records.get_mut(index as usize)?;
        record.slab = slab;
        record.account = account;
        (record.lo, record.hi) = span;
        (record.flo, record.fhi) = shared;
        record.prev = NONE;
        record.next = first;
        let life = record.life;
        if let Some(before) = self.records.get_mut(first as usize) {
            before.prev = index;
        }
        self.accounts.get_mut(account as usize)?.records = index;
        let slab = self.slabs.get_mut(slab as usize)?;
        slab.refs = slab.refs.saturating_add(1);
        Some(life)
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

    /// Ends a record: takes it off its account's list, takes its count off
    /// its slab, frees the slab when that was the last, and puts the
    /// record on the free list. Does not touch the charges. Returns its
    /// holder and the bytes of its span.
    #[inline]
    fn end(&mut self, index: u32) -> Option<(u32, usize)> {
        self.unlist(index);
        let free = self.free_record;
        let record = self.records.get_mut(index as usize)?;
        let (account, slab) = (record.account, record.slab);
        let bytes = record.span();
        record.life = record.life.wrapping_add(1);
        record.account = NONE;
        record.prev = NONE;
        record.next = free;
        self.free_record = index;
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
        let life = self.hold(record, slab, id.index, (0, size.span()), (0, 0))?;
        self.add(id.index, size.bytes());
        Some(Buffer {
            record,
            life,
            off: 0,
            len: 0,
        })
    }

    /// A buffer for the machine at `who`, charged to `id`.
    ///
    /// When there is none, the machine joins the line and gets nothing.
    /// When memory comes back that makes its request possible, the
    /// allocator holds a buffer for it and [`Mem::next_ready`] gives its
    /// path. Asking again from the same place then gives the held buffer.
    #[inline]
    pub fn alloc(&mut self, id: AccountId, size: Size, who: &Path) -> Option<Buffer> {
        if !self.line.is_empty()
            && let Some(at) = self.line.iter().position(|waiter| {
                waiter.account == id && waiter.size == size && waiter.path == who.keys
            })
        {
            self.line.get(at)?.held.as_ref()?;
            let waiter = self.line.remove(at)?;
            if !waiter.told {
                self.untold = self.untold.saturating_sub(1);
            }
            self.keep(waiter.path);
            return waiter.held;
        }
        if let Some(buffer) = self.grant(id, size) {
            return Some(buffer);
        }
        self.account(id)?;
        let mut path = self.paths.pop().unwrap_or_default();
        path.clear();
        path.try_reserve(who.keys.len()).ok()?;
        path.extend_from_slice(&who.keys);
        self.line.try_reserve(1).ok()?;
        self.line.push_back(Waiter {
            path,
            account: id,
            size,
            held: None,
            told: false,
        });
        self.unready = self.unready.saturating_add(1);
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
        for waiter in self.line.iter_mut() {
            if waiter.held.is_some() && !waiter.told {
                waiter.told = true;
                self.untold = self.untold.saturating_sub(1);
                return into.set(&waiter.path);
            }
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

    /// The record of a buffer that is still held.
    #[inline]
    fn record(&self, index: u32, life: u32) -> Option<&Record> {
        self.records
            .get(index as usize)
            .filter(|record| record.life == life && record.account != NONE)
    }

    /// The account that holds a buffer. Nothing once it was given back.
    #[inline]
    pub fn holder(&self, buffer: &Buffer) -> Option<AccountId> {
        let index = self.record(buffer.record, buffer.life)?.account;
        let life = self.accounts.get(index as usize)?.life;
        Some(AccountId { index, life })
    }

    /// The bytes of a buffer's span: what its holder is charged for it.
    #[inline]
    pub fn charged(&self, buffer: &Buffer) -> usize {
        self.record(buffer.record, buffer.life)
            .map_or(0, |record| record.span())
    }

    /// Gives a buffer back. Its account is charged that much less, its
    /// slab is free once no other buffer refers to it, and the oldest
    /// waiter this makes room for has a buffer held for it.
    #[inline]
    pub fn free(&mut self, buffer: Buffer) {
        if self.record(buffer.record, buffer.life).is_none() {
            return;
        }
        if let Some((account, bytes)) = self.end(buffer.record) {
            self.sub(account, bytes);
            self.serve();
        }
    }

    /// Moves a buffer's charge and its record to another account. Serves
    /// no waiter. False, with nothing changed, when that account has no
    /// room.
    #[inline]
    fn shift(&mut self, buffer: &Buffer, to: AccountId) -> bool {
        let Some(record) = self.record(buffer.record, buffer.life) else {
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
        self.unlist(buffer.record);
        let first = self
            .accounts
            .get(to.index as usize)
            .map_or(NONE, |account| account.records);
        if let Some(before) = self.records.get_mut(first as usize) {
            before.prev = buffer.record;
        }
        if let Some(record) = self.records.get_mut(buffer.record as usize) {
            record.account = to.index;
            record.prev = NONE;
            record.next = first;
        }
        if let Some(holder) = self.accounts.get_mut(to.index as usize) {
            holder.records = buffer.record;
        }
        true
    }

    /// Moves a buffer's charge to the account that now holds it. False,
    /// with nothing changed, when that account has no room.
    #[inline]
    pub fn adopt(&mut self, buffer: &Buffer, to: AccountId) -> bool {
        if !self.shift(buffer, to) {
            return false;
        }
        self.serve();
        true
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
        let (slab, account, hi, shared) = (old.slab, old.account, old.hi, (old.flo, old.fhi));
        let index = self.take_record()?;
        let life = self.hold(index, slab, account, (cut, hi), shared)?;
        self.records.get_mut(index as usize)?.clamp(cut, hi);
        let first = self.records.get_mut(buffer.record as usize)?;
        let lo = first.lo;
        first.hi = cut;
        first.clamp(lo, cut);
        let rest = Buffer {
            record: index,
            life,
            off: cut,
            len: buffer.len - at,
        };
        buffer.len = at;
        Some(rest)
    }

    /// A second buffer over the same bytes, held by `to` and charged to it
    /// for those bytes. While another buffer refers to the slab, these
    /// bytes are only read, even after trimming. The last buffer can write
    /// them again. The first buffer
    /// keeps the room in front of them and behind them. Nothing, with
    /// nothing changed, when `to` has no room.
    pub fn share(&mut self, buffer: &Buffer, to: AccountId) -> Option<Buffer> {
        let end = buffer.off.checked_add(buffer.len)?;
        let old = self.record(buffer.record, buffer.life)?;
        if buffer.off < old.lo || end > old.hi {
            return None;
        }
        let slab = old.slab;
        self.account(to)?;
        if !self.fits(to.index, buffer.len()) {
            return None;
        }
        let index = self.take_record()?;
        let span = (buffer.off, end);
        let life = self.hold(index, slab, to.index, span, span)?;
        self.add(to.index, buffer.len());
        let first = self.records.get_mut(buffer.record as usize)?;
        if buffer.len > 0 {
            (first.flo, first.fhi) = if first.flo == first.fhi {
                span
            } else {
                (first.flo.min(span.0), first.fhi.max(span.1))
            };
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
        let (from, end) = self.range(buffer.record, buffer.life, buffer.off, buffer.len)?;
        let record = self.record(buffer.record, buffer.life)?;
        let size = self.slabs.get(record.slab as usize)?.size;
        let holder = self.holder(buffer)?;
        let mut copy = self.grant(holder, size)?;
        let to = self
            .range(copy.record, copy.life, buffer.off, buffer.len)
            .map(|(to, _)| to)
            .filter(|&to| {
                end <= self.backing.all().len() && to <= self.backing.all().len() - (end - from)
            });
        let Some(to) = to else {
            self.free(copy);
            return None;
        };
        self.backing.all_mut().copy_within(from..end, to);
        (copy.off, copy.len) = (buffer.off, buffer.len);
        Some(copy)
    }

    /// Closes an account: gives back every buffer and every charge it and
    /// the accounts under it hold, and forgets their waiters. Returns the
    /// bytes given back.
    pub fn close(&mut self, id: AccountId) -> usize {
        if id.index == 0 {
            return 0;
        }
        let Some(account) = self.account(id) else {
            return 0;
        };
        let (given, parent) = (account.used, account.parent);
        self.sub(parent, given);
        loop {
            let mut leaf = id.index;
            while let Some(child) = self
                .accounts
                .get(leaf as usize)
                .map(|account| account.child)
                .filter(|&child| child != NONE)
            {
                leaf = child;
            }
            self.close_leaf(leaf);
            if leaf == id.index {
                break;
            }
        }
        self.serve();
        given
    }

    fn close_leaf(&mut self, index: u32) {
        while let Some(record) = self
            .accounts
            .get(index as usize)
            .map(|account| account.records)
            .filter(|&record| record != NONE)
        {
            if self.end(record).is_none() {
                break;
            }
        }
        let free_account = self.free_account;
        let Some(account) = self.accounts.get_mut(index as usize) else {
            return;
        };
        let (parent, prev, next, life) = (account.parent, account.prev, account.next, account.life);
        account.open = false;
        account.life = life.wrapping_add(1);
        account.used = 0;
        account.plain = 0;
        account.records = NONE;
        account.next = free_account;
        self.free_account = index;
        if let Some(before) = self.accounts.get_mut(prev as usize) {
            before.next = next;
        } else if let Some(above) = self.accounts.get_mut(parent as usize) {
            above.child = next;
        }
        if let Some(after) = self.accounts.get_mut(next as usize) {
            after.prev = prev;
        }
        if self.line.is_empty() {
            return;
        }
        let closed = AccountId { index, life };
        let (mut unready, mut untold) = (self.unready, self.untold);
        let paths = &mut self.paths;
        self.line.retain_mut(|waiter| {
            if waiter.account != closed {
                return true;
            }
            if waiter.held.is_none() {
                unready = unready.saturating_sub(1);
            } else if !waiter.told {
                untold = untold.saturating_sub(1);
            }
            if paths.try_reserve(1).is_ok() {
                paths.push(core::mem::take(&mut waiter.path));
            }
            false
        });
        (self.unready, self.untold) = (unready, untold);
    }

    /// Where a buffer's or a view's bytes lie in the backing. Nothing when
    /// the buffer was given back or the bytes are not in its span.
    #[inline]
    fn range(&self, index: u32, life: u32, off: u32, len: u32) -> Option<(usize, usize)> {
        let record = self.record(index, life)?;
        let end = off.checked_add(len)?;
        if off < record.lo || end > record.hi {
            return None;
        }
        let at = self.slabs.get(record.slab as usize)?.at as usize;
        Some((at.checked_add(off as usize)?, at.checked_add(end as usize)?))
    }

    /// The bytes of a buffer.
    #[inline]
    pub fn bytes(&self, buffer: &Buffer) -> &[u8] {
        self.range(buffer.record, buffer.life, buffer.off, buffer.len)
            .and_then(|(start, end)| self.backing.all().get(start..end))
            .unwrap_or(&[])
    }

    /// Lends an unshared buffer's bytes writable. Shared or stale buffers
    /// are refused, including a buffer whose shared bytes were trimmed.
    #[inline]
    pub fn bytes_mut(&mut self, buffer: &Buffer) -> Option<&mut [u8]> {
        let record = self.record(buffer.record, buffer.life)?;
        if record.flo != record.fhi && self.slabs.get(record.slab as usize)?.refs != 1 {
            return None;
        }
        let (start, end) = self.range(buffer.record, buffer.life, buffer.off, buffer.len)?;
        self.backing.all_mut().get_mut(start..end)
    }

    /// The bytes a view shows. Empty once the buffer was given back.
    #[inline]
    pub fn look(&self, view: View) -> &[u8] {
        self.range(view.record, view.life, view.off, view.len)
            .and_then(|(start, end)| self.backing.all().get(start..end))
            .unwrap_or(&[])
    }

    /// The headroom of a buffer: the bytes that can be written in front of
    /// it.
    #[inline]
    pub fn headroom(&self, buffer: &Buffer) -> usize {
        let Some(record) = self.record(buffer.record, buffer.life) else {
            return 0;
        };
        let unique = self.slabs.get(record.slab as usize).is_some_and(|slab| slab.refs == 1);
        let floor = if unique || record.flo == record.fhi || record.flo >= buffer.off {
            record.lo
        } else {
            record.fhi
        };
        buffer.off.saturating_sub(floor) as usize
    }

    /// The tailroom of a buffer: the bytes that can be written behind it.
    #[inline]
    pub fn tailroom(&self, buffer: &Buffer) -> usize {
        let Some(record) = self.record(buffer.record, buffer.life) else {
            return 0;
        };
        let end = buffer.off.saturating_add(buffer.len);
        let unique = self.slabs.get(record.slab as usize).is_some_and(|slab| slab.refs == 1);
        let roof = if unique || record.flo == record.fhi || record.fhi <= end {
            record.hi
        } else {
            record.flo
        };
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
        let Some((_, end)) = self.range(buffer.record, buffer.life, buffer.off, buffer.len) else {
            return 0;
        };
        let (Some(to), Some(from)) = (
            end.checked_add(count)
                .and_then(|stop| self.backing.all_mut().get_mut(end..stop)),
            bytes.get(..count),
        ) else {
            return 0;
        };
        to.copy_from_slice(from);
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
        let Some((start, _)) = self.range(buffer.record, buffer.life, buffer.off, buffer.len)
        else {
            return false;
        };
        let Some(to) = start
            .checked_sub(bytes.len())
            .and_then(|from| self.backing.all_mut().get_mut(from..start))
        else {
            return false;
        };
        to.copy_from_slice(bytes);
        buffer.off -= count;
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
        let (Some((from, _)), Some((_, end))) = (
            self.range(view.record, view.life, view.off, view.len),
            self.range(buffer.record, buffer.life, buffer.off, buffer.len),
        ) else {
            return 0;
        };
        let (Some(stop), Some(limit)) = (from.checked_add(count), end.checked_add(count)) else {
            return 0;
        };
        let all = self.backing.all_mut();
        if stop > all.len() || limit > all.len() {
            return 0;
        }
        all.copy_within(from..stop, end);
        buffer.len = buffer.len.saturating_add(grown);
        count
    }

    fn twin<C>(&self, backing: C) -> Mem<C> {
        Mem {
            backing,
            carved: self.carved,
            slabs: self.slabs.clone(),
            spare: self.spare,
            records: self.records.clone(),
            free_record: self.free_record,
            accounts: self.accounts.clone(),
            free_account: self.free_account,
            line: self.line.iter().map(Waiter::twin).collect(),
            unready: self.unready,
            untold: self.untold,
            paths: Vec::new(),
        }
    }

    /// A copy of the memory on the heap.
    fn on_heap(&self) -> Mem<Heap> {
        self.twin(Heap {
            bytes: self.backing.all().to_vec(),
            limit: self.backing.limit(),
        })
    }

    /// A copy of the memory over `bytes`. Hands them back when they are
    /// fewer than this memory's.
    fn onto(&self, mut bytes: Box<[u8]>) -> Result<Mem<Fixed>, Box<[u8]>> {
        if bytes.len() < self.backing.limit() {
            return Err(bytes);
        }
        match (
            self.backing.all().get(..self.carved),
            bytes.get_mut(..self.carved),
        ) {
            (Some(used), Some(copy)) => copy.copy_from_slice(used),
            _ => return Err(bytes),
        }
        Ok(self.twin(Fixed { bytes }))
    }

    /// A fork of a world: a copy of the memory on the heap, and the copy
    /// of `root`, the machines that live in it. Every buffer id and
    /// account id means the same in the copy.
    pub fn fork<R: Fork>(&self, root: &R) -> (Mem<Heap>, R) {
        (self.on_heap(), root.fork(&Forking::new()))
    }

    /// A fork of a world over other memory the caller hands over. Hands
    /// that memory back when it is smaller than this one's.
    pub fn fork_onto<R: Fork>(
        &self,
        bytes: Box<[u8]>,
        root: &R,
    ) -> Result<(Mem<Fixed>, R), Box<[u8]>> {
        Ok((self.onto(bytes)?, root.fork(&Forking::new())))
    }

    /// Ends the memory and hands its backing back. Every buffer id and
    /// account id is dead from here on.
    pub fn into_backing(self) -> B {
        self.backing
    }

    /// Counts the ledger again from nothing and says what does not add
    /// up. A world that ran to its end and gave everything back passes
    /// with every account at zero.
    pub fn audit(&self) -> Result<(), Fault> {
        let mut own = vec![0usize; self.accounts.len()];
        let mut named = vec![0usize; self.accounts.len()];
        let mut under = vec![0usize; self.accounts.len()];
        let mut children = vec![0usize; self.accounts.len()];
        let mut refs = vec![0u32; self.slabs.len()];
        let mut spans = Vec::new();
        for record in &self.records {
            if record.account == NONE {
                continue;
            }
            self.accounts
                .get(record.account as usize)
                .filter(|account| account.open)
                .ok_or(Fault::Stale)?;
            let slab = self.slabs.get(record.slab as usize).ok_or(Fault::Slab)?;
            let shared = record.flo < record.fhi;
            if record.lo > record.hi
                || record.hi > slab.size.span()
                || record.flo > record.fhi
                || (shared && (record.flo < record.lo || record.fhi > record.hi))
            {
                return Err(Fault::Span);
            }
            let at = record.account as usize;
            let (sum, count) = (own.get_mut(at), named.get_mut(at));
            let (Some(sum), Some(count)) = (sum, count) else {
                return Err(Fault::Stale);
            };
            *sum = sum.checked_add(record.span()).ok_or(Fault::Charge)?;
            *count = count.saturating_add(1);
            let seen = refs.get_mut(record.slab as usize).ok_or(Fault::Slab)?;
            *seen = seen.saturating_add(1);
            spans.push((record.slab, record.lo, record.hi, record.flo, record.fhi));
        }
        for (index, account) in self.accounts.iter().enumerate() {
            if !account.open || index == 0 {
                continue;
            }
            self.accounts
                .get(account.parent as usize)
                .filter(|parent| parent.open)
                .ok_or(Fault::Stale)?;
            let at = account.parent as usize;
            let (sum, count) = (under.get_mut(at), children.get_mut(at));
            let (Some(sum), Some(count)) = (sum, count) else {
                return Err(Fault::Stale);
            };
            *sum = sum.checked_add(account.used).ok_or(Fault::Charge)?;
            *count = count.saturating_add(1);
        }
        for (index, account) in self.accounts.iter().enumerate() {
            if !account.open {
                continue;
            }
            let held = own
                .get(index)
                .zip(under.get(index))
                .and_then(|(own, under)| own.checked_add(*under)?.checked_add(account.plain));
            if held != Some(account.used) {
                return Err(Fault::Charge);
            }
            if account.used > account.limit {
                return Err(Fault::Limit);
            }
            let at = u32::try_from(index).map_err(|_| Fault::Links)?;
            if self.listed(at, account.records) != named.get(index).copied() {
                return Err(Fault::Links);
            }
            if self.nested(at, account.child) != children.get(index).copied() {
                return Err(Fault::Links);
            }
        }
        self.audit_slabs(&refs)?;
        spans.sort_unstable();
        for (at, one) in spans.iter().enumerate() {
            for other in spans.iter().skip(at.saturating_add(1)) {
                if other.0 != one.0 {
                    break;
                }
                let (lo, hi) = (one.1.max(other.1), one.2.min(other.2));
                let read_only = |span: &(u32, u32, u32, u32, u32)| span.3 <= lo && hi <= span.4;
                if lo < hi && !(read_only(one) && read_only(other)) {
                    return Err(Fault::Overlap);
                }
            }
        }
        self.audit_line()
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

    fn audit_slabs(&self, refs: &[u32]) -> Result<(), Fault> {
        let mut end = 0usize;
        let mut unused = 0usize;
        for (slab, seen) in self.slabs.iter().zip(refs) {
            if slab.at as usize != end || slab.refs != *seen {
                return Err(Fault::Slab);
            }
            end = end.checked_add(slab.size.bytes()).ok_or(Fault::Slab)?;
            if slab.refs == 0 {
                unused = unused.saturating_add(1);
            }
        }
        if end != self.carved || end > self.backing.all().len() || end > self.backing.limit() {
            return Err(Fault::Slab);
        }
        let mut spare = 0usize;
        for size in Size::ALL {
            let mut at = self.spare.of(size);
            while at != NONE {
                let slab = self.slabs.get(at as usize).ok_or(Fault::Slab)?;
                if slab.size != size || slab.refs != 0 || spare > self.slabs.len() {
                    return Err(Fault::Slab);
                }
                spare = spare.saturating_add(1);
                at = slab.next;
            }
        }
        if spare == unused {
            Ok(())
        } else {
            Err(Fault::Slab)
        }
    }

    fn audit_line(&self) -> Result<(), Fault> {
        let (mut unready, mut untold) = (0usize, 0usize);
        for waiter in &self.line {
            self.account(waiter.account).ok_or(Fault::Stale)?;
            match &waiter.held {
                Some(buffer) => {
                    let record = self
                        .record(buffer.record, buffer.life)
                        .ok_or(Fault::Waiting)?;
                    let whole = self
                        .slabs
                        .get(record.slab as usize)
                        .is_some_and(|slab| slab.size == waiter.size && slab.refs == 1);
                    if !whole
                        || record.account != waiter.account.index
                        || (record.lo, record.hi) != (0, waiter.size.span())
                    {
                        return Err(Fault::Waiting);
                    }
                    if !waiter.told {
                        untold = untold.saturating_add(1);
                    }
                }
                None => {
                    if self.fits(waiter.account.index, waiter.size.bytes())
                        && self.slab_ready(waiter.size)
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
