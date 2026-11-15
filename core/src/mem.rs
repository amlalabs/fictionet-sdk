//! The allocator: whole buffers of a few sizes, the accounts that pay for
//! them, and the line of machines waiting for each size.
//!
//! The allocator is the one thing that is not a machine. It is passed by
//! reference into every step, and nothing else allocates what a world
//! holds.
//!
//! The ledger it keeps, for a proof to state:
//! - an account's `used` equals the bytes of the buffers on its list, plus
//!   its plain charges, plus the `used` of the accounts under it;
//! - an account's `used` never exceeds its limit;
//! - a buffer is on exactly one account's list, or on its size's free list;
//! - after an account is closed, no buffer and no waiter names it.

use std::collections::VecDeque;

use fictionet_buf::Fork;

const NONE: u32 = u32::MAX;

/// The sizes buffers come in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum Size {
    /// 128 bytes.
    Small,
    /// 512 bytes.
    Medium,
    /// 2048 bytes.
    Large,
}

impl Size {
    /// The bytes a buffer of this size holds, and what it costs its
    /// account.
    #[inline]
    pub const fn bytes(self) -> usize {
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
#[derive(Clone, Debug, Default)]
struct PerSize<T> {
    small: T,
    medium: T,
    large: T,
}

impl<T> PerSize<T> {
    #[inline]
    fn of(&self, size: Size) -> &T {
        match size {
            Size::Small => &self.small,
            Size::Medium => &self.medium,
            Size::Large => &self.large,
        }
    }

    #[inline]
    fn of_mut(&mut self, size: Size) -> &mut T {
        match size {
            Size::Small => &mut self.small,
            Size::Medium => &mut self.medium,
            Size::Large => &mut self.large,
        }
    }
}

/// Who is charged. An account has a limit and may sit under another.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub struct AccountId {
    index: u32,
    life: u32,
}

/// A whole buffer: a small id with no pointer. The account that holds it
/// pays for it. It is given back with [`Mem::free`], or with everything
/// else its account holds by [`Mem::close`].
#[derive(Debug, PartialEq, Eq)]
pub struct Buffer {
    slot: u32,
    life: u32,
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

    /// A view of its bytes, to lend.
    #[inline]
    pub fn view(&self) -> View {
        View {
            slot: self.slot,
            life: self.life,
            off: self.off,
            len: self.len,
        }
    }

    fn twin(&self) -> Buffer {
        Buffer {
            slot: self.slot,
            life: self.life,
            off: self.off,
            len: self.len,
        }
    }
}

/// A buffer forks to the same id: in the fork of its world's memory
/// ([`Mem::fork`]) that id names the copy of its bytes, held by the copy
/// of its account.
impl Fork for Buffer {
    fn fork(&self) -> Self {
        self.twin()
    }
}

/// Bytes of a buffer someone else holds. It owns nothing. Once the buffer
/// is given back, the view reads as empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub struct View {
    slot: u32,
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

/// What the allocator knows of one buffer.
#[derive(Clone, Debug)]
struct Meta {
    at: u32,
    size: Size,
    life: u32,
    /// The account that holds it, or `NONE` when it is free.
    account: u32,
    /// The buffers of one account, or the free buffers of one size.
    prev: u32,
    next: u32,
}

#[derive(Clone, Debug)]
struct Account {
    parent: u32,
    limit: usize,
    used: usize,
    /// The first buffer it holds.
    buffers: u32,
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
            held: self.held.as_ref().map(Buffer::twin),
            told: self.told,
        }
    }
}

#[derive(Debug)]
enum Backing<'a> {
    Heap { bytes: Vec<u8>, limit: usize },
    Fixed(&'a mut [u8]),
}

impl Backing<'_> {
    #[inline]
    fn all(&self) -> &[u8] {
        match self {
            Backing::Heap { bytes, .. } => bytes,
            Backing::Fixed(bytes) => bytes,
        }
    }

    #[inline]
    fn all_mut(&mut self) -> &mut [u8] {
        match self {
            Backing::Heap { bytes, .. } => bytes,
            Backing::Fixed(bytes) => bytes,
        }
    }

    fn limit(&self) -> usize {
        match self {
            Backing::Heap { limit, .. } => *limit,
            Backing::Fixed(bytes) => bytes.len(),
        }
    }

    /// Makes the bytes up to `end` exist. False when the backing is too
    /// small.
    fn reach(&mut self, end: usize) -> bool {
        match self {
            Backing::Heap { bytes, limit } => {
                if end > *limit {
                    return false;
                }
                if end > bytes.len() {
                    if bytes.try_reserve(end - bytes.len()).is_err() {
                        return false;
                    }
                    bytes.resize(end, 0);
                }
                true
            }
            Backing::Fixed(bytes) => end <= bytes.len(),
        }
    }
}

/// The allocator of one world, or of one sub-world that wants its own
/// memory.
#[derive(Debug)]
pub struct Mem<'a> {
    backing: Backing<'a>,
    /// The bytes of the backing cut into buffers so far.
    carved: usize,
    metas: Vec<Meta>,
    free: PerSize<Option<u32>>,
    accounts: Vec<Account>,
    free_account: u32,
    /// The waiters for each size, oldest first.
    lines: PerSize<VecDeque<Waiter>>,
}

impl Mem<'static> {
    /// An allocator that takes up to `limit` bytes from the heap, as they
    /// are needed.
    pub fn heap(limit: usize) -> Self {
        Mem::over(Backing::Heap {
            bytes: Vec::new(),
            limit,
        })
    }
}

impl<'a> Mem<'a> {
    /// An allocator over memory the caller owns.
    pub fn fixed(bytes: &'a mut [u8]) -> Self {
        Mem::over(Backing::Fixed(bytes))
    }

    fn over(backing: Backing<'a>) -> Self {
        let root = Account {
            parent: NONE,
            limit: backing.limit(),
            used: 0,
            buffers: NONE,
            child: NONE,
            prev: NONE,
            next: NONE,
            life: 0,
            open: true,
        };
        Mem {
            backing,
            carved: 0,
            metas: Vec::new(),
            free: PerSize::default(),
            accounts: vec![root],
            free_account: NONE,
            lines: PerSize::default(),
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
            buffers: NONE,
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
                .filter(|&i| i != NONE)?;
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

    /// The bytes charged to an account: its buffers, its plain charges,
    /// and the accounts under it. Zero for a closed account.
    #[inline]
    pub fn used(&self, id: AccountId) -> usize {
        self.account(id).map_or(0, |account| account.used)
    }

    /// The bytes of the buffers on an account's own list, counted one by
    /// one.
    pub fn held(&self, id: AccountId) -> usize {
        let mut sum = 0usize;
        let mut slot = self.account(id).map_or(NONE, |account| account.buffers);
        while let Some(meta) = self.metas.get(slot as usize) {
            sum = sum.saturating_add(meta.size.bytes());
            slot = meta.next;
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
    pub fn waiting(&self) -> usize {
        self.count(|waiter| waiter.held.is_none())
    }

    /// The waiters whose buffer is held and whose path the driver has not
    /// taken yet.
    #[inline]
    pub fn ready(&self) -> usize {
        self.count(|waiter| waiter.held.is_some() && !waiter.told)
    }

    fn count(&self, which: impl Fn(&Waiter) -> bool) -> usize {
        [Size::Small, Size::Medium, Size::Large]
            .into_iter()
            .map(|size| {
                self.lines
                    .of(size)
                    .iter()
                    .filter(|waiter| which(waiter))
                    .count()
            })
            .sum()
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

    /// Charges a plain count of bytes: memory a machine keeps outside the
    /// buffers, such as a table. False when a limit would be passed.
    #[inline]
    pub fn charge(&mut self, id: AccountId, bytes: usize) -> bool {
        if self.account(id).is_none() || !self.fits(id.index, bytes) {
            return false;
        }
        self.add(id.index, bytes);
        true
    }

    /// Takes back a plain charge.
    #[inline]
    pub fn release(&mut self, id: AccountId, bytes: usize) {
        if self.account(id).is_some() {
            self.sub(id.index, bytes);
            self.serve();
        }
    }

    /// A buffer for an account right now, or nothing. Leaves no waiter.
    #[inline]
    pub fn grant(&mut self, id: AccountId, size: Size) -> Option<Buffer> {
        self.account(id)?;
        if !self.fits(id.index, size.bytes()) {
            return None;
        }
        let slot = match *self.free.of(size) {
            Some(slot) => {
                let next = self.metas.get(slot as usize)?.next;
                *self.free.of_mut(size) = self.metas.get(next as usize).map(|_| next);
                slot
            }
            None => {
                let at = u32::try_from(self.carved).ok()?;
                let end = self.carved.checked_add(size.bytes())?;
                let slot = u32::try_from(self.metas.len())
                    .ok()
                    .filter(|&s| s != NONE)?;
                u32::try_from(end).ok()?;
                self.metas.try_reserve(1).ok()?;
                if !self.backing.reach(end) {
                    return None;
                }
                self.carved = end;
                self.metas.push(Meta {
                    at,
                    size,
                    life: 0,
                    account: NONE,
                    prev: NONE,
                    next: NONE,
                });
                slot
            }
        };
        self.add(id.index, size.bytes());
        let first = self.accounts.get(id.index as usize)?.buffers;
        if let Some(meta) = self.metas.get_mut(first as usize) {
            meta.prev = slot;
        }
        let meta = self.metas.get_mut(slot as usize)?;
        meta.account = id.index;
        meta.prev = NONE;
        meta.next = first;
        let life = meta.life;
        self.accounts.get_mut(id.index as usize)?.buffers = slot;
        Some(Buffer {
            slot,
            life,
            off: 0,
            len: 0,
        })
    }

    /// A buffer for the machine at `who`, charged to `id`.
    ///
    /// When there is none, the machine joins the line for the size and
    /// gets nothing. When memory comes back that makes its request
    /// possible, the allocator holds a buffer for it and
    /// [`Mem::next_ready`] gives its path. Asking again from the same
    /// place then gives the held buffer.
    #[inline]
    pub fn alloc(&mut self, id: AccountId, size: Size, who: &Path) -> Option<Buffer> {
        let line = self.lines.of_mut(size);
        if let Some(at) = line
            .iter()
            .position(|waiter| waiter.account == id && waiter.path == who.keys)
        {
            line.get(at)?.held.as_ref()?;
            return line.remove(at)?.held;
        }
        if let Some(buffer) = self.grant(id, size) {
            return Some(buffer);
        }
        self.account(id)?;
        let mut path = Vec::new();
        path.try_reserve(who.keys.len()).ok()?;
        path.extend_from_slice(&who.keys);
        let line = self.lines.of_mut(size);
        line.try_reserve(1).ok()?;
        line.push_back(Waiter {
            path,
            account: id,
            held: None,
            told: false,
        });
        None
    }

    /// The path of the next waiter whose buffer is now held, for the
    /// driver to send "try again" down. False when there is none.
    #[inline]
    pub fn next_ready(&mut self, into: &mut Path) -> bool {
        for size in [Size::Small, Size::Medium, Size::Large] {
            for waiter in self.lines.of_mut(size).iter_mut() {
                if waiter.held.is_some() && !waiter.told {
                    waiter.told = true;
                    return into.set(&waiter.path);
                }
            }
        }
        false
    }

    /// Holds a buffer for each waiter whose request is now possible,
    /// oldest first.
    #[inline]
    fn serve(&mut self) {
        for size in [Size::Small, Size::Medium, Size::Large] {
            let mut at = 0;
            while let Some(waiter) = self.lines.of(size).get(at) {
                if waiter.held.is_none() {
                    let account = waiter.account;
                    if let Some(buffer) = self.grant(account, size)
                        && let Some(waiter) = self.lines.of_mut(size).get_mut(at)
                    {
                        waiter.held = Some(buffer);
                    }
                }
                at += 1;
            }
        }
    }

    #[inline]
    fn meta(&self, slot: u32, life: u32) -> Option<&Meta> {
        self.metas
            .get(slot as usize)
            .filter(|meta| meta.life == life && meta.account != NONE)
    }

    /// Takes a buffer off its account's list and puts it on its size's
    /// free list. Does not touch the charges.
    #[inline]
    fn unlink(&mut self, slot: u32) -> Option<(u32, Size)> {
        let meta = self.metas.get_mut(slot as usize)?;
        let (account, size, prev, next) = (meta.account, meta.size, meta.prev, meta.next);
        meta.life = meta.life.wrapping_add(1);
        meta.account = NONE;
        meta.prev = NONE;
        meta.next = self.free.of(size).unwrap_or(NONE);
        *self.free.of_mut(size) = Some(slot);
        if let Some(before) = self.metas.get_mut(prev as usize) {
            before.next = next;
        } else if let Some(holder) = self.accounts.get_mut(account as usize) {
            holder.buffers = next;
        }
        if let Some(after) = self.metas.get_mut(next as usize) {
            after.prev = prev;
        }
        Some((account, size))
    }

    /// Gives a buffer back. Its account is charged that much less, and the
    /// oldest waiter this makes room for has a buffer held for it.
    #[inline]
    pub fn free(&mut self, buffer: Buffer) {
        if self.meta(buffer.slot, buffer.life).is_none() {
            return;
        }
        if let Some((account, size)) = self.unlink(buffer.slot) {
            self.sub(account, size.bytes());
            self.serve();
        }
    }

    /// Moves a buffer's charge to the account that now holds it. False,
    /// with nothing changed, when that account has no room.
    #[inline]
    pub fn adopt(&mut self, buffer: &Buffer, to: AccountId) -> bool {
        let Some(meta) = self.meta(buffer.slot, buffer.life) else {
            return false;
        };
        let (from, size, prev, next) = (meta.account, meta.size, meta.prev, meta.next);
        if from == to.index {
            return true;
        }
        if self.account(to).is_none() {
            return false;
        }
        self.sub(from, size.bytes());
        if !self.fits(to.index, size.bytes()) {
            self.add(from, size.bytes());
            return false;
        }
        self.add(to.index, size.bytes());
        if let Some(before) = self.metas.get_mut(prev as usize) {
            before.next = next;
        } else if let Some(holder) = self.accounts.get_mut(from as usize) {
            holder.buffers = next;
        }
        if let Some(after) = self.metas.get_mut(next as usize) {
            after.prev = prev;
        }
        let first = self
            .accounts
            .get(to.index as usize)
            .map_or(NONE, |a| a.buffers);
        if let Some(meta) = self.metas.get_mut(first as usize) {
            meta.prev = buffer.slot;
        }
        if let Some(meta) = self.metas.get_mut(buffer.slot as usize) {
            meta.account = to.index;
            meta.prev = NONE;
            meta.next = first;
        }
        if let Some(holder) = self.accounts.get_mut(to.index as usize) {
            holder.buffers = buffer.slot;
        }
        self.serve();
        true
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
        while let Some(slot) = self
            .accounts
            .get(index as usize)
            .map(|account| account.buffers)
            .filter(|&slot| slot != NONE)
        {
            if self.unlink(slot).is_none() {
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
        let closed = AccountId { index, life };
        for size in [Size::Small, Size::Medium, Size::Large] {
            self.lines
                .of_mut(size)
                .retain(|waiter| waiter.account != closed);
        }
    }

    #[inline]
    fn span(&self, slot: u32, life: u32, off: u32, len: u32) -> Option<(usize, usize)> {
        let meta = self.meta(slot, life)?;
        let start = (meta.at as usize).checked_add(off as usize)?;
        let end = start.checked_add(len as usize)?;
        let limit = (meta.at as usize).checked_add(meta.size.bytes())?;
        (end <= limit).then_some((start, end))
    }

    /// The bytes of a buffer.
    #[inline]
    pub fn bytes(&self, buffer: &Buffer) -> &[u8] {
        self.span(buffer.slot, buffer.life, buffer.off, buffer.len)
            .and_then(|(start, end)| self.backing.all().get(start..end))
            .unwrap_or(&[])
    }

    /// The bytes a view shows. Empty once the buffer was given back.
    #[inline]
    pub fn look(&self, view: View) -> &[u8] {
        self.span(view.slot, view.life, view.off, view.len)
            .and_then(|(start, end)| self.backing.all().get(start..end))
            .unwrap_or(&[])
    }

    /// The bytes a buffer can still take at its end.
    #[inline]
    pub fn space(&self, buffer: &Buffer) -> usize {
        self.meta(buffer.slot, buffer.life).map_or(0, |meta| {
            meta.size
                .bytes()
                .saturating_sub(buffer.off as usize)
                .saturating_sub(buffer.len as usize)
        })
    }

    /// Writes bytes at the end of a buffer, as many as fit. Returns how
    /// many.
    #[inline]
    pub fn append(&mut self, buffer: &mut Buffer, bytes: &[u8]) -> usize {
        let count = bytes.len().min(self.space(buffer));
        let Some((_, end)) = self.span(buffer.slot, buffer.life, buffer.off, buffer.len) else {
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
        buffer.len = buffer.len.saturating_add(count as u32);
        count
    }

    /// Leaves `count` bytes of room in front of an empty buffer, for
    /// headers a lower machine writes later with [`Mem::prepend`]. False
    /// when the buffer is not empty or is too small.
    #[inline]
    pub fn leave_front(&self, buffer: &mut Buffer, count: usize) -> bool {
        match u32::try_from(count) {
            Ok(front) if buffer.len == 0 && count <= self.space(buffer) => {
                buffer.off = buffer.off.saturating_add(front);
                true
            }
            _ => false,
        }
    }

    /// Writes bytes in front of a buffer, into room left there or trimmed
    /// from it. False, with nothing written, when they do not fit.
    #[inline]
    pub fn prepend(&mut self, buffer: &mut Buffer, bytes: &[u8]) -> bool {
        let Ok(count) = u32::try_from(bytes.len()) else {
            return false;
        };
        if count > buffer.off {
            return false;
        }
        let Some((start, _)) = self.span(buffer.slot, buffer.life, buffer.off, buffer.len) else {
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

    /// Copies the bytes a view shows to the end of a buffer, as many as
    /// fit. Returns how many. This is the copy a machine makes when it
    /// keeps bytes it was lent.
    #[inline]
    pub fn append_view(&mut self, buffer: &mut Buffer, view: View) -> usize {
        let count = view.len().min(self.space(buffer));
        let (Some((from, _)), Some((_, end))) = (
            self.span(view.slot, view.life, view.off, view.len),
            self.span(buffer.slot, buffer.life, buffer.off, buffer.len),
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
        buffer.len = buffer.len.saturating_add(count as u32);
        count
    }

    fn twin<'b>(&self, backing: Backing<'b>) -> Mem<'b> {
        let twin_line = |size| self.lines.of(size).iter().map(Waiter::twin).collect();
        Mem {
            backing,
            carved: self.carved,
            metas: self.metas.clone(),
            free: self.free.clone(),
            accounts: self.accounts.clone(),
            free_account: self.free_account,
            lines: PerSize {
                small: twin_line(Size::Small),
                medium: twin_line(Size::Medium),
                large: twin_line(Size::Large),
            },
        }
    }

    /// A copy of the memory on the heap, for a fork of its world. Every
    /// buffer id and account id means the same in the copy.
    pub fn fork(&self) -> Mem<'static> {
        self.twin(Backing::Heap {
            bytes: self.backing.all().to_vec(),
            limit: self.backing.limit(),
        })
    }

    /// A copy of the memory over other memory the caller owns. Nothing
    /// when that memory is smaller than this one's.
    pub fn fork_onto<'b>(&self, bytes: &'b mut [u8]) -> Option<Mem<'b>> {
        if bytes.len() < self.backing.limit() {
            return None;
        }
        let used = self.backing.all().get(..self.carved)?;
        bytes.get_mut(..self.carved)?.copy_from_slice(used);
        Some(self.twin(Backing::Fixed(bytes)))
    }
}
