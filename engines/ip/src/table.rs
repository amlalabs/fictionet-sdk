//! Tables over memory the caller provides.
//!
//! [`Table`] keeps items in rows of a caller's slice. A row never moves
//! while its item is held, so a row number names the item. Rows are linked
//! into chains ([`Chain`]), each an order over its rows: adding, removing or
//! moving a row relinks it and moves no item. Several chains may share one
//! table. A freed row goes first on the free list; rows never used come
//! after `fresh`. Taking and freeing a row is one step whatever the table's
//! size.
//!
//! [`Buckets`] finds a row by its key: each bucket of a caller's slice
//! heads a list of rows threaded through the rows' `bucket` links. The
//! bucket of a key is its hash under a secret key, so a peer cannot choose
//! keys that share a bucket.
//!
//! [`Ring`] is a queue over a caller's slice, oldest first.

/// No row: the end of a chain or list. Every row number at or past a
/// table's length reads as no row.
pub const END: usize = usize::MAX;

/// One row of a [`Table`]: its item, if held, its neighbors in its chain,
/// and the next row in its bucket.
#[derive(Debug)]
pub struct Row<T> {
    item: Option<T>,
    next: usize,
    prev: usize,
    bucket: usize,
}

impl<T> Row<T> {
    /// A row that holds nothing.
    pub const EMPTY: Self = Self {
        item: None,
        next: END,
        prev: END,
        bucket: END,
    };
}

/// One chain of rows in a [`Table`], first to last: where it starts and
/// ends and how many rows it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chain {
    pub(crate) head: usize,
    pub(crate) tail: usize,
    pub(crate) len: usize,
}

impl Chain {
    /// No rows.
    pub const EMPTY: Self = Self {
        head: END,
        tail: END,
        len: 0,
    };
}

/// Items in rows of the caller's slice `S`.
#[derive(Debug)]
pub struct Table<T, S> {
    rows: S,
    free: usize,
    fresh: usize,
    len: usize,
    marker: core::marker::PhantomData<T>,
}

impl<T, S: AsRef<[Row<T>]> + AsMut<[Row<T>]>> Table<T, S> {
    /// A table over the caller's rows, every one of them free. Rows the
    /// table has not reached yet need no setting up.
    pub(crate) const fn new(rows: S) -> Self {
        Self {
            rows,
            free: END,
            fresh: 0,
            len: 0,
            marker: core::marker::PhantomData,
        }
    }

    /// How many rows the table has.
    #[inline]
    pub(crate) fn capacity(&self) -> usize {
        let rows: &[Row<T>] = self.rows.as_ref();
        rows.len()
    }

    /// Rows held, over every chain.
    #[inline]
    pub(crate) const fn len(&self) -> usize {
        self.len
    }

    /// Whether every row is held.
    pub(crate) fn is_full(&self) -> bool {
        self.len >= self.capacity()
    }

    /// The item in row `row`.
    #[inline]
    pub(crate) fn get(&self, row: usize) -> Option<&T> {
        let rows: &[Row<T>] = self.rows.as_ref();
        if row >= rows.len() {
            return None;
        }
        match &rows[row].item {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// A copy of the item in row `row`.
    #[inline]
    pub(crate) fn copied(&self, row: usize) -> Option<T>
    where
        T: Copy,
    {
        let rows: &[Row<T>] = self.rows.as_ref();
        if row >= rows.len() {
            return None;
        }
        rows[row].item
    }

    /// The item in row `row`, to change in place.
    pub(crate) fn get_mut(&mut self, row: usize) -> Option<&mut T> {
        let rows: &mut [Row<T>] = self.rows.as_mut();
        if row >= rows.len() {
            return None;
        }
        match &mut rows[row].item {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// The row after `row` in its chain, or `END`.
    #[inline]
    pub(crate) fn next(&self, row: usize) -> usize {
        let rows: &[Row<T>] = self.rows.as_ref();
        match rows.get(row) {
            Some(r) => r.next,
            None => END,
        }
    }

    /// The row after `row` in its bucket, or `END`.
    #[inline]
    pub(crate) fn bucket_next(&self, row: usize) -> usize {
        let rows: &[Row<T>] = self.rows.as_ref();
        match rows.get(row) {
            Some(r) => r.bucket,
            None => END,
        }
    }

    fn set_next(&mut self, row: usize, next: usize) {
        let rows: &mut [Row<T>] = self.rows.as_mut();
        if let Some(r) = rows.get_mut(row) {
            r.next = next;
        }
    }

    fn set_prev(&mut self, row: usize, prev: usize) {
        let rows: &mut [Row<T>] = self.rows.as_mut();
        if let Some(r) = rows.get_mut(row) {
            r.prev = prev;
        }
    }

    fn prev(&self, row: usize) -> usize {
        let rows: &[Row<T>] = self.rows.as_ref();
        match rows.get(row) {
            Some(r) => r.prev,
            None => END,
        }
    }

    /// Sets the row after `row` in its bucket.
    pub(crate) fn set_bucket(&mut self, row: usize, next: usize) {
        let rows: &mut [Row<T>] = self.rows.as_mut();
        if let Some(r) = rows.get_mut(row) {
            r.bucket = next;
        }
    }

    /// Takes a free row off the free list, else the first never used; `END`
    /// when every row is held.
    fn take_free(&mut self) -> usize {
        let free = self.free;
        if free != END {
            self.free = self.next(free);
            return free;
        }
        if self.fresh < self.capacity() {
            let row = self.fresh;
            self.fresh = row + 1;
            return row;
        }
        END
    }

    /// Puts `item` in a free row linked into `chain` right after `after`
    /// (first in the chain when `after` is `END`), and gives the row. Hands
    /// `item` back when every row is held. `after` must be in `chain`.
    pub(crate) fn insert_after(
        &mut self,
        chain: &mut Chain,
        after: usize,
        item: T,
    ) -> Result<usize, T> {
        let row = self.take_free();
        let rows: &mut [Row<T>] = self.rows.as_mut();
        let Some(r) = rows.get_mut(row) else {
            return Err(item);
        };
        r.item = Some(item);
        r.bucket = END;
        let follower = if after == END {
            chain.head
        } else {
            self.next(after)
        };
        self.set_next(row, follower);
        self.set_prev(row, after);
        if after == END {
            chain.head = row;
        } else {
            self.set_next(after, row);
        }
        if follower == END {
            chain.tail = row;
        } else {
            self.set_prev(follower, row);
        }
        chain.len += 1;
        self.len += 1;
        Ok(row)
    }

    /// Adds `item` last in `chain`.
    pub(crate) fn push_back(&mut self, chain: &mut Chain, item: T) -> Result<usize, T> {
        let tail = chain.tail;
        self.insert_after(chain, tail, item)
    }

    /// Takes row `row` out of `chain`, which its neighbors close over.
    fn unlink(&mut self, chain: &mut Chain, row: usize) {
        let before = self.prev(row);
        let after = self.next(row);
        if before == END {
            chain.head = after;
        } else {
            self.set_next(before, after);
        }
        if after == END {
            chain.tail = before;
        } else {
            self.set_prev(after, before);
        }
        self.set_prev(row, END);
        self.set_next(row, END);
        if chain.len > 0 {
            chain.len -= 1;
        }
    }

    /// Takes the item in row `row` out of `chain` and frees the row. The
    /// caller has taken the row out of its bucket first, if it was in one.
    pub(crate) fn remove(&mut self, chain: &mut Chain, row: usize) -> Option<T> {
        let rows: &mut [Row<T>] = self.rows.as_mut();
        let Some(r) = rows.get_mut(row) else {
            return None;
        };
        let item = r.item.take();
        r.bucket = END;
        if item.is_some() {
            self.unlink(chain, row);
            let free = self.free;
            self.set_next(row, free);
            self.free = row;
            if self.len > 0 {
                self.len -= 1;
            }
        }
        item
    }

    /// Moves row `row` from the chain `from` to the end of `to`.
    pub(crate) fn relink(&mut self, from: &mut Chain, to: &mut Chain, row: usize) {
        if self.get(row).is_none() {
            return;
        }
        self.unlink(from, row);
        let last = to.tail;
        self.set_prev(row, last);
        self.set_next(row, END);
        if last == END {
            to.head = row;
        } else {
            self.set_next(last, row);
        }
        to.tail = row;
        to.len += 1;
    }

    /// Moves row `row` of `chain` after all the others.
    pub(crate) fn move_to_back(&mut self, chain: &mut Chain, row: usize) {
        if self.get(row).is_none() {
            return;
        }
        if chain.tail == row {
            return;
        }
        self.unlink(chain, row);
        let last = chain.tail;
        self.set_prev(row, last);
        self.set_next(row, END);
        if last == END {
            chain.head = row;
        } else {
            self.set_next(last, row);
        }
        chain.tail = row;
        chain.len += 1;
    }
}

/// The bucket heads of a hash index over one [`Table`]'s rows: a caller's
/// slice of row numbers, a power of two of them, each `END` or the first
/// row of its bucket.
#[derive(Debug)]
pub struct Buckets<S> {
    heads: S,
    /// One less than the number of buckets, to mask a hash with.
    mask: usize,
}

impl<S: AsRef<[usize]> + AsMut<[usize]>> Buckets<S> {
    /// An index over the caller's bucket heads, every bucket empty. None
    /// when their number is not a power of two.
    pub(crate) fn new(heads: S) -> Option<Self> {
        let mut heads = heads;
        let slots: &mut [usize] = heads.as_mut();
        let n = slots.len();
        if n == 0 {
            return None;
        }
        if n & (n - 1) != 0 {
            return None;
        }
        let mut i = 0;
        while i < n {
            slots[i] = END;
            i += 1;
        }
        Some(Self { heads, mask: n - 1 })
    }

    /// The first row of the bucket of `hash`.
    #[inline]
    pub(crate) fn first(&self, hash: u64) -> usize {
        let heads: &[usize] = self.heads.as_ref();
        match heads.get(hash as usize & self.mask) {
            Some(row) => *row,
            None => END,
        }
    }

    /// Puts row `row` of `table` first in the bucket of `hash`.
    pub(crate) fn add<T, R: AsRef<[Row<T>]> + AsMut<[Row<T>]>>(
        &mut self,
        owner: &mut Table<T, R>,
        hash: u64,
        row: usize,
    ) {
        let heads: &mut [usize] = self.heads.as_mut();
        if let Some(head) = heads.get_mut(hash as usize & self.mask) {
            owner.set_bucket(row, *head);
            *head = row;
        }
    }

    /// Takes row `row` of `table` out of the bucket of `hash`.
    pub(crate) fn drop_row<T, R: AsRef<[Row<T>]> + AsMut<[Row<T>]>>(
        &mut self,
        owner: &mut Table<T, R>,
        hash: u64,
        row: usize,
    ) {
        let heads: &mut [usize] = self.heads.as_mut();
        let Some(head) = heads.get_mut(hash as usize & self.mask) else {
            return;
        };
        let after = owner.bucket_next(row);
        if *head == row {
            *head = after;
            owner.set_bucket(row, END);
            return;
        }
        let mut at = *head;
        while at != END {
            let next = owner.bucket_next(at);
            if next == row {
                owner.set_bucket(at, after);
                owner.set_bucket(row, END);
                return;
            }
            at = next;
        }
    }
}

/// The hash of `words` under `key`: a multiply-xorshift mix of each word
/// with a secret odd multiplier, so a peer that does not know `key` cannot
/// choose words that share a bucket.
pub(crate) const fn mix(key: u64, words: [u64; 4]) -> u64 {
    let k = key | 1;
    let mut h = key;
    h = (h ^ words[0]).wrapping_mul(k);
    h ^= h >> 32;
    h = (h ^ words[1]).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h ^= h >> 29;
    h = (h ^ words[2]).wrapping_mul(k);
    h ^= h >> 32;
    h = (h ^ words[3]).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h ^ (h >> 31)
}

/// A queue over the caller's slice `S` of rows, oldest first.
#[derive(Debug)]
pub struct Ring<T, S> {
    rows: S,
    head: usize,
    len: usize,
    marker: core::marker::PhantomData<T>,
}

impl<T, S: AsRef<[Option<T>]> + AsMut<[Option<T>]>> Ring<T, S> {
    /// An empty queue over the caller's rows.
    pub(crate) const fn new(rows: S) -> Self {
        Self {
            rows,
            head: 0,
            len: 0,
            marker: core::marker::PhantomData,
        }
    }

    /// How many rows the queue has.
    pub(crate) fn capacity(&self) -> usize {
        let rows: &[Option<T>] = self.rows.as_ref();
        rows.len()
    }

    /// How many items it holds.
    pub(crate) const fn len(&self) -> usize {
        self.len
    }

    /// Whether it holds nothing.
    #[inline]
    pub(crate) const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// How many more items it takes.
    #[inline]
    pub(crate) fn free(&self) -> usize {
        let capacity = self.capacity();
        if self.len < capacity {
            capacity - self.len
        } else {
            0
        }
    }

    /// The index of the `k`th item from the oldest.
    #[inline]
    fn at(&self, k: usize) -> usize {
        let capacity = self.capacity();
        let i = self.head + k;
        if i >= capacity { i - capacity } else { i }
    }

    /// Adds `item` after the newest, or hands it back when full.
    #[inline]
    pub(crate) fn push(&mut self, item: T) -> Result<(), T> {
        if self.len >= self.capacity() {
            return Err(item);
        }
        let at = self.at(self.len);
        let rows: &mut [Option<T>] = self.rows.as_mut();
        match rows.get_mut(at) {
            Some(slot) => {
                *slot = Some(item);
                self.len += 1;
                Ok(())
            }
            None => Err(item),
        }
    }

    /// Takes the oldest item out.
    #[inline]
    pub(crate) fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let at = self.head;
        let next = self.at(1);
        let rows: &mut [Option<T>] = self.rows.as_mut();
        match rows.get_mut(at) {
            Some(slot) => {
                let item = slot.take();
                self.head = next;
                self.len -= 1;
                item
            }
            None => None,
        }
    }

    /// The `k`th item from the oldest.
    pub(crate) fn get(&self, k: usize) -> Option<&T> {
        if k >= self.len {
            return None;
        }
        let at = self.at(k);
        let rows: &[Option<T>] = self.rows.as_ref();
        if at >= rows.len() {
            return None;
        }
        match &rows[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// The oldest item.
    #[inline]
    pub(crate) fn front(&self) -> Option<&T> {
        self.get(0)
    }

    /// Takes out the newest items until `len` are left: the items pushed
    /// since the queue held `len`.
    pub(crate) fn cut(&mut self, len: usize) {
        while self.len > len {
            let at = self.at(self.len - 1);
            let rows: &mut [Option<T>] = self.rows.as_mut();
            if let Some(slot) = rows.get_mut(at) {
                *slot = None;
            }
            self.len -= 1;
        }
    }
}
