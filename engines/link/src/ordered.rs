//! Ordered storage for the lists in the link specification.

/// An ordered, bounded list. Removing a row preserves the remaining order.
#[derive(Debug)]
pub struct Rows<T, const N: usize> {
    rows: [Option<T>; N],
    len: usize,
}

/// Written out: the derived `Clone` clones each `Option` with the standard
/// library's `Option::clone`, which Aeneas translates to an axiom.
impl<T: Clone, const N: usize> Clone for Rows<T, N> {
    fn clone(&self) -> Self {
        let mut copy = Self::new();
        let mut at = 0;
        while at < self.len && at < N {
            if let Some(item) = &self.rows[at] {
                copy.rows[at] = Some(item.clone());
            }
            at += 1;
        }
        copy.len = self.len;
        copy
    }
}

impl<T, const N: usize> Rows<T, N> {
    /// An empty list, with all its storage present.
    pub fn new() -> Self {
        Self {
            rows: core::array::from_fn(|_| None),
            len: 0,
        }
    }

    /// Number of live rows.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether the list is empty.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The row at an index, starting with the oldest.
    pub fn get(&self, at: usize) -> Option<&T> {
        if at >= self.len {
            return None;
        }
        match &self.rows[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Mutable access without changing the order.
    pub fn get_mut(&mut self, at: usize) -> Option<&mut T> {
        if at >= self.len {
            return None;
        }
        match &mut self.rows[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Append, returning the supplied item if storage is exhausted.
    pub fn push(&mut self, item: T) -> Result<(), T> {
        if self.len >= N {
            return Err(item);
        }
        self.rows[self.len] = Some(item);
        self.len += 1;
        Ok(())
    }

    /// Replace an existing row in place.
    pub fn set(&mut self, at: usize, item: T) -> bool {
        if at >= self.len {
            return false;
        }
        self.rows[at] = Some(item);
        true
    }

    /// Remove an indexed row, preserving order.
    pub fn remove(&mut self, at: usize) -> Option<T> {
        if at >= self.len {
            return None;
        }
        if self.len > N {
            return None;
        }
        let item = self.rows[at].take();
        let mut i = at;
        while i + 1 < self.len {
            let next = self.rows[i + 1].take();
            self.rows[i] = next;
            i += 1;
        }
        self.len -= 1;
        item
    }

    /// Move an existing row to the end, preserving other rows' order.
    pub fn move_to_end(&mut self, at: usize) -> bool {
        let item = self.remove(at);
        match item {
            Some(item) => self.push(item).is_ok(),
            None => false,
        }
    }

    /// Remove all rows.
    pub fn clear(&mut self) {
        while self.len > 0 {
            self.len -= 1;
            let _ = self.rows[self.len].take();
        }
    }

    /// Prepend, as used by the reversed RA output batch.
    pub fn prepend(&mut self, item: T) -> Result<(), T> {
        if self.len >= N {
            return Err(item);
        }
        let mut i = self.len;
        while i > 0 {
            self.rows[i] = self.rows[i - 1].take();
            i -= 1;
        }
        self.rows[0] = Some(item);
        self.len += 1;
        Ok(())
    }

    /// Reverse the live rows.
    pub fn reverse(&mut self) {
        let mut i = 0;
        while i < self.len / 2 {
            self.rows.swap(i, self.len - i - 1);
            i += 1;
        }
    }
}

impl<T, const N: usize> Default for Rows<T, N> {
    fn default() -> Self {
        Self::new()
    }
}
