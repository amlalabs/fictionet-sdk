extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::{
    cell::Cell,
    ops::Bound::{Excluded, Unbounded},
};
use fictionet::stdlib::codec::{Decode, Fail, Stream};

/// Accounting mutations used only by exhaustive exploration.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum DemuxControl {
    #[default]
    /// Applies every accounting rule.
    Correct,
    /// Admits a factory's held bytes even when they do not fit.
    AdmitUnchargedFactory,
    /// Settles growth without retaining its excess owner.
    ForgetExcess,
    /// Blames the last borrowed stream even when it did not grow.
    BlameUnchanged,
}

struct Entry<D: Decode> {
    stream: Option<Stream<D>>,
    error: Option<Fail<D::Error>>,
}

/// Keyed streams under a shared budget for input allocations and decoder state.
/// Stream count is bounded by `max_streams`. The total is bounded by
/// `max_bytes` through this owner's operations. Decoder growth is checked
/// after each drain. An over-budget stream is released and its key stays
/// closed until removed. Its last item or protocol error is delivered.
/// A successful item is followed by [`Fail::Refused`] on the next visit.
/// Allocator overhead and provenance have separate component limits.
pub struct Demux<K: Ord, D: Decode, F = fn(&K) -> D> {
    streams: BTreeMap<K, Entry<D>>,
    ready: BTreeSet<K>,
    cursor: Option<K>,
    total: Cell<usize>,
    // Only one stream can escape through get_mut before the next owner call.
    dirty: Cell<Option<(K, usize)>>,
    excess: Cell<Option<K>>,
    make: F,
    max_streams: usize,
    max_bytes: usize,
    #[cfg(feature = "explore")]
    control: DemuxControl,
}
/// One live or closed entry for exhaustive exploration.
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EntryKey<K, D, E> {
    pub key: K,
    pub stream: Option<super::StreamKey<D, E>>,
    pub error: Option<Fail<E>>,
}

/// Owner state, excluding the caller's factory, for exhaustive exploration.
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DemuxKey<K, D, E> {
    pub entries: Vec<EntryKey<K, D, E>>,
    pub ready: Vec<K>,
    pub cursor: Option<K>,
    pub total: usize,
    pub dirty: Option<(K, usize)>,
    pub excess: Option<K>,
    pub max_streams: usize,
    pub max_bytes: usize,
}

impl<K: Ord + Clone, D: Decode, F: FnMut(&K) -> D> Demux<K, D, F> {
    /// Selects a production accounting mutation for an exploration.
    #[cfg(feature = "explore")]
    pub fn exploration_control(&mut self, control: DemuxControl) {
        self.control = control;
    }
    /// Captures scheduling and accounting without settling an escaped stream.
    /// The caller must also key any state retained by its factory.
    #[doc(hidden)]
    pub fn exploration_key(&self) -> DemuxKey<K, D, D::Error>
    where
        K: Copy,
        D: Clone,
        D::Error: Clone,
    {
        DemuxKey {
            entries: self
                .streams
                .iter()
                .map(|(key, entry)| EntryKey {
                    key: *key,
                    stream: entry.stream.as_ref().map(Stream::exploration_key),
                    error: entry.error.clone(),
                })
                .collect(),
            ready: self.ready.iter().copied().collect(),
            cursor: self.cursor,
            total: self.total.get(),
            dirty: self.dirty.get(),
            excess: self.excess.get(),
            max_streams: self.max_streams,
            max_bytes: self.max_bytes,
        }
    }

    /// Sets the stream count and shared byte limits. The factory is called
    /// only when an absent key has a free stream slot. The factory's type
    /// determines whether this owner can move between threads.
    pub fn new(max_streams: usize, max_bytes: usize, make: F) -> Self {
        Self {
            streams: BTreeMap::new(),
            ready: BTreeSet::new(),
            cursor: None,
            total: Cell::new(0),
            dirty: Cell::new(None),
            excess: Cell::new(None),
            make,
            max_streams,
            max_bytes,
            #[cfg(feature = "explore")]
            control: DemuxControl::Correct,
        }
    }
    fn bytes(stream: &Stream<D>) -> usize {
        stream.allocated().saturating_add(stream.held())
    }
    /// Opens a stream on first use and accepts what fits under both limits.
    /// Zero with nonempty input means the caller must drain, remove, or refuse.
    /// Initial decoder state also counts against the shared budget.
    /// After EOF or completion, takes and drops all new bytes like [`Stream::push`].
    #[must_use = "bytes past the returned count were not taken"]
    pub fn push(&mut self, key: &K, bytes: &[u8]) -> usize {
        self.push_with_budget(key, bytes, usize::MAX)
    }
    /// Accepts input while adding at most `growth` bytes to the shared charge.
    /// Reuses allocated capacity before reserving more storage.
    #[must_use = "bytes past the returned count were not taken"]
    pub fn push_with_budget(&mut self, key: &K, bytes: &[u8], growth: usize) -> usize {
        let mut total = self.total();
        let limit = self.max_bytes.min(total.saturating_add(growth));
        if !self.streams.contains_key(key) {
            if self.streams.len() >= self.max_streams {
                return 0;
            }
            let dec = (self.make)(key);
            let held = dec.held();
            let admit = held <= limit.saturating_sub(total);
            #[cfg(feature = "explore")]
            let admit = admit || self.control == DemuxControl::AdmitUnchargedFactory;
            if !admit {
                return 0;
            }
            total = total.saturating_add(held);
            self.total.set(total);
            self.streams.insert(
                key.clone(),
                Entry {
                    stream: Some(Stream::new(dec)),
                    error: None,
                },
            );
            self.ready.insert(key.clone());
        }
        let room = limit.saturating_sub(total);
        let Some(stream) = self
            .streams
            .get_mut(key)
            .and_then(|entry| entry.stream.as_mut())
        else {
            // Budget failures retain a closed key, like other terminal streams.
            return bytes.len();
        };
        let before = Self::bytes(stream);
        let n = stream.push_with_budget(bytes, room);
        self.total.set(
            total
                .saturating_sub(before)
                .saturating_add(Self::bytes(stream)),
        );
        if n != 0 && !stream.is_done() {
            self.ready.insert(key.clone());
        }
        n
    }
    /// Marks an existing stream's EOF. An absent key is unchanged.
    pub fn end(&mut self, key: &K) {
        self.total();
        if let Some(stream) = self
            .streams
            .get_mut(key)
            .and_then(|entry| entry.stream.as_mut())
        {
            stream.end();
            if !stream.is_done() {
                self.ready.insert(key.clone());
            }
        }
    }
    /// Removes an entry. Returns its stream if the budget has not released it.
    /// Removing a closed key allows the next push to open it again.
    pub fn remove(&mut self, key: &K) -> Option<Stream<D>> {
        let total = self.total();
        self.ready.remove(key);
        if self.excess.get_mut().as_ref() == Some(key) {
            *self.excess.get_mut() = None;
        }
        let entry = self.streams.remove(key)?;
        if let Some(stream) = &entry.stream {
            self.total.set(total.saturating_sub(Self::bytes(stream)));
        }
        entry.stream
    }
    /// Access to a stream for mode changes. The next owner operation accounts
    /// for its changed bytes and schedules it for decoding. Direct changes
    /// must preserve the shared budget. An excess is charged to this key.
    pub fn get_mut(&mut self, key: &K) -> Option<&mut Stream<D>> {
        self.total();
        let stream = self.streams.get_mut(key)?.stream.as_mut()?;
        *self.dirty.get_mut() = Some((key.clone(), Self::bytes(stream)));
        self.ready.insert(key.clone());
        Some(stream)
    }
    /// The cached sum of input allocations and decoder-held state.
    /// After `get_mut`, only that stream's delta is checked. Saturates on overflow.
    pub fn total(&self) -> usize {
        if let Some((key, before)) = self.dirty.take()
            && let Some(stream) = self
                .streams
                .get(&key)
                .and_then(|entry| entry.stream.as_ref())
        {
            let after = Self::bytes(stream);
            let total = self
                .total
                .get()
                .saturating_sub(before)
                .saturating_add(after);
            self.total.set(total);
            // The excess is this stream's only if it grew. A stream that
            // changed nothing, or shrank, leaves the blame where it was.
            let blame = after > before;
            #[cfg(feature = "explore")]
            let blame = (blame || self.control == DemuxControl::BlameUnchanged)
                && self.control != DemuxControl::ForgetExcess;
            if total > self.max_bytes && blame {
                self.excess.set(Some(key));
            }
        }
        self.total.get()
    }
    /// The sum of unread input and decoder-held bytes across all streams.
    /// Retained input capacity is counted by [`Self::total`] instead.
    /// Visits every stream and saturates on overflow.
    pub fn buffered(&self) -> usize {
        self.streams
            .values()
            .filter_map(|entry| entry.stream.as_ref())
            .fold(0usize, |total, stream| {
                total
                    .saturating_add(stream.buffered())
                    .saturating_add(stream.held())
            })
    }
    /// Releases spare input capacity across all streams and updates the charge.
    /// Preserves unread bytes, decoder state, and scheduling.
    pub fn shrink(&mut self) {
        self.total();
        let mut total = 0usize;
        for stream in self
            .streams
            .values_mut()
            .filter_map(|entry| entry.stream.as_mut())
        {
            stream.shrink();
            total = total.saturating_add(Self::bytes(stream));
        }
        self.total.set(total);
    }
    /// The number of entries, including closed keys.
    pub fn len(&self) -> usize {
        self.streams.len()
    }
    /// Whether there are no stream entries.
    pub fn is_empty(&self) -> bool {
        self.streams.is_empty()
    }
    fn next_key(&mut self) -> Option<K> {
        if let Some(key) = self.excess.get_mut().take()
            && self.total.get() > self.max_bytes
        {
            return Some(key);
        }
        self.cursor
            .as_ref()
            .and_then(|key| self.ready.range((Excluded(key), Unbounded)).next().cloned())
            .or_else(|| self.ready.first().cloned())
    }
}
impl<K: Ord + Clone, D: Decode, F: FnMut(&K) -> D> Demux<K, D, F>
where
    D::Error: Clone,
{
    /// Takes an item from a ready stream. Keys rotate in sorted order.
    /// A stream leaves the ready set when it needs input or completes.
    /// Push, EOF, and mutable access make a stream ready again.
    #[allow(clippy::should_implement_trait, clippy::type_complexity)]
    pub fn next(&mut self) -> Option<(K, Result<D::Item, Fail<D::Error>>)> {
        self.total();
        while let Some(key) = self.next_key() {
            self.cursor = Some(key.clone());
            let entry = self.streams.get_mut(&key)?;
            let Some(stream) = entry.stream.as_mut() else {
                self.ready.remove(&key);
                if let Some(error) = entry.error.take() {
                    return Some((key, Err(error)));
                }
                continue;
            };
            let before = Self::bytes(stream);
            let over_budget = self.total.get() > self.max_bytes;
            let item = if over_budget { None } else { stream.next() };
            let after = Self::bytes(stream);
            let total = self
                .total
                .get()
                .saturating_sub(before)
                .saturating_add(after);
            self.total.set(total);
            if total > self.max_bytes {
                let failure = Fail::Refused {
                    unread: stream.buffered(),
                    limit: self.max_bytes,
                };
                self.total.set(total.saturating_sub(after));
                entry.stream = None;
                return Some((
                    key.clone(),
                    match item {
                        Some(Ok(item)) => {
                            entry.error = Some(failure);
                            Ok(item)
                        }
                        Some(Err(error)) => {
                            self.ready.remove(&key);
                            Err(error)
                        }
                        None => {
                            self.ready.remove(&key);
                            Err(failure)
                        }
                    },
                ));
            }
            if item.is_none() || stream.is_done() {
                self.ready.remove(&key);
            }
            if let Some(item) = item {
                return Some((key, item));
            }
        }
        None
    }
}
