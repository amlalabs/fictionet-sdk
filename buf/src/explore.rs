//! Canonical snapshots of the storage graph, including shared ownership.

use std::sync::{
    Arc,
    atomic::{AtomicU64, Ordering},
};

/// A shared identity allocator in the enclosing storage graph.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CounterKey(usize);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Counter {
    value: u64,
    owners: usize,
    weak: usize,
}

/// References to the shared counter and the asker's independent view.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BudgetKey {
    pub(crate) count: usize,
    pub(crate) view: usize,
}

/// Bytes reserved on a particular budget view.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ChargeKey {
    pub(crate) budget: BudgetKey,
    pub(crate) bytes: usize,
}

/// A pool in the enclosing storage graph.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PoolKey(pub(crate) usize);

/// A byte range on a backing in the enclosing storage graph.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ChunkKey {
    pub(crate) backing: Option<usize>,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Count {
    pub used: usize,
    pub limit: usize,
    pub wanted: usize,
    pub wakes: u64,
    pub owners: usize,
    pub waiter_capacity: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct View {
    pub refused: u64,
    pub starved: u64,
    pub need: usize,
    pub owners: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Reservation {
    Own(ChargeKey),
    Shared {
        identity: usize,
        owners: usize,
        charge: ChargeKey,
    },
}

/// The bytes of a backing as a key holds them. Keys that hold the same
/// bytes share one copy: an exploration keeps many states whose chunks
/// hold the same bodies, and each would otherwise hold its own. Two are
/// equal when their bytes are.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct Bytes(Arc<[u8]>);

impl Bytes {
    /// `bytes`, shared with every key made since that holds the same.
    pub(crate) fn of(bytes: &[u8]) -> Bytes {
        static SEEN: std::sync::OnceLock<std::sync::Mutex<std::collections::HashSet<Arc<[u8]>>>> =
            std::sync::OnceLock::new();
        let mut seen = SEEN
            .get_or_init(Default::default)
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(shared) = seen.get(bytes) {
            return Bytes(shared.clone());
        }
        let shared: Arc<[u8]> = Arc::from(bytes);
        seen.insert(shared.clone());
        Bytes(shared)
    }
}

impl std::fmt::Debug for Bytes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Backing {
    pub bytes: Bytes,
    pub capacity: usize,
    pub reservation: Option<Reservation>,
    pub pool: Option<PoolKey>,
    pub owners: usize,
    pub weak: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Pool {
    pub slot: usize,
    pub most: usize,
    pub budget: BudgetKey,
    pub free: Vec<usize>,
    pub capacity: usize,
    pub paid: ChargeKey,
    pub floor: usize,
    pub places: ChargeKey,
    pub owners: usize,
    pub weak: usize,
}

/// The whole graph read by one exploration key. Addresses never enter it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct StorageKey {
    counters: Vec<Counter>,
    pub(crate) counts: Vec<Count>,
    pub(crate) views: Vec<View>,
    pub(crate) backings: Vec<Option<Backing>>,
    pub(crate) pools: Vec<Option<Pool>>,
}

/// Assigns identities by traversal order, preserving sharing across holders.
/// Snapshots reject opaque credit leases and registered wake destinations.
#[derive(Default)]
pub struct Exploration {
    counters: Vec<usize>,
    pub(crate) counts: Vec<usize>,
    pub(crate) views: Vec<usize>,
    pub(crate) backings: Vec<usize>,
    pub(crate) pools: Vec<usize>,
    pub(crate) charges: Vec<usize>,
    pub(crate) key: StorageKey,
}

impl Exploration {
    /// Preserve shared identity as well as the next allocated number.
    pub fn counter(&mut self, counter: &Arc<AtomicU64>) -> CounterKey {
        let (identity, fresh) = Self::identity(&mut self.counters, Arc::as_ptr(counter) as usize);
        if fresh {
            self.key.counters.push(Counter {
                value: counter.load(Ordering::Acquire),
                owners: Arc::strong_count(counter),
                weak: Arc::weak_count(counter),
            });
        }
        CounterKey(identity)
    }
    pub(crate) fn identity(addresses: &mut Vec<usize>, address: usize) -> (usize, bool) {
        if let Some(index) = addresses.iter().position(|&entry| entry == address) {
            (index, false)
        } else {
            let index = addresses.len();
            addresses.push(address);
            (index, true)
        }
    }

    /// Finish after visiting every holder in deterministic field order.
    pub fn finish(self) -> StorageKey {
        assert!(self.key.backings.iter().all(Option::is_some));
        assert!(self.key.pools.iter().all(Option::is_some));
        self.key
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Budget, Chunk, Pool};

    #[test]
    fn counters_keep_shared_identity() {
        fn snapshot(shared: bool) -> (CounterKey, CounterKey, StorageKey) {
            let first = Arc::new(AtomicU64::new(3));
            let second = if shared {
                first.clone()
            } else {
                Arc::new(AtomicU64::new(3))
            };
            let mut storage = Exploration::default();
            let first = storage.counter(&first);
            let second = storage.counter(&second);
            (first, second, storage.finish())
        }
        assert_eq!(snapshot(true), snapshot(true));
        assert_eq!(snapshot(false), snapshot(false));
        assert_ne!(snapshot(true), snapshot(false));
    }

    fn chunks(chunks: &[Chunk]) -> (Vec<ChunkKey>, StorageKey) {
        let mut storage = Exploration::default();
        let keys = chunks.iter().map(|chunk| storage.chunk(chunk)).collect();
        (keys, storage.finish())
    }

    #[test]
    fn addresses_do_not_change_a_storage_key() {
        let left = [Chunk::unpaid(vec![1, 2, 3])];
        let right = [Chunk::unpaid(vec![1, 2, 3])];
        assert_eq!(chunks(&left), chunks(&right));
    }

    #[test]
    fn sharing_and_view_ranges_remain_in_the_key() {
        let shared = Chunk::unpaid(vec![1, 1]);
        let shared = [shared.slice(0..1), shared.slice(1..2)];
        let separate = [Chunk::unpaid(vec![1]), Chunk::unpaid(vec![1])];
        assert_ne!(chunks(&shared), chunks(&separate));
        let reversed = [shared[1].clone(), shared[0].clone()];
        assert_ne!(chunks(&shared), chunks(&reversed));
    }

    #[test]
    fn budget_views_keep_their_independent_refusal_state() {
        let budget = Budget::new(1);
        let view = budget.view();
        let mut before = Exploration::default();
        before.budget(&budget);
        before.budget(&view);
        assert!(view.charge(2).is_none());
        let mut after = Exploration::default();
        after.budget(&budget);
        after.budget(&view);
        assert_ne!(before.finish(), after.finish());
    }

    #[test]
    fn pools_are_snapshotted_without_recursing_through_their_backings() {
        fn snapshot() -> (PoolKey, StorageKey) {
            let budget = Budget::new(4096);
            let pool = Pool::new(&budget, 16, 2);
            let chunk = pool.take(&budget, 0).expect("the pool fits");
            drop(chunk);
            let mut storage = Exploration::default();
            let key = storage.pool(&pool);
            (key, storage.finish())
        }
        assert_eq!(snapshot(), snapshot());
    }
}
