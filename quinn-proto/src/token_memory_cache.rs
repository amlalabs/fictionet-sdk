//! Storing tokens sent from servers in NEW_TOKEN frames and using them in subsequent connections

use std::{
    collections::{hash_map, HashMap, VecDeque},
    sync::{Arc, Mutex},
};

use bytes::Bytes;
use lru_slab::LruSlab;
use tracing::trace;

use crate::token::TokenStore;

/// `TokenStore` implementation that stores up to `N` tokens per server name for up to a
/// limited number of server names, in-memory
///
/// Tokens retain their wire version. The per-server limit covers all versions together.
#[derive(Debug)]
pub struct TokenMemoryCache(Mutex<State>);

impl TokenMemoryCache {
    /// Read the cache's slots, queues, order, capacity and free slot order.
    #[cfg(feature = "explore")]
    pub fn explore_snapshot(&self) -> TokenCacheSnapshot {
        let state = self.0.lock().unwrap();
        let mut lookup: Vec<_> = state
            .lookup
            .iter()
            .map(|(name, slot)| (name.to_string(), *slot))
            .collect();
        lookup.sort();
        let entries = state
            .lru
            .iter()
            .map(|(slot, entry)| TokenCacheEntrySnapshot {
                slot,
                server: entry.server_name.to_string(),
                tokens: entry
                    .tokens
                    .iter()
                    .map(|(version, token)| (*version, token.to_vec()))
                    .collect(),
                capacity: entry.tokens.capacity(),
                first_slice: entry.tokens.as_slices().0.len(),
            })
            .collect();
        let mut copy = state.lru.clone();
        let mut free = Vec::new();
        while copy.len() < copy.capacity() {
            free.push(copy.insert(CacheEntry {
                server_name: Arc::from(""),
                tokens: VecDeque::new(),
            }));
        }
        TokenCacheSnapshot {
            max_server_names: state.max_server_names,
            max_tokens_per_server: state.max_tokens_per_server,
            lookup,
            lookup_capacity: state.lookup.capacity(),
            entries,
            capacity: state.lru.capacity(),
            free,
        }
    }

    /// Construct empty
    pub fn new(max_server_names: u32, max_tokens_per_server: usize) -> Self {
        Self(Mutex::new(State::new(
            max_server_names,
            max_tokens_per_server,
        )))
    }
}

impl TokenStore for TokenMemoryCache {
    fn insert(&self, server_name: &str, version: u32, token: Bytes) {
        trace!(%server_name, "storing token");
        self.0.lock().unwrap().store(server_name, version, token)
    }

    fn take(&self, server_name: &str, version: u32) -> Option<Bytes> {
        let token = self.0.lock().unwrap().take(server_name, version);
        trace!(%server_name, found=%token.is_some(), "taking token");
        token
    }
}

/// Defaults to a maximum of 256 servers and 2 tokens per server
impl Default for TokenMemoryCache {
    fn default() -> Self {
        Self::new(256, 2)
    }
}

/// Lockable inner state of `TokenMemoryCache`
#[derive(Debug)]
struct State {
    max_server_names: u32,
    max_tokens_per_server: usize,
    // map from server name to index in lru
    lookup: HashMap<Arc<str>, u32>,
    lru: LruSlab<CacheEntry>,
}

impl State {
    fn new(max_server_names: u32, max_tokens_per_server: usize) -> Self {
        Self {
            max_server_names,
            max_tokens_per_server,
            lookup: HashMap::new(),
            lru: LruSlab::default(),
        }
    }

    fn store(&mut self, server_name: &str, version: u32, token: Bytes) {
        if self.max_server_names == 0 {
            // the rest of this method assumes that we can always insert a new entry so long as
            // we're willing to evict a pre-existing entry. thus, an entry limit of 0 is an edge
            // case we must short-circuit on now.
            return;
        }
        if self.max_tokens_per_server == 0 {
            // similarly to above, the rest of this method assumes that we can always push a new
            // token to a queue so long as we're willing to evict a pre-existing token, so we
            // short-circuit on the edge case of a token limit of 0.
            return;
        }

        let server_name = Arc::<str>::from(server_name);
        match self.lookup.entry(server_name.clone()) {
            hash_map::Entry::Occupied(hmap_entry) => {
                // key already exists, push the new token to its token queue
                let tokens = &mut self.lru.get_mut(*hmap_entry.get()).tokens;
                if tokens.len() >= self.max_tokens_per_server {
                    debug_assert!(tokens.len() == self.max_tokens_per_server);
                    tokens.pop_front().unwrap();
                }
                tokens.push_back((version, token));
            }
            hash_map::Entry::Vacant(hmap_entry) => {
                // key does not yet exist, create a new one, evicting the oldest if necessary
                let removed_key = if self.lru.len() >= self.max_server_names {
                    // unwrap safety: max_server_names is > 0, so there's at least one entry, so
                    //                lru() is some
                    Some(self.lru.remove(self.lru.lru().unwrap()).server_name)
                } else {
                    None
                };

                hmap_entry.insert(
                    self.lru
                        .insert(CacheEntry::new(server_name, version, token)),
                );

                // for borrowing reasons, we must defer removing the evicted hmap entry to here
                if let Some(removed_slot) = removed_key {
                    let removed = self.lookup.remove(&removed_slot);
                    debug_assert!(removed.is_some());
                }
            }
        };
    }

    fn take(&mut self, server_name: &str, version: u32) -> Option<Bytes> {
        let slab_key = *self.lookup.get(server_name)?;

        // pop from entry's token queue
        let entry = self.lru.get_mut(slab_key);
        let token = entry.take(version)?;

        if entry.tokens.is_empty() {
            // token stack emptied, remove entry
            self.lru.remove(slab_key);
            self.lookup.remove(server_name);
        }

        Some(token)
    }
}

/// Cache entry within `TokenMemoryCache`'s LRU slab
#[derive(Debug)]
#[cfg_attr(feature = "explore", derive(Clone))]
struct CacheEntry {
    server_name: Arc<str>,
    // invariant: tokens is never empty
    tokens: VecDeque<(u32, Bytes)>,
}

/// The complete logical cache state, including allocation and reuse order.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TokenCacheSnapshot {
    max_server_names: u32,
    max_tokens_per_server: usize,
    lookup: Vec<(String, u32)>,
    lookup_capacity: usize,
    /// Occupied slots in most to least recently used order.
    pub entries: Vec<TokenCacheEntrySnapshot>,
    capacity: u32,
    free: Vec<u32>,
}

/// A cache slot with its ordered token queue.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TokenCacheEntrySnapshot {
    slot: u32,
    server: String,
    /// Each token's authenticated wire version and bytes.
    pub tokens: Vec<(u32, Vec<u8>)>,
    capacity: usize,
    first_slice: usize,
}

impl CacheEntry {
    fn take(&mut self, version: u32) -> Option<Bytes> {
        let position = self
            .tokens
            .iter()
            .position(|(stored, _)| *stored == version)?;
        self.tokens.remove(position).map(|(_, token)| token)
    }

    /// Construct with a single token
    fn new(server_name: Arc<str>, version: u32, token: Bytes) -> Self {
        let mut tokens = VecDeque::new();
        tokens.push_back((version, token));
        Self {
            server_name,
            tokens,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;

    use super::*;
    use rand::prelude::*;
    use rand_pcg::Pcg32;

    fn new_rng() -> impl Rng {
        Pcg32::new(0xdeadbeefdeadbeef, 0xdeadbeefdeadbeef)
    }

    #[test]
    fn versions_share_the_limit_but_not_their_tokens() {
        let cache = TokenMemoryCache::new(1, 2);
        cache.insert("host", 1, Bytes::from_static(b"old"));
        cache.insert("host", 0x6b33_43cf, Bytes::from_static(b"other"));
        cache.insert("host", 1, Bytes::from_static(b"new"));
        assert!(cache.take("host", 0xff00_0021).is_none());
        assert!(cache.take("elsewhere", 1).is_none());
        assert_eq!(cache.take("host", 1).unwrap(), b"new"[..]);
        assert!(cache.take("host", 1).is_none());
        assert_eq!(cache.take("host", 0x6b33_43cf).unwrap(), b"other"[..]);
        assert!(cache.take("host", 0x6b33_43cf).is_none());
        assert!(cache.0.lock().unwrap().lookup.is_empty());
        assert!(cache.0.lock().unwrap().lru.is_empty());
    }

    #[test]
    fn cache_test() {
        let mut rng = new_rng();
        const N: usize = 2;

        for _ in 0..10 {
            let mut cache_1: Vec<(u32, VecDeque<Bytes>)> = Vec::new(); // keep it sorted oldest to newest
            let cache_2 = TokenMemoryCache::new(20, 2);

            for i in 0..200 {
                let server_name = rng.random::<u32>() % 10;
                if rng.random_bool(0.666) {
                    // store
                    let token = Bytes::from(vec![i]);
                    println!("STORE {server_name} {token:?}");
                    if let Some((j, _)) = cache_1
                        .iter()
                        .enumerate()
                        .find(|&(_, &(server_name_2, _))| server_name_2 == server_name)
                    {
                        let (_, mut queue) = cache_1.remove(j);
                        queue.push_back(token.clone());
                        if queue.len() > N {
                            queue.pop_front();
                        }
                        cache_1.push((server_name, queue));
                    } else {
                        let mut queue = VecDeque::new();
                        queue.push_back(token.clone());
                        cache_1.push((server_name, queue));
                        if cache_1.len() > 20 {
                            cache_1.remove(0);
                        }
                    }
                    cache_2.insert(&server_name.to_string(), 1, token);
                } else {
                    // take
                    println!("TAKE {server_name}");
                    let expecting = cache_1
                        .iter()
                        .enumerate()
                        .find(|&(_, &(server_name_2, _))| server_name_2 == server_name)
                        .map(|(j, _)| j)
                        .map(|j| {
                            let (_, mut queue) = cache_1.remove(j);
                            let token = queue.pop_front().unwrap();
                            if !queue.is_empty() {
                                cache_1.push((server_name, queue));
                            }
                            token
                        });
                    println!("EXPECTING {expecting:?}");
                    assert_eq!(cache_2.take(&server_name.to_string(), 1), expecting);
                }
            }
        }
    }

    #[test]
    fn zero_max_server_names() {
        // test that this edge case doesn't panic
        let cache = TokenMemoryCache::new(0, 2);
        for i in 0..10 {
            cache.insert(&i.to_string(), 1, Bytes::from(vec![i]));
            for j in 0..10 {
                assert!(cache.take(&j.to_string(), 1).is_none());
            }
        }
    }

    #[test]
    fn zero_queue_length() {
        // test that this edge case doesn't panic
        let cache = TokenMemoryCache::new(256, 0);
        for i in 0..10 {
            cache.insert(&i.to_string(), 1, Bytes::from(vec![i]));
            for j in 0..10 {
                assert!(cache.take(&j.to_string(), 1).is_none());
            }
        }
    }
}

#[cfg(kani)]
#[path = "../../verification/quic/kani/token_cache.rs"]
mod proofs;
