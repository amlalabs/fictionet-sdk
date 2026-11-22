//! The index: from a socket pair, or from what a LISTEN record listens on,
//! to the record; and from a path (the two addresses) to the connections
//! on it.
//!
//! The buckets are the caller's slice, a power of two long; its length is
//! not in any type. Each bucket starts two chains threaded through the
//! records (`Row::chain` and `Row::path`), so finding a record costs one
//! keyed hash and a walk of one chain, however many records there are.

use fictionet_core::Address;
use fictionet_core::pool::Pool;

use super::rows::{Key, Links, Listening, Row};
use crate::SocketPair;

/// One `SipHash` round on the four state words.
const fn round(v: &mut [u64; 4]) {
    v[0] = v[0].wrapping_add(v[1]);
    v[1] = v[1].rotate_left(13);
    v[1] ^= v[0];
    v[0] = v[0].rotate_left(32);
    v[2] = v[2].wrapping_add(v[3]);
    v[3] = v[3].rotate_left(16);
    v[3] ^= v[2];
    v[0] = v[0].wrapping_add(v[3]);
    v[3] = v[3].rotate_left(21);
    v[3] ^= v[0];
    v[2] = v[2].wrapping_add(v[1]);
    v[1] = v[1].rotate_left(17);
    v[1] ^= v[2];
    v[2] = v[2].rotate_left(32);
}

/// An address as two words, high first, and whether it is IPv6.
const fn words(address: &Address) -> (u64, u64, u64) {
    match address {
        Address::V4(a) => (0, u32::from_be_bytes(*a) as u64, 0),
        Address::V6(a) => {
            let a = u128::from_be_bytes(*a);
            ((a >> 64) as u64, a as u64, 1)
        }
    }
}

/// `SipHash-1-3` of five words under (`k0`, `k1`). A peer cannot choose
/// keys that collide without the secret (RFC 6528 section 3 keeps its
/// `F()` secret for the same reason).
#[must_use]
pub fn sip(k0: u64, k1: u64, message: &[u64; 5]) -> u64 {
    let mut v = [
        k0 ^ 0x736f_6d65_7073_6575,
        k1 ^ 0x646f_7261_6e64_6f6d,
        k0 ^ 0x6c79_6765_6e65_7261,
        k1 ^ 0x7465_6462_7974_6573,
    ];
    let mut word = 0;
    while word < 5 {
        v[3] ^= message[word];
        round(&mut v);
        v[0] ^= message[word];
        word += 1;
    }
    let last: u64 = 40 << 56;
    v[3] ^= last;
    round(&mut v);
    v[0] ^= last;
    v[2] ^= 0xff;
    round(&mut v);
    round(&mut v);
    round(&mut v);
    v[0] ^ v[1] ^ v[2] ^ v[3]
}

/// The words of a socket pair: the ports and families, then each address.
fn pair_words(pair: &SocketPair) -> [u64; 5] {
    let (lh, ll, lf) = words(&pair.local.address);
    let (rh, rl, rf) = words(&pair.remote.address);
    let first =
        u64::from(pair.local.port) | u64::from(pair.remote.port) << 16 | lf << 32 | rf << 33;
    [first, lh, ll, rh, rl]
}

/// The words of a LISTEN record's endpoint, tagged apart from any pair's.
fn listening_words(listening: &Listening) -> [u64; 5] {
    let (lh, ll, lf, local) = match &listening.address {
        Some(a) => {
            let (h, l, f) = words(a);
            (h, l, f, 1)
        }
        None => (0, 0, 0, 0),
    };
    let (rh, rl, rf, rp, remote) = match &listening.remote {
        Some(s) => {
            let (h, l, f) = words(&s.address);
            (h, l, f, u64::from(s.port), 1)
        }
        None => (0, 0, 0, 0, 0),
    };
    let first = u64::from(listening.port)
        | rp << 16
        | lf << 32
        | rf << 33
        | local << 34
        | remote << 35
        | 1 << 36;
    [first, lh, ll, rh, rl]
}

/// The words of a path: its two addresses.
fn path_words(local: &Address, remote: &Address) -> [u64; 5] {
    let (lh, ll, lf) = words(local);
    let (rh, rl, rf) = words(remote);
    [lf | rf << 1 | 1 << 2, lh, ll, rh, rl]
}

/// The heads of one bucket's two chains.
#[derive(Debug)]
pub struct Bucket<H> {
    /// Records found by their key.
    keys: Option<H>,
    /// Connections found by their path.
    paths: Option<H>,
}

impl<H: Copy> Clone for Bucket<H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Copy> Copy for Bucket<H> {}

impl<H> Bucket<H> {
    /// An empty bucket.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            keys: None,
            paths: None,
        }
    }
}

/// Which of a bucket's two chains.
#[derive(Clone, Copy)]
enum Chain {
    Keys,
    Paths,
}

/// The index over the caller's buckets `X`, under a secret key.
#[derive(Debug)]
pub struct Index<H, X> {
    k0: u64,
    k1: u64,
    buckets: X,
    marker: core::marker::PhantomData<H>,
}

/// Whether a record's key is `pair`.
const fn is_pair(key: &Key, pair: &SocketPair) -> bool {
    match key {
        Key::Pair(p) => p.same(pair),
        Key::Listen(_) => false,
    }
}

/// Whether a record's key is `listening`.
const fn is_listening(key: &Key, listening: &Listening) -> bool {
    match key {
        Key::Listen(l) => l.same(listening),
        Key::Pair(_) => false,
    }
}

/// Whether a record's key is a pair on the path from `local` to `remote`.
const fn is_on(key: &Key, local: &Address, remote: &Address) -> bool {
    match key {
        Key::Pair(p) => p.local.address.same(local) & p.remote.address.same(remote),
        Key::Listen(_) => false,
    }
}

impl<H: Copy, X: AsRef<[Bucket<H>]> + AsMut<[Bucket<H>]>> Index<H, X> {
    /// An index over `buckets`, every one empty, or `None` when their
    /// number is not a power of two.
    pub fn new(buckets: X, k0: u64, k1: u64) -> Option<Self> {
        let count = buckets.as_ref().len();
        if !count.is_power_of_two() {
            return None;
        }
        Some(Self {
            k0,
            k1,
            buckets,
            marker: core::marker::PhantomData,
        })
    }

    /// Empties every bucket.
    pub fn clear(&mut self) {
        let buckets: &mut [Bucket<H>] = self.buckets.as_mut();
        let mut at = 0;
        while at < buckets.len() {
            buckets[at] = Bucket::empty();
            at += 1;
        }
    }

    /// The bucket of a hash.
    fn bucket(&self, hash: u64) -> usize {
        let buckets: &[Bucket<H>] = self.buckets.as_ref();
        (hash as usize) & (buckets.len() - 1)
    }

    /// The bucket a key's chain is in.
    fn key_bucket(&self, key: &Key) -> usize {
        let message = match key {
            Key::Pair(pair) => pair_words(pair),
            Key::Listen(listening) => listening_words(listening),
        };
        self.bucket(sip(self.k0, self.k1, &message))
    }

    /// The bucket a path's chain is in.
    fn path_bucket(&self, local: &Address, remote: &Address) -> usize {
        self.bucket(sip(self.k0, self.k1, &path_words(local, remote)))
    }

    /// The head of a chain.
    fn head(&self, bucket: usize, chain: Chain) -> Option<H> {
        let buckets: &[Bucket<H>] = self.buckets.as_ref();
        match buckets.get(bucket) {
            Some(b) => match chain {
                Chain::Keys => b.keys,
                Chain::Paths => b.paths,
            },
            None => None,
        }
    }

    /// Sets the head of a chain.
    fn set_head(&mut self, bucket: usize, chain: Chain, head: Option<H>) {
        let buckets: &mut [Bucket<H>] = self.buckets.as_mut();
        if let Some(b) = buckets.get_mut(bucket) {
            match chain {
                Chain::Keys => b.keys = head,
                Chain::Paths => b.paths = head,
            }
        }
    }

    /// The connection on `pair`.
    pub fn find_pair<C, P: Pool<Row<C, H>, Handle = H>>(
        &self,
        rows: &P,
        pair: &SocketPair,
    ) -> Option<H> {
        let mut at = self.head(self.key_bucket(&Key::Pair(*pair)), Chain::Keys);
        loop {
            let Some(id) = at else {
                return None;
            };
            match rows.get(&id) {
                Some(row) => {
                    if is_pair(&row.key, pair) {
                        return Some(id);
                    }
                    at = row.chain.next;
                }
                None => return None,
            }
        }
    }

    /// A record in LISTEN on exactly `listening`, the newest first.
    pub fn find_listening<C, P: Pool<Row<C, H>, Handle = H>>(
        &self,
        rows: &P,
        listening: &Listening,
    ) -> Option<H> {
        let mut at = self.head(self.key_bucket(&Key::Listen(*listening)), Chain::Keys);
        loop {
            let Some(id) = at else {
                return None;
            };
            match rows.get(&id) {
                Some(row) => {
                    if is_listening(&row.key, listening) {
                        return Some(id);
                    }
                    at = row.chain.next;
                }
                None => return None,
            }
        }
    }

    /// The head of the chain of the path from `local` to `remote`.
    pub fn path_head(&self, local: &Address, remote: &Address) -> Option<H> {
        self.head(self.path_bucket(local, remote), Chain::Paths)
    }

    /// The first connection on the path from `local` to `remote` in its
    /// path chain, from `from` on.
    pub fn on_path_from<C, P: Pool<Row<C, H>, Handle = H>>(
        rows: &P,
        local: &Address,
        remote: &Address,
        from: Option<H>,
    ) -> Option<H> {
        let mut at = from;
        loop {
            let Some(id) = at else {
                return None;
            };
            match rows.get(&id) {
                Some(row) => {
                    if is_on(&row.key, local, remote) {
                        return Some(id);
                    }
                    at = row.path.next;
                }
                None => return None,
            }
        }
    }

    /// The record after `id` in its path chain.
    pub fn path_after<C, P: Pool<Row<C, H>, Handle = H>>(rows: &P, id: &H) -> Option<H> {
        match rows.get(id) {
            Some(row) => row.path.next,
            None => None,
        }
    }

    /// Puts `id` at the head of the chain of its key, and of its path when
    /// its key is a pair.
    pub fn link<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, id: H) {
        let key = match rows.get(&id) {
            Some(row) => {
                if row.indexed {
                    return;
                }
                row.key
            }
            None => return,
        };
        let bucket = self.key_bucket(&key);
        let head = self.head(bucket, Chain::Keys);
        if let Some(row) = rows.get_mut(&id) {
            row.indexed = true;
            row.chain = Links {
                prev: None,
                next: head,
            };
        }
        if let Some(first) = head {
            if let Some(row) = rows.get_mut(&first) {
                row.chain.prev = Some(id);
            }
        }
        self.set_head(bucket, Chain::Keys, Some(id));
        if let Key::Pair(pair) = key {
            self.link_path(rows, id, &pair);
        }
    }

    /// Puts connection `id` at the head of its path's chain.
    fn link_path<C, P: Pool<Row<C, H>, Handle = H>>(
        &mut self,
        rows: &mut P,
        id: H,
        pair: &SocketPair,
    ) {
        let bucket = self.path_bucket(&pair.local.address, &pair.remote.address);
        let head = self.head(bucket, Chain::Paths);
        if let Some(row) = rows.get_mut(&id) {
            row.on_path = true;
            row.path = Links {
                prev: None,
                next: head,
            };
        }
        if let Some(first) = head {
            if let Some(row) = rows.get_mut(&first) {
                row.path.prev = Some(id);
            }
        }
        self.set_head(bucket, Chain::Paths, Some(id));
    }

    /// Takes `id` out of the chain of its key and out of its path's.
    pub fn unlink<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, id: H) {
        let (key, links, path, on_path) = match rows.get_mut(&id) {
            Some(row) => {
                if !row.indexed {
                    return;
                }
                let found = (row.key, row.chain, row.path, row.on_path);
                row.indexed = false;
                row.chain = Links::unlinked();
                row.on_path = false;
                row.path = Links::unlinked();
                found
            }
            None => return,
        };
        match links.prev {
            Some(before) => {
                if let Some(row) = rows.get_mut(&before) {
                    row.chain.next = links.next;
                }
            }
            None => {
                let bucket = self.key_bucket(&key);
                self.set_head(bucket, Chain::Keys, links.next);
            }
        }
        if let Some(after) = links.next {
            if let Some(row) = rows.get_mut(&after) {
                row.chain.prev = links.prev;
            }
        }
        if let (true, Key::Pair(pair)) = (on_path, key) {
            self.unlink_path(rows, &pair, path);
        }
    }

    /// Takes a connection with path links `links` out of its path's chain.
    fn unlink_path<C, P: Pool<Row<C, H>, Handle = H>>(
        &mut self,
        rows: &mut P,
        pair: &SocketPair,
        links: Links<H>,
    ) {
        match links.prev {
            Some(before) => {
                if let Some(row) = rows.get_mut(&before) {
                    row.path.next = links.next;
                }
            }
            None => {
                let bucket = self.path_bucket(&pair.local.address, &pair.remote.address);
                self.set_head(bucket, Chain::Paths, links.next);
            }
        }
        if let Some(after) = links.next {
            if let Some(row) = rows.get_mut(&after) {
                row.path.prev = links.prev;
            }
        }
    }
}
