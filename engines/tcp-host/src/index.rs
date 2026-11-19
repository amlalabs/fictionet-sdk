//! The connection index: from a socket pair to the row that holds its
//! connection.
//!
//! The host is generic over [`PairIndex`]; its proofs hold for any index
//! that keeps the finite map its spec states. Two are here: [`Scan`],
//! core's table searched row by row, and [`Hashed`], open addressing under
//! a secret key, close to constant time per segment.

use fictionet_core::net::Address;
use fictionet_core::{Matches, Table};

use crate::SocketPair;

/// A finite map from socket pairs to rows. The host inserts a pair only
/// when the index does not hold it, and removes only pairs it holds.
pub trait PairIndex: Sized {
    /// An empty index for `rows` rows, keyed by `k0` and `k1` when it
    /// hashes, or `None` when it cannot hold that many.
    fn empty(rows: usize, k0: u64, k1: u64) -> Option<Self>;
    /// The row of `pair`.
    fn find(&self, pair: &SocketPair) -> Option<usize>;
    /// Maps `pair` to `row`; a full index keeps what it held and answers
    /// false.
    fn insert(&mut self, pair: &SocketPair, row: usize) -> bool;
    /// Forgets `pair`.
    fn remove(&mut self, pair: &SocketPair);
}

/// A test for the scan: the exact pair.
struct Same(SocketPair);

impl Matches<SocketPair> for Same {
    fn matches(&self, key: &SocketPair) -> bool {
        key.same(&self.0)
    }
}

/// Core's table of `M` rows, searched from the first.
pub struct Scan<const M: usize> {
    table: Table<SocketPair, usize, M>,
}

impl<const M: usize> PairIndex for Scan<M> {
    fn empty(rows: usize, _: u64, _: u64) -> Option<Self> {
        if rows > M {
            return None;
        }
        Some(Self {
            table: Table::new(),
        })
    }

    fn find(&self, pair: &SocketPair) -> Option<usize> {
        match self.table.find(&Same(*pair)) {
            Some(at) => match self.table.get(at) {
                Some(row) => Some(*row),
                None => None,
            },
            None => None,
        }
    }

    fn insert(&mut self, pair: &SocketPair, row: usize) -> bool {
        self.table.insert(*pair, row).is_ok()
    }

    fn remove(&mut self, pair: &SocketPair) {
        if let Some(at) = self.table.find(&Same(*pair)) {
            let _ = self.table.remove(at);
        }
    }
}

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
        Address::V4(a) => (0, *a as u64, 0),
        Address::V6(a) => ((*a >> 64) as u64, *a as u64, 1),
    }
}

/// `SipHash-1-3` of a pair under (`k0`, `k1`).
///
/// The pair's five words: the ports and families, then each address as
/// two words. A peer cannot choose pairs
/// that collide without the key (RFC 6528 section 3 keeps its `F()` secret
/// for the same reason).
#[must_use]
pub fn hash(k0: u64, k1: u64, pair: &SocketPair) -> u64 {
    let (lh, ll, lf) = words(&pair.local.address);
    let (rh, rl, rf) = words(&pair.remote.address);
    let first =
        u64::from(pair.local.port) | u64::from(pair.remote.port) << 16 | lf << 32 | rf << 33;
    let message = [first, lh, ll, rh, rl];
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

/// `H` slots, a power of two, each empty or holding a pair and its row.
///
/// A pair's search starts at its keyed hash and walks forward to the first
/// empty slot (linear probing); a removal shifts later entries back so no
/// search stops early (no tombstones).
pub struct Hashed<const H: usize> {
    k0: u64,
    k1: u64,
    slots: [Option<(SocketPair, usize)>; H],
}

impl<const H: usize> Hashed<H> {
    /// The slot after `at`, wrapping.
    const fn after(at: usize) -> usize {
        (at + 1) & (H - 1)
    }

    /// The slot `pair`'s search starts at.
    fn home(&self, pair: &SocketPair) -> usize {
        (hash(self.k0, self.k1, pair) as usize) & (H - 1)
    }

    /// The slot holding `pair`.
    fn slot_of(&self, pair: &SocketPair) -> Option<usize> {
        let mut at = self.home(pair);
        let mut tries = 0;
        while tries < H {
            match &self.slots[at] {
                Some((key, _)) => {
                    if key.same(pair) {
                        return Some(at);
                    }
                }
                None => return None,
            }
            at = Self::after(at);
            tries += 1;
        }
        None
    }
}

impl<const H: usize> PairIndex for Hashed<H> {
    /// A power of two of slots with at least two a row, so searches stay
    /// short and an insert always finds an empty slot.
    fn empty(rows: usize, k0: u64, k1: u64) -> Option<Self> {
        if !H.is_power_of_two() {
            return None;
        }
        if H / 2 < rows {
            return None;
        }
        Some(Self {
            k0,
            k1,
            slots: [None; H],
        })
    }

    fn find(&self, pair: &SocketPair) -> Option<usize> {
        match self.slot_of(pair) {
            Some(at) => match &self.slots[at] {
                Some((_, row)) => Some(*row),
                None => None,
            },
            None => None,
        }
    }

    fn insert(&mut self, pair: &SocketPair, row: usize) -> bool {
        let mut at = self.home(pair);
        let mut tries = 0;
        while tries < H {
            if self.slots[at].is_none() {
                self.slots[at] = Some((*pair, row));
                return true;
            }
            at = Self::after(at);
            tries += 1;
        }
        false
    }

    fn remove(&mut self, pair: &SocketPair) {
        let Some(found) = self.slot_of(pair) else {
            return;
        };
        self.slots[found] = None;
        let mut hole = found;
        let mut at = Self::after(found);
        let mut moved = 0;
        while moved < H {
            let start = match &self.slots[at] {
                Some((key, _)) => self.home(key),
                None => return,
            };
            // The entry may fill the hole when the hole lies on its path:
            // from its home up to where it is now.
            let distance = at.wrapping_sub(start) & (H - 1);
            let gap = at.wrapping_sub(hole) & (H - 1);
            if gap <= distance {
                self.slots[hole] = self.slots[at].take();
                hole = at;
            }
            at = Self::after(at);
            moved += 1;
        }
    }
}
