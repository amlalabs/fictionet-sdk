//! The connection index: from a socket pair to the row that holds its
//! connection.
//!
//! [`Hashed`]: open addressing under a secret key, close to constant time
//! per segment. Its spec is a finite map from pairs to rows
//! (`engines/tcp/host-verification`).

use super::SocketPair;
use fictionet_core::net::Address;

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

impl<const H: usize> Hashed<H> {
    /// A power of two of slots with at least two a row, so searches stay
    /// short and an insert always finds an empty slot.
    #[must_use]
    pub fn empty(rows: usize, k0: u64, k1: u64) -> Option<Self> {
        if !H.is_power_of_two() {
            return None;
        }
        if H / 2 < rows {
            return None;
        }
        Some(Self {
            k0,
            k1,
            slots: core::array::from_fn(|_| None),
        })
    }

    pub fn find(&self, pair: &SocketPair) -> Option<usize> {
        match self.slot_of(pair) {
            Some(at) => match &self.slots[at] {
                Some((_, row)) => Some(*row),
                None => None,
            },
            None => None,
        }
    }

    pub fn insert(&mut self, pair: &SocketPair, row: usize) -> bool {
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

    pub fn remove(&mut self, pair: &SocketPair) {
        let Some(found) = self.slot_of(pair) else {
            return;
        };
        let _ = self.slots[found].take();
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
