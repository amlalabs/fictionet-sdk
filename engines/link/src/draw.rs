//! `LinkEngineSpec.Choices`: the bounded samples an action draws.
use crate::types::Ip6;
use fictionet_core::Stream;

/// Natural draw numbers without truncating `16 * addressNumber address + k`.
#[derive(Clone, Copy, Debug)]
pub enum Draw {
    Fixed(u8),
    Address(Ip6, u8),
}
impl Draw {
    /// `addressNumber`: RFC 4862 section 5.4.2, retaining all 128 address bits.
    pub const fn address_number(address: Ip6) -> u128 {
        u128::from_be_bytes(address)
    }
    /// Equality of the represented natural numbers, including fixed/address aliases.
    pub fn same(self, other: Self) -> bool {
        let (a, k) = self.parts();
        let (b, j) = other.parts();
        a == b && k == j
    }
    /// The number `16 * a + k` as its address `a` and its digit `k < 16`.
    fn parts(self) -> (Ip6, u8) {
        match self {
            Self::Address(a, k) => {
                assert!(k < 16);
                (a, k)
            }
            Self::Fixed(k) => {
                let mut a = [0; 16];
                a[15] = k / 16;
                (a, k % 16)
            }
        }
    }
}

/// `Choices.sample`: a value in `0..=bound` for each draw number and bound.
/// Like `Choices`, an implementation answers the same draw and bound with
/// the same value for the whole action: `collectFor` evaluates an action's
/// raw effects more than once with one `Choices`.
pub trait Draws {
    fn sample(&mut self, key: Draw, bound: u64) -> u64;
}
/// One action's choices: a function of a 32-octet action seed, the draw
/// number and the bound. Each sample is drawn uniformly from `0..=bound` by
/// a `ChaCha20` stream seeded with the action seed combined with the draw's
/// address, digit and bound. The combination is one-to-one for a fixed
/// action seed, so different draws read different streams, and the same
/// draw always reads the same one. Nothing is stored between samples.
#[derive(Clone, Copy, Debug)]
pub struct Keyed {
    seed: [u8; 32],
}
impl Keyed {
    /// The choices of the action with this seed.
    pub const fn new(seed: [u8; 32]) -> Self {
        Self { seed }
    }
    /// The next action's choices: 32 octets from the host's stream.
    pub fn draw(stream: &mut Stream) -> Self {
        let mut seed = [0; 32];
        stream.fill(&mut seed);
        Self { seed }
    }
}
impl Draws for Keyed {
    fn sample(&mut self, key: Draw, bound: u64) -> u64 {
        let (address, digit) = key.parts();
        let mut seed = self.seed;
        let mut at = 0;
        while at < 16 {
            seed[at] ^= address[at];
            at += 1;
        }
        seed[16] ^= digit;
        let bound_octets = bound.to_be_bytes();
        let mut at = 0;
        while at < 8 {
            seed[17 + at] ^= bound_octets[at];
            at += 1;
        }
        let mut stream = Stream::new(seed);
        if bound == u64::MAX {
            stream.random_u64()
        } else {
            stream.random_below(bound + 1)
        }
    }
}

/// `reachableSample`: RFC 4861 section 6.3.2 half to three-halves of the base.
pub fn reachable_sample(c: &mut impl Draws, base: u128) -> u128 {
    assert!(base <= u128::from(u64::MAX));
    // base <= u64::MAX, so base + 1 and 3 * base are less than 2^66.
    let low = base.div_ceil(2);
    let high = 3 * base / 2;
    // high - low is base for even base, base - 1 for odd base; it fits u64.
    low + u128::from(c.sample(Draw::Fixed(0), (high - low) as u64))
}
