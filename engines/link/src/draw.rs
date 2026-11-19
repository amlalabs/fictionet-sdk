//! Action-local functions for `LinkEngineSpec.Choices`.
use crate::types::Ip6;
use alloc::vec::Vec;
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
/// `Choices.sample`: results belong to the inclusive range `0..=bound`.
pub trait Draws {
    fn sample(&mut self, draw: Draw, bound: u64) -> u64;
}
impl<G: Draws> Draws for &mut G {
    fn sample(&mut self, draw: Draw, bound: u64) -> u64 {
        G::sample(self, draw, bound)
    }
}
impl Draws for Stream {
    fn sample(&mut self, _draw: Draw, bound: u64) -> u64 {
        if bound == u64::MAX {
            self.random_u64()
        } else {
            self.random_below(bound + 1)
        }
    }
}
/// Memoized `Choices`: repeated `collectFor` evaluations use the same function.
pub struct Sampled<G> {
    source: G,
    memo: Vec<(Draw, u64, u64)>,
}
impl<G> Sampled<G> {
    /// Start one action's memo.
    pub const fn new(source: G) -> Self {
        Self {
            source,
            memo: Vec::new(),
        }
    }
    /// Return the advanced source after the action.
    pub fn into_source(self) -> G {
        self.source
    }
}
impl<G: Draws> Draws for Sampled<G> {
    fn sample(&mut self, draw: Draw, bound: u64) -> u64 {
        let mut at = 0;
        while at < self.memo.len() {
            let (key, limit, value) = self.memo[at];
            if key.same(draw) && limit == bound {
                return value;
            }
            at += 1;
        }
        let value = self.source.sample(draw, bound);
        assert!(value <= bound, "a choice must satisfy its bound");
        self.memo.push((draw, bound, value));
        value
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
