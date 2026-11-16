use rand_chacha::ChaCha20Rng;
use rand_chacha::rand_core::{Rng, SeedableRng, TryRng};

/// An owned random stream. Cloning it preserves the next bytes drawn.
#[derive(Clone)]
pub struct Stream<R = ChaCha20Rng> {
    rng: R,
    bytes: [u8; 64],
    at: usize,
}

impl Stream {
    /// Starts the ChaCha20 stream at counter and stream number zero.
    pub fn new(seed: impl Into<[u8; 32]>) -> Stream {
        Self::from_seed(seed.into())
    }
}

impl<R: Rng> Stream<R> {
    /// Fills every byte of `out`, advancing by exactly its length.
    pub fn fill(&mut self, out: &mut [u8]) {
        let mut written = 0;
        while written < out.len() {
            if self.at == self.bytes.len() {
                self.rng.fill_bytes(&mut self.bytes);
                self.at = 0;
            }
            let n = (out.len() - written).min(self.bytes.len() - self.at);
            let end = written + n;
            out[written..end].copy_from_slice(&self.bytes[self.at..self.at + n]);
            self.at += n;
            written = end;
        }
    }

    /// Reads eight bytes as a little-endian integer.
    pub fn random_u64(&mut self) -> u64 {
        let mut bytes = [0; 8];
        self.fill(&mut bytes);
        u64::from_le_bytes(bytes)
    }

    /// Maps the high 53 bits of a draw uniformly into `[0, 1)`.
    pub fn random_f64(&mut self) -> f64 {
        let value = self.random_u64() >> 11;
        let bits = match value.checked_shl(value.leading_zeros()) {
            Some(normalized) if value != 0 => {
                let exponent = 1033u64.saturating_sub(u64::from(value.leading_zeros()));
                (exponent << 52) | ((normalized & (u64::MAX >> 1)) >> 11)
            }
            _ => 0,
        };
        f64::from_bits(bits)
    }

    /// Draws uniformly below `bound`, rejecting the incomplete range.
    /// A zero bound consumes no bytes and returns zero.
    pub fn random_below(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            return 0;
        }
        let threshold = bound.wrapping_neg() % bound;
        loop {
            let value = self.random_u64();
            if value >= threshold {
                return value % bound;
            }
        }
    }
}

impl<R: Rng + SeedableRng<Seed = [u8; 32]>> Stream<R> {
    /// Starts a new stream from this one: draws 32 bytes from this stream
    /// and seeds the new one with them. This stream advances by exactly 32
    /// bytes, so the same forks in the same order give the same streams.
    pub fn fork(&mut self) -> Self {
        let mut seed = [0; 32];
        self.fill(&mut seed);
        Self::from_seed(seed)
    }
}

impl<R: Rng> TryRng for Stream<R> {
    type Error = core::convert::Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        let mut bytes = [0; 4];
        self.fill(&mut bytes);
        Ok(u32::from_le_bytes(bytes))
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        Ok(self.random_u64())
    }

    fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> Result<(), Self::Error> {
        self.fill(bytes);
        Ok(())
    }
}

impl<R: Rng + rand_chacha::rand_core::CryptoRng> rand_chacha::rand_core::TryCryptoRng
    for Stream<R>
{
}

impl<R: SeedableRng<Seed = [u8; 32]>> SeedableRng for Stream<R> {
    type Seed = [u8; 32];

    fn from_seed(seed: Self::Seed) -> Self {
        Self {
            rng: R::from_seed(seed),
            bytes: [0; 64],
            at: 64,
        }
    }
}

impl<R> core::fmt::Debug for Stream<R> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Stream").finish_non_exhaustive()
    }
}

/// Equality means the same bytes remain to be drawn.
impl<R: PartialEq> PartialEq for Stream<R> {
    fn eq(&self, other: &Self) -> bool {
        self.rng == other.rng && self.bytes[self.at..] == other.bytes[other.at..]
    }
}

impl<R: Eq> Eq for Stream<R> {}

impl core::hash::Hash for Stream {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.rng.get_seed().hash(state);
        self.rng.get_stream().hash(state);
        self.rng.get_word_pos().hash(state);
        self.bytes[self.at..].hash(state);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floating_draws_preserve_the_high_bits_and_consume_one_word() {
        let mut stream = Stream::new([7; 32]);
        let mut words = stream.clone();
        for _ in 0..1024 {
            let fraction = stream.random_f64();
            let word = words.random_u64();
            assert!((0.0..1.0).contains(&fraction));
            assert_eq!((fraction * (1u64 << 53) as f64) as u64, word >> 11);
            assert_eq!(stream, words);
        }
    }

    #[test]
    fn a_fork_takes_32_bytes_and_the_same_forks_give_the_same_streams() {
        let mut parent = Stream::new([3; 32]);
        let mut copy = parent.clone();
        let mut first = parent.fork();
        let mut skipped = [0; 32];
        copy.fill(&mut skipped);
        let mut after = [0; 40];
        let mut expected = [0; 40];
        parent.fill(&mut after);
        copy.fill(&mut expected);
        assert_eq!(after, expected);
        let mut again = Stream::new([3; 32]).fork();
        let mut a = [0; 64];
        let mut b = [0; 64];
        first.fill(&mut a);
        again.fill(&mut b);
        assert_eq!(a, b);
        let mut second = parent.fork();
        second.fill(&mut b);
        assert_ne!(a, b);
    }

    #[test]
    fn fork_and_rand_reads_keep_partial_bytes() {
        let mut stream = Stream::new([5; 32]);
        let mut expected = [0; 141];
        stream.clone().fill(&mut expected);
        let mut prefix = [0; 3];
        stream.fill(&mut prefix);
        assert_eq!(prefix, expected[..3]);
        assert_eq!(stream.next_u32().to_le_bytes(), expected[3..7]);
        let mut fork = stream.clone();
        assert_eq!(stream.next_u64().to_le_bytes(), expected[7..15]);
        let mut tail = [0; 126];
        stream.fill_bytes(&mut tail);
        assert_eq!(tail, expected[15..]);
        let mut forked = [0; 134];
        fork.fill(&mut forked);
        assert_eq!(forked, expected[7..]);
    }
}
