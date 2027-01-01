//! Per-connection randomness: a keystream that forks into separate streams.
//!
//! A stream is a seed and a position in the seed's keystream, the blocks of
//! a [`Generator`] for counters 0 to 2^64 - 1. A fork seeds a child with the
//! parent's next 32 bytes, so every draw is a function of the root seed and
//! the fork path, and two forks never share a byte.

// The spec is `crates/base/core/verification/entropy-spec` (`EntropySpec`).

/// A block function that makes keystream bytes from a seed.
///
/// A stream is generic over it, so its proofs hold for every generator.
/// A generator value may carry parameters of its own, such as a key; two
/// streams are equal only when their generators are.
pub trait Generator: Copy + Eq {
    /// The 64 keystream bytes of block `counter` under `seed`.
    fn block(&self, seed: &[u8; 32], counter: u64) -> [u8; 64];
}

/// `ChaCha20` keyed with the seed, in D. J. Bernstein's original layout.
///
/// The 64-bit block counter in state words 12 (low half) and 13 (high half), and
/// zero in words 14 and 15. The block function is RFC 8439 2.3's, but RFC
/// 8439 puts a 32-bit counter in word 12 and a 96-bit nonce in words 13 to
/// 15, so the two agree only for counters below 2^32 with an all-zero nonce.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ChaCha20;

/// RFC 8439 2.1: the quarter round on words `a`, `b`, `c`, `d`.
#[allow(
    clippy::many_single_char_names,
    reason = "the names RFC 8439 2.1 gives"
)]
#[inline]
const fn quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(7);
}

/// RFC 8439 2.3: a column round, then a diagonal round.
#[inline]
const fn double_round(s: &mut [u32; 16]) {
    quarter_round(s, 0, 4, 8, 12);
    quarter_round(s, 1, 5, 9, 13);
    quarter_round(s, 2, 6, 10, 14);
    quarter_round(s, 3, 7, 11, 15);
    quarter_round(s, 0, 5, 10, 15);
    quarter_round(s, 1, 6, 11, 12);
    quarter_round(s, 2, 7, 8, 13);
    quarter_round(s, 3, 4, 9, 14);
}

impl Generator for ChaCha20 {
    fn block(&self, seed: &[u8; 32], counter: u64) -> [u8; 64] {
        let mut init = [0u32; 16];
        init[0] = 0x6170_7865;
        init[1] = 0x3320_646e;
        init[2] = 0x7962_2d32;
        init[3] = 0x6b20_6574;
        let mut i = 0;
        while i < 8 {
            let at = 4 * i;
            init[4 + i] = u32::from(seed[at])
                + u32::from(seed[at + 1]) * 0x100
                + u32::from(seed[at + 2]) * 0x1_0000
                + u32::from(seed[at + 3]) * 0x100_0000;
            i += 1;
        }
        init[12] = counter as u32;
        init[13] = (counter >> 32) as u32;
        let mut state = init;
        let mut round = 0;
        while round < 10 {
            double_round(&mut state);
            round += 1;
        }
        let mut out = [0u8; 64];
        let mut i = 0;
        while i < 16 {
            let word = state[i].wrapping_add(init[i]);
            let at = 4 * i;
            out[at] = word as u8;
            out[at + 1] = (word >> 8) as u8;
            out[at + 2] = (word >> 16) as u8;
            out[at + 3] = (word >> 24) as u8;
            i += 1;
        }
        out
    }
}

/// The bytes in a keystream: 2^64 blocks of 64 bytes.
const KEYSTREAM_BYTES: u128 = 1 << 70;

/// An owned random stream: a seed and a position in its keystream.
///
/// Cloning it keeps the next bytes drawn. The keystream ends after 2^64 blocks; a
/// draw past the end panics, since a wrapped counter would repeat bytes.
pub struct Stream<G = ChaCha20> {
    generator: G,
    seed: [u8; 32],
    /// The counter of the block in `block`.
    counter: u64,
    block: [u8; 64],
    /// How many bytes of `block` are drawn, at most 64.
    used: usize,
}

impl Stream {
    /// The `ChaCha20` stream of `seed`, at position zero.
    #[must_use]
    pub fn new(seed: [u8; 32]) -> Self {
        Self::with_generator(ChaCha20, seed)
    }
}

impl<G: Generator> Stream<G> {
    /// The keystream of `seed` under `generator`, at position zero.
    pub fn with_generator(generator: G, seed: [u8; 32]) -> Self {
        let block = generator.block(&seed, 0);
        Self {
            generator,
            seed,
            counter: 0,
            block,
            used: 0,
        }
    }

    /// Moves to the next block, with none of its bytes drawn. Panics at the
    /// end of the keystream.
    fn next_block(&mut self) {
        assert!(self.counter < u64::MAX, "the keystream has ended");
        self.counter += 1;
        self.block = self.generator.block(&self.seed, self.counter);
        self.used = 0;
    }

    /// The next keystream byte. Panics at the end of the keystream.
    fn next_byte(&mut self) -> u8 {
        if self.used >= 64 {
            self.next_block();
        }
        let byte = self.block[self.used];
        self.used += 1;
        byte
    }

    /// Fills every byte of `out`, advancing by exactly its length. Each
    /// step copies as much of the current block as `out` still needs.
    pub fn fill(&mut self, out: &mut [u8]) {
        let mut done = 0;
        while done < out.len() {
            if self.used >= 64 {
                self.next_block();
            }
            let wanted = out.len() - done;
            let left = 64 - self.used;
            let count = if wanted < left { wanted } else { left };
            out[done..done + count].copy_from_slice(&self.block[self.used..self.used + count]);
            self.used += count;
            done += count;
        }
    }

    /// Reads four bytes as a little-endian integer.
    pub fn random_u32(&mut self) -> u32 {
        let b0 = u32::from(self.next_byte());
        let b1 = u32::from(self.next_byte());
        let b2 = u32::from(self.next_byte());
        let b3 = u32::from(self.next_byte());
        b0 + b1 * 0x100 + b2 * 0x1_0000 + b3 * 0x100_0000
    }

    /// Reads eight bytes as a little-endian integer.
    pub fn random_u64(&mut self) -> u64 {
        let low = u64::from(self.random_u32());
        let high = u64::from(self.random_u32());
        low + high * 0x1_0000_0000
    }

    /// A draw uniform in `[0, 1)`, as the IEEE 754 binary64 bits that
    /// `f64::from_bits` reads: the high 53 bits of a `random_u64` divided by
    /// 2^53. It returns the bits so that the proved code has no float in it.
    pub fn random_f64_bits(&mut self) -> u64 {
        unit_bits(self.random_u64())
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

    /// Starts a new stream from this one: draws 32 bytes from this stream
    /// and seeds the new one with them. This stream advances by exactly 32
    /// bytes, so the same forks in the same order give the same streams.
    #[must_use]
    pub fn fork(&mut self) -> Self {
        let mut seed = [0; 32];
        self.fill(&mut seed);
        Self::with_generator(self.generator, seed)
    }

    /// The keystream position: 64 bytes per block before `block`, then the
    /// bytes drawn from it.
    const fn position(&self) -> u128 {
        self.counter as u128 * 64 + self.used as u128
    }

    /// Whether `n` more bytes can be drawn: the keystream ends after 2^64
    /// blocks of 64 bytes, and a draw past its end panics. A caller that
    /// must not fail asks first and refuses when it cannot draw.
    #[must_use]
    pub const fn can_draw(&self, n: u64) -> bool {
        self.position() + n as u128 <= KEYSTREAM_BYTES
    }
}

/// Declares one entropy source: a secret 32-byte seed for exactly one
/// consumer of randomness. A source is neither `Clone` nor `Copy`, so it is
/// moved into its one consumer, and no two consumers ever read one seed or
/// a value derived from another's.
macro_rules! source {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        pub struct $name {
            seed: [u8; 32],
        }

        impl $name {
            /// The source of `seed`, which the caller draws from its
            /// platform's randomness, for this consumer alone.
            #[must_use]
            pub const fn new(seed: [u8; 32]) -> Self {
                Self { seed }
            }

            /// The `ChaCha20` keystream of the seed, at position zero.
            #[must_use]
            pub fn into_stream(self) -> Stream {
                Stream::new(self.seed)
            }
        }

        /// The seed is secret: debug output names the source only.
        impl core::fmt::Debug for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_struct(stringify!($name)).finish_non_exhaustive()
            }
        }
    };
}

source!(
    /// The secret key of TCP's initial sequence numbers (RFC 6528 section
    /// 3: `F()` keyed by a secret). Read by TCP's ISN function alone.
    IsnKey
);

impl IsnKey {
    /// The key, for RFC 6528's keyed function.
    #[must_use]
    pub const fn into_key(self) -> [u8; 32] {
        self.seed
    }
}

source!(
    /// The independent secret key of TCP's SYN cookies (RFC 4987 section 3.6).
    CookieKey
);

impl CookieKey {
    /// Gives the TCP cookie codec its key.
    #[must_use]
    pub const fn into_key(self) -> [u8; 32] {
        self.seed
    }
}

source!(
    /// The source of TCP's ephemeral ports (RFC 6056).
    PortSource
);

source!(
    /// The secret key of IPv4's Identifications (Linux `ip_id_key`).
    ///
    /// It says which counter a datagram draws from and where a counter starts.
    /// IPv6's Identifications start at an offset of the same key (RFC 7739
    /// section 5.3). Read by the IP layer alone.
    Ipv4IdKey
);

impl Ipv4IdKey {
    /// The key, for the Identification hash.
    #[must_use]
    pub const fn into_key(self) -> [u8; 32] {
        self.seed
    }
}

source!(
    /// The source of UDP's ephemeral ports (RFC 6056 section 3.3.1).
    UdpPortSource
);

impl UdpPortSource {
    /// The key of the ports' keystream.
    #[must_use]
    pub const fn into_key(self) -> [u8; 32] {
        self.seed
    }
}

source!(
    /// The source of IPv6 Neighbor Discovery's random times: the Router
    /// Solicitation delay and `ReachableTime` (RFC 4861 sections 6.3.2 and
    /// 6.3.7).
    ///
    /// Each draw takes one 64-bit word and maps it into its range
    /// with one multiply, so no draw loops. Once the keystream has ended,
    /// a draw takes the range's base value instead (`BaseReachableTime`,
    /// or no Router Solicitation delay), and nothing panics.
    NdSource
);

source!(
    /// The source of IPv6 duplicate address detection's nonces (RFC 7527
    /// section 4.1: "a random nonce value").
    ///
    /// Each test takes one 64-bit word and keeps its low 48 bits. If those
    /// bits are all zero, the nonce is `1`. Once the keystream has ended,
    /// no nonce is produced and duplicate address detection runs
    /// conservatively without nonce-based loopback suppression.
    DadSource
);

source!(
    /// The source of the `DHCPv4` client's transaction ids and retransmission
    /// jitter (RFC 2131 sections 4.1 and 4.4.1).
    DhcpSource
);

source!(
    /// The source of DNS query ids and source ports (RFC 5452 section 9.2).
    DnsSource
);

/// The IEEE 754 binary64 bits of the high 53 bits of `word` divided by 2^53.
const fn unit_bits(word: u64) -> u64 {
    let value = word >> 11;
    if value == 0 {
        return 0;
    }
    // `value` is below 2^53, so it has at least 11 leading zeros, and
    // shifting it left by `zeros - 11` puts its leading one at bit 52.
    let zeros = value.leading_zeros();
    let exponent = 1033 - zeros as u64;
    let fraction = (value << (zeros - 11)) & 0xf_ffff_ffff_ffff;
    (exponent << 52) | fraction
}

impl<G: Generator> Clone for Stream<G> {
    fn clone(&self) -> Self {
        Self {
            generator: self.generator,
            seed: self.seed,
            counter: self.counter,
            block: self.block,
            used: self.used,
        }
    }
}

impl<G> core::fmt::Debug for Stream<G> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Stream").finish_non_exhaustive()
    }
}

/// Equality means the same generator and the same seed at the same position,
/// so the same bytes remain to be drawn.
impl<G: Generator> PartialEq for Stream<G> {
    fn eq(&self, other: &Self) -> bool {
        let same_generator = self.generator == other.generator;
        if !same_generator {
            return false;
        }
        let mut i = 0;
        while i < 32 {
            if self.seed[i] != other.seed[i] {
                return false;
            }
            i += 1;
        }
        self.position() == other.position()
    }
}

impl<G: Generator> Eq for Stream<G> {}

#[cfg(test)]
mod tests {
    use super::*;

    /// RFC 8439 A.1 test vector 1: the all-zero key, block counter 0.
    const VECTOR_1: [u8; 64] = [
        0x76, 0xb8, 0xe0, 0xad, 0xa0, 0xf1, 0x3d, 0x90, 0x40, 0x5d, 0x6a, 0xe5, 0x53, 0x86, 0xbd,
        0x28, 0xbd, 0xd2, 0x19, 0xb8, 0xa0, 0x8d, 0xed, 0x1a, 0xa8, 0x36, 0xef, 0xcc, 0x8b, 0x77,
        0x0d, 0xc7, 0xda, 0x41, 0x59, 0x7c, 0x51, 0x57, 0x48, 0x8d, 0x77, 0x24, 0xe0, 0x3f, 0xb8,
        0xd8, 0x4a, 0x37, 0x6a, 0x43, 0xb8, 0xf4, 0x15, 0x18, 0xa1, 0x1c, 0xc3, 0x87, 0xb6, 0x69,
        0xb2, 0xee, 0x65, 0x86,
    ];

    #[test]
    fn the_zero_seed_gives_rfc_8439_vector_1() {
        let mut stream = Stream::new([0; 32]);
        let mut bytes = [0; 64];
        stream.fill(&mut bytes);
        assert_eq!(bytes, VECTOR_1);
    }

    #[test]
    fn can_draw_answers_up_to_the_end_of_the_keystream() {
        let mut stream = Stream::new([5; 32]);
        assert!(stream.can_draw(u64::MAX));
        stream.counter = u64::MAX;
        stream.used = 32;
        assert!(stream.can_draw(32));
        assert!(!stream.can_draw(33));
        let mut last = [0; 32];
        stream.fill(&mut last);
        assert!(stream.can_draw(0));
        assert!(!stream.can_draw(1));
    }

    #[test]
    fn floating_draws_preserve_the_high_bits_and_consume_one_word() {
        let mut stream = Stream::new([7; 32]);
        let mut words = stream.clone();
        for _ in 0..1024 {
            let fraction = f64::from_bits(stream.random_f64_bits());
            let word = words.random_u64();
            assert!((0.0..1.0).contains(&fraction));
            assert_eq!((fraction * 2f64.powi(53)) as u64, word >> 11);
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
    fn draws_of_every_width_read_the_same_bytes() {
        let mut stream = Stream::new([5; 32]);
        let mut expected = [0; 141];
        stream.clone().fill(&mut expected);
        let mut prefix = [0; 3];
        stream.fill(&mut prefix);
        assert_eq!(prefix, expected[..3]);
        assert_eq!(stream.random_u32().to_le_bytes(), expected[3..7]);
        let mut fork = stream.clone();
        assert_eq!(stream.random_u64().to_le_bytes(), expected[7..15]);
        let mut tail = [0; 126];
        stream.fill(&mut tail);
        assert_eq!(tail, expected[15..]);
        let mut forked = [0; 134];
        fork.fill(&mut forked);
        assert_eq!(forked, expected[7..]);
    }

    /// A generator with a key of its own: `ChaCha20` with the key added to
    /// the counter.
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct Keyed(u64);

    impl Generator for Keyed {
        fn block(&self, seed: &[u8; 32], counter: u64) -> [u8; 64] {
            ChaCha20.block(seed, counter.wrapping_add(self.0))
        }
    }

    #[test]
    fn streams_with_different_generators_are_not_equal() {
        let mut a = Stream::with_generator(Keyed(0), [1; 32]);
        let mut b = Stream::with_generator(Keyed(1), [1; 32]);
        assert_eq!(a, a.clone());
        assert_ne!(a, b);
        assert_ne!(a.random_u64(), b.random_u64());
    }
}
