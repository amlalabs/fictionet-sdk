use fictionet::sync::Mutex;

pub use fictionet_buf::{Label, Stream};

/// The 32 bytes that initialize a run's ChaCha20 random stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seed(pub [u8; 32]);

impl Seed {
    /// Draws a fresh seed from the operating system.
    pub fn random() -> Self {
        let mut bytes = [0; 32];
        crate::sys::random_bytes(&mut bytes).expect("operating system entropy unavailable");
        Self(bytes)
    }

    /// Expands a test seed using SHA-256 of `fictionet.seed.v1\0` followed
    /// by the eight little-endian bytes of `n`. This does not add entropy.
    pub fn from_u64(n: u64) -> Self {
        let mut hash = ring::digest::Context::new(&ring::digest::SHA256);
        hash.update(b"fictionet.seed.v1\0");
        hash.update(&n.to_le_bytes());
        Self(hash.finish().as_ref().try_into().unwrap())
    }
}

impl From<Seed> for [u8; 32] {
    fn from(seed: Seed) -> Self {
        seed.0
    }
}

impl std::fmt::Display for Seed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// A source of random bytes for services and protocol fault decisions.
/// All methods consume the same byte stream, including partial fills.
pub trait Entropy: Send + Sync {
    /// Fills every byte, advancing the source by exactly the output length.
    fn fill_random(&self, out: &mut [u8]);

    /// Reads eight bytes and decodes them in little-endian order.
    fn random_u64(&self) -> u64 {
        let mut bytes = [0; 8];
        self.fill_random(&mut bytes);
        u64::from_le_bytes(bytes)
    }

    /// Reads eight bytes and maps their high 53 bits uniformly to [0, 1).
    fn random_f64(&self) -> f64 {
        (self.random_u64() >> 11) as f64 / (1u64 << 53) as f64
    }

    /// Draws uniformly below `bound` by rejecting values below
    /// `bound.wrapping_neg() % bound`, then reducing modulo `bound`.
    /// A zero bound returns zero without consuming bytes.
    fn random_below(&self, bound: u64) -> u64 {
        if bound == 0 {
            return 0;
        }
        let threshold = bound.wrapping_neg() % bound;
        loop {
            let n = self.random_u64();
            if n >= threshold {
                return n % bound;
            }
        }
    }
}

impl<T: Entropy + ?Sized> Entropy for std::sync::Arc<T> {
    fn fill_random(&self, out: &mut [u8]) {
        (**self).fill_random(out);
    }
}

/// A standalone ChaCha20 source for codec tests and service harnesses.
/// A world uses its [`Cx`](crate::Cx) instead, sharing the run's stream.
pub struct SeededEntropy(Mutex<Stream>);

impl SeededEntropy {
    pub(crate) fn with_stream<T>(&self, body: impl FnOnce(&mut Stream) -> T) -> T {
        body(&mut self.0.lock())
    }

    /// Starts the ChaCha20 stream at counter and stream number zero.
    pub fn new(seed: Seed) -> Self {
        Self(Mutex::new(Stream::new(seed)))
    }

    /// An independent stream identified by protocol facts, without
    /// consuming bytes from this source.
    pub fn child(&self, label: Label<'_>) -> Stream {
        self.0.lock().child(label)
    }
}

/// A fork draws the same bytes next as the original.
impl fictionet_buf::Fork for SeededEntropy {
    fn fork(&self) -> Self {
        let stream = self.0.lock();
        Self(Mutex::new(fictionet_buf::Fork::fork(&*stream)))
    }
}

impl Entropy for SeededEntropy {
    fn fill_random(&self, out: &mut [u8]) {
        self.0.lock().fill(out);
    }
}

