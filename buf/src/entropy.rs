use rand_chacha::ChaCha20Rng;
use rand_chacha::rand_core::{Rng, SeedableRng, TryRng};
use std::net::{IpAddr, SocketAddr};

/// A protocol identity that names an independent random stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Label<'a> {
    /// A machine's address.
    Host(IpAddr),
    /// An author's program number.
    Program(u32),
    /// An address pair and its connection count.
    Tcp {
        local: SocketAddr,
        remote: SocketAddr,
        nth: u32,
    },
    /// A bound datagram socket.
    Udp(SocketAddr),
    /// The connection ID from the first QUIC packet.
    Quic(&'a [u8]),
    /// A protocol child, such as a stream number.
    Child(u64),
    /// A lookup's number within its owner.
    Lookup(u64),
    /// An author's fixed name.
    Named(&'static str),
}

/// A ChaCha20 random stream, read in order. A proc of a
/// world that draws holds its own.
///
/// It is plain state, owned by whoever reads it, so a fork of it draws
/// the same bytes next as the original.
pub struct Stream {
    rng: ChaCha20Rng,
    bytes: [u8; 64],
    at: usize,
}

impl Stream {
    /// Starts the ChaCha20 stream at counter and stream number zero.
    pub fn new(seed: impl Into<[u8; 32]>) -> Stream {
        Stream {
            rng: ChaCha20Rng::from_seed(seed.into()),
            bytes: [0; 64],
            at: 64,
        }
    }

    /// Derives a stream from this stream's original key and a protocol
    /// identity. Neither the parent's position nor calls for other labels
    /// affect its bytes, and making a child consumes no parent bytes.
    pub fn child(&self, label: Label<'_>) -> Self {
        let mut hash = ring::digest::Context::new(&ring::digest::SHA256);
        hash.update(b"fictionet.stream.child.v1\0");
        hash.update(&self.rng.get_seed());
        match label {
            Label::Host(address) => {
                hash.update(&[0]);
                hash_ip(&mut hash, address);
            }
            Label::Program(number) => {
                hash.update(&[1]);
                hash.update(&number.to_le_bytes());
            }
            Label::Tcp { local, remote, nth } => {
                hash.update(&[2]);
                hash_socket(&mut hash, local);
                hash_socket(&mut hash, remote);
                hash.update(&nth.to_le_bytes());
            }
            Label::Udp(address) => {
                hash.update(&[3]);
                hash_socket(&mut hash, address);
            }
            Label::Quic(id) => {
                hash.update(&[4]);
                hash.update(&(id.len() as u64).to_le_bytes());
                hash.update(id);
            }
            Label::Child(number) => {
                hash.update(&[5]);
                hash.update(&number.to_le_bytes());
            }
            Label::Lookup(number) => {
                hash.update(&[6]);
                hash.update(&number.to_le_bytes());
            }
            Label::Named(name) => {
                hash.update(&[7]);
                hash.update(&(name.len() as u64).to_le_bytes());
                hash.update(name.as_bytes());
            }
        }
        Self::new(<[u8; 32]>::try_from(hash.finish().as_ref()).unwrap())
    }

    /// Fills every byte of `out` from the stream, advancing it by exactly
    /// the length of `out`.
    pub fn fill(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.at == 64 {
                self.rng.fill_bytes(&mut self.bytes);
                self.at = 0;
            }
            let n = out.len().min(64 - self.at);
            out[..n].copy_from_slice(&self.bytes[self.at..self.at + n]);
            self.at += n;
            out = &mut out[n..];
        }
    }

    /// Reads eight bytes as a little-endian integer.
    pub fn random_u64(&mut self) -> u64 {
        self.next_u64()
    }

    /// Maps the high 53 bits of a draw uniformly into `[0, 1)`.
    pub fn random_f64(&mut self) -> f64 {
        (self.random_u64() >> 11) as f64 / (1u64 << 53) as f64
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

fn hash_ip(hash: &mut ring::digest::Context, address: IpAddr) {
    match address {
        IpAddr::V4(address) => {
            hash.update(&[4]);
            hash.update(&address.octets());
        }
        IpAddr::V6(address) => {
            hash.update(&[6]);
            hash.update(&address.octets());
        }
    }
}

fn hash_socket(hash: &mut ring::digest::Context, address: SocketAddr) {
    hash_ip(hash, address.ip());
    hash.update(&address.port().to_le_bytes());
    if let SocketAddr::V6(address) = address {
        hash.update(&address.flowinfo().to_le_bytes());
        hash.update(&address.scope_id().to_le_bytes());
    }
}

impl TryRng for Stream {
    type Error = std::convert::Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        let mut bytes = [0; 4];
        self.fill(&mut bytes);
        Ok(u32::from_le_bytes(bytes))
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        let mut bytes = [0; 8];
        self.fill(&mut bytes);
        Ok(u64::from_le_bytes(bytes))
    }

    fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> Result<(), Self::Error> {
        self.fill(bytes);
        Ok(())
    }
}

impl rand_chacha::rand_core::TryCryptoRng for Stream {}

impl SeedableRng for Stream {
    type Seed = [u8; 32];

    fn from_seed(seed: Self::Seed) -> Self {
        Self::new(seed)
    }
}

impl std::fmt::Debug for Stream {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Stream").finish_non_exhaustive()
    }
}

/// A fork continues from the same place: the generator's state is plain
/// data, copied whole.
impl crate::Fork for Stream {
    fn fork(&self) -> Stream {
        Stream {
            rng: self.rng.clone(),
            bytes: self.bytes,
            at: self.at,
        }
    }
}

/// Two streams are equal when they draw the same bytes from here on: the
/// same generator at the same place, and the same bytes left of its last
/// block.
impl PartialEq for Stream {
    fn eq(&self, other: &Stream) -> bool {
        self.rng == other.rng && self.bytes[self.at..] == other.bytes[other.at..]
    }
}

impl Eq for Stream {}

impl std::hash::Hash for Stream {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.rng.get_seed().hash(state);
        self.rng.get_stream().hash(state);
        self.rng.get_word_pos().hash(state);
        self.bytes[self.at..].hash(state);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Fork;

    #[test]
    fn children_do_not_consume_or_depend_on_parent_draws() {
        let mut parent = Stream::new([3; 32]);
        let mut untouched = parent.fork();
        let mut first = parent.child(Label::Quic(b"first"));
        let mut extra = parent.child(Label::Quic(b"extra"));
        extra.fill(&mut [0; 79]);
        let mut bytes = [0; 101];
        let mut expected = [0; 101];
        parent.fill(&mut bytes);
        untouched.fill(&mut expected);
        assert_eq!(bytes, expected);
        let mut again = parent.child(Label::Quic(b"first"));
        first.fill(&mut bytes);
        again.fill(&mut expected);
        assert_eq!(bytes, expected);
        extra.fill(&mut expected);
        assert_ne!(bytes, expected);
    }

    #[test]
    fn labels_separate_protocols_and_connection_counts() {
        let parent = Stream::new([7; 32]);
        let local: SocketAddr = "127.0.0.1:1000".parse().unwrap();
        let remote: SocketAddr = "127.0.0.2:2000".parse().unwrap();
        let labels = [
            Label::Host(local.ip()),
            Label::Program(1),
            Label::Tcp {
                local,
                remote,
                nth: 0,
            },
            Label::Tcp {
                local,
                remote,
                nth: 1,
            },
            Label::Tcp {
                local: remote,
                remote: local,
                nth: 0,
            },
            Label::Udp(local),
            Label::Quic(b"one"),
            Label::Child(1),
            Label::Lookup(1),
            Label::Named("one"),
        ];
        let outputs = labels.map(|label| {
            let mut bytes = [0; 32];
            parent.child(label).fill(&mut bytes);
            bytes
        });
        for (index, bytes) in outputs.iter().enumerate() {
            assert!(!outputs[..index].contains(bytes));
        }
    }

    #[test]
    fn fork_and_rand_reads_keep_partial_bytes() {
        let mut stream = Stream::new([5; 32]);
        let mut expected = [0; 141];
        stream.fork().fill(&mut expected);
        let mut prefix = [0; 3];
        stream.fill(&mut prefix);
        assert_eq!(prefix, expected[..3]);
        assert_eq!(stream.next_u32().to_le_bytes(), expected[3..7]);
        let mut fork = stream.fork();
        assert_eq!(stream.next_u64().to_le_bytes(), expected[7..15]);
        let mut tail = [0; 126];
        stream.fill_bytes(&mut tail);
        assert_eq!(tail, expected[15..]);
        let mut forked = [0; 134];
        fork.fill(&mut forked);
        assert_eq!(forked, expected[7..]);
    }
}
