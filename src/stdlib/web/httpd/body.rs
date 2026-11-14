use crate::stdlib::web::Fields;
use fictionet::stdlib::layer::{ChargedSegments, IntoChunks};
use fictionet::{Budget, Chunk, Error};
use fictionet_buf::Audit;
use std::pin::Pin;
use std::task::Poll;

/// A native body stream. Each piece retains its storage and reservation.
/// What the stream holds of a budget before it hands it out, such as
/// pieces it has read and not yet given, is part of the audit of whatever
/// holds the body ([`Audit`]).
pub trait BodyStream: Send + Audit {
    /// Whether this stream performs host I/O and must be polled outside
    /// a world task. Streams using the task context leave this false.
    fn outside(&self) -> bool {
        false
    }
    /// The exact number of bytes remaining, when known.
    fn remaining(&self) -> Option<u64> {
        None
    }
    /// Whether polling would return the end immediately.
    fn is_end_stream(&self) -> bool {
        false
    }
    /// Trailing fields, available after the end of the data.
    fn take_trailers(self: Pin<&mut Self>) -> Option<Fields> {
        None
    }
}

#[derive(Debug)]
pub(crate) struct BodyRefused;
impl std::fmt::Display for BodyRefused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the response body exceeds the connection budget")
    }
}
impl std::error::Error for BodyRefused {}

/// A complete body or a stream of retained chunks.
#[derive(Audit)]
pub enum Body {
    /// All bytes, retaining their backing and its reservation.
    Full(Chunk),
    /// A complete body kept in its received allocations.
    Segments {
        /// The first chunk, until it is read.
        first: Option<Chunk>,
        /// The remaining charged segments.
        rest: IntoChunks,
    },
    /// Lazily produced chunks, with one box for the stream.
    Stream(Pin<Box<dyn BodyStream>>),
}
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BodyKey {
    Full(fictionet_buf::ChunkKey),
    Segments(
        Option<fictionet_buf::ChunkKey>,
        crate::stdlib::layer::IntoChunksKey,
    ),
}

impl Body {
    /// Captures a complete body without polling it. Opaque streams must be
    /// represented by their owner's exploration rather than merged here.
    #[cfg(feature = "explore")]
    pub(crate) fn exploration_key(&self, storage: &mut fictionet_buf::Exploration) -> BodyKey {
        match self {
            Self::Full(chunk) => BodyKey::Full(storage.chunk(chunk)),
            Self::Segments { first, rest } => BodyKey::Segments(
                first.as_ref().map(|chunk| storage.chunk(chunk)),
                rest.exploration_key(storage),
            ),
            Self::Stream(_) => panic!("opaque body streams need an exploration key"),
        }
    }

    /// No bytes and no allocation.
    pub fn empty() -> Self {
        Self::Full(Chunk::default())
    }
    /// Keeps a complete received body in its original charged segments.
    /// A single segment remains a contiguous body; several are read in
    /// order without allocating a second copy.
    pub fn from_segments(segments: ChargedSegments) -> Self {
        let mut rest = segments.into_chunks();
        let Some(first) = rest.next() else {
            return Self::empty();
        };
        if rest.remaining() == 0 {
            Self::Full(first)
        } else {
            Self::Segments {
                first: Some(first),
                rest,
            }
        }
    }
    /// A shared view when the body is held in one contiguous chunk.
    pub fn bytes(&self) -> Option<Chunk> {
        match self {
            Self::Full(b) => Some(b.clone()),
            Self::Segments { .. } | Self::Stream(_) => None,
        }
    }
    /// A contiguous view for a consumer that needs a single byte slice.
    /// An already contiguous body shares its existing storage. Segmented
    /// bodies reserve a complete second allocation from `budget` before
    /// copying; refusal and streamed bodies leave this body unchanged.
    pub fn coalesce(&self, budget: &Budget) -> Option<Chunk> {
        if let Some(bytes) = self.bytes() {
            return Some(bytes);
        }
        let slices = self.slices()?;
        let length = usize::try_from(self.remaining()?).ok()?;
        let mut bytes = Chunk::block(budget, 0, length)?;
        for slice in slices {
            bytes
                .extend_within(slice)
                .expect("the complete body fits its reserved block");
        }
        Some(bytes)
    }

    /// Views of every remaining piece of a complete body, without copying.
    /// A streamed body has no complete set of pieces yet.
    pub fn slices(&self) -> Option<impl Iterator<Item = &[u8]>> {
        let (first, rest) = match self {
            Self::Full(chunk) => (Some(chunk), None),
            Self::Segments { first, rest } => (first.as_ref(), Some(rest)),
            Self::Stream(_) => return None,
        };
        Some(
            first
                .into_iter()
                .map(|chunk| chunk.as_ref())
                .chain(rest.into_iter().flat_map(IntoChunks::slices)),
        )
    }

    /// The exact number of bytes remaining, when known.
    pub fn remaining(&self) -> Option<u64> {
        match self {
            Self::Full(b) => Some(b.len() as u64),
            Self::Segments { first, rest } => {
                Some((first.as_ref().map_or(0, |chunk| chunk.len()) + rest.remaining()) as u64)
            }
            Self::Stream(s) => s.remaining(),
        }
    }
    /// Whether the data has ended.
    pub fn is_end_stream(&self) -> bool {
        match self {
            Self::Full(b) => b.is_empty(),
            Self::Segments { first, rest } => first.is_none() && rest.remaining() == 0,
            Self::Stream(s) => s.is_end_stream(),
        }
    }
    /// Trailing fields after data has ended.
    pub fn take_trailers(&mut self) -> Option<Fields> {
        match self {
            Self::Full(_) | Self::Segments { .. } => None,
            Self::Stream(s) => s.as_mut().take_trailers(),
        }
    }
    /// The bytes a body held in full keeps allocated, which
    /// [`admit`](Self::admit) charges at most; none for a stream.
    pub(super) fn capacity(&self) -> usize {
        match self {
            Self::Full(b) => b.capacity(),
            Self::Segments { first, rest } => {
                first.as_ref().map_or(0, Chunk::capacity) + rest.charged()
            }
            Self::Stream(_) => 0,
        }
    }
    pub(crate) fn admit(&mut self, budget: &Budget) -> bool {
        match self {
            Self::Full(b) => b.repay(budget),
            Self::Segments { first, rest } => {
                first.as_mut().is_none_or(|chunk| chunk.repay(budget)) && rest.transfer(budget)
            }
            Self::Stream(_) => true,
        }
    }
}
impl Default for Body {
    fn default() -> Self {
        Self::empty()
    }
}
impl std::fmt::Debug for Body {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Full(b) => write!(f, "Body({} bytes)", b.len()),
            Self::Segments { .. } => {
                write!(f, "Body({} bytes in segments)", self.remaining().unwrap())
            }
            Self::Stream(_) => f.write_str("Body(stream)"),
        }
    }
}
impl From<Chunk> for Body {
    fn from(bytes: Chunk) -> Self {
        Self::Full(bytes)
    }
}
impl From<Vec<u8>> for Body {
    fn from(bytes: Vec<u8>) -> Self {
        if bytes.is_empty() {
            Self::empty()
        } else {
            Self::Full(Chunk::unpaid(bytes))
        }
    }
}
impl From<String> for Body {
    fn from(s: String) -> Self {
        Self::from(s.into_bytes())
    }
}
impl From<&'static str> for Body {
    fn from(s: &'static str) -> Self {
        Self::from(s.as_bytes().to_vec())
    }
}
impl From<bytes::Bytes> for Body {
    fn from(b: bytes::Bytes) -> Self {
        Self::from(b.to_vec())
    }
}

#[derive(Audit)]
struct Prefixed {
    first: Option<Result<Chunk, Error>>,
    rest: Body,
    trailers: Option<Fields>,
}
impl BodyStream for Prefixed {
    fn remaining(&self) -> Option<u64> {
        self.rest.remaining()?.checked_add(
            self.first
                .as_ref()
                .and_then(|v| v.as_ref().ok())
                .map_or(0, |b| b.len() as u64),
        )
    }
    fn is_end_stream(&self) -> bool {
        self.first.is_none() && self.trailers.is_none() && self.rest.is_end_stream()
    }
    fn take_trailers(self: Pin<&mut Self>) -> Option<Fields> {
        let this = self.get_mut();
        this.trailers.take().or_else(|| this.rest.take_trailers())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::{Budget, Pool};

    #[test]
    fn coalescing_reserves_the_copy_without_consuming_the_received_body() {
        let storage = Budget::new(4096);
        let mut segments = ChargedSegments::new(&storage, 1024).first(256);
        assert!(segments.append(&[1; 256]));
        assert!(segments.append(&[2; 256]));
        let body = Body::from_segments(segments);
        assert!(body.bytes().is_none());
        let length = body.remaining().unwrap() as usize;
        let held = storage.used();
        for room in [length - 1, length] {
            let copy_budget = Budget::new(room);
            let copy = body.coalesce(&copy_budget);
            assert_eq!(copy.is_some(), room >= length);
            assert_eq!(storage.used(), held);
            assert_eq!(
                body.slices().unwrap().map(<[u8]>::len).sum::<usize>(),
                length
            );
            if let Some(copy) = copy {
                assert_eq!(copy.len(), length);
                assert_eq!(copy_budget.used(), copy.capacity());
                drop(copy);
            }
            assert_eq!(copy_budget.used(), 0);
        }
        drop(body);
        assert_eq!(storage.used(), 0);
    }

    #[test]
    fn full_body_keeps_the_pool_block_and_its_charge() {
        let budget = Budget::new(4096);
        let pool = Pool::new(&budget, 512, 2);
        let mut block = pool.take(&budget, 64).unwrap();
        block.extend_within(b"owned body").unwrap();
        let address = block.as_ptr();
        let body = Body::from(block);
        let bytes = body.bytes().unwrap();
        assert_eq!(bytes.as_ptr(), address);
        assert_eq!(&bytes[..], b"owned body");
        drop(body);
        assert!(pool.free() == 0);
        assert!(budget.used() >= pool.slot());
        drop(bytes);
        assert!(pool.free() > 0);
    }

}
