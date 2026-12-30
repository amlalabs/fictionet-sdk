//! The octets the engine passes around: a range of a shared buffer.

use std::sync::Arc;

use fictionet_codec::parse::Span;
use fictionet_engine_ssh::Bytes;

#[derive(Clone)]
pub struct Buf {
    data: Arc<[u8]>,
    start: usize,
    end: usize,
}

impl Buf {
    pub fn new(octets: &[u8]) -> Self {
        Self {
            data: Arc::from(octets),
            start: 0,
            end: octets.len(),
        }
    }

    /// What `span` covers.
    pub fn at(&self, span: Span) -> Self {
        self.part(span.start, span.end)
    }

    /// The names of the name-list that `span` covers.
    pub fn names(&self, span: Span) -> Vec<Self> {
        let list = self.at(span);
        list.as_ref()
            .split(|&octet| octet == b',')
            .filter(|name| !name.is_empty())
            .map(Self::new)
            .collect()
    }
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.data[self.start..self.end]
    }
}

impl Bytes for Buf {
    fn empty() -> Self {
        Self::new(&[])
    }

    fn part(&self, start: usize, until: usize) -> Self {
        Self {
            data: Arc::clone(&self.data),
            start: self.start + start,
            end: self.start + until,
        }
    }
}
