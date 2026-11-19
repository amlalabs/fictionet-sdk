//! What the `against` benchmark shares: [`Padded`] messages and, when
//! build.rs finds Linux's and DPDK's original C (`FICTIONET_BENCH_CSRC`),
//! safe calls into it.

#[cfg(fictionet_bench_c)]
mod c;
#[cfg(fictionet_bench_c)]
pub use c::*;

/// A message inside a buffer with at least 8 bytes before and after it:
/// as cheap to pass as the slice itself.
#[derive(Clone, Copy, Debug)]
pub struct Padded<'a> {
    bytes: &'a [u8],
}
impl<'a> Padded<'a> {
    /// The `len` bytes of `buffer` from `start`, or `None` when fewer than 8
    /// bytes of `buffer` lie on either side of them.
    #[must_use]
    pub fn new(buffer: &'a [u8], start: usize, len: usize) -> Option<Self> {
        let end = start.checked_add(len)?;
        if start < 8 || end.checked_add(8)? > buffer.len() {
            return None;
        }
        Some(Self {
            bytes: &buffer[start..end],
        })
    }

    /// The message's bytes.
    #[must_use]
    pub const fn bytes(self) -> &'a [u8] {
        self.bytes
    }
}
