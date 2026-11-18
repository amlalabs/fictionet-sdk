//! The caller's buffers. The engine never copies a received packet: it hands
//! out ranges of the buffers it was given (`Held`). Where it must make octets
//! of its own (a reassembled datagram), it asks the caller's buffer type for
//! a draft, fills it in place, and seals it into a buffer.

/// Owned octets of the caller's type, cheap to clone (a shared handle).
///
/// The supply is trusted and never fails. Its law, assumed by the proofs:
/// `draft(n)` holds `n` zero octets; `write(d, at, bytes)` sets the octets of
/// `d` from `at` to those of `bytes` and changes no other, writing nothing
/// past the end of `d`; `seal(d)` is a buffer holding exactly the octets of `d`.
pub trait Buffer: AsRef<[u8]> + Clone {
    /// A buffer being filled.
    type Draft;
    /// A draft of `len` zero octets.
    fn draft(len: usize) -> Self::Draft;
    /// Writes `bytes` into `draft` from `at`.
    fn write(draft: &mut Self::Draft, at: usize, bytes: &[u8]);
    /// The finished buffer.
    fn seal(draft: Self::Draft) -> Self;
}
