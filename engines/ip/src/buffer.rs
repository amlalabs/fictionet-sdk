//! The caller's buffers. The engine never copies a received packet: it hands
//! out ranges of the buffers it was given (`Held`). Where it must make octets
//! of its own (a reassembled datagram), it asks the caller's buffer type for
//! a draft, fills it in place, and seals it into a buffer.

/// Owned octets of the caller's type, cheap to clone (a shared handle).
///
/// The supply is trusted and never fails for the sizes the engine asks for,
/// at most 2^32 - 1 octets: an ICMPv6 Echo Reply handed back up refused
/// (no route) carries the whole data of its request (RFC 4443 4.2), and a
/// request carried in a jumbogram holds up to 2^32 - 1 octets after its
/// IPv6 header (RFC 2675). Every other draft is at most 65575 octets (a
/// reassembled IPv6 packet, RFC 8200 4.5). Its law,
/// assumed by the proofs (`BufferLaws`): `draft(n)` holds `n` zero octets for
/// those sizes; `write(d, at, bytes)` sets the octets of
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
