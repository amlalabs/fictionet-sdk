/// Why a cryptographic operation failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// An input or output buffer has the wrong length, or a length is out of
    /// the range the algorithm allows.
    Length,
    /// A key could not be decoded, or is not acceptable (an RSA modulus
    /// under 2048 bits, say).
    Key,
    /// An AEAD tag did not authenticate the ciphertext.
    Tag,
    /// A peer's key share could not be decoded, or gave a shared secret that
    /// must be refused.
    Share,
    /// A signature could not be decoded, made or verified.
    Signature,
}
