//! Values transferred across machine sides.

/// Stream data and the two ways a stream can end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bytes<B> {
    /// Bytes owned by the receiver, which keeps any unconsumed remainder.
    Data(B),
    /// An orderly end. Nothing follows.
    End,
    /// An abrupt end. Nothing follows and bytes may be missing.
    Reset,
}
