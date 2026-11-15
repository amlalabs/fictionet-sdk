//! Values transferred across machine sides.

/// Data or a fact, in the order the giver observed them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rise<T, F> {
    /// Data owned by the receiver.
    Item(T),
    /// A fact, accepted even when the receiver takes no data.
    Fact(F),
}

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
