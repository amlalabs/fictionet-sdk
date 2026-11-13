//! What the indexed containers share in both forms: [`Keys`], by which a
//! value says the keys it is found under. An
//! [`IndexedArena`](super::IndexedArena) or
//! [`IndexedTable`](super::IndexedTable) answers which values name a key,
//! and which pair of key and value comes first, from those keys alone, so
//! code that uses one keeps each fact once, in the value, and never keeps
//! a second table in step with it.
//!
//! The tree form, in `grown/indexed.rs`, keeps a set of (key, id) pairs
//! beside the values and puts it right on every insert, remove, change,
//! fork and renumbering. The scan form, in `fixed/indexed.rs`, keeps the
//! values alone and finds each answer by a scan of them. `store.rs` picks
//! one, by the switch it uses for the other containers.

/// The keys a value is found under in an indexed container. They are read
/// from the value alone, so they change only when the value does. A value
/// may name no key, or several; a key it names twice finds it once.
pub trait Keys {
    /// What a value is found by, in order.
    type Key: Ord + Copy;

    /// The places a value's keys sit in, each holding a key or none, such
    /// as an array of options: plain data, so the tree form holds them
    /// from before a change and compares them with after it at the cost of
    /// a comparison of the array.
    type Keys: Copy + Eq + IntoIterator<Item = Option<Self::Key>>;

    /// The keys the value names now.
    fn keys(&self) -> Self::Keys;
}

#[cfg(test)]
mod tests;
