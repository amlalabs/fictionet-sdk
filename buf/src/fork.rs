//! Forking: copying a value into a world that then goes its own way.

use std::collections::{BTreeMap, BTreeSet, LinkedList, VecDeque};
use std::marker::PhantomData;
use std::ops::{ControlFlow, Range, RangeInclusive};
use std::task::Poll;

use crate::Budget;

/// A value that can be copied into a fork of the world it is part of. The
/// fork and the original go on separately: nothing one of them does is
/// seen by the other.
///
/// The contract every `Fork` keeps, derived or written by hand: from the
/// moment of the fork on, the fork behaves as the original would have,
/// under the same calls. That covers two things. The fork has the same
/// contents, in the same order. And a type that has a capacity forks with
/// the same capacity, so it grows at the same calls as the original, and
/// a charge for its room sees the same bytes. It does not cover how the
/// storage is laid out: the ring of a `VecDeque` may start at another
/// place, and a B-tree may hold its nodes differently and allocate at
/// other calls.
///
/// A fork is taken of the whole world at once, together with the arenas
/// its ids point into. An [`Id`](crate::Id) forks to itself, and names the
/// forked value in the forked [`Arena`](crate::Arena).
///
/// `Fork` is not `Clone`, and there is no `Fork` for every `Clone` type.
/// `Clone` on a handle, such as a [`Budget`](crate::Budget), a
/// [`Pool`](crate::Pool) or an `Arc` around state that changes, makes
/// another handle to the same thing, and a fork must make a separate
/// thing. And a [`Charge`](crate::Charge) is a claim on a budget, which
/// ordinary code must not copy. So `Fork` is implemented only where a fork
/// is a correct copy, and a type without it does not compile where a fork
/// needs it.
///
/// Plain data has it, through the same list that gives it
/// [`Audit`](crate::Audit). Types made to be shared between threads, such
/// as atomics and locks, do not: a world steps on one thread, and state
/// that holds one is shared state. Cells do not either: world state
/// changes only through the `&mut` its holder is given, never behind a
/// shared reference.
///
/// The standard containers fork their items, keeping their order. A
/// `Vec`, a `VecDeque` and a `String` fork into storage with the
/// original's capacity. A `LinkedList`, a `BTreeMap` and a `BTreeSet`
/// have no capacity to keep. Hash maps and sets have no `Fork`: a map
/// built from the forked entries need not iterate in the same order as
/// the original, since the order depends on the table's history, so a
/// fork and a straight run could part. World state keeps its tables in an
/// [`Arena`](crate::Arena) or a [`Table`](crate::Table). Binary heaps have
/// none only because nothing has needed one yet.
///
/// [`Seq`](crate::Seq), [`Fifo`](crate::Fifo) and
/// [`Table`](crate::Table) fork as what they wrap: in a normal build a
/// `Seq` and a `Fifo` keep their capacity, as a `Vec` and a `VecDeque` do,
/// and a `Table` has none to keep, as a `BTreeMap` has none. Under Kani
/// each is a fixed array, and its fork is the same array.
///
/// # The derive
///
/// `#[derive(Fork)]` forks each field of a struct, or each field of the
/// variant an enum holds. A field whose type names one of the type's
/// generic parameters adds a bound that its type is `Fork`, as
/// `#[derive(Audit)]` does.
///
/// An `Arc` around something that is never written, such as a
/// certificate, a config or a zone, is the one thing a fork shares with
/// its original. Mark the field `#[fork(share)]`, and the fork gets a
/// clone of the pointer:
///
/// ```
/// use std::sync::Arc;
/// use fictionet_buf::Fork;
///
/// #[derive(Fork)]
/// struct Zone {
///     #[fork(share)]
///     records: Arc<Vec<String>>,
///     queries: u64,
/// }
///
/// let zone = Zone { records: Arc::new(vec!["a".into()]), queries: 0 };
/// assert!(Arc::ptr_eq(&zone.records, &zone.fork().records));
/// ```
///
/// The attribute is a promise that what the `Arc` points to is never
/// written, through a lock, a cell or anything else, since both forks
/// would then see the write. The compiler cannot check that promise, so
/// the mark is allowed only on a field that is itself an `Arc`. The
/// derive sees only how the field's type is written, not what it names:
/// it accepts a path that ends in `Arc` with one type argument, such as
/// `Arc<T>` or `std::sync::Arc<T>`, and refuses anything else, an alias
/// for an `Arc` included. A type that is written that way but is not
/// std's `Arc` fails to compile at the clone of the pointer the derive
/// writes. So a field marked `#[fork(share)]` that is not an `Arc` does
/// not compile:
///
/// ```compile_fail
/// use fictionet_buf::Fork;
///
/// #[derive(Fork)]
/// struct Zone {
///     #[fork(share)]
///     records: Vec<String>,
///     queries: u64,
/// }
/// ```
///
/// An `Arc` field without the attribute does not compile either. `Arc`
/// has no `Fork`: cloning the pointer would share state two forks could
/// then both write, and copying what it points to would split one shared
/// value into two inside a single fork. Either the value is never
/// written, and the field says so with `#[fork(share)]`, or it is state,
/// and it belongs in the world by value or in an arena by id. A field
/// written as an `Arc` gets an error from the derive that says this; one
/// written through an alias fails where the derive asks for its `Fork`:
///
/// ```compile_fail
/// use std::sync::Arc;
/// use fictionet_buf::Fork;
///
/// #[derive(Fork)]
/// struct Zone {
///     records: Arc<Vec<String>>,
///     queries: u64,
/// }
/// ```
///
/// `#[fork(..)]` goes on a field, and `share` is the one thing it takes.
/// Written above a struct, an enum or a variant, it is an error, since it
/// would mean nothing there:
///
/// ```compile_fail
/// use fictionet_buf::Fork;
///
/// #[derive(Fork)]
/// #[fork(share)]
/// struct Zone {
///     queries: u64,
/// }
/// ```
///
/// ```compile_fail
/// use fictionet_buf::Fork;
///
/// #[derive(Fork)]
/// enum Zone {
///     #[fork(share)]
///     Loaded(Vec<String>),
///     Empty,
/// }
/// ```
///
/// And so is anything but `share` on a field:
///
/// ```compile_fail
/// use fictionet_buf::Fork;
///
/// #[derive(Fork)]
/// struct Zone {
///     #[fork(skip)]
///     queries: u64,
/// }
/// ```
pub trait Fork: Sized {
    /// A copy of this value for a fork of its world.
    fn fork(&self) -> Self;

    /// A copy of this value for a fork of its world, as part of a holder
    /// whose own budget in the fork is `budget`: a proc that pays for what
    /// its stack keeps forks the stack this way, with the fork's budget.
    /// A [`Chunk`](crate::Chunk) forks only this way, since what pays for
    /// its copy is the holder's budget in the fork, which the chunk cannot
    /// name itself. So any value that holds a chunk, directly or through a
    /// field or a container, forwards `fork_into` with the same budget to
    /// what it holds. The derive and the standard containers do; a hand
    /// written `Fork` for a holder of chunks must write it too. A value
    /// that holds no chunk forks as [`fork`](Self::fork) does.
    fn fork_into(&self, budget: &Budget) -> Self {
        let _ = budget;
        self.fork()
    }
}

/// What `#[fork(share)]` writes for a field: a clone of the pointer. It takes
/// only std's `Arc`, so a field of another type written as `Arc<..>` does not
/// compile, and the crate that derives need not name `Arc` itself.
#[doc(hidden)]
pub fn share<T: ?Sized>(shared: &std::sync::Arc<T>) -> std::sync::Arc<T> {
    std::sync::Arc::clone(shared)
}

impl<T: ?Sized> Fork for PhantomData<T> {
    fn fork(&self) -> PhantomData<T> {
        PhantomData
    }
}

/// A `'static` string is never written, so its fork is the same reference.
impl Fork for &'static str {
    fn fork(&self) -> &'static str {
        self
    }
}

/// A `'static` run of bytes is never written either. Other `'static`
/// references have no `Fork`: one to a lock or a cell is shared state.
impl Fork for &'static [u8] {
    fn fork(&self) -> &'static [u8] {
        self
    }
}

/// The containers below fork their items with [`Fork::fork`], or with
/// [`Fork::fork_into`] and the same budget when they are forked that way.
impl<T: Fork> Fork for Box<T> {
    fn fork(&self) -> Box<T> {
        Box::new((**self).fork())
    }
    fn fork_into(&self, budget: &Budget) -> Box<T> {
        Box::new((**self).fork_into(budget))
    }
}

impl<T: Fork> Fork for Option<T> {
    fn fork(&self) -> Option<T> {
        self.as_ref().map(Fork::fork)
    }
    fn fork_into(&self, budget: &Budget) -> Option<T> {
        self.as_ref().map(|value| value.fork_into(budget))
    }
}

impl<T: Fork, E: Fork> Fork for Result<T, E> {
    fn fork(&self) -> Result<T, E> {
        match self {
            Ok(value) => Ok(value.fork()),
            Err(error) => Err(error.fork()),
        }
    }
    fn fork_into(&self, budget: &Budget) -> Result<T, E> {
        match self {
            Ok(value) => Ok(value.fork_into(budget)),
            Err(error) => Err(error.fork_into(budget)),
        }
    }
}

impl<B: Fork, C: Fork> Fork for ControlFlow<B, C> {
    fn fork(&self) -> ControlFlow<B, C> {
        match self {
            ControlFlow::Continue(value) => ControlFlow::Continue(value.fork()),
            ControlFlow::Break(value) => ControlFlow::Break(value.fork()),
        }
    }
    fn fork_into(&self, budget: &Budget) -> ControlFlow<B, C> {
        match self {
            ControlFlow::Continue(value) => ControlFlow::Continue(value.fork_into(budget)),
            ControlFlow::Break(value) => ControlFlow::Break(value.fork_into(budget)),
        }
    }
}

impl<T: Fork> Fork for Poll<T> {
    fn fork(&self) -> Poll<T> {
        match self {
            Poll::Ready(value) => Poll::Ready(value.fork()),
            Poll::Pending => Poll::Pending,
        }
    }
    fn fork_into(&self, budget: &Budget) -> Poll<T> {
        match self {
            Poll::Ready(value) => Poll::Ready(value.fork_into(budget)),
            Poll::Pending => Poll::Pending,
        }
    }
}

impl<T: Fork> Fork for Range<T> {
    fn fork(&self) -> Range<T> {
        self.start.fork()..self.end.fork()
    }
}

/// An inclusive range also keeps whether it has been run to its end, which
/// rebuilding it from its bounds would lose, so it is copied whole. Its
/// bounds are plain values.
impl<T: Fork + Copy> Fork for RangeInclusive<T> {
    fn fork(&self) -> RangeInclusive<T> {
        self.clone()
    }
}

impl<T: Fork> Fork for std::cmp::Reverse<T> {
    fn fork(&self) -> std::cmp::Reverse<T> {
        std::cmp::Reverse(self.0.fork())
    }
}

impl<T: Fork> Fork for std::num::Wrapping<T> {
    fn fork(&self) -> std::num::Wrapping<T> {
        std::num::Wrapping(self.0.fork())
    }
}

impl<T: Fork, const N: usize> Fork for [T; N] {
    fn fork(&self) -> [T; N] {
        std::array::from_fn(|i| self[i].fork())
    }
    fn fork_into(&self, budget: &Budget) -> [T; N] {
        std::array::from_fn(|i| self[i].fork_into(budget))
    }
}

/// Containers whose items are forked one by one, in order.
macro_rules! items {
    ($([$($params:tt)*] $ty:ty),* $(,)?) => {
        $(impl<$($params)*> Fork for $ty {
            fn fork(&self) -> $ty {
                self.iter().map(Fork::fork).collect()
            }
            fn fork_into(&self, budget: &Budget) -> $ty {
                self.iter().map(|item| item.fork_into(budget)).collect()
            }
        })*
    };
}

items!(
    [T: Fork] LinkedList<T>,
    [T: Fork + Ord] BTreeSet<T>,
);

/// Containers with room beyond their length fork into storage with the
/// same capacity, so the fork grows when the original would.
macro_rules! with_room {
    ($([$($params:tt)*] $ty:ty),* $(,)?) => {
        $(impl<$($params)*> Fork for $ty {
            fn fork(&self) -> $ty {
                let mut forked = <$ty>::with_capacity(self.capacity());
                forked.extend(self.iter().map(Fork::fork));
                forked
            }
            fn fork_into(&self, budget: &Budget) -> $ty {
                let mut forked = <$ty>::with_capacity(self.capacity());
                forked.extend(self.iter().map(|item| item.fork_into(budget)));
                forked
            }
        })*
    };
}

with_room!(
    [T: Fork] Vec<T>,
    [T: Fork] VecDeque<T>,
);

impl<K: Fork + Ord, V: Fork> Fork for BTreeMap<K, V> {
    fn fork(&self) -> BTreeMap<K, V> {
        self.iter()
            .map(|(key, value)| (key.fork(), value.fork()))
            .collect()
    }
    fn fork_into(&self, budget: &Budget) -> BTreeMap<K, V> {
        self.iter()
            .map(|(key, value)| (key.fork(), value.fork_into(budget)))
            .collect()
    }
}

/// Tuples fork each part.
macro_rules! tuples {
    ($(($($name:ident),+)),* $(,)?) => {
        $(impl<$($name: Fork),+> Fork for ($($name,)+) {
            #[allow(non_snake_case)]
            fn fork(&self) -> ($($name,)+) {
                let ($($name,)+) = self;
                ($($name.fork(),)+)
            }
            #[allow(non_snake_case)]
            fn fork_into(&self, budget: &Budget) -> ($($name,)+) {
                let ($($name,)+) = self;
                ($($name.fork_into(budget),)+)
            }
        })*
    };
}

tuples!(
    (A),
    (A, B),
    (A, B, C),
    (A, B, C, D),
    (A, B, C, D, E),
    (A, B, C, D, E, F),
    (A, B, C, D, E, F, G),
    (A, B, C, D, E, F, G, H),
);

#[cfg(test)]
mod tests;
