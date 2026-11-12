//! What a value holds of each budget, found by visiting it.

use std::borrow::Cow;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, LinkedList, VecDeque};
use std::marker::PhantomData;
use std::ops::{Deref, Range, RangeInclusive};
use std::pin::Pin;
use std::rc::Rc;
use std::sync::{Arc, Mutex, OnceLock, RwLock, Weak};
use std::task::Poll;

use crate::budget::{Budget, Charge, Refusals, Starved, Waiter};

/// A value that can say what it holds of each budget: every [`Charge`] it
/// holds, every backing its [`Chunk`](crate::Chunk)s keep alive, and the
/// bytes it took from a budget and counts itself.
///
/// The audit checks the one fact budgets rest on: a budget counts exactly
/// the bytes its holders hold. Visit a stack, or everything that charges a
/// budget, into one [`Held`], and the budget's count must equal what the
/// visit found ([`Held::accounts_for`]). A charge that something lost, by
/// forgetting it or by keeping it where the audit cannot reach, leaves the
/// budget counting more than its holders hold, and the check names how
/// much.
///
/// `#[derive(Audit)]` visits every field. Plain data, which holds nothing,
/// and the standard containers, which hold what their items hold, have it
/// here. An [`Arc`] or [`Rc`] is visited once however many hold it, since
/// what it points to is held once.
pub trait Audit {
    /// Adds what this value holds to `held`.
    fn audit(&self, held: &mut Held);
}

/// What one visit found held: the bytes of each budget reached, and the
/// shared allocations already visited, so a backing that many pieces share
/// is counted once.
///
/// A visit is one pass over values that all live while it lasts: a shared
/// allocation is known by its address, which a freed one may give to a new
/// one. A holder that audits again and again [clears](Self::clear) one and
/// visits into it, so that after the first visits an audit allocates
/// nothing, and does not change what a test that counts allocations sees.
#[derive(Default)]
pub struct Held {
    budgets: Vec<(Budget, usize)>,
    seen: HashSet<usize>,
    unseen: Vec<&'static str>,
}

impl std::fmt::Debug for Held {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list()
            .entries(self.budgets.iter().map(|(budget, held)| (budget, held)))
            .finish()
    }
}

impl Held {
    /// Nothing found yet.
    pub fn new() -> Held {
        Held::default()
    }

    /// Forgets what was found, keeping the room it was found in.
    pub fn clear(&mut self) {
        self.budgets.clear();
        self.seen.clear();
        self.unseen.clear();
    }

    /// A charge, held.
    pub fn charge(&mut self, charge: &Charge) {
        self.taken(charge.budget(), charge.bytes());
    }

    /// Bytes a holder took with [`Budget::take`] and keeps count of itself,
    /// as a library's buffers do.
    pub fn taken(&mut self, budget: &Budget, bytes: usize) {
        match self.budgets.iter_mut().find(|(b, _)| b.same(budget)) {
            Some((_, held)) => *held += bytes,
            None => self.budgets.push((budget.clone(), bytes)),
        }
    }

    /// Whether this visit reaches `shared` for the first time. What it
    /// points to is visited only then.
    pub fn first<T: ?Sized>(&mut self, shared: *const T) -> bool {
        self.seen.insert(shared.cast::<()>().addr())
    }

    /// A holder of type `T` whose charges the audit cannot visit yet, such
    /// as a library that keeps them in state of its own. Its charges stay
    /// counted by their budget and missing from the visit, so a check that
    /// reaches one fails unless it holds none, and the failure names it.
    pub fn unseen<T: ?Sized>(&mut self) {
        let name = std::any::type_name::<T>();
        if !self.unseen.contains(&name) {
            self.unseen.push(name);
        }
    }

    /// The bytes of `budget` found held.
    pub fn of(&self, budget: &Budget) -> usize {
        self.budgets
            .iter()
            .find(|(b, _)| b.same(budget))
            .map_or(0, |(_, held)| *held)
    }

    /// Every budget found, with the bytes of it held.
    pub fn budgets(&self) -> impl Iterator<Item = (&Budget, usize)> {
        self.budgets.iter().map(|(budget, held)| (budget, *held))
    }

    /// Whether `budget` counts exactly what was found held of it.
    pub fn accounts_for(&self, budget: &Budget) -> Result<(), Unaccounted> {
        let (counted, held) = (budget.used(), self.of(budget));
        if counted == held {
            Ok(())
        } else {
            Err(Unaccounted {
                counted,
                held,
                unseen: self.unseen.clone(),
            })
        }
    }
}

/// A budget whose count is not what its holders hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unaccounted {
    /// The bytes the budget counts.
    pub counted: usize,
    /// The bytes the audit found held of it.
    pub held: usize,
    /// The holders reached whose charges the audit cannot visit.
    pub unseen: Vec<&'static str>,
}

impl std::fmt::Display for Unaccounted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (counted, held) = (self.counted, self.held);
        if counted > held {
            write!(
                f,
                "{} bytes leaked: the budget counts {counted} bytes, and what holds \
                 its charges holds {held}",
                counted - held
            )
        } else {
            write!(
                f,
                "{} bytes held twice or never charged: the budget counts {counted} \
                 bytes, and what holds its charges holds {held}",
                held - counted
            )
        }?;
        if !self.unseen.is_empty() {
            write!(f, "; the audit cannot see into {}", self.unseen.join(", "))?;
        }
        Ok(())
    }
}

impl std::error::Error for Unaccounted {}

impl Audit for Charge {
    fn audit(&self, held: &mut Held) {
        held.charge(self);
    }
}

/// A handle on a budget holds none of its bytes.
impl Audit for Budget {
    fn audit(&self, _: &mut Held) {}
}

/// Types that hold no charge.
macro_rules! plain {
    ($($ty:ty),* $(,)?) => {
        $(impl Audit for $ty {
            fn audit(&self, _: &mut Held) {}
        })*
    };
}

plain!(
    (),
    bool,
    char,
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    i8,
    i16,
    i32,
    i64,
    i128,
    isize,
    f32,
    f64,
    str,
    String,
    std::num::NonZeroU8,
    std::num::NonZeroU16,
    std::num::NonZeroU32,
    std::num::NonZeroU64,
    std::num::NonZeroUsize,
    std::sync::atomic::AtomicBool,
    std::sync::atomic::AtomicU8,
    std::sync::atomic::AtomicU16,
    std::sync::atomic::AtomicU32,
    std::sync::atomic::AtomicU64,
    std::sync::atomic::AtomicUsize,
    std::sync::atomic::AtomicI64,
    std::cmp::Ordering,
    std::convert::Infallible,
    std::time::Duration,
    std::time::Instant,
    std::time::SystemTime,
    std::net::IpAddr,
    std::net::Ipv4Addr,
    std::net::Ipv6Addr,
    std::net::SocketAddr,
    std::net::SocketAddrV4,
    std::net::SocketAddrV6,
    std::path::PathBuf,
    std::any::TypeId,
    std::task::Waker,
    std::panic::Location<'static>,
    Refusals,
    Starved,
    Waiter,
);

impl<T: ?Sized> Audit for PhantomData<T> {
    fn audit(&self, _: &mut Held) {}
}

/// A weak pointer holds nothing: what it points to is held by its strong
/// owners.
impl<T: ?Sized> Audit for Weak<T> {
    fn audit(&self, _: &mut Held) {}
}

impl<T: Audit + ?Sized> Audit for &T {
    fn audit(&self, held: &mut Held) {
        (**self).audit(held);
    }
}

impl<T: Audit + ?Sized> Audit for &mut T {
    fn audit(&self, held: &mut Held) {
        (**self).audit(held);
    }
}

impl<T: Audit + ?Sized> Audit for Box<T> {
    fn audit(&self, held: &mut Held) {
        (**self).audit(held);
    }
}

/// What an `Arc` points to is visited once in a pass, by the first holder
/// the pass reaches.
impl<T: Audit + ?Sized> Audit for Arc<T> {
    fn audit(&self, held: &mut Held) {
        if held.first(Arc::as_ptr(self)) {
            (**self).audit(held);
        }
    }
}

/// What an `Rc` points to is visited once in a pass, as an `Arc`'s is.
impl<T: Audit + ?Sized> Audit for Rc<T> {
    fn audit(&self, held: &mut Held) {
        if held.first(Rc::as_ptr(self)) {
            (**self).audit(held);
        }
    }
}

impl<P: Deref<Target: Audit>> Audit for Pin<P> {
    fn audit(&self, held: &mut Held) {
        self.as_ref().get_ref().audit(held);
    }
}

impl<B: Audit + ToOwned + ?Sized> Audit for Cow<'_, B> {
    fn audit(&self, held: &mut Held) {
        (**self).audit(held);
    }
}

/// A lock is taken to visit what it guards. A poisoned one is visited all
/// the same: what it guards still holds what it holds.
impl<T: Audit + ?Sized> Audit for Mutex<T> {
    fn audit(&self, held: &mut Held) {
        self.lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .audit(held);
    }
}

impl<T: Audit + ?Sized> Audit for RwLock<T> {
    fn audit(&self, held: &mut Held) {
        self.read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .audit(held);
    }
}

impl<T: Audit + ?Sized> Audit for RefCell<T> {
    fn audit(&self, held: &mut Held) {
        self.borrow().audit(held);
    }
}

impl<T: Audit + Copy> Audit for Cell<T> {
    fn audit(&self, held: &mut Held) {
        self.get().audit(held);
    }
}

impl<T: Audit> Audit for OnceLock<T> {
    fn audit(&self, held: &mut Held) {
        self.get().audit(held);
    }
}

impl<T: Audit> Audit for OnceCell<T> {
    fn audit(&self, held: &mut Held) {
        self.get().audit(held);
    }
}

impl<T: Audit> Audit for Option<T> {
    fn audit(&self, held: &mut Held) {
        if let Some(value) = self {
            value.audit(held);
        }
    }
}

impl<T: Audit, E: Audit> Audit for Result<T, E> {
    fn audit(&self, held: &mut Held) {
        match self {
            Ok(value) => value.audit(held),
            Err(error) => error.audit(held),
        }
    }
}

impl<T: Audit> Audit for Poll<T> {
    fn audit(&self, held: &mut Held) {
        if let Poll::Ready(value) = self {
            value.audit(held);
        }
    }
}

impl<T: Audit> Audit for Range<T> {
    fn audit(&self, held: &mut Held) {
        self.start.audit(held);
        self.end.audit(held);
    }
}

impl<T: Audit> Audit for RangeInclusive<T> {
    fn audit(&self, held: &mut Held) {
        self.start().audit(held);
        self.end().audit(held);
    }
}

impl<T: Audit> Audit for std::cmp::Reverse<T> {
    fn audit(&self, held: &mut Held) {
        self.0.audit(held);
    }
}

impl<T: Audit> Audit for std::num::Wrapping<T> {
    fn audit(&self, held: &mut Held) {
        self.0.audit(held);
    }
}

/// Containers hold what their items hold.
macro_rules! items {
    ($([$($params:tt)*] $ty:ty),* $(,)?) => {
        $(impl<$($params)*> Audit for $ty {
            fn audit(&self, held: &mut Held) {
                for item in self {
                    item.audit(held);
                }
            }
        })*
    };
}

items!(
    [T: Audit] [T],
    [T: Audit, const N: usize] [T; N],
    [T: Audit] Vec<T>,
    [T: Audit] VecDeque<T>,
    [T: Audit] LinkedList<T>,
    [T: Audit] BinaryHeap<T>,
    [T: Audit] BTreeSet<T>,
    [T: Audit, S] HashSet<T, S>,
);

impl<K: Audit, V: Audit> Audit for BTreeMap<K, V> {
    fn audit(&self, held: &mut Held) {
        for (key, value) in self {
            key.audit(held);
            value.audit(held);
        }
    }
}

impl<K: Audit, V: Audit, S> Audit for HashMap<K, V, S> {
    fn audit(&self, held: &mut Held) {
        for (key, value) in self {
            key.audit(held);
            value.audit(held);
        }
    }
}

/// Tuples hold what their parts hold.
macro_rules! tuples {
    ($(($($name:ident),+)),* $(,)?) => {
        $(impl<$($name: Audit),+> Audit for ($($name,)+) {
            #[allow(non_snake_case)]
            fn audit(&self, held: &mut Held) {
                let ($($name,)+) = self;
                $($name.audit(held);)+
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
