//! What a value holds on the heap, and the most a parsed value can hold.
//!
//! A layer charges its budget before it allocates (rule 9 of
//! [`layer`](fictionet::stdlib::layer)). For a value parsed from the wire
//! the allocation happens inside the parse, so the charge must come
//! before it, from a bound on what the value can hold, and the bound
//! belongs to the type: [`HeapBound`] states it next to the type, and
//! [`Heap`] measures what a built value holds, so the charge can shrink to
//! it. [`parse_paid`] does both: the bound before the parse, the measure
//! after it.
//!
//! The measure is the capacities of what a value owns, recursively: a
//! `String` or a `Vec<u8>` holds its capacity, a `Vec<T>` its places and
//! what each item holds, a `Box<T>` the `T` and what it holds. Scalars,
//! arrays of them hold nothing; a borrowed value has no measure of its
//! own, since its owner holds what it points to. A struct sums its
//! fields with [`heap_of!`](fictionet::heap_of), which names every field,
//! so a field added later and left out does not compile.

use std::collections::VecDeque;

use fictionet::stdlib::layer::{Budget, Owned};

/// What a value holds on the heap: the capacities of what it owns,
/// recursively, in bytes. It is what the allocator holds for the value
/// besides the value itself.
pub trait Heap {
    /// The bytes the value holds on the heap now.
    fn heap(&self) -> usize;
}

/// The most a value parsed from `len` wire bytes can hold on the heap.
///
/// Law: for every `bytes` the type's parse accepts,
/// `T::parse(bytes)?.heap() <= T::most_heap(bytes.len())`. The bound is
/// a property of the type together with its parse, so a type states it
/// once, beside the parse, and every charge for it follows from it.
pub trait HeapBound: Heap {
    /// The most a value parsed from `len` wire bytes can hold.
    fn most_heap(len: usize) -> usize;

    /// The most the value parsed from `bytes` can hold, as far as the
    /// bytes tell before they are parsed: for a message, its kind, read
    /// from a header, can hold far less than the most any kind holds.
    /// Law: `T::parse(bytes)?.heap() <= T::most_heap_of(bytes)
    /// <= T::most_heap(bytes.len())`. Without a header to read, it is
    /// [`most_heap`](Self::most_heap).
    fn most_heap_of(bytes: &[u8]) -> usize {
        Self::most_heap(bytes.len())
    }
}

macro_rules! holds_nothing {
    ($($ty:ty),* $(,)?) => {
        $(
            impl Heap for $ty {
                fn heap(&self) -> usize {
                    0
                }
            }

            impl HeapBound for $ty {
                fn most_heap(_: usize) -> usize {
                    0
                }
            }
        )*
    };
}

holds_nothing!(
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
);

/// A value with its charge holds what the value holds: the charge is
/// counted where it was made, not on the heap. Measured through a
/// reference too, so `owned.heap()` is the value's measure however the
/// owner is reached. There is no measure for a borrow: a borrowed value is
/// its owner's to measure, and a blanket one would answer 0 for a
/// reference to an owned value.
impl<T: Heap> Heap for Owned<T> {
    fn heap(&self) -> usize {
        (**self).heap()
    }
}

impl<T: Heap, const N: usize> Heap for [T; N] {
    fn heap(&self) -> usize {
        self.iter().map(Heap::heap).sum()
    }
}

impl Heap for String {
    fn heap(&self) -> usize {
        self.capacity()
    }
}

/// A string copied from the wire whole, as `to_owned` and `to_vec` copy:
/// allocated for exactly its bytes, at most `len` of them. A parse that
/// builds a string by pushing does not meet this bound.
impl HeapBound for String {
    fn most_heap(len: usize) -> usize {
        len
    }
}

impl<T: Heap> Heap for Vec<T> {
    fn heap(&self) -> usize {
        places_heap::<T>(self.capacity()) + self.iter().map(Heap::heap).sum::<usize>()
    }
}

/// Bytes copied from the wire whole, as `to_vec` copies: allocated for
/// exactly their bytes, at most `len` of them. A parse that builds them
/// by pushing does not meet this bound.
impl HeapBound for Vec<u8> {
    fn most_heap(len: usize) -> usize {
        len
    }
}

impl<T: Heap> Heap for VecDeque<T> {
    fn heap(&self) -> usize {
        places_heap::<T>(self.capacity()) + self.iter().map(Heap::heap).sum::<usize>()
    }
}

impl<T: Heap> Heap for Box<T> {
    fn heap(&self) -> usize {
        size_of::<T>() + (**self).heap()
    }
}

/// A boxed value holds its own size and what it holds.
impl<T: HeapBound> HeapBound for Box<T> {
    fn most_heap(len: usize) -> usize {
        size_of::<T>().saturating_add(T::most_heap(len))
    }
}

impl Heap for Box<str> {
    fn heap(&self) -> usize {
        self.len()
    }
}

impl<T: Heap> Heap for Box<[T]> {
    fn heap(&self) -> usize {
        places_heap::<T>(self.len()) + self.iter().map(Heap::heap).sum::<usize>()
    }
}

impl<T: Heap> Heap for Option<T> {
    fn heap(&self) -> usize {
        self.as_ref().map_or(0, Heap::heap)
    }
}

/// Absent, it holds nothing; present, what its value can.
impl<T: HeapBound> HeapBound for Option<T> {
    fn most_heap(len: usize) -> usize {
        T::most_heap(len)
    }
}

impl<A: Heap, B: Heap> Heap for (A, B) {
    fn heap(&self) -> usize {
        self.0.heap() + self.1.heap()
    }
}

impl<A: Heap, B: Heap, C: Heap> Heap for (A, B, C) {
    fn heap(&self) -> usize {
        self.0.heap() + self.1.heap() + self.2.heap()
    }
}

/// The bytes `places` places of `T` take.
fn places_heap<T>(places: usize) -> usize {
    places.saturating_mul(size_of::<T>())
}

/// The most places a vector of `T` holding `items` items can have when it
/// grew by pushes, extends, `collect` or amortized `reserve`: such a
/// vector at most doubles past what it needs, from a first allocation of
/// a few places (eight for bytes, four for most items, one for items over
/// a kilobyte). It does not cover a vector made with a guessed capacity.
pub const fn most_places<T>(items: usize) -> usize {
    if items == 0 {
        return 0;
    }
    let first = if size_of::<T>() == 1 {
        8
    } else if size_of::<T>() <= 1024 {
        4
    } else {
        1
    };
    let doubled = items.saturating_mul(2);
    if doubled > first { doubled } else { first }
}

/// The most the places of a list of `T` parsed from `len` wire bytes can
/// take, when each item takes at least `per_item` of those bytes and the
/// list grew as [`most_places`] says: the rule for lists parsed from
/// separators, such as an SSH name-list, where each name takes at least
/// itself and its comma. What the items themselves hold is the caller's to
/// add.
pub const fn most_list_places<T>(len: usize, per_item: usize) -> usize {
    // Less than a byte per item would bound nothing: count at least one.
    let per_item = if per_item > 1 { per_item } else { 1 };
    let items = len / per_item;
    most_places::<T>(items).saturating_mul(size_of::<T>())
}

/// Parses `bytes` with `parse`, paid for on `budget`: the type's bound for
/// those bytes ([`HeapBound::most_heap_of`]) is charged before the parse,
/// and the charge shrinks to
/// what the value holds after it. `None`, with nothing parsed, when the
/// budget has no room for the bound: the charge was refused, and the
/// caller waits for memory as for any refusal (rule 9). A parse error
/// gives the charge back.
pub fn parse_paid<T: HeapBound, E>(
    budget: &Budget,
    bytes: &[u8],
    parse: impl FnOnce(&[u8]) -> Result<T, E>,
) -> Option<Result<Owned<T>, E>> {
    let mut charge = budget.charge(T::most_heap_of(bytes))?;
    Some(parse(bytes).map(|value| {
        let held = value.heap();
        debug_assert!(
            held <= charge.bytes(),
            "a parsed value holds {held} bytes, more than its HeapBound of {}",
            charge.bytes()
        );
        charge.shrink_to(held);
        Owned::new(value, charge)
    }))
}

/// Implements [`Heap`] for a struct as the sum of what its fields hold.
/// Every field is named, so a struct that gains a field does not compile
/// until the field is named here too; a field that holds nothing on the
/// heap, such as a number, is named like the rest.
///
/// ```
/// use fictionet::heap_of;
/// use fictionet::stdlib::codec::Heap;
///
/// struct Greeting {
///     name: String,
///     tags: Vec<String>,
///     loud: bool,
/// }
/// heap_of! { Greeting { name, tags, loud } }
///
/// let greeting = Greeting {
///     name: "ada".to_owned(),
///     tags: Vec::new(),
///     loud: false,
/// };
/// assert_eq!(greeting.heap(), greeting.name.capacity());
/// ```
#[macro_export]
macro_rules! heap_of {
    ($($ty:ty { $($field:ident),* $(,)? })*) => {
        $(
            impl $crate::stdlib::codec::Heap for $ty {
                fn heap(&self) -> usize {
                    let Self { $($field),* } = self;
                    0 $(+ $crate::stdlib::codec::Heap::heap($field))*
                }
            }
        )*
    };
}


