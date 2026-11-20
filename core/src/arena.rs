//! Caller-provided memory: what a machine needs, and the arenas it is
//! built from.
//!
//! A machine never makes a buffer. Its tables and kept bytes are `Slots`
//! the caller provides, and the packets it builds come from an `Arena` it
//! owns. `Build` says how much a machine needs for a configuration and
//! builds it from its arenas; `Stack` and `Fork` add up their parts.

use crate::{Convert, Fork, Stack};

pub mod example;

/// Typed slots the caller provides: a table arena or a byte arena.
pub trait Slots<T> {
    /// Every slot, in order.
    fn all(&self) -> &[T];
    /// Every slot, in order, to change in place.
    fn all_mut(&mut self) -> &mut [T];
}

/// `N` slots kept inline.
impl<T, const N: usize> Slots<T> for [T; N] {
    fn all(&self) -> &[T] {
        self
    }

    fn all_mut(&mut self) -> &mut [T] {
        self
    }
}

/// A packet handle. Cloning shares the bytes. `part` narrows the range and
/// copies nothing.
pub trait Bytes: AsRef<[u8]> + Clone {
    /// The octets from `start` up to `end` of this handle's, as a handle.
    #[must_use]
    fn part(&self, start: usize, end: usize) -> Self;
}

/// A packet sub-arena an engine owns. `take` gives a slot only the taker
/// can write, or nothing.
///
/// `B` is the handle type. The `Bytes` bound sits where a storage names its
/// handle, so a proof reaches the handle's `Bytes` one way only.
pub trait Arena<B> {
    /// A slot being written, before anything else can read it.
    type Draft: AsMut<[u8]>;
    /// A slot of `len` octets, or `None` when the arena has no room.
    fn take(&mut self, len: usize) -> Option<Self::Draft>;
    /// Ends the writing: the slot as a handle that can be shared.
    fn seal(draft: Self::Draft) -> B;
    /// The free slots, and the octets each one holds, so that `build` can
    /// check the arena against a layout.
    fn slots(&self) -> (usize, usize);
}

/// What a machine needs, summed by function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Need {
    /// Octets of table arenas.
    pub table_bytes: usize,
    /// Octets of byte arenas.
    pub buffer_bytes: usize,
    /// Packet slots the machine builds into.
    pub builds: usize,
    /// The most packet handles the machine holds at once.
    pub holds: usize,
    /// Octets of the packet slots the machine builds into.
    pub packet_bytes: usize,
}

impl Need {
    /// Nothing.
    pub const NONE: Self = Self {
        table_bytes: 0,
        buffer_bytes: 0,
        builds: 0,
        holds: 0,
        packet_bytes: 0,
    };

    /// This need and `other` together.
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        Self {
            table_bytes: self.table_bytes + other.table_bytes,
            buffer_bytes: self.buffer_bytes + other.buffer_bytes,
            builds: self.builds + other.builds,
            holds: self.holds + other.holds,
            packet_bytes: self.packet_bytes + other.packet_bytes,
        }
    }

    /// The need of `n` machines that each need this.
    #[must_use]
    pub const fn times(self, n: usize) -> Self {
        Self {
            table_bytes: self.table_bytes * n,
            buffer_bytes: self.buffer_bytes * n,
            builds: self.builds * n,
            holds: self.holds * n,
            packet_bytes: self.packet_bytes * n,
        }
    }

    /// The size of the caller's buffer, in octets.
    #[must_use]
    pub const fn bytes(&self) -> usize {
        self.table_bytes + self.buffer_bytes + self.packet_bytes
    }
}

/// A machine that is built from a configuration and the arenas it asks for.
pub trait Build: Sized {
    /// What the caller chooses.
    type Config;
    /// The arenas the machine owns for its whole life.
    type Arenas;
    /// What the machine needs for `config`.
    fn need(config: &Self::Config) -> Need;
    /// The machine, or `None` when an arena is too small for `config`.
    fn build(config: Self::Config, arenas: Self::Arenas) -> Option<Self>;
}

/// A stack needs what its two machines need, and is built from their
/// arenas as a pair.
impl<L: Build, U: Build, LG, UT, UG, LT> Build for Stack<L, U, Convert<LG, UT, UG, LT>> {
    type Config = (L::Config, U::Config);
    type Arenas = (L::Arenas, U::Arenas);

    fn need(config: &Self::Config) -> Need {
        L::need(&config.0).and(U::need(&config.1))
    }

    fn build(config: Self::Config, arenas: Self::Arenas) -> Option<Self> {
        let Some(lower) = L::build(config.0, arenas.0) else {
            return None;
        };
        let Some(upper) = U::build(config.1, arenas.1) else {
            return None;
        };
        Some(Self::new(lower, upper))
    }
}

/// A fork needs what its three machines need, and is built from their
/// arenas as a triple.
impl<L: Build, P: Build, Q: Build, LG, PT, PG, LT, MG, QT, QG, MT> Build
    for Fork<L, P, Q, Convert<LG, PT, PG, LT>, Convert<MG, QT, QG, MT>>
{
    type Config = (L::Config, P::Config, Q::Config);
    type Arenas = (L::Arenas, P::Arenas, Q::Arenas);

    fn need(config: &Self::Config) -> Need {
        L::need(&config.0)
            .and(P::need(&config.1))
            .and(Q::need(&config.2))
    }

    fn build(config: Self::Config, arenas: Self::Arenas) -> Option<Self> {
        let Some(lower) = L::build(config.0, arenas.0) else {
            return None;
        };
        let Some(first) = P::build(config.1, arenas.1) else {
            return None;
        };
        let Some(second) = Q::build(config.2, arenas.2) else {
            return None;
        };
        Some(Self::new(lower, first, second))
    }
}
