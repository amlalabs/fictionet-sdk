#![no_std]
//! What the whole stack shares: the layer joins, addresses, time, queues,
//! tables, timers and the byte stream.
// The lints whose fix Aeneas cannot translate (.github/CONTRIBUTING.md, "Lints").
#![allow(
    clippy::question_mark,
    reason = "`?` on an Option translates to the Try axioms of Aeneas's library"
)]
#![allow(
    clippy::option_if_let_else,
    reason = "Option::map_or and map_or_else are axioms in Aeneas's library"
)]
#![allow(
    clippy::manual_abs_diff,
    reason = "abs_diff is an axiom in Aeneas's library"
)]
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "the checked conversion, TryFrom between integers, is an axiom in Aeneas's library"
)]
#![allow(
    clippy::needless_bitwise_bool,
    reason = "with `&&` or `||` before an early return, Aeneas copies the rest of the \
              function once per operand; `&` and `|` keep one copy"
)]

#[cfg(test)]
extern crate alloc;

mod addresses;
mod byte_ring;
pub mod byte_stream;
mod clock;
mod deque;
pub mod endpoints;
mod entropy;
pub mod layer;
mod piece;
mod queue;
pub mod rtt;
pub mod serial;
pub mod siphash;
mod sizes;
mod table;
mod timers;

pub use addresses::{Address, Cidr, Endpoint, PrefixTooLong};
pub use byte_ring::ByteRing;
pub use clock::micros_to_ms;
pub use deque::Deque;
pub use entropy::{
    ChaCha20, CookieKey, DadSource, DhcpSource, DnsSource, Generator, Ipv4IdKey, IsnKey, NdSource,
    PortSource, Stream, UdpPortSource,
};
pub use piece::Piece;
pub use queue::{Queue, Ring};
pub use sizes::sat_mul_usize;
pub use table::{Fold, Matches, Table};
pub use timers::{TimerArmError, TimerTable};

/// Copies the value when present.
#[doc(hidden)]
#[must_use]
pub fn clone_option<T: Clone>(value: &Option<T>) -> Option<T> {
    // Expose both arms to the translation, which treats Option::clone as opaque.
    match value {
        Some(value) => Some(value.clone()),
        None => None,
    }
}

/// A moment on the caller's clock. Each engine says in its docs in which unit
/// it counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Time(pub u64);

/// How wakes combine. A wake is `Some` moment, or `None` for never.
impl Time {
    /// The earlier of two wakes; `None` is never.
    #[must_use]
    pub const fn earliest(a: Option<Self>, b: Option<Self>) -> Option<Self> {
        let Some(x) = a else {
            return b;
        };
        let Some(y) = b else {
            return a;
        };
        if x.0 <= y.0 { a } else { b }
    }

    /// Whether `wake` has come at `now`: it is `now` or an earlier moment.
    #[must_use]
    pub const fn due(wake: Option<Self>, now: Self) -> bool {
        match wake {
            Some(at) => at.0 <= now.0,
            None => false,
        }
    }
}
