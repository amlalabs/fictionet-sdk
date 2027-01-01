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

use core::ops::Add;
use core::time::Duration;

mod addresses;
mod byte_ring;
pub mod byte_stream;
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

/// A moment, in microseconds since a start the program picks.
///
/// Every call that needs the time takes it as a `Time`. Read your clock, take
/// the microseconds since the start, and leave out a part of one:
///
/// ```
/// use fictionet_core::Time;
///
/// let start = std::time::Instant::now();
/// let now = Time::from_micros(start.elapsed().as_micros() as u64);
/// ```
///
/// A deadline after the last moment, [`Time::LAST`], is the last moment.
///
/// Networks and most engines count whole milliseconds inside. They round the
/// time you give down, and a span or a deadline you give up. So a wait they
/// count from the present time can end less than a millisecond early.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Time {
    micros: u64,
}

impl Time {
    /// The start.
    pub const ZERO: Self = Self::from_micros(0);
    /// The last moment, about 584,000 years after the start.
    pub const LAST: Self = Self { micros: u64::MAX };

    /// The moment `micros` microseconds after the start.
    #[must_use]
    pub const fn from_micros(micros: u64) -> Self {
        Self { micros }
    }

    /// The moment `millis` milliseconds after the start, or the last one.
    #[must_use]
    pub const fn from_millis(millis: u64) -> Self {
        if millis > u64::MAX / 1000 {
            Self::LAST
        } else {
            Self::from_micros(millis * 1000)
        }
    }

    /// The microseconds since the start.
    #[must_use]
    pub const fn as_micros(self) -> u64 {
        self.micros
    }

    /// The whole milliseconds since the start.
    #[must_use]
    pub const fn as_millis(self) -> u64 {
        self.micros / 1000
    }

    /// The microseconds of `span`, a part of one as a whole one, or `u64::MAX`.
    #[must_use]
    pub const fn micros_of(span: Duration) -> u64 {
        let part = (span.subsec_nanos() as u64).div_ceil(1000);
        match span.as_secs().checked_mul(1_000_000) {
            Some(whole) => whole.saturating_add(part),
            None => u64::MAX,
        }
    }

    /// The earlier of two wakes; `None` is never.
    #[must_use]
    pub const fn earliest(a: Option<Self>, b: Option<Self>) -> Option<Self> {
        let Some(x) = a else {
            return b;
        };
        let Some(y) = b else {
            return a;
        };
        if x.micros <= y.micros { a } else { b }
    }

    /// Whether `wake` has come at `now`: it is `now` or an earlier moment.
    #[must_use]
    pub const fn due(wake: Option<Self>, now: Self) -> bool {
        match wake {
            Some(at) => at.micros <= now.micros,
            None => false,
        }
    }
}

impl Add<Duration> for Time {
    type Output = Self;

    /// The moment `wait` later. Unlike the standard library's `Instant`, it is
    /// [`Time::LAST`] past the end of the clock and never a panic, and a part
    /// of a microsecond counts as a whole one.
    fn add(self, wait: Duration) -> Self {
        Self::from_micros(self.micros.saturating_add(Self::micros_of(wait)))
    }
}
