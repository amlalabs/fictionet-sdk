//! The time as a network counts it.
//!
//! These are not the types of `std::time`, which need an operating system. This
//! is how a program with a system clock goes from one to the other:
//!
//! ```
//! use fictionet_net::time::{Duration, Instant};
//!
//! let start = std::time::Instant::now();
//!
//! // The present time, for `poll`:
//! let now = Instant::from_micros(start.elapsed().as_micros() as i64);
//!
//! // A delay from `poll_delay`, for `std::thread::sleep`:
//! let delay = Duration::from_millis(20);
//! let to_sleep = std::time::Duration::from_micros(delay.total_micros());
//! # assert!(now >= Instant::ZERO && to_sleep.as_millis() == 20);
//! ```

pub use fictionet_stack::time::{Duration, Instant};
