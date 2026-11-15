//! TCP sockets with explicit receive and send storage.

use crate::time::Instant;
pub mod tcp;

/// When a socket next needs a step.
#[derive(Debug, PartialOrd, Ord, PartialEq, Eq, Clone, Copy)]
pub enum PollAt {
    Now,
    Time(Instant),
    Ingress,
}
